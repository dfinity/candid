//! Argument lists: a message's values, as a tuple of Rust values.

use core::fmt;
use core::marker::PhantomData;

use candid_binary::{DecodeError, Decoder, EncodeError, Encoder, Header, Limits, WrittenHeader};
use candid_types::{Slot, TypeTable};

use crate::{CandidType, TypeBuilder};

/// A list of arguments: a tuple of [`CandidType`]s, up to 16, each an argument in turn.
/// `()` is no arguments, and `(T,)` is one.
///
/// A tuple is also one value, a record ([`CandidType`]); as an argument list it is its
/// parts.
pub trait ArgumentList {
    /// Add each argument's type to `types`, and return their slots, in order.
    fn intern_types(types: &mut TypeBuilder) -> Vec<Slot>;

    /// Write each argument's value, in order.
    fn encode(&self, encoder: &mut Encoder<'_>) -> Result<(), EncodeError>;
}

/// A list of arguments that can be read from a message of lifetime `'a`.
pub trait DecodeArgumentList<'a>: ArgumentList + Sized {
    /// Read each argument, at the type `types` gives it in `table`: the slots
    /// [`ArgumentList::intern_types`] gave, in the table they went into.
    ///
    /// The rest of the message is the caller's to read: after a failure too, since the
    /// message's answer is a rejection if the rest of it is malformed.
    ///
    /// # Panics
    ///
    /// If `types` has fewer slots than the list has arguments, or one does not resolve in
    /// `table`: they are not the list's types.
    fn decode(
        decoder: &mut Decoder<'a>,
        table: &TypeTable,
        types: &[Slot],
    ) -> Result<Self, ArgumentError>;
}

/// Why a message's arguments were not read.
#[derive(Clone, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum ArgumentError {
    /// The message is rejected: malformed, over a limit, or of a value that is
    /// undefined at its type here (`lean/Spec/Types.md`, Section 6.1).
    Rejected(DecodeError),
    /// An argument's value does not coerce to its type here, which rejects the message
    /// too (`lean/Spec/Types.md`, Section 6.8).
    DoesNotCoerce {
        /// Which argument it is, counting from 0.
        argument: usize,
    },
}

impl fmt::Display for ArgumentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ArgumentError::Rejected(e) => write!(f, "the message is rejected: {e}"),
            ArgumentError::DoesNotCoerce { argument } => write!(
                f,
                "argument {argument}, counting from 0, does not coerce to its type"
            ),
        }
    }
}

impl core::error::Error for ArgumentError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            ArgumentError::Rejected(e) => Some(e),
            ArgumentError::DoesNotCoerce { .. } => None,
        }
    }
}

impl From<DecodeError> for ArgumentError {
    fn from(e: DecodeError) -> Self {
        ArgumentError::Rejected(e)
    }
}

/// The types of an argument list `A`, built once, for writing and reading many messages
/// of them.
///
/// Building a list's types -- its table, and the header a message of it starts with --
/// costs more than writing a small message's values. So a canister keeps one for each of
/// its methods' argument and result lists, and each message costs only its values:
/// [`ArgumentTypes::encode`] copies the header's bytes, written once
/// ([`WrittenHeader`]), and [`ArgumentTypes::decode`] reads at the table built once.
///
/// The types depend only on `A`, so one kept is the same as one built again.
///
/// ```
/// use candid::{ArgumentTypes, CandidType};
///
/// #[derive(CandidType, Debug, PartialEq)]
/// struct Transfer {
///     to: String,
///     amount: u64,
/// }
///
/// let types = ArgumentTypes::<(Transfer, Option<String>)>::new();
/// let arguments = (
///     Transfer { to: "bob".into(), amount: 5 },
///     Some("rent".into()),
/// );
/// let bytes = types.encode(&arguments)?;
/// assert_eq!(types.decode(&bytes)?, arguments);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct ArgumentTypes<A> {
    header: WrittenHeader,
    limits: Limits,
    /// `fn() -> A`, so that the types are `Send` and `Sync` whatever `A` is: they hold
    /// no `A`.
    arguments: PhantomData<fn() -> A>,
}

impl<A: ArgumentList> ArgumentTypes<A> {
    /// `A`'s types, read within the default [`Limits`].
    ///
    /// # Panics
    ///
    /// As [`encode_arguments`] does.
    pub fn new() -> Self {
        ArgumentTypes {
            header: WrittenHeader::new(header::<A>()),
            limits: Limits::default(),
            arguments: PhantomData,
        }
    }

    /// These types, read within `limits` rather than the default ones.
    pub fn with_limits(self, limits: Limits) -> Self {
        ArgumentTypes { limits, ..self }
    }

    /// The header every message of these types starts with: the table, and each
    /// argument's slot in it.
    pub fn header(&self) -> &Header {
        self.header.header()
    }

    /// The limits a message is read within.
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// A message of `arguments`.
    pub fn encode(&self, arguments: &A) -> Result<Vec<u8>, EncodeError> {
        write(
            Encoder::with_written_header(&self.header, Vec::new()),
            arguments,
        )
    }

    /// The arguments of `message`, each read at its type here: coerced, as the spec has
    /// it, from the sender's.
    pub fn decode<'a>(&self, message: &'a [u8]) -> Result<A, ArgumentError>
    where
        A: DecodeArgumentList<'a>,
    {
        read(self.header(), self.limits, message)
    }
}

impl<A: ArgumentList> Default for ArgumentTypes<A> {
    fn default() -> Self {
        ArgumentTypes::new()
    }
}

impl<A> Clone for ArgumentTypes<A> {
    fn clone(&self) -> Self {
        ArgumentTypes {
            header: self.header.clone(),
            limits: self.limits,
            arguments: PhantomData,
        }
    }
}

impl<A> fmt::Debug for ArgumentTypes<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArgumentTypes")
            .field("header", &self.header)
            .field("limits", &self.limits)
            .finish()
    }
}

/// A message of `arguments`.
///
/// This builds `A`'s types for the one message. To write many, build them once, with
/// [`ArgumentTypes`].
///
/// # Panics
///
/// If a hand-written [`CandidType`] in `A` builds a malformed table, or gives a slot not
/// in it. Those of this crate and of the derive never do.
pub fn encode_arguments<A: ArgumentList>(arguments: &A) -> Result<Vec<u8>, EncodeError> {
    write(Encoder::new(&header::<A>()), arguments)
}

/// The arguments of `message`, read as an `A` within the default [`Limits`].
///
/// This builds `A`'s types for the one message. To read many, or within other limits,
/// build them once, with [`ArgumentTypes`].
///
/// # Panics
///
/// As [`encode_arguments`] does.
pub fn decode_arguments<'a, A: DecodeArgumentList<'a>>(
    message: &'a [u8],
) -> Result<A, ArgumentError> {
    read(&header::<A>(), Limits::default(), message)
}

/// `A`'s types: the table, and each argument's slot in it.
fn header<A: ArgumentList>() -> Header {
    let mut types = TypeBuilder::new();
    let slots = A::intern_types(&mut types);
    let table = match types.finish() {
        Ok(table) => table,
        Err(e) => panic!("an argument's CandidType builds a malformed table: {e}"),
    };
    match Header::new(table, slots) {
        Ok(header) => header,
        Err(e) => panic!("an argument's CandidType gives a slot not in its table: {e}"),
    }
}

/// A message of `arguments`, written by `encoder`.
fn write<A: ArgumentList>(mut encoder: Encoder<'_>, arguments: &A) -> Result<Vec<u8>, EncodeError> {
    arguments.encode(&mut encoder)?;
    encoder.finish()
}

/// The arguments of `message`, read at `header`'s types within `limits`.
fn read<'a, A: DecodeArgumentList<'a>>(
    header: &Header,
    limits: Limits,
    message: &'a [u8],
) -> Result<A, ArgumentError> {
    let mut decoder = Decoder::with_limits(message, limits)?;
    let arguments = A::decode(&mut decoder, header.table(), header.types());
    // A rejection anywhere in the message comes before a failure, which is the answer
    // only if the rest of the message is well formed.
    decoder.finish()?;
    arguments
}

/// The next argument, read as a `T` at `slot` in `table`, the argument at `index`.
fn argument<'a, T: candid_binary::Decode<'a>>(
    decoder: &mut Decoder<'a>,
    table: &TypeTable,
    slot: Slot,
    index: usize,
) -> Result<T, ArgumentError> {
    let expected = table
        .root(slot)
        .expect("an argument list's slots resolve in its table");
    decoder
        .argument::<T>(expected)?
        .ok_or(ArgumentError::DoesNotCoerce { argument: index })
}

impl ArgumentList for () {
    fn intern_types(_: &mut TypeBuilder) -> Vec<Slot> {
        Vec::new()
    }

    fn encode(&self, _: &mut Encoder<'_>) -> Result<(), EncodeError> {
        Ok(())
    }
}

impl DecodeArgumentList<'_> for () {
    fn decode(_: &mut Decoder<'_>, _: &TypeTable, _: &[Slot]) -> Result<Self, ArgumentError> {
        Ok(())
    }
}

/// A tuple, as an argument list: each of its parts an argument.
macro_rules! arguments {
    ($($t:ident $v:ident $i:tt),+) => {
        impl<$($t: CandidType),+> ArgumentList for ($($t,)+) {
            fn intern_types(types: &mut TypeBuilder) -> Vec<Slot> {
                vec![$($t::intern_type(types)),+]
            }

            fn encode(&self, encoder: &mut Encoder<'_>) -> Result<(), EncodeError> {
                $(self.$i.encode(encoder.argument()?)?;)+
                Ok(())
            }
        }

        impl<'a, $($t: CandidType + candid_binary::Decode<'a>),+> DecodeArgumentList<'a>
            for ($($t,)+)
        {
            fn decode(
                decoder: &mut Decoder<'a>,
                table: &TypeTable,
                types: &[Slot],
            ) -> Result<Self, ArgumentError> {
                $(let $v = argument::<$t>(decoder, table, types[$i], $i)?;)+
                Ok(($($v,)+))
            }
        }
    };
}

arguments!(A a 0);
arguments!(A a 0, B b 1);
arguments!(A a 0, B b 1, C c 2);
arguments!(A a 0, B b 1, C c 2, D d 3);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12, N n 13);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12, N n 13, O o 14);
arguments!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12, N n 13, O o 14, P p 15);
