//! Rust types as receivers: wherever a vector's argument has the Candid type of one of
//! the Rust types here, the message is read again with that argument read as the Rust
//! type. The answer must be `Value`'s -- the same values, the same failure, the same
//! rejection at the same byte -- with the Rust value, written at its own type and read
//! back as a `Value`, in place of `Value`'s. So each Rust type both decodes the vector and
//! encodes back. The one exception is a value the Rust type cannot hold, as `u128` holds
//! only some `nat`s: where `Value` reads one, the Rust type must reject the message for
//! it ([`Rejection::OutOfRange`]).
//!
//! Where the receiver has only that argument, the message is read once more, through the
//! facade's [`ArgumentTypes`] for `(R,)`: at the Rust type's own table, built apart from
//! the receiver's, with a failure an [`ArgumentError`]. The answer is the same.

use candid::{ArgumentError, ArgumentTypes, CandidType, Decode, Int, Nat, Principal, TypeBuilder};
use candid_binary::{DecodeError, Decoder, Encoder, Header, Limits, Rejection};
use candid_types::{Root, Slot, TypeTable, is_equivalent};
use candid_value::Value;

/// A message's answer: its values, or `None` if one does not coerce.
pub(crate) type Answer = Result<Option<Vec<Value>>, DecodeError>;

/// A Rust type, with its Candid type and a way to read an argument as it.
pub(crate) struct RustType {
    pub(crate) name: &'static str,
    table: TypeTable,
    slot: Slot,
    /// Read `bytes` at `receiver`, argument `index` as this type and the others as
    /// `Value`s, within `limits`.
    read: fn(&[u8], &Header, usize, Limits) -> Answer,
    /// Read `bytes` as this type's one-argument list, through [`ArgumentTypes`], within
    /// `limits`.
    read_alone: fn(&[u8], Limits) -> Answer,
    /// Whether this type holds a value of its Candid type.
    holds: fn(&Value) -> bool,
}

impl RustType {
    fn of<R: CandidType + for<'a> Decode<'a>>() -> RustType {
        RustType::holding::<R>(|_| true)
    }

    /// A type that holds only the values `holds` says it does.
    fn holding<R: CandidType + for<'a> Decode<'a>>(holds: fn(&Value) -> bool) -> RustType {
        let mut types = TypeBuilder::new();
        let slot = types.add::<R>();
        RustType {
            name: core::any::type_name::<R>(),
            table: types.finish().expect("a Rust type's table is well formed"),
            slot,
            read: read_as::<R>,
            read_alone: read_alone::<R>,
            holds,
        }
    }

    fn root(&self) -> Root<'_> {
        self.table
            .root(self.slot)
            .expect("a Rust type's slot resolves")
    }

    /// Whether `t` is this type.
    pub(crate) fn is(&self, t: Root<'_>) -> bool {
        is_equivalent(self.root(), t)
    }

    /// `bytes` read at `receiver`, argument `index` as this type, compared with `answer`,
    /// `Value`'s.
    pub(crate) fn agrees(
        &self,
        bytes: &[u8],
        receiver: &Header,
        index: usize,
        limits: Limits,
        answer: &Answer,
    ) -> Result<(), String> {
        let agrees = |got: &Answer| match answer {
            Ok(Some(values)) if !(self.holds)(&values[index]) => matches!(
                got,
                Err(e) if matches!(e.rejection(), Rejection::OutOfRange { .. })
            ),
            _ => got == answer,
        };
        let got = (self.read)(bytes, receiver, index, limits);
        if !agrees(&got) {
            return Err(format!("argument {index} read as {}: {got:?}", self.name));
        }
        if receiver.types().len() == 1 {
            let got = (self.read_alone)(bytes, limits);
            if !agrees(&got) {
                return Err(format!("read as ({},): {got:?}", self.name));
            }
        }
        Ok(())
    }
}

/// `bytes` read at `receiver`, every argument as a `Value`, as [`RustType::agrees`] reads
/// the arguments it does not read as its type: the answer it is held to.
#[allow(dead_code, reason = "used by one of the two test binaries")]
pub(crate) fn read_as_values(bytes: &[u8], receiver: &Header, limits: Limits) -> Answer {
    // No argument has an index past the last.
    read_as::<()>(bytes, receiver, usize::MAX, limits)
}

/// `bytes` read at `receiver`, argument `index` as an `R` and the others as `Value`s.
fn read_as<R: CandidType + for<'a> Decode<'a>>(
    bytes: &[u8],
    receiver: &Header,
    index: usize,
    limits: Limits,
) -> Answer {
    let mut decoder = Decoder::with_limits(bytes, limits)?;
    let mut values = Vec::new();
    for (k, &t) in receiver.types().iter().enumerate() {
        let expected = receiver.table().root(t).expect("a header's types resolve");
        let v = if k == index {
            decoder.argument::<R>(expected)?.map(|r| as_value(&r))
        } else {
            decoder.argument::<Value>(expected)?
        };
        match v {
            Some(v) => values.push(v),
            None => {
                decoder.finish()?;
                return Ok(None);
            }
        }
    }
    decoder.finish()?;
    Ok(Some(values))
}

/// `bytes` read as `(R,)`, through the facade, as an [`Answer`].
fn read_alone<R: CandidType + for<'a> Decode<'a>>(bytes: &[u8], limits: Limits) -> Answer {
    match ArgumentTypes::<(R,)>::new()
        .with_limits(limits)
        .decode(bytes)
    {
        Ok((r,)) => Ok(Some(vec![as_value(&r)])),
        Err(ArgumentError::DoesNotCoerce { argument: 0 }) => Ok(None),
        Err(ArgumentError::Rejected(e)) => Err(e),
        Err(e) => panic!("an error a list of one cannot have: {e:?}"),
    }
}

/// `r` as a `Value`: written at its own type, and read back.
fn as_value<R: CandidType>(r: &R) -> Value {
    let mut types = TypeBuilder::new();
    let slot = types.add::<R>();
    let table = types.finish().expect("a Rust type's table is well formed");
    let header = Header::new(table, vec![slot]).expect("its slot resolves");
    let mut encoder = Encoder::new(&header);
    r.encode(encoder.argument().expect("one argument"))
        .expect("a Rust value has its own type");
    let bytes = encoder.finish().expect("every argument written");
    let mut decoder = Decoder::new(&bytes).expect("a written header reads");
    let table = decoder.header().table().clone();
    let v = decoder
        .argument::<Value>(table.root(slot).expect("its slot resolves"))
        .expect("a written message reads");
    decoder.finish().expect("a written message ends");
    v.expect("a value read at its own type coerces")
}

/// Every Rust type asked: each is the type of some vector's argument. No vector's type is
/// a tuple's, a record with fields `0`, `1` and so on, so none is here; the facade's own
/// tests check their types and values.
pub(crate) fn all() -> Vec<RustType> {
    macro_rules! of {
        ($($t:ty),* $(,)?) => { vec![$(RustType::of::<$t>()),*] };
    }
    let mut all = vec![
        RustType::holding::<u128>(|v| matches!(v, Value::Nat(n) if u128::try_from(n).is_ok())),
        RustType::holding::<i128>(|v| matches!(v, Value::Int(i) if i128::try_from(i).is_ok())),
        // All of `nat64` and `int64` on a 64-bit target, but not on wasm32.
        RustType::holding::<usize>(|v| matches!(v, Value::Nat64(n) if usize::try_from(*n).is_ok())),
        RustType::holding::<isize>(|v| matches!(v, Value::Int64(i) if isize::try_from(*i).is_ok())),
    ];
    all.extend(of![
        (),
        bool,
        u8,
        u16,
        u32,
        u64,
        i8,
        i16,
        i32,
        i64,
        f32,
        f64,
        String,
        Nat,
        Int,
        Principal,
        Option<()>,
        Option<bool>,
        Option<Nat>,
        Option<Int>,
        Option<String>,
        Option<Option<Nat>>,
        Option<Option<()>>,
        Vec<()>,
        Vec<bool>,
        Vec<Nat>,
        Vec<Int>,
        Vec<String>,
        Vec<Vec<Nat>>,
        Vec<u8>,
        Vec<u16>,
        Vec<u32>,
        Vec<u64>,
        Vec<i8>,
        Vec<i16>,
        Vec<i32>,
        Vec<i64>,
        Vec<f32>,
        Vec<f64>,
        Vec<Option<Nat>>,
        Box<Nat>,
    ]);
    all.extend(derived::all());
    all
}

/// Derived types, of the record and variant types the vectors use: so a derived `Decode`
/// is a receiver held to `Value`'s answer, as Rust's own types are.
mod derived {
    use candid::{CandidType, Int, Nat};

    use super::RustType;

    macro_rules! record {
        ($name:ident { $($field:ident : $t:ty),* }) => {
            #[derive(CandidType)]
            pub(crate) struct $name { $($field: $t),* }
        };
    }

    record!(Empty {});
    record!(ANull { a: () });
    record!(ABool { a: bool });
    record!(ANat { a: Nat });
    record!(AInt { a: Int });
    record!(AText { a: String });
    record!(BNat { b: Nat });
    record!(ANatBText { a: Nat, b: String });
    record!(AOptNat { a: Option<Nat> });
    record!(ANatBOptNat { a: Nat, b: Option<Nat> });
    record!(NatList { head: Nat, tail: Option<Box<NatList>> });
    record!(IntList { head: Int, tail: Option<Box<IntList>> });

    macro_rules! variant {
        ($name:ident { $($alternative:ident $(($t:ty))?),* }) => {
            #[derive(CandidType)]
            #[allow(non_camel_case_types)]
            pub(crate) enum $name { $($alternative $(($t))?),* }
        };
    }

    variant!(Never {});
    variant!(VNull { a });
    variant!(VBool { a(bool) });
    variant!(VNat { a(Nat) });
    variant!(VInt { a(Int) });
    variant!(VText { a(String) });
    variant!(VBNat { b(Nat) });
    variant!(VNatText { a(Nat), b(String) });

    /// `variant { leaf; node : <itself> }`, with a rename.
    #[derive(CandidType)]
    pub(crate) enum Chain {
        #[candid(rename = "leaf")]
        Leaf,
        #[candid(rename = "node")]
        Node(Box<Chain>),
    }

    pub(super) fn all() -> Vec<RustType> {
        macro_rules! of {
            ($($t:ty),* $(,)?) => { vec![$(RustType::of::<$t>()),*] };
        }
        of![
            Empty,
            ANull,
            ABool,
            ANat,
            AInt,
            AText,
            BNat,
            ANatBText,
            AOptNat,
            ANatBOptNat,
            NatList,
            IntList,
            Never,
            VNull,
            VBool,
            VNat,
            VInt,
            VText,
            VBNat,
            VNatText,
            Chain,
        ]
    }
}
