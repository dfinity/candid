//! [`CandidType`], and the Candid type of each Rust type `candid_binary` and
//! `candid_value` read and write.

use candid_binary::Encode;
use candid_types::{Composite, FieldId, Primitive, Slot};
use candid_value::{Int, Nat};
use ic_principal::Principal;

use crate::{TypeBuilder, TypeIdentity};

/// A Rust type with a Candid type: what it is written as, and the type to write it at.
///
/// `intern_type` is 0.10's `ty()`, made a pure function: the type's entries go into the
/// [`TypeBuilder`] the caller passes, and its slot comes back. A type's entries depend on
/// that builder and nothing else -- not on what was interned before it in another one.
///
/// A struct or an enum gets one, and `Encode` and `Decode`, from `#[derive(CandidType)]`
/// ([`derive@crate::CandidType`]).
///
/// Decoding is not required: a type that borrows from a message, such as `&str`, is
/// decoded at the message's lifetime ([`candid_binary::Decode`]), and a bound here would
/// shut out every type that is only ever encoded.
///
/// A type that refers to itself, through `Box` or `Vec`, builds its entry through
/// [`TypeBuilder::named`], which reserves it first:
///
/// ```
/// # use candid::{CandidType, TypeBuilder, TypeKey};
/// # use candid_binary::{Encode, EncodeError, ValueWriter};
/// # use candid_types::{Composite, Slot};
/// /// `type List = record { head : nat8; tail : opt List }`
/// struct List {
///     head: u8,
///     tail: Option<Box<List>>,
/// }
///
/// impl CandidType for List {
///     fn intern_type(types: &mut TypeBuilder) -> Slot {
///         let key = TypeKey::new(concat!(module_path!(), "::List"), vec![]);
///         types.named(key, |types| {
///             Composite::record_of([
///                 ("head", u8::intern_type(types)),
///                 ("tail", Option::<Box<List>>::intern_type(types)),
///             ])
///         })
///     }
/// }
/// # impl Encode for List {
/// #     fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> { unimplemented!() }
/// # }
///
/// let mut types = TypeBuilder::new();
/// types.add::<List>();
/// // The record, and `opt List`.
/// assert_eq!(types.finish().unwrap().len(), 2);
/// ```
pub trait CandidType: Encode {
    /// The type's identity, if it has one: what a derived generic type's key is made of,
    /// so that the builder can find the type before building anything
    /// ([`TypeKey`](crate::TypeKey)). Each type of this crate has one, and the derive gives
    /// one to each type whose generic arguments have one.
    ///
    /// `None`, the default, is always correct: a derived type with an argument that has
    /// none is keyed by its arguments' slots instead. An identity must be the type's
    /// alone ([`TypeIdentity`]).
    const IDENTITY: Option<TypeIdentity> = None;

    /// Add this type's entries to `types`, if they are not there yet, and return the
    /// slot that names it.
    fn intern_type(types: &mut TypeBuilder) -> Slot;
}

/// Each primitive, which needs no entry.
macro_rules! primitive {
    ($($t:ty => $p:ident),* $(,)?) => {$(
        impl CandidType for $t {
            const IDENTITY: Option<TypeIdentity> = Some(TypeIdentity::of(stringify!($t)));

            fn intern_type(_: &mut TypeBuilder) -> Slot {
                Slot::Primitive(Primitive::$p)
            }
        }
    )*};
}

primitive! {
    () => Null,
    bool => Bool,
    u8 => Nat8, u16 => Nat16, u32 => Nat32, u64 => Nat64,
    i8 => Int8, i16 => Int16, i32 => Int32, i64 => Int64,
    f32 => Float32, f64 => Float64,
    u128 => Nat, i128 => Int,
    usize => Nat64, isize => Int64,
    str => Text, String => Text,
    Principal => Principal,
    Nat => Nat, Int => Int,
}

impl<T: CandidType> CandidType for Option<T> {
    const IDENTITY: Option<TypeIdentity> = TypeIdentity::generic("Option", &[T::IDENTITY]);

    fn intern_type(types: &mut TypeBuilder) -> Slot {
        let t = T::intern_type(types);
        types.intern(Composite::Opt(t))
    }
}

impl<T: CandidType> CandidType for [T] {
    const IDENTITY: Option<TypeIdentity> = TypeIdentity::generic("[]", &[T::IDENTITY]);

    fn intern_type(types: &mut TypeBuilder) -> Slot {
        let t = T::intern_type(types);
        types.intern(Composite::Vec(t))
    }
}

impl<T: CandidType> CandidType for Vec<T> {
    const IDENTITY: Option<TypeIdentity> = TypeIdentity::generic("Vec", &[T::IDENTITY]);

    fn intern_type(types: &mut TypeBuilder) -> Slot {
        <[T]>::intern_type(types)
    }
}

impl<T: CandidType + ?Sized> CandidType for Box<T> {
    const IDENTITY: Option<TypeIdentity> = TypeIdentity::generic("Box", &[T::IDENTITY]);

    fn intern_type(types: &mut TypeBuilder) -> Slot {
        T::intern_type(types)
    }
}

impl<T: CandidType + ?Sized> CandidType for &T {
    const IDENTITY: Option<TypeIdentity> = TypeIdentity::generic("&", &[T::IDENTITY]);

    fn intern_type(types: &mut TypeBuilder) -> Slot {
        T::intern_type(types)
    }
}

/// A tuple: a record whose fields are its positions.
macro_rules! tuple {
    ($($t:ident $i:literal),+) => {
        impl<$($t: CandidType),+> CandidType for ($($t,)+) {
            const IDENTITY: Option<TypeIdentity> =
                TypeIdentity::generic("()", &[$($t::IDENTITY),+]);

            fn intern_type(types: &mut TypeBuilder) -> Slot {
                let fields = vec![$((FieldId::new($i), $t::intern_type(types))),+];
                types.intern(Composite::Record(fields))
            }
        }
    };
}

tuple!(A 0);
tuple!(A 0, B 1);
tuple!(A 0, B 1, C 2);
tuple!(A 0, B 1, C 2, D 3);
tuple!(A 0, B 1, C 2, D 3, E 4);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11, M 12);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11, M 12, N 13);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11, M 12, N 13, O 14);
tuple!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11, M 12, N 13, O 14, P 15);
