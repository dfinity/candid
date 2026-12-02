//! [`Encode`] and [`Decode`] for Rust's own types, each at the Candid type it stands for:
//!
//! | Rust | Candid |
//! |---|---|
//! | `()` | `null` |
//! | `bool` | `bool` |
//! | `u8`, `u16`, `u32`, `u64` | `nat8`, `nat16`, `nat32`, `nat64` |
//! | `i8`, `i16`, `i32`, `i64` | `int8`, `int16`, `int32`, `int64` |
//! | `f32`, `f64` | `float32`, `float64` |
//! | `str`, `String`, `&str` | `text` |
//! | `Principal`, with the `ic_principal` feature | `principal` |
//! | `Option<T>` | `opt T` |
//! | `[T]`, `Vec<T>` | `vec T`; `Vec<u8>` and `&[u8]` as a blob, in one step |
//! | `Box<T>` | `T` |
//! | `(A, B, ...)` | `record { 0 : A; 1 : B; ... }` |
//!
//! Each reads and writes its value through the method for that Candid type, so its
//! receiver's type must be the one above: another is a bug in the receiver
//! ([`Rejection::ReceiverMismatch`](crate::Rejection::ReceiverMismatch)). The facade's
//! `CandidType` gives each the type it stands for.
//!
//! `usize`, `isize`, `u128` and `i128` are not here: each stands for a Candid type with
//! values it cannot hold, on some target or on all.

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use candid_types::{Composite, FieldId, Slot};

use crate::error::{DecodeError, EncodeError};
use crate::value_reader::{Decode, ValueReader};
use crate::writer::{Encode, ValueWriter};

type Outcome<T> = Result<Option<T>, DecodeError>;

impl Encode for () {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.null()
    }
}

impl Decode<'_> for () {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<()> {
        reader.null()
    }
}

/// A primitive that is one Candid type, through one reader and one writer method.
macro_rules! primitive {
    ($($t:ty => $method:ident),* $(,)?) => {$(
        impl Encode for $t {
            fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
                writer.$method(*self)
            }
        }

        impl Decode<'_> for $t {
            fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<$t> {
                reader.$method()
            }
        }
    )*};
}

primitive! {
    bool => bool,
    u16 => nat16, u32 => nat32, u64 => nat64,
    i8 => int8, i16 => int16, i32 => int32, i64 => int64,
    f32 => float32, f64 => float64,
}

/// `nat8`, and a `vec` of them as a blob.
impl Encode for u8 {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.nat8(*self)
    }

    fn encode_slice(values: &[u8], writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.blob(values)
    }
}

impl Decode<'_> for u8 {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<u8> {
        reader.nat8()
    }

    fn try_decode_vec(reader: ValueReader<'_, '_>) -> Outcome<Vec<u8>> {
        Ok(reader.blob()?.map(<[u8]>::to_vec))
    }
}

/// A `vec nat8`, borrowed from the message.
impl<'a> Decode<'a> for &'a [u8] {
    fn try_decode(reader: ValueReader<'_, 'a>) -> Outcome<&'a [u8]> {
        reader.blob()
    }
}

impl Encode for str {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.text(self)
    }
}

impl Encode for String {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.text(self)
    }
}

impl Decode<'_> for String {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<String> {
        Ok(reader.text()?.map(String::from))
    }
}

/// `text`, borrowed from the message.
impl<'a> Decode<'a> for &'a str {
    fn try_decode(reader: ValueReader<'_, 'a>) -> Outcome<&'a str> {
        reader.text()
    }
}

#[cfg(feature = "ic_principal")]
impl Encode for ic_principal::Principal {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.principal(self.as_slice())
    }
}

#[cfg(feature = "ic_principal")]
impl Decode<'_> for ic_principal::Principal {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<ic_principal::Principal> {
        // The decoder rejects a principal longer than one can be.
        Ok(reader.principal()?.map(ic_principal::Principal::from_slice))
    }
}

impl<T: Encode> Encode for Option<T> {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        match self {
            // `00`, and only at an `opt`, as `Some` is: `writer.null()` alone would also
            // write it at `null` or `reserved`.
            None => {
                let at_opt = match writer.slot() {
                    Slot::Ref(r) => matches!(writer.table().lookup(r), Some(Composite::Opt(_))),
                    Slot::Primitive(_) => false,
                };
                if !at_opt {
                    return Err(EncodeError::NotOfType {
                        slot: writer.slot(),
                        value: "opt",
                    });
                }
                writer.null()
            }
            Some(v) => v.encode(writer.opt()?),
        }
    }
}

impl<'a, T: Decode<'a>> Decode<'a> for Option<T> {
    fn try_decode(reader: ValueReader<'_, 'a>) -> Outcome<Option<T>> {
        reader.opt(T::try_decode)
    }
}

impl<T: Encode> Encode for [T] {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        T::encode_slice(self, writer)
    }
}

impl<T: Encode> Encode for Vec<T> {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        T::encode_slice(self, writer)
    }
}

impl<'a, T: Decode<'a>> Decode<'a> for Vec<T> {
    fn try_decode(reader: ValueReader<'_, 'a>) -> Outcome<Vec<T>> {
        T::try_decode_vec(reader)
    }
}

impl<'a, T: Decode<'a>> Decode<'a> for Box<T> {
    fn try_decode(reader: ValueReader<'_, 'a>) -> Outcome<Box<T>> {
        Ok(T::try_decode(reader)?.map(Box::new))
    }
}

/// A tuple: a record whose fields are its positions.
macro_rules! tuple {
    ($($t:ident $v:ident $i:literal),+) => {
        impl<$($t: Encode),+> Encode for ($($t,)+) {
            fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
                let ($($v,)+) = self;
                let mut fields = writer.record()?;
                $($v.encode(fields.field(FieldId::new($i))?)?;)+
                fields.finish()
            }
        }

        impl<'a, $($t: Decode<'a>),+> Decode<'a> for ($($t,)+) {
            fn try_decode(reader: ValueReader<'_, 'a>) -> Outcome<($($t,)+)> {
                reader.record(|fields| {
                    $(
                        let Some($v) = fields.field(FieldId::new($i), $t::try_decode)? else {
                            return Ok(None);
                        };
                    )+
                    Ok(Some(($($v,)+)))
                })
            }
        }
    };
}

tuple!(A a 0);
tuple!(A a 0, B b 1);
tuple!(A a 0, B b 1, C c 2);
tuple!(A a 0, B b 1, C c 2, D d 3);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12, N n 13);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12, N n 13, O o 14);
tuple!(A a 0, B b 1, C c 2, D d 3, E e 4, F f 5, G g 6, H h 7, I i 8, J j 9, K k 10, L l 11, M m 12, N n 13, O o 14, P p 15);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Encoder, Header};
    use alloc::vec;
    use candid_types::TypeTable;

    #[test]
    fn none_is_written_only_at_an_opt() {
        for slot in [Slot::NULL, Slot::RESERVED] {
            let mut e = Encoder::new(Header::new(TypeTable::default(), vec![slot]).unwrap());
            let got = None::<u8>.encode(e.argument().unwrap());
            assert_eq!(got, Err(EncodeError::NotOfType { slot, value: "opt" }));
            // As `Some` is not.
            let mut e = Encoder::new(Header::new(TypeTable::default(), vec![slot]).unwrap());
            assert!(Some(5u8).encode(e.argument().unwrap()).is_err());
        }
    }
}
