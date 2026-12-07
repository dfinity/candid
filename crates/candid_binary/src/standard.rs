//! [`Encode`] and [`Decode`] for Rust's own types, each at the Candid type it stands for:
//!
//! | Rust | Candid |
//! |---|---|
//! | `()` | `null` |
//! | `bool` | `bool` |
//! | `u8`, `u16`, `u32`, `u64` | `nat8`, `nat16`, `nat32`, `nat64` |
//! | `i8`, `i16`, `i32`, `i64` | `int8`, `int16`, `int32`, `int64` |
//! | `f32`, `f64` | `float32`, `float64` |
//! | `u128`, `i128` | `nat`, `int` |
//! | `usize`, `isize` | `nat64`, `int64` |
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
//! `u128` and `i128` hold only some of their type's values, and so do `usize` and `isize`
//! where they are smaller than 64 bits, as on wasm32. They read the others as a rejection
//! ([`Rejection::OutOfRange`](crate::Rejection::OutOfRange), through
//! [`ValueReader::fit`]), never as a value they are not, and never as a failure, which an
//! enclosing `opt` would make `null`.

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

impl Encode for u128 {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.nat(&self.to_le_bytes())
    }
}

impl Decode<'_> for u128 {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<u128> {
        reader.fit(|r| r.nat(), |n| n.to_u128())
    }
}

impl Encode for i128 {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.int(&self.to_le_bytes())
    }
}

impl Decode<'_> for i128 {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<i128> {
        reader.fit(|r| r.int(), |i| i.to_i128())
    }
}

/// `nat64`, whatever the target's pointer width, so that a message does not depend on it.
impl Encode for usize {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        // No target has pointers wider than 64 bits.
        writer.nat64(*self as u64)
    }
}

impl Decode<'_> for usize {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<usize> {
        reader.fit(|r| r.nat64(), |n| usize::try_from(n).ok())
    }
}

/// `int64`, whatever the target's pointer width.
impl Encode for isize {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        writer.int64(*self as i64)
    }
}

impl Decode<'_> for isize {
    fn try_decode(reader: ValueReader<'_, '_>) -> Outcome<isize> {
        reader.fit(|r| r.int64(), |i| isize::try_from(i).ok())
    }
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

/// A `vec nat8`, borrowed from the message: for any `'b` the message outlives, as a
/// receiver that borrows for `'b` needs.
impl<'de: 'b, 'b> Decode<'de> for &'b [u8] {
    fn try_decode(reader: ValueReader<'_, 'de>) -> Outcome<&'b [u8]> {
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

/// `text`, borrowed from the message: for any `'b` the message outlives.
impl<'de: 'b, 'b> Decode<'de> for &'b str {
    fn try_decode(reader: ValueReader<'_, 'de>) -> Outcome<&'b str> {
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
    use alloc::vec::Vec;
    use candid_types::TypeTable;

    use crate::{Decoder, Rejection};

    /// One argument at `slot` in `entries`, written by `write`.
    fn message(
        entries: Vec<Composite>,
        slot: Slot,
        write: impl FnOnce(ValueWriter<'_>) -> Result<(), EncodeError>,
    ) -> (TypeTable, Vec<u8>) {
        let table = candid_types::RawTypeTable::from(entries).check().unwrap();
        let header = Header::new(table.clone(), vec![slot]).unwrap();
        let mut e = Encoder::new(&header);
        write(e.argument().unwrap()).unwrap();
        (table, e.finish().unwrap())
    }

    /// 2^128, one past `u128::MAX`, as its bytes.
    fn past_u128() -> Vec<u8> {
        let mut bytes = vec![0; 16];
        bytes.push(1);
        bytes
    }

    #[test]
    fn a_value_the_receiver_cannot_hold_is_rejected() {
        let (none, bytes) = message(vec![], Slot::NAT, |w| w.nat(&past_u128()));
        let mut d = Decoder::new(&bytes).unwrap();
        let start = d.position();
        let e = d
            .argument::<u128>(none.root(Slot::NAT).unwrap())
            .unwrap_err();
        let want = Rejection::OutOfRange {
            expected: Slot::NAT,
        };
        assert_eq!((e.position(), e.rejection()), (start, &want));
        // It decides the message.
        assert_eq!(d.finish(), Err(e));
        // `u128::MAX` is held.
        let (none, bytes) = message(vec![], Slot::NAT, |w| w.nat(&[0xff; 16]));
        let mut d = Decoder::new(&bytes).unwrap();
        assert_eq!(
            d.argument::<u128>(none.root(Slot::NAT).unwrap()),
            Ok(Some(u128::MAX))
        );
        d.finish().unwrap();
        // Below `i128::MIN`: -2^128, in two's complement.
        let mut below = vec![0; 16];
        below.push(0xff);
        let (none, bytes) = message(vec![], Slot::INT, |w| w.int(&below));
        let mut d = Decoder::new(&bytes).unwrap();
        let e = d
            .argument::<i128>(none.root(Slot::INT).unwrap())
            .unwrap_err();
        assert_eq!(
            e.rejection(),
            &Rejection::OutOfRange {
                expected: Slot::INT
            }
        );
    }

    #[test]
    fn under_an_opt_it_is_not_null() {
        let opt = vec![Composite::Opt(Slot::NAT)];
        let at = Slot::Ref(candid_types::TypeRef::new(0));
        let (table, bytes) = message(opt, at, |w| w.opt()?.nat(&past_u128()));
        let mut d = Decoder::new(&bytes).unwrap();
        let got = d.argument::<Option<u128>>(table.root(at).unwrap());
        assert_eq!(
            got.map_err(|e| e.rejection().clone()),
            Err(Rejection::OutOfRange {
                expected: Slot::NAT
            })
        );
    }

    #[test]
    fn a_narrower_representation() {
        // As `usize` reads a `nat64` on wasm32.
        let (none, bytes) = message(vec![], Slot::NAT64, |w| w.nat64(1 << 32));
        let narrow = |r: ValueReader<'_, '_>| r.fit(|r| r.nat64(), |n| u32::try_from(n).ok());
        let mut d = Decoder::new(&bytes).unwrap();
        let e = d
            .argument_with(none.root(Slot::NAT64).unwrap(), narrow)
            .unwrap_err();
        assert_eq!(
            e.rejection(),
            &Rejection::OutOfRange {
                expected: Slot::NAT64
            }
        );
        let (none, bytes) = message(vec![], Slot::NAT64, |w| w.nat64(u32::MAX.into()));
        let mut d = Decoder::new(&bytes).unwrap();
        assert_eq!(
            d.argument_with(none.root(Slot::NAT64).unwrap(), narrow),
            Ok(Some(u32::MAX))
        );
    }

    #[test]
    fn an_error_from_elsewhere_through_fit_still_rejects() {
        let (none, bytes) = message(vec![], Slot::NAT, |w| w.nat(&[5]));
        let foreign = Decoder::new(b"xxxx").unwrap_err();
        let mut d = Decoder::new(&bytes).unwrap();
        let got = d.argument_with(none.root(Slot::NAT).unwrap(), |r| {
            // The error from `fit`, dropped.
            let _ = r.fit(|_| Err::<Option<u8>, _>(foreign.clone()), Some);
            Ok(Some(()))
        });
        assert_eq!(got, Err(foreign.clone()));
        assert_eq!(d.finish(), Err(foreign));
    }

    /// A receiver that borrows for `'b` from a message that lives for `'de`, as a derived
    /// one will: its fields are read through `Decode<'de>` with only `'de: 'b` known.
    struct View<'b> {
        names: Vec<&'b str>,
        bytes: &'b [u8],
    }

    impl<'de: 'b, 'b> Decode<'de> for View<'b> {
        fn try_decode(reader: ValueReader<'_, 'de>) -> Outcome<View<'b>> {
            reader.record(|fields| {
                let Some(names) = fields.field(FieldId::new(0), Vec::<&'b str>::try_decode)? else {
                    return Ok(None);
                };
                let Some(bytes) = fields.field(FieldId::new(1), <&'b [u8]>::try_decode)? else {
                    return Ok(None);
                };
                Ok(Some(View { names, bytes }))
            })
        }
    }

    #[test]
    fn borrowed_for_less_than_the_message() {
        let r = |i| Slot::Ref(candid_types::TypeRef::new(i));
        let entries = vec![
            Composite::Vec(Slot::TEXT),
            Composite::Vec(Slot::NAT8),
            Composite::Record(vec![(FieldId::new(0), r(0)), (FieldId::new(1), r(1))]),
        ];
        let value = (vec![String::from("x"), String::from("yz")], vec![1u8, 2]);
        let (table, bytes) = message(entries, r(2), |w| value.encode(w));
        let mut d = Decoder::new(&bytes).unwrap();
        let view = d
            .argument::<View<'_>>(table.root(r(2)).unwrap())
            .unwrap()
            .unwrap();
        d.finish().unwrap();
        assert_eq!((view.names, view.bytes), (vec!["x", "yz"], &[1u8, 2][..]));
    }

    #[test]
    fn none_is_written_only_at_an_opt() {
        for slot in [Slot::NULL, Slot::RESERVED] {
            let header = Header::new(TypeTable::default(), vec![slot]).unwrap();
            let mut e = Encoder::new(&header);
            let got = None::<u8>.encode(e.argument().unwrap());
            assert_eq!(got, Err(EncodeError::NotOfType { slot, value: "opt" }));
            // As `Some` is not.
            let header = Header::new(TypeTable::default(), vec![slot]).unwrap();
            let mut e = Encoder::new(&header);
            assert!(Some(5u8).encode(e.argument().unwrap()).is_err());
        }
    }
}
