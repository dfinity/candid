//! Rust types as receivers: wherever a vector's argument has the Candid type of one of
//! the Rust types here, the message is read again with that argument read as the Rust
//! type. The answer must be `Value`'s -- the same values, the same failure, the same
//! rejection at the same byte -- with the Rust value, written at its own type and read
//! back as a `Value`, in place of `Value`'s. So each Rust type both decodes the vector and
//! encodes back.

use candid::{CandidType, Decode, Int, Nat, Principal, TypeBuilder};
use candid_binary::{DecodeError, Decoder, Encoder, Header, Limits};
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
}

impl RustType {
    fn of<R: CandidType + for<'a> Decode<'a>>() -> RustType {
        let mut types = TypeBuilder::new();
        let slot = types.add::<R>();
        RustType {
            name: core::any::type_name::<R>(),
            table: types.finish().expect("a Rust type's table is well formed"),
            slot,
            read: read_as::<R>,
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

    /// `bytes` read at `receiver`, argument `index` as this type.
    pub(crate) fn read(
        &self,
        bytes: &[u8],
        receiver: &Header,
        index: usize,
        limits: Limits,
    ) -> Answer {
        (self.read)(bytes, receiver, index, limits)
    }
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

/// `r` as a `Value`: written at its own type, and read back.
fn as_value<R: CandidType>(r: &R) -> Value {
    let mut types = TypeBuilder::new();
    let slot = types.add::<R>();
    let table = types.finish().expect("a Rust type's table is well formed");
    let mut encoder = Encoder::new(Header::new(table, vec![slot]).expect("its slot resolves"));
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
    of![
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
        Vec<Option<Nat>>,
        Box<Nat>,
    ]
}
