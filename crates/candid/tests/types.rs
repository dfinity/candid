//! Each Rust type's Candid type, checked against the type written by hand, and its values
//! written and read back at it.

use candid::{CandidType, Decode, Encode, Int, Nat, Principal, TypeBuilder, TypeKey, Value};
use candid_binary::{Decoder, EncodeError, Encoder, Header, ValueWriter};
use candid_types::{Composite, FieldId, RawTypeTable, Slot, TypeRef, TypeTable, is_equivalent};

fn r(i: usize) -> Slot {
    Slot::Ref(TypeRef::new(i))
}

/// `T`'s table and slot, from a builder of its own.
fn built<T: CandidType + ?Sized>() -> (TypeTable, Slot) {
    let mut types = TypeBuilder::new();
    let slot = types.add::<T>();
    (types.finish().unwrap(), slot)
}

/// `T`'s type is the type at `root` in a table of `entries`.
fn assert_type<T: CandidType + ?Sized>(entries: Vec<Composite>, root: Slot) {
    let (table, slot) = built::<T>();
    let want = RawTypeTable::from(entries).check().unwrap();
    assert!(
        is_equivalent(table.root(slot).unwrap(), want.root(root).unwrap()),
        "{}: built {table:?} at {slot:?}",
        core::any::type_name::<T>()
    );
}

#[test]
fn primitives() {
    assert_type::<()>(vec![], Slot::NULL);
    assert_type::<bool>(vec![], Slot::BOOL);
    assert_type::<u8>(vec![], Slot::NAT8);
    assert_type::<u16>(vec![], Slot::NAT16);
    assert_type::<u32>(vec![], Slot::NAT32);
    assert_type::<u64>(vec![], Slot::NAT64);
    assert_type::<i8>(vec![], Slot::INT8);
    assert_type::<i16>(vec![], Slot::INT16);
    assert_type::<i32>(vec![], Slot::INT32);
    assert_type::<i64>(vec![], Slot::INT64);
    assert_type::<f32>(vec![], Slot::FLOAT32);
    assert_type::<f64>(vec![], Slot::FLOAT64);
    assert_type::<u128>(vec![], Slot::NAT);
    assert_type::<i128>(vec![], Slot::INT);
    assert_type::<usize>(vec![], Slot::NAT64);
    assert_type::<isize>(vec![], Slot::INT64);
    assert_type::<str>(vec![], Slot::TEXT);
    assert_type::<String>(vec![], Slot::TEXT);
    assert_type::<&str>(vec![], Slot::TEXT);
    assert_type::<Nat>(vec![], Slot::NAT);
    assert_type::<Int>(vec![], Slot::INT);
    assert_type::<Principal>(vec![], Slot::PRINCIPAL);
}

#[test]
fn composites() {
    assert_type::<Option<u8>>(vec![Composite::Opt(Slot::NAT8)], r(0));
    assert_type::<Vec<u8>>(vec![Composite::Vec(Slot::NAT8)], r(0));
    assert_type::<[String]>(vec![Composite::Vec(Slot::TEXT)], r(0));
    assert_type::<Box<Option<bool>>>(vec![Composite::Opt(Slot::BOOL)], r(0));
    assert_type::<Option<Vec<Option<Nat>>>>(
        vec![
            Composite::Opt(r(1)),
            Composite::Vec(r(2)),
            Composite::Opt(Slot::NAT),
        ],
        r(0),
    );
    assert_type::<(u8,)>(
        vec![Composite::Record(vec![(FieldId::new(0), Slot::NAT8)])],
        r(0),
    );
    assert_type::<(String, Vec<u8>, Option<Int>)>(
        vec![
            Composite::Record(vec![
                (FieldId::new(0), Slot::TEXT),
                (FieldId::new(1), r(1)),
                (FieldId::new(2), r(2)),
            ]),
            Composite::Vec(Slot::NAT8),
            Composite::Opt(Slot::INT),
        ],
        r(0),
    );
}

#[test]
fn equal_entries_are_shared() {
    let (table, _) = built::<(Vec<u8>, Vec<u8>, Option<Vec<u8>>)>();
    // `vec nat8` once, `opt vec nat8`, and the record.
    assert_eq!(table.len(), 3);
    // Two arguments in one builder share too.
    let mut types = TypeBuilder::new();
    let a = types.add::<Vec<Option<u8>>>();
    let b = types.add::<Vec<Option<u8>>>();
    assert_eq!((a, types.finish().unwrap().len()), (b, 2));
}

/// `type List = record { head : nat8; tail : opt List }`, written by hand as the derive
/// will write it.
#[derive(Debug, PartialEq)]
struct List {
    head: u8,
    tail: Option<Box<List>>,
}

const HEAD: FieldId = candid_types::hash_field_name("head");
const TAIL: FieldId = candid_types::hash_field_name("tail");

impl CandidType for List {
    fn intern_type(types: &mut TypeBuilder) -> Slot {
        let key = TypeKey::new(concat!(module_path!(), "::List"), vec![]);
        types.named(key, |types| {
            let mut fields = vec![
                (HEAD, u8::intern_type(types)),
                (TAIL, Option::<Box<List>>::intern_type(types)),
            ];
            fields.sort();
            Composite::Record(fields)
        })
    }
}

impl Encode for List {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        let mut fields = writer.record()?;
        // In the order of their ids.
        assert!(HEAD < TAIL);
        self.head.encode(fields.field(HEAD)?)?;
        self.tail.encode(fields.field(TAIL)?)?;
        fields.finish()
    }
}

impl<'a> Decode<'a> for List {
    fn try_decode(
        reader: candid_binary::ValueReader<'_, 'a>,
    ) -> Result<Option<List>, candid_binary::DecodeError> {
        reader.record(|fields| {
            let Some(head) = fields.field(HEAD, u8::try_decode)? else {
                return Ok(None);
            };
            let Some(tail) = fields.field(TAIL, Option::<Box<List>>::try_decode)? else {
                return Ok(None);
            };
            Ok(Some(List { head, tail }))
        })
    }
}

#[test]
fn a_recursive_type() {
    let list = vec![
        Composite::Record(vec![(HEAD, Slot::NAT8), (TAIL, r(1))]),
        Composite::Opt(r(0)),
    ];
    assert_type::<List>(list.clone(), r(0));
    // The same, however it is laid out: here, in one entry fewer than built.
    let unrolled = vec![
        Composite::Record(vec![(HEAD, Slot::NAT8), (TAIL, r(1))]),
        Composite::Opt(r(2)),
        Composite::Record(vec![(HEAD, Slot::NAT8), (TAIL, r(1))]),
    ];
    assert_type::<List>(unrolled, r(0));
    // Not the same as one with another head.
    let other = vec![
        Composite::Record(vec![(HEAD, Slot::NAT16), (TAIL, r(1))]),
        Composite::Opt(r(0)),
    ];
    let (table, slot) = built::<List>();
    let other = RawTypeTable::from(other).check().unwrap();
    assert!(!is_equivalent(
        table.root(slot).unwrap(),
        other.root(r(0)).unwrap()
    ));
    // Interned after other types, it is still the same type.
    let mut types = TypeBuilder::new();
    types.add::<(String, Option<u8>)>();
    let slot = types.add::<List>();
    let table = types.finish().unwrap();
    let want = RawTypeTable::from(list).check().unwrap();
    assert!(is_equivalent(
        table.root(slot).unwrap(),
        want.root(r(0)).unwrap()
    ));
}

/// `type Node<T> = record { 0 : T; 1 : opt Node<T> }`: a key with an argument.
#[expect(dead_code, reason = "only its type is asked for")]
struct Node<T>(T, Option<Box<Node<T>>>);

impl<T: CandidType> CandidType for Node<T> {
    fn intern_type(types: &mut TypeBuilder) -> Slot {
        let key = TypeKey::new(
            concat!(module_path!(), "::Node"),
            vec![T::intern_type(types)],
        );
        types.named(key, |types| {
            let fields = vec![
                (FieldId::new(0), T::intern_type(types)),
                (FieldId::new(1), Option::<Box<Node<T>>>::intern_type(types)),
            ];
            Composite::Record(fields)
        })
    }
}

impl<T: Encode> Encode for Node<T> {
    fn encode(&self, _: ValueWriter<'_>) -> Result<(), EncodeError> {
        unimplemented!("only its type is asked for")
    }
}

#[test]
fn a_generic_type_has_an_entry_for_each_argument() {
    let mut types = TypeBuilder::new();
    let a = types.add::<Node<u8>>();
    let b = types.add::<Node<u16>>();
    let c = types.add::<Node<u8>>();
    assert_ne!(a, b);
    assert_eq!(a, c);
    // Each is the record and its `opt`.
    assert_eq!(types.finish().unwrap().len(), 4);
}

/// `v`, written at its own type as the one argument of a message.
fn message<T: CandidType>(v: &T) -> Vec<u8> {
    let (table, slot) = built::<T>();
    let header = Header::new(table, vec![slot]).unwrap();
    let mut encoder = Encoder::new(&header);
    v.encode(encoder.argument().unwrap()).unwrap();
    encoder.finish().unwrap()
}

/// The one argument of `bytes`, read as a `T`.
fn read<'a, T: CandidType + Decode<'a>>(bytes: &'a [u8]) -> T {
    let (table, slot) = built::<T>();
    let mut decoder = Decoder::new(bytes).unwrap();
    let v = decoder.argument::<T>(table.root(slot).unwrap()).unwrap();
    decoder.finish().unwrap();
    v.unwrap()
}

fn round_trip<T: CandidType + for<'a> Decode<'a> + PartialEq + core::fmt::Debug>(v: T) {
    assert_eq!(read::<T>(&message(&v)), v);
}

#[test]
fn values_come_back() {
    round_trip(());
    round_trip(true);
    round_trip(u8::MAX);
    round_trip(u16::MAX);
    round_trip(u32::MAX);
    round_trip(u64::MAX);
    round_trip(i8::MIN);
    round_trip(i16::MIN);
    round_trip(i32::MIN);
    round_trip(i64::MIN);
    round_trip(u128::MAX);
    round_trip(i128::MIN);
    round_trip(usize::MAX);
    round_trip(isize::MIN);
    round_trip(1.5f32);
    round_trip(-0.25f64);
    round_trip(String::from("héllo"));
    round_trip(Nat::from_le_bytes(&[0xff; 20]));
    round_trip(Int::from_le_bytes(&[0x80; 20]));
    round_trip(Principal::from_slice(&[1, 2, 3]));
    round_trip(Some(Some(5u8)));
    round_trip(Some(None::<u8>));
    round_trip(None::<Option<u8>>);
    round_trip(vec![1u8, 2, 3]);
    round_trip(Vec::<u8>::new());
    round_trip(vec![vec![String::from("a")], vec![]]);
    round_trip(Box::new(7u32));
    round_trip((1u8, String::from("b"), vec![Some(2i64)]));
    round_trip(List {
        head: 1,
        tail: Some(Box::new(List {
            head: 2,
            tail: None,
        })),
    });
}

#[test]
fn text_and_blobs_are_borrowed() {
    let bytes = message(&(String::from("text"), vec![1u8, 2]));
    let (text, blob) = read::<(&str, &[u8])>(&bytes);
    assert_eq!((text, blob), ("text", &[1u8, 2][..]));
    // Borrowed from the message, not copied.
    let within = |p: *const u8| bytes.as_ptr_range().contains(&p);
    assert!(within(text.as_ptr()) && within(blob.as_ptr()));
}

#[test]
fn a_blob_is_the_bytes_of_its_elements() {
    // `Vec<u8>` writes a blob; `Value::Vec` writes each `nat8`.
    let elements = Value::Vec((0..=255u8).map(Value::Nat8).collect());
    let (table, slot) = built::<Vec<u8>>();
    let header = Header::new(table, vec![slot]).unwrap();
    let mut encoder = Encoder::new(&header);
    elements.encode(encoder.argument().unwrap()).unwrap();
    let one_by_one = encoder.finish().unwrap();
    assert_eq!(message(&(0..=255u8).collect::<Vec<u8>>()), one_by_one);
}
