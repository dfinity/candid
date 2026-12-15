//! `#[derive(CandidType)]`: each derived type's Candid type, checked against the type
//! written by hand, and its values written and read back at it.

use candid::{CandidType, Decode, Encode, Nat, TypeBuilder};
use candid_binary::{
    DecodeError, Decoder, EncodeError, Encoder, Header, Rejection, ValueReader, ValueWriter,
};
use candid_types::{
    Composite, FieldId, RawTypeTable, Slot, TypeRef, TypeTable, hash_field_name, is_equivalent,
};

fn r(i: usize) -> Slot {
    Slot::Ref(TypeRef::new(i))
}

fn id(name: &str) -> FieldId {
    hash_field_name(name)
}

/// A record of `fields`, by name, in ascending id.
fn record(fields: &[(&str, Slot)]) -> Composite {
    Composite::record_of(fields.iter().copied())
}

/// A variant of `alternatives`, by name, in ascending id.
fn variant(alternatives: &[(&str, Slot)]) -> Composite {
    let mut all: Vec<_> = alternatives.iter().map(|&(n, t)| (id(n), t)).collect();
    all.sort();
    Composite::Variant(all)
}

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

/// `v`, written at its own type as the one argument of a message.
fn message<T: CandidType>(v: &T) -> Vec<u8> {
    let (table, slot) = built::<T>();
    let header = Header::new(table, vec![slot]).unwrap();
    let mut encoder = Encoder::new(&header);
    v.encode(encoder.argument().unwrap()).unwrap();
    encoder.finish().unwrap()
}

/// The one argument of `bytes`, read as a `T`: `None` if it does not coerce.
fn read<'a, T: CandidType + Decode<'a>>(bytes: &'a [u8]) -> Result<Option<T>, DecodeError> {
    let (table, slot) = built::<T>();
    let mut decoder = Decoder::new(bytes)?;
    let v = decoder.argument::<T>(table.root(slot).unwrap())?;
    decoder.finish()?;
    Ok(v)
}

fn round_trip<T: CandidType + for<'a> Decode<'a> + PartialEq + core::fmt::Debug>(v: T) {
    assert_eq!(read::<T>(&message(&v)).unwrap(), Some(v));
}

#[derive(CandidType, Debug, PartialEq)]
struct Named {
    a: Nat,
    b: String,
    #[candid(rename = "renamed")]
    c: bool,
    r#type: u8,
}

#[derive(CandidType, Debug, PartialEq)]
struct Pair(u8, String);

#[derive(CandidType, Debug, PartialEq)]
struct Newtype(Vec<u8>);

#[derive(CandidType, Debug, PartialEq)]
struct Unit;

#[derive(CandidType, Debug, PartialEq)]
struct Empty {}

#[test]
fn structs() {
    assert_type::<Named>(
        vec![record(&[
            ("a", Slot::NAT),
            ("b", Slot::TEXT),
            ("renamed", Slot::BOOL),
            ("type", Slot::NAT8),
        ])],
        r(0),
    );
    assert_type::<Pair>(
        vec![Composite::Record(vec![
            (FieldId::new(0), Slot::NAT8),
            (FieldId::new(1), Slot::TEXT),
        ])],
        r(0),
    );
    assert_type::<Newtype>(vec![Composite::Vec(Slot::NAT8)], r(0));
    assert_type::<Unit>(vec![], Slot::NULL);
    assert_type::<Empty>(vec![Composite::Record(vec![])], r(0));
}

#[derive(CandidType, Debug, PartialEq)]
enum Shapes {
    Unit,
    Newtype(Nat),
    Pair(u8, bool),
    Named {
        x: String,
        #[candid(rename = "why")]
        y: Option<u8>,
    },
    #[candid(rename = "renamed")]
    Other,
}

#[derive(CandidType, Debug, PartialEq)]
enum Never {}

#[test]
fn enums() {
    assert_type::<Shapes>(
        vec![
            variant(&[
                ("Unit", Slot::NULL),
                ("Newtype", Slot::NAT),
                ("Pair", r(1)),
                ("Named", r(2)),
                ("renamed", Slot::NULL),
            ]),
            Composite::Record(vec![
                (FieldId::new(0), Slot::NAT8),
                (FieldId::new(1), Slot::BOOL),
            ]),
            record(&[("x", Slot::TEXT), ("why", r(3))]),
            Composite::Opt(Slot::NAT8),
        ],
        r(0),
    );
    assert_type::<Never>(vec![Composite::Variant(vec![])], r(0));
}

/// `type List = record { head : nat8; tail : opt List }`.
#[derive(CandidType, Debug, PartialEq)]
struct List {
    head: u8,
    tail: Option<Box<List>>,
}

/// `type Tree = vec Tree`: a newtype that refers to itself.
#[derive(CandidType, Debug, PartialEq)]
struct Tree(Vec<Tree>);

/// A newtype that refers to itself only through another type.
#[derive(CandidType, Debug, PartialEq)]
struct Wrapper(Option<Box<Outer>>);

#[derive(CandidType, Debug, PartialEq)]
struct Outer {
    inner: Wrapper,
}

#[test]
fn recursive_types() {
    assert_type::<List>(
        vec![
            record(&[("head", Slot::NAT8), ("tail", r(1))]),
            Composite::Opt(r(0)),
        ],
        r(0),
    );
    assert_type::<Tree>(vec![Composite::Vec(r(0))], r(0));
    // `opt record { inner : <itself> }`, from either end.
    let entries = vec![Composite::Opt(r(1)), record(&[("inner", r(0))])];
    assert_type::<Wrapper>(entries.clone(), r(0));
    assert_type::<Outer>(entries, r(1));
    // A newtype not reached from inside itself has no entry of its own.
    let (table, _) = built::<Newtype>();
    assert_eq!(table.len(), 1);
}

#[derive(CandidType, Debug, PartialEq)]
struct Loop(Box<Loop>);

#[test]
#[should_panic(expected = "only itself")]
fn a_type_that_is_only_itself_has_no_candid_type() {
    built::<Loop>();
}

#[derive(CandidType, Debug, PartialEq)]
struct Node<T> {
    value: T,
    next: Option<Box<Node<T>>>,
}

#[test]
fn a_generic_type_has_an_entry_for_each_argument() {
    assert_type::<Node<u8>>(
        vec![
            record(&[("value", Slot::NAT8), ("next", r(1))]),
            Composite::Opt(r(0)),
        ],
        r(0),
    );
    let mut types = TypeBuilder::new();
    let a = types.add::<Node<u8>>();
    let b = types.add::<Node<u16>>();
    let c = types.add::<Node<u8>>();
    assert_ne!(a, b);
    assert_eq!(a, c);
}

/// Two types of one name, in two functions of one module.
fn first() -> Slot {
    #[derive(CandidType)]
    struct Local {
        a: u8,
    }
    let mut types = TypeBuilder::new();
    types.add::<(Local, second::Local)>();
    let first = types.add::<Local>();
    let second = types.add::<second::Local>();
    assert_ne!(first, second);
    first
}

mod second {
    use candid::CandidType;
    #[derive(CandidType)]
    pub(super) struct Local {
        pub(super) b: String,
    }
}

fn local_in_another_function() -> (TypeTable, Slot) {
    #[derive(CandidType)]
    struct Local {
        c: bool,
    }
    built::<Local>()
}

#[test]
fn types_of_one_name_in_two_functions_have_two_entries() {
    first();
    // Same module path and name as `first`'s `Local`; another type.
    let (table, slot) = local_in_another_function();
    let want = RawTypeTable::from(vec![record(&[("c", Slot::BOOL)])])
        .check()
        .unwrap();
    assert!(is_equivalent(
        table.root(slot).unwrap(),
        want.root(r(0)).unwrap()
    ));
    let mut types = TypeBuilder::new();
    let mut slots = Vec::new();
    fn add_in_fn_a(types: &mut TypeBuilder) -> Slot {
        #[derive(CandidType)]
        struct Same {
            a: u8,
        }
        types.add::<Same>()
    }
    fn add_in_fn_b(types: &mut TypeBuilder) -> Slot {
        #[derive(CandidType)]
        struct Same {
            b: u8,
        }
        types.add::<Same>()
    }
    slots.push(add_in_fn_a(&mut types));
    slots.push(add_in_fn_b(&mut types));
    assert_ne!(slots[0], slots[1]);
    assert_eq!(types.finish().unwrap().len(), 2);
}

/// Text and blobs borrowed from the message.
#[derive(CandidType, Debug, PartialEq)]
struct View<'b> {
    text: &'b str,
    bytes: &'b [u8],
}

#[test]
fn a_derived_type_borrows_from_the_message() {
    let owned = (String::from("hello"), vec![1u8, 2, 3]);
    let bytes = message(&View {
        text: &owned.0,
        bytes: &owned.1,
    });
    let view = read::<View<'_>>(&bytes).unwrap().unwrap();
    assert_eq!(view.text, "hello");
    assert_eq!(view.bytes, [1, 2, 3]);
    let range = bytes.as_ptr_range();
    assert!(range.contains(&view.text.as_ptr()));
    assert!(range.contains(&view.bytes.as_ptr()));
}

/// Two lifetimes, each borrowed from the message.
#[derive(CandidType, Debug, PartialEq)]
struct Borrows<'x, 'y> {
    x: &'x str,
    y: &'y [u8],
}

#[test]
fn a_derived_type_with_two_lifetimes() {
    let bytes = message(&Borrows { x: "a", y: &[1] });
    assert_eq!(
        read::<Borrows<'_, '_>>(&bytes).unwrap(),
        Some(Borrows { x: "a", y: &[1] })
    );
}

/// A field borrowed for `'static`, which only a `'static` message can lend.
#[derive(CandidType, Debug, PartialEq)]
struct Label(&'static str);

/// `'static` among the type's own lifetimes, in a record.
#[derive(CandidType, Debug, PartialEq)]
struct Labels<'b> {
    mine: &'b str,
    fixed: &'static [u8],
}

#[test]
fn a_field_borrowed_for_static() {
    let bytes: &'static [u8] = Box::leak(message(&Label("a")).into_boxed_slice());
    assert_eq!(read::<Label>(bytes).unwrap(), Some(Label("a")));
    let bytes: &'static [u8] = Box::leak(
        message(&Labels {
            mine: "m",
            fixed: &[1],
        })
        .into_boxed_slice(),
    );
    assert_eq!(
        read::<Labels<'_>>(bytes).unwrap(),
        Some(Labels {
            mine: "m",
            fixed: &[1]
        })
    );
}

/// A lifetime of the name the derive would give the message's.
#[derive(CandidType, Debug, PartialEq)]
struct Clash<'__message> {
    text: &'__message str,
}

#[test]
fn a_lifetime_of_the_message_lifetime_name() {
    let bytes = message(&Clash { text: "a" });
    assert_eq!(
        read::<Clash<'_>>(&bytes).unwrap(),
        Some(Clash { text: "a" })
    );
}

/// The derive's lifetime name, bound by a `for<...>` in a where clause.
#[derive(CandidType, Debug, PartialEq)]
struct Bound<T>
where
    for<'__message> &'__message T: core::fmt::Debug,
{
    value: T,
}

#[test]
fn a_bound_lifetime_of_the_message_lifetime_name() {
    round_trip(Bound { value: 5u8 });
}

/// `G<T>` is `nat` whatever `T` is, through an adapter.
#[derive(CandidType)]
struct G<T>(#[candid(with = "as_nat")] core::marker::PhantomData<T>);

mod as_nat {
    use super::*;
    use core::marker::PhantomData;

    pub(super) fn intern_type(_: &mut TypeBuilder) -> Slot {
        Slot::NAT
    }

    pub(super) fn encode<T>(
        _: &PhantomData<T>,
        writer: ValueWriter<'_>,
    ) -> Result<(), EncodeError> {
        Nat::from(0u8).encode(writer)
    }

    pub(super) fn try_decode<T>(
        reader: ValueReader<'_, '_>,
    ) -> Result<Option<PhantomData<T>>, DecodeError> {
        Ok(Nat::try_decode(reader)?.map(|_| PhantomData))
    }
}

/// Refers to itself only through `G`'s key, not its type.
#[derive(CandidType)]
struct W(G<W>);

#[test]
fn a_newtype_named_in_a_key_but_not_its_type() {
    assert_type::<W>(vec![], Slot::NAT);
}

/// `nat`, through `G`, whose key names `Holder`, which holds this type: built inside
/// this type's build, `Holder` refers to it before it is known to be a primitive.
#[derive(CandidType)]
struct Primitive(G<Holder>);

/// `record { held : nat }`.
#[derive(CandidType)]
struct Holder {
    held: Primitive,
}

#[test]
fn a_newtype_that_is_a_primitive_held_by_a_type_built_in_its_key() {
    let holder = vec![record(&[("held", Slot::NAT)])];
    assert_type::<Primitive>(vec![], Slot::NAT);
    assert_type::<Holder>(holder.clone(), r(0));
    // In one builder, from either end.
    for primitive_first in [true, false] {
        let mut types = TypeBuilder::new();
        let (p, h) = if primitive_first {
            let p = types.add::<Primitive>();
            (p, types.add::<Holder>())
        } else {
            let h = types.add::<Holder>();
            (types.add::<Primitive>(), h)
        };
        assert_eq!(p, Slot::NAT);
        let table = types.finish().unwrap();
        let want = RawTypeTable::from(holder.clone()).check().unwrap();
        assert!(
            is_equivalent(table.root(h).unwrap(), want.root(r(0)).unwrap()),
            "{table:?}"
        );
    }
}

/// `Back<T>` is `Ahead`, whatever `T` is, through an adapter.
#[derive(CandidType)]
struct Back<T>(#[candid(with = "as_ahead")] core::marker::PhantomData<T>);

mod as_ahead {
    use super::*;
    use core::marker::PhantomData;

    pub(super) fn intern_type(types: &mut TypeBuilder) -> Slot {
        types.add::<Ahead>()
    }

    pub(super) fn encode<T>(_: &PhantomData<T>, _: ValueWriter<'_>) -> Result<(), EncodeError> {
        unimplemented!("only the type is asked for")
    }

    pub(super) fn try_decode<T>(
        _: ValueReader<'_, '_>,
    ) -> Result<Option<PhantomData<T>>, DecodeError> {
        unimplemented!("only the type is asked for")
    }
}

/// `record { inner : opt Ahead }`.
#[derive(CandidType)]
struct Ahead {
    inner: Option<Behind>,
}

/// `Ahead`, through `Back`, whose key names `Behind`: reached from inside `Ahead`'s
/// build, it is a copy of an entry not complete yet.
#[derive(CandidType)]
struct Behind(Back<Behind>);

#[test]
fn a_newtype_of_a_type_still_being_built() {
    let entries = vec![record(&[("inner", r(1))]), Composite::Opt(r(0))];
    assert_type::<Ahead>(entries.clone(), r(0));
    assert_type::<Behind>(entries, r(0));
}

/// `T`'s type, with no identity: a derived type with it as an argument is keyed by its
/// arguments' slots, so that the cases above are built by path too.
struct Opaque<T>(core::marker::PhantomData<T>);

impl<T: CandidType> CandidType for Opaque<T> {
    fn intern_type(types: &mut TypeBuilder) -> Slot {
        T::intern_type(types)
    }
}

impl<T> Encode for Opaque<T> {
    fn encode(&self, _: ValueWriter<'_>) -> Result<(), EncodeError> {
        unimplemented!("only the type is asked for")
    }
}

impl<T> Decode<'_> for Opaque<T> {
    fn try_decode(_: ValueReader<'_, '_>) -> Result<Option<Self>, DecodeError> {
        unimplemented!("only the type is asked for")
    }
}

/// `W`, by path.
#[derive(CandidType)]
struct WByPath(G<Opaque<WByPath>>);

/// `Primitive` and `Holder`, by path.
#[derive(CandidType)]
struct PrimitiveByPath(G<Opaque<HolderByPath>>);

#[derive(CandidType)]
struct HolderByPath {
    held: PrimitiveByPath,
}

/// `Ahead` and `Behind`, by path.
#[derive(CandidType)]
struct AheadByPath {
    inner: Option<BehindByPath>,
}

#[derive(CandidType)]
struct BehindByPath(BackByPath<Opaque<BehindByPath>>);

/// `AheadByPath`, whatever `T` is.
struct BackByPath<T>(core::marker::PhantomData<T>);

impl<T> CandidType for BackByPath<T> {
    fn intern_type(types: &mut TypeBuilder) -> Slot {
        types.add::<AheadByPath>()
    }
}

impl<T> Encode for BackByPath<T> {
    fn encode(&self, _: ValueWriter<'_>) -> Result<(), EncodeError> {
        unimplemented!("only the type is asked for")
    }
}

impl<T> Decode<'_> for BackByPath<T> {
    fn try_decode(_: ValueReader<'_, '_>) -> Result<Option<Self>, DecodeError> {
        unimplemented!("only the type is asked for")
    }
}

#[test]
fn an_argument_with_no_identity_keys_by_path() {
    assert!(<G<Opaque<u8>> as CandidType>::IDENTITY.is_none());
    assert!(<G<u8> as CandidType>::IDENTITY.is_some());
    assert_type::<WByPath>(vec![], Slot::NAT);
    let holder = vec![record(&[("held", Slot::NAT)])];
    assert_type::<PrimitiveByPath>(vec![], Slot::NAT);
    assert_type::<HolderByPath>(holder.clone(), r(0));
    for primitive_first in [true, false] {
        let mut types = TypeBuilder::new();
        let (p, h) = if primitive_first {
            let p = types.add::<PrimitiveByPath>();
            (p, types.add::<HolderByPath>())
        } else {
            let h = types.add::<HolderByPath>();
            (types.add::<PrimitiveByPath>(), h)
        };
        assert_eq!(p, Slot::NAT);
        let table = types.finish().unwrap();
        let want = RawTypeTable::from(holder.clone()).check().unwrap();
        assert!(is_equivalent(
            table.root(h).unwrap(),
            want.root(r(0)).unwrap()
        ));
    }
    let entries = vec![record(&[("inner", r(1))]), Composite::Opt(r(0))];
    assert_type::<AheadByPath>(entries.clone(), r(0));
    assert_type::<BehindByPath>(entries, r(0));
    // By path, `Node<A>` and `Node<B>` are one key when `A` and `B` have one slot.
    let mut types = TypeBuilder::new();
    assert_eq!(
        types.add::<Node<Opaque<u8>>>(),
        types.add::<Node<Opaque<Opaque<u8>>>>()
    );
}

/// Two arguments, each a `T` -- nested, a type whose arguments repeat.
#[derive(CandidType)]
struct Branch<L, R> {
    left: Option<Box<L>>,
    right: Option<Box<R>>,
}

std::thread_local! {
    static LEAF_BUILDS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// `nat8`, counting the times its type is asked for.
struct Leaf;

impl CandidType for Leaf {
    const IDENTITY: Option<candid::TypeIdentity> = Some(candid::TypeIdentity::of("Leaf"));

    fn intern_type(types: &mut TypeBuilder) -> Slot {
        LEAF_BUILDS.with(|n| n.set(n.get() + 1));
        u8::intern_type(types)
    }
}

impl Encode for Leaf {
    fn encode(&self, _: ValueWriter<'_>) -> Result<(), EncodeError> {
        unimplemented!("only the type is asked for")
    }
}

type B1 = Branch<Leaf, Leaf>;
type B2 = Branch<B1, B1>;
type B3 = Branch<B2, B2>;
type B4 = Branch<B3, B3>;
type B5 = Branch<B4, B4>;
type B6 = Branch<B5, B5>;
type B7 = Branch<B6, B6>;
type B8 = Branch<B7, B7>;
type B9 = Branch<B8, B8>;
type B10 = Branch<B9, B9>;
type B11 = Branch<B10, B10>;
type B12 = Branch<B11, B11>;
type B13 = Branch<B12, B12>;
type B14 = Branch<B13, B13>;
type B15 = Branch<B14, B14>;
type B16 = Branch<B15, B15>;

#[test]
fn a_type_is_found_before_its_arguments_are_built() {
    LEAF_BUILDS.with(|n| n.set(0));
    let (table, _) = built::<B16>();
    // Each level's record and its `opt`.
    assert_eq!(table.len(), 32);
    // `B1` is built once, and builds its two `Leaf`s. By path, each lookup builds its
    // arguments first, and `B1` is built 2^15 times.
    assert_eq!(LEAF_BUILDS.with(|n| n.get()), 2);
}

/// A foreign type: a duration, as its seconds in a `nat64`.
mod seconds {
    use super::*;
    use std::time::Duration;

    pub(super) fn intern_type(types: &mut TypeBuilder) -> Slot {
        u64::intern_type(types)
    }

    pub(super) fn encode(d: &Duration, writer: ValueWriter<'_>) -> Result<(), EncodeError> {
        d.as_secs().encode(writer)
    }

    pub(super) fn try_decode(reader: ValueReader<'_, '_>) -> Result<Option<Duration>, DecodeError> {
        Ok(u64::try_decode(reader)?.map(Duration::from_secs))
    }
}

#[derive(CandidType, Debug, PartialEq)]
struct Timeout {
    #[candid(with = "seconds")]
    after: std::time::Duration,
}

#[test]
fn a_field_with_an_adapter() {
    assert_type::<Timeout>(vec![record(&[("after", Slot::NAT64)])], r(0));
    round_trip(Timeout {
        after: std::time::Duration::from_secs(90),
    });
}

mod renamed_crate {
    use candid as elsewhere;

    #[derive(elsewhere::CandidType, Debug, PartialEq)]
    #[candid(crate = "elsewhere")]
    pub(super) struct Somewhere {
        pub(super) a: u8,
    }
}

#[test]
fn values_come_back() {
    round_trip(Named {
        a: Nat::from(7u8),
        b: "x".into(),
        c: true,
        r#type: 3,
    });
    round_trip(Pair(1, "y".into()));
    round_trip(Newtype(vec![1, 2]));
    round_trip(Unit);
    round_trip(Empty {});
    round_trip(Shapes::Unit);
    round_trip(Shapes::Newtype(Nat::from(5u8)));
    round_trip(Shapes::Pair(2, false));
    round_trip(Shapes::Named {
        x: "z".into(),
        y: Some(9),
    });
    round_trip(Shapes::Other);
    round_trip(List {
        head: 1,
        tail: Some(Box::new(List {
            head: 2,
            tail: None,
        })),
    });
    round_trip(Tree(vec![Tree(vec![]), Tree(vec![Tree(vec![])])]));
    round_trip(Outer {
        inner: Wrapper(Some(Box::new(Outer {
            inner: Wrapper(None),
        }))),
    });
    round_trip(Node {
        value: 5u16,
        next: None,
    });
    round_trip(renamed_crate::Somewhere { a: 4 });
}

#[derive(CandidType, Debug, PartialEq)]
struct Fewer {
    a: Nat,
}

#[derive(CandidType, Debug, PartialEq)]
struct More {
    a: Nat,
    b: String,
    d: Option<u8>,
}

#[derive(CandidType, Debug, PartialEq)]
struct Missing {
    a: Nat,
    z: u8,
}

#[test]
fn a_derived_type_reads_another_type_by_coercion() {
    let bytes = message(&Named {
        a: Nat::from(7u8),
        b: "x".into(),
        c: true,
        r#type: 3,
    });
    assert_eq!(
        read::<Fewer>(&bytes).unwrap(),
        Some(Fewer { a: Nat::from(7u8) })
    );
    // A field the sender lacks is `null` if its type accepts it.
    assert_eq!(
        read::<More>(&bytes).unwrap(),
        Some(More {
            a: Nat::from(7u8),
            b: "x".into(),
            d: None,
        })
    );
    // And fails otherwise.
    assert_eq!(read::<Missing>(&bytes).unwrap(), None);
}

#[derive(CandidType, Debug, PartialEq)]
enum Two {
    A,
    B,
}

#[derive(CandidType, Debug, PartialEq)]
enum Three {
    A,
    B,
    C,
}

#[test]
fn an_enum_read_at_a_type_with_another_alternative_is_a_receiver_mismatch() {
    let bytes = message(&Three::C);
    let (table, slot) = built::<Three>();
    let mut decoder = Decoder::new(&bytes).unwrap();
    let e = decoder
        .argument::<Two>(table.root(slot).unwrap())
        .unwrap_err();
    assert!(
        matches!(e.rejection(), Rejection::ReceiverMismatch { .. }),
        "{e:?}"
    );
    // At its own type, the alternative it lacks fails, as Candid's coercion has it.
    assert_eq!(read::<Two>(&bytes).unwrap(), None);
    assert_eq!(read::<Two>(&message(&Three::B)).unwrap(), Some(Two::B));
}
