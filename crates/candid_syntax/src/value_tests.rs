//! What the `parse` vectors cannot see: resource limits, where an error points, which error
//! comes first, and the cost of adversarial text. The vectors say only whether text is
//! rejected, and what it means if not.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use candid_types::{Composite, FieldId, Primitive, RawTypeTable, Slot, TypeRef, TypeTable};
use candid_value::Value;

use crate::{Limits, ReadError, Rejection, read_arguments};

fn table(entries: Vec<Composite>) -> TypeTable {
    RawTypeTable::from_entries(entries).check().unwrap()
}

fn read_at(text: &str, table: &TypeTable, types: &[Slot]) -> Result<Vec<Value>, ReadError> {
    read_arguments(text, table, types, &Limits::default())
}

/// `text` at primitive types alone.
fn read(text: &str, types: &[Slot]) -> Result<Vec<Value>, ReadError> {
    read_at(text, &table(vec![]), types)
}

fn rejection(text: &str, types: &[Slot]) -> Rejection {
    read(text, types).unwrap_err().rejection().clone()
}

/// The text an error's span covers.
fn spanned<'a>(text: &'a str, table: &TypeTable, types: &[Slot]) -> &'a str {
    let span = read_at(text, table, types).unwrap_err().span();
    &text[span.start..span.end]
}

const OPT_NAT: Slot = Slot::Ref(TypeRef::new(0));

#[test]
fn values_at_their_types() {
    let t = table(vec![Composite::Opt(Slot::NAT)]);
    assert_eq!(
        read_at("(opt 5, 300, -1)", &t, &[OPT_NAT, Slot::NAT16, Slot::INT]).unwrap(),
        [
            Value::Opt(Value::Nat(5u32.into()).into()),
            Value::Nat16(300),
            Value::Int((-1).into())
        ]
    );
    // Missing arguments whose types accept `null`, and arguments past the types.
    assert_eq!(
        read_at("()", &t, &[OPT_NAT, Slot::NULL, Slot::RESERVED]).unwrap(),
        [Value::Null, Value::Null, Value::Null]
    );
    assert_eq!(
        read("(1, \"x\", true)", &[Slot::NAT]).unwrap(),
        [Value::Nat(1u32.into())]
    );
}

#[test]
fn depth_is_bounded() {
    let nested = |depth: usize| format!("({}null)", "opt ".repeat(depth));
    // `opt` nine times, and `null` inside: ten values deep.
    let mut entries = vec![];
    for i in 0..9 {
        entries.push(Composite::Opt(if i == 8 {
            Slot::NULL
        } else {
            Slot::Ref(TypeRef::new(i + 1))
        }));
    }
    let t = table(entries);
    let root = [Slot::Ref(TypeRef::new(0))];
    let limits = Limits::default().with_depth(10);
    assert!(read_arguments(&nested(9), &t, &root, &limits).is_ok());
    let e = read_arguments(&nested(10), &t, &root, &limits).unwrap_err();
    assert_eq!(e.rejection(), &Rejection::TooDeep);
    assert!(e.rejection().is_resource_limit());
    // Parentheses are a level each.
    let parenthesised = |n: usize| format!("({}null{})", "(".repeat(n), ")".repeat(n));
    assert!(read_arguments(&parenthesised(9), &t, &[Slot::NULL], &limits).is_ok());
    assert!(read_arguments(&parenthesised(10), &t, &[Slot::NULL], &limits).is_err());
    // Far past the default: rejected, not a stack overflow.
    assert_eq!(
        rejection(&nested(1_000_000), &[Slot::RESERVED]),
        Rejection::TooDeep
    );
    let records = format!(
        "({}null{})",
        "record { ".repeat(100_000),
        " }".repeat(100_000)
    );
    assert_eq!(rejection(&records, &[Slot::RESERVED]), Rejection::TooDeep);
    let vecs = format!("({}null{})", "vec { ".repeat(100_000), " }".repeat(100_000));
    assert_eq!(rejection(&vecs, &[Slot::RESERVED]), Rejection::TooDeep);
    // An annotation's type counts from the level of its value: at the top here, so `opt
    // opt null` is three deep.
    let limits = Limits::default().with_depth(2);
    let opt_null = table(vec![Composite::Opt(Slot::NULL)]);
    let at = |text: &str| read_arguments(text, &opt_null, &[Slot::Ref(TypeRef::new(0))], &limits);
    assert!(at("(opt null : opt null)").is_ok());
    assert_eq!(
        at("(null : opt opt null)").unwrap_err().rejection(),
        &Rejection::TooDeep
    );
}

#[test]
fn integers() {
    assert_eq!(rejection("(256)", &[Slot::NAT8]), Rejection::OutOfRange);
    assert_eq!(rejection("(-1)", &[Slot::NAT]), Rejection::OutOfRange);
    assert_eq!(rejection("(-129)", &[Slot::INT8]), Rejection::OutOfRange);
    assert_eq!(
        read("(-128, -0, 0x00ff)", &[Slot::INT8, Slot::NAT, Slot::NAT8]).unwrap(),
        [Value::Int8(-128), Value::Nat(0u32.into()), Value::Nat8(255)]
    );
    assert_eq!(
        read(
            "(18446744073709551615, -9223372036854775808)",
            &[Slot::NAT64, Slot::INT64]
        )
        .unwrap(),
        [Value::Nat64(u64::MAX), Value::Int64(i64::MIN)]
    );
    assert_eq!(
        rejection("(18446744073709551616)", &[Slot::NAT64]),
        Rejection::OutOfRange
    );
    // An integer is not a float, and a float not an integer.
    assert_eq!(rejection("(1)", &[Slot::FLOAT64]), Rejection::NotOfType);
    assert_eq!(rejection("(1.0)", &[Slot::NAT]), Rejection::NotOfType);
}

#[test]
fn digits_are_bounded() {
    let limits = Limits::default().with_digits(100);
    let at = |text: &str, t: Slot| read_arguments(text, &table(vec![]), &[t], &limits);
    let long = format!("({})", "9".repeat(101));
    let e = at(&long, Slot::NAT).unwrap_err();
    assert_eq!(e.rejection(), &Rejection::TooManyDigits);
    assert!(e.rejection().is_resource_limit());
    assert_eq!(
        at(&long, Slot::INT).unwrap_err().rejection(),
        &Rejection::TooManyDigits
    );
    assert!(at(&format!("({})", "9".repeat(100)), Slot::NAT).is_ok());
    // Leading zeros do not count; a negative number at `nat` is out of range whatever its
    // length; a type of fixed width needs no conversion.
    assert!(at(&format!("({}1)", "0".repeat(1000)), Slot::NAT).is_ok());
    assert_eq!(
        at(&format!("(-{})", "9".repeat(101)), Slot::NAT)
            .unwrap_err()
            .rejection(),
        &Rejection::OutOfRange
    );
    assert_eq!(
        at(&long, Slot::NAT64).unwrap_err().rejection(),
        &Rejection::OutOfRange
    );
    // A float is read by Rust's parser, in linear time, so its digits are not bounded, and
    // past either end it is decided without them.
    let float = |text: &str| at(text, Slot::FLOAT64);
    assert_eq!(
        float(&format!("({}.0e999999999)", "9".repeat(1000))).unwrap(),
        [Value::Float64(f64::INFINITY.into())]
    );
    assert_eq!(
        float(&format!("(0.{}1)", "0".repeat(100_000))).unwrap(),
        [Value::Float64(0.0.into())]
    );
    assert!(float(&format!("({}.0)", "9".repeat(100_000))).is_ok());
    // There is no hexadecimal float literal.
    assert!(matches!(
        float("(0x1p4)").unwrap_err().rejection(),
        Rejection::Expected { .. }
    ));
    assert_eq!(
        float("(0x10)").unwrap_err().rejection(),
        &Rejection::NotOfType
    );
}

#[test]
fn every_annotation_must_hold_first() {
    // An annotation in an ignored argument, at `reserved`, or in a field the type does not
    // have: each must hold.
    assert_eq!(
        rejection("(1, (2 : text))", &[Slot::NAT]),
        Rejection::NotOfType
    );
    assert_eq!(
        rejection("((2 : text))", &[Slot::RESERVED]),
        Rejection::NotOfType
    );
    let r = table(vec![Composite::record_of([])]);
    let root = [Slot::Ref(TypeRef::new(0))];
    assert_eq!(spanned("(record { a = (2 : text) })", &r, &root), "2");
    // Inside a value at `reserved`, and inside an annotation at `reserved`.
    assert_eq!(
        rejection("(opt (2 : text))", &[Slot::RESERVED]),
        Rejection::NotOfType
    );
    assert_eq!(
        rejection("((opt opt (2 : text) : reserved))", &[Slot::RESERVED]),
        Rejection::NotOfType
    );
    // Inside an annotation, in a field its type does not have.
    assert_eq!(
        spanned("((record { a = (2 : text) } : record {}))", &r, &root),
        "2"
    );
    // Annotations are checked across every argument before any is elaborated: the error
    // is the second argument's, not the first's.
    assert_eq!(
        spanned("(\"x\", (2 : text))", &table(vec![]), &[Slot::NAT]),
        "2"
    );
    // An annotation at its own type, but not the expected one.
    assert_eq!(
        rejection("((2 : nat))", &[Slot::INT]),
        Rejection::NotEquivalent
    );
    assert_eq!(
        rejection("((2 : nat))", &[Slot::RESERVED]),
        Rejection::NotEquivalent
    );
    assert_eq!(
        read("((2 : nat))", &[Slot::NAT]).unwrap(),
        [Value::Nat(2u32.into())]
    );
    // A name is unbound: there is no environment.
    assert_eq!(
        rejection("((null : t))", &[Slot::NULL]),
        Rejection::UnboundName("t".into())
    );
    // A malformed annotation.
    assert!(matches!(
        rejection(
            "((func \"aaaaa-aa\".m : func () -> (nat) oneway))",
            &[Slot::RESERVED]
        ),
        Rejection::Malformed(_)
    ));
}

#[test]
fn records_and_variants() {
    let t = table(vec![
        Composite::record_of([("a", Slot::NAT), ("b", Slot::Ref(TypeRef::new(1)))]),
        Composite::Opt(Slot::NAT),
        Composite::variant_of([("x", Slot::NULL)]),
    ]);
    let record = [Slot::Ref(TypeRef::new(0))];
    let Value::Record(r) = &read_at("(record { a = 1; c = \"ignored\" })", &t, &record).unwrap()[0]
    else {
        panic!()
    };
    assert_eq!(
        r.get(candid_types::hash_field_name("b")),
        Some(&Value::Null)
    );
    assert_eq!(r.fields().len(), 2);
    let e = read_at("(record { b = opt 1 })", &t, &record).unwrap_err();
    assert_eq!(
        e.rejection(),
        &Rejection::MissingField(candid_types::hash_field_name("a"))
    );
    assert_eq!(
        spanned("(record { b = opt 1 })", &t, &record),
        "record { b = opt 1 }"
    );
    let variant = [Slot::Ref(TypeRef::new(2))];
    assert!(read_at("(variant { x })", &t, &variant).is_ok());
    assert_eq!(
        read_at("(variant { y })", &t, &variant)
            .unwrap_err()
            .rejection(),
        &Rejection::UnknownAlternative(candid_types::hash_field_name("y"))
    );
    // A field the expression has twice, by hash and by number.
    let id = u32::from(candid_types::hash_field_name("a"));
    assert_eq!(
        rejection(
            &format!("(record {{ a = 1; {id} = 2 }})"),
            &[Slot::RESERVED]
        ),
        Rejection::DuplicateField(FieldId::from(id))
    );
}

#[test]
fn errors_point_at_their_values() {
    let none = table(vec![]);
    assert_eq!(
        spanned("(1, \"\\ff\")", &none, &[Slot::NAT, Slot::TEXT]),
        "\"\\ff\""
    );
    assert_eq!(rejection("(\"\\ff\")", &[Slot::TEXT]), Rejection::NotUtf8);
    assert_eq!(
        spanned(
            "(principal \"aaaaa-ab\")",
            &none,
            &[Slot::Primitive(Primitive::Principal)]
        ),
        "\"aaaaa-ab\""
    );
    assert_eq!(
        rejection("(principal \"aaaaa-ab\")", &[Slot::RESERVED]),
        Rejection::NotPrincipal
    );
    let long = format!("(principal \"{}\")", "a".repeat(100_000));
    assert_eq!(rejection(&long, &[Slot::RESERVED]), Rejection::NotPrincipal);
    assert_eq!(spanned("(1, 2)", &none, &[Slot::NAT, Slot::TEXT]), "2");
    // A missing argument is at the argument list.
    let e = read_at("(1) ", &none, &[Slot::NAT, Slot::NAT]).unwrap_err();
    assert_eq!(e.rejection(), &Rejection::MissingArgument(1));
    assert_eq!(spanned("(1) ", &none, &[Slot::NAT, Slot::NAT]), "(1)");
    assert!(matches!(
        rejection("(1) 2", &[Slot::NAT]),
        Rejection::Expected { .. }
    ));
    assert!(matches!(
        rejection("(variant { a; })", &[Slot::RESERVED]),
        Rejection::Expected { .. }
    ));
}

#[test]
fn references() {
    let t = table(vec![
        Composite::Service(vec![]),
        Composite::Func {
            parameters: vec![],
            results: vec![],
            annotations: vec![],
        },
    ]);
    let (service, func) = (Slot::Ref(TypeRef::new(0)), Slot::Ref(TypeRef::new(1)));
    let principal = Slot::Primitive(Primitive::Principal);
    let values = read_at(
        "(principal \"aaaaa-aa\", service \"AAAAA-AA\", func \"aaaaa-aa\".\"m n\")",
        &t,
        &[principal, service, func],
    )
    .unwrap();
    let p = candid_value::Principal::management_canister();
    assert_eq!(
        values,
        [
            Value::Principal(p.into()),
            Value::Service(p.into()),
            Value::Func(p.into(), String::from("m n"))
        ]
    );
    // The three do not mix.
    assert_eq!(
        read_at("(service \"aaaaa-aa\")", &t, &[principal])
            .unwrap_err()
            .rejection(),
        &Rejection::NotOfType
    );
    assert_eq!(
        read_at("(principal \"aaaaa-aa\")", &t, &[service])
            .unwrap_err()
            .rejection(),
        &Rejection::NotOfType
    );
}

/// A long vector of records is read in time linear in it: each field is found in the
/// type's fields by search, not by scanning.
#[test]
fn wide_records_take_linear_time() {
    let fields: Vec<String> = (0..2_000).map(|i| format!("f{i}")).collect();
    let t = table(vec![
        Composite::record_of(fields.iter().map(|f| (f.as_str(), Slot::NAT))),
        Composite::Vec(Slot::Ref(TypeRef::new(0))),
    ]);
    let record = format!(
        "record {{ {} }}",
        fields
            .iter()
            .map(|f| format!("{f} = 1"))
            .collect::<Vec<_>>()
            .join("; ")
    );
    let text = format!("(vec {{ {} }})", vec![record; 50].join("; "));
    let values = read_at(&text, &t, &[Slot::Ref(TypeRef::new(1))]).unwrap();
    let Value::Vec(records) = &values[0] else {
        panic!()
    };
    assert_eq!(records.len(), 50);
}

/// Annotations nested deep around a long vector: each is checked once, not once for each
/// annotation around it (`check_annotations` in `elaborate.rs`). 120 annotations take
/// little longer than one, where checking each afresh would take 120 times as long.
#[test]
fn nested_annotations_take_linear_time() {
    extern crate std;
    let elements = vec!["1"; 50_000].join("; ");
    let t = table(vec![Composite::Vec(Slot::NAT)]);
    let time = |depth: usize| {
        let text = format!(
            "({}vec {{ {elements} }}{})",
            "(".repeat(depth),
            " : vec nat)".repeat(depth)
        );
        let start = std::time::Instant::now();
        let values = read_at(&text, &t, &[Slot::Ref(TypeRef::new(0))]).unwrap();
        let Value::Vec(v) = &values[0] else { panic!() };
        assert_eq!(v.len(), 50_000);
        start.elapsed()
    };
    let one = time(1);
    let nested = time(120);
    assert!(
        nested < one * 10,
        "one annotation: {one:?}; 120: {nested:?}"
    );
}

/// An annotation that elaboration ignores is checked without building its value
/// (`Mode::Check` in `elaborate.rs`). `n` empty records under a record type of `n` optional
/// fields would build `n * n` fields; checked, they take time linear in the text. The
/// fields a record must give are still checked, at each record of the type, and so is
/// every element of a vector, not only the first.
#[test]
fn ignored_annotations_build_nothing() {
    extern crate std;
    let text = |n: usize, field: &str| {
        let fields: Vec<String> = (0..n).map(|i| format!("f{i} : opt nat")).collect();
        format!(
            "((vec {{ {} }} : vec record {{ {}; {field} }}))",
            vec!["record { r = 1 }"; n].join("; "),
            fields.join("; ")
        )
    };
    let time = |n: usize| {
        let text = text(n, "r : nat");
        let start = std::time::Instant::now();
        assert_eq!(read(&text, &[]).unwrap(), vec![]);
        start.elapsed()
    };
    let small = time(2_000);
    let large = time(16_000);
    assert!(
        large < small * 20,
        "2,000 records: {small:?}; 16,000: {large:?}"
    );
    let e = read(&text(10, "required : nat"), &[]).unwrap_err();
    assert_eq!(
        e.rejection(),
        &Rejection::MissingField(candid_types::hash_field_name("required"))
    );
    let e = read("((vec { 1; \"x\" } : vec nat))", &[]).unwrap_err();
    assert_eq!(e.rejection(), &Rejection::NotOfType);
}
