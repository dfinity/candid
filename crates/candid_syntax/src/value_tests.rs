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

/// Text read without types: what the `infer` vectors cannot see.
mod without_types {
    extern crate std;

    use super::*;
    use crate::read_arguments_without_types;

    fn read(text: &str) -> Result<crate::InferredArguments, ReadError> {
        read_arguments_without_types(text, &Limits::default())
    }

    #[test]
    fn types_and_values() {
        let read = read("(vec { null; opt 1 }, \"a\")").unwrap();
        assert_eq!(read.types().len(), 2);
        assert_eq!(read.types()[1], Slot::TEXT);
        let Slot::Ref(r) = read.types()[0] else {
            panic!()
        };
        let Some(&Composite::Vec(Slot::Ref(o))) = read.table().lookup(r) else {
            panic!()
        };
        assert_eq!(read.table().lookup(o), Some(&Composite::Opt(Slot::INT)));
        assert_eq!(
            read.values(),
            &[
                Value::Vec(vec![
                    Value::Null,
                    Value::Opt(alloc::boxed::Box::new(Value::Int(1.into())))
                ]),
                Value::Text("a".into()),
            ]
        );
    }

    /// A join that is undefined is rejected at the element that could not be joined.
    #[test]
    fn errors_point_at_the_element() {
        let at = |text: &'static str| {
            let span = read(text).unwrap_err().span();
            (
                read(text).unwrap_err().rejection().clone(),
                &text[span.start..span.end],
            )
        };
        assert_eq!(at("(vec { 1; 2; \"a\"; 3 })"), (Rejection::NoJoin, "\"a\""));
        assert_eq!(
            at("(vec { record { a = 1 }; record {} })"),
            (Rejection::NoJoin, "record {}")
        );
        assert_eq!(at("(vec { (1 : nat); 2 })"), (Rejection::NoJoin, "2"));
        // A blob elaborates at `vec nat8` alone, so it does not join `vec reserved`,
        // though a byte would fit `reserved`: inference rejects it, rather than choosing
        // a type that elaboration then rejects it at.
        assert_eq!(
            at("(vec { blob \"a\"; (vec {} : vec reserved) })"),
            (Rejection::NoJoin, "(vec {} : vec reserved)")
        );
        assert_eq!(
            at("(vec { vec { (1 : reserved) }; blob \"a\" })"),
            (Rejection::NoJoin, "blob \"a\"")
        );
        // An annotation's type is checked as it is inferred, and an annotation that does
        // not hold is rejected by elaboration.
        assert_eq!(at("((1 : T))").0, Rejection::UnboundName("T".into()));
        assert_eq!(at("((1 : text))").0, Rejection::NotOfType);
    }

    /// Nesting at the default depth is read without types, on a test thread's stack:
    /// inference and joins recurse no deeper than the parse.
    #[test]
    fn nesting_at_the_default_depth() {
        let depth = Limits::default().depth - 2;
        let opts = |n: usize, inner: &str| format!("{}{inner}", "opt ".repeat(n));
        assert!(
            read(&format!(
                "(vec {{ {}; {} }})",
                opts(depth, "1"),
                opts(depth - 1, "null")
            ))
            .is_ok()
        );
        let records = |inner: &str| {
            format!(
                "{}{inner}{}",
                "record { a = ".repeat(depth),
                " }".repeat(depth)
            )
        };
        assert!(read(&format!("(vec {{ {}; {} }})", records("1"), records("2"))).is_ok());
        let vecs = format!(
            "({}1{})",
            "vec { ".repeat(depth + 1),
            " }".repeat(depth + 1)
        );
        assert!(read(&vecs).is_ok());
    }

    /// The time to read `text(n)`, for two sizes eight times apart, is near eight times
    /// apart: under twenty, where quadratic would be sixty-four. Both sizes must be read,
    /// or rejected, as `expect` says.
    fn linear(expect: Result<(), Rejection>, text: impl Fn(usize) -> String) {
        let time = |n: usize| {
            let text = text(n);
            let start = std::time::Instant::now();
            let read = read(&text).map(drop).map_err(|e| e.rejection().clone());
            assert_eq!(read, expect, "at {n}");
            start.elapsed()
        };
        let small = time(2_000);
        let large = time(16_000);
        assert!(large < small * 20, "2,000: {small:?}; 16,000: {large:?}");
    }

    /// Each element of a vector costs what it is, not what the type joined so far is
    /// (Section 8): `infer.rs` joins in place, and counts the fields a record requires.
    ///
    /// Where elaboration would fill every record with the fields it lacks, which builds
    /// what [`values_are_bounded`] bounds, the first record has an optional field holding
    /// text that is not UTF-8. Every element is inferred and joined, and then elaboration
    /// stops at that text, so that the joins are what is timed.
    #[test]
    fn joins_take_linear_time() {
        let not_utf8 = Err(Rejection::NotUtf8);
        // Each variant joins one more alternative into the type.
        linear(Ok(()), |n| {
            let elements: Vec<String> = (0..n).map(|i| format!("variant {{ a{i} }}")).collect();
            format!("(vec {{ {} }})", elements.join("; "))
        });
        // A record with n optional fields, then n records without them.
        linear(not_utf8.clone(), |n| {
            let fields: Vec<String> = (0..n).map(|i| format!("a{i} = opt 1")).collect();
            format!(
                "(vec {{ record {{ z = opt \"\\ff\"; {} }}; {} }})",
                fields.join("; "),
                vec!["record {}"; n].join("; ")
            )
        });
        // The same, against a written record type: its required fields are counted once.
        // The annotation is checked before anything is elaborated, and its text stops it.
        linear(not_utf8.clone(), |n| {
            let fields: Vec<String> = (0..n).map(|i| format!("a{i} : opt nat")).collect();
            format!(
                "(vec {{ (record {{ z = opt \"\\ff\" }} : record {{ z : opt text; {} }}); {} }})",
                fields.join("; "),
                vec!["record {}"; n].join("; ")
            )
        });
        // n records each with a new optional field: the type grows by one each time.
        linear(not_utf8, |n| {
            let elements: Vec<String> = (0..n)
                .map(|i| format!("record {{ a{i} = null }}"))
                .collect();
            format!(
                "(vec {{ record {{ z = opt \"\\ff\" }}; {} }})",
                elements.join("; ")
            )
        });
    }

    /// Filling records builds values the text does not have, and [`Limits::values`] bounds
    /// them, with types or without: counted before they are built.
    #[test]
    fn values_are_bounded() {
        let n = 3_000;
        let fields: Vec<String> = (0..n).map(|i| format!("a{i} = opt 1")).collect();
        let text = format!(
            "(vec {{ record {{ {} }}; {} }})",
            fields.join("; "),
            vec!["record {}"; n].join("; ")
        );
        let start = std::time::Instant::now();
        let e = read(&text).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::TooManyValues);
        assert!(e.rejection().is_resource_limit());
        assert!(start.elapsed() < std::time::Duration::from_secs(2));
        // Within the limit, read; one value fewer, rejected. `(record { a = opt 1 })` is
        // three values: the record, the option, and the 1.
        let limits = |n| Limits::default().with_values(n);
        let read_within = |text: &str, n| read_arguments_without_types(text, &limits(n));
        assert!(read_within("(record { a = opt 1 })", 3).is_ok());
        assert_eq!(
            read_within("(record { a = opt 1 })", 2)
                .unwrap_err()
                .rejection(),
            &Rejection::TooManyValues
        );
        // `(vec { record { a = opt 1 }; record {} })`: the vector, two records, the
        // option and the 1, and the `null` that fills the second record: six.
        let filled = "(vec { record { a = opt 1 }; record {} })";
        assert!(read_within(filled, 6).is_ok());
        assert_eq!(
            read_within(filled, 5).unwrap_err().rejection(),
            &Rejection::TooManyValues
        );
        assert_eq!(
            &filled[read_within(filled, 5).unwrap_err().span().start..][..9],
            "record {}"
        );
        // A blob counts a value for each byte, as `vec { 97; 98 }` does: three values.
        assert!(read_within("(blob \"ab\")", 3).is_ok());
        assert_eq!(
            read_within("(blob \"ab\")", 2).unwrap_err().rejection(),
            &Rejection::TooManyValues
        );
        let blob = table(vec![Composite::Vec(Slot::NAT8)]);
        let blob_slot = [Slot::Ref(TypeRef::new(0))];
        for text in ["(blob \"ab\")", "(vec { 97; 98 })"] {
            assert!(read_arguments(text, &blob, &blob_slot, &limits(3)).is_ok());
            assert_eq!(
                read_arguments(text, &blob, &blob_slot, &limits(2))
                    .unwrap_err()
                    .rejection(),
                &Rejection::TooManyValues
            );
        }
        // At the receiver's types: a missing argument filled with `null` counts too.
        let t = table(vec![Composite::Opt(Slot::NAT)]);
        let at = |n| read_arguments("(1)", &t, &[Slot::NAT, OPT_NAT], &limits(n));
        assert!(at(2).is_ok());
        assert_eq!(at(1).unwrap_err().rejection(), &Rejection::TooManyValues);
        // An annotation that elaboration ignores builds nothing, and counts nothing.
        let ignored = "(1, (vec { 1; 2; 3 } : vec nat))";
        assert!(read_arguments(ignored, &t, &[Slot::NAT], &limits(1)).is_ok());
        // An annotation elaboration reaches counts what is built inside it.
        let reached = "((opt 1 : opt nat))";
        assert!(read_arguments(reached, &t, &[OPT_NAT], &limits(2)).is_ok());
        assert!(read_arguments(reached, &t, &[OPT_NAT], &limits(1)).is_err());
    }
}

/// Printing, beyond reading back, which the vectors check: how values are printed, and
/// the values no vector has.
mod printing {
    use alloc::boxed::Box;
    use alloc::string::ToString;

    use candid_types::hash_field_name;
    use candid_value::{Float32, Float64, Int, Nat, Principal, Record};

    use super::*;
    use crate::{print_arguments, print_value};

    /// `value` printed, read back at `t` as itself.
    fn reads_back(value: &Value, table: &TypeTable, t: Slot) -> String {
        let text = print_arguments(core::slice::from_ref(value));
        assert_eq!(
            read_at(&text, table, &[t]),
            Ok(vec![value.clone()]),
            "{text}"
        );
        print_value(value)
    }

    #[test]
    fn primitives() {
        let at = |v: Value, t: Slot| reads_back(&v, &table(vec![]), t);
        assert_eq!(print_arguments(&[]), "()");
        assert_eq!(at(Value::Null, Slot::NULL), "null");
        assert_eq!(at(Value::Null, Slot::RESERVED), "null");
        assert_eq!(at(Value::Bool(false), Slot::BOOL), "false");
        assert_eq!(at(Value::Nat(Nat::from(5u8)), Slot::NAT), "5");
        assert_eq!(at(Value::Int(Int::from(-5i8)), Slot::INT), "-5");
        assert_eq!(at(Value::Nat8(255), Slot::NAT8), "255");
        assert_eq!(
            at(Value::Int64(i64::MIN), Slot::INT64),
            "-9223372036854775808"
        );
        let big = "123456789012345678901234567890";
        assert_eq!(at(Value::Nat(big.parse().unwrap()), Slot::NAT), big);
        // The shortest decimal that rounds back, in each format: a `float32`'s `0.1` is
        // not a `float64`'s.
        assert_eq!(at(Value::Float32(Float32::new(0.1)), Slot::FLOAT32), "0.1");
        assert_eq!(at(Value::Float64(Float64::new(0.1)), Slot::FLOAT64), "0.1");
        assert_eq!(at(Value::Float64(Float64::new(1.0)), Slot::FLOAT64), "1.0");
        assert_eq!(
            at(Value::Float64(Float64::new(-0.0)), Slot::FLOAT64),
            "-0.0"
        );
        assert_eq!(
            at(Value::Float64(Float64::new(1e16)), Slot::FLOAT64),
            "1e16"
        );
        assert_eq!(
            at(Value::Float64(Float64::new(5e-324)), Slot::FLOAT64),
            "5e-324"
        );
        assert_eq!(
            at(Value::Float32(Float32::new(f32::MAX)), Slot::FLOAT32),
            "3.4028235e38"
        );
        assert_eq!(
            at(Value::Float32(Float32::new(f32::INFINITY)), Slot::FLOAT32),
            "1e999"
        );
        assert_eq!(
            at(
                Value::Float64(Float64::new(f64::NEG_INFINITY)),
                Slot::FLOAT64
            ),
            "-1e999"
        );
        // No literal denotes a NaN.
        assert_eq!(print_value(&Value::Float64(Float64::new(f64::NAN))), "nan");
        assert!(read("(nan)", &[Slot::FLOAT64]).is_err());
        // Control characters are escaped; every other character is as it is.
        assert_eq!(
            at(
                Value::Text("a\"\\\n\r\t\0\u{7f}\u{85}é😀".into()),
                Slot::TEXT
            ),
            "\"a\\\"\\\\\\n\\r\\t\\u{0}\\u{7f}\u{85}é😀\""
        );
        let p = Principal::management_canister();
        assert_eq!(
            at(Value::Principal(p.into()), Slot::PRINCIPAL),
            "principal \"aaaaa-aa\""
        );
    }

    #[test]
    fn composites() {
        let t = table(vec![
            Composite::Opt(Slot::Ref(TypeRef::new(1))),
            Composite::Opt(Slot::NAT),
            Composite::Vec(Slot::NAT8),
            Composite::Record(vec![]),
            Composite::Record(vec![
                (FieldId::new(0), Slot::NAT),
                (FieldId::new(1), Slot::TEXT),
            ]),
            Composite::Record(vec![(FieldId::new(1), Slot::NAT)]),
            Composite::Variant(vec![
                (FieldId::new(5), Slot::NULL),
                (FieldId::new(6), Slot::NAT),
            ]),
            Composite::Vec(Slot::NAT),
            Composite::Service(vec![]),
            Composite::Func {
                parameters: vec![],
                results: vec![],
                annotations: vec![],
            },
        ]);
        let r = |i| Slot::Ref(TypeRef::new(i));
        let nat = |n: u8| Value::Nat(Nat::from(n));
        let at = |v: Value, s: Slot| reads_back(&v, &t, s);
        assert_eq!(
            at(Value::Opt(Value::Opt(nat(1).into()).into()), r(0)),
            "opt opt 1"
        );
        assert_eq!(at(Value::Opt(Value::Null.into()), r(0)), "opt null");
        assert_eq!(
            at(Value::Blob(b"a\"\\\0\xff ~\x7f".to_vec()), r(2)),
            "blob \"a\\\"\\\\\\00\\ff ~\\7f\""
        );
        assert_eq!(at(Value::Vec(vec![nat(1), nat(2)]), r(7)), "vec { 1; 2 }");
        assert_eq!(at(Value::Vec(vec![]), r(7)), "vec {}");
        assert_eq!(at(Value::Record(Record::new()), r(3)), "record {}");
        let fields = |fs: Vec<(u32, Value)>| {
            Value::Record(
                Record::from_fields(fs.into_iter().map(|(i, v)| (FieldId::new(i), v))).unwrap(),
            )
        };
        assert_eq!(
            at(
                fields(vec![(0, nat(1)), (1, Value::Text("a".into()))]),
                r(4)
            ),
            "record { 1; \"a\" }"
        );
        // Not from 0: labelled.
        assert_eq!(at(fields(vec![(1, nat(1))]), r(5)), "record { 1 = 1 }");
        assert_eq!(
            at(Value::Variant(FieldId::new(5), Value::Null.into()), r(6)),
            "variant { 5 }"
        );
        assert_eq!(
            at(Value::Variant(FieldId::new(6), nat(0).into()), r(6)),
            "variant { 6 = 0 }"
        );
        let p = || Box::new(Principal::management_canister());
        assert_eq!(at(Value::Service(p()), r(8)), "service \"aaaaa-aa\"");
        assert_eq!(
            at(Value::Func(p(), "m".into()), r(9)),
            "func \"aaaaa-aa\".m"
        );
        // A method name that is not an identifier is quoted.
        assert_eq!(
            at(Value::Func(p(), "a b".into()), r(9)),
            "func \"aaaaa-aa\".\"a b\""
        );
        assert_eq!(
            at(Value::Func(p(), "record".into()), r(9)),
            "func \"aaaaa-aa\".\"record\""
        );
        let two = print_arguments(&[nat(1), Value::Text("x".to_string())]);
        assert_eq!(two, "(1, \"x\")");
        // A field named in the text is printed by its id.
        let named = read_at(
            "(record { a = 1 })",
            &table(vec![Composite::Record(vec![(
                hash_field_name("a"),
                Slot::NAT,
            )])]),
            &[Slot::Ref(TypeRef::new(0))],
        )
        .unwrap();
        assert_eq!(
            print_arguments(&named),
            format!("(record {{ {} = 1 }})", hash_field_name("a"))
        );
    }
}
