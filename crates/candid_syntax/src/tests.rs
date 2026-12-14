//! What the conformance vectors cannot see: resource limits, where an error points, which
//! error comes first, and the cost of long chains of names. The vectors say only whether a
//! description is rejected, and what it means if not.

use alloc::format;
use alloc::string::String;
use alloc::vec;

use candid_types::{Composite, FieldId, Malformation, Primitive, Slot, TypeRef, hash_field_name};

use crate::{Limits, ReadError, Rejection, ServiceDeclaration, Span, read_description};

fn read(text: &str) -> Result<crate::Interface, ReadError> {
    read_description(text, &Limits::default())
}

fn rejection(text: &str) -> Rejection {
    read(text).unwrap_err().rejection().clone()
}

/// The text an error's span covers.
fn spanned(text: &str) -> &str {
    let span = read(text).unwrap_err().span();
    &text[span.start..span.end]
}

#[test]
fn a_recursive_type_is_a_cycle_in_the_table() {
    let interface =
        read("type list = opt record { head : nat; tail : list }; type l = list;").unwrap();
    let list = interface.get("list").unwrap();
    assert_eq!(list.slot(), Slot::Ref(TypeRef::new(0)));
    assert_eq!(interface.get("l").unwrap().slot(), list.slot());
    let Some(Composite::Opt(record)) = list.composite() else {
        panic!()
    };
    let record = interface.table().root(*record).unwrap();
    let Some(Composite::Record(fields)) = record.composite() else {
        panic!()
    };
    assert!(fields.contains(&(hash_field_name("tail"), list.slot())));
    assert!(fields.contains(&(hash_field_name("head"), Slot::NAT)));
}

#[test]
fn aliases_and_order() {
    let interface =
        read("type A = B; type B = C; type C = nat; type D = record { A; B };").unwrap();
    let names: vec::Vec<_> = interface.types().map(|(name, _)| name).collect();
    assert_eq!(names, ["A", "B", "C", "D"]);
    for name in ["A", "B", "C"] {
        assert_eq!(interface.get(name).unwrap().slot(), Slot::NAT);
    }
    let Some(Composite::Record(fields)) = interface.get("D").unwrap().composite() else {
        panic!()
    };
    assert_eq!(
        fields,
        &[(FieldId::from(0), Slot::NAT), (FieldId::from(1), Slot::NAT)]
    );
    assert!(interface.get("E").is_none());
    assert!(interface.service().is_none());
}

#[test]
fn service_declarations() {
    let interface = read("type S = service { m : (nat) -> () }; service : S").unwrap();
    assert_eq!(
        interface.service(),
        Some(&ServiceDeclaration::Service(
            interface.get("S").unwrap().slot()
        ))
    );
    let interface = read("service named : (x : nat, text) -> { m : () -> () query };").unwrap();
    let Some(ServiceDeclaration::Constructor { arguments, service }) = interface.service() else {
        panic!()
    };
    assert_eq!(arguments, &[Slot::NAT, Slot::TEXT]);
    let Some(Composite::Service(methods)) = interface.table().root(*service).unwrap().composite()
    else {
        panic!()
    };
    assert_eq!(methods.len(), 1);
}

#[test]
fn depth_is_bounded() {
    let nested = |depth: usize| format!("type A = {}nat;", "opt ".repeat(depth));
    let limits = Limits::default().with_depth(10);
    // `opt` ten times is eleven types deep.
    assert!(read_description(&nested(9), &limits).is_ok());
    let e = read_description(&nested(10), &limits).unwrap_err();
    assert_eq!(e.rejection(), &Rejection::TooDeep);
    assert!(e.rejection().is_resource_limit());
    // Far past the default: rejected, not a stack overflow.
    let e = read(&nested(1_000_000)).unwrap_err();
    assert_eq!(e.rejection(), &Rejection::TooDeep);
    let records = format!(
        "type A = {}nat{};",
        "record { ".repeat(100_000),
        " }".repeat(100_000)
    );
    assert_eq!(rejection(&records), Rejection::TooDeep);
}

#[test]
fn a_methods_function_type_is_a_level() {
    let limits = Limits::default().with_depth(2);
    // The function type, then `nat` inside it.
    assert!(read_description("type S = service { m : (nat) -> () };", &limits).is_err());
    assert!(read_description("service : { m : (nat) -> () }", &limits).is_ok());
    let limits = Limits::default().with_depth(1);
    assert_eq!(
        read_description("service : { m : (nat) -> () }", &limits)
            .unwrap_err()
            .rejection(),
        &Rejection::TooDeep
    );
}

#[test]
fn long_chains_of_names_take_linear_time() {
    // Following each name's chain afresh would take 10^10 steps.
    let n = 100_000;
    let mut text = String::new();
    for i in 0..n {
        text.push_str(&format!("type A{i} = A{};", i + 1));
    }
    text.push_str(&format!("type A{n} = nat;"));
    let interface = read(&text).unwrap();
    assert_eq!(interface.get("A0").unwrap().slot(), Slot::NAT);
    // And into a cycle at the end of the chain.
    let cycle = text.replace(
        &format!("type A{n} = nat;"),
        &format!("type A{n} = A{};", n / 2),
    );
    assert_eq!(rejection(&cycle), Rejection::NotProductive("A0".into()));
}

#[test]
fn where_errors_point() {
    assert_eq!(spanned("type A = vec B;"), "B");
    assert_eq!(spanned("type A = nat; type A = text;"), "A");
    assert_eq!(
        read("type A = nat; type A = text;").unwrap_err().span(),
        Span::new(19, 20)
    );
    assert_eq!(
        spanned("type A = record { a : nat; b : nat; a : text };"),
        "a"
    );
    assert_eq!(spanned("type F = func (x : nat, x : nat) -> ();"), "x");
    assert_eq!(
        spanned("type F = func () -> (nat) oneway;"),
        "func () -> (nat) oneway"
    );
    assert_eq!(spanned("type F = func () -> (); service : F"), "F");
    assert_eq!(
        spanned("type S = service { m : T }; type T = opt nat;"),
        "service { m : T }"
    );
    assert_eq!(spanned("type A = nat; /* x"), "/* x");
    // `opt` starts a type, which `:` cannot continue.
    assert_eq!(spanned("type A = record { opt : nat };"), ":");
    assert_eq!(read("type A = ").unwrap_err().span(), Span::new(9, 9));
    assert_eq!(spanned("import \"a.did\"; type A = nat;"), "\"a.did\"");
}

#[test]
fn which_error_comes_first() {
    // As the model has it: repeated names, then primitive names, then each name's chain in
    // the order defined, then the names inside composite types, then well-formedness.
    assert_eq!(
        rejection("type nat = Missing; type A = nat; type A = text;"),
        Rejection::DuplicateDefinition("A".into())
    );
    assert_eq!(
        rejection("type A = Missing; type nat = text;"),
        Rejection::PrimitiveTypeName("nat".into())
    );
    assert_eq!(
        rejection("type S = service { m : T }; type A = B; type B = A; type T = nat;"),
        Rejection::NotProductive("A".into())
    );
    assert_eq!(
        rejection("type F = func () -> (nat) oneway; type R = record { Missing };"),
        Rejection::UnboundName("Missing".into())
    );
    assert_eq!(
        rejection("type F = func () -> () query oneway; service : { m : F }"),
        Rejection::Malformed(Malformation::MultipleModes)
    );
    // A parse error before anything is checked.
    assert!(matches!(
        rejection("type A = A; type B = record { a : nat; a : nat };"),
        Rejection::DuplicateField(_)
    ));
}

#[test]
fn messages() {
    let e = read("type A = vec B;").unwrap_err();
    assert_eq!(format!("{e}"), "at byte 13: type name B is not defined");
    let e = read("type A = record { opt : nat };").unwrap_err();
    assert_eq!(format!("{}", e.rejection()), "expected a type, found `:`");
    let text = "type A = nat;\n  type B = vec C;";
    assert_eq!(
        read(text).unwrap_err().span().line_and_column(text),
        (2, 16)
    );
    assert_eq!(Span::new(0, 0).line_and_column(""), (1, 1));
    // Any offset, inside a character or past the end, without a panic.
    assert_eq!(Span::new(1, 1).line_and_column("é"), (1, 1));
    assert_eq!(Span::new(3, 3).line_and_column("aé"), (1, 3));
    assert_eq!(Span::new(2, 2).line_and_column("aé"), (1, 2));
    assert_eq!(Span::new(99, 99).line_and_column("a\nb"), (2, 2));
}

#[test]
fn blob_and_keywords_spelled_as_text() {
    let interface = read(r#"type B = blob; type R = record { "opt" : nat; "a b" : B };"#).unwrap();
    let Some(Composite::Vec(Slot::Primitive(Primitive::Nat8))) =
        interface.get("B").unwrap().composite()
    else {
        panic!()
    };
    let Some(Composite::Record(fields)) = interface.get("R").unwrap().composite() else {
        panic!()
    };
    assert!(fields.iter().any(|(id, _)| *id == hash_field_name("opt")));
}
