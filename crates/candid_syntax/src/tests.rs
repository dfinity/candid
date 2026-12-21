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
    // A method that is not a function: at the method's type.
    assert_eq!(
        spanned("type S = service { m : T }; type T = opt nat;"),
        "T"
    );
    assert_eq!(spanned("type T = nat; service : { m : T }"), "T");
    assert_eq!(spanned("type A = nat; /* x"), "/* x");
    // `opt` starts a type, which `:` cannot continue.
    assert_eq!(spanned("type A = record { opt : nat };"), ":");
    assert_eq!(read("type A = ").unwrap_err().span(), Span::new(9, 9));
    assert_eq!(spanned("import \"a.did\"; type A = nat;"), "\"a.did\"");
}

#[test]
fn which_error_comes_first() {
    // As the model has it: a parse error first; then expansion, which rejects a name that
    // neither the description nor its imports define, then a service declaration that is
    // not a service; then the check, which rejects repeated names, then primitive names,
    // then each name's chain in the order defined, then well-formedness.
    assert!(matches!(
        rejection("type A = Missing; type B = record { a : nat; a : nat };"),
        Rejection::DuplicateField(_)
    ));
    assert_eq!(
        rejection("type nat = text; type A = nat; type A = Missing;"),
        Rejection::UnboundName("Missing".into())
    );
    assert_eq!(
        rejection("type A = B; type B = A; type T = nat; service : T"),
        Rejection::NotServiceType
    );
    assert_eq!(
        rejection("type nat = Missing; type A = nat; type A = text;"),
        Rejection::UnboundName("Missing".into())
    );
    assert_eq!(
        rejection("type nat = text; type A = nat; type A = text;"),
        Rejection::DuplicateDefinition("A".into())
    );
    assert_eq!(
        rejection("type A = B; type nat = text; type B = A;"),
        Rejection::PrimitiveTypeName("nat".into())
    );
    assert_eq!(
        rejection("type S = service { m : T }; type A = B; type B = A; type T = nat;"),
        Rejection::NotProductive("A".into())
    );
    assert_eq!(
        rejection("type F = func () -> () query oneway; service : { m : F }"),
        Rejection::Malformed(Malformation::MultipleModes)
    );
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

mod imports {
    use alloc::collections::BTreeMap;
    use alloc::string::{String, ToString};
    use alloc::vec::Vec;

    use crate::{Limits, Rejection, Span, read_description, read_description_file};

    fn files(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
        entries
            .iter()
            .map(|(path, text)| (path.to_string(), text.to_string()))
            .collect()
    }

    #[test]
    fn an_error_names_the_description_it_is_in() {
        let fs = files(&[
            ("main.did", "import \"sub/a.did\"; type M = A;"),
            ("sub/a.did", "type A = record { x : nat; x : text };"),
        ]);
        let e = read_description_file("main.did", &fs, &Limits::default()).unwrap_err();
        assert!(matches!(e.rejection(), Rejection::DuplicateField(_)));
        assert_eq!(e.path(), Some("sub/a.did"));
        let text = &fs["sub/a.did"];
        assert_eq!(&text[e.span().start..e.span().end], "x");
        assert_eq!(e.span(), Span::new(27, 28));
        let Rejection::DuplicateField(id) = e.rejection() else {
            unreachable!()
        };
        assert_eq!(
            alloc::format!("{e}"),
            alloc::format!("sub/a.did: at byte 27: field id {id} occurs twice")
        );

        // An error in the description being read, after expansion mixes in the
        // definitions of another: the path and span are the root's.
        let fs = files(&[
            (
                "main.did",
                "import \"a.did\"; type M = record { A; Missing };",
            ),
            ("a.did", "type A = nat;"),
        ]);
        let e = read_description_file("main.did", &fs, &Limits::default()).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::UnboundName("Missing".into()));
        assert_eq!(e.path(), Some("main.did"));
        assert_eq!(&fs["main.did"][e.span().start..e.span().end], "Missing");

        // A malformed entry from an imported definition, found by the check of the
        // expansion.
        let fs = files(&[
            ("main.did", "import \"a.did\"; type M = nat;"),
            ("a.did", "type F = func () -> (nat) oneway;"),
        ]);
        let e = read_description_file("main.did", &fs, &Limits::default()).unwrap_err();
        assert_eq!(e.path(), Some("a.did"));
        assert_eq!(
            &fs["a.did"][e.span().start..e.span().end],
            "func () -> (nat) oneway"
        );

        // An import that cannot be read: at the import, in the importer.
        let fs = files(&[
            ("main.did", "import \"a.did\";"),
            ("a.did", "import \"b.did\";"),
        ]);
        let e = read_description_file("main.did", &fs, &Limits::default()).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::CannotImport("b.did".into()));
        assert_eq!(e.path(), Some("a.did"));
        assert_eq!(e.span(), Span::new(7, 14));

        // A merged method that is not a function: at the method, where it is declared.
        let fs = files(&[
            ("main.did", "import service \"a.did\";"),
            ("a.did", "type T = nat; service : { m : T }"),
        ]);
        let e = read_description_file("main.did", &fs, &Limits::default()).unwrap_err();
        assert_eq!(
            e.rejection(),
            &Rejection::Malformed(candid_types::Malformation::MethodNotFunction("m".into()))
        );
        assert_eq!(e.path(), Some("a.did"));
        assert_eq!(&fs["a.did"][e.span().start..e.span().end], "T");

        // An error before the description being read is read: in it, at its start.
        let e = read_description_file("./missing.did", &fs, &Limits::default()).unwrap_err();
        assert_eq!(
            e.rejection(),
            &Rejection::CannotImport("missing.did".into())
        );
        assert_eq!(e.path(), Some("missing.did"));
        assert_eq!(e.span(), Span::default());
        let e = read_description_file("main.did", &fs, &Limits::default().with_descriptions(0))
            .unwrap_err();
        assert_eq!(e.rejection(), &Rejection::TooManyDescriptions);
        assert_eq!(e.path(), Some("main.did"));

        // An empty path names no file, as an import's does, even where `files` has one.
        let mut with_empty = fs.clone();
        with_empty.insert(String::new(), "type E = nat;".into());
        let e = read_description_file("", &with_empty, &Limits::default()).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::EmptyPath);
        assert_eq!(e.path(), Some(""));

        // Text given to `read_description` has no path.
        let e = read_description("import \"a.did\";", &Limits::default()).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::CannotImport("a.did".into()));
        assert_eq!(e.path(), None);
        let e = read_description("import \"main.did\";", &Limits::default()).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::ImportCycle("main.did".into()));
    }

    #[test]
    fn the_root_path_is_resolved_too() {
        let fs = files(&[
            (
                "lib/main.did",
                "import \"../shared/s.did\"; import \"./t.did\"; type M = S;",
            ),
            ("shared/s.did", "type S = T;\nimport \"../lib/t.did\";"),
            ("lib/t.did", "type T = nat;"),
        ]);
        let interface = read_description_file("./lib//main.did", &fs, &Limits::default()).unwrap();
        assert_eq!(interface.get("M").unwrap().slot(), candid_types::Slot::NAT);
        let e = read_description_file("missing.did", &fs, &Limits::default()).unwrap_err();
        assert_eq!(
            e.rejection(),
            &Rejection::CannotImport("missing.did".into())
        );
    }

    #[test]
    fn descriptions_are_bounded_and_chains_take_no_stack() {
        // A chain of 10,000 imports: loading keeps its chain on the heap.
        let n = 10_000;
        let mut fs: BTreeMap<String, String> = (0..n)
            .map(|i| {
                (
                    alloc::format!("f{i}.did"),
                    alloc::format!("import \"f{}.did\"; type F{i} = nat;", i + 1),
                )
            })
            .collect();
        fs.insert(alloc::format!("f{n}.did"), "type Last = nat;".into());
        let limits = Limits::default().with_descriptions(n + 1);
        let interface = read_description_file("f0.did", &fs, &limits).unwrap();
        assert_eq!(interface.types().len(), n + 1);
        let e = read_description_file("f0.did", &fs, &limits.with_descriptions(n)).unwrap_err();
        assert_eq!(e.rejection(), &Rejection::TooManyDescriptions);
        assert!(e.rejection().is_resource_limit());
        assert_eq!(e.path(), Some(alloc::format!("f{}.did", n - 1).as_str()));

        // The description past the limit is not read at all.
        use core::cell::Cell;
        let reads = Cell::new(0);
        let reader = |path: &str| {
            reads.set(reads.get() + 1);
            fs.get(path).cloned()
        };
        let e = read_description_file("f0.did", &reader, &Limits::default().with_descriptions(3))
            .unwrap_err();
        assert_eq!(e.rejection(), &Rejection::TooManyDescriptions);
        assert_eq!(reads.get(), 3);
    }

    #[test]
    fn each_description_is_read_once() {
        use core::cell::RefCell;
        let reads: RefCell<Vec<String>> = RefCell::new(Vec::new());
        let fs = files(&[
            (
                "main.did",
                "import \"b.did\"; import \"c.did\"; import \"b.did\";",
            ),
            ("b.did", "import \"a.did\"; service : { b : () -> () }"),
            ("c.did", "import \"sub/../a.did\";"),
            ("a.did", "type A = nat;"),
        ]);
        let reader = |path: &str| {
            reads.borrow_mut().push(path.to_string());
            fs.get(path).cloned()
        };
        read_description_file("main.did", &reader, &Limits::default()).unwrap();
        assert_eq!(*reads.borrow(), ["main.did", "b.did", "a.did", "c.did"]);
    }

    #[test]
    fn the_order_of_definitions_is_the_models() {
        // Each description after those it imports, depth first.
        let fs = files(&[
            (
                "main.did",
                "import \"b.did\"; type M = nat; import \"c.did\";",
            ),
            ("b.did", "import \"a.did\"; type B = nat;"),
            ("c.did", "type C = nat;"),
            ("a.did", "type A = nat;"),
        ]);
        let interface = read_description_file("main.did", &fs, &Limits::default()).unwrap();
        let names: Vec<_> = interface.types().map(|(name, _)| name).collect();
        assert_eq!(names, ["A", "B", "C", "M"]);
    }
}

#[cfg(feature = "std")]
mod directory {
    extern crate std;

    use std::fs;
    use std::path::PathBuf;

    use crate::{Directory, Files, Limits, read_description_file};

    /// A fresh directory under the system's temporary one.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(alloc::format!(
            "candid_syntax-{name}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("project/sub")).unwrap();
        fs::create_dir_all(dir.join("shared")).unwrap();
        dir
    }

    #[test]
    fn reads_inside_its_root_only() {
        let dir = scratch("directory");
        fs::write(
            dir.join("project/main.did"),
            "import \"sub/a.did\"; import \"../shared/s.did\"; type M = A;",
        )
        .unwrap();
        fs::write(
            dir.join("project/sub/a.did"),
            "type A = S; import \"../../shared/s.did\";",
        )
        .unwrap();
        fs::write(dir.join("shared/s.did"), "type S = nat;").unwrap();
        fs::write(dir.join("outside.did"), "type O = nat;").unwrap();

        // Rooted at the parent, the project's imports of `../shared` are inside.
        let parent = Directory::new(&dir);
        read_description_file("project/main.did", &parent, &Limits::default()).unwrap();

        // Rooted at the project, they leave it.
        let project = Directory::new(dir.join("project"));
        let e = read_description_file("main.did", &project, &Limits::default()).unwrap_err();
        assert_eq!(
            e.rejection(),
            &crate::Rejection::CannotImport("../shared/s.did".into())
        );

        assert!(project.read("sub/a.did").is_some());
        assert!(project.read("../outside.did").is_none());
        assert!(
            project
                .read(dir.join("outside.did").to_str().unwrap())
                .is_none()
        );
        assert!(project.read("missing.did").is_none());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(dir.join("outside.did"), dir.join("project/link.did"))
                .unwrap();
            assert!(project.read("link.did").is_none());
            assert!(parent.read("project/link.did").is_some());
        }
        fs::remove_dir_all(&dir).unwrap();
    }
}

/// Printing, beyond reading back, which the vectors check: how a description is printed.
mod printing {
    use alloc::string::ToString;
    use alloc::vec::Vec;

    use candid_types::RawTypeTable;

    use super::*;
    use crate::{Interface, print_description};

    /// Printed, `text` reads back as an interface printed the same.
    fn printed(text: &str) -> String {
        let printed = print_description(&read(text).unwrap());
        assert_eq!(print_description(&read(&printed).unwrap()), printed);
        printed
    }

    #[test]
    fn descriptions() {
        assert_eq!(printed(""), "");
        assert_eq!(
            printed(
                "type list = opt record { head : nat; tail : list }; type l = list; \
                 type v = variant { a; b : text }; type b = vec nat8; type p = record { nat; text }; \
                 type f = func (nat, opt text) -> () query; \
                 service : (l) -> { m : f; \"a b\" : (blob) -> () oneway; \"type\" : f }"
            ),
            format!(
                "type list = opt record {{ {head} : nat; {tail} : list }};\n\
                 type l = list;\n\
                 type v = variant {{ {a}; {b_} : text }};\n\
                 type b = blob;\n\
                 type p = record {{ nat; text }};\n\
                 type f = func (nat, opt text) -> () query;\n\
                 service : (list) -> {{\n  \"a b\" : (blob) -> () oneway;\n  m : f;\n  \"type\" : f;\n}};\n",
                head = hash_field_name("head"),
                tail = hash_field_name("tail"),
                a = hash_field_name("a").min(hash_field_name("b")),
                b_ = hash_field_name("a").max(hash_field_name("b")),
            )
        );
        // A service type in a type, and a service declaration that is a name.
        assert_eq!(
            printed(
                "type s = service { m : () -> () }; type t = record { s; service {} }; service : s"
            ),
            "type s = service { m : () -> () };\n\
             type t = record { s; service {} };\n\
             service : s;\n"
        );
    }

    #[test]
    fn a_type_no_name_denotes_is_named_where_it_is_used_twice() {
        let table = |entries: Vec<Composite>| RawTypeTable::from_entries(entries).check().unwrap();
        let r = |i| Slot::Ref(TypeRef::new(i));
        // Used twice: named once, not written out twice.
        let shared = table(vec![
            Composite::Record(vec![(FieldId::new(0), r(1)), (FieldId::new(1), r(1))]),
            Composite::Record(vec![]),
        ]);
        let interface = Interface::from_parts(shared.clone(), vec![("a".to_string(), r(0))], None);
        assert_eq!(
            print_description(&interface),
            "type a = record { t0; t0 };\ntype t0 = record {};\n"
        );
        // A name the interface defines is not taken.
        let interface = Interface::from_parts(
            shared,
            vec![("t0".to_string(), r(0)), ("t1".to_string(), Slot::NAT)],
            None,
        );
        assert_eq!(
            print_description(&interface),
            "type t0 = record { t2; t2 };\ntype t1 = nat;\ntype t2 = record {};\n"
        );
        // A cycle no name is on: named, so that it is written once.
        let cycle = table(vec![Composite::Opt(r(0)), Composite::Vec(r(0))]);
        let interface = Interface::from_parts(cycle, vec![("a".to_string(), r(1))], None);
        let text = print_description(&interface);
        assert_eq!(text, "type a = vec t0;\ntype t0 = opt t0;\n");
        let back = read(&text).unwrap();
        assert!(candid_types::is_equivalent(
            back.get("a").unwrap(),
            interface.get("a").unwrap()
        ));
        // In a service declaration, beside its initialization arguments.
        let methods = table(vec![
            Composite::Service(vec![("m".into(), r(1)), ("n".into(), r(1))]),
            Composite::Func {
                parameters: vec![],
                results: vec![],
                annotations: vec![],
            },
        ]);
        let interface = Interface::from_parts(
            methods,
            vec![],
            Some(ServiceDeclaration::Constructor {
                arguments: vec![Slot::NAT],
                service: r(0),
            }),
        );
        assert_eq!(
            print_description(&interface),
            "type t0 = func () -> ();\nservice : (nat) -> {\n  m : t0;\n  n : t0;\n};\n"
        );
    }
}
