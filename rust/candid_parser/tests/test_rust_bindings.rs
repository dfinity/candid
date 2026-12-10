//! Structural checks on the generated Rust bindings.
//!
//! The goldenfiles in `tests/assets/ok` record what the generator emits, but they cannot state
//! that the output is *safe*: a regression would simply be blessed into the goldenfile. These
//! tests assert the properties instead.

use candid::types::TypeEnv;
use candid_parser::bindings::rust::{compile, Config, ExternalConfig};
use candid_parser::configs::Configs;
use candid_parser::syntax::{IDLMergedProg, IDLProg};
use candid_parser::typing::check_prog;
use std::str::FromStr;

/// Generate Rust bindings for an in-memory Candid program.
fn compile_did(source: &str) -> String {
    compile_did_with(source, "", None)
}

/// Generate Rust bindings for an in-memory Candid program, with a TOML binding config and an
/// optional `target` (e.g. `stub`).
fn compile_did_with(source: &str, configs: &str, target: Option<&str>) -> String {
    let prog: IDLProg = source.parse().unwrap();
    let mut env = TypeEnv::new();
    let actor = check_prog(&mut env, &prog).unwrap();
    let merged = IDLMergedProg::new(prog);

    let config = Config::new(Configs::from_str(configs).unwrap());
    let mut external = ExternalConfig::default();
    external
        .0
        .insert("canister_id".to_string(), "aaaaa-aa".to_string());
    if let Some(target) = target {
        external.0.insert("target".to_string(), target.to_string());
    }
    let (content, _unused) = compile(&config, &env, &actor, &merged, external);
    content
}

/// Describe the top-level items of a Rust source file, as `kind` or `kind:name` labels.
///
/// Deliberately coarse: the point is to compare the *shape* of two generated files, not to pin
/// down the template, so this survives ordinary changes to what the generator emits.
fn item_shape(source: &str) -> Vec<String> {
    let file = syn::parse_file(source)
        .unwrap_or_else(|e| panic!("generated bindings are not valid Rust: {e}\n\n{source}"));
    file.items
        .iter()
        .map(|item| match item {
            syn::Item::Use(_) => "use".to_string(),
            syn::Item::Macro(m) => {
                let path = m
                    .mac
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                format!("macro:{path}!")
            }
            syn::Item::Const(c) => format!("const:{}", c.ident),
            syn::Item::Static(s) => format!("static:{}", s.ident),
            syn::Item::Struct(s) => format!("struct:{}", s.ident),
            syn::Item::Enum(e) => format!("enum:{}", e.ident),
            syn::Item::Type(t) => format!("type:{}", t.ident),
            syn::Item::Fn(f) => format!("fn:{}", f.sig.ident),
            syn::Item::Mod(m) => format!("mod:{}", m.ident),
            syn::Item::Impl(_) => "impl".to_string(),
            other => format!("other:{other:?}"),
        })
        .collect()
}

/// A service type whose method names need escaping, and the same service with plain names.
///
/// The method names of a service *type* are emitted as Rust string literals inside
/// `candid::define_service!`. A Candid method name is an arbitrary text value, so it can contain
/// quotes, backslashes, comment markers and newlines. Escaping them is what keeps a name inside
/// its literal instead of being parsed as Rust.
///
/// The first name is the case that matters: unescaped, it closes both the literal and the macro
/// invocation and leaves the remainder as a well-formed item, so the generated bindings still
/// compile and the breakout is silent. The rest cover the other characters that can end a literal.
const NEEDS_ESCAPING: &str = r#"
type f = func () -> ();
type inner = service {
  "quote\" : F::ty() }); const marker: u32 = ({ 0 //" : f;
  "backslash\\" : f;
  "newline\nand carriage return\r" : f;
  "tab\tand semicolon;" : f;
  "comment markers // and /* */" : f;
  "braces { } and parens ( )" : f;
};
service : { use_inner : (inner) -> (); };
"#;

const PLAIN: &str = r#"
type f = func () -> ();
type inner = service {
  "m0" : f;
  "m1" : f;
  "m2" : f;
  "m3" : f;
  "m4" : f;
  "m5" : f;
};
service : { use_inner : (inner) -> (); };
"#;

#[test]
fn service_method_names_do_not_change_the_generated_item_structure() {
    // Method names of a service type reach the output only as string literal *contents*, so names
    // needing escapes must produce exactly the same items as plain ones. Any difference means a
    // name left its literal and was parsed as Rust.
    assert_eq!(
        item_shape(&compile_did(NEEDS_ESCAPING)),
        item_shape(&compile_did(PLAIN))
    );
}

#[test]
fn service_method_names_are_escaped_not_dropped() {
    let content = compile_did(NEEDS_ESCAPING);
    // The names survive verbatim, in escaped form: `define_service!` receives the original Candid
    // method name as the *value* of a well-formed Rust string literal.
    for expected in [
        r#""quote\" : F::ty() }); const marker: u32 = ({ 0 //""#,
        r#""backslash\\""#,
        r#""newline\nand carriage return\r""#,
        r#""tab\tand semicolon;""#,
        r#""comment markers // and /* */""#,
        r#""braces { } and parens ( )""#,
    ] {
        assert!(
            content.contains(expected),
            "expected escaped method name {expected} in:\n{content}"
        );
    }
}

// Candid text is also emitted inside Rust *raw* string literals: the Candid source of a type in the
// test generated for a `use_type` override, and the service metadata in the `stub` target. A raw
// string ignores backslash escapes and ends at the first `"` followed by its number of `#`s, so the
// Candid pretty-printer's `\"` does not protect a name containing `"#`: with a fixed `r#"…"#`
// delimiter it closes the literal and the rest of the name is parsed as Rust.

/// A recursive list with a `use_type` override, which makes the generator emit a `#[test]`
/// embedding the Candid source of `List`. `{label}` is a field label of the list node.
const USE_TYPE_DID: &str = r#"
type List = opt record { head : int; tail : List; {label} : int };
service : { f : (List) -> () };
"#;
const USE_TYPE_CONFIG: &str = r#"
[rust]
ListInner.record.tail.use_type = "Box<List>"
"#;

/// Names that would end a raw string literal with a fixed delimiter.
///
/// The first two close `r#"…"#` and `r##"…"##` and leave a well-formed statement behind, so the
/// generated test would still compile and run the injected code. The last two sit at Rust's limit
/// of 255 `#`s per delimiter: a quote followed by 254 `#`s still fits in a raw string, one followed
/// by 255 does not and must be escaped instead.
fn raw_string_breakouts() -> Vec<String> {
    vec![
        r##""x\"#; let marker = 0; let candid_src = r#""##.to_string(),
        r###""x\"##; let marker = 0; let candid_src = r##""###.to_string(),
        format!(r#""x\"{}""#, "#".repeat(254)),
        format!(r#""x\"{}""#, "#".repeat(255)),
    ]
}

/// The test function generated for `use_type`, and the value of its `candid_src` literal.
fn use_type_test(content: &str) -> (syn::ItemFn, String) {
    let file = syn::parse_file(content)
        .unwrap_or_else(|e| panic!("generated bindings are not valid Rust: {e}\n\n{content}"));
    let f = file
        .items
        .into_iter()
        .find_map(|item| match item {
            syn::Item::Fn(f) if f.sig.ident == "test_Box_List_" => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no use_type test in:\n{content}"));
    let src = f
        .block
        .stmts
        .iter()
        .find_map(|stmt| match stmt {
            syn::Stmt::Local(syn::Local {
                pat: syn::Pat::Ident(p),
                init: Some(init),
                ..
            }) if p.ident == "candid_src" => match &*init.expr {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(s),
                    ..
                }) => Some(s.value()),
                _ => None,
            },
            _ => None,
        })
        .expect("candid_src is a string literal");
    (f, src)
}

#[test]
fn use_type_test_keeps_field_labels_inside_the_candid_source_literal() {
    let plain = compile_did_with(
        &USE_TYPE_DID.replace("{label}", "plain"),
        USE_TYPE_CONFIG,
        None,
    );
    let (plain_fn, _) = use_type_test(&plain);
    for label in raw_string_breakouts() {
        let label = label.as_str();
        let content = compile_did_with(
            &USE_TYPE_DID.replace("{label}", label),
            USE_TYPE_CONFIG,
            None,
        );
        assert_eq!(item_shape(&content), item_shape(&plain), "label {label}");
        let (f, src) = use_type_test(&content);
        // Same statements as with a plain label: nothing escaped the literal.
        assert_eq!(f.block.stmts.len(), plain_fn.block.stmts.len(), "{content}");
        // The literal holds the Candid source with the label as the pretty-printer wrote it.
        assert!(
            src.contains(label),
            "label {label} not in candid_src:\n{src}"
        );
    }
}

/// Parse the `stub` target's `__SERVICE` static: its declared length and its value.
fn stub_metadata(content: &str) -> (usize, Vec<u8>) {
    let file = syn::parse_file(content)
        .unwrap_or_else(|e| panic!("generated bindings are not valid Rust: {e}\n\n{content}"));
    let s = file
        .items
        .into_iter()
        .find_map(|item| match item {
            syn::Item::Static(s) if s.ident == "__SERVICE" => Some(s),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no __SERVICE in:\n{content}"));
    let len = match &*s.ty {
        syn::Type::Array(a) => match &a.len {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Int(n),
                ..
            }) => n.base10_parse().unwrap(),
            other => panic!("unexpected length {other:?}"),
        },
        other => panic!("unexpected type {other:?}"),
    };
    let value = match &*s.expr {
        syn::Expr::Unary(syn::ExprUnary {
            op: syn::UnOp::Deref(_),
            expr,
            ..
        }) => match &**expr {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::ByteStr(b),
                ..
            }) => b.value(),
            other => panic!("unexpected initializer {other:?}"),
        },
        other => panic!("unexpected initializer {other:?}"),
    };
    (len, value)
}

#[test]
fn stub_metadata_keeps_method_names_inside_the_byte_string_literal() {
    let did = |name: &str| format!("service : {{ {name} : () -> () }}");
    let plain = compile_did_with(&did("plain"), "", Some("stub"));
    let mut names = raw_string_breakouts();
    names.push(r##""non-ASCII é and \"#""##.to_string());
    for name in &names {
        let content = compile_did_with(&did(name), "", Some("stub"));
        // The stub's function is named after the method, so compare item kinds only.
        let kinds = |c: &str| {
            item_shape(c)
                .into_iter()
                .map(|i| i.split(':').next().unwrap().to_string())
                .collect::<Vec<_>>()
        };
        assert_eq!(kinds(&content), kinds(&plain), "name {name}");
        let (len, value) = stub_metadata(&content);
        let value = String::from_utf8(value).unwrap();
        // The value is the service's Candid source, with the method name as written, and the
        // declared array length is its length in bytes.
        assert_eq!(len, value.len(), "{content}");
        assert!(
            value.contains(name),
            "name {name} not in metadata:\n{value}"
        );
    }
}
