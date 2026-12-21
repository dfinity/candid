//! Printing: interfaces as descriptions (`lean/Spec/Did.md`), and values as text
//! (`lean/Spec/TextValues.md`).
//!
//! Neither spec says how to print, only what text reads as what. What is printed here
//! reads back: an interface's description as an equivalent interface, and a value's text,
//! at the value's type, as the value itself -- but a NaN, which no literal denotes
//! (`lean/Spec/TextValues.md`, Appendix B.3). That is how the printers are checked, over
//! every value and interface of the conformance vectors.
//!
//! Field names are not kept, in a value or a table, so a field is printed by its id:
//! `record { 5_097_222 = 1 }` is printed `record { 5097222 = 1 }`. A record whose ids
//! are `0`, `1`, … is printed with positional fields, `record { 1; 2 }`.
//!
//! The printers recurse as deep as what they print: a type as deep as its description
//! was written, which reading bounds, and a value as deep as it is, which is as deep as
//! dropping it recurses.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write;

use candid_types::{Annotation, Composite, FieldId, Primitive, Slot, TypeTable};

use crate::interface::{Interface, ServiceDeclaration};
use crate::lex::is_identifier;

/// Print an interface as a description (`lean/Spec/Did.md`), which reads back as an
/// equivalent interface: each name defined denotes a type equivalent to the one it
/// denotes here, and the service declaration is of the same form, with equivalent types.
///
/// Each name is defined as the type it denotes. A type that no name denotes is written
/// where it is used, unless it is used in more than one place, as a type the
/// description's flattening shares can be: then it is given a name of its own, `t0`,
/// `t1`, …, which no name of the interface is. Imports are gone: the description is one,
/// with nothing to import.
pub fn print_description(interface: &Interface) -> String {
    let table = interface.table();
    let mut roots: Vec<Slot> = interface.types().map(|(_, root)| root.slot()).collect();
    match interface.service() {
        None => {}
        Some(ServiceDeclaration::Service(s)) => roots.push(*s),
        Some(ServiceDeclaration::Constructor { arguments, service }) => {
            roots.extend(arguments);
            roots.push(*service);
        }
    }

    // How many times each entry is used, by the roots and by the entries they reach.
    let entries = table.entries();
    let mut uses = vec![0usize; entries.len()];
    let mut reached = vec![false; entries.len()];
    let mut pending = Vec::new();
    let use_slot = |s: Slot, uses: &mut Vec<usize>, pending: &mut Vec<usize>| {
        if let Slot::Ref(r) = s {
            uses[r.index()] += 1;
            pending.push(r.index());
        }
    };
    for &s in &roots {
        use_slot(s, &mut uses, &mut pending);
    }
    while let Some(i) = pending.pop() {
        if core::mem::replace(&mut reached[i], true) {
            continue;
        }
        for s in children(&entries[i]) {
            use_slot(s, &mut uses, &mut pending);
        }
    }

    // An entry a name denotes is written as that name, after the first name to denote
    // it. One used more than once is named too, so that it is written once: a cycle
    // reached from a root is entered by an entry used twice, so this names one entry of
    // every cycle, and what is written is finite.
    let defined: BTreeSet<&str> = interface.types().map(|(name, _)| name).collect();
    let mut names: Vec<Option<String>> = vec![None; entries.len()];
    let mut owners = Vec::new();
    for (name, root) in interface.types() {
        let owns = match root.slot() {
            Slot::Ref(r) if names[r.index()].is_none() => {
                names[r.index()] = Some(name.into());
                true
            }
            _ => false,
        };
        owners.push(owns);
    }
    let mut fresh = Vec::new();
    let mut next = 0usize;
    for i in 0..entries.len() {
        if reached[i] && uses[i] > 1 && names[i].is_none() {
            let name = loop {
                let name = format!("t{next}");
                next += 1;
                if !defined.contains(name.as_str()) {
                    break name;
                }
            };
            names[i] = Some(name);
            fresh.push(i);
        }
    }

    let mut printer = TypePrinter {
        table,
        names: &names,
        out: String::new(),
    };
    for ((name, root), owns) in interface.types().zip(owners) {
        printer.out.push_str("type ");
        printer.out.push_str(name);
        printer.out.push_str(" = ");
        match root.slot() {
            Slot::Ref(r) if owns => printer.composite(&entries[r.index()]),
            s => printer.slot(s),
        }
        printer.out.push_str(";\n");
    }
    for i in fresh {
        printer.out.push_str("type ");
        printer
            .out
            .push_str(names[i].as_deref().unwrap_or_default());
        printer.out.push_str(" = ");
        printer.composite(&entries[i]);
        printer.out.push_str(";\n");
    }
    if let Some(service) = interface.service() {
        printer.out.push_str("service : ");
        let s = match service {
            ServiceDeclaration::Service(s) => *s,
            ServiceDeclaration::Constructor { arguments, service } => {
                printer.parameters(arguments);
                printer.out.push_str(" -> ");
                *service
            }
        };
        match s {
            Slot::Ref(r) if names[r.index()].is_none() => match &entries[r.index()] {
                Composite::Service(methods) => printer.methods(methods, true),
                _ => unreachable!("a service declaration is of a service type"),
            },
            s => printer.slot(s),
        }
        printer.out.push_str(";\n");
    }
    printer.out
}

/// The slots an entry holds.
fn children(c: &Composite) -> Vec<Slot> {
    match c {
        Composite::Opt(t) | Composite::Vec(t) => vec![*t],
        Composite::Record(fields) | Composite::Variant(fields) => {
            fields.iter().map(|&(_, t)| t).collect()
        }
        Composite::Func {
            parameters,
            results,
            ..
        } => parameters.iter().chain(results).copied().collect(),
        Composite::Service(methods) => methods.iter().map(|&(_, t)| t).collect(),
        Composite::Future { .. } => Vec::new(),
    }
}

/// Whether fields are `0`, `1`, …: positional, written without labels.
fn positional<T>(fields: &[(FieldId, T)]) -> bool {
    fields
        .iter()
        .enumerate()
        .all(|(i, (id, _))| u32::try_from(i).is_ok_and(|i| id.get() == i))
}

struct TypePrinter<'a> {
    table: &'a TypeTable,
    /// The name each entry is written as, if it is not written out.
    names: &'a [Option<String>],
    out: String,
}

impl TypePrinter<'_> {
    fn slot(&mut self, s: Slot) {
        match s {
            Slot::Primitive(p) => self.out.push_str(p.name()),
            Slot::Ref(r) => match &self.names[r.index()] {
                Some(name) => self.out.push_str(name),
                None => self.composite(&self.table.entries()[r.index()]),
            },
        }
    }

    fn composite(&mut self, c: &Composite) {
        match c {
            Composite::Opt(t) => {
                self.out.push_str("opt ");
                self.slot(*t);
            }
            Composite::Vec(Slot::Primitive(Primitive::Nat8)) => self.out.push_str("blob"),
            Composite::Vec(t) => {
                self.out.push_str("vec ");
                self.slot(*t);
            }
            Composite::Record(fields) => {
                self.out.push_str("record {");
                let positional = positional(fields);
                for (i, &(id, t)) in fields.iter().enumerate() {
                    self.out.push_str(if i == 0 { " " } else { "; " });
                    if !positional {
                        let _ = write!(self.out, "{id} : ");
                    }
                    self.slot(t);
                }
                self.out
                    .push_str(if fields.is_empty() { "}" } else { " }" });
            }
            Composite::Variant(alternatives) => {
                self.out.push_str("variant {");
                for (i, &(id, t)) in alternatives.iter().enumerate() {
                    self.out.push_str(if i == 0 { " " } else { "; " });
                    let _ = write!(self.out, "{id}");
                    if t != Slot::NULL {
                        self.out.push_str(" : ");
                        self.slot(t);
                    }
                }
                self.out
                    .push_str(if alternatives.is_empty() { "}" } else { " }" });
            }
            Composite::Func {
                parameters,
                results,
                annotations,
            } => {
                self.out.push_str("func ");
                self.function(parameters, results, annotations);
            }
            Composite::Service(methods) => {
                self.out.push_str("service ");
                self.methods(methods, false);
            }
            Composite::Future { .. } => {
                unreachable!("a description has no future types")
            }
        }
    }

    fn function(&mut self, parameters: &[Slot], results: &[Slot], annotations: &[Annotation]) {
        self.parameters(parameters);
        self.out.push_str(" -> ");
        self.parameters(results);
        for a in annotations {
            self.out.push(' ');
            self.out.push_str(a.name());
        }
    }

    fn parameters(&mut self, types: &[Slot]) {
        self.out.push('(');
        for (i, &t) in types.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.slot(t);
        }
        self.out.push(')');
    }

    /// A service's methods, each on a line of its own in a service declaration, and on
    /// one line in a type.
    fn methods(&mut self, methods: &[(String, Slot)], lines: bool) {
        self.out.push('{');
        for (i, (name, t)) in methods.iter().enumerate() {
            self.out.push_str(match (lines, i) {
                (true, _) => "\n  ",
                (false, 0) => " ",
                (false, _) => "; ",
            });
            write_name(&mut self.out, name);
            self.out.push_str(" : ");
            match *t {
                Slot::Ref(r) if self.names[r.index()].is_none() => {
                    match &self.table.entries()[r.index()] {
                        Composite::Func {
                            parameters,
                            results,
                            annotations,
                        } => self.function(parameters, results, annotations),
                        _ => unreachable!("a method is of a function type"),
                    }
                }
                t => self.slot(t),
            }
            if lines {
                self.out.push(';');
            }
        }
        self.out.push_str(match (lines, methods.is_empty()) {
            (_, true) => "}",
            (true, false) => "\n}",
            (false, false) => " }",
        });
    }
}

/// A name, as an identifier if it is one, and as a text literal if not.
fn write_name(out: &mut String, name: &str) {
    if is_identifier(name) {
        out.push_str(name);
    } else {
        write_text(out, name);
    }
}

/// Text as a text literal (`lean/Spec/TextValues.md`, Section 3.5): a control character
/// escaped as `\u{…}`, and every other character as it is, but `"` and `\`.
fn write_text(out: &mut String, text: &str) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0'..='\u{1f}' | '\u{7f}' => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(feature = "value")]
pub use values::{print_arguments, print_value};

#[cfg(feature = "value")]
mod values {
    use alloc::string::String;
    use core::fmt::Write;

    use candid_value::Value;

    use super::{positional, write_name, write_text};

    /// Print values as an argument sequence (`lean/Spec/TextValues.md`, Section 4), which
    /// reads back, at the values' types, as the values -- but a NaN, which no literal
    /// denotes, and which is printed `nan`, which reads as nothing.
    ///
    /// Nothing is annotated, so what is printed reads back at the values' types, not
    /// without them: `(1 : nat8)` is printed `(1)`.
    pub fn print_arguments(values: &[Value]) -> String {
        let mut out = String::from("(");
        for (i, v) in values.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write_value(&mut out, v);
        }
        out.push(')');
        out
    }

    /// Print a value as an expression (`lean/Spec/TextValues.md`, Section 4), which reads
    /// back, at the value's type, as the value: as [`print_arguments`] prints each.
    pub fn print_value(value: &Value) -> String {
        let mut out = String::new();
        write_value(&mut out, value);
        out
    }

    fn write_value(out: &mut String, v: &Value) {
        let _ = match v {
            Value::Null => write!(out, "null"),
            Value::Bool(b) => write!(out, "{b}"),
            Value::Nat(n) => write!(out, "{n}"),
            Value::Int(n) => write!(out, "{n}"),
            Value::Nat8(n) => write!(out, "{n}"),
            Value::Nat16(n) => write!(out, "{n}"),
            Value::Nat32(n) => write!(out, "{n}"),
            Value::Nat64(n) => write!(out, "{n}"),
            Value::Int8(n) => write!(out, "{n}"),
            Value::Int16(n) => write!(out, "{n}"),
            Value::Int32(n) => write!(out, "{n}"),
            Value::Int64(n) => write!(out, "{n}"),
            Value::Float32(f) => write_float(out, f.get()),
            Value::Float64(f) => write_float(out, f.get()),
            Value::Text(s) => {
                write_text(out, s);
                Ok(())
            }
            Value::Opt(v) => {
                out.push_str("opt ");
                write_value(out, v);
                Ok(())
            }
            Value::Vec(elements) => {
                out.push_str("vec {");
                for (i, e) in elements.iter().enumerate() {
                    out.push_str(if i == 0 { " " } else { "; " });
                    write_value(out, e);
                }
                out.push_str(if elements.is_empty() { "}" } else { " }" });
                Ok(())
            }
            Value::Blob(bytes) => {
                out.push_str("blob ");
                write_blob(out, bytes);
                Ok(())
            }
            Value::Record(record) => {
                let fields = record.fields();
                let positional = positional(fields);
                out.push_str("record {");
                for (i, (id, v)) in fields.iter().enumerate() {
                    out.push_str(if i == 0 { " " } else { "; " });
                    if !positional {
                        let _ = write!(out, "{id} = ");
                    }
                    write_value(out, v);
                }
                out.push_str(if fields.is_empty() { "}" } else { " }" });
                Ok(())
            }
            Value::Variant(id, v) => {
                let _ = write!(out, "variant {{ {id}");
                if **v != Value::Null {
                    out.push_str(" = ");
                    write_value(out, v);
                }
                out.push_str(" }");
                Ok(())
            }
            Value::Principal(p) => {
                out.push_str("principal ");
                write_text(out, &p.to_text());
                Ok(())
            }
            Value::Service(p) => {
                out.push_str("service ");
                write_text(out, &p.to_text());
                Ok(())
            }
            Value::Func(p, method) => {
                out.push_str("func ");
                write_text(out, &p.to_text());
                out.push('.');
                write_name(out, method);
                Ok(())
            }
        };
    }

    /// A float as Rust prints it, the shortest decimal that rounds back to it, which
    /// always has a point or an exponent, so that it is a float literal. An infinity is
    /// `1e999`, which rounds to it in either format, and a NaN `nan`.
    fn write_float<F>(out: &mut String, f: F) -> core::fmt::Result
    where
        F: core::fmt::Debug + Into<f64> + Copy,
    {
        let wide: f64 = f.into();
        if wide.is_nan() {
            out.push_str("nan");
            Ok(())
        } else if wide.is_infinite() {
            out.push_str(if wide < 0.0 { "-1e999" } else { "1e999" });
            Ok(())
        } else {
            write!(out, "{f:?}")
        }
    }

    /// Bytes as a text literal: printable ASCII as it is, but `"` and `\`, and every other
    /// byte as `\` and two hexadecimal digits.
    fn write_blob(out: &mut String, bytes: &[u8]) {
        out.push('"');
        for &b in bytes {
            match b {
                b'"' => out.push_str("\\\""),
                b'\\' => out.push_str("\\\\"),
                0x20..=0x7e => out.push(char::from(b)),
                _ => {
                    let _ = write!(out, "\\{b:02x}");
                }
            }
        }
        out.push('"');
    }
}
