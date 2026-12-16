//! Candid's textual forms: interface descriptions, the `.did` files of
//! `lean/Spec/Did.md`, and values as text (`lean/Spec/TextValues.md`).
//!
//! A transcription of `lean/Candid/Text/` and `lean/Candid/Did/`, held to the `did`
//! conformance vectors. One lexer serves both forms, as the two specs share one lexical
//! structure.
//!
//! A description is read in three steps (`lean/Spec/Did.md`, Section 2):
//!
//! ```text
//! text ──parse──▶ imports, definitions ──expand──▶ definitions ──check──▶ interface
//!                 and service                      and service
//! ```
//!
//! [`read_description_file`] does all three, reading the description and those it imports
//! through [`Files`], and gives an [`Interface`]: the type each name denotes and the
//! service's, in one [`TypeTable`](candid_types::TypeTable), with recursion as cycles in
//! the table. [`read_description`] reads a description given as text, with nothing to
//! import. With the `std` feature, [`Directory`] reads from the file system.
//!
//! With the `value` feature, `read_arguments` reads text as an argument sequence at the
//! receiver's types, into `candid_value::Value`s:
//!
//! ```text
//! text ──parse──▶ expressions ──elaborate at the types──▶ values
//! ```
//!
//! Nothing here recurses without a bound: the lexer is a loop, the parser's recursion is
//! bounded by [`Limits::depth`], and every later step recurses only as deep as the parse.
//!
//! No global state, no serde. `no_std` without the `std` and `value` features: `value`
//! needs `candid_value`, which is not.

#![no_std]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

mod description;
#[cfg(feature = "std")]
mod directory;
#[cfg(feature = "value")]
mod elaborate;
mod error;
#[cfg(feature = "value")]
mod expression;
mod import;
mod interface;
mod lex;
#[cfg(feature = "value")]
mod number;
mod parser;

use alloc::borrow::ToOwned;

#[cfg(feature = "std")]
pub use directory::Directory;
pub use error::{ReadError, Rejection, Span};
pub use import::{Files, normalize};
pub use interface::{Interface, ServiceDeclaration};

/// Bounds on the resources reading text may take (`lean/Spec/Did.md`, Section 8, and
/// `lean/Spec/TextValues.md`, Section 7). Each is a resource limit: text that runs into one
/// is rejected though the spec gives it a meaning.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub struct Limits {
    /// The deepest types and values may nest: each type inside another, each method's
    /// function type inside its service, and each value inside another, parentheses
    /// included, is a level. The types of a value's annotations count from the level the
    /// value is at.
    ///
    /// Reading nests on the stack as the types and values do: on x86-64, about 420 bytes
    /// a level of type `opt`, 920 of type `record` and 1,150 of `func`, the most; and of
    /// values, 460 a level of `opt`, 770 of parentheses, 980 of `vec` and 1,080 of
    /// `record`. The default of 256 takes under 300 KiB at worst, under a third of the 1
    /// MiB stack a Rust canister has, and is far deeper than any description or value
    /// written by hand or generated from a program.
    pub depth: usize,
    /// The most descriptions an import graph may have, the one being read among them.
    ///
    /// A description from an untrusted source names files to read; each is read and
    /// parsed once, and checked again on its own if it declares a service. The default is
    /// 256.
    pub descriptions: usize,
    /// The most significant digits an integer literal read at `nat` or `int` may have,
    /// without its leading zeros.
    ///
    /// Converting a number from decimal takes time quadratic in its digits. The default
    /// of 10,000 is a number of over 33,000 bits, which takes about a million operations
    /// on 64-bit words to read. An integer read at a type of fixed width needs no
    /// conversion past the first few digits, and a float is read by Rust's own parser, in
    /// time linear in its digits, so neither has a limit.
    pub digits: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            depth: 256,
            descriptions: 256,
            digits: 10_000,
        }
    }
}

impl Limits {
    /// These limits, with `depth` instead.
    pub const fn with_depth(self, depth: usize) -> Self {
        Limits { depth, ..self }
    }

    /// These limits, with `digits` instead.
    pub const fn with_digits(self, digits: usize) -> Self {
        Limits { digits, ..self }
    }

    /// These limits, with `descriptions` instead.
    pub const fn with_descriptions(self, descriptions: usize) -> Self {
        Limits {
            descriptions,
            ..self
        }
    }
}

/// Read a description given as text (`lean/Spec/Did.md`): its interface, or why it is
/// rejected. It has nothing to import from: it is read as the file `main.did`, alone, so
/// an import is rejected as a file that cannot be read, and `import "main.did"` as a
/// cycle.
pub fn read_description(text: &str, limits: &Limits) -> Result<Interface, ReadError> {
    const LOCATION: &str = "main.did";
    let files = |path: &str| (path == LOCATION).then(|| text.to_owned());
    let mut sources = import::Sources::new(None);
    import::read(&files, LOCATION, limits, &mut sources).map_err(|e| sources.locate(e))
}

/// Read the description at `path`, and those it imports, from `files`
/// (`lean/Spec/Did.md`): its interface, or why it is rejected. An error says which
/// description it is in, by [`ReadError::path`].
///
/// `path` is resolved as an import's would be -- normalized, and rejected if empty -- and
/// each import against the directory of the description that contains it, so that every
/// path [`Files`] is asked for is relative to where `files` reads from, or absolute.
pub fn read_description_file(
    path: &str,
    files: &impl Files,
    limits: &Limits,
) -> Result<Interface, ReadError> {
    let mut sources = import::Sources::new(Some(path));
    import::read(files, path, limits, &mut sources).map_err(|e| sources.locate(e))
}

/// Read text as an argument sequence at the receiver's `types`, each a slot of `table`
/// (`lean/Spec/TextValues.md`): the values, or why the text is rejected.
///
/// The values are of the receiver's types: an integer at `nat8` is a `Value::Nat8`, and a
/// record has every field its type has, those the text leaves out `null`. Arguments past
/// the types are ignored, though their annotations must hold, and types past the
/// arguments must accept `null`. A type name in an annotation is unbound: there is no
/// environment of definitions to resolve it in.
///
/// A slot that does not resolve in `table` accepts no value.
#[cfg(feature = "value")]
pub fn read_arguments(
    text: &str,
    table: &candid_types::TypeTable,
    types: &[candid_types::Slot],
    limits: &Limits,
) -> Result<alloc::vec::Vec<candid_value::Value>, ReadError> {
    let tokens = lex::lex(text, 0)?;
    let (arguments, span) = parser::Parser::new(tokens, text.len(), *limits).arguments()?;
    elaborate::elaborate_arguments(table, &arguments, types, span, limits.digits)
}

#[cfg(test)]
mod tests;
#[cfg(all(test, feature = "value"))]
mod value_tests;
