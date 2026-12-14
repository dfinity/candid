//! Candid's textual forms: interface descriptions, the `.did` files of
//! `lean/Spec/Did.md`, and, to come, values as text (`lean/Spec/TextValues.md`).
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
//! [`read_description`] does all three, and gives an [`Interface`]: the type each name
//! denotes and the service's, in one [`TypeTable`](candid_types::TypeTable), with
//! recursion as cycles in the table. Expanding imports is not here yet: a description
//! that imports another is rejected, as one whose imports cannot be read.
//!
//! Nothing here recurses without a bound: the lexer is a loop, the parser's recursion is
//! bounded by [`Limits::depth`], and every later step recurses only as deep as the parse.
//!
//! No global state, no serde. `no_std`.

#![no_std]

extern crate alloc;

mod description;
mod error;
mod interface;
mod lex;
mod parser;

pub use error::{ReadError, Rejection, Span};
pub use interface::{Interface, ServiceDeclaration};

/// Bounds on the resources reading text may take (`lean/Spec/Did.md`, Section 8). Each is
/// a resource limit: text that runs into one is rejected though the spec gives it a
/// meaning.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub struct Limits {
    /// The deepest types may nest: each type inside another, and each method's function
    /// type inside its service, is a level.
    ///
    /// Reading nests on the stack as the types do: on x86-64, about 420 bytes a level of
    /// `opt`, 920 of `record` and 1,150 of `func`, the most. The default of 256 takes
    /// under 300 KiB at worst, under a third of the 1 MiB stack a Rust canister has, and is
    /// far deeper than any description written by hand or generated from a program.
    pub depth: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { depth: 256 }
    }
}

impl Limits {
    /// These limits, with `depth` instead.
    pub const fn with_depth(self, depth: usize) -> Self {
        Limits { depth, ..self }
    }
}

/// Read a description (`lean/Spec/Did.md`): its interface, or why it is rejected.
pub fn read_description(text: &str, limits: &Limits) -> Result<Interface, ReadError> {
    let tokens = lex::lex(text)?;
    let description = parser::Parser::new(tokens, text.len(), *limits).description()?;
    if let Some(import) = description.imports.first() {
        return Err(ReadError::new(
            import.span,
            Rejection::CannotImport(import.path.clone()),
        ));
    }
    interface::check(&description)
}

#[cfg(test)]
mod tests;
