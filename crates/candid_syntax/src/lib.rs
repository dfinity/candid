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
//! [`read_description_file`] does all three, reading the description and those it imports
//! through [`Files`], and gives an [`Interface`]: the type each name denotes and the
//! service's, in one [`TypeTable`](candid_types::TypeTable), with recursion as cycles in
//! the table. [`read_description`] reads a description given as text, with nothing to
//! import. With the `std` feature, [`Directory`] reads from the file system.
//!
//! Nothing here recurses without a bound: the lexer is a loop, the parser's recursion is
//! bounded by [`Limits::depth`], and every later step recurses only as deep as the parse.
//!
//! No global state, no serde. `no_std` without the `std` feature.

#![no_std]

extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

mod description;
#[cfg(feature = "std")]
mod directory;
mod error;
mod import;
mod interface;
mod lex;
mod parser;

use alloc::borrow::ToOwned;

#[cfg(feature = "std")]
pub use directory::Directory;
pub use error::{ReadError, Rejection, Span};
pub use import::{Files, normalize};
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
    /// The most descriptions an import graph may have, the one being read among them.
    ///
    /// A description from an untrusted source names files to read; each is read and
    /// parsed once, and checked again on its own if it declares a service. The default is
    /// 256.
    pub descriptions: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            depth: 256,
            descriptions: 256,
        }
    }
}

impl Limits {
    /// These limits, with `depth` instead.
    pub const fn with_depth(self, depth: usize) -> Self {
        Limits { depth, ..self }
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

#[cfg(test)]
mod tests;
