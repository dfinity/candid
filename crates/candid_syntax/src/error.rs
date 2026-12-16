//! Why text is rejected, and where.

use alloc::boxed::Box;
use alloc::string::String;
use core::fmt;

use candid_types::{FieldId, Malformation};

/// A range of the text, in bytes: `start..end`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Span {
    /// The offset of the first byte.
    pub start: usize,
    /// The offset just past the last byte.
    pub end: usize,
}

impl Span {
    /// The bytes from `start` up to `end`.
    pub const fn new(start: usize, end: usize) -> Self {
        Span { start, end }
    }

    /// The line and column `start` is at in `text`, each counted from 1, the column in
    /// characters. An offset inside a character is taken as that character's start, and
    /// one past the end as the end.
    pub fn line_and_column(&self, text: &str) -> (usize, usize) {
        let mut start = self.start.min(text.len());
        while !text.is_char_boundary(start) {
            start -= 1;
        }
        let before = &text[..start];
        let line = before.matches('\n').count() + 1;
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        (line, before[line_start..].chars().count() + 1)
    }
}

/// Why text was rejected, and the part of it the problem is in.
///
/// The conformance vectors say only *that* text is rejected; the reason and the span are
/// for people.
///
/// It is one pointer, so that a `Result` holding it is small: the parser returns one from
/// every level of a nested type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ReadError(Box<Rejected>);

const _: () = assert!(core::mem::size_of::<ReadError>() == core::mem::size_of::<usize>());

#[derive(Clone, PartialEq, Eq, Debug)]
struct Rejected {
    span: Span,
    rejection: Rejection,
    path: Option<String>,
}

impl ReadError {
    #[cold]
    pub(crate) fn new(span: Span, rejection: Rejection) -> Self {
        ReadError(Box::new(Rejected {
            span,
            rejection,
            path: None,
        }))
    }

    /// The same error, in the description at `path`, with its span taken back by `base`:
    /// from the offsets of all the texts read together to those of that one.
    pub(crate) fn located(mut self, path: Option<String>, base: usize) -> Self {
        self.0.path = path;
        self.0.span = Span::new(self.0.span.start - base, self.0.span.end - base);
        self
    }

    /// The part of the text the problem is in: of the description at [`ReadError::path`].
    pub fn span(&self) -> Span {
        self.0.span
    }

    /// The path of the description the problem is in, as [`Files`](crate::Files) was
    /// asked for it. `None` for text given to [`read_description`](crate::read_description).
    pub fn path(&self) -> Option<&str> {
        self.0.path.as_deref()
    }

    /// What the problem is.
    pub fn rejection(&self) -> &Rejection {
        &self.0.rejection
    }
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(path) = &self.0.path {
            write!(f, "{path}: ")?;
        }
        write!(f, "at byte {}: {}", self.0.span.start, self.0.rejection)
    }
}

impl core::error::Error for ReadError {}

/// One reason text is rejected.
///
/// All are rejections the spec requires (`lean/Spec/TextValues.md`, `lean/Spec/Did.md`),
/// except the resource limits it allows (`lean/Spec/Did.md`, Section 8), which
/// [`Rejection::is_resource_limit`] tells apart.
#[derive(Clone, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum Rejection {
    // Tokens (`lean/Spec/TextValues.md`, Section 3).
    /// A character that starts no token.
    UnexpectedCharacter(char),
    /// A block comment that the text ends inside.
    UnterminatedComment,
    /// A text literal that the text ends inside.
    UnterminatedText,
    /// A raw control character, or U+007F, inside a text literal: it must be escaped.
    ControlCharacter(char),
    /// A `\` followed by a character that starts no escape.
    UnknownEscape(char),
    /// A byte escape without two hexadecimal digits, or a malformed `\u{...}`.
    MalformedEscape,
    /// A `\u{...}` whose value is not a Unicode scalar value.
    NotScalarValue,
    /// A `+` or `-` not immediately followed by a number.
    SignWithoutNumber,

    // Syntax (`lean/Spec/Did.md`, Sections 4 and 5).
    /// Something other than what the grammar allows here.
    Expected {
        /// What the grammar allows.
        expected: &'static str,
        /// What the text has instead.
        found: String,
    },
    /// A label of `2^32` or more.
    FieldIdOutOfRange,
    /// A positional field after a field of id `2^32 - 1`.
    PositionalFieldAfterLast,
    /// A record or variant with two fields of this id, after labels are hashed and
    /// positions numbered.
    DuplicateField(FieldId),
    /// Two parameters, or two results, of one function with this name.
    DuplicateParameter(String),
    /// Two methods of one service with this name.
    DuplicateMethod(String),
    /// A field, parameter, method or import path that is not UTF-8, or a text literal
    /// read as a `text` value.
    NotUtf8,
    /// A `principal`, `service` or `func` whose text literal is not the textual form of a
    /// principal (`lean/Spec/TextValues.md`, Appendix A).
    NotPrincipal,

    // Meaning (`lean/Spec/Did.md`, Sections 5.2, 5.3 and 6).
    /// A type name defined twice.
    DuplicateDefinition(String),
    /// A definition of a primitive type's name, such as `type nat = text`.
    PrimitiveTypeName(String),
    /// A type name that is not defined.
    UnboundName(String),
    /// A name whose chain of definitions never reaches anything but names, such as
    /// `type A = A`.
    NotProductive(String),
    /// A type that is not well-formed: a method that is not a function, or a function
    /// with annotations it may not have together.
    Malformed(Malformation),
    /// A service declaration whose type is not a service type.
    NotServiceType,
    /// An import of a description, at this path, that cannot be read.
    CannotImport(String),
    /// An import of the empty path, which names no file.
    EmptyPath,
    /// An import of a description, at this path, that imports the importer, directly or
    /// indirectly.
    ImportCycle(String),
    /// `import service` of a description, at this path, that provides no methods.
    ImportedServiceWithoutMethods(String),
    /// `import service` of a description, at this path, whose service declaration is a
    /// constructor.
    ImportedConstructor(String),

    // Values at their types (`lean/Spec/TextValues.md`, Section 5).
    /// A value that no rule gives a meaning at the type it is read at: `1` at `text`, or
    /// `5` at `opt nat`.
    NotOfType,
    /// An integer literal outside the range of the integer type it is read at.
    OutOfRange,
    /// A record without this field, whose type does not accept `null`.
    MissingField(FieldId),
    /// A variant whose alternative, of this id, the variant type does not have.
    UnknownAlternative(FieldId),
    /// Fewer arguments than types, and the type of the argument at this position, counted
    /// from 0, does not accept `null`.
    MissingArgument(usize),
    /// An annotation whose type is not the type its value is read at.
    NotEquivalent,
    /// Read without types: an element of a vector whose type does not join the types of the
    /// elements before it (`lean/Spec/TextValues.md`, Section 6.3).
    NoJoin,

    // Resource limits (`lean/Spec/Did.md`, Section 8, and `lean/Spec/TextValues.md`,
    // Section 8).
    /// Types, or values, nested deeper than [`Limits::depth`](crate::Limits::depth).
    TooDeep,
    /// An integer with more significant digits than
    /// [`Limits::digits`](crate::Limits::digits).
    TooManyDigits,
    /// Values that would take more than [`Limits::values`](crate::Limits::values) to build.
    TooManyValues,
    /// An import graph of more descriptions than
    /// [`Limits::descriptions`](crate::Limits::descriptions).
    TooManyDescriptions,
    /// Descriptions whose texts together are longer than a `usize` can count: 4 GiB, on a
    /// 32-bit target.
    TooMuchText,
}

impl Rejection {
    /// Whether this is a limit on resources, which the spec allows an implementation to
    /// set, rather than a rejection the spec requires.
    pub fn is_resource_limit(&self) -> bool {
        matches!(
            self,
            Rejection::TooDeep
                | Rejection::TooManyDigits
                | Rejection::TooManyValues
                | Rejection::TooManyDescriptions
                | Rejection::TooMuchText
        )
    }
}

impl fmt::Display for Rejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Rejection::UnexpectedCharacter(c) => write!(f, "unexpected character {c:?}"),
            Rejection::UnterminatedComment => f.write_str("unterminated block comment"),
            Rejection::UnterminatedText => f.write_str("unterminated text literal"),
            Rejection::ControlCharacter(c) => write!(
                f,
                "raw control character U+{:04X} in a text literal",
                u32::from(*c)
            ),
            Rejection::UnknownEscape(c) => write!(f, "unknown escape \\{c}"),
            Rejection::MalformedEscape => f.write_str("malformed escape"),
            Rejection::NotScalarValue => f.write_str("\\u{...} is not a Unicode scalar value"),
            Rejection::SignWithoutNumber => {
                f.write_str("a sign must be immediately followed by a number")
            }
            Rejection::Expected { expected, found } => {
                write!(f, "expected {expected}, found {found}")
            }
            Rejection::FieldIdOutOfRange => f.write_str("field id out of range"),
            Rejection::PositionalFieldAfterLast => {
                f.write_str("a positional field after id 2^32 - 1")
            }
            Rejection::DuplicateField(id) => write!(f, "field id {id} occurs twice"),
            Rejection::DuplicateParameter(name) => write!(f, "parameter {name:?} occurs twice"),
            Rejection::DuplicateMethod(name) => write!(f, "method {name:?} occurs twice"),
            Rejection::NotUtf8 => f.write_str("text that must be UTF-8 is not"),
            Rejection::NotPrincipal => f.write_str("not the textual form of a principal"),
            Rejection::NotOfType => f.write_str("the value is not of the type it is read at"),
            Rejection::OutOfRange => f.write_str("the number is out of its type's range"),
            Rejection::MissingField(id) => write!(
                f,
                "field {id} is missing, and its type does not accept null"
            ),
            Rejection::UnknownAlternative(id) => {
                write!(f, "the variant type has no alternative {id}")
            }
            Rejection::MissingArgument(i) => write!(
                f,
                "argument {i} is missing, and its type does not accept null"
            ),
            Rejection::NotEquivalent => {
                f.write_str("the annotation's type is not the type the value is read at")
            }
            Rejection::NoJoin => {
                f.write_str("the element's type does not join the types of the elements before it")
            }
            Rejection::DuplicateDefinition(name) => write!(f, "type {name} is defined twice"),
            Rejection::PrimitiveTypeName(name) => {
                write!(f, "{name} is the name of a primitive type")
            }
            Rejection::UnboundName(name) => write!(f, "type name {name} is not defined"),
            Rejection::NotProductive(name) => write!(f, "type name {name} is not productive"),
            Rejection::Malformed(m) => write!(f, "a type is not well-formed: {m}"),
            Rejection::NotServiceType => {
                f.write_str("the service declaration is not a service type")
            }
            Rejection::CannotImport(path) => write!(f, "cannot read {path:?}"),
            Rejection::EmptyPath => f.write_str("an empty import path names no file"),
            Rejection::ImportCycle(path) => write!(f, "an import cycle through {path:?}"),
            Rejection::ImportedServiceWithoutMethods(path) => {
                write!(
                    f,
                    "{path:?} is imported as a service, and provides no methods"
                )
            }
            Rejection::ImportedConstructor(path) => {
                write!(
                    f,
                    "{path:?} is imported as a service, and declares a constructor"
                )
            }
            Rejection::TooDeep => f.write_str("types or values nest deeper than the limit"),
            Rejection::TooManyDigits => {
                f.write_str("an integer has more significant digits than the limit")
            }
            Rejection::TooManyValues => f.write_str("the values are more than the limit"),
            Rejection::TooManyDescriptions => {
                f.write_str("the import graph has more descriptions than the limit")
            }
            Rejection::TooMuchText => {
                f.write_str("the descriptions' texts together are longer than can be counted")
            }
        }
    }
}
