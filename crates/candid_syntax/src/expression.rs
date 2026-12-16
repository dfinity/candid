//! The syntax of values as text (`lean/Spec/TextValues.md`, Section 4). A transcription of
//! the expression half of `lean/Candid/Text/Parse.lean`.
//!
//! Parsing produces [`Expression`], the abstract syntax of Section 4.2, with every field
//! id explicit: labels hashed, positional fields numbered, and a record that repeats an id
//! rejected here, since that does not depend on the type. A number keeps its digits, as the
//! lexer gives them; its value is worked out by elaboration, which knows the type. A type
//! in an annotation is parsed by [`Parser::type_expression`], as in a description.
//!
//! Each expression nested in another is a level of [`Limits::depth`](crate::Limits::depth),
//! shared with the types of the annotations inside it.

use alloc::boxed::Box;
use alloc::vec::Vec;

use candid_types::FieldId;
use candid_value::Principal;

use crate::error::{ReadError, Rejection, Span};
use crate::lex::{FloatLiteral, IntLiteral, Keyword, Punctuation, TokenKind};
use crate::parser::{Parser, TypeExpression, number_fields, utf8};

/// An expression, and the text it was written as.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Expression {
    pub(crate) kind: ExpressionKind,
    pub(crate) span: Span,
}

/// The abstract syntax of Section 4.2.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum ExpressionKind {
    Int(IntLiteral),
    Float(FloatLiteral),
    /// A text literal's bytes, which need not be UTF-8: whether they must be depends on
    /// the type.
    Text(Vec<u8>),
    Bool(bool),
    Null,
    Opt(Box<Expression>),
    Vec(Vec<Expression>),
    Blob(Vec<u8>),
    /// Field ids distinct, in the order written.
    Record(Vec<(FieldId, Expression)>),
    Variant(FieldId, Box<Expression>),
    Principal(Box<Principal>),
    Service(Box<Principal>),
    Func(Box<Principal>, alloc::string::String),
    /// The type is boxed, as it is large, to keep every expression small: the parser
    /// holds one at every level it nests.
    Annotated(Box<Expression>, Box<TypeExpression>),
}

// The parser holds an expression at every level it nests, on a canister's 1 MiB stack
// (`Limits::depth`): a large variant would make every level that size.
const _: () = assert!(core::mem::size_of::<Expression>() <= 64);

/// The longest text of a principal (`lean/Spec/TextValues.md`, Appendix A): 29 bytes and
/// their checksum, in base32, in groups of five.
const PRINCIPAL_TEXT_LENGTH: usize = 63;

impl Parser<'_> {
    /// `arguments`, and nothing after it, with the span from `(` to `)`.
    pub(crate) fn arguments(&mut self) -> Result<(Vec<Expression>, Span), ReadError> {
        let start = self.next_span();
        self.expect(Punctuation::LeftParenthesis)?;
        let arguments = self.separated(
            Punctuation::Comma,
            Punctuation::RightParenthesis,
            Self::annotated,
        )?;
        let span = self.since(start);
        if !self.at_end() {
            return Err(self.unexpected("the end of the arguments"));
        }
        Ok((arguments, span))
    }

    /// `annotated`: an expression, optionally followed by `: type`.
    fn annotated(&mut self) -> Result<Expression, ReadError> {
        let start = self.next_span();
        let e = self.expression()?;
        if self.accept(Punctuation::Colon) {
            let t = self.type_expression()?;
            return Ok(Expression {
                kind: ExpressionKind::Annotated(Box::new(e), Box::new(t)),
                span: self.since(start),
            });
        }
        Ok(e)
    }

    /// `expression`, one level deeper.
    fn expression(&mut self) -> Result<Expression, ReadError> {
        self.deeper(Self::expression_here)
    }

    fn expression_here(&mut self) -> Result<Expression, ReadError> {
        let start = self.next_span();
        let token = self.next("a value")?;
        let kind = match token.kind {
            TokenKind::Punctuation(Punctuation::LeftParenthesis) => {
                let e = self.annotated()?;
                self.expect(Punctuation::RightParenthesis)?;
                return Ok(Expression {
                    kind: e.kind,
                    span: self.since(start),
                });
            }
            TokenKind::Int(i) => ExpressionKind::Int(i),
            TokenKind::Float(f) => ExpressionKind::Float(f),
            TokenKind::Text(bytes) => ExpressionKind::Text(bytes),
            TokenKind::Keyword(Keyword::True) => ExpressionKind::Bool(true),
            TokenKind::Keyword(Keyword::False) => ExpressionKind::Bool(false),
            TokenKind::Keyword(Keyword::Null) => ExpressionKind::Null,
            TokenKind::Keyword(Keyword::Opt) => ExpressionKind::Opt(Box::new(self.expression()?)),
            TokenKind::Keyword(Keyword::Vec) => {
                self.expect(Punctuation::LeftBrace)?;
                ExpressionKind::Vec(self.separated(
                    Punctuation::Semicolon,
                    Punctuation::RightBrace,
                    Self::annotated,
                )?)
            }
            TokenKind::Keyword(Keyword::Blob) => ExpressionKind::Blob(self.text_literal()?.0),
            TokenKind::Keyword(Keyword::Record) => {
                self.expect(Punctuation::LeftBrace)?;
                let fields =
                    self.separated(Punctuation::Semicolon, Punctuation::RightBrace, Self::field)?;
                ExpressionKind::Record(number_fields(fields)?)
            }
            TokenKind::Keyword(Keyword::Variant) => {
                self.expect(Punctuation::LeftBrace)?;
                let span = self.next_span();
                let Some(label) = self.label() else {
                    return Err(self.unexpected("a variant field"));
                };
                let id = label?;
                self.skip(1);
                let e = if self.accept(Punctuation::Equals) {
                    self.annotated()?
                } else {
                    Expression {
                        kind: ExpressionKind::Null,
                        span,
                    }
                };
                self.expect(Punctuation::RightBrace)?;
                ExpressionKind::Variant(id, Box::new(e))
            }
            TokenKind::Keyword(Keyword::Principal) => {
                ExpressionKind::Principal(self.principal_literal()?)
            }
            TokenKind::Keyword(Keyword::Service) => {
                ExpressionKind::Service(self.principal_literal()?)
            }
            TokenKind::Keyword(Keyword::Func) => {
                let p = self.principal_literal()?;
                self.expect(Punctuation::Period)?;
                let Some(method) = self.name() else {
                    return Err(self.unexpected("a method name"));
                };
                let method = method?;
                self.skip(1);
                ExpressionKind::Func(p, method)
            }
            _ => {
                self.back();
                return Err(self.unexpected("a value"));
            }
        };
        Ok(Expression {
            kind,
            span: self.since(start),
        })
    }

    /// A record field: `label = annotated`, or `annotated` alone, positional. One token of
    /// lookahead, `=` or not, tells them apart.
    fn field(&mut self) -> Result<(Option<FieldId>, Span, Expression), ReadError> {
        let span = self.next_span();
        if self.peek(1) == Some(&TokenKind::Punctuation(Punctuation::Equals)) {
            if let Some(label) = self.label() {
                let id = label?;
                self.skip(2);
                return Ok((Some(id), span, self.annotated()?));
            }
        }
        Ok((None, span, self.annotated()?))
    }

    /// The bytes of a text literal, which must be next, and its span.
    fn text_literal(&mut self) -> Result<(Vec<u8>, Span), ReadError> {
        let span = self.next_span();
        match self.peek(0) {
            Some(TokenKind::Text(_)) => {}
            _ => return Err(self.unexpected("a text literal")),
        }
        let TokenKind::Text(bytes) = self.next("a text literal")?.kind else {
            unreachable!("the next token is a text literal")
        };
        Ok((bytes, span))
    }

    /// A text literal that is the textual form of a principal (Appendix A).
    fn principal_literal(&mut self) -> Result<Box<Principal>, ReadError> {
        let (bytes, span) = self.text_literal()?;
        let text = utf8(&bytes, span)?;
        // Checked before decoding, so that a long text costs nothing.
        if text.len() > PRINCIPAL_TEXT_LENGTH {
            return Err(ReadError::new(span, Rejection::NotPrincipal));
        }
        Principal::from_text(&text)
            .map(Box::new)
            .map_err(|_| ReadError::new(span, Rejection::NotPrincipal))
    }
}
