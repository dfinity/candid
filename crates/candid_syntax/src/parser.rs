//! The syntax of types (`lean/Spec/Did.md`, Section 4), as written in descriptions and in
//! annotations of values. A transcription of the type half of
//! `lean/Candid/Text/Parse.lean`.
//!
//! Parsing produces [`TypeExpression`]: nested, as written, with names kept and field ids
//! explicit. Labels are hashed, positional fields numbered, and a repeated id, parameter
//! name or method name is rejected here, since none of that depends on what names mean.
//!
//! The parser is recursive descent over the tokens. Lean bounds its recursion with fuel
//! that is never exhausted; here [`Limits::depth`] bounds it, as a resource limit: each
//! type nested in another is a level.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use candid_types::{Annotation, FieldId, Primitive, hash_field_name};

use crate::Limits;
use crate::error::{ReadError, Rejection, Span};
use crate::lex::{Keyword, Label, Punctuation, Token, TokenKind};

/// A type as written. Names are kept: resolving them is the environment's business.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct TypeExpression {
    pub(crate) kind: TypeKind,
    pub(crate) span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum TypeKind {
    Primitive(Primitive),
    Name(String),
    Opt(Box<TypeExpression>),
    Vec(Box<TypeExpression>),
    /// Field ids distinct, in the order written.
    Record(Vec<(FieldId, TypeExpression)>),
    /// Field ids distinct, in the order written.
    Variant(Vec<(FieldId, TypeExpression)>),
    Func {
        parameters: Vec<TypeExpression>,
        results: Vec<TypeExpression>,
        /// As written: whether they may repeat, or combine, is well-formedness, checked on
        /// the table.
        annotations: Vec<Annotation>,
    },
    /// Method names distinct, in the order written.
    Service(Vec<(String, TypeExpression)>),
}

/// Primitive types that are spelled as identifiers. `null` and `principal` are keywords,
/// and are parsed as such.
pub(crate) fn primitive_of_name(name: &str) -> Option<Primitive> {
    Primitive::from_name(name).filter(|p| !matches!(p, Primitive::Null | Primitive::Principal))
}

/// An annotation's name. Annotations are identifiers, not keywords: they mean an
/// annotation only after a function's results (`lean/Spec/Did.md`, Section 4.1).
fn annotation_of_name(name: &str) -> Option<Annotation> {
    match name {
        "query" => Some(Annotation::Query),
        "oneway" => Some(Annotation::Oneway),
        "composite_query" => Some(Annotation::CompositeQuery),
        _ => None,
    }
}

/// Text that must be UTF-8: a name, or a path.
pub(crate) fn utf8(bytes: &[u8], span: Span) -> Result<String, ReadError> {
    core::str::from_utf8(bytes)
        .map(ToString::to_string)
        .map_err(|_| ReadError::new(span, Rejection::NotUtf8))
}

/// A cursor over tokens, and how deep it is.
pub(crate) struct Parser<'a> {
    tokens: Vec<Token<'a>>,
    position: usize,
    /// The length of the text, where "end of input" is.
    end: usize,
    depth: usize,
    limits: Limits,
}

impl<'a> Parser<'a> {
    pub(crate) fn new(tokens: Vec<Token<'a>>, end: usize, limits: Limits) -> Self {
        Parser {
            tokens,
            position: 0,
            end,
            depth: 0,
            limits,
        }
    }

    pub(crate) fn peek(&self, k: usize) -> Option<&TokenKind<'a>> {
        self.tokens.get(self.position + k).map(|t| &t.kind)
    }

    pub(crate) fn at_end(&self) -> bool {
        self.position >= self.tokens.len()
    }

    /// The span of the next token, or the empty span at the end of the text.
    pub(crate) fn next_span(&self) -> Span {
        self.tokens
            .get(self.position)
            .map_or(Span::new(self.end, self.end), |t| t.span)
    }

    /// The span from `start` to the end of the last token taken.
    pub(crate) fn since(&self, start: Span) -> Span {
        let end = self
            .position
            .checked_sub(1)
            .map_or(start.end, |i| self.tokens[i].span.end);
        Span::new(start.start, end.max(start.start))
    }

    pub(crate) fn skip(&mut self, n: usize) {
        self.position += n;
    }

    /// Give back the token last taken.
    pub(crate) fn back(&mut self) {
        self.position -= 1;
    }

    /// `f`, one level deeper: past [`Limits::depth`], rejected as too deep.
    pub(crate) fn deeper<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, ReadError>,
    ) -> Result<T, ReadError> {
        if self.depth >= self.limits.depth {
            return Err(ReadError::new(self.next_span(), Rejection::TooDeep));
        }
        self.depth += 1;
        let t = f(self);
        self.depth -= 1;
        t
    }

    /// An error at the next token: it is not what the grammar allows.
    pub(crate) fn unexpected(&self, expected: &'static str) -> ReadError {
        let found = match self.peek(0) {
            Some(t) => t.to_string(),
            None => "end of input".to_string(),
        };
        ReadError::new(self.next_span(), Rejection::Expected { expected, found })
    }

    /// Take the next token, which must be there.
    pub(crate) fn next(&mut self, expected: &'static str) -> Result<Token<'a>, ReadError> {
        match self.tokens.get(self.position) {
            Some(t) => {
                self.position += 1;
                Ok(t.clone())
            }
            None => Err(self.unexpected(expected)),
        }
    }

    pub(crate) fn is_punctuation(&self, p: Punctuation) -> bool {
        self.peek(0) == Some(&TokenKind::Punctuation(p))
    }

    pub(crate) fn is_keyword(&self, k: Keyword) -> bool {
        self.peek(0) == Some(&TokenKind::Keyword(k))
    }

    /// Take the punctuation `p` if it is next.
    pub(crate) fn accept(&mut self, p: Punctuation) -> bool {
        let next = self.is_punctuation(p);
        if next {
            self.position += 1;
        }
        next
    }

    pub(crate) fn expect(&mut self, p: Punctuation) -> Result<(), ReadError> {
        if self.accept(p) {
            Ok(())
        } else {
            Err(self.unexpected(p.spelling()))
        }
    }

    /// After the opening punctuation of a list: items separated by `separator`,
    /// optionally ending with one, up to `close`.
    pub(crate) fn separated<T>(
        &mut self,
        separator: Punctuation,
        close: Punctuation,
        mut item: impl FnMut(&mut Self) -> Result<T, ReadError>,
    ) -> Result<Vec<T>, ReadError> {
        let mut items = Vec::new();
        loop {
            if self.accept(close) {
                return Ok(items);
            }
            items.push(item(self)?);
            if !self.accept(separator) {
                self.expect(close)?;
                return Ok(items);
            }
        }
    }

    /// `type` (`lean/Spec/Did.md`, Section 4.1), one level deeper.
    pub(crate) fn type_expression(&mut self) -> Result<TypeExpression, ReadError> {
        self.deeper(Self::type_expression_here)
    }

    fn type_expression_here(&mut self) -> Result<TypeExpression, ReadError> {
        let start = self.next_span();
        let token = self.next("a type")?;
        let kind = match token.kind {
            TokenKind::Identifier(s) => match primitive_of_name(s) {
                Some(p) => TypeKind::Primitive(p),
                None => TypeKind::Name(s.to_string()),
            },
            TokenKind::Keyword(Keyword::Null) => TypeKind::Primitive(Primitive::Null),
            TokenKind::Keyword(Keyword::Principal) => TypeKind::Primitive(Primitive::Principal),
            TokenKind::Keyword(Keyword::Opt) => TypeKind::Opt(Box::new(self.type_expression()?)),
            TokenKind::Keyword(Keyword::Vec) => TypeKind::Vec(Box::new(self.type_expression()?)),
            TokenKind::Keyword(Keyword::Blob) => TypeKind::Vec(Box::new(TypeExpression {
                kind: TypeKind::Primitive(Primitive::Nat8),
                span: start,
            })),
            TokenKind::Keyword(Keyword::Record) => {
                self.expect(Punctuation::LeftBrace)?;
                let fields =
                    self.separated(Punctuation::Semicolon, Punctuation::RightBrace, |p| {
                        p.field_type(false)
                    })?;
                TypeKind::Record(number_fields(fields)?)
            }
            TokenKind::Keyword(Keyword::Variant) => {
                self.expect(Punctuation::LeftBrace)?;
                let fields =
                    self.separated(Punctuation::Semicolon, Punctuation::RightBrace, |p| {
                        p.field_type(true)
                    })?;
                TypeKind::Variant(number_fields(fields)?)
            }
            TokenKind::Keyword(Keyword::Func) => self.func_type()?,
            TokenKind::Keyword(Keyword::Service) => TypeKind::Service(self.methods()?),
            _ => {
                self.back();
                return Err(self.unexpected("a type"));
            }
        };
        Ok(TypeExpression {
            kind,
            span: self.since(start),
        })
    }

    /// The label the next token is, if it is one, and its span: an integer literal
    /// without a sign, or a name, hashed. `Err` if it is one but out of range or not
    /// UTF-8.
    pub(crate) fn label(&self) -> Option<Result<FieldId, ReadError>> {
        let span = self.next_span();
        match self.peek(0)? {
            TokenKind::Int(i) => match i.label() {
                Label::Signed => None,
                Label::OutOfRange => Some(Err(ReadError::new(span, Rejection::FieldIdOutOfRange))),
                Label::Id(id) => Some(Ok(FieldId::from(id))),
            },
            TokenKind::Identifier(s) => Some(Ok(hash_field_name(s))),
            TokenKind::Text(bytes) => Some(utf8(bytes, span).map(|s| hash_field_name(&s))),
            _ => None,
        }
    }

    /// A `field` or `alternative`, with its span. In a variant, a label alone has type
    /// `null`; in a record, a type alone is positional.
    fn field_type(
        &mut self,
        variant: bool,
    ) -> Result<(Option<FieldId>, Span, TypeExpression), ReadError> {
        let span = self.next_span();
        let labelled = self.peek(1) == Some(&TokenKind::Punctuation(Punctuation::Colon));
        match self.label() {
            Some(label) => {
                if labelled {
                    let id = label?;
                    self.skip(2);
                    return Ok((Some(id), span, self.type_expression()?));
                }
                if variant {
                    let id = label?;
                    self.skip(1);
                    let null = TypeExpression {
                        kind: TypeKind::Primitive(Primitive::Null),
                        span,
                    };
                    return Ok((Some(id), span, null));
                }
                Ok((None, span, self.type_expression()?))
            }
            None => {
                if variant {
                    return Err(self.unexpected("a variant field"));
                }
                Ok((None, span, self.type_expression()?))
            }
        }
    }

    /// `functype`: `(parameters) -> (parameters) annotation*`, after `func` if it has one.
    fn func_type(&mut self) -> Result<TypeKind, ReadError> {
        let parameters = self.parameters()?;
        self.expect(Punctuation::Arrow)?;
        let results = self.parameters()?;
        let mut annotations = Vec::new();
        while let Some(TokenKind::Identifier(s)) = self.peek(0) {
            let Some(a) = annotation_of_name(s) else {
                break;
            };
            annotations.push(a);
            self.skip(1);
        }
        Ok(TypeKind::Func {
            parameters,
            results,
            annotations,
        })
    }

    /// `parameters`: a parenthesised list of types, each optionally named. A name has no
    /// meaning, but must be UTF-8, and must not repeat within its list
    /// (`lean/Spec/Did.md`, Section 4.2); the names are then dropped.
    pub(crate) fn parameters(&mut self) -> Result<Vec<TypeExpression>, ReadError> {
        self.expect(Punctuation::LeftParenthesis)?;
        let named = self.separated(
            Punctuation::Comma,
            Punctuation::RightParenthesis,
            Self::parameter,
        )?;
        let mut seen = BTreeSet::new();
        for (name, span, _) in &named {
            let Some(name) = name else { continue };
            if !seen.insert(name.as_str()) {
                return Err(ReadError::new(
                    *span,
                    Rejection::DuplicateParameter(name.clone()),
                ));
            }
        }
        Ok(named.into_iter().map(|(_, _, t)| t).collect())
    }

    fn parameter(&mut self) -> Result<(Option<String>, Span, TypeExpression), ReadError> {
        let span = self.next_span();
        if self.peek(1) == Some(&TokenKind::Punctuation(Punctuation::Colon)) {
            if let Some(name) = self.name() {
                let name = name?;
                self.skip(2);
                return Ok((Some(name), span, self.type_expression()?));
            }
        }
        Ok((None, span, self.type_expression()?))
    }

    /// The `name` the next token is, if it is one: an identifier, or a text literal, which
    /// must be UTF-8.
    pub(crate) fn name(&self) -> Option<Result<String, ReadError>> {
        let span = self.next_span();
        match self.peek(0)? {
            TokenKind::Identifier(s) => Some(Ok(s.to_string())),
            TokenKind::Text(bytes) => Some(utf8(bytes, span)),
            _ => None,
        }
    }

    /// `methods`: names distinct.
    pub(crate) fn methods(&mut self) -> Result<Vec<(String, TypeExpression)>, ReadError> {
        self.expect(Punctuation::LeftBrace)?;
        let methods = self.separated(
            Punctuation::Semicolon,
            Punctuation::RightBrace,
            Self::method,
        )?;
        let mut seen = BTreeSet::new();
        for (name, span, _) in &methods {
            if !seen.insert(name.as_str()) {
                return Err(ReadError::new(
                    *span,
                    Rejection::DuplicateMethod(name.clone()),
                ));
            }
        }
        Ok(methods.into_iter().map(|(name, _, t)| (name, t)).collect())
    }

    /// `method`: a name, and a function type or the name of one.
    fn method(&mut self) -> Result<(String, Span, TypeExpression), ReadError> {
        let span = self.next_span();
        let Some(name) = self.name() else {
            return Err(self.unexpected("a method name"));
        };
        let name = name?;
        self.skip(1);
        self.expect(Punctuation::Colon)?;
        let start = self.next_span();
        if self.is_punctuation(Punctuation::LeftParenthesis) {
            // A level, as `type` is: its parameters nest inside it.
            if self.depth >= self.limits.depth {
                return Err(ReadError::new(start, Rejection::TooDeep));
            }
            self.depth += 1;
            let kind = self.func_type();
            self.depth -= 1;
            let t = TypeExpression {
                kind: kind?,
                span: self.since(start),
            };
            return Ok((name, span, t));
        }
        match self.peek(0) {
            Some(TokenKind::Identifier(s)) => {
                let t = TypeExpression {
                    kind: TypeKind::Name(s.to_string()),
                    span: start,
                };
                self.skip(1);
                Ok((name, span, t))
            }
            _ => Err(self.unexpected("a function type")),
        }
    }
}

/// Give positional fields their ids, then reject a repeated one. A positional field takes
/// 0 first, and one more than the field before it otherwise.
pub(crate) fn number_fields<T>(
    fields: Vec<(Option<FieldId>, Span, T)>,
) -> Result<Vec<(FieldId, T)>, ReadError> {
    let mut previous: Option<u32> = None;
    let mut numbered = Vec::with_capacity(fields.len());
    let mut spans = Vec::with_capacity(fields.len());
    for (id, span, t) in fields {
        let id = match id {
            Some(id) => u32::from(id),
            None => match previous {
                None => 0,
                Some(p) => p
                    .checked_add(1)
                    .ok_or_else(|| ReadError::new(span, Rejection::PositionalFieldAfterLast))?,
            },
        };
        previous = Some(id);
        numbered.push((FieldId::from(id), t));
        spans.push(span);
    }
    let mut seen = BTreeSet::new();
    for ((id, _), span) in numbered.iter().zip(&spans) {
        if !seen.insert(*id) {
            return Err(ReadError::new(*span, Rejection::DuplicateField(*id)));
        }
    }
    Ok(numbered)
}
