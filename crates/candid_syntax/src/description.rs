//! The syntax of descriptions (`lean/Spec/Did.md`, Section 5): definitions and imports,
//! then an optional service declaration. A transcription of `lean/Candid/Did/Parse.lean`.
//!
//! Types are parsed by [`Parser::type_expression`], which annotations of values share;
//! this adds the forms around them.

use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::error::{ReadError, Span};
use crate::lex::{Keyword, Punctuation, TokenKind};
use crate::parser::{Parser, TypeExpression, utf8};

/// A description, as parsed: imports and definitions in order, and the service
/// declaration.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Description {
    pub(crate) imports: Vec<Import>,
    pub(crate) definitions: Vec<Definition>,
    pub(crate) service: Option<ServiceDeclaration>,
}

/// `type name = type`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Definition {
    pub(crate) name: String,
    pub(crate) name_span: Span,
    pub(crate) type_expression: TypeExpression,
}

/// `import "path"` or `import service "path"`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Import {
    pub(crate) service: bool,
    pub(crate) path: String,
    pub(crate) span: Span,
}

/// A service declaration, `S` in Section 5.2: the service type, as a `methods` list or a
/// name, and the initialization arguments if it is a constructor.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct ServiceDeclaration {
    pub(crate) arguments: Option<Vec<TypeExpression>>,
    pub(crate) service: TypeExpression,
}

impl Parser<'_> {
    /// `description`, and nothing after it.
    pub(crate) fn description(&mut self) -> Result<Description, ReadError> {
        let mut imports = Vec::new();
        let mut definitions = Vec::new();
        // Definitions, separated by `;`, with one after the last optional.
        loop {
            if self.is_keyword(Keyword::Type) {
                self.skip(1);
                definitions.push(self.definition()?);
            } else if self.is_keyword(Keyword::Import) {
                self.skip(1);
                imports.push(self.import()?);
            } else {
                break;
            }
            if !self.accept(Punctuation::Semicolon) {
                break;
            }
        }
        let service = if self.is_keyword(Keyword::Service) {
            self.skip(1);
            let s = self.service_declaration()?;
            self.accept(Punctuation::Semicolon);
            Some(s)
        } else {
            None
        };
        if !self.at_end() {
            return Err(self.unexpected(if service.is_some() {
                "the end of the description"
            } else {
                "a definition, a service declaration, or the end of the description"
            }));
        }
        Ok(Description {
            imports,
            definitions,
            service,
        })
    }

    /// `identifier "=" type`, after `type`.
    fn definition(&mut self) -> Result<Definition, ReadError> {
        let name_span = self.next_span();
        let Some(TokenKind::Identifier(name)) = self.peek(0) else {
            return Err(self.unexpected("a type name"));
        };
        let name = name.to_string();
        self.skip(1);
        self.expect(Punctuation::Equals)?;
        Ok(Definition {
            name,
            name_span,
            type_expression: self.type_expression()?,
        })
    }

    /// `["service"] text-literal`, after `import`.
    fn import(&mut self) -> Result<Import, ReadError> {
        let service = self.is_keyword(Keyword::Service);
        if service {
            self.skip(1);
        }
        let span = self.next_span();
        let Some(TokenKind::Text(bytes)) = self.peek(0) else {
            return Err(self.unexpected("a text literal"));
        };
        let path = utf8(bytes, span)?;
        self.skip(1);
        Ok(Import {
            service,
            path,
            span,
        })
    }

    /// After `service`: an optional name, then `:`, optional parameters and `->`, and a
    /// `methods` list or a type name.
    fn service_declaration(&mut self) -> Result<ServiceDeclaration, ReadError> {
        if let Some(TokenKind::Identifier(_)) = self.peek(0) {
            self.skip(1);
        }
        self.expect(Punctuation::Colon)?;
        let arguments = if self.is_punctuation(Punctuation::LeftParenthesis) {
            let arguments = self.parameters()?;
            self.expect(Punctuation::Arrow)?;
            Some(arguments)
        } else {
            None
        };
        let start = self.next_span();
        let service = if self.is_punctuation(Punctuation::LeftBrace) {
            let methods = self.methods()?;
            TypeExpression {
                kind: crate::parser::TypeKind::Service(methods),
                span: self.since(start),
            }
        } else {
            let Some(TokenKind::Identifier(name)) = self.peek(0) else {
                return Err(self.unexpected("a service type"));
            };
            let name = name.to_string();
            self.skip(1);
            TypeExpression {
                kind: crate::parser::TypeKind::Name(name),
                span: start,
            }
        };
        Ok(ServiceDeclaration { arguments, service })
    }
}
