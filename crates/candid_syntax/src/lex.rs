//! The lexical structure of textual values (`lean/Spec/TextValues.md`, Section 3), which
//! descriptions share (`lean/Spec/Did.md`, Section 3). A transcription of
//! `lean/Candid/Text/Lex.lean`.
//!
//! Text is divided into tokens from left to right, longest match first. The number and
//! text scanners each take the longest prefix the grammar allows and leave the rest, so a
//! spelling the grammar does not allow, like `1_`, becomes two tokens (`1` and the
//! identifier `_`), which the parser then rejects. Errors here are only for text that is
//! no token at all: an unterminated literal or comment, a bad escape, a stray character.
//!
//! Every scanner here is a loop over the bytes, so lexing takes time linear in the text,
//! and no stack. A number keeps its digits rather than its value: converting a long
//! literal is the business of whoever needs its value, which bounds it.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::error::{ReadError, Rejection, Span};

/// A token, and where it is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Token<'a> {
    pub(crate) kind: TokenKind<'a>,
    pub(crate) span: Span,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum TokenKind<'a> {
    Keyword(Keyword),
    Identifier(&'a str),
    Int(IntLiteral),
    Float(FloatLiteral),
    /// A text literal's bytes, which need not be UTF-8: `"\ff"` is one byte. Whether that
    /// is acceptable depends on where the literal is used.
    Text(Vec<u8>),
    Punctuation(Punctuation),
}

impl fmt::Display for TokenKind<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TokenKind::Keyword(k) => write!(f, "keyword `{}`", k.name()),
            TokenKind::Identifier(s) => write!(f, "identifier `{s}`"),
            TokenKind::Int(_) => f.write_str("an integer literal"),
            TokenKind::Float(_) => f.write_str("a float literal"),
            TokenKind::Text(_) => f.write_str("a text literal"),
            TokenKind::Punctuation(p) => write!(f, "`{}`", p.spelling()),
        }
    }
}

/// Reserved for the whole of Candid's syntax, including the parts values do not use.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Keyword {
    Blob,
    False,
    Func,
    Import,
    Null,
    Opt,
    Principal,
    Record,
    Service,
    True,
    Type,
    Variant,
    Vec,
}

impl Keyword {
    const ALL: [Keyword; 13] = [
        Keyword::Blob,
        Keyword::False,
        Keyword::Func,
        Keyword::Import,
        Keyword::Null,
        Keyword::Opt,
        Keyword::Principal,
        Keyword::Record,
        Keyword::Service,
        Keyword::True,
        Keyword::Type,
        Keyword::Variant,
        Keyword::Vec,
    ];

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Keyword::Blob => "blob",
            Keyword::False => "false",
            Keyword::Func => "func",
            Keyword::Import => "import",
            Keyword::Null => "null",
            Keyword::Opt => "opt",
            Keyword::Principal => "principal",
            Keyword::Record => "record",
            Keyword::Service => "service",
            Keyword::True => "true",
            Keyword::Type => "type",
            Keyword::Variant => "variant",
            Keyword::Vec => "vec",
        }
    }

    fn from_name(s: &str) -> Option<Keyword> {
        Keyword::ALL.into_iter().find(|k| k.name() == s)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Punctuation {
    LeftParenthesis,
    RightParenthesis,
    LeftBrace,
    RightBrace,
    Semicolon,
    Comma,
    Period,
    Colon,
    Equals,
    /// `->`, one token.
    Arrow,
}

impl Punctuation {
    pub(crate) const fn spelling(self) -> &'static str {
        match self {
            Punctuation::LeftParenthesis => "(",
            Punctuation::RightParenthesis => ")",
            Punctuation::LeftBrace => "{",
            Punctuation::RightBrace => "}",
            Punctuation::Semicolon => ";",
            Punctuation::Comma => ",",
            Punctuation::Period => ".",
            Punctuation::Colon => ":",
            Punctuation::Equals => "=",
            Punctuation::Arrow => "->",
        }
    }

    fn of_byte(b: u8) -> Option<Punctuation> {
        Some(match b {
            b'(' => Punctuation::LeftParenthesis,
            b')' => Punctuation::RightParenthesis,
            b'{' => Punctuation::LeftBrace,
            b'}' => Punctuation::RightBrace,
            b';' => Punctuation::Semicolon,
            b',' => Punctuation::Comma,
            b'.' => Punctuation::Period,
            b':' => Punctuation::Colon,
            b'=' => Punctuation::Equals,
            _ => return None,
        })
    }
}

/// An integer literal: `(-1)^negative * digits`, in base 16 if `hexadecimal`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct IntLiteral {
    pub(crate) negative: bool,
    /// Whether it was written with a sign, `+` or `-`. Only a field label asks: `+1` is
    /// not one.
    pub(crate) signed: bool,
    pub(crate) hexadecimal: bool,
    /// The digits, without underscores: at least one.
    pub(crate) digits: String,
}

/// What an integer literal is as a field label (`lean/Spec/TextValues.md`, Section 4.1).
pub(crate) enum Label {
    /// Not a label at all: it was written with a sign.
    Signed,
    /// A label, but not below 2^32.
    OutOfRange,
    Id(u32),
}

impl IntLiteral {
    /// The literal as a label: an integer without a sign below 2^32.
    pub(crate) fn label(&self) -> Label {
        if self.signed {
            return Label::Signed;
        }
        let radix = if self.hexadecimal { 16 } else { 10 };
        let digits = self.digits.trim_start_matches('0');
        // Eleven decimal or nine hexadecimal digits are past 2^32 already, and fit u64.
        if digits.len() > 11 {
            return Label::OutOfRange;
        }
        match u64::from_str_radix(if digits.is_empty() { "0" } else { digits }, radix) {
            Ok(v) => match u32::try_from(v) {
                Ok(v) => Label::Id(v),
                Err(_) => Label::OutOfRange,
            },
            Err(_) => unreachable!("the lexer keeps only digits of the radix"),
        }
    }
}

/// A float literal: `(-1)^negative * digits * 10^exponent`. Always decimal: there is no
/// hexadecimal float literal. Exact: it is rounded only when elaboration knows the format.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct FloatLiteral {
    pub(crate) negative: bool,
    /// The digits before and after the point, without underscores: at least one.
    pub(crate) digits: String,
    /// The exponent, less the scale of the digits after the point. Saturated: no text
    /// that fits in memory has a literal whose exponent saturates and whose value is not
    /// zero or past every float's range either way.
    pub(crate) exponent: i64,
}

/// The tokens of `text`, each span offset by `base`: several texts read together, a
/// description and those it imports, take disjoint ranges of offsets, so that a span
/// says which text it is in.
pub(crate) fn lex(text: &str, base: usize) -> Result<Vec<Token<'_>>, ReadError> {
    Lexer {
        text,
        bytes: text.as_bytes(),
        position: 0,
        base,
    }
    .tokens()
}

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    position: usize,
    base: usize,
}

fn is_digit(b: u8) -> bool {
    b.is_ascii_digit()
}

fn is_hexadecimal(b: u8) -> bool {
    b.is_ascii_hexdigit()
}

fn hexadecimal_value(b: u8) -> Option<u32> {
    (b as char).to_digit(16)
}

fn is_identifier_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_identifier_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Whether `s` lexes as one identifier, not a keyword: whether a name can be written
/// without quotes.
pub(crate) fn is_identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes.next().is_some_and(is_identifier_start)
        && bytes.all(is_identifier_byte)
        && Keyword::from_name(s).is_none()
}

/// The most an exponent's digits are read up to: far past any that a float's range needs,
/// and far from overflowing when the scale of the digits is taken off.
const EXPONENT_CEILING: i64 = 1 << 62;

impl<'a> Lexer<'a> {
    fn peek(&self, k: usize) -> Option<u8> {
        self.bytes.get(self.position + k).copied()
    }

    fn error(&self, start: usize, rejection: Rejection) -> ReadError {
        ReadError::new(
            Span::new(self.base + start, self.base + self.position.max(start)),
            rejection,
        )
    }

    /// The character at `position`, which is in the text.
    fn char_at(&self, position: usize) -> char {
        self.text[position..]
            .chars()
            .next()
            .expect("a position inside the text")
    }

    fn tokens(mut self) -> Result<Vec<Token<'a>>, ReadError> {
        let mut tokens = Vec::new();
        while let Some(b) = self.peek(0) {
            let start = self.position;
            let kind = match (b, self.peek(1)) {
                (b' ' | b'\t' | b'\n' | b'\r', _) => {
                    self.position += 1;
                    continue;
                }
                (b'/', Some(b'/')) => {
                    while self.peek(0).is_some_and(|b| b != b'\n') {
                        self.position += 1;
                    }
                    continue;
                }
                (b'/', Some(b'*')) => {
                    self.position += 2;
                    self.skip_block(start)?;
                    continue;
                }
                (b'"', _) => {
                    self.position += 1;
                    TokenKind::Text(self.text_literal(start)?)
                }
                (b'-', Some(b'>')) => {
                    self.position += 2;
                    TokenKind::Punctuation(Punctuation::Arrow)
                }
                (b'-' | b'+', _) => {
                    self.position += 1;
                    self.number(start, b == b'-', true)?
                }
                _ if is_digit(b) => self.number(start, false, false)?,
                _ if is_identifier_start(b) => {
                    while self.peek(0).is_some_and(is_identifier_byte) {
                        self.position += 1;
                    }
                    let s = &self.text[start..self.position];
                    match Keyword::from_name(s) {
                        Some(k) => TokenKind::Keyword(k),
                        None => TokenKind::Identifier(s),
                    }
                }
                _ => match Punctuation::of_byte(b) {
                    Some(p) => {
                        self.position += 1;
                        TokenKind::Punctuation(p)
                    }
                    None => {
                        let c = self.char_at(start);
                        self.position += c.len_utf8();
                        return Err(self.error(start, Rejection::UnexpectedCharacter(c)));
                    }
                },
            };
            tokens.push(Token {
                kind,
                span: Span::new(self.base + start, self.base + self.position),
            });
        }
        Ok(tokens)
    }

    /// Skip to the end of a block comment, whose `/*` is behind. Comments nest.
    fn skip_block(&mut self, start: usize) -> Result<(), ReadError> {
        let mut depth: usize = 1;
        while depth > 0 {
            match (self.peek(0), self.peek(1)) {
                (Some(b'*'), Some(b'/')) => {
                    depth -= 1;
                    self.position += 2;
                }
                (Some(b'/'), Some(b'*')) => {
                    depth += 1;
                    self.position += 2;
                }
                (Some(_), _) => self.position += 1,
                (None, _) => return Err(self.error(start, Rejection::UnterminatedComment)),
            }
        }
        Ok(())
    }

    /// Digits of `radix`, each optionally after one underscore, the first not: at least
    /// one. An underscore not followed by a digit is not taken.
    fn digits(&mut self, p: fn(u8) -> bool) -> Option<String> {
        if !self.peek(0).is_some_and(p) {
            return None;
        }
        let mut digits = String::new();
        loop {
            match (self.peek(0), self.peek(1)) {
                (Some(d), _) if p(d) => {
                    digits.push(d as char);
                    self.position += 1;
                }
                (Some(b'_'), Some(d)) if p(d) => {
                    digits.push(d as char);
                    self.position += 2;
                }
                _ => return Some(digits),
            }
        }
    }

    /// `[sign] decimal`: an exponent, always decimal, saturated at [`EXPONENT_CEILING`].
    /// Takes nothing if there are no digits.
    fn exponent(&mut self) -> Option<i64> {
        let start = self.position;
        let negative = match self.peek(0) {
            Some(b'-') => {
                self.position += 1;
                true
            }
            Some(b'+') => {
                self.position += 1;
                false
            }
            _ => false,
        };
        let Some(digits) = self.digits(is_digit) else {
            self.position = start;
            return None;
        };
        let magnitude = digits.bytes().fold(0i64, |n, d| {
            n.saturating_mul(10)
                .saturating_add(i64::from(d - b'0'))
                .min(EXPONENT_CEILING)
        });
        Some(if negative { -magnitude } else { magnitude })
    }

    /// A number, after its sign if it has one. A sign without a number is an error:
    /// neither `+` nor `-` is a token on its own.
    fn number(
        &mut self,
        start: usize,
        negative: bool,
        signed: bool,
    ) -> Result<TokenKind<'a>, ReadError> {
        // After `0x`, an integer: no point and no exponent follow, so `0x1p4` is `0x1` and
        // then the identifier `p4`. There is no hexadecimal float literal.
        if self.peek(0) == Some(b'0')
            && self.peek(1) == Some(b'x')
            && self.peek(2).is_some_and(is_hexadecimal)
        {
            self.position += 2;
            let digits = self
                .digits(is_hexadecimal)
                .expect("a hexadecimal digit is next");
            return Ok(TokenKind::Int(IntLiteral {
                negative,
                signed,
                hexadecimal: true,
                digits,
            }));
        }
        let Some(mut digits) = self.digits(is_digit) else {
            return Err(self.error(start, Rejection::SignWithoutNumber));
        };
        let mut float = false;
        let mut fraction: usize = 0;
        if self.peek(0) == Some(b'.') {
            self.position += 1;
            float = true;
            if let Some(f) = self.digits(is_digit) {
                fraction = f.len();
                digits.push_str(&f);
            }
        }
        let mut exponent: i64 = 0;
        if self.peek(0).is_some_and(|b| b == b'e' || b == b'E') {
            self.position += 1;
            match self.exponent() {
                Some(e) => {
                    exponent = e;
                    float = true;
                }
                None => self.position -= 1,
            }
        }
        Ok(if float {
            let scale = i64::try_from(fraction).unwrap_or(EXPONENT_CEILING);
            TokenKind::Float(FloatLiteral {
                negative,
                digits,
                exponent: exponent.saturating_sub(scale),
            })
        } else {
            TokenKind::Int(IntLiteral {
                negative,
                signed,
                hexadecimal: false,
                digits,
            })
        })
    }

    /// The bytes of a text literal, whose opening quote is behind.
    fn text_literal(&mut self, start: usize) -> Result<Vec<u8>, ReadError> {
        let mut bytes = Vec::new();
        loop {
            let Some(b) = self.peek(0) else {
                return Err(self.error(start, Rejection::UnterminatedText));
            };
            let at = self.position;
            match b {
                b'"' => {
                    self.position += 1;
                    return Ok(bytes);
                }
                b'\\' => {
                    self.position += 1;
                    self.escape(at, &mut bytes)?;
                }
                0x00..=0x1F | 0x7F => {
                    self.position += 1;
                    return Err(self.error(at, Rejection::ControlCharacter(b as char)));
                }
                // The text is UTF-8, and no byte of a multibyte character is below 0x80,
                // so the bytes of any other character are copied as they are.
                _ => {
                    bytes.push(b);
                    self.position += 1;
                }
            }
        }
    }

    /// An escape, whose `\` at `at` is behind.
    fn escape(&mut self, at: usize, bytes: &mut Vec<u8>) -> Result<(), ReadError> {
        let Some(b) = self.peek(0) else {
            return Err(self.error(at, Rejection::UnterminatedText));
        };
        self.position += 1;
        let byte = match b {
            b'n' => b'\n',
            b'r' => b'\r',
            b't' => b'\t',
            b'\\' => b'\\',
            b'"' => b'"',
            b'\'' => b'\'',
            b'u' => return self.unicode_escape(at, bytes),
            _ => match hexadecimal_value(b) {
                Some(high) => match self.peek(0).and_then(hexadecimal_value) {
                    Some(low) => {
                        self.position += 1;
                        (high * 16 + low) as u8
                    }
                    None => return Err(self.error(at, Rejection::MalformedEscape)),
                },
                None => {
                    self.position -= 1;
                    let c = self.char_at(self.position);
                    self.position += c.len_utf8();
                    return Err(self.error(at, Rejection::UnknownEscape(c)));
                }
            },
        };
        bytes.push(byte);
        Ok(())
    }

    /// `\u{...}`, whose `\u` is behind: hexadecimal digits, each but the first optionally
    /// after one underscore, of a Unicode scalar value.
    fn unicode_escape(&mut self, at: usize, bytes: &mut Vec<u8>) -> Result<(), ReadError> {
        if self.peek(0) != Some(b'{') {
            return Err(self.error(at, Rejection::MalformedEscape));
        }
        self.position += 1;
        // Saturated past the last scalar value, which keeps it out of range.
        let mut value: u32 = 0;
        let mut any = false;
        let mut underscore = false;
        loop {
            let Some(b) = self.peek(0) else {
                return Err(self.error(at, Rejection::UnterminatedText));
            };
            self.position += 1;
            if b == b'}' && any && !underscore {
                let Some(c) = char::from_u32(value) else {
                    return Err(self.error(at, Rejection::NotScalarValue));
                };
                let mut buffer = [0; 4];
                bytes.extend_from_slice(c.encode_utf8(&mut buffer).as_bytes());
                return Ok(());
            } else if b == b'_' && any && !underscore {
                underscore = true;
            } else if let Some(d) = hexadecimal_value(b) {
                value = (value * 16 + d).min(0x11_0000);
                any = true;
                underscore = false;
            } else {
                // Past the whole character, so that the span ends on a character boundary.
                self.position += self.char_at(self.position - 1).len_utf8() - 1;
                return Err(self.error(at, Rejection::MalformedEscape));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn kinds(text: &str) -> Vec<TokenKind<'_>> {
        lex(text, 0).unwrap().into_iter().map(|t| t.kind).collect()
    }

    fn rejection(text: &str) -> Rejection {
        lex(text, 0).unwrap_err().rejection().clone()
    }

    fn int(negative: bool, signed: bool, hexadecimal: bool, digits: &str) -> TokenKind<'static> {
        TokenKind::Int(IntLiteral {
            negative,
            signed,
            hexadecimal,
            digits: digits.into(),
        })
    }

    fn float(negative: bool, digits: &str, exponent: i64) -> TokenKind<'static> {
        TokenKind::Float(FloatLiteral {
            negative,
            digits: digits.into(),
            exponent,
        })
    }

    #[test]
    fn numbers() {
        assert_eq!(kinds("1_000"), vec![int(false, false, false, "1000")]);
        assert_eq!(kinds("-0x1F"), vec![int(true, true, true, "1F")]);
        assert_eq!(kinds("+5"), vec![int(false, true, false, "5")]);
        // `0X10` is `0` and the identifier `X10`.
        assert_eq!(
            kinds("0X10"),
            vec![int(false, false, false, "0"), TokenKind::Identifier("X10")]
        );
        // An underscore not followed by a digit is not taken.
        assert_eq!(
            kinds("1_"),
            vec![int(false, false, false, "1"), TokenKind::Identifier("_")]
        );
        assert_eq!(
            kinds("1__0"),
            vec![int(false, false, false, "1"), TokenKind::Identifier("__0")]
        );
        assert_eq!(kinds("1_000.5"), vec![float(false, "10005", -1)]);
        assert_eq!(kinds("1."), vec![float(false, "1", 0)]);
        assert_eq!(kinds("2.5e-3"), vec![float(false, "25", -4)]);
        // No hexadecimal float literal: `0x1p4` is `0x1` and the identifier `p4`, and
        // `0x1.8` is `0x1`, `.` and `8`. A hexadecimal `e` is a digit.
        assert_eq!(
            kinds("0x1p4"),
            vec![int(false, false, true, "1"), TokenKind::Identifier("p4")]
        );
        assert_eq!(
            kinds("0x1.8"),
            vec![
                int(false, false, true, "1"),
                TokenKind::Punctuation(Punctuation::Period),
                int(false, false, false, "8")
            ]
        );
        assert_eq!(kinds("0x1e5"), vec![int(false, false, true, "1e5")]);
        assert_eq!(
            kinds("1p4"),
            vec![int(false, false, false, "1"), TokenKind::Identifier("p4")]
        );
        // An `e` without digits after it is not an exponent.
        assert_eq!(
            kinds("1e"),
            vec![int(false, false, false, "1"), TokenKind::Identifier("e")]
        );
        // Nor is `e+`, which leaves a sign without a number.
        assert_eq!(rejection("1e+"), Rejection::SignWithoutNumber);
        // Saturated, not overflowed.
        let TokenKind::Float(f) = &kinds("1e99999999999999999999999")[0] else {
            panic!()
        };
        assert_eq!(f.exponent, EXPONENT_CEILING);
        assert_eq!(rejection("- 5"), Rejection::SignWithoutNumber);
        assert_eq!(rejection("-/* */5"), Rejection::SignWithoutNumber);
        assert_eq!(rejection("+"), Rejection::SignWithoutNumber);
    }

    #[test]
    fn labels() {
        let label = |text: &str| match &kinds(text)[0] {
            TokenKind::Int(i) => i.label(),
            _ => panic!(),
        };
        assert!(matches!(label("4294967295"), Label::Id(u32::MAX)));
        assert!(matches!(label("0xFFFFFFFF"), Label::Id(u32::MAX)));
        assert!(matches!(label("000000000000000000000007"), Label::Id(7)));
        assert!(matches!(label("4294967296"), Label::OutOfRange));
        assert!(matches!(label("99999999999999999999"), Label::OutOfRange));
        assert!(matches!(label("+1"), Label::Signed));
    }

    #[test]
    fn text_literals() {
        assert_eq!(
            kinds(r#""a\n\ff\u{1_F600}é""#),
            vec![TokenKind::Text(
                [b"a\n\xff".as_slice(), "\u{1F600}é".as_bytes()].concat()
            )]
        );
        assert_eq!(rejection("\"abc"), Rejection::UnterminatedText);
        assert_eq!(rejection("\"a\\"), Rejection::UnterminatedText);
        assert_eq!(rejection("\"\\q\""), Rejection::UnknownEscape('q'));
        assert_eq!(rejection("\"\\é\""), Rejection::UnknownEscape('é'));
        assert_eq!(rejection("\"\\f\""), Rejection::MalformedEscape);
        assert_eq!(rejection("\"\\u41\""), Rejection::MalformedEscape);
        assert_eq!(rejection("\"\\u{}\""), Rejection::MalformedEscape);
        assert_eq!(rejection("\"\\u{_41}\""), Rejection::MalformedEscape);
        assert_eq!(rejection("\"\\u{41_}\""), Rejection::MalformedEscape);
        assert_eq!(rejection("\"\\u{4__1}\""), Rejection::MalformedEscape);
        assert_eq!(rejection("\"\\u{D800}\""), Rejection::NotScalarValue);
        assert_eq!(
            rejection("\"\\u{FFFFFFFFFFFF}\""),
            Rejection::NotScalarValue
        );
        assert_eq!(rejection("\"a\tb\""), Rejection::ControlCharacter('\t'));
        assert_eq!(rejection("\"\x7F\""), Rejection::ControlCharacter('\x7F'));
    }

    #[test]
    fn comments_and_punctuation() {
        assert_eq!(
            kinds("/* a /* nested */ */ x // y\n->"),
            vec![
                TokenKind::Identifier("x"),
                TokenKind::Punctuation(Punctuation::Arrow)
            ]
        );
        // `*/` is looked for before `/*`, as the model does: `/*/` opens no second comment.
        assert_eq!(kinds("/* /*/ */ */ x"), vec![TokenKind::Identifier("x")]);
        assert_eq!(rejection("/* /* */"), Rejection::UnterminatedComment);
        assert_eq!(rejection("a # b"), Rejection::UnexpectedCharacter('#'));
        assert_eq!(rejection("é"), Rejection::UnexpectedCharacter('é'));
        assert_eq!(
            kinds("opt query"),
            vec![
                TokenKind::Keyword(Keyword::Opt),
                TokenKind::Identifier("query")
            ]
        );
    }

    /// A span is sliced out of the text to show it, so it must start and end on character
    /// boundaries, whatever character the error is at.
    #[test]
    fn error_spans_are_on_character_boundaries() {
        for text in [
            "\"\\u{é}\"",
            "\"\\u{4é}\"",
            "\"\\u{4_é}\"",
            "\"\\ué\"",
            "\"\\é\"",
            "\"\\fé\"",
            "\"é",
            "/* é",
            "-é",
            "é",
            "a\u{1F600}",
        ] {
            let span = lex(text, 0).unwrap_err().span();
            assert!(
                text.is_char_boundary(span.start) && text.is_char_boundary(span.end),
                "{text:?}: {span:?}"
            );
        }
    }

    #[test]
    fn spans() {
        let tokens = lex("type  A", 0).unwrap();
        assert_eq!(tokens[0].span, Span::new(0, 4));
        assert_eq!(tokens[1].span, Span::new(6, 7));
        assert_eq!(lex("x \"a\\q\"", 0).unwrap_err().span(), Span::new(4, 6));
    }
}
