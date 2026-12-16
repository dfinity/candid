# Candid Textual Values

**Status:** Draft. Not normative. Until this document replaces the corresponding part of
[spec/Candid.md][CANDID] under the conditions of [REWRITE.md §6](../../REWRITE.md#6-the-ratchet),
that document governs wherever the two disagree. [Appendix B](#appendix-b-differences-from-candid-010-informative)
lists the places where this one decides something the current specification leaves open,
and where it disagrees with `candid` 0.10.

**Abstract.** This document specifies the textual form of Candid values, as written by
people in tools, tests and debugging sessions, and what such text means at a given
Candid type. Reading text is defined in two steps: parsing the text into an expression,
and elaborating that expression at a type into a value. Either step can reject the input.

## Table of Contents

1. [Introduction](#1-introduction)
2. [Overview](#2-overview)
3. [Lexical Structure](#3-lexical-structure)
4. [Expressions](#4-expressions)
5. [Elaboration](#5-elaboration)
6. [Inference](#6-inference)
7. [Conformance](#7-conformance)
8. [Security Considerations](#8-security-considerations)
9. [References](#9-references)
- [Appendix A. Textual Form of Principals](#appendix-a-textual-form-of-principals)
- [Appendix B. Differences from candid 0.10 (Informative)](#appendix-b-differences-from-candid-010-informative)
- [Appendix C. Examples (Informative)](#appendix-c-examples-informative)

## 1. Introduction

### 1.1. Scope

This document defines:

- the lexical structure of textual values ([Section 3](#3-lexical-structure));
- the syntax of value expressions and of argument sequences ([Section 4](#4-expressions));
- the meaning of an expression at a type: the value it denotes, or that it is rejected
  ([Section 5](#5-elaboration));
- the types of text read without any, for an implementation that reads such text
  ([Section 6](#6-inference)).

The following are out of scope:

- **The syntax of types.** Annotations ([Section 4.1](#41-grammar)) contain types written
  in the type syntax of [DID], Section 4. This document refers to that syntax but does
  not define it.
- **Printing.** This document does not say how an implementation prints a value as text.
  It does say which text reads back as a given value, which an implementation that
  prints values can use to check its printer.

### 1.2. Requirements Language

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD
NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to
be interpreted as described in BCP 14 [RFC2119] [RFC8174] when, and only when, they
appear in all capitals, as shown here.

### 1.3. Notation

**Grammar.** Grammars are written in ABNF [RFC5234] with two departures:

1. Terminals denote Unicode scalar values [UNICODE], not bytes. `%x41` is the character
   U+0041, and `%xE000-10FFFF` is a range of characters.
2. Quoted strings are case-sensitive, as if written with the `%s` prefix of [RFC7405].
   `"opt"` matches `opt` and nothing else.

**Rules.** The meaning of an expression is given by rules of the form

```
e ⇐ t ⇝ v    if <premises>
```

read "the expression *e*, elaborated at the type *t*, yields the value *v*, provided
that the premises hold". A rule without premises holds unconditionally. Elaboration is
the least relation closed under the rules; an expression that no rule relates to any
value is *rejected* at that type.

**Values and types.** Values and types are those of the Candid data model [TYPES], and
are written as there. `nat(n)`, `int(n)`, `nat8(n)` … `int64(n)` are numbers of the
named type. `float32(b)` and `float64(b)` are IEEE 754 [IEEE754] floating-point data,
identified by their bit patterns. `text(s)` holds a sequence of Unicode scalar values.
`bool(b)`, `opt(v)`, `vec(v₁, …, vₙ)`, `record{i₁ = v₁; …; iₙ = vₙ}` with field ids in
ascending order, `variant{i = v}`, `principal(p)`, `service(p)` and `func(p, m)` are as
expected. The single value `null` is the value of type `null`, the absent value of any
option type, and the value of type `reserved`.

**Sequences of bytes and characters.** `⟨b₁, …, bₙ⟩` is a sequence; `‖` concatenates.
`utf8(c)` is the UTF-8 encoding [UNICODE] of the character *c*. For a well-formed
UTF-8 sequence β, `utf8⁻¹(β)` is the sequence of characters it encodes.

### 1.4. Terminology

**text**
: A sequence of Unicode scalar values. When text arrives as bytes, it is decoded as
  UTF-8, and bytes that are not well-formed UTF-8 MUST be rejected.

**reject**
: To report that the input has no meaning, and to produce no value. How the rejection
  is reported is up to the implementation.

**resolve**
: To replace a type name by the type it is defined as, repeatedly, until the outermost
  form is not a name. Every rule in [Section 5](#5-elaboration) applies to a type after
  it is resolved.

## 2. Overview

Text is read in two steps:

```
text ──parse──▶ expression ──elaborate at t──▶ value of type t
                (Sections 3, 4)                 (Section 5)
```

Parsing does not depend on the type. It turns `record { name = "x"; 5 }` into a record
expression with two fields, the second numbered by position, and it rejects text that
is not well-formed regardless of type, such as an unterminated string or a field id
used twice.

Elaboration is guided by the type, and gives literals their meaning. The literal `5`
denotes `nat8(5)` at `nat8`, `int(5)` at `int`, and nothing at `float64` or `text`.

Text read without types has its types inferred first, from the expression alone
([Section 6](#6-inference)), and is then elaborated at them like any other:

```
expression ──infer──▶ t ──elaborate at t──▶ value of type t
           (Section 6)     (Section 5)
```

Elaboration is not coercion. Coercion, defined in [TYPES], Section 6, converts a value of one
type into a value of another, and is how a decoder takes binary data sent at one type
into the type it expects. Elaboration reads an expression that was written for the
type it is read at. Where the two could differ, elaboration is stricter. The
expression `5` is rejected at `opt nat`, where it would have to be written `opt 5`,
even though coercion would turn a `nat` into an `opt nat`. Two choices do follow the
binary format, because a value written as text should mean the same thing as one sent
in binary. Fields that the type does not mention are ignored
([Section 5.6](#56-records-and-variants)), and missing optional arguments are filled
in ([Section 5.9](#59-argument-sequences)).

## 3. Lexical Structure

### 3.1. Tokens

Text is divided into tokens from left to right, by taking at each point the longest
prefix that forms a token. Whitespace and comments may appear between tokens and are
otherwise ignored. Text that cannot be divided this way MUST be rejected.

```abnf
token       = keyword / identifier / number / text-literal / punctuation
punctuation = "(" / ")" / "{" / "}" / ";" / "," / "." / ":" / "=" / "->"
whitespace  = %x09 / %x0A / %x0D / %x20
```

The arrow `->` occurs only in function types, which can appear in annotations.

The longest-match rule decides cases like `optional`, which is an identifier and not
the keyword `opt` followed by `ional`, and `1e5`, which is one number.

### 3.2. Comments

```abnf
comment        = line-comment / block-comment
line-comment   = "//" *line-character
line-character = %x00-09 / %x0B-10FFFF
block-comment  = "/*" block-body "*/"
```

A `line-comment` extends to the end of the line, not including the line feed.

A `block-body` is any text in which every `/*` begins a nested `block-comment`, and
which contains no `*/` other than those that close one. Block comments therefore nest:
`/* a /* b */ c */` is one comment. A block comment that is not closed MUST be rejected.

### 3.3. Keywords and Identifiers

```abnf
keyword    = "blob" / "false" / "func" / "import" / "null" / "opt" / "principal"
           / "record" / "service" / "true" / "type" / "variant" / "vec"
identifier = (ALPHA / "_") *(ALPHA / DIGIT / "_")   ; that is not a keyword
```

Keywords are reserved for the whole of Candid's syntax, including the parts this
document does not define, so some keywords never occur in a value. A field named like
a keyword is written as text: `record { "opt" = 1 }`.

Names of types, such as `nat` and `text`, and of function annotations, such as `query`,
are identifiers, not keywords.

### 3.4. Numbers

```abnf
number     = [sign] (decimal / "0x" hex)
           / [sign] decimal "." [decimal]
           / [sign] decimal ["." [decimal]] ("e" / "E") [sign] decimal

sign       = "+" / "-"
decimal    = DIGIT *(["_"] DIGIT)
hex        = HEXDIG *(["_"] HEXDIG)
```

`HEXDIG` here includes the lowercase letters `a` to `f`; the prefix `0x` does not have
an uppercase form. An underscore separates digits and has no other effect; the grammar
does not let one begin or end a sequence of digits, or follow another underscore. A sign
is part of its number, so whitespace or a comment between the two leaves a sign that is
not a token, and the text is rejected.

A number is an **integer literal** if it is written in the first form, and a **float
literal** otherwise. The two are distinct in what follows, even when they denote the
same quantity: `1` is an integer literal and `1.0` is a float literal.

The **value of an integer literal** is the integer that its digits denote in base 10,
or in base 16 after `0x`, negated if the sign is `-`. It has no bound.

The **value of a float literal** is a sign and a non-negative rational number:

- The sign is negative if the literal begins with `-`, and positive otherwise.
- The digits before and after the point denote a decimal fraction, and `e` gives a
  power of 10 by which it is multiplied.

The sign is kept separately so that `-0.0` and `0.0` remain distinct.

A float literal is always decimal. There is no hexadecimal float literal: `0x1p4` is the
integer literal `0x1` followed by the identifier `p4`, and is rejected by the grammar of
[Section 4](#4-expressions).

### 3.5. Text Literals

```abnf
text-literal   = DQUOTE *(text-character / escape) DQUOTE
text-character = %x20-21 / %x23-5B / %x5D-7E / %x80-10FFFF
escape         = "\" ( "n" / "r" / "t" / "\" / DQUOTE / "'"
                     / HEXDIG HEXDIG
                     / "u{" hex "}" )
```

A text literal may not contain a raw C0 control character (U+0000 to U+001F),
including a line break, or the character U+007F; these are written as escapes. Other
characters, including the C1 controls U+0080 to U+009F, may appear raw, as in [WASM].

The **value of a text literal** is a sequence of bytes, the concatenation of one
sequence for each `text-character` or `escape` in order:

| Written | Bytes |
|---|---|
| a `text-character` *c* | `utf8(c)` |
| `\n`, `\r`, `\t` | `⟨0x0A⟩`, `⟨0x0D⟩`, `⟨0x09⟩` |
| `\\`, `\"`, `\'` | `⟨0x5C⟩`, `⟨0x22⟩`, `⟨0x27⟩` |
| `\` followed by two hexadecimal digits *h* | the single byte *h* |
| `\u{` *h* `}` | `utf8(c)`, where *c* is the character whose code point is *h* |

In the last form, *h* MUST denote a Unicode scalar value: at most `10FFFF`, and not in
the range `D800` to `DFFF`. Leading zeros are permitted.

The value is bytes rather than characters because a byte escape can produce a sequence
that is not UTF-8, such as `"\ff"`. Such a literal is still a token. Whether its value
is acceptable depends on where it is used: it is acceptable as a `blob`
([Section 4.1](#41-grammar)), and not as text or as a name. A use that requires text
MUST reject a value that is not well-formed UTF-8.

## 4. Expressions

### 4.1. Grammar

The grammar in this section is over the tokens of [Section 3](#3-lexical-structure).
Whitespace and comments may appear between any two tokens.

```abnf
arguments   = "(" [annotated *("," annotated) [","]] ")"

annotated   = expression [":" type]

expression  = "(" annotated ")"
            / number / text-literal / "true" / "false" / "null"
            / "opt" expression
            / "vec" "{" [annotated *(";" annotated) [";"]] "}"
            / "blob" text-literal
            / "record" "{" [field *(";" field) [";"]] "}"
            / "variant" "{" (label "=" annotated / label) "}"
            / "principal" text-literal
            / "service" text-literal
            / "func" text-literal "." name

field       = label "=" annotated / annotated
label       = number / name    ; an integer literal without a sign
name        = identifier / text-literal
```

`type` is the type syntax of [DID], Section 4.

A sequence, record or argument list may end with a separator. A variant has exactly
one field, so `variant {}` and `variant { a; }` are both rejected.

In a record, `"a" = 1` is a named field and `"a"` alone is a positional field whose
expression is text. One token of lookahead, `=` or not, tells them apart. The same
holds for a numeric label such as `1 = 2` and the positional `1`.

### 4.2. Abstract Syntax

Parsing produces an expression in the following abstract syntax. The meaning of a
parsed expression in [Section 5](#5-elaboration) is defined on this form alone.

```
e ::= intlit(z)                          integer literal with value z
    | floatlit(s, q)                     float literal with sign s and magnitude q
    | textlit(β)                         text literal with bytes β
    | true | false | null
    | opt e
    | vec(e₁, …, eₙ)
    | blob(β)
    | record{i₁ = e₁; …; iₙ = eₙ}        field ids, distinct
    | variant{i = e}
    | principal(p) | service(p) | func(p, m)
    | (e : t)
```

The rest of this section says how the concrete syntax maps to this form, and which
further inputs MUST be rejected during parsing.

**Parentheses.** `( a )` is the expression *a*. `( e : t )` is the annotation
`(e : t)`, and so is `e : t` where the grammar permits it: as an argument, an element
of a vector, or a field value.

**Field ids.** A `label` denotes a field id, a natural number less than 2³²:

- A `number` label MUST be an integer literal without a sign, such as `5` or `0xff`,
  and denotes its value. A label whose value is 2³² or more MUST be rejected.
- A `name` denotes the field-id hash ([TYPES], Section 3.3) of the name's bytes. A name
  written as a text literal MUST be well-formed UTF-8.

**Positional fields.** A record field without a label is given an id from its
position. The first field of a record, if positional, is given id 0. Any later
positional field is given one more than the id of the field immediately before it,
whether that field was labelled or positional. A positional field after a field with id
2³² − 1 MUST be rejected. So `record { a = 1; 2 }` gives the second field the id
`hash("a") + 1`.

**Distinct ids.** If two fields of one record have the same id, after labels are
hashed and positions numbered, the record MUST be rejected. This includes two
different names whose hashes collide.

**Variants.** A variant field written as a `label` alone has the value `null`:
`variant { a }` is `variant{hash("a") = null}`.

**References.** In `principal`, `service` and `func`, the text literal MUST be the
textual form of a principal, as defined in
[Appendix A](#appendix-a-textual-form-of-principals), and *p* is that principal. The
method name *m* of a `func` is the name's bytes, which MUST be well-formed UTF-8.

**Blobs.** `blob(β)` takes the bytes β of its text literal as they are; they need not
be UTF-8.

## 5. Elaboration

An expression *e* is elaborated at a type *t*, written `e ⇐ t`. The rules in this
section say which value, if any, it yields. If no rule yields a value, the expression
MUST be rejected at that type.

In each rule, *t* stands for the type after it is resolved. A type name in an annotation
is resolved in the environment of type definitions supplied with the input, which may be
empty.

### 5.1. Annotations

An annotation does not convert. It states the type its expression is written at, and
that type must be the expected one:

```
(e : s) ⇐ t ⇝ v    if s ≡ t  and  e ⇐ s ⇝ v
```

`s ≡ t` holds when *s* and *t* are equivalent ([TYPES], Section 3.4): the same type,
after every name is replaced by its definition, expanding recursive types as far as
needed. Two types can be the same without being written the same way. A name and its
definition are the same type, and so are two record types that list the same fields in
a different order.

An expression is **well-annotated** if, for every annotated subexpression `(e' : s)`,
`e' ⇐ s` yields a value. The rules of [Sections 5.2 to 5.9](#52-reserved) apply only to
well-annotated expressions. An expression that is not well-annotated MUST be rejected at
every type, including where [Section 5.2](#52-reserved) or
[Section 5.6](#56-records-and-variants) would otherwise ignore it.

### 5.2. Reserved

Every expression that is not an annotation elaborates to `null` at `reserved`:

```
e ⇐ reserved ⇝ null    if e is not of the form (e' : s)
```

### 5.3. Numbers

An integer literal elaborates at each integer type whose range contains its value:

```
intlit(z) ⇐ nat   ⇝ nat(z)     if 0 ≤ z
intlit(z) ⇐ natN  ⇝ natN(z)    if 0 ≤ z < 2^N             (N = 8, 16, 32, 64)
intlit(z) ⇐ int   ⇝ int(z)
intlit(z) ⇐ intN  ⇝ intN(z)    if −2^(N−1) ≤ z < 2^(N−1)  (N = 8, 16, 32, 64)
```

The sign of an integer literal does not matter beyond its value. `+5` and `-0` both
elaborate at `nat`.

A float literal elaborates at each floating-point type by rounding:

```
floatlit(s, q) ⇐ float32 ⇝ float32(round₃₂(s, q))
floatlit(s, q) ⇐ float64 ⇝ float64(round₆₄(s, q))
```

`roundₖ(s, q)` is the binaryk number that the roundTiesToEven attribute of [IEEE754],
Section 4.3.1, gives for the exact number q with the sign s. In particular, a magnitude
too large for the format rounds to infinity, and a result of zero carries the sign *s*,
so `-1e-400` yields negative zero. The literal is rounded once, directly to the
target format. An implementation MUST NOT round it first to a wider format.

An integer literal does not elaborate at a floating-point type, and a float literal does
not elaborate at an integer type. `1` is rejected at `float64` and `1.0` at `nat`.

There is no literal for a NaN; see [Appendix B](#appendix-b-differences-from-candid-010-informative).

### 5.4. Text, Booleans and Null

```
textlit(β) ⇐ text ⇝ text(utf8⁻¹(β))     if β is well-formed UTF-8
true       ⇐ bool ⇝ bool(true)
false      ⇐ bool ⇝ bool(false)
null       ⇐ null ⇝ null
```

### 5.5. Options and Vectors

```
null         ⇐ opt t ⇝ null
opt e        ⇐ opt t ⇝ opt(v)               if e ⇐ t ⇝ v
vec(e₁, …, eₙ) ⇐ vec t ⇝ vec(v₁, …, vₙ)     if eᵢ ⇐ t ⇝ vᵢ for each i
blob(β)      ⇐ vec t ⇝ vec(nat8(b₁), …, nat8(bₙ))   if t is nat8, and β = ⟨b₁, …, bₙ⟩
```

These are the only rules for option types. A value is not implicitly made optional: at
`opt nat`, `opt 5` is accepted and `5` is rejected. At `opt null`, `null` is the
absent value, and `opt null` is the present one.

### 5.6. Records and Variants

A record expression elaborates at a record type field by field, following the type:

```
record{i₁ = e₁; …; iₙ = eₙ} ⇐ record{j₁ : t₁; …; jₘ : tₘ} ⇝ record{j₁ = w₁; …; jₘ = wₘ}
    if, for each k from 1 to m:
       either jₖ = iₗ for some l, and eₗ ⇐ tₖ ⇝ wₖ,
       or     jₖ is no iₗ, tₖ is null, reserved, or an option type, and wₖ = null
```

A field of the expression whose id the type does not have is ignored, as decoding
ignores such a field in binary data. A field of the type that the expression does not
have is filled with `null` if its type has that value, and the record is rejected
otherwise.

A variant expression elaborates if its field is one of the type's:

```
variant{i = e} ⇐ variant{…; i : t; …} ⇝ variant{i = v}    if e ⇐ t ⇝ v
```

### 5.7. References

```
principal(p) ⇐ principal      ⇝ principal(p)
service(p)   ⇐ service {…}    ⇝ service(p)
func(p, m)   ⇐ func (…) → (…) ⇝ func(p, m)
```

A reference is not checked against the service or function type it is elaborated at.
Text alone cannot show whether principal *p* provides a method *m*.

The three kinds of reference do not mix. A `principal` expression is rejected at a
service type, and a `service` expression at `principal`.

### 5.8. Empty

No rule yields a value at `empty`, so every expression is rejected there.

### 5.9. Argument Sequences

An argument sequence elaborates at a sequence of types position by position. Arguments
beyond the types are ignored, and types beyond the arguments are filled as missing
record fields are:

```
(e₁, …, eₙ) ⇐ (t₁, …, tₘ) ⇝ (v₁, …, vₘ)
    if, for each k from 1 to m:
       either k ≤ n, and eₖ ⇐ tₖ ⇝ vₖ,
       or     k > n, tₖ is null, reserved, or an option type, and vₖ = null
```

Every argument MUST still be well-annotated ([Section 5.1](#51-annotations)), including
one that is ignored.

### 5.10. Properties (Informative)

The rules are designed so that the following hold. They are stated here as obligations
on the rules, to be proved about the reference model.

- **Determinism.** For each expression and type, at most one value is yielded.
- **Well-typedness.** If `e ⇐ t ⇝ v`, then `v` is a value of type `t`.
- **Termination.** Elaboration recurses on the expression, so it terminates even at a
  recursive type.

## 6. Inference

An implementation MAY read text for which no types are given, as `didc` does when it
encodes text without a description. Such an implementation MUST infer the types as this
section says, and then elaborate the text at them as [Section 5](#5-elaboration) says.
The text has the values that elaboration yields, at the types inferred. There is no
other way to read a value: inference chooses types, and does not produce values.

No types are given, so there is no environment of type definitions either. A type name
in an annotation MUST be rejected, and every type in this section is finite.

### 6.1. Inferred Types

An inferred type is a type in which some parts are marked as **written**,
`written(s)`: the type *s* of an annotation, as it was written. A written type is
rigid. The text inside an annotation is elaborated at it ([Section 5.1](#51-annotations)),
and only an equivalent type would accept it, so a written type joins only with a type
that fits it, and stays written ([Section 6.3](#63-joining-types)). Once inference is
done, the marks are erased: `written(s)` is the type *s*.

A blob is marked too, as `blob`, which is erased to `vec nat8`. A blob elaborates at
`vec nat8` and at `reserved` alone ([Section 5.5](#55-options-and-vectors)), where a
vector of numbers would elaborate at any vector of a type that fits them, so the two
join by different rules.

### 6.2. Rules

An expression *e* infers an inferred type *t*, written `e ⇒ t`:

```
intlit(z)                    ⇒ int
floatlit(s, q)               ⇒ float64
textlit(β)                   ⇒ text
true, false                  ⇒ bool
null                         ⇒ null
opt e                        ⇒ opt t                      if e ⇒ t
vec(e₁, …, eₙ)               ⇒ vec u                      if eᵢ ⇒ tᵢ for each i,
                                                          and u = (…((empty ⊔ t₁) ⊔ t₂) … ⊔ tₙ)
blob(β)                      ⇒ blob
record{i₁ = e₁; …; iₙ = eₙ}  ⇒ record{i₁ : t₁; …; iₙ : tₙ}  if eₖ ⇒ tₖ for each k
variant{i = e}               ⇒ variant{i : t}             if e ⇒ t
principal(p)                 ⇒ principal
service(p)                   ⇒ service {}
func(p, m)                   ⇒ func () → ()
(e : s)                      ⇒ written(s)
```

A vector's element type is the join of its elements' types, taken from the left; the
join is defined in [Section 6.3](#63-joining-types). If a join is undefined, the text
MUST be rejected. The empty vector infers `vec empty`.

An annotation infers its type without looking at its expression. Whether the annotation
holds is for elaboration to decide, as [Section 5.1](#51-annotations) requires.

An argument sequence infers one type for each argument, and is then elaborated at them
([Section 5.9](#59-argument-sequences)):

```
(e₁, …, eₙ) ⇒ (t₁, …, tₙ)    if eᵢ ⇒ tᵢ for each i
```

### 6.3. Joining Types

The join `t ⊔ t'` of two inferred types is given by the first of these rules that
applies. If none does, the join is undefined. Here `empty`, `null`, `opt`, `vec`,
`record` and `variant` stand for types that are not written.

```
empty ⊔ t                 = t
t ⊔ empty                 = t
written(s) ⊔ t            = written(s)       if t fits s
t ⊔ written(s)            = written(s)       if t fits s
null ⊔ opt t              = opt t
opt t ⊔ null              = opt t
opt t ⊔ opt t'            = opt (t ⊔ t')
vec t ⊔ vec t'            = vec (t ⊔ t')
vec t ⊔ blob              = blob             if t fits nat8
blob ⊔ vec t              = blob             if t fits nat8
record{F} ⊔ record{G}     = record{H}
variant{F} ⊔ variant{G}   = variant{F ∪ G, joining the alternatives they share}
t ⊔ t                     = t                if t is a primitive type, service {},
                                             func () → (), or blob
```

In the record rule, *H* has a field for each id of *F* or *G*. An id with type *t* in
*F* and *t'* in *G* has type `t ⊔ t'`. An id in only one of them keeps its type *t*,
which MUST accept `null`: `null`, an option type, or `written(s)` where *s* is `null`,
`reserved` or an option type. A record without the field then elaborates with the field
filled with `null` ([Section 5.6](#56-records-and-variants)). Otherwise the join is
undefined.

An inferred type *t* **fits** a type *s* when every expression that infers *t*
elaborates at *s*, provided that it is well-annotated and its text literals are UTF-8.
It is given by the first of these rules that applies, and does not hold if none does.
Here `≡` is equivalence ([TYPES], Section 3.4).

```
empty      fits s                    for every s
written(s') fits s                   if s' ≡ s
t          fits reserved             for every other t
null       fits s                    if s is null or an option type
opt t      fits opt s                if t fits s
vec t      fits vec s                if t fits s
record{F}  fits record{G}            if each field of F that G has fits its type in G,
                                     and each field of G that F lacks accepts null
variant{F} fits variant{G}           if each alternative of F is in G, and fits its type there
p          fits p                    if p is a primitive type
service {} fits s                    if s is a service type
func () → () fits s                  if s is a function type
blob       fits vec nat8
```

A field of *F* that *G* lacks is ignored, as elaboration ignores it. A field of *G*
accepts `null` if its type is `null`, `reserved` or an option type.

So `vec { null; opt 1 }` infers `vec opt int`, and `vec { record {}; record { a = opt 1 } }`
infers `vec record { a : opt int }`. `vec { 1; "a" }` is rejected, and so is
`vec { record {}; record { a = 1 } }`, since `int` does not accept `null`.
`vec { (1 : nat); 2 }` is rejected too: `int` does not fit `nat`, since a literal of
type `int` may be negative. Annotating the vector instead, `(vec { 1; 2 } : vec nat)`,
gives `vec nat`. `vec { vec {}; (vec { 1 } : vec nat) }` gives `vec vec nat`, since
`vec empty` fits `vec nat`. `vec { blob "a"; vec {} }` gives `vec vec nat8`, but
`vec { blob "a"; (vec {} : vec reserved) }` is rejected: a blob does not fit `vec reserved`,
though its bytes would.

### 6.4. Properties (Informative)

- **Completeness.** If `e ⇒ t`, *e* is well-annotated and every text literal in it is
  well-formed UTF-8, then `e ⇐ t` yields a value. Inference never chooses a type at
  which its own text is rejected. The marks are what make this hold: without them,
  `vec { (null : null); opt 1 }` would infer `vec opt int`, at which `(null : null)`
  is rejected.
- **Fitting.** `t fits s` holds exactly when `t ⊔ written(s)` is defined, and then every
  expression that infers *t* elaborates at *s*.
- **Termination.** Inference recurses on the expression, and the join on two finite
  types.

## 7. Conformance

An implementation conforms to this document if, for every text and every type, it
either rejects the text or yields the value given by [Sections 3 to 5](#3-lexical-structure),
and it rejects only where those sections require it or where
[Section 8](#8-security-considerations) permits it.

An implementation that reads text without types ([Section 6](#6-inference)) conforms
if, for every text, it either rejects the text or infers the types given by that section
and yields the values that elaboration at them gives, and rejects only as above.

Conformance vectors of kind `parse`, each a text, its types and the expected values or
a rejection, and of kind `infer`, each a text and the expected types and values or a
rejection, are written from the reference model in [lean/](../), whose
[Candid/Text/](../Candid/Text/) implements this document, and published under
[conformance/](../../conformance/).

## 8. Security Considerations

Text values are often typed by people and are rarely hostile. They can still come from
outside: a web interface may send typed text to a service that parses it. An
implementation MAY reject a well-formed input for lack of resources, as described for
binary data in [BINARY], Section 9, and SHOULD bound the following:

- **Nesting.** Every bracket adds a level of recursion to a straightforward parser.
- **Integer literals.** The value of an integer literal is unbounded, and converting a
  long literal from decimal costs time quadratic in its length in a naïve
  implementation.
- **Float literals.** The exponent is unbounded. An implementation SHOULD round
  without computing 10 raised to the exponent: `1e999999999` rounds to infinity, and
  should take no more time to read than `1e999`.
- **Missing fields.** A record expression is filled with `null` for each field of its
  type that it lacks ([Section 5.6](#56-records-and-variants)), so a few bytes can stand
  for a whole record type, many times over: `vec { record {}; … }` at a vector of
  records with many optional fields. Read without types, the record type comes from the
  text too ([Section 6](#6-inference)). An implementation SHOULD bound the values it
  builds, and SHOULD check an annotation that elaboration ignores without building its
  value.
- **Inference.** Joining a vector's elements one at a time, each into a type that holds
  every field and alternative seen so far, costs time quadratic in the vector in a
  naïve implementation: `vec { variant { a }; variant { b }; … }` joins each element
  into a variant type with one more alternative than the last. An implementation SHOULD
  join in time near linear in the text.

## 9. References

### 9.1. Normative References

[BINARY]
: "Candid Binary Format", [Binary.md](Binary.md). For resource limits.

[DID]
: "Candid Interface Descriptions", [Did.md](Did.md). For the syntax of types.

[IEEE754]
: IEEE, "IEEE Standard for Floating-Point Arithmetic", IEEE Std 754-2019.

[RFC2119]
: Bradner, S., "Key words for use in RFCs to Indicate Requirement Levels", BCP 14,
  RFC 2119, March 1997.

[RFC4648]
: Josefsson, S., "The Base16, Base32, and Base64 Data Encodings", RFC 4648, October 2006.

[RFC5234]
: Crocker, D., Ed., and P. Overell, "Augmented BNF for Syntax Specifications: ABNF",
  STD 68, RFC 5234, January 2008.

[RFC7405]
: Kyzivat, P., "Case-Sensitive String Support in ABNF", RFC 7405, December 2014.

[RFC8174]
: Leiba, B., "Ambiguity of Uppercase vs Lowercase in RFC 2119 Key Words", BCP 14,
  RFC 8174, May 2017.

[TYPES]
: "Candid Types and Values", [Types.md](Types.md). For the data model, the field-id
  hash, equivalence of types, and coercion.

[UNICODE]
: The Unicode Consortium, "The Unicode Standard".

### 9.2. Informative References

[CANDID]
: DFINITY, "Candid Specification", [spec/Candid.md](../../spec/Candid.md). The current
  specification, which this document is compared with in Appendix A.

[IC-INTERFACE]
: DFINITY, "The Internet Computer Interface Specification", section "Principals".

[WASM]
: WebAssembly Community Group, "WebAssembly Core Specification", section "Text Format:
  Values". The escapes of text literals and the forms of float literals follow it.

## Appendix A. Textual Form of Principals

A principal is a sequence of at most 29 bytes *p* ([TYPES], Section 3.1). Its **canonical textual form** is computed as
follows:

1. Let *c* be the CRC-32 of *p*, as four bytes, most significant first. CRC-32 is the
   checksum of ISO 3309 and ITU-T V.42, the one computed by zlib.
2. Let *s* be the base32 encoding [RFC4648] of `c ‖ p`, in lowercase and without padding.
3. Split *s* into groups of five characters, the last of which may be shorter, and join
   them with `-`.

For example, the empty principal has the form `aaaaa-aa`.

A text denotes the principal *p* if it equals the canonical form of *p*, ignoring the
case of ASCII letters. Any other text MUST be rejected: one that is not base32, whose
checksum does not match, or whose dashes are not where the canonical form puts them.

A text that would denote a sequence of more than 29 bytes denotes no principal, and
MUST be rejected. This is the same textual form as the Internet Computer's
[IC-INTERFACE], so the longest text of a principal is 63 characters.

## Appendix B. Differences from candid 0.10 (Informative)

This appendix lists where this document decides something [CANDID] does not, and where
it differs from `candid_parser` 0.10, the Rust implementation. Each item that differs
from 0.10 is a proposed change to 0.10, or a decision this draft still has to make.

### B.1. Decided Here, Silent in Candid.md

- The meaning of text at a type ([Section 5](#5-elaboration)). [CANDID] says only that
  types are known from context.
- Fields not in the type are ignored, and missing fields and arguments of type `null`,
  `reserved` or an option type are filled with `null`
  ([Sections 5.6](#56-records-and-variants) and [5.9](#59-argument-sequences)). This
  agrees with 0.10 and with `test/construct.test.did`.
- Every expression elaborates at `reserved` ([Section 5.2](#52-reserved)), agreeing
  with 0.10.
- Keywords cannot be identifiers ([Section 3.3](#33-keywords-and-identifiers)), agreeing
  with 0.10. [CANDID] lists no keywords.
- Comments may appear in values, agreeing with 0.10. [CANDID] defines comments only for
  types.
- Text that is not UTF-8 after byte escapes is rejected as text and accepted as a blob,
  agreeing with 0.10.
- The textual form of principals ([Appendix A](#appendix-a-textual-form-of-principals)).
  [CANDID] calls it a "URI".
- A positional field after id 2³² − 1 is rejected. [CANDID]'s "previous + 1" is
  undefined there.
- A signed hexadecimal integer such as `-0x10` is accepted, agreeing with 0.10.
  [CANDID]'s grammar has hexadecimal only for naturals.
- There is no hexadecimal float literal, such as `0x1.8p1`
  ([Section 3.4](#34-numbers)), agreeing with 0.10. [CANDID]'s grammar has them, as
  Motoko's own syntax does, but no implementation of Candid's value text is known to
  read them: 0.10 rejects them, and Motoko does not read value text at all. A decimal
  literal denotes every value of a float type but a NaN, so they add nothing that can be
  written.

### B.2. Different from candid 0.10

| Input | candid 0.10 | This document |
|---|---|---|
| `record { 4294967295 = 1; 2 }` | panics in a debug build; in a release build the second field gets id 0 | rejected |
| `0X10` | panics | rejected: not a token |
| `(5 : nat)` at `int` | accepted | rejected: an annotation does not convert ([5.1](#51-annotations)) |
| `(1.5 : float64)` at `float32` | accepted, rounded | rejected, as above |
| `(1 : nat)` at `reserved` | accepted | rejected, as above |
| `()` at `(opt nat)` | accepted by `annotate_types`, rejected by `didc encode` | accepted: `(null)` |
| `(1, 2)` at `(nat)` | `annotate_types` panics; `didc encode` accepts | accepted: `(nat(1))` |
| A float literal at `float32` | rounded to `float64`, then to `float32` | rounded once ([5.3](#53-numbers)) |
| `-0` at `nat` | rejected | accepted: 0 |
| `- 5`, `-/* */5` | accepted | rejected: a sign is part of its number |
| `1_`, `1__0`, `"\u{41_}"` | accepted | rejected |
| `1_000.5` | rejected | accepted |
| `.5` | accepted | rejected |
| A raw tab, line break, other C0 control character or U+007F in a text literal | accepted | rejected |
| `record { query = 1 }` | rejected: `query` is a keyword | accepted: a field named `query` |
| `(vec { null; opt 1 })` without types | rejected: a vector has its first element's type | `(vec opt int)` ([6.3](#63-joining-types)) |
| `(vec { service "aaaaa-aa"; principal "aaaaa-aa" })` without types | accepted: each value is written as it is, and a principal's bytes are a service's | rejected: `principal` does not join `service {}` |
| `(vec { (1 : nat); 2 })` without types | `(vec nat)`: an unannotated number takes the vector's type | rejected: `int` does not fit `nat` |

`candid_parser` also builds a `String` from bytes that may not be UTF-8 before it checks
them, which Rust's rules forbid, even when the check then rejects the literal.

### B.3. Open Issues

- **NaN.** No literal denotes a NaN, so there is no text for a `float32` or `float64`
  value that is one. Neither this document nor 0.10 can write every value of a float
  type.
- **Annotations.** [Section 5.1](#51-annotations) requires the annotated type to be
  the expected one. The alternative is to allow any subtype and coerce, as decoding does.
  That would accept `(5 : nat)` at `int`, but also turn `("x" : text)` at `opt nat` into
  `null` without complaint.

## Appendix C. Examples (Informative)

| Text | Type | Result |
|---|---|---|
| `(5)` | `(nat8)` | `nat8(5)` |
| `(5)` | `(opt nat)` | rejected |
| `(opt 5)` | `(opt nat)` | `opt(nat(5))` |
| `(null)` | `(opt null)` | `null` |
| `(opt null)` | `(opt null)` | `opt(null)` |
| `(0x_ff)` | `(nat)` | rejected: an underscore may not follow `0x` |
| `(0xff)` | `(nat16)` | `nat16(255)` |
| `(1)` | `(float64)` | rejected |
| `(-0.0)` | `(float64)` | `float64(0x8000000000000000)` |
| `(1e400)` | `(float64)` | `float64(0x7FF0000000000000)`, infinity |
| `("\u{2603}")` | `(text)` | `text("☃")` |
| `("\u{26_03}")` | `(text)` | `text("☃")` |
| `("\u{2603")` | `(text)` | rejected: unterminated escape |
| `("\ff")` | `(text)` | rejected: not UTF-8 |
| `(blob "\ff")` | `(blob)` | `vec(nat8(255))` |
| `(record { whatever = 0 })` | `(record {})` | `record{}` |
| `(record { a = 1; 2 })` | `(record { a : nat; 98 : nat })` | `record{97 = nat(1); 98 = nat(2)}` |
| `(record {})` | `(record { a : opt nat })` | `record{97 = null}` |
| `(record { a = 1; 97 = 2 })` | any | rejected: id 97 twice |
| `(variant {})` | `(variant {})` | rejected: no syntax |
| `(vec { 1; -1 })` | `(vec nat)` | rejected: `-1` is not a `nat` |
| `(vec { 1; -1 })` | `(reserved)` | `null` |
| `((1 : text))` | `(reserved)` | rejected: not well-annotated |
| `(principal "aaaaa-aa")` | `(principal)` | `principal(⟨⟩)` |
| `(principal "w7x7r-cok77-xa")` | `(service {})` | rejected: a principal is not a service |
| `(func "aaaaa-aa".m)` | `(func () -> ())` | `func(⟨⟩, "m")` |
| `(1, 2)` | `(nat)` | `(nat(1))` |
| `()` | `(opt nat, null)` | `(null, null)` |

[CANDID]: ../../spec/Candid.md
[DID]: Did.md
[TYPES]: Types.md
