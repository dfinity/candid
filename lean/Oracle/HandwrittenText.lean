/-
Hand-written `parse` vectors: text, the types it is read at, and what it reads as,
following `lean/Spec/TextValues.md`. As in `Oracle/Handwritten.lean`, each expectation
is written down from the document rather than computed by the model, and the ids say
what each case shows. Section numbers in the ids are the document's.

Where an implementation is known to answer differently, the document's Appendix B.2
says so.
-/

import Oracle.Handwritten

namespace Oracle

open Candid
open Candid.Slot
open Candid.Composite

def expectParse (text : String) (ts : TypeSequence) (want : Option (List Value)) (id : String) :
    Vector :=
  ⟨s!"text: {id}", .parse text ts want⟩

/-- One type that is one composite. -/
def oneOf (c : Composite) : TypeSequence := typesOf do return [← intern c]

def accepts (text : String) (ts : TypeSequence) (vs : List Value) (id : String) : Vector :=
  expectParse text ts (some vs) id

def rejects (text : String) (ts : TypeSequence) (id : String) : Vector :=
  expectParse text ts none id

/-! ## Lexical structure (Section 3) -/

def textLexChecks : List Vector :=
  [ accepts "( /* a /* nested */ b */ 1 // to the end of the line\n )" (primitives [nat]) [.nat 1]
      "comments nest, and a line comment ends at the line feed (3.2)"
  , rejects "(1 /* unclosed)" (primitives [nat]) "an unclosed block comment (3.2)"
  , rejects "(record { opt = 1 })" (oneOf (recordOf [("opt", nat)]))
      "a keyword is not a field name (3.3)"
  , accepts "(record { \"opt\" = 1 })" (oneOf (recordOf [("opt", nat)]))
      [.record [(hashFieldName "opt", .nat 1)]] "a field named like a keyword is written as text (3.3)"
  , accepts "(record { nat = 1 })" (oneOf (recordOf [("nat", nat)]))
      [.record [(hashFieldName "nat", .nat 1)]] "a type name is an identifier, not a keyword (3.3)"
  , accepts "(record { query = 1 })" (oneOf (recordOf [("query", nat)]))
      [.record [(hashFieldName "query", .nat 1)]] "an annotation name is a field name (3.3)" ]

/-! ## Numbers (Sections 3.4 and 5.3) -/

def textIntChecks : List Vector :=
  [ accepts "(1_000)" (primitives [nat]) [.nat 1000] "an underscore separates digits (3.4)"
  , rejects "(1_)" (primitives [nat]) "an underscore cannot end a number (3.4)"
  , rejects "(1__0)" (primitives [nat]) "an underscore cannot follow another (3.4)"
  , rejects "(0x_ff)" (primitives [nat]) "an underscore cannot begin the digits (3.4)"
  , accepts "(0xFF)" (primitives [nat]) [.nat 255] "hexadecimal digits in either case (3.4)"
  , rejects "(0X10)" (primitives [nat]) "the hexadecimal prefix is lowercase (3.4)"
  , accepts "(+5)" (primitives [nat]) [.nat 5] "a signed literal at nat (5.3)"
  , accepts "(-0)" (primitives [nat]) [.nat 0] "minus zero at nat (5.3)"
  , rejects "(-1)" (primitives [nat]) "a negative literal at nat (5.3)"
  , rejects "(- 5)" (primitives [int]) "a sign is part of its number (3.4)"
  , accepts "(-0x10)" (primitives [int]) [.int (-16)] "a signed hexadecimal literal (3.4)"
  , accepts "(255, -128, 18446744073709551615, -9223372036854775808)"
      (primitives [nat8, int8, nat64, int64])
      [.nat8 255, .int8 (-128), .nat64 18446744073709551615, .int64 (-9223372036854775808)]
      "the ends of the fixed-width ranges (5.3)"
  , rejects "(256)" (primitives [nat8]) "past the top of nat8 (5.3)"
  , rejects "(-129)" (primitives [int8]) "past the bottom of int8 (5.3)"
  , rejects "(1)" (primitives [float64]) "an integer literal at a float type (5.3)"
  , rejects "(1.0)" (primitives [nat]) "a float literal at an integer type (5.3)" ]

def textFloatChecks : List Vector :=
  [ accepts "(1.5)" (primitives [float32]) [.float32 0x3fc00000] "1.5 at float32 (5.3)"
  , accepts "(0.1, 0.1)" (primitives [float32, float64]) [.float32 0x3dcccccd, .float64 0x3fb999999999999a]
      "0.1 rounded to each format (5.3)"
  , accepts "(1.0000000596046448)" (primitives [float32]) [.float32 0x3f800001]
      "rounded once, not first to float64 (5.3)"
  , accepts "(1e400, 1e999999999)" (primitives [float64, float64])
      [.float64 0x7ff0000000000000, .float64 0x7ff0000000000000] "overflow rounds to infinity (5.3)"
  , accepts "(-1e-400, -0.0)" (primitives [float64, float32])
      [.float64 0x8000000000000000, .float32 0x80000000] "a zero keeps the literal's sign (5.3)"
  , accepts "(1_000.5)" (primitives [float64]) [.float64 0x408f440000000000]
      "an underscore in a float literal (3.4)"
  , rejects "(.5)" (primitives [float64]) "a float literal begins with a digit (3.4)"
  , accepts "(5.)" (primitives [float64]) [.float64 0x4014000000000000] "a point with no fraction (3.4)"
  , rejects "(0x1p4)" (primitives [float64]) "no hexadecimal float literal, with an exponent (3.4)"
  , rejects "(0x1.8)" (primitives [float64]) "no hexadecimal float literal, with a point (3.4)"
  , rejects "(0x1.8p1)" (primitives [float32]) "no hexadecimal float literal, with both (3.4)"
  , rejects "(1p4)" (primitives [float64]) "p is not an exponent of a decimal literal (3.4)" ]

/-- Rounding at the edges of each format (5.3). Each bit pattern is worked out by hand:
float32 has a 24-bit significand and its least subnormal is 2^-149; float64 has 53 bits
and 2^-1074. The boundaries themselves, as exact decimals, are in
`textDecimalRoundingChecks`. -/
def textRoundingChecks : List Vector :=
  [ accepts "(16777217.0, 16777219.0)" (primitives [float32, float32])
      [.float32 0x4b800000, .float32 0x4b800002] "decimal float32 ties go to even (5.3)"
  , accepts "(1e-45)" (primitives [float32]) [.float32 0x00000001]
      "a decimal literal rounds to a nonzero float32 subnormal (5.3)"
  , accepts "(9007199254740993.0, 9007199254740995.0)" (primitives [float64, float64])
      [.float64 0x4340000000000000, .float64 0x4340000000000002] "decimal float64 ties go to even (5.3)"
  , accepts "(5e-324)" (primitives [float64]) [.float64 0x0000000000000001]
      "a decimal literal rounds to a nonzero float64 subnormal (5.3)" ]

/-- `n * 2^e` written exactly as a decimal literal: for `e < 0` it is `n * 5^-e` scaled
by `10^e`. It only writes numbers out, so it shares nothing with the rounding it tests. -/
def exactDecimal (n : Nat) (e : Int) (neg := false) : String :=
  let sign := if neg then "-" else ""
  if 0 ≤ e then s!"{sign}{n * 2 ^ e.toNat}.0" else s!"{sign}{n * 5 ^ (-e).toNat}.0e{e}"

/-- The boundaries of each format, in decimal, at their exact values. -/
def textDecimalRoundingChecks : List Vector :=
  let pair (a b : String) := s!"({a}, {b})"
  [ accepts (pair (exactDecimal 1 (-149)) (exactDecimal 1 (-149) (neg := true))) (primitives [float32, float32])
      [.float32 0x00000001, .float32 0x80000001] "the least float32 subnormal, in decimal (5.3)"
  , accepts (pair (exactDecimal 1 (-150)) (exactDecimal 3 (-150))) (primitives [float32, float32])
      [.float32 0x00000000, .float32 0x00000002]
      "float32 ties around the least subnormal, in decimal (5.3)"
  , accepts (pair (exactDecimal (2 ^ 23 - 1) (-149)) (exactDecimal (2 ^ 24 - 1) (-150)))
      (primitives [float32, float32]) [.float32 0x007fffff, .float32 0x00800000]
      "the greatest float32 subnormal and the carry above it, in decimal (5.3)"
  , accepts (pair (exactDecimal (2 ^ 25 - 1) (-24)) (exactDecimal (2 ^ 25 - 1) 103))
      (primitives [float32, float32]) [.float32 0x40000000, .float32 0x7f800000]
      "float32 ties that carry into the exponent and past the greatest finite, in decimal (5.3)"
  , accepts (pair (exactDecimal 1 (-1074)) (exactDecimal 1 (-1074) (neg := true)))
      (primitives [float64, float64]) [.float64 0x0000000000000001, .float64 0x8000000000000001]
      "the least float64 subnormal, in decimal (5.3)"
  , accepts (pair (exactDecimal 1 (-1075)) (exactDecimal 3 (-1075))) (primitives [float64, float64])
      [.float64 0x0000000000000000, .float64 0x0000000000000002]
      "float64 ties around the least subnormal, in decimal (5.3)"
  , accepts (pair (exactDecimal (2 ^ 52 - 1) (-1074)) (exactDecimal (2 ^ 53 - 1) (-1075)))
      (primitives [float64, float64]) [.float64 0x000fffffffffffff, .float64 0x0010000000000000]
      "the greatest float64 subnormal and the carry above it, in decimal (5.3)"
  , accepts (pair (exactDecimal (2 ^ 54 - 1) (-53)) (exactDecimal (2 ^ 54 - 1) 970))
      (primitives [float64, float64]) [.float64 0x4000000000000000, .float64 0x7ff0000000000000]
      "float64 ties that carry into the exponent and past the greatest finite, in decimal (5.3)" ]

/-! ## Text (Sections 3.5 and 5.4) -/

def textTextChecks : List Vector :=
  [ rejects "(\"a\tb\")" (primitives [text]) "a raw tab in a text literal (3.5)"
  , rejects "(\"a\nb\")" (primitives [text]) "a raw line feed in a text literal (3.5)"
  , accepts "(\"\\t\\n\\r\\\\\\\"\\'\")" (primitives [text]) [.text "\t\n\r\\\"'"] "the simple escapes (3.5)"
  , accepts "(\"\u0085\")" (primitives [text]) [.text "\u0085"] "a raw C1 control character (3.5)"
  , accepts "(\"\\e2\\98\\83\")" (primitives [text]) [.text "☃"] "byte escapes that make UTF-8 (3.5)"
  , rejects "(\"\\ff\")" (primitives [text]) "byte escapes that do not make UTF-8, as text (5.4)"
  , accepts "(blob \"\\ff\")" (oneOf (.vec nat8)) [.vec [.nat8 0xff]]
      "byte escapes that do not make UTF-8, as a blob (4.2)"
  , accepts "(blob \"é\")" (oneOf (.vec nat8)) [.vec [.nat8 0xc3, .nat8 0xa9]]
      "a blob of a character is its UTF-8 (3.5)"
  , accepts "(\"\\u{0000000041}\")" (primitives [text]) [.text "A"] "leading zeros in a code point (3.5)"
  , rejects "(\"\\u{d800}\")" (primitives [text]) "a surrogate is not a scalar value (3.5)"
  , rejects "(\"\\u{110000}\")" (primitives [text]) "past the last code point (3.5)"
  , rejects "(\"\\u{}\")" (primitives [text]) "an empty code point (3.5)"
  , rejects "(\"\\u{41_}\")" (primitives [text]) "an underscore cannot end a code point (3.5)"
  , rejects "(\"\\q\")" (primitives [text]) "an unknown escape (3.5)" ]

/-! ## Constructed values (Sections 4.2, 5.5 and 5.6) -/

def textOptVecChecks : List Vector :=
  [ rejects "(5)" (oneOf (.opt nat)) "a value is not made optional (5.5)"
  , accepts "(opt 5)" (oneOf (.opt nat)) [.opt (.nat 5)] "opt (5.5)"
  , accepts "(null, opt null)" (typesOf do let t ← intern (.opt null); return [t, t])
      [.null, .opt .null] "null is absent at opt null, and opt null is present (5.5)"
  , accepts "(vec { 1; 2; })" (oneOf (.vec nat)) [.vec [.nat 1, .nat 2]]
      "a trailing separator in a vector (4.1)"
  , accepts "(vec {})" (oneOf (.vec nat8)) [.vec []] "an empty vector at blob (5.5)"
  , rejects "(blob \"a\")" (oneOf (.vec nat16)) "a blob at a vector of something else (5.5)" ]

def recordAT : TypeSequence := oneOf (recordOf [("a", nat)])

def textRecordChecks : List Vector :=
  [ accepts "(record { a = 1; 2 })" (oneOf (.record [(97, nat), (98, nat)]))
      [.record [(97, .nat 1), (98, .nat 2)]] "a positional field follows the field before it (4.2)"
  , accepts "(record { whatever = 0 })" (oneOf (.record [])) [.record []]
      "a field the type does not have is ignored (5.6)"
  , accepts "(record { a = 1; b = vec { 1; -1 } })" recordAT [.record [(97, .nat 1)]]
      "an ignored field is not elaborated (5.6)"
  , accepts "(record {})" (typesOf do
        let o ← intern (.opt nat)
        return [← intern (recordOf [("a", o), ("b", null), ("c", reserved)])])
      [.record [(97, .null), (98, .null), (99, .null)]]
      "a missing field of type opt, null or reserved is null (5.6)"
  , rejects "(record {})" recordAT "a missing field of type nat (5.6)"
  , rejects "(record { a = 1; 97 = 2 })" (primitives [reserved]) "a field id given twice (4.2)"
  , rejects "(record { 4294967295 = 1; 2 })" (primitives [reserved])
      "a positional field after the last id (4.2)"
  , rejects "(record { 4294967296 = 1 })" (primitives [reserved]) "a field id past 32 bits (4.2)"
  , accepts "(record { 0x61 = 1 })" recordAT [.record [(97, .nat 1)]] "a hexadecimal field id (4.2)"
  , accepts "(variant { a })" (oneOf (variantOf [("a", null), ("b", nat)]))
      [.variant 97 .null] "a variant label alone is null (4.2)"
  , rejects "(variant {})" (oneOf (.variant [])) "a variant has one field (4.1)"
  , rejects "(variant { a; })" (oneOf (variantOf [("a", null)])) "no separator after a variant's field (4.1)"
  , rejects "(variant { c = 1 })" (oneOf (variantOf [("a", null), ("b", nat)]))
      "a variant field the type does not have (5.6)" ]

/-! ## Reserved, empty, references, annotations, arguments -/

def textMiscChecks : List Vector :=
  [ accepts "(vec { 1; -1 })" (primitives [reserved]) [.null] "anything is null at reserved (5.2)"
  , rejects "(null)" (primitives [empty]) "nothing elaborates at empty (5.8)"
  , accepts "(principal \"aaaaa-aa\", principal \"AAAAA-AA\")" (primitives [principal, principal])
      [.principal [], .principal []] "a principal's text, in either case (Appendix A)"
  , rejects "(principal \"aaaaaaa\")" (primitives [principal]) "a principal's dashes are checked (Appendix A)"
  , rejects "(principal \"aaaaa-ab\")" (primitives [principal]) "a principal's checksum is checked (Appendix A)"
  , accepts "(principal \"bnkmk-jqaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaa\")"
      (primitives [principal]) [.principal (List.replicate 29 0)] "a principal of 29 bytes (Appendix A)"
  , rejects "(principal \"aacd5-niaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa-aaaaa\")"
      (primitives [principal]) "the text of 30 bytes is no principal (Appendix A)"
  , rejects "(principal \"w7x7r-cok77-xa\")" (oneOf (.service [])) "a principal is not a service (5.7)"
  , accepts "(service \"aaaaa-aa\")" (oneOf (.service [])) [.service []] "a service reference (5.7)"
  , accepts "(func \"aaaaa-aa\".\"mé\")" (oneOf (.func [nat] [] [.query])) [.func [] "mé"]
      "a function reference, its method named by text (5.7)" ]

def textAnnotationChecks : List Vector :=
  [ accepts "((5 : nat), 6 : nat8)" (primitives [nat, nat8]) [.nat 5, .nat8 6]
      "an annotation at its own type (5.1)"
  , rejects "((5 : nat))" (primitives [int]) "an annotation does not convert (5.1)"
  , rejects "((1.5 : float64))" (primitives [float32]) "an annotation does not narrow (5.1)"
  , rejects "((1 : nat))" (primitives [reserved]) "an annotation at reserved (5.1)"
  , rejects "((1 : text))" (primitives [reserved]) "an annotation that does not hold (5.1)"
  , accepts "((record { a = 1; b = 2 } : record { b : nat; a : nat }))"
      (oneOf (recordOf [("a", nat), ("b", nat)])) [.record [(97, .nat 1), (98, .nat 2)]]
      "the same type, its fields in another order (5.1)"
  , accepts "((func \"aaaaa-aa\".m : func (x : nat) -> () query))"
      (oneOf (.func [nat] [] [.query])) [.func [] "m"] "an annotation with a function type (5.1)"
  , rejects "((func \"aaaaa-aa\".m : func (x : nat, x : nat) -> ()))" (oneOf (.func [nat, nat] [] []))
      "a parameter name repeated in an annotation (5.1)"
  , rejects "((func \"aaaaa-aa\".m : func (\"\\ff\" : nat) -> ()))" (oneOf (.func [nat] [] []))
      "a parameter name that is not UTF-8 in an annotation (5.1)"
  , accepts "((func \"aaaaa-aa\".m : func (x : nat) -> (x : nat)))" (oneOf (.func [nat] [nat] []))
      [.func [] "m"] "a parameter and a result may share a name (5.1)"
  , rejects "((1 : t))" (primitives [nat]) "a type name with no definition (5.1)"
  , rejects "(record { a = 1; b = (1 : text) })" recordAT
      "an ignored field must be well-annotated (5.1)"
  , rejects "((record { a = 1; b = (1 : text) } : record { a : nat }))" recordAT
      "an annotation inside an annotation's ignored field must hold (5.1)" ]

def textArgumentChecks : List Vector :=
  [ accepts "(1, 2)" (primitives [nat]) [.nat 1] "an argument beyond the types is ignored (5.9)"
  , accepts "(1,)" (primitives [nat]) [.nat 1] "a trailing comma (4.1)"
  , accepts "()" (typesOf do return [← intern (.opt nat), null]) [.null, .null]
      "missing arguments of type opt and null (5.9)"
  , rejects "()" (primitives [nat]) "a missing argument of type nat (5.9)"
  , rejects "(1, (2 : text))" (primitives [nat]) "an ignored argument must be well-annotated (5.9)"
  , rejects "(1, (vec { 1; \"x\" } : vec nat))" (primitives [nat])
      "every element under an ignored annotation is checked, not only the first (5.1)"
  , rejects "(1) 2" (primitives [nat]) "input after the arguments" ]

/-! ## Inference (Section 6)

`infer` vectors: text read without types, the types it infers and the values it reads as
there. -/

def infers (text : String) (ts : TypeSequence) (vs : List Value) (id : String) : Vector :=
  ⟨s!"infer: {id}", .infer text (some (ts, vs))⟩

def rejectsInferred (text : String) (id : String) : Vector :=
  ⟨s!"infer: {id}", .infer text none⟩

def textInferenceChecks : List Vector :=
  [ infers "()" (primitives []) [] "no arguments, no types (6.2)"
  , infers "(1, -2, 1.5)" (primitives [int, int, float64])
      [.int 1, .int (-2), .float64 0x3ff8000000000000] "a number is int, a float float64 (6.2)"
  , infers "(\"a\", true, null)" (primitives [text, bool, null]) [.text "a", .bool true, .null]
      "text, a boolean and null (6.2)"
  , infers "(opt 1)" (oneOf (.opt int)) [.opt (.int 1)] "an option (6.2)"
  , infers "(vec {})" (oneOf (.vec empty)) [.vec []] "an empty vector is a vector of empty (6.2)"
  , infers "(blob \"ab\")" (oneOf (.vec nat8)) [.vec [.nat8 97, .nat8 98]] "a blob (6.2)"
  , infers "(record { 1; \"x\" })" (oneOf (.record [(0, int), (1, text)]))
      [.record [(0, .int 1), (1, .text "x")]] "a record, positional fields numbered (6.2)"
  , infers "(variant { a = 1 })" (oneOf (variantOf [("a", int)])) [.variant (hashFieldName "a") (.int 1)]
      "a variant has the one alternative written (6.2)"
  , infers "(principal \"aaaaa-aa\", service \"aaaaa-aa\", func \"aaaaa-aa\".m)"
      (typesOf do return [principal, ← intern (.service []), ← intern (.func [] [] [])])
      [.principal [], .service [], .func [] "m"] "references: principal, service {}, func () -> () (6.2)"
  , infers "(vec { null; opt 1 })" (typesOf do return [← intern (.vec (← intern (.opt int)))])
      [.vec [.null, .opt (.int 1)]] "null joins an option (6.3)"
  , infers "(vec { opt 1; null })" (typesOf do return [← intern (.vec (← intern (.opt int)))])
      [.vec [.opt (.int 1), .null]] "an option joins null (6.3)"
  , infers "(vec { opt null; opt opt 1 })"
      (typesOf do return [← intern (.vec (← intern (.opt (← intern (.opt int)))))])
      [.vec [.opt .null, .opt (.opt (.int 1))]] "options join inside options (6.3)"
  , infers "(vec { vec {}; vec { 1 } })" (typesOf do return [← intern (.vec (← intern (.vec int)))])
      [.vec [.vec [], .vec [.int 1]]] "empty joins anything (6.3)"
  , infers "(vec { vec {}; blob \"a\" })" (typesOf do return [← intern (.vec (← intern (.vec nat8)))])
      [.vec [.vec [], .vec [.nat8 97]]] "an empty vector joins a blob (6.3)"
  , rejectsInferred "(vec { blob \"a\"; vec { 1 } })" "a blob does not join a vector of int (6.3)"
  , infers "(vec { blob \"a\"; vec { (1 : nat8) } })"
      (typesOf do return [← intern (.vec (← intern (.vec nat8)))])
      [.vec [.vec [.nat8 97], .vec [.nat8 1]]] "a vector of written nat8 joins a blob (6.3)"
  , infers "(vec { blob \"a\"; blob \"b\" })"
      (typesOf do return [← intern (.vec (← intern (.vec nat8)))])
      [.vec [.vec [.nat8 97], .vec [.nat8 98]]] "a blob joins a blob (6.3)"
  , rejectsInferred "(vec { blob \"a\"; (vec {} : vec reserved) })"
      "a blob does not fit vec reserved, which it does not elaborate at (6.3)"
  , rejectsInferred "(vec { vec { (1 : reserved) }; blob \"a\" })"
      "a blob does not join a vector of written reserved (6.3)"
  , infers "(vec { blob \"a\"; (vec {} : vec nat8) })"
      (typesOf do return [← intern (.vec (← intern (.vec nat8)))])
      [.vec [.vec [.nat8 97], .vec []]] "a blob fits a written vec nat8 (6.3)"
  , infers "(vec { blob \"a\"; (null : reserved) })" (typesOf do return [← intern (.vec reserved)])
      [.vec [.null, .null]] "a blob fits reserved (6.3)"
  , rejectsInferred "(vec { 1; \"a\" })" "int does not join text (6.3)"
  , rejectsInferred "(vec { 1; 1.5 })" "int does not join float64 (6.3)"
  , infers "(vec { record {}; record { a = opt 1 } })"
      (typesOf do return [← intern (.vec (← intern (recordOf [("a", ← intern (.opt int))])))])
      [.vec [.record [(hashFieldName "a", .null)], .record [(hashFieldName "a", .opt (.int 1))]]]
      "a record without an optional field is filled with null (6.3)"
  , infers "(vec { record { a = 1; b = null }; record { a = 2 } })"
      (typesOf do return [← intern (.vec (← intern (recordOf [("a", int), ("b", null)])))])
      [.vec [.record [(hashFieldName "a", .int 1), (hashFieldName "b", .null)], .record [(hashFieldName "a", .int 2), (hashFieldName "b", .null)]]]
      "a field of type null only one record has (6.3)"
  , rejectsInferred "(vec { record {}; record { a = 1 } })"
      "a field only one record has must accept null (6.3)"
  , rejectsInferred "(vec { record { a = 1 }; record {} })"
      "a field only one record has must accept null, either side (6.3)"
  , infers "(vec { variant { a }; variant { b = 1 } })"
      (typesOf do return [← intern (.vec (← intern (variantOf [("a", null), ("b", int)])))])
      [.vec [.variant (hashFieldName "a") .null, .variant (hashFieldName "b") (.int 1)]] "variants join their alternatives (6.3)"
  , rejectsInferred "(vec { variant { a }; variant { a = 1 } })"
      "an alternative's types must join (6.3)"
  , infers "(vec { service \"aaaaa-aa\"; service \"aaaaa-aa\" })"
      (typesOf do return [← intern (.vec (← intern (.service [])))])
      [.vec [.service [], .service []]] "service {} joins itself (6.3)"
  , rejectsInferred "(vec { service \"aaaaa-aa\"; principal \"aaaaa-aa\" })"
      "a service does not join a principal (6.3)"
  -- Annotations.
  , infers "((1 : nat), (vec { 1 } : vec nat8))"
      (typesOf do return [nat, ← intern (.vec nat8)]) [.nat 1, .vec [.nat8 1]]
      "an annotation infers its type (6.2)"
  , rejectsInferred "((1 : text))" "an annotation that does not hold (5.1)"
  , rejectsInferred "((1 : T))" "a type name in an annotation (6)"
  , rejectsInferred "((1 : record { a : nat; a : nat }))" "an annotation's type that is malformed (6)"
  , infers "(vec { (1 : nat); (2 : nat) })" (typesOf do return [← intern (.vec nat)])
      [.vec [.nat 1, .nat 2]] "a written type joins an equivalent one (6.3)"
  , rejectsInferred "(vec { (1 : nat); 2 })" "int does not fit a written nat (6.3)"
  , rejectsInferred "(vec { 2; (1 : nat) })" "int does not fit a written nat, either side (6.3)"
  , infers "(vec { 1; (2 : int) })" (typesOf do return [← intern (.vec int)])
      [.vec [.int 1, .int 2]] "int fits a written int (6.3)"
  , rejectsInferred "(vec { (null : null); opt 1 })"
      "a written null is rigid: it does not join an option (6.1)"
  , infers "(vec { null; (opt 1 : opt nat) })" (typesOf do return [← intern (.vec (← intern (.opt nat)))])
      [.vec [.null, .opt (.nat 1)]] "null fits a written option (6.3)"
  , infers "(vec { vec {}; (vec { 1 } : vec nat) })"
      (typesOf do return [← intern (.vec (← intern (.vec nat)))])
      [.vec [.vec [], .vec [.nat 1]]] "vec empty fits a written vec nat (6.3)"
  , rejectsInferred "(vec { record {}; (record { a = 1 } : record { a : nat; b : opt nat }) })"
      "a record must give the fields a written record requires (6.3)"
  , infers "(vec { record { a = opt 1; c = 1 }; (record { a = null } : record { a : opt int }) })"
      (typesOf do return [← intern (.vec (← intern (recordOf [("a", ← intern (.opt int))])))])
      [.vec [.record [(hashFieldName "a", .opt (.int 1))], .record [(hashFieldName "a", .null)]]]
      "a field a written record lacks is ignored (6.3)"
  , rejectsInferred "(vec { record { a = 1 }; record { b = (null : opt nat) } })"
      "a field only one record has must accept null, even beside a written option (6.3)"
  , infers "(vec { record {}; record { a = (null : opt nat) } })"
      (typesOf do return [← intern (.vec (← intern (recordOf [("a", ← intern (.opt nat))])))])
      [.vec [.record [(hashFieldName "a", .null)], .record [(hashFieldName "a", .null)]]]
      "a written option accepts null, so a record without it is filled (6.3)"
  , infers "(vec { 1; (null : reserved) })" (typesOf do return [← intern (.vec reserved)])
      [.vec [.null, .null]] "every expression that is not an annotation fits reserved (6.3)"
  , infers "(vec { record { a = 1 }; record { a = (null : reserved) }; record {} })"
      (typesOf do return [← intern (.vec (← intern (recordOf [("a", reserved)])))])
      [.vec [.record [(hashFieldName "a", .null)], .record [(hashFieldName "a", .null)],
        .record [(hashFieldName "a", .null)]]]
      "a field joined into a written reserved accepts null from then on (6.3)"
  , rejectsInferred "(vec { record { a = null }; record { a = 1 } ; record {} })"
      "a field's types must join, whatever a later record lacks (6.3)"
  , rejectsInferred "(vec { (1 : nat); (null : reserved) })"
      "an annotation fits reserved only if it is reserved (6.3)"
  , infers "(vec { variant { a }; (variant { b = 1 } : variant { a; b : nat }) })"
      (typesOf do return [← intern (.vec (← intern (variantOf [("a", null), ("b", nat)])))])
      [.vec [.variant (hashFieldName "a") .null, .variant (hashFieldName "b") (.nat 1)]] "a variant fits a written variant with its alternative (6.3)"
  , rejectsInferred "(vec { variant { c }; (variant { b = 1 } : variant { a; b : nat }) })"
      "a variant's alternative must be in a written variant (6.3)"
  , infers "(vec { service \"aaaaa-aa\"; (service \"aaaaa-aa\" : service { m : () -> () }) })"
      (typesOf do
        let f ← intern (.func [] [] [])
        return [← intern (.vec (← intern (.service [("m", f)])))])
      [.vec [.service [], .service []]] "service {} fits a written service type (6.3)"
  -- Completeness: what inference chooses, elaboration accepts.
  , rejectsInferred "(\"\\ff\")" "text that is not UTF-8 infers text, then is rejected (6.4)"
  , rejectsInferred "(vec { 1; (1 : text) })" "an annotation that does not hold, inside a vector (6.4)" ]

def textChecks : List Vector :=
  textLexChecks ++ textIntChecks ++ textFloatChecks ++ textRoundingChecks ++ textDecimalRoundingChecks ++ textTextChecks ++ textOptVecChecks ++
  textRecordChecks ++ textMiscChecks ++ textAnnotationChecks ++ textArgumentChecks ++
  textInferenceChecks

end Oracle
