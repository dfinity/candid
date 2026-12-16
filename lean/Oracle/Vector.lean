/-
Conformance vectors, and their JSON form.

A vector is one assertion about the model that any Candid implementation can check:
a field-id hash, whether a type table is well formed, whether one type is a subtype
of another, what a value coerces to at another type, what a message decodes to,
what text reads as, or what a description means. `conformance/README.md` specifies the
JSON; this file is the reference reader and writer for it, and the two must agree.

The JSON is data, not a grammar: a type is its table and a root, exactly as the model
holds it (`Candid/Types.lean`), so a runner in any language can read vector #1 before
it has a `.did` parser. Field ids are numbers, never names -- the two are
indistinguishable at the type level, and leaving names out means a runner does not need
the hash to read a type.
-/

import Candid
import Lean.Data.Json

namespace Oracle

open Candid Lean

/-- The version of the vector format this file reads and writes. -/
def formatVersion : Nat := 0

/-- A type as written down: a table that has not been checked yet, and a root. A vector
may carry a malformed one on purpose, so checking it is the reader's job, not the
parser's. -/
structure Fixture where
  table : RawTypeTable
  root : Slot

instance : Coe (RawTypeTable × Slot) Fixture := ⟨fun (t, r) => ⟨t, r⟩⟩

/-- Check a fixture's table and then its root: the two steps every caller takes. -/
def Fixture.check? (f : Fixture) : Option ((t : TypeTable) × t.Root) := do
  let t ← f.table.check
  let r ← t.root? f.root
  return ⟨t, r⟩

/-- A sequence of types sharing one table: what a message is decoded at. -/
structure TypeSequence where
  table : RawTypeTable
  roots : List Slot

/-- Check the table, then every root. -/
def TypeSequence.check? (s : TypeSequence) : Option ((t : TypeTable) × List t.Root) := do
  let t ← s.table.check
  let rs ← s.roots.mapM t.root?
  return ⟨t, rs⟩

/-- An interface as written down (`lean/Spec/Did.md`, Section 6.4): a table that has not
been checked yet, each defined name's type, and the service declaration, if any, with
its initialization arguments if it is a constructor. -/
structure InterfaceFixture where
  table : RawTypeTable
  types : List (String × Slot)
  service : Option (Option (List Slot) × Slot)

/-- What a vector asserts. A subtype vector names two well-formed types; one that does
not is a broken vector, since subtyping is not defined on a malformed type. A coerce
vector's value has the type it is coerced from, and the expected result, if there is
one, has the type it is coerced to: coercion is only defined on well-typed values. -/
inductive Assertion where
  | hash (name : String) (want : FieldId)
  | wellFormed (type : Fixture) (want : Bool)
  | subtype (sub sup : Fixture) (want : Bool)
  /-- Whether `left` and `right` are the same type (`lean/Spec/Types.md`, Section 3.4).
  Both are well formed, each in its own table. -/
  | equivalent (left right : Fixture) (want : Bool)
  /-- `value : src ~> want : dst`, or no such value when `want` is `none`. -/
  | coerce (value : Value) (src dst : Fixture) (want : Option Value)
  /-- `bytes`, deserialised at `types`, are the values `want`, one per type, or are
  rejected when `want` is `none`. -/
  | decode (bytes : ByteArray) (types : TypeSequence) (want : Option (List Value))
  /-- `bytes`, deserialised at `types`, cost more than the model will spend
  (`costlyLimit`), so it gives no answer. An implementation may reject them for lack of
  resources, or decode them; it must not crash. -/
  | decodeCostly (bytes : ByteArray) (types : TypeSequence)
  /-- `text`, read as an argument sequence at `types` (`lean/Spec/TextValues.md`), is
  the values `want`, one per type, or is rejected when `want` is `none`. -/
  | parse (text : String) (types : TypeSequence) (want : Option (List Value))
  /-- `text`, read without types (`lean/Spec/TextValues.md`, Section 6), infers the types
  `want`, up to equivalence, and is their values, or is rejected when `want` is `none`. -/
  | infer (text : String) (want : Option (TypeSequence × List Value))
  /-- `text`, read as a description (`lean/Spec/Did.md`) at `main.did`, with `files` the
  descriptions it can import, by location, means the interface `want`, up to
  equivalence of types, or is rejected when `want` is `none`. -/
  | did (text : String) (files : List (String × String)) (want : Option InterfaceFixture)

structure Vector where
  /-- Unique within the suite. Human-readable, and stable: a runner's list of known
  divergences is keyed on it. -/
  id : String
  assertion : Assertion

/-! ## Names

The spelling of each primitive and annotation is the `.did` keyword for it. -/

def _root_.Candid.Primitive.name : Primitive → String
  | .null => "null" | .bool => "bool" | .nat => "nat" | .int => "int"
  | .nat8 => "nat8" | .nat16 => "nat16" | .nat32 => "nat32" | .nat64 => "nat64"
  | .int8 => "int8" | .int16 => "int16" | .int32 => "int32" | .int64 => "int64"
  | .float32 => "float32" | .float64 => "float64"
  | .text => "text" | .reserved => "reserved" | .empty => "empty"
  | .principal => "principal"

def _root_.Candid.Primitive.all : List Primitive :=
  [ .null, .bool, .nat, .int, .nat8, .nat16, .nat32, .nat64
  , .int8, .int16, .int32, .int64, .float32, .float64
  , .text, .reserved, .empty, .principal ]

def _root_.Candid.Primitive.ofName? (s : String) : Option Primitive := Primitive.all.find? (·.name == s)

def _root_.Candid.Annotation.name : Annotation → String
  | .query => "query" | .oneway => "oneway" | .compositeQuery => "composite_query"

def _root_.Candid.Annotation.ofName? : String → Option Annotation
  | "query" => some .query
  | "oneway" => some .oneway
  | "composite_query" => some .compositeQuery
  | _ => none

/-! ## Writing -/

/-! Bytes are lowercase hex, two digits each. -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- `n` as exactly `width` lowercase hex digits. -/
def hexFixed (width n : Nat) : String :=
  String.ofList ((List.range width).reverse.map fun i => hexDigit (n / 16 ^ i % 16))

def bytesToHex (bs : PrincipalBytes) : String := String.join (bs.map (hexFixed 2 ·.toNat))

/-- A primitive is its name; a reference is its table index. -/
def _root_.Candid.Slot.toJson : Slot → Json
  | .primitive p => .str p.name
  | .ref r => .num r

def labelledToJson (fs : List (FieldId × Slot)) : Json :=
  .arr (fs.map fun (id, s) => Json.arr #[.num id.toNat, s.toJson]).toArray

def slotsToJson (ss : List Slot) : Json := .arr (ss.map Slot.toJson).toArray

def _root_.Candid.Composite.toJson : Composite → Json
  | .opt t => .mkObj [("opt", t.toJson)]
  | .vec t => .mkObj [("vec", t.toJson)]
  | .record fs => .mkObj [("record", labelledToJson fs)]
  | .variant fs => .mkObj [("variant", labelledToJson fs)]
  | .func args rets ann => .mkObj [("func", .mkObj
      [ ("parameters", slotsToJson args), ("results", slotsToJson rets)
      , ("annotations", .arr (ann.map (Json.str ·.name)).toArray) ])]
  | .service ms => .mkObj [("service",
      .arr (ms.map fun (n, s) => Json.arr #[.str n, s.toJson]).toArray)]
  | .future op d => .mkObj [("future", .arr #[.num op, .str (bytesToHex d)])]

def Fixture.toJson (f : Fixture) : Json :=
  .mkObj [("table", .arr (f.table.entries.map Composite.toJson)), ("root", f.root.toJson)]

def TypeSequence.toJson (s : TypeSequence) : Json :=
  .mkObj [("table", .arr (s.table.entries.map Composite.toJson)),
    ("roots", .arr (s.roots.map Slot.toJson).toArray)]

/-! Values. Every number in a value is a decimal string, so that no reader loses
precision -- a JSON number past 2^53 does not survive most parsers -- and a float is its
bit pattern in hex, so that every NaN and both zeros survive too. -/

partial def valueToJson : Value → Json
  | .null => .null
  | .bool b => .bool b
  | .nat n => .mkObj [("nat", .str (toString n))]
  | .int i => .mkObj [("int", .str (toString i))]
  | .nat8 n => .mkObj [("nat8", .str (toString n))]
  | .nat16 n => .mkObj [("nat16", .str (toString n))]
  | .nat32 n => .mkObj [("nat32", .str (toString n))]
  | .nat64 n => .mkObj [("nat64", .str (toString n))]
  | .int8 i => .mkObj [("int8", .str (toString i.toInt))]
  | .int16 i => .mkObj [("int16", .str (toString i.toInt))]
  | .int32 i => .mkObj [("int32", .str (toString i.toInt))]
  | .int64 i => .mkObj [("int64", .str (toString i.toInt))]
  | .float32 b => .mkObj [("float32", .str (hexFixed 8 b.toNat))]
  | .float64 b => .mkObj [("float64", .str (hexFixed 16 b.toNat))]
  | .text s => .mkObj [("text", .str s)]
  | .opt v => .mkObj [("opt", valueToJson v)]
  | .vec vs => .mkObj [("vec", .arr (vs.map valueToJson).toArray)]
  | .record fs => .mkObj [("record",
      .arr (fs.map fun (id, v) => Json.arr #[.num id.toNat, valueToJson v]).toArray)]
  | .variant id v => .mkObj [("variant", .arr #[.num id.toNat, valueToJson v])]
  | .principal id => .mkObj [("principal", .str (bytesToHex id))]
  | .service id => .mkObj [("service", .str (bytesToHex id))]
  | .func id m => .mkObj [("func", .arr #[.str (bytesToHex id), .str m])]

/-- An expected coercion: the value, or `"reject"` when there is none. -/
def expectToJson : Option Value → Json
  | some v => .mkObj [("value", valueToJson v)]
  | none => .str "reject"

/-- Expected decoded values, or `"reject"`. -/
def expectValuesToJson : Option (List Value) → Json
  | some vs => .mkObj [("values", .arr (vs.map valueToJson).toArray)]
  | none => .str "reject"

def expectInferredToJson : Option (TypeSequence × List Value) → Json
  | some (ts, vs) => .mkObj [("types", ts.toJson), ("values", .arr (vs.map valueToJson).toArray)]
  | none => .str "reject"

def InterfaceFixture.toJson (i : InterfaceFixture) : Json :=
  .mkObj [("table", .arr (i.table.entries.map Composite.toJson)),
    ("types", .arr (i.types.map fun (n, s) => Json.arr #[.str n, s.toJson]).toArray),
    ("service", match i.service with
      | none => .null
      | some (init, s) => .mkObj [("init", match init with
          | none => .null
          | some ts => slotsToJson ts), ("type", s.toJson)])]

/-- An expected interface, or `"reject"`. -/
def expectInterfaceToJson : Option InterfaceFixture → Json
  | some i => .mkObj [("interface", i.toJson)]
  | none => .str "reject"

/-- One vector, on one line. Written by hand rather than through `Json.compress` so that
`id` and `kind` come first: `compress` sorts keys, and a file read by people as often
as by programs should lead with what a line is about. -/
def Vector.render (v : Vector) : String :=
  let field (k : String) (j : Json) := s!",{(Json.str k).compress}:{j.compress}"
  let head (kind : String) :=
    s!"\{\"id\":{(Json.str v.id).compress},\"kind\":{(Json.str kind).compress}"
  match v.assertion with
  | .hash name want =>
    head "hash" ++ field "name" (.str name) ++ field "expect" (.num want.toNat) ++ "}"
  | .wellFormed t want =>
    head "wellformed" ++ field "type" t.toJson ++ field "expect" (.bool want) ++ "}"
  | .subtype a b want =>
    head "subtype" ++ field "subtype" a.toJson ++ field "supertype" b.toJson ++
      field "expect" (.bool want) ++ "}"
  | .equivalent a b want =>
    head "equivalent" ++ field "left" a.toJson ++ field "right" b.toJson ++
      field "expect" (.bool want) ++ "}"
  | .coerce v a b want =>
    head "coerce" ++ field "value" (valueToJson v) ++ field "from" a.toJson ++
      field "to" b.toJson ++ field "expect" (expectToJson want) ++ "}"
  | .decode bs ts want =>
    head "decode" ++ field "bytes" (.str (bytesToHex bs.toList)) ++ field "types" ts.toJson ++
      field "expect" (expectValuesToJson want) ++ "}"
  | .decodeCostly bs ts =>
    head "decode" ++ field "bytes" (.str (bytesToHex bs.toList)) ++ field "types" ts.toJson ++
      field "expect" (.str "costly") ++ "}"
  | .parse text ts want =>
    head "parse" ++ field "text" (.str text) ++ field "types" ts.toJson ++
      field "expect" (expectValuesToJson want) ++ "}"
  | .infer text want =>
    head "infer" ++ field "text" (.str text) ++ field "expect" (expectInferredToJson want) ++ "}"
  | .did text files want =>
    let filesField := if files.isEmpty then "" else
      field "files" (.arr (files.map fun (l, t) => Json.arr #[.str l, .str t]).toArray)
    head "did" ++ field "text" (.str text) ++ filesField ++
      field "expect" (expectInterfaceToJson want) ++ "}"

/-- A whole file: one vector per line, so that a change to the model shows up in a diff
as exactly the vectors whose answers it changed. -/
def renderFile (vs : List Vector) : String :=
  s!"\{\"version\":{formatVersion},\"vectors\":[\n" ++
    ",\n".intercalate (vs.map Vector.render) ++ "\n]}\n"

/-! ## Reading

Strict: an unknown key, a missing key, or a value of the wrong shape is an error. A
reference reader that tolerated those would let a vector mean something its author
did not write. -/

def objFields (j : Json) : Except String (List (String × Json)) := do
  return (← j.getObj?).toList

/-- The object's keys, exactly. -/
def expectKeys (j : Json) (keys : List String) : Except String Unit := do
  let got := (← objFields j).map (·.1)
  unless got.length == keys.length && keys.all (got.contains ·) do
    throw s!"expected keys {keys}, got {got}"

def _root_.Candid.Slot.fromJson? : Json → Except String Slot
  | .str s => match Primitive.ofName? s with
    | some p => return .primitive p
    | none => throw s!"unknown primitive type {repr s}"
  | j => do return .ref (← j.getNat?)

def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Lowercase hex digits, read as one number. -/
def hexDigits? (s : String) : Except String Nat :=
  s.toList.foldlM (init := 0) fun acc c => match hexValue? c with
    | some d => pure (acc * 16 + d)
    | none => throw s!"not lowercase hex: {repr s}"

def bytesFromHex? (j : Json) : Except String PrincipalBytes := do
  let s ← j.getStr?
  unless s.length % 2 == 0 do throw s!"odd number of hex digits: {repr s}"
  let cs := s.toList
  (List.range (cs.length / 2)).mapM fun i =>
    return (← hexDigits? (String.ofList [cs[2 * i]!, cs[2 * i + 1]!])).toUInt8

def fieldIdFromJson? (j : Json) : Except String FieldId := do
  let n ← j.getNat?
  unless n < UInt32.size do throw s!"field id {n} does not fit in 32 bits"
  return n.toUInt32

def pairFromJson? (key : Json → Except String α) (j : Json) : Except String (α × Slot) := do
  match (← j.getArr?).toList with
  | [k, s] => return (← key k, ← Slot.fromJson? s)
  | _ => throw "expected a two-element array"

def slotsFromJson? (j : Json) : Except String (List Slot) := do
  (← j.getArr?).toList.mapM Slot.fromJson?

def labelledFromJson? (j : Json) : Except String (List (FieldId × Slot)) := do
  (← j.getArr?).toList.mapM (pairFromJson? fieldIdFromJson?)

def _root_.Candid.Composite.fromJson? (j : Json) : Except String Composite := do
  match ← objFields j with
  | [("opt", t)] => return .opt (← Slot.fromJson? t)
  | [("vec", t)] => return .vec (← Slot.fromJson? t)
  | [("record", fs)] => return .record (← labelledFromJson? fs)
  | [("variant", fs)] => return .variant (← labelledFromJson? fs)
  | [("func", f)] =>
    expectKeys f ["parameters", "results", "annotations"]
    let ann ← (← (← f.getObjVal? "annotations").getArr?).toList.mapM fun a => do
      let s ← a.getStr?
      match Annotation.ofName? s with
      | some a => pure a
      | none => throw s!"unknown function annotation {repr s}"
    return .func (← slotsFromJson? (← f.getObjVal? "parameters"))
      (← slotsFromJson? (← f.getObjVal? "results")) ann
  | [("service", ms)] =>
    return .service (← (← ms.getArr?).toList.mapM (pairFromJson? Json.getStr?))
  | [("future", f)] =>
    match (← f.getArr?).toList with
    | [op, d] => return .future (← op.getInt?) (← bytesFromHex? d)
    | _ => throw "expected a two-element array"
  | _ => throw s!"not a table entry: {j.compress}"

/-- A decimal string, in canonical form: what `toString` writes and nothing else, so
`"007"`, `"+7"`, `"-0"` and `"1_000"` are all errors. -/
def natFromJson? (j : Json) : Except String Nat := do
  let s ← j.getStr?
  match s.toNat? with
  | some n => if toString n == s then return n else throw s!"not canonical decimal: {repr s}"
  | none => throw s!"not a decimal natural: {repr s}"

def intFromJson? (j : Json) : Except String Int := do
  let s ← j.getStr?
  match s.toInt? with
  | some i => if toString i == s then return i else throw s!"not canonical decimal: {repr s}"
  | none => throw s!"not a decimal integer: {repr s}"

/-- A natural below `2^bits`. -/
def boundedNat? (bits : Nat) (j : Json) : Except String Nat := do
  let n ← natFromJson? j
  unless n < 2 ^ bits do throw s!"{n} does not fit in nat{bits}"
  return n

/-- An integer in two's-complement range for `bits`. -/
def boundedInt? (bits : Nat) (j : Json) : Except String Int := do
  let i ← intFromJson? j
  unless -(2 ^ (bits - 1) : Int) ≤ i && i < 2 ^ (bits - 1) do
    throw s!"{i} does not fit in int{bits}"
  return i

/-- Exactly `width` lowercase hex digits. -/
def hexFixed? (width : Nat) (j : Json) : Except String Nat := do
  let s ← j.getStr?
  unless s.length == width do throw s!"expected {width} hex digits: {repr s}"
  hexDigits? s

partial def valueFromJson? (j : Json) : Except String Value := do
  match j with
  | .null => return .null
  | .bool b => return .bool b
  | _ =>
  match ← objFields j with
  | [("nat", n)] => return .nat (← natFromJson? n)
  | [("int", i)] => return .int (← intFromJson? i)
  | [("nat8", n)] => return .nat8 (← boundedNat? 8 n).toUInt8
  | [("nat16", n)] => return .nat16 (← boundedNat? 16 n).toUInt16
  | [("nat32", n)] => return .nat32 (← boundedNat? 32 n).toUInt32
  | [("nat64", n)] => return .nat64 (← boundedNat? 64 n).toUInt64
  | [("int8", i)] => return .int8 (Int8.ofInt (← boundedInt? 8 i))
  | [("int16", i)] => return .int16 (Int16.ofInt (← boundedInt? 16 i))
  | [("int32", i)] => return .int32 (Int32.ofInt (← boundedInt? 32 i))
  | [("int64", i)] => return .int64 (Int64.ofInt (← boundedInt? 64 i))
  | [("float32", b)] => return .float32 (← hexFixed? 8 b).toUInt32
  | [("float64", b)] => return .float64 (← hexFixed? 16 b).toUInt64
  | [("text", s)] => return .text (← s.getStr?)
  | [("opt", v)] => return .opt (← valueFromJson? v)
  | [("vec", vs)] => return .vec (← (← vs.getArr?).toList.mapM valueFromJson?)
  | [("record", fs)] =>
    return .record (← (← fs.getArr?).toList.mapM fun f => do
      match (← f.getArr?).toList with
      | [id, v] => return (← fieldIdFromJson? id, ← valueFromJson? v)
      | _ => throw "expected a two-element array")
  | [("variant", f)] =>
    match (← f.getArr?).toList with
    | [id, v] => return .variant (← fieldIdFromJson? id) (← valueFromJson? v)
    | _ => throw "expected a two-element array"
  | [("principal", id)] => return .principal (← bytesFromHex? id)
  | [("service", id)] => return .service (← bytesFromHex? id)
  | [("func", f)] =>
    match (← f.getArr?).toList with
    | [id, m] => return .func (← bytesFromHex? id) (← m.getStr?)
    | _ => throw "expected a two-element array"
  | _ => throw s!"not a value: {j.compress}"

def expectFromJson? : Json → Except String (Option Value)
  | .str "reject" => return none
  | j => do
    expectKeys j ["value"]
    return some (← valueFromJson? (← j.getObjVal? "value"))

def expectValuesFromJson? : Json → Except String (Option (List Value))
  | .str "reject" => return none
  | j => do
    expectKeys j ["values"]
    return some (← (← (← j.getObjVal? "values").getArr?).toList.mapM valueFromJson?)

def TypeSequence.fromJson? (j : Json) : Except String TypeSequence := do
  expectKeys j ["table", "roots"]
  let entries ← (← (← j.getObjVal? "table").getArr?).mapM Composite.fromJson?
  return { table := { entries }, roots := ← slotsFromJson? (← j.getObjVal? "roots") }

def Fixture.fromJson? (j : Json) : Except String Fixture := do
  expectKeys j ["table", "root"]
  let entries ← (← (← j.getObjVal? "table").getArr?).mapM Composite.fromJson?
  return { table := { entries }, root := ← Slot.fromJson? (← j.getObjVal? "root") }

def InterfaceFixture.fromJson? (j : Json) : Except String InterfaceFixture := do
  expectKeys j ["table", "types", "service"]
  let entries ← (← (← j.getObjVal? "table").getArr?).mapM Composite.fromJson?
  let types ← (← (← j.getObjVal? "types").getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [n, s] => return (← n.getStr?, ← Slot.fromJson? s)
    | _ => throw "expected a two-element array"
  let service ← match ← j.getObjVal? "service" with
    | .null => pure none
    | sj => do
      expectKeys sj ["init", "type"]
      let init ← match ← sj.getObjVal? "init" with
        | .null => pure none
        | a => some <$> slotsFromJson? a
      pure (some (init, ← Slot.fromJson? (← sj.getObjVal? "type")))
  return { table := { entries }, types, service }

def expectInterfaceFromJson? : Json → Except String (Option InterfaceFixture)
  | .str "reject" => return none
  | j => do
    expectKeys j ["interface"]
    return some (← InterfaceFixture.fromJson? (← j.getObjVal? "interface"))

def Vector.fromJson? (j : Json) : Except String Vector := do
  let id ← (← j.getObjVal? "id").getStr?
  let assertion ← (do
    match ← (← j.getObjVal? "kind").getStr? with
    | "hash" =>
      expectKeys j ["id", "kind", "name", "expect"]
      return .hash (← (← j.getObjVal? "name").getStr?) (← fieldIdFromJson? (← j.getObjVal? "expect"))
    | "wellformed" =>
      expectKeys j ["id", "kind", "type", "expect"]
      return .wellFormed (← Fixture.fromJson? (← j.getObjVal? "type"))
        (← (← j.getObjVal? "expect").getBool?)
    | "subtype" =>
      expectKeys j ["id", "kind", "subtype", "supertype", "expect"]
      return .subtype (← Fixture.fromJson? (← j.getObjVal? "subtype"))
        (← Fixture.fromJson? (← j.getObjVal? "supertype")) (← (← j.getObjVal? "expect").getBool?)
    | "equivalent" =>
      expectKeys j ["id", "kind", "left", "right", "expect"]
      return .equivalent (← Fixture.fromJson? (← j.getObjVal? "left"))
        (← Fixture.fromJson? (← j.getObjVal? "right")) (← (← j.getObjVal? "expect").getBool?)
    | "coerce" =>
      expectKeys j ["id", "kind", "value", "from", "to", "expect"]
      return .coerce (← valueFromJson? (← j.getObjVal? "value"))
        (← Fixture.fromJson? (← j.getObjVal? "from")) (← Fixture.fromJson? (← j.getObjVal? "to"))
        (← expectFromJson? (← j.getObjVal? "expect"))
    | "decode" =>
      expectKeys j ["id", "kind", "bytes", "types", "expect"]
      let bs : ByteArray := ⟨(← bytesFromHex? (← j.getObjVal? "bytes")).toArray⟩
      let ts ← TypeSequence.fromJson? (← j.getObjVal? "types")
      let expect ← j.getObjVal? "expect"
      if expect == .str "costly" then return .decodeCostly bs ts
      return .decode bs ts (← expectValuesFromJson? expect)
    | "parse" =>
      expectKeys j ["id", "kind", "text", "types", "expect"]
      return .parse (← (← j.getObjVal? "text").getStr?)
        (← TypeSequence.fromJson? (← j.getObjVal? "types"))
        (← expectValuesFromJson? (← j.getObjVal? "expect"))
    | "infer" =>
      expectKeys j ["id", "kind", "text", "expect"]
      let expect ← j.getObjVal? "expect"
      let want ← if expect == .str "reject" then pure none else do
        expectKeys expect ["types", "values"]
        let ts ← TypeSequence.fromJson? (← expect.getObjVal? "types")
        let vs ← (← (← expect.getObjVal? "values").getArr?).toList.mapM valueFromJson?
        pure (some (ts, vs))
      return .infer (← (← j.getObjVal? "text").getStr?) want
    | "did" =>
      let files ← match j.getObjVal? "files" with
        | .error _ => do
          expectKeys j ["id", "kind", "text", "expect"]
          pure []
        | .ok fs => do
          expectKeys j ["id", "kind", "text", "files", "expect"]
          let files ← (← fs.getArr?).toList.mapM fun f => do
            match (← f.getArr?).toList with
            | [l, t] => return (← l.getStr?, ← t.getStr?)
            | _ => throw "expected a two-element array"
          if files.isEmpty then throw "`files` is omitted when there are none"
          pure files
      return .did (← (← j.getObjVal? "text").getStr?) files
        (← expectInterfaceFromJson? (← j.getObjVal? "expect"))
    | k => throw s!"unknown vector kind {repr k}" : Except String Assertion)
  return { id, assertion }

/-- Read a file's text. A vector that does not parse names itself in the error. -/
def parseFile (text : String) : Except String (List Vector) := do
  let j ← Json.parse text
  expectKeys j ["version", "vectors"]
  let version ← (← j.getObjVal? "version").getNat?
  unless version == formatVersion do
    throw s!"vector format version {version}; this reader understands {formatVersion}"
  (← (← j.getObjVal? "vectors").getArr?).toList.mapM fun v =>
    match Vector.fromJson? v with
    | .ok v => pure v
    | .error e => throw s!"{e} in vector {v.compress}"

/-! ## Evaluating -/

def relStr (b : Bool) : String := if b then "<:" else "!<:"

/-- Expected values, if any, are one of each type. -/
def oneOfEach (B : TypeTable) (roots : List Slot) : Option (List Value) → Bool
  | none => true
  | some vs => vs.length == roots.length && (vs.zip roots).all fun (v, u) => B.hasType v u

/-- Is slot `a` of `A` the same type as slot `b` of `B`? -/
def equivSlots (A B : TypeTable) (a b : Slot) : Bool :=
  match A.root? a, B.root? b with
  | some x, some y => decEquiv A B x y
  | _, _ => false

/-- Where an interface the model read differs from the expected one, up to equivalence:
`none` if they agree. -/
def interfaceDifference (got : Did.Interface) (W : TypeTable) (want : InterfaceFixture) :
    Option String :=
  let G := got.table
  let names (ts : List (String × Slot)) := ts.map (·.1)
  if !(names got.types).all (names want.types).contains ||
      !(names want.types).all (names got.types).contains then
    some s!"defines {names got.types}, want {names want.types}"
  else match want.types.find? fun (n, w) => !(got.types.lookup n).any (equivSlots G W · w) with
  | some (n, _) => some s!"{n} is not the expected type"
  | none =>
    match got.service, want.service with
    | none, none => none
    | some (gi, gs), some (wi, ws) =>
      let initsAgree := match gi, wi with
        | none, none => true
        | some gs, some ws => gs.length == ws.length && (gs.zip ws).all fun (g, w) => equivSlots G W g w
        | _, _ => false
      if !initsAgree then some "the initialization arguments are not the expected ones"
      else if !equivSlots G W gs ws then some "the service is not the expected type"
      else none
    | some _, none => some "declares a service, want none"
    | none, some _ => some "declares no service, want one"

/-- `none` if the model agrees with the assertion, otherwise what went wrong. -/
def Assertion.disagreement : Assertion → Option String
  | .hash name want =>
    let got := hashFieldName name
    if got == want then none else some s!"got {got}, want {want}"
  | .wellFormed t want =>
    let got := t.check?.isSome
    if got == want then none else some s!"got {got}, want {want}"
  | .subtype a b want =>
    match a.check?, b.check? with
    | some ⟨A, a⟩, some ⟨B, b⟩ =>
      let got := decSubtype A B a b
      if got == want then none else some s!"got {relStr got}, want {relStr want}"
    | _, _ => some "a type is malformed, so subtyping is not defined on it"
  | .equivalent a b want =>
    match a.check?, b.check? with
    | some ⟨A, a⟩, some ⟨B, b⟩ =>
      let got := decEquiv A B a b
      if got == want then none else some s!"got {got}, want {want}"
    | _, _ => some "a type is malformed, so equivalence is not defined on it"
  | .coerce v a b want =>
    match a.check?, b.check? with
    | some ⟨A, a⟩, some ⟨B, b⟩ =>
      if !A.hasType v a.1 then some "the value does not have the type it is coerced from"
      else if want.any (!B.hasType · b.1) then
        some "the expected value does not have the type it is coerced to"
      else
        let got := coerceResult A B v a.1 b.1
        if got == want then none
        else some s!"got {(expectToJson got).compress}, want {(expectToJson want).compress}"
    | _, _ => some "a type is malformed, so coercion is not defined on it"
  | .decode bs ts want =>
    match ts.check? with
    | some ⟨B, us⟩ =>
      let roots := us.map (·.1)
      if !oneOfEach B roots want then some "the expected values are not one of each type"
      else
        let got := deserialize bs B roots
        if got == want then none
        else some s!"got {(expectValuesToJson got).compress}, want {(expectValuesToJson want).compress}"
    | none => some "a type is malformed, so decoding at it is not defined"
  | .parse text ts want =>
    match ts.check? with
    | some ⟨B, us⟩ =>
      let roots := us.map (·.1)
      if !oneOfEach B roots want then some "the expected values are not one of each type"
      else
        let got := Text.readArguments text B roots
        if got == want then none
        else some s!"got {(expectValuesToJson got).compress}, want {(expectValuesToJson want).compress}"
    | none => some "a type is malformed, so reading text at it is not defined"
  | .infer text want =>
    match Text.readInferred text, want with
    | none, none => none
    | some _, none => some "accepted, want reject"
    | none, some _ => some "rejected, want types and values"
    | some (G, gs, gvs), some (ts, wvs) =>
      match ts.check? with
      | none => some "the expected types are malformed"
      | some ⟨W, ws⟩ =>
        let ws := ws.map (·.1)
        if !oneOfEach W ws (some wvs) then some "the expected values are not one of each type"
        else if gs.length != ws.length || !(gs.zip ws).all fun (g, w) => equivSlots G W g w then
          s!"inferred types other than the expected ones"
        else if gvs != wvs then
          some s!"got {(expectValuesToJson gvs).compress}, want {(expectValuesToJson wvs).compress}"
        else none
  | .did text files want =>
    let got := Did.readDescriptionIn files text
    match got, want with
    | none, none => none
    | some _, none => some "accepted, want reject"
    | none, some _ => some "rejected, want an interface"
    | some g, some w =>
      match w.table.check with
      | none => some "the expected interface's table is malformed"
      | some W => interfaceDifference g W w
  | .decodeCostly bs ts =>
    match ts.check? with
    | some ⟨B, us⟩ =>
      match deserializeWithin costlyLimit bs B (us.map (·.1)) with
      | none => none
      | some got => some s!"not costly: the model answers {(expectValuesToJson got).compress}"
    | none => some "a type is malformed, so decoding at it is not defined"

/-- A `decode` vector gets its answer within `costlyLimit` too: the limit only tells
costly messages apart, and none of these is one. `none` if it does. -/
def Assertion.withinDisagreement : Assertion → Option String
  | .decode bs ts want =>
    ts.check?.bind fun ⟨B, us⟩ =>
      match deserializeWithin costlyLimit bs B (us.map (·.1)) with
      | some got => if got == want then none
        else some s!"within the limit, got {(expectValuesToJson got).compress}"
      | none => some "the model runs out within its limit"
  | _ => none

/-! ## Valid on its own

`Did.checkDescriptionIn` checks that each import is valid on its own without reading it
again, and is claimed to give the answer of `Did.checkDescriptionInByReading`, which reads
each again as Section 5.3 has it (`checkDescriptionIn_eq`, `Candid/Did/Check.lean`). The
claim is checked here rather than proved: the same acceptance, and interfaces that agree,
up to equivalence. -/

/-- Where the two readings of a `did` vector's description differ. -/
def Assertion.onItsOwnDisagreement : Assertion → Option String
  | .did text files _ =>
    match Did.readDescriptionIn files text, (Did.checkDescriptionInByReading files text).toOption with
    | none, none => none
    | some _, none => some "accepted, but rejected when each import is read again on its own"
    | none, some _ => some "rejected, but accepted when each import is read again on its own"
    | some g, some w =>
      (interfaceDifference g w.table { table := w.table.raw, types := w.types, service := w.service }).map
        (s!"reading each import again on its own gives another interface: {·}")
  | _ => none

/-! ## Completeness of inference

What inference chooses, elaboration accepts (`lean/Spec/TextValues.md`, Section 6.4):
if every argument infers a type, is well-annotated, and has only UTF-8 text literals
outside its annotations, the text reads at the types inferred. The claim is checked here,
on the text of every `parse` and `infer` vector, rather than proved. -/

mutual

/-- Every text literal outside an annotation is UTF-8. One inside an annotation is
elaborated at the annotation's type, which well-annotatedness covers. -/
def textIsUTF8 : Text.Expression → Bool
  | .text bs => (String.fromUTF8? ⟨bs.toArray⟩).isSome
  | .opt e | .variant _ e => textIsUTF8 e
  | .vec es => textIsUTF8List es
  | .record fs => textIsUTF8Fields fs
  | _ => true

def textIsUTF8List : List Text.Expression → Bool
  | [] => true
  | e :: es => textIsUTF8 e && textIsUTF8List es

def textIsUTF8Fields : List (FieldId × Text.Expression) → Bool
  | [] => true
  | (_, e) :: fs => textIsUTF8 e && textIsUTF8Fields fs

end

/-- Where inference chooses types its own text is rejected at. -/
def completenessDisagreement (text : String) : Option String :=
  match Text.parseArguments text with
  | .error _ => none
  | .ok es =>
    match es.mapM Text.infer with
    | none => none
    | some _ =>
      if es.all Text.wellAnnotated && es.all textIsUTF8 && (Text.readInferred text).isNone then
        some "inference chose types at which the text is rejected"
      else none

def Assertion.completenessDisagreement : Assertion → Option String
  | .parse text _ _ | .infer text _ => Oracle.completenessDisagreement text
  | _ => none

/-! ## One pass

`decodeAt` (`Candid/DecodeAt.lean`) reads a message at the receiver's types in one pass,
and is claimed to give exactly the answer of `decode` followed by `coerceArguments`:
the same values, the same failure, the same error at the same byte. The claim,
`decodeAt_eq`, is checked here rather than proved. -/

/-- `decode` then `coerceArguments`: what `decodeAt` must equal. -/
def decodeThenCoerce (bs : ByteArray) (B : TypeTable) (us : List Slot) (limit : Option Nat) :
    Except DecodeError (Outcome (List Value)) := do
  let m ← decode bs limit
  pure (coerceArguments m.table B m.values m.types us).run

def sameAnswer : Except DecodeError (Outcome (List Value)) →
    Except DecodeError (Outcome (List Value)) → Bool
  | .error e, .error f => e == f
  | .ok (.ok a), .ok (.ok b) => a == b
  | .ok (.error a), .ok (.error b) => a == b
  | _, _ => false

def describeAnswer : Except DecodeError (Outcome (List Value)) → String
  | .error e => s!"error at byte {e.position}: {e.message}"
  | .ok (.ok (some vs)) => (expectValuesToJson (some vs)).compress
  | .ok (.ok none) => "failure"
  | .ok (.error _) => "undefined"

/-- Where `decodeAt` and `decodeThenCoerce` differ, at any of these limits. -/
def onePassDisagreement (bs : ByteArray) (B : TypeTable) (us : List Slot)
    (limits : List (Option Nat)) : Option String :=
  limits.findSome? fun limit =>
    let got := decodeAt bs B us limit
    let want := decodeThenCoerce bs B us limit
    if sameAnswer got want then none
    else some s!"decodeAt (limit {limit}) gives {describeAnswer got}, decode then coerce {describeAnswer want}"

/-- `decodeAt_eq` on the bytes of a vector: every `decode` vector, within the oracle's
limit and without one; every `costly` one within the limit; and every `coerce` vector as
encode-then-decode, which must also give the vector's answer. -/
def Assertion.decodeAtDisagreement : Assertion → Option String
  | .decode bs ts _ => ts.check?.bind fun ⟨B, us⟩ =>
    onePassDisagreement bs B (us.map (·.1)) [none, some costlyLimit]
  | .decodeCostly bs ts => ts.check?.bind fun ⟨B, us⟩ =>
    onePassDisagreement bs B (us.map (·.1)) [some costlyLimit]
  | .coerce v a b want => match a.check?, b.check? with
    | some ⟨A, a⟩, some ⟨B, b⟩ => match encode A [a.1] [v] with
      | none => some "the value does not encode at the type it is coerced from"
      | some bs => (onePassDisagreement bs B [b.1] [none]).orElse fun _ =>
        let got := match decodeAt bs B [b.1] with
          | .ok (.ok (some [w])) => some w
          | _ => none
        if got == want then none
        else some s!"encoded and decoded in one pass, got {(expectToJson got).compress}"
    | _, _ => none
  | _ => none

end Oracle
