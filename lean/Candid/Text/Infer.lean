/-
Inference: the types of text read without any (`lean/Spec/TextValues.md`, Section 6).

`infer e` is the rule `e ⇒ t`: `some t`, or `none` when a join is undefined. It recurses
on the expression. A vector's element type is the join of its elements' types, taken from
the left, starting from `empty`.

**Written types.** An annotation infers the type it was written with, marked as written
(`Inferred.written`). A written type is rigid: the expression inside an annotation is
elaborated at the annotation's type, which only an equivalent type accepts (Section 5.1).
So a written type `s` joins only with a type that fits it (`fits`): one whose every
expression elaborates at `s`, such as `vec empty` at `vec nat`, or a written type
equivalent to `s`. The join is `s`, still written.

**One way to read a value.** Inference gives types, never values. `readInferred` flattens
the inferred types into one table and elaborates the text at them with
`elaborateArguments`, as at any types.

Completeness (Section 6.4) is stated here and checked by the oracle's vectors, not yet
proved: if `infer e = some t`, `e` is well-annotated and its text literals are UTF-8,
then `elaborate T e s` is `some _`, where `T` and `s` are `t` flattened. Its two lemmas
are that an expression elaborates at its own inferred type, and that if it elaborates at
`t` and `join t t' = some u`, it elaborates at `u`.
-/

import Candid.Text.Elaborate

namespace Candid.Text

/-- An inferred type (Section 6.1). The constructors but `written` are types that
inference chose; `service` is `service {}`, `func` is `func () → ()`, and `blob` is
`vec nat8`, kept apart since a blob elaborates at `vec nat8` alone. -/
inductive Inferred where
  | primitive (p : Primitive)
  | opt (t : Inferred)
  | vec (t : Inferred)
  /-- Field ids distinct. -/
  | record (fs : List (FieldId × Inferred))
  /-- Field ids distinct. -/
  | variant (fs : List (FieldId × Inferred))
  | service
  | func
  | blob
  /-- An annotation's type, as written. -/
  | written (t : TypeExpression)
  deriving Repr, Inhabited

mutual

/-- The type, with the marks erased. -/
def Inferred.erase : Inferred → TypeExpression
  | .primitive p => .primitive p
  | .opt t => .opt t.erase
  | .vec t => .vec t.erase
  | .record fs => .record (eraseFields fs)
  | .variant fs => .variant (eraseFields fs)
  | .service => .service []
  | .func => .func [] [] []
  | .blob => .vec (.primitive .nat8)
  | .written t => t

def eraseFields : List (FieldId × Inferred) → List (FieldId × TypeExpression)
  | [] => []
  | (id, t) :: fs => (id, t.erase) :: eraseFields fs

end

/-- `s ≡ t`, for two types with no names (Section 6.3). A malformed type is equivalent to
nothing. -/
def equivalentExpressions (s t : TypeExpression) : Bool :=
  match s.toTable?, t.toTable? with
  | some ⟨S, a⟩, some ⟨T, b⟩ => decEquiv S T a b
  | _, _ => false

/-- Whether the type accepts `null`: `null`, an option, or a written `null`, `reserved` or
option. -/
def Inferred.acceptsNull : Inferred → Bool
  | .primitive .null | .opt _ => true
  | .written (.primitive .null) | .written (.primitive .reserved) | .written (.opt _) => true
  | _ => false

/-- The type of field `id` of a type expression's fields. -/
def expressionAt (fs : List (FieldId × TypeExpression)) (id : FieldId) : Option TypeExpression :=
  (fs.find? (·.1 == id)).map (·.2)

/-- Whether a type with no names accepts `null`: `null`, `reserved` or an option. -/
def TypeExpression.acceptsNull : TypeExpression → Bool
  | .primitive .null | .primitive .reserved | .opt _ => true
  | _ => false

mutual

/-- `t` fits `s` (Section 6.3): every expression that infers `t` elaborates at `s`, if it
is well-annotated and its text is UTF-8. -/
def fits : Inferred → TypeExpression → Bool
  | .primitive .empty, _ => true
  | .written s', s => equivalentExpressions s' s
  | _, .primitive .reserved => true
  | .primitive .null, .primitive .null | .primitive .null, .opt _ => true
  | .primitive p, .primitive q => p == q
  | .opt t, .opt s => fits t s
  | .vec t, .vec s => fits t s
  | .record fs, .record gs =>
    fitsFields fs gs && gs.all fun (id, s) => (fs.any (·.1 == id)) || s.acceptsNull
  | .variant fs, .variant gs => fitsAlternatives fs gs
  | .service, .service _ => true
  | .func, .func .. => true
  | .blob, .vec (.primitive .nat8) => true
  | _, _ => false

/-- Each field of `fs` that `gs` has fits its type there; the others are ignored. -/
def fitsFields : List (FieldId × Inferred) → List (FieldId × TypeExpression) → Bool
  | [], _ => true
  | (id, t) :: fs, gs =>
    (match expressionAt gs id with
      | some s => fits t s
      | none => true) && fitsFields fs gs

/-- Each alternative of `fs` is one of `gs`, and fits its type there. -/
def fitsAlternatives : List (FieldId × Inferred) → List (FieldId × TypeExpression) → Bool
  | [], _ => true
  | (id, t) :: fs, gs =>
    (match expressionAt gs id with
      | some s => fits t s
      | none => false) && fitsAlternatives fs gs

end

/-- The ids of a list of fields. -/
def fieldIds (fs : List (FieldId × Inferred)) : List FieldId := fs.map (·.1)

/-- The type of field `id`. -/
def inferredAt (fs : List (FieldId × Inferred)) (id : FieldId) : Option Inferred :=
  (fs.find? (·.1 == id)).map (·.2)

/-- The fields of `gs` whose ids are not among `ids`, each of which must accept `null`. -/
def onlyIn (gs : List (FieldId × Inferred)) (ids : List FieldId) :
    Option (List (FieldId × Inferred)) :=
  let rest := gs.filter fun (id, _) => !ids.contains id
  if rest.all (·.2.acceptsNull) then some rest else none

mutual

/-- `t ⊔ t'` (Section 6.3): the first rule that applies, or `none` if none does. -/
def join : Inferred → Inferred → Option Inferred
  | .primitive .empty, t => some t
  | t, .primitive .empty => some t
  | .written s, t => if fits t s then some (.written s) else none
  | t, .written s => if fits t s then some (.written s) else none
  | .primitive .null, .opt t => some (.opt t)
  | .opt t, .primitive .null => some (.opt t)
  | .opt t, .opt t' => (join t t').map .opt
  | .vec t, .vec t' => (join t t').map .vec
  | .vec t, .blob | .blob, .vec t => if fits t (.primitive .nat8) then some .blob else none
  | .record fs, .record gs => do
    let shared ← joinFields fs gs true
    let rest ← onlyIn gs (fieldIds fs)
    return .record (shared ++ rest)
  | .variant fs, .variant gs => do
    let shared ← joinFields fs gs false
    return .variant (shared ++ gs.filter fun (id, _) => !(fieldIds fs).contains id)
  | .primitive p, .primitive q => if p == q then some (.primitive p) else none
  | .service, .service => some .service
  | .func, .func => some .func
  | .blob, .blob => some .blob
  | _, _ => none

/-- The fields of `fs`, each joined with the field of `gs` with its id. A field `gs` does
not have is kept: in a record (`record` is true) only if its type accepts `null`. -/
def joinFields : List (FieldId × Inferred) → List (FieldId × Inferred) → Bool →
    Option (List (FieldId × Inferred))
  | [], _, _ => some []
  | (id, t) :: fs, gs, record => do
    let u ← match inferredAt gs id with
      | some t' => join t t'
      | none => if !record || t.acceptsNull then some t else none
    return (id, u) :: (← joinFields fs gs record)

end

/-- The join of a list of types, from the left, starting at `start`. -/
def joinAll (start : Inferred) : List Inferred → Option Inferred
  | [] => some start
  | t :: ts => do joinAll (← join start t) ts

mutual

/-- `e ⇒ t` (Section 6.2). -/
def infer : Expression → Option Inferred
  | .int _ => some (.primitive .int)
  | .float .. => some (.primitive .float64)
  | .text _ => some (.primitive .text)
  | .bool _ => some (.primitive .bool)
  | .null => some (.primitive .null)
  | .opt e => (infer e).map .opt
  | .vec es => do return .vec (← joinAll (.primitive .empty) (← inferList es))
  | .blob _ => some .blob
  | .record fs => (inferFields fs).map .record
  | .variant id e => (infer e).map fun t => .variant [(id, t)]
  | .principal _ => some (.primitive .principal)
  | .service _ => some .service
  | .func _ _ => some .func
  | .annotated _ t => some (.written t)

def inferList : List Expression → Option (List Inferred)
  | [] => some []
  | e :: es => return (← infer e) :: (← inferList es)

def inferFields : List (FieldId × Expression) → Option (List (FieldId × Inferred))
  | [] => some []
  | (id, e) :: fs => return (id, ← infer e) :: (← inferFields fs)

end

/-- Types with no names, flattened into one table, and their slots. `none` if one is
malformed or names a type. -/
def tableOf (ts : List TypeExpression) : Option (TypeTable × List Slot) :=
  match (flattenList (fun _ => none) ts).run.run #[] with
  | (.ok slots, entries) => do
    let T ← ({ entries } : RawTypeTable).check
    return ⟨T, slots⟩
  | (.error _, _) => none

/-- Text read without types (Section 6): the inferred types, in one table, and the values
that elaboration at them gives; `none` when it is rejected. -/
def readInferred (src : String) : Option (TypeTable × List Slot × List Value) :=
  match parseArguments src with
  | .ok es => do
    let ts ← es.mapM infer
    let ⟨T, slots⟩ ← tableOf (ts.map (·.erase))
    let vs ← elaborateArguments T es slots
    return ⟨T, slots, vs⟩
  | .error _ => none

end Candid.Text
