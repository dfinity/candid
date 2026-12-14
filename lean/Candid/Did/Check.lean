/-
What a description means (`lean/Spec/Did.md`, Section 6): an interface.

**The table.** Every definition whose right-hand side is a composite type, such as
`type list = opt record { head : nat; tail : list }`, owns one entry of the table,
reserved before anything is flattened, so that a name can refer to its entry before the
entry is written: that is how recursion becomes a cycle in the table. A definition that
is a primitive, or another name, owns nothing; its name denotes whatever the chain of
names reaches (`resolveName`).

Each owned entry is then filled by flattening the definition's right-hand side. Flattening
pushes the outermost composite last, so it is popped off the end and moved into the
reserved entry; nothing can refer to it at the end, since a part is pushed before the
whole that contains it.

**Productivity** (Section 6.1) is a chain of names that never reaches anything else. With
*n* definitions, a chain that is still a name after *n* steps has repeated one, so
`resolveName` takes *n* as its fuel and running out is the rejection, not a bound.

**Well-formedness** (Section 6.3) is the table's: `RawTypeTable.check` rejects a method
that is not a function and a `oneway` function with results, in every entry, whether a
root refers to it or not. Every definition is in the table, so every definition is
checked.
**Valid on its own** (Section 5.3): each import that declares a service must not be
rejected when read as the description being read. `checkDescriptionInByReading` does
that as written, and `checkDescriptionIn` does not read any import again. Once the
expansion of `src` is accepted, everything an import's own reading would check has been
checked, except its own service declaration, which the expansion discards:

- its expansion's definitions are among those of `src`'s, with the same names, which
  denote the same types: a chain of names in it stays in it, since each description is
  self-contained, and no name is defined twice in `src`'s, so `lookup` finds the same
  definition. They are self-contained, productive, and well-formed there, so here too;
- every `import service` in the graph, and the methods each description provides, are
  checked by `expandLoaded` for every description it loads, not only `src`: so each
  service declaration of an import resolves to a service type, and the methods each
  merges have distinct names;
- what is left is the import's own declaration, as its reading would flatten it: its
  initialization arguments, and its service, or, if it merges methods by
  `import service`, the methods of the declarations it merges. Each of those is itself
  the declaration of an import, or its methods are, and the methods' types are the same
  type expressions in either reading.

So `checkDescriptionWith` flattens each import's own service declaration beside the
types of `src`'s expansion and checks the table, once.

The claim, stated here and checked by `lake exe oracle` over every `did` vector
(`Oracle/Vector.lean`, `onItsOwnDisagreement`), not yet proved:

    theorem checkDescriptionIn_eq (files : Files) (src : String) :
        (checkDescriptionIn files src).toOption =
          (checkDescriptionInByReading files src).toOption

The same answer, not the same error: a rejection's message may differ.
-/

import Candid.Did.Import
import Candid.Text.Flatten

namespace Candid.Did

open Candid.Text

/-- The meaning of a description (Section 6.4), as slots in one table. -/
structure Interface where
  table : TypeTable
  /-- Each defined name, in the order defined, and the type it denotes. -/
  types : List (String × Slot)
  /-- The service declaration: none, a service, or a constructor with its
  initialization arguments. -/
  service : Option (Option (List Slot) × Slot)

def ownsEntry : TypeExpression → Bool
  | .name _ | .primitive _ => false
  | _ => true

/-- The slot a defined name denotes. `owned` gives the reserved entry of each name whose
definition is composite. -/
def resolveName (defs : List (String × TypeExpression)) (owned : String → Option Slot) :
    Nat → String → Except String Slot
  | 0, x => throw s!"type name {x} is not productive"
  | n + 1, x =>
    match defs.lookup x with
    | none => throw s!"unbound type name {x}"
    | some (.name y) => resolveName defs owned n y
    | some (.primitive p) => return .primitive p
    | some _ => match owned x with
      | some s => return s
      | none => throw s!"unreachable: {x} owns no entry"

/-- Flatten each composite definition into the entry reserved for it. -/
def fillEntries (env : String → Option Slot) : List (Nat × TypeExpression) → FlatM Unit
  | [] => return
  | (k, t) :: rest => do
    let _ ← flatten env t
    let entries ← get
    match entries.back? with
    | some c => set (entries.pop.setIfInBounds k c)
    | none => throw "unreachable: flattening a composite pushed nothing"
    fillEntries env rest

/-- The meaning of a description without imports, with the service declarations in
`also` checked to be well-formed in its environment too: those of the descriptions it was
expanded from, each of which must be valid on its own (Section 5.3; see
`checkDescriptionIn`). Their entries are flattened after the description's own, which
never refer to them, so the description's own are a table by themselves: that table is
the interface's, and the whole is checked after it. -/
def checkDescriptionWith (d : Description) (also : List ServiceDeclaration) :
    Except String Interface := do
  let names := d.definitions.map (·.1)
  unless noDups names do throw "a type name is defined twice"
  if let some x := names.find? (primitiveOfName? · |>.isSome) then
    throw s!"{x} is the name of a primitive type"
  let owners := (d.definitions.filter (ownsEntry ·.2))
  let owned (x : String) : Option Slot :=
    (owners.findIdx? (·.1 == x)).map .ref
  let slots ← names.mapM (resolveName d.definitions owned d.definitions.length)
  let types := names.zip slots
  let env (x : String) := types.lookup x
  let build : FlatM (Option (Option (List Slot) × Slot) × Nat) := do
    set (Array.replicate owners.length (Composite.record []))
    fillEntries env ((List.range owners.length).zip (owners.map (·.2)))
    let service ← d.service.mapM fun s => do
      let init ← s.init.mapM (flattenList env)
      return (init, ← flatten env s.service)
    let own := (← get).size
    for s in also do
      let _ ← s.init.mapM (flattenList env)
      let _ ← flatten env s.service
    return (service, own)
  let (result, entries) := build.run.run #[]
  let (service, own) ← result
  let some table := ({ entries := entries.extract 0 own } : RawTypeTable).check
    | throw "a type is not well-formed: a method that is not a function, or a oneway function with results"
  if let some (_, s) := service then
    match s with
    | .ref r => match table.lookup? r with
      | some (.service _) => pure ()
      | _ => throw "the service declaration is not a service type"
    | .primitive _ => throw "the service declaration is not a service type"
  if own < entries.size && ({ entries } : RawTypeTable).check.isNone then
    throw "an imported description is not valid on its own: its service declaration is not well-formed"
  return { table, types, service }

def checkDescription (d : Description) : Except String Interface := checkDescriptionWith d []

/-- The interface of the description `src`, read at `rootLocation` with the environment
`files` to read its imports from, or why it is rejected, by the rule of Section 5.3 as
written: each of its imports, direct or indirect, is read again on its own, as the
description being read, and must not be rejected, though the expansion discards its
service declaration.

The descriptions are loaded and parsed once. An import is read again only if it has a
service declaration: one without is valid on its own once the expansion of `src` is.

This is the reference for `checkDescriptionIn`, which gives the same answer in less time
(`checkDescriptionIn_eq`, in the header). Reading each import again costs time quartic in
the descriptions of a dense graph. -/
def checkDescriptionInByReading (files : Files) (src : String) : Except String Interface := do
  let all ← loadAll ((rootLocation, src) :: files) rootLocation
  let i ← expandLoaded all rootLocation >>= checkDescription
  for l in all do
    if l.location != rootLocation && l.description.service.isSome then
      match expandLoaded (within all l.location) l.location >>= checkDescription with
      | .ok _ => pure ()
      | .error e => throw s!"{l.location} is not valid on its own: {e}"
  return i

/-- The interface of the description `src`, read at `rootLocation` with the environment
`files` to read its imports from, or why it is rejected.

Each of its imports, direct or indirect, must be valid on its own (Section 5.3). Once the
expansion of `src` is accepted, only an import's own service declaration can make it
invalid on its own, so each is checked, beside the expansion's types, by
`checkDescriptionWith`, rather than read again (see the header). -/
def checkDescriptionIn (files : Files) (src : String) : Except String Interface := do
  let all ← loadAll ((rootLocation, src) :: files) rootLocation
  let also := (all.filter (·.location != rootLocation)).filterMap (·.description.service)
  expandLoaded all rootLocation >>= (checkDescriptionWith · also)

/-- As `checkDescriptionIn`, `none` when the description is rejected. -/
def readDescriptionIn (files : Files) (src : String) : Option Interface :=
  (checkDescriptionIn files src).toOption

/-- A description with nothing to import from. -/
def readDescription (src : String) : Option Interface := readDescriptionIn [] src

end Candid.Did
