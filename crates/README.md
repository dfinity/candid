# `crates/` — redesigned Rust implementation

**Status: `candid_types`, `candid_binary`, `candid_value`, the `candid` facade and `candid_syntax` started.** In a workspace of their own
([Cargo.toml](Cargo.toml)):

- `candid_types`: the type language of [lean/Candid/Types.lean](../lean/Candid/Types.lean)
  and [Hash.lean](../lean/Candid/Hash.lean), the equivalence of
  [Equiv.lean](../lean/Candid/Equiv.lean), and the subtyping of
  [Subtype.lean](../lean/Candid/Subtype.lean);
- `candid_binary`: messages, from [Wire.lean](../lean/Candid/Wire.lean) and
  [DecodeAt.lean](../lean/Candid/DecodeAt.lean): written, and read at the receiver's
  types, which is coercion;
- `candid_value`: the dynamic value of [Value.lean](../lean/Candid/Value.lean), which
  `candid_binary` writes and reads;
- `candid`: the facade. `CandidType` and the `TypeBuilder` it adds types to, for
  Rust's own types and through `#[derive(CandidType)]`; and argument lists, written and
  read;
- `candid_syntax`: text, from [Text/](../lean/Candid/Text/) and
  [Did/](../lean/Candid/Did/): `.did` descriptions, with imports, read into an interface;
  and, with its `value` feature, values as text read at the receiver's types;
- `conformance_tests`: not a library, but the one test that reads
  [conformance/vectors/](../conformance/vectors/) and asks each crate what it can answer:
  the `hash`, `wellformed`, `equivalent` and `subtype` vectors, every table the other vectors promise
  is well formed, every `decode` vector's message read at its types, every `coerce`
  vector written at `from` and read at `to` -- alone and in context -- and every value in
  a vector written at its type, giving back the vector's bytes where nothing was coerced;
  and every `did` vector's description, and every `parse` vector's text, read.

Nothing here is published to crates.io. See [REWRITE.md](../REWRITE.md) for why this
exists.

```
cargo test --manifest-path crates/Cargo.toml
```

Eventually replaces [rust/](../rust/). That is a long horizon — `rust/` is not
deleted until `candid` v1 is published *and* icp-cli and ic-cdk have migrated, and
0.10.x maintenance continues in parallel throughout.

> **Working in this directory?** Read [CLAUDE.md](CLAUDE.md) first. It lists the
> specific patterns from `rust/` that must not be reproduced here.

## Layering

`candid`, `candid_parser` and `candid_derive` are already ours, so v1 is a new
major version of those crates rather than a new set of names. Only the layer
crates below are new, and they use `_` to match the existing family.

```
ic_principal                    (existing crate; unchanged, already correctly split)
   ↑
candid_types      Types.md, Sections 3 and 5. Slot, Composite, RawTypeTable, TypeTable,
   ↑              Root, TypeRef, FieldId, field-id hash, subtyping.
   │              no_std. No serde, no binary, no global state.
candid_binary     Binary.md. Encoding, and decoding at the receiver's types -- which
   ↑              is coercion (Types.md, Section 6). Values go in and out through
   │              traits, so no derive and no value type is needed. Cost metering.
   ├───────────────────────────┐
candid_value                candid (facade) + derive macro
   Types.md, Section 4:     CandidType trait, native decode trait (no serde),
   the dynamic value        argument lists
                               ↑
candid_syntax     Did.md + TextValues.md. One lexer; .did parsing, imports and type
                  checking; value text and printing; spans, diagnostics.
   ↑
candid_bindgen    IR, name mangling, type-selector config, template helpers.

out of tree:      candid_bindgen_{rust,js,ts,motoko}
```

### Why these seams

- **`candid_types` has no global state.** The current implementation keeps four
  `thread_local! RefCell` maps
  ([rust/candid/src/types/internal.rs:692](../rust/candid/src/types/internal.rs#L692)),
  which makes `CandidType::ty()` impure and makes generated `.did` type names
  depend on the order types were first derived. Here, types are built into an
  explicit `TypeTable` passed by the caller, with recursion handled by arena indices.
- **Each crate implements one spec document**, named for it. [lean/Spec/](../lean/Spec/)
  has a core, Types.md, and three ways of writing it down; so there is `candid_types`
  for the core and a crate for each way: `candid_binary`, and `candid_syntax` for the two
  textual ones, which share a lexer.
- **Subtyping is in `candid_types`.** It is a relation on types and needs nothing
  else; Lean keeps it beside the types too. The Lean-mirrored surface is the
  `subtype` module, which reads as a transcription of `lean/Candid/Subtype.lean`.
- **Coercion is decoding at the receiver's types, and lives only in `candid_binary`.**
  Lean decodes a message and then coerces the values. In Rust that would make every
  typed decode build a dynamic value first, so typed decoding would need coercion of
  its own, and two implementations of one behaviour is [CLAUDE.md](CLAUDE.md)
  anti-pattern 6. So the decoder walks the sender's type and the receiver's together
  over the bytes, for a receiver -- the dynamic value, or a derived Rust type -- that
  says what it builds. The speculative `opt` rule is speculative about the *coercion*,
  not the bytes: when the value under an `opt` does not coerce, the decoder skips
  forward to the value's end, validating it, and yields `null`. It never rewinds
  ([Values](#values)). There is no value-to-value
  coercion: the `coerce` vectors run as encode-then-decode, and so can a tool that
  wants to convert a value.
- **`candid_binary` must be usable with zero derive and zero serde.** Anyone writing
  a fuzzer, an interceptor, a `didc`-like tool, or a non-Rust FFI binding needs
  only this crate. It is also the only crate that touches untrusted bytes, which
  makes it the right place to concentrate Kani and fuzzing.
- **The `candid` facade re-exports and little else.** Downstream users depend on
  one crate; the layer crates are for tool authors. That is how the split stays
  fine-grained without forcing ten dependencies into every canister's
  `Cargo.toml`.

## Values

The plan for the value half of `candid_binary`, and for `candid_value`. Built: writing
values, `candid_value`, Lean's `decodeAt`, and reading values at the receiver's types --
steps 1 to 3 of the [order of work](#order-of-work).

### Two traits, one engine

`candid_binary` defines how a value goes in and out, and nothing else does:

```rust
pub trait Encode {
    fn encode(&self, writer: ValueWriter<'_>) -> Result<(), EncodeError>;
}

pub trait Decode<'a>: Sized {
    /// `Ok(None)`: the value does not coerce to `Self` -- the spec's *failure*, which
    /// an enclosing `opt` turns into `null`. `Err`: the message is rejected.
    fn try_decode(reader: ValueReader<'_, 'a>) -> Result<Option<Self>, DecodeError>;
}
```

`candid_value::Value` implements both, and so will derived types. `'a` is the message's
lifetime, so a receiver can borrow text and blobs from it instead of copying: a
`View<'b> { text: &'b str }` implements `Decode<'a>` for every `'a: 'b`.

So the facade's `CandidType` is `Encode` plus `intern_type`, and does not require `Decode`: a
bound such as `for<'a> Decode<'a>` would shut out every borrowing type, even where it
is only encoded. A decoding call site asks for `Decode<'a>` at the message's lifetime,
or for `DecodeOwned` -- `for<'a> Decode<'a>`, as serde's `DeserializeOwned` -- when
the value must outlive the message, which a blanket impl provides. The derive implements
`CandidType`, `Encode` and `Decode`.

**The receiver drives; the decoder decides.** A reader is one value of the message,
paired with the receiver's type for it: a sender's slot and position, and a `Root` in
the receiver's table. The receiver says what shape it is building -- `reader.nat()`,
`reader.record()`, `reader.opt(|inner| ...)` -- and the decoder applies the coercion rule
for that pair of types (`lean/Spec/Types.md`, Section 6): `nat` read as `int`, fields
the receiver lacks skipped, fields the sender lacks filled with `null` if their type
accepts it, the `opt` rules, references checked by `is_subtype`. A receiver never sees a
sender's type, so every coercion rule is written once, in the decoder. A dynamic value,
which has no shape of its own, asks `reader.expected()` and follows the receiver's
type. Calling a method that does not match `expected()` is a bug in the receiver, and
returns an error rather than a wrong value.

**No rewinding.** `lean/Spec/Binary.md`, Section 7, requires every value to be read and checked,
including the ones coercion drops: a failure inside an `opt` yields `null`, but a
malformed byte after it still rejects the message. So when a receiver gives up on a
value (`Ok(None)`), the decoder does not go back to the value's start. It skips from
where it is to the value's end, validating as it goes. Every byte is read once, where
rewind-and-skip would read the bytes of nested `opt`s once per level.

**The decoder is an explicit stack.** It keeps a frame per open record, vector and
variant of the sender's: its type and how far through it is. That is what lets it skip
to a value's end after the receiver has left mid-record, and what makes skipping --
arguments past the receiver's, fields it does not have -- iterative rather than
recursive. Recursion is left only in receivers, which follow the nesting of the values
they build; `Limits::depth` bounds it. The stack also gives the check of Binary.md,
Section 6.6, for free: a record entered at the position where an enclosing frame entered the same
entry.

**A message is an argument sequence.** `Decoder::argument(expected)` gives the reader
for the next argument; past the sender's last, it is a reader of an absent value, which
is `null` if `expected` accepts it and a failure otherwise (`lean/Spec/Types.md`,
Section 6.8).
`Decoder::finish` skips the arguments the receiver did not ask for and rejects bytes
after the last value.

**Results.** Three outcomes, as Section 6.1 of Types.md has them: a value is `Ok(Some(_))`, failure
is `Ok(None)`, and undefined -- reading a value that does not accept `null` at an
infinite option -- is an `Err`, like a malformed message and a resource limit. It is
the answer only once the rest of the message is read, as `decodeAt` has it: an error in
the bytes after it, or a limit they run into, comes first. A
failure an `opt` does not absorb rejects the message too; `Decoder::argument`'s caller
gets it as `Ok(None)` and the facade turns it into an error naming the argument.
The first `Err` decides the message, even when a receiver drops it, or returns one of its
own from elsewhere: the decoder returns it from every later call, `finish` among them,
and hands out no more readers.

**Fast paths are specialisations.** `vec nat8` read into a `&[u8]` or `Vec<u8>`, a
`vec` of another fixed-width number read into a `Vec` of it, and text read into a
`&str`, take the bytes in one step. They are the general path with
the loop unrolled, covered by the same vectors (CLAUDE.md, anti-pattern 6): the same
values counted, the same depth checked, and the same error at the same byte.

**References.** A `func` or `service` value coerces only if its type is a subtype of the
expected one. The decoder caches each answer by the pair of table entries, so a vector
of a million references costs one subtype check.

As built: the parts of an `opt`, a `vec`, a record and a variant are handed to the
receiver through closures -- `reader.opt(|inner| ...)`, `reader.record(|fields| ...)`,
`fields.field(id, |value| ...)` -- and each method reads its value to the end before it
returns, whatever the closure did. So the readers are the frames of the explicit stack,
as the writers are, and each knows how far through its value it is: when a receiver
gives up, the method skips the rest of its own value, and a reader the receiver drops
unread is skipped by the one that handed it out. Skipping is a loop over a stack of its
own, which counts and rejects as `decodeValue` does. Once a part fails, nothing more of
the value is read at the receiver's types, as in `decodeAt`; a record field the receiver
does not ask for is still read at its type, so the receiver's type decides the record,
not which fields the receiver keeps. The subtype cache lives for one argument, since the
next may be at another receiver's table. `nat` and `int` come out as `Natural` and
`Integer`, which read the number out as bytes or a fixed-size integer.

### Writing

`Encoder::argument()` gives a `ValueWriter` for the next argument type, and `finish`
fails until every argument has one. A writer checks each value against its type as it
writes it -- `writer.nat(n)` at a `text` is an `EncodeError` -- since a message whose
values do not have its types is not a message. Records are written through
`writer.record()`, whose fields come in the table's order, ascending id: the order a
`TypeTable` keeps them in, and the order a derive can sort its fields into at compile
time. A variant is written by its id; the writer finds the index. Numbers are written in
their shortest form.

As built: `writer.null()` is the one `null` of `candid_value`, written as its type says
-- nothing at `null` and `reserved`, `00` at an `opt`, `00 00` at a future type -- and
`writer.opt()` is the present one. `nat` and `int` are given as their bytes
(`writer.nat(&n.to_le_bytes())`), so `candid_binary` needs no big-number crate. A
`vec nat8` can be written whole, with `writer.blob(bytes)`, which writes the bytes
`writer.vec(len)` and a `nat8` each would; a slice of another fixed-width number is
written whole the same way. And every value handed out is written: each
writer knows how many values were owed when it was made, so a writer dropped unwritten,
or one whose error was ignored, is found by the writer around it at its next call, and
the message cannot be finished (`EncodeError::Unfinished`). That takes one counter, not a
stack: the writers themselves are the stack, and the borrow checker keeps them in order.

### `candid_value`

`Value` transcribes Lean's (`lean/Candid/Value.lean`), with its three choices:

- **One `null`.** It is the value of `null`, of `reserved`, of an absent option and of a
  future type. A `Value` does not know its type; a receiver's type says which it is.
- **Floats are their bits**, so equality is bitwise: a NaN equals itself, and `-0.0` is
  not `0.0`. Constructors and accessors take and give `f32` and `f64`.
- **Records are canonical**: fields in strictly ascending id, so two equal records are
  equal as lists.

Two more, of Rust's:

- **`nat` and `int` are arbitrary precision**, as `Nat` and `Int`. They wrap
  `num-bigint`, which `candid` 0.10 uses too, but do not expose it: the wrapper is the
  API, so no `num-bigint` release forces a breaking release here, and the storage
  stays free to change -- to hold numbers below 2^64 inline, say, if a benchmark asks
  for it. The decoder hands a receiver the number's bytes, so `candid_binary` needs no
  big-number crate.

  The API is what people do with these numbers, ledger amounts above all: conversion
  to and from the fixed-size integers, `Display` and `FromStr` in decimal, comparison,
  and the common arithmetic. Beyond it, two ways out:

  - **Bytes, always.** `Nat::from_le_bytes`/`to_le_bytes` spell the magnitude in base
    256, least significant byte first -- shortest out, any length in; `Int` does the
    same in two's complement. That is a fact about integers, not about the storage, so
    it never needs to change, and every big-number crate reads and writes it.
  - **`From`/`Into` behind a versioned feature**, `num-bigint-04`, the
    `with-chrono-0_4` shape of `postgres-types`. `num-bigint` 0.5 gets
    `num-bigint-05` beside it, an additive release; the old one goes at a major
    version of this crate, not of `num-bigint`.
- **A blob is not a million values.** `Value::Blob(Vec<u8>)` holds a `vec nat8`, and
  equals the `Value::Vec` of the same `nat8`s. A receiver of type `vec nat8` always
  builds a `Blob`.

Principals are `ic_principal::Principal`. Text syntax -- printing and parsing values --
is `candid_syntax`'s, not this crate's.

### Limits

`Limits` grows four fields:

- `values`: the most values a message may stand for, counting every value wherever it
  is -- skipped, inside another, past the expected arguments. That is Lean's `limit`,
  counted the same way, so that a message one rejects for its count the other does too.
  It is what stops a `vec null` of length 10⁹.
- `depth`: the deepest a value may nest, read or skipped.
- `received`: the most values the receiver may be handed, whether the message has them
  or not.
- `subtype_steps`: the most steps the subtype checks of a message's references may take.

All are resource limits (Binary.md, Section 9), with defaults generous for any real
message. Only `values` is the model's; the others Lean does not have, and the
differential test turns them off. What they bound, as measured:

- **A receiver nests on the call stack.** Reading at the receiver's types recurses. On
  wasm32, a derived type takes about 176 bytes of stack a level, and `candid_value`
  from 300 to 410, the most for records in records. A Rust canister's stack is 1 MiB by
  default, so the default `depth` of 1024 takes under half of it at worst, and leaves
  the rest to the canister. With no limit, records about 2,400 deep, read as `Value`s,
  trap, and so does a derived list about 2,700 long, an `opt` and a record an element.
  0.10 has no limit on Wasm: its derived list traps between 2,000 and 3,000 long, and
  its `IDLValue` list between 1,000 and 1,500. What keeps the frames small: a
  `DecodeError` is one pointer, so the `Result` each level returns is small, and a
  `Value` boxes its principals: inline, a principal would make every `Value` more than
  30 bytes. A
  message nested deeper than 1024 and shallower than those is one 0.10 decodes and the
  rewrite rejects, unless the receiver raises the limit.
- **Skipping keeps a stack on the heap.** Skipping is a loop over a stack of what is
  left to read: an entry for each level still open, 48 bytes on a 64-bit target. With
  only `values` to bound it, a message of 11 KB -- records whose values take no bytes,
  `table.len()` levels for each byte of `opt` tags -- held 252 MB at the default of 2²².
  So a skipped value counts against `depth` too, on from the level it is skipped at: the
  stack holds two entries a level at most, and the same message stops at 0.3 MB, most of
  it its header.

- **Coercion gives the receiver values the message does not have.** A field or
  argument the sender lacks is `null`, and a value read as an option gets one around it,
  so a value of the message stands for as many as the receiver's type is wide or deep,
  and `values`, which counts the message's, bounds none of them. 100,000 empty records
  read as records of 1,000 `opt nat`s are 14 bytes: `candid_value` built 6.4 GB in 26 s.
  `received` counts every value handed to the receiver: the same message stops at its
  default of 2²², at 269 MB. 0.10 has the same gap, and built 8.2 GB, unless its
  optional `decoding_quota` is set.
- **References are checked by subtyping, which the sender's types can make long.** A
  check takes a step for each pair of slots, up to the product of the two tables' sizes,
  and each of their parts, a method's name by its bytes, and every distinct pair of
  entries is checked in each argument. 2,500 `func` types sharing a cycle of
  5,000 variants, in a 77 KB message, took 1.8 s, the checks true or false. 0.10 keeps the
  pairs it has proven for the message, which makes the true ones fast, and takes 19 s on
  the false ones. `subtype_steps` stops the message at its default of 2²⁰ steps, in
  under 0.03 s.

### Lean: `decodeAt`

Lean decodes a message and then coerces its values; Rust does both in one pass. Before
the Rust decoder, Lean gets `decodeAt`: the one pass, written as Rust will be --
reading at a pair of types, skipping on failure -- and a theorem that it gives the same
answer as `decode` followed by `coerce`. The Rust decoder then transcribes `decodeAt`,
as `is_subtype` transcribes `decSubtype`, and the theorem is what says the one pass is
the spec.

As built ([lean/Candid/DecodeAt.lean](../lean/Candid/DecodeAt.lean)): `decodeValueAt`
follows `coerce` case for case, reading where `coerce` is handed a value -- a scalar read
at the sender's type and coerced, an `opt`, `vec`, `record` or `variant` part by part.
Once a value's outcome is decided, it reads on with `decodeValue` to the value's end, so
every byte is read and every value counted once, in `decode`'s order, with `decode`'s
errors. `decodeAt_eq` -- equal to `decode` then `coerceArguments`, the same error at the
same byte included -- is stated, and checked by the oracle on every `decode` and `coerce`
vector and on generated messages built so that a failed value has more to skip; it is
not yet proved.

### Order of work

1. `candid_value`, and writing values. A `decode` vector's values are the receiver's,
   after coercion, so they give back its bytes only where nothing was coerced. The check
   is therefore on the vectors whose own header is the receiver's -- the same table and
   argument types, which the header decoder can already tell -- whose bytes are in
   shortest form, and whose table has no future type: writing their values with that
   header must give their bytes. A future value is the exception to "nothing was
   coerced": its bytes are skipped and it decodes to `null`, which is written back as
   `00 00` (`lean/Candid/Wire.lean`), so a nonempty one does not come back. No vector has
   one yet. The rest wait for step 3, which compares by decoding.
2. Lean's `decodeAt`, and the theorem.
3. Reading values at the receiver's types. Checked by every `decode` vector in full, and
   every `coerce` vector as encode-then-decode.
4. Differential fuzzing against Lean, and the `costly` vectors under `Limits`. Then the
   costs under [Limits](#limits): measure them, test them on adversarial shapes, and
   set the defaults.

   As built so far: the Lean model writes random messages, often damaged, with
   `decodeAt`'s exact answer at a receiver's types and a limit on the values
   (`conformance/differential/`, the optional "Exact answers" of
   `conformance/README.md`). `tests/differential.rs` in `conformance_tests` requires
   the same values, failure, undefined coercion, or rejection at the same byte -- and so
   the same count, since a limit of one value fewer than a message has must stop at the
   same value. `candid_binary`'s `Rejection` follows the model's kinds, and reports a
   header error at the start of the item it rejects, as the model does. The committed
   cases run with `cargo test`; the `differential` workflow runs 40,000 more, from a
   fixed seed on a pull request and a new one on every push. The `costly` vectors are
   among them: every case at the oracle's limit is one. Each case is read again by
   receivers that read in other ways than `Value` does -- leaving out fields, giving up,
   a vector byte by byte where `Value` takes a blob -- which must not change the bytes
   read, the rejections or the count, and must get the answer that follows from `Value`'s.
   The costs are measured, and bounded, in [Limits](#limits).
5. The facade, `candid`, and the derive. Before it, a `Decoder` that has returned an
   `Err` returns it again on every later call, rather than reading on from the middle
   of a value: the facade wraps the decoder, and must not be able to reach that state.
   Then, each its own PR:

   1. `CandidType`: `Encode` and `intern_type`, which adds the type to a table the
      caller passes in, so that derivation is a pure function ([CLAUDE.md](CLAUDE.md),
      anti-pattern 2): recursion goes through the table's indices, and a type's entries
      do not depend on what was derived before it. Implemented for the standard types --
      the integers, `bool`, `String` and `&str`, `Vec`, `Option`, `Box`, tuples,
      `Principal` -- and with a native spelling for `blob`. Checked: each type's table is
      equivalent to the type written by hand (`lean/Spec/Types.md`, Section 5, the same
      infinite tree), and every vector whose value has a Rust type decodes into it and
      encodes back.

      As built: `intern_type` takes a `TypeBuilder`, not a `RawTypeTable`. The builder
      shares equal entries, and gives each `TypeKey` one entry, reserved before its parts
      are built, which is how a recursive type refers to itself. A key is a path and the
      slots of the type's generic arguments, interned first: no `TypeId`, so a type with
      lifetimes needs no `'static` stand-in. `Encode` and `Decode` for Rust's own types are
      in `candid_binary`, which owns the traits, `Principal`'s behind its `ic_principal`
      feature, since that crate is not `no_std`. `Nat` and `Int` are in `candid_value`.
      `u128` and `i128` are `nat` and `int`, and `usize` and `isize` are `nat64` and `int64`
      on every target, as in 0.10. Each holds only some of its type's values -- `usize`
      on wasm32 -- and reads the others through `ValueReader::fit`, which rejects the
      message (`Rejection::OutOfRange`): the value is of the receiver's type, so it is not
      a failure, which an enclosing `opt` would make `null`, and not the message's fault,
      like `ReceiverMismatch`. The hand-written vectors have numbers just past 128 bits
      for it. Wherever a
      `decode` or `coerce` vector's argument has the type of one of some thirty Rust types,
      `conformance_tests` reads it again as that type, and requires `Value`'s answer,
      rejections and their bytes included, or `OutOfRange` where the type cannot hold the
      value `Value` reads. No vector's type is a tuple's, so tuples are
      checked by the facade's own tests.
   2. `#[derive(CandidType)]` for structs and enums: `Encode`, `Decode` and
      `intern_type`, with the attributes 0.10 has that are still wanted -- `rename`,
      and `#[candid(with = "...")]` for a foreign type
      ([Foreign types get an adapter](#foreign-types-get-an-adapter-not-a-serde-bridge)).
      A derived `Decode` calls the reader's methods for its type and nothing more, so it
      is a receiver like `Value`: checked by reading each differential case as a
      derived type wherever the case's receiver has one, against `Value`'s answer.

      As built: a new crate, `candid_derive`, which the facade re-exports, with the
      items its code names. Attributes are read from `#[candid(...)]` only -- `rename`,
      `with` and `crate` -- and `#[serde(...)]` is not read, so a rename moves when code
      migrates. A field's id is `candid_types::hash_field_name`'s, computed by the
      macro, which sorts the fields and rejects two with one id. The shapes are 0.10's:
      a struct with one unnamed field is that field's type, a unit struct and a unit
      variant are `null`, and a variant with one unnamed field is that field's type.
      A newtype has no entry of its own unless it refers to itself, as
      `struct Tree(Vec<Tree>)` does: `TypeBuilder::alias` reserves one only then. A
      derived type's key is its path, name and the line and column of its definition,
      so two types of one name in two functions of one module have two -- unless one
      `macro_rules!` invocation writes both, the two are one type from two versions of
      one crate, or a generic type's Candid type depends on more than its arguments'
      Candid types, as `TypeKey`'s docs say. A derived
      enum read at a type with an alternative it lacks -- a type that is not its own --
      rejects the message as `ReceiverMismatch`, through the now public
      `ValueReader::mismatch`. Checked: types against hand-written ones in the facade's
      tests, and twenty-one derived types, of the record and variant types the vectors
      use, read wherever a `decode` or `coerce` vector's argument has their type,
      against `Value`'s answer. The differential cases are read as Rust types too, but
      their receivers' field ids are 0 to 5, so few have a derived type's type.
   3. The calls: encoding and decoding an argument list, with the options in a config
      struct, not the function's name (CLAUDE.md, anti-pattern 4); `DecodeOwned`; an
      error that names the argument a failure is in. Benchmarked against 0.10 with
      the canbench suite of `rust/bench`, which counts Wasm instructions.

      A list's types -- its table, and the header a message of it starts with -- are
      built once for each list, not once for each message. Building them costs more
      than writing a small message's values, and they depend only on the Rust types, so
      one kept is the same as one built again; what keeps them is the caller, as a
      canister keeps one for each of its methods' lists, never a global cache
      ([CLAUDE.md](CLAUDE.md), anti-pattern 2).

      As built: an argument list is a tuple, `()` for none (`ArgumentList`, and
      `DecodeArgumentList<'a>` to read one). `ArgumentTypes<A>` builds a list's types
      once and keeps them, with the `Limits` a message is read within, set by
      `with_limits`: so the options are a struct, not a family of functions.
      `encode_arguments` and `decode_arguments` build them for one message. An `Encoder`
      borrows its header, and kept types keep theirs written, as a `WrittenHeader`, whose
      bytes each message copies: so a message of kept types costs only its values. A failure is
      `ArgumentError::DoesNotCoerce`, naming the argument, once the rest of the message
      is read and found well formed: a rejection after it is the answer instead, as
      `decodeAt` has it. `DecodeOwned` is `candid_binary`'s, beside `Decode`. Checked:
      wherever a vector's receiver is one argument of a Rust type's type,
      `conformance_tests` reads the message again through `ArgumentTypes` for that type,
      at the Rust type's own table, and requires `Value`'s answer. The benchmarks are
      `bench/`, `rust/bench`'s suite in the facade, run with `canbench` there. Against
      0.10: decoding records, variants and options takes 25 to 60% fewer instructions,
      and references 99% fewer; 1,000 small messages take 16 times fewer to write and 4
      times fewer to read, with kept types. A `vec` of fixed-size numbers is read in one
      step, with 85 to 89% fewer instructions. A `Nat` or `Int` that fits 64 bits is written
      with no allocation, as is a `u128` or `i128`, and read with no buffer besides
      the number's own storage. Writing
      takes more than 0.10's: records and variants 30% to 2.5 times more, `vec nat` 65%
      more, and a `vec` of fixed-size numbers 25% to 3.5 times more. That is the
      writer's work for each value -- its type checked against the table, and the values
      owed counted -- in calls the compiler does not fold: what is left to make faster,
      and a design question, not a fix. The suite's two lists of 2,048, 4,096 levels
      deep, raise `Limits::depth` to be read ([Limits](#limits)).

   `candid_method` and `export_service` are not in this step. They need another way to
   gather a service's methods than state shared between macro expansions
   ([The derive crate](#the-derive-crate)), which is a design note first.
6. `candid_syntax`: one lexer; `.did` descriptions, with imports and type checking; and
   values as text, parsed and printed. Checked by the `did` and `parse` vectors, which
   the model writes already, `test/*.test.did`'s among them.

   A transcription of `lean/Candid/Text/` and `lean/Candid/Did/`, module by module:
   `lex` (`Text/Lex.lean`), the syntax of types (`Text/Parse.lean`), descriptions
   (`Did/Parse.lean`), imports (`Did/Import.lean`), the interface (`Did/Check.lean` and
   `Text/Flatten.lean`), and values (`Text/Parse.lean` and `Text/Elaborate.lean`). The
   syntax trees are private; what is public is what they mean -- an `Interface`, the
   type each name denotes and the service's, in one `TypeTable` -- and the errors, each
   with the span of text it is about. Field names are not in the `Interface`, which has
   field ids, as `Composite` does; `candid_bindgen` will need them, and how it gets them
   is decided there. `TypeEnv` is the name-keyed environment of definitions, as reserved
   below. Each its own PR:

   1. Descriptions without imports. Checked by every `did` vector that has no `files`.
   2. Imports, read through a trait the caller implements, so that the tests read a
      vector's `files` from memory, and a tool reads from disk, confined to a directory.
      `Limits` bounds how many descriptions an import graph has, and how deep it is.
      Checked by the `did` vectors with `files`.
   3. Values as text: parsing, and elaboration at the receiver's types into a
      `candid_value::Value`. Checked by every `parse` vector. Then inference: the types
      of text read without any, which `didc` needs (`lean/Spec/TextValues.md`,
      Section 6). It gives types, and the text is then elaborated at them as at any
      others, so there is one way to read a value. Checked by every `infer` vector.
      As built: `read_arguments`
      reads text at a `TypeTable` and the argument types' slots, behind the `value`
      feature: `candid_value` is not `no_std`, and the crate stays so without it.
      Expressions are parsed by the parser types are, sharing its labels, field
      numbering and depth, and keep a number's digits; elaboration converts them,
      knowing the type. A float, always decimal, is rounded by Rust's own parser,
      `f32::from_str` and `f64::from_str`, which rounds correctly and directly to each
      format, in time linear in the digits, given the literal in scientific form with
      its exponent clamped far past every format. There is no hexadecimal float literal:
      `Candid.md` had them, as Motoko's own syntax does, but 0.10 rejects them and
      Motoko reads no value text, so the spec, the model and the vectors dropped them
      (`lean/Spec/TextValues.md`, Appendix B.1). As in the model, every annotation is
      checked to hold, across every argument, before any argument is elaborated. The
      model's `wellAnnotated` elaborates an annotation's expression and then looks
      inside it again, so annotations nested `d` deep elaborate it `d` times; here
      elaboration checks the annotations in what it ignores -- a value at `reserved`, a
      field the type does not have -- so checking need not look inside what it has
      elaborated, and each pass reads each expression once. An annotation's type is
      flattened by the description's flattener, in an empty environment, so a name in it
      is unbound. Its table is compared with the receiver's by `is_equivalent`, which
      can take the product of the two tables' sizes: quadratic in the text only for an
      annotation inside another, both large, which is left unbounded. `Limits::digits`
      bounds the significant digits of an integer read at `nat` or `int`, at 10,000,
      since converting from decimal is quadratic; a type of fixed width needs no
      conversion. Expressions nest on the stack at up to 1,080 bytes a level, a
      `record`'s, within the default depth's 300 KiB, once the annotation's type is
      boxed. Checked by every `parse` vector, read and compared with its values. One
      vector was added, which no earlier one told apart from checking only the
      annotations elaboration reaches: an annotation inside an annotation's ignored
      field. An annotation elaboration ignores is checked without building its value,
      and a record expression against the fields its type requires, found once for each
      type, so that checking costs what the text is. `Limits::values` bounds the values
      reading builds, the `null`s that fill missing fields among them, at 2^22, as
      `candid_binary`'s `Limits::received` does: a few bytes of text can stand for a
      whole record type, many times over.
      Inference, `read_arguments_without_types`, was specified first: the spec had left
      it out, and `lean/Spec/TextValues.md` Section 6, `lean/Candid/Text/Infer.lean` and
      the `infer` vectors define it now. A vector's element type is the join of its
      elements', where 0.10 took the first element's; an annotation's type is marked as
      written, and joins only with a type that fits it, which is what makes inference
      choose no type its own text is rejected at. The types inferred are flattened into
      one table and the text elaborated at them by `read_arguments`'s own elaboration.
      Joins are in place, and a record type counts the fields it requires, so each
      element costs what it is, not what the type joined so far is; a written record
      type counts them once for each record type in its table.
   4. Printing values as text, and types and interfaces as descriptions. Checked by
      reading back: every value of a `parse`, `decode` or `coerce` vector, printed, reads
      back as itself at its type, but a NaN, which no literal denotes
      (`lean/Spec/TextValues.md`, Appendix B.3); and every interface of a `did` vector,
      printed, reads back as an equivalent one.
      As built: `print_description` and, behind `value`, `print_arguments` and
      `print_value`. Field names are in neither a value nor a table, so a field is
      printed by its id, `record { 5097222 = 1 }`, and a record whose ids are `0`, `1`,
      … positionally; keeping names is a question for `candid_bindgen`. Values are not
      annotated, so they read back at their types, not without. A float is printed as
      Rust prints it, the shortest decimal that rounds back in its format, an infinity
      as `1e999`, and a NaN as `nan`, which reads as nothing. A type no name denotes is
      written where it is used, unless it is used twice -- a cycle reached from a name
      is entered by such a type -- when it is named `t0`, `t1`, …, a name the interface
      does not define, so the description is as large as the table. The `vectors` test
      prints the values of every `parse`, `decode`, `coerce` and `infer` vector, 10,350
      argument sequences, and the interface of every `did` vector, and reads each back;
      5 have a NaN. A `nat` of a million bytes is printed in under a second.
   5. `bench/` reads `rust/bench`'s `.did` text.

   As built so far: descriptions, with imports. The lexer is a loop over the bytes, and
   keeps a number's digits rather than its value, so that a long literal costs nothing
   until something needs its value. The parser is recursive descent, as Lean's is,
   bounded by `Limits::depth`: on x86-64 a level of `func` takes about 1,150 bytes of
   stack, the most, so the default of 256 takes under 300 KiB. Productivity marks each
   name as its chain is followed, so a chain of 100,000 names is checked in linear time,
   where following each afresh, as Lean does with fuel, is quadratic
   (`lean/Spec/Did.md`, Section 8). `read_description_file` reads through `Files`,
   implemented for a closure and a map, and, with the `std` feature, by `Directory`,
   which reads nothing outside its root, symbolic links included. `read_description`
   reads text as `main.did`, alone. Loading keeps its chain of imports on the heap, and
   `Limits::descriptions` bounds the graph, at 256. Each text takes its own range of
   offsets, so an error in the expansion, which mixes several descriptions' definitions,
   names the description it is in, by `ReadError::path`. Errors come in the model's
   order: parsing; expansion, which rejects a name neither a description nor its imports
   define, then an `import service` the spec rejects, and a service declaration that is
   not a service; then the check, which rejects repeated names, primitive names, each
   name's chain in the order defined, then well-formedness, whose error points at the
   malformed entry as written.

   Which descriptions each reaches is a row of bits, built in one pass, where the model
   walks the graph for each question: the same sets, found faster. And each import that
   declares a service must be valid on its own: read as written, that is reading each
   again, expanding and checking its imports, which took over two minutes on 256
   descriptions that each `import service` all the later ones. Once the expansion is
   accepted, only an import's own service declaration can fail on its own -- everything
   else in it the expansion has checked -- so the model, `checkDescriptionIn`, flattens
   each beside the expansion's types and checks them once, and Rust transcribes it: the
   same graph takes 155 ms. The rule as written stays in Lean as
   `checkDescriptionInByReading`, and `checkDescriptionIn_eq`, that the two agree, is
   stated in `lean/Candid/Did/Check.lean` and checked by `lake exe oracle` over every
   `did` vector, as `decodeAt_eq` is. Three `did` vectors were added, which no earlier
   one told apart: methods merged twice in a description imported plainly, and
   `import service` beside, or behind, a plain `import`. 0.10 accepts the first, a
   known divergence.
7. A service's interface from Rust source, replacing `candid_method` and
   `export_service`: the design note, then the macro. Needs steps 5 and 6.
8. `candid_bindgen`.

## Naming

Identifiers are shared with [lean/](../lean/) wherever they name the same thing. That
is what turns "subtyping should read as a transcription of its Lean
counterpart" into a checkable property rather than an aspiration.

| | |
|---|---|
| `Slot` | what the binary format calls a type reference: a primitive or a `TypeRef`, never an inline composite |
| `Composite` | a composite type: what a table entry is. Its children are `Slot`s, so it is one flat node |
| `RawTypeTable` | `TypeRef` → `Composite`, index-keyed — what the spec calls the type table — as parsed or built, not yet checked |
| `TypeTable` | a `RawTypeTable` that has passed the well-formedness check: what every API after the decoder or builder takes |
| `TypeRef` | index into a `TypeTable` |
| `Root` | a `Slot` checked to resolve in a given `TypeTable`. In Lean the table is in its type (`t.Root`); in Rust it is a view borrowing its table, `Root<'a>` |
| `FieldId` | a record or variant label: a 32-bit id |
| `CandidType` | the derive trait |
| `TypeEnv` | **reserved**, see below |

Shared names are for *things*. Functions follow Rust's conventions where Lean's would
read oddly: `lookup?` is `lookup`, `size` is `len`, `hashFieldName` is
`hash_field_name`, `decSubtype` is `is_subtype`, `decEquiv` is `is_equivalent`, `decode` starts as `Decoder::new`,
and `check` returns a `Result` naming the malformed entry where Lean's returns an
`Option`. One difference is in the data: a checked `TypeTable` keeps each entry's
fields, methods and annotations in order, where Lean's keeps them in any order.

`Type` cannot be used in Lean (it is the universe) and `Ty` would violate
[CLAUDE.md](CLAUDE.md) anti-pattern 4, so "Type" is a family prefix and never a whole
name.

`Slot` and `Composite` take no such prefix, because neither is a type: a slot cannot
express one, and a composite means nothing without the table its children index into.
A slot is where the binary format puts a type reference, and a composite is a table
entry ([lean/Spec/Binary.md](../lean/Spec/Binary.md), Section 5). Nothing here is a
nested tree — the type table is the only recursion, which is what the binary format
already does, and what makes the subtype procedure in
[lean/](../lean/) terminate without a depth limit.

`TypeEnv` is deliberately *not* this crate's table. In `rust/` it is a
`BTreeMap<String, Type>`
([rust/candid/src/types/type_env.rs:7](../rust/candid/src/types/type_env.rs#L7)) — a
*name*-keyed environment of `.did` type declarations, which is a different structure
from an index-keyed table, and both will exist here. The name stays reserved for the
`candid_syntax` one, where "environment" is accurate. Spending it on the table is how
the earlier draft of this document ended up describing a "type table" that no
identifier called a table.

## The serde divorce

This is the change that motivates the version bump, so it is worth stating
precisely.

Candid's coercion rule requires **speculative coercion**: when a value cannot be
coerced to the expected type inside an `opt`, the result is `null` rather than an
error, and the receiver has to be able to give up on a value it has started to build.
serde's `Visitor` is a consume-once, move-in API that
provides no "would you accept this?" query, so the current implementation
identifies visitors by string-matching serde's private module paths and `ptr::read`s
them ([rust/candid/src/de.rs:740](../rust/candid/src/de.rs#L740)). serde 1.0.220
moved those paths and broke it. Both bugs fixed in 0.10.34 trace to the same
mismatch.

The replacement makes giving up first-class. A receiver that cannot coerce returns
`Ok(None)`, and the decoder, not the receiver, skips forward past the rest of the
value; nothing goes back over bytes already read.

```rust
pub trait CandidType: Encode {
    /// Add this type's entries to `types`, if they are not there yet, and return the
    /// slot that names it. 0.10's `ty()`.
    fn intern_type(types: &mut TypeBuilder) -> Slot;
}

pub trait Decode<'a>: Sized {
    /// Returns Ok(None) when the wire value cannot be coerced to Self.
    /// The decoder skips the rest of the value; the caller does not
    /// rewind. This is the opt-coercion primitive.
    fn try_decode(reader: ValueReader<'_, 'a>) -> Result<Option<Self>, DecodeError>;
}
```

A `ValueReader` exposes Candid-shaped operations — `opt`, `record`, `variant`, `vec` —
not serde's data model ([Values](#values) has the design). Consequences:

- One derive (`#[derive(CandidType)]`) instead of `#[derive(CandidType,
  Deserialize)]`; downstream users stop needing serde as a direct dependency.
- Candid's own attributes (`#[candid(rename = "...")]`) instead of borrowing
  `#[serde(...)]` and then documenting that most of it does not work.
- No second, parallel value-deserializer implementation to drift out of sync, so
  the 0.10.34 bug class becomes structurally impossible.
- `is_human_readable` disappears.
- No `unsafe` in the decode path.

### Scope: serde leaves the data path entirely

"Removed from the decode path" understates this, so state it directly: **no core
crate depends on serde in its default build, and nothing depends on it for encode,
decode or subtyping at any feature setting.**

Encode never used serde. [rust/candid/src/ser.rs](../rust/candid/src/ser.rs)
drives Candid's own `types::Serializer`, and the current docs explain why — "We do
not use Serde's `Serialize` trait because Candid requires serializing types along
with the values" ([rust/candid/src/lib.rs:80](../rust/candid/src/lib.rs#L80)).
Every remaining use is downstream of decoding: `de.rs`, the `Deserialize` impls
under [rust/candid/src/types/](../rust/candid/src/types/), `serde::{de, ser}::Error`
in [error.rs:3](../rust/candid/src/error.rs#L3), and
[utils.rs:4](../rust/candid/src/utils.rs#L4). Take out the decode path and nothing
is holding the dependency up.

So a default `cargo build` of `candid_types`, `candid_binary`, `candid_value` or
the facade resolves no `serde` at all. Three consequences that are
easy to miss:

- **`serde_bytes` goes with it, and it is a default feature today.** Efficient
  `blob` handling is currently spelled `#[serde(with = "serde_bytes")]`, matched by
  string in the derive
  ([rust/candid_derive/src/derive.rs:389](../rust/candid_derive/src/derive.rs#L389)),
  with `CandidType for serde_bytes::ByteBuf` behind a feature that `default`
  enables ([impls.rs:173](../rust/candid/src/types/impls.rs#L173)). v1 owes users a
  native spelling, and it is `Vec<u8>` itself, and `&[u8]`: they are read and written as
  a blob, in one step. `Encode::encode_slice` and `Decode::try_decode_vec` are how --
  provided methods, element by element unless a type overrides them, as `u8` and the
  other fixed-width numbers do, the way `Hash::hash_slice` works in `std`. So no attribute and no newtype, and
  `Vec<u8>` cannot silently become a `vec nat8` of individually encoded elements.
- **Foreign-format impls for leaf types are a separate question from the data
  model, and the answer is "optional feature, off by default."** `Nat`, `Int` and
  `Reserved` implement `Serialize`/`Deserialize` today and are tested through JSON
  and CBOR ([number.rs:574](../rust/candid/src/types/number.rs#L574)) —
  people do put a `candid::Nat` inside a `serde_json` struct.
  [`ic_principal`](../rust/ic_principal/Cargo.toml) already ships exactly the right
  shape for this: an optional `serde` feature, nothing in the default build. A
  `candid_types` feature that adds those impls for `Nat`/`Int` is compatible with
  everything above, because it makes serde a *consumer* of a Candid type rather
  than the mechanism Candid decodes through. What must never come back is a
  `Deserialize` bound anywhere in encode, decode, or subtyping.
- **`candid_bindgen` keeps serde, deliberately.** Binding generation uses it as an
  ordinary config-file deserializer
  ([configs.rs:3](../rust/candid_parser/src/configs.rs#L3),
  [bindings/rust.rs:11](../rust/candid_parser/src/bindings/rust.rs#L11)) — serde
  doing what serde is good at, on config files we define, with no Candid value
  anywhere near it. The objection is to expressing *Candid's* data model through
  serde, not to the crate.

### Foreign types get an adapter, not a serde bridge

Dropping serde raises the obvious question: what about a type from a crate you do
not control? The answer is a local adapter. An earlier draft of this document
floated `candid_serde_compat` — a shim accepting any `serde::Deserialize` type at a
Candid boundary — and it is worth recording why that was rejected, because the
reasoning generalises.

**It cannot supply `intern_type`.** Candid needs a type-table entry; `Serialize` and
`Deserialize` are value-level traits with no type-level reflection. Structure can be
recovered by driving a `Deserialize` impl with an instrumented tracing
deserializer — [serde-reflection](https://github.com/zefchain/serde-reflection) does
exactly this — but that is the same genre of fragility as the visitor
string-matching in [REWRITE.md §1.3](../REWRITE.md#13-serde-is-the-wrong-data-model-and-the-workarounds-are-structural):
multi-pass tracing to enumerate enum variants, hints for containers it cannot infer,
and wrong answers under `#[serde(flatten)]`. It also does nothing for encoding,
since tracing `Serialize` needs a value in hand. The honest ceiling is decode-only
against a Candid type the caller writes by hand — at which point writing a
`CandidType` impl is comparable effort and strictly better.

**It would be a new capability, not a migration aid.** Every field type already
needs `CandidType` for `ty()`
([rust/candid_derive/src/derive.rs:533](../rust/candid_derive/src/derive.rs#L533)),
so a foreign type carrying only serde impls is *already* unusable at a Candid
boundary today. Nothing regresses by declining to build the bridge, and existing
code is unaffected for a different reason: `#[derive(CandidType, Deserialize)]` goes
on compiling, with the `Deserialize` half simply never consulted.

The escape hatch instead mirrors `#[serde(with)]` — a module supplying
`intern_type`, `encode` and `try_decode` for one field:

```rust
#[derive(CandidType)]
struct Job {
    payload: Vec<u8>,                        // a blob, read and written in one step
    #[candid(with = "my_adapters::uuid_as_text")]
    id: uuid::Uuid,                          // foreign type, local adapter
}
```

Typed, local, both directions, no `unsafe` and no tracing. Library code generic over
`T: DeserializeOwned` at a Candid boundary changes its bound to `T: CandidType` —
a mechanical edit, on a major-version boundary where downstream crates are editing
anyway.

## The derive crate

Rust requires proc macros to live in a dedicated crate, so v1 still has one. It
stays version-locked to the facade for the same reason `candid_derive` is today —
generated code names the runtime's items — but the coupling should be narrowed to
a documented, deliberately small "derive support" surface rather than whatever the
macro happens to reach for.

What it contains is an open question. `CandidType` obviously belongs. The other
two exports do not obviously survive:

- **`candid_method` / `export_service`** collect method signatures across separate
  proc-macro invocations via a `lazy_static! Mutex`
  ([rust/candid_derive/src/func.rs:21](../rust/candid_derive/src/func.rs#L21)).
  The code says so itself:

  ```rust
  // There is no official way to communicate information across proc macro invocations.
  // lazy_static works for now, but may get incomplete info with incremental compilation.
  // See https://github.com/rust-lang/rust/issues/44034
  ```

  This is the same global-state defect as the `thread_local!` type environment,
  in a place where the failure mode is a silently incomplete `.did` file. Emitting
  the interface from Rust source is a worthwhile feature; doing it by accumulating
  state across macro expansions is not the way to keep it.

## Verification posture

`candid_types` and `candid_binary` are written to be checkable, which constrains
their style: pure functions, no interior mutability, no `unsafe`, no trait-object
indirection in the core paths. Concretely this means
[Kani](https://github.com/model-checking/kani) for panic-freedom on the binary
decoder, differential fuzzing against the Lean binary, and — as a stretch —
[Aeneas](https://github.com/AeneasVerif/aeneas) on the LEB128 codec and the
subtype checker. "Written so that it *could* be Aeneas-verified" is a useful
constraint even if the tool is never run. See
[REWRITE.md §3](../REWRITE.md#3-lean-honestly) for the full tiering and what is
explicitly out of scope.
