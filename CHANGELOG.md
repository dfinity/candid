# Changelog

## 2026-12-10

### Candid 0.10.42

* Non-breaking changes:
  + Replaced the unmaintained [`paste`](https://github.com/dtolnay/paste) crate ([RUSTSEC-2024-0436](https://rustsec.org/advisories/RUSTSEC-2024-0436)) with its maintained fork [`pastey`](https://github.com/as1100k/pastey). `paste` was used only inside three private `macro_rules!` helpers that name the generated `serialize_*`, `deserialize_*` and `visit_*` methods, and `pastey` expands them to the same code, so the API, behaviour and wire format are unchanged. Crates that depend on candid no longer pull in `paste` through it.
  + Requires `anyhow` 1.0.103 or later ([RUSTSEC-2026-0190](https://rustsec.org/advisories/RUSTSEC-2026-0190)). `Error::Custom` holds `anyhow::Error` values with context attached, and calling `downcast_mut` on such a value is unsound in earlier `anyhow` versions.

### candid_parser 0.4.4

* Requires `candid` 0.10.42, so it no longer pulls in `paste`, and `anyhow` 1.0.103 or later ([RUSTSEC-2026-0190](https://rustsec.org/advisories/RUSTSEC-2026-0190)): its `Error::Custom` also holds `anyhow::Error` values with context attached.

## 2026-12-01

### candid_parser 0.4.3

* Bug fixes:
  + The Rust binding no longer lets Candid text close the raw string literals it is emitted into. Two places wrote Candid source between a fixed `r#"` and `"#`: the test generated for a `use_type` override (the Candid source of the overridden type) and the `__SERVICE` metadata of the `stub` target. A raw string ignores backslash escapes, so the pretty-printer's `\"` did not protect a quoted name: a field label or method name containing `"#` ended the literal and the rest of the name was compiled as Rust. A `.did` file could therefore inject code into the generated `use_type` test, which ran when the bindings' tests were run. Both literals now use a delimiter with one more `#` than any run following a `"` in the content, or an escaped string when that would exceed the 255 `#`s Rust allows. Output is byte-identical when the content has no `"#`, so no existing goldenfile changed.
  + The `stub` target's `__SERVICE` metadata is now an escaped byte string (`b"…"`) when the service's Candid source contains non-ASCII text, which a raw byte string cannot hold; such output previously did not compile.

## 2026-11-18

### Candid 0.10.41

* Bug fixes:
  + The special opt rule now tests its side condition (the expected type is not `null`, `reserved` or an `opt`) before it probes `t <: t'`, not after. When the condition fails the probe's answer is unused, but on a chain of `opt`s the probe explored a fresh pair at every level, so comparing two chains that differ at the leaf took time quadratic in their depth: about a second for 1,000 aliases, and minutes for a few thousand, bounded only by how much stack the caller gave the check. This affected `subtype`, `subtype_with_config`, `subtype_check_all` (and so `service_compatible`, `service_compatibility_report` and `didc check`) on two interfaces of a few tens of KB. It is now linear. Results are unchanged.
  + A subtype check now remembers which type names resolve to `null`, `reserved` or an `opt`. Both the special opt rule's side condition and the check for a record field missing from the subtype ask this, and each walked the name's whole alias chain: many fields typed by one long chain took fields × aliases steps (20,000 of each: minutes).

### candid_parser 0.4.2

* Requires `candid` 0.10.41, so `service_compatible` and `service_compatibility_report` get its subtype-check fix.

* Bug fixes:
  + Loading a `.did` file no longer takes time quadratic in the length of an alias chain (`type t0 = t1; type t1 = t2; …`). The cycle check walked the rest of the chain again from every alias, so 5,000 aliases took seconds to load and 20,000 took minutes. Each alias is now walked once.
  + Loading a `.did` file no longer overflows the stack on a long alias chain. Validation followed each alias recursively, so a chain of a few thousand aliases (or a few hundred in a debug build) aborted the process, before any check that could fail gracefully. It now uses a worklist.
  + Many service methods typed by the same name are checked in time and memory linear in the file. Each method used to walk the name's whole alias chain to find the function type (10,000 methods and a 10,000-alias chain took over 20 seconds), and validation queued the function's arguments once per method. With little stack, the walk could also hit the recursion limit and reject a valid file. A method that is not a function is now reported as `method m is a non-function type` wherever the service appears, not only in the main actor.

## 2026-11-05

### Candid 0.10.40

* Bug fixes:
  + Decoding a `vec` into a Rust array `[T; N]` now fails when the vec has more than `N` elements. Previously the decoder kept the first `N` and left the rest unread, so the values after it in the message were decoded from the wrong offset: a 33-byte `vec nat8` subaccount decoded into `[u8; 32]` succeeded, and the field after it (e.g. an `amount`) got the wrong value. A vec shorter than `N` was already rejected.
  + Decoding a wire tuple with extra trailing fields into a Rust tuple or tuple struct now skips those fields, as subtyping allows. Previously they were left unread and the values that followed were decoded from the wrong offset.

* Spec:
  + Coercing a value whose type does not accept `null` at an *infinite option* (`type Opt = opt Opt`) is undefined, and deserialisation fails, even under an enclosing `opt`. This writes down what `candid` has done since 0.10.20 and what `test/construct.test.did` has asserted since then; the spec's rules had become self-referential there when #678 dropped the premise that kept the rule via the constituent type from unwrapping one option inside another. The soundness property now states the exception. No implementation changes.

## 2026-10-21

### Candid 0.10.39

* Bug fixes:
  + A failed step of a subtype check now withdraws every assumption made since it, not only its own. The opt rule probes `t <: t'` and falls back to the special rule when the probe fails; pairs proved inside the probe could rely on the pair that failed, and previously stayed in `Gamma`, so a later comparison in the same check was answered from them. `subtype`, `subtype_with_config` and `subtype_check_all` could therefore accept a type that is not a subtype — `service_compatible` and `didc check` accepted a breaking upgrade when a sibling `opt` field triggered the probe first — and a failed check could leave such pairs in a `Gamma` the caller reuses, as the decoder does across one message. Checks that do not reach a failed probe are unchanged.
  + `subtype_check_all` (and so `service_compatibility_report` and `didc check`) no longer re-explores a pair of types it has already found incompatible. When a recursive type was reachable along many paths, every path re-checked it from scratch, so a small interface could take exponential time and memory, and the report repeated the same error once per path. Each later path now gets one entry pointing back to the first report.
  + A subtype check now remembers the pairs it has refuted, so the opt rule's probes no longer re-explore them. A recursive type with several `opt` fields pointing to the next level, compared against an incompatible one, took exponential time in `subtype`, `subtype_with_config` and `subtype_check_all` (and so in `service_compatible`, `didc check` and the subtype check for `func` and `service` references when decoding). Hitting the recursion limit now fails the whole check at once: nothing derived from it is remembered, since it depends on the stack rather than the types, and an `opt` probe that hits it no longer falls back to the special opt rule and accepts with a warning.

## 2026-10-09

### Candid 0.10.38

* Bug fixes:
  + `nat` and `int` values decoded into `u128` and `i128` are now bounded by the width of the target type at every byte of the LEB128 body. A value that needs more than 128 bits returns a `nat overflow` or `int overflow` error, and an overlong encoding of a value that fits (zero or sign padding past bit 127) decodes to that value, so the fixed-width decoders agree with `Nat::decode` and `Int::decode` on every input.
  + A failed type-variable lookup inside `subtype`, `subtype_check_all` and `equal` is now reported as an error rather than unwrapped.

## 2026-09-25

### Candid 0.10.37

* Bug fixes:
  + Bound the byte length of the type-table header, 64 KiB by default and configurable with `DecoderConfig::set_max_header_len`. Headers over the bound, far above any realistic interface, are now rejected; the value section is unaffected, and `set_max_type_len` still separately bounds the number of type-table entries.
  + Bound the size of a type named in a decoder diagnostic. What it costs to render a type follows that type's own width and depth, and a type reaching the decoder is chosen by the sender, so a diagnostic now elides one whose rendering would exceed a fixed budget instead of rendering it in full. This holds for every diagnostic that names a type, including the subtyping messages and the verbose form that `set_full_error_message(true)` selects; ordinary mismatches are unchanged and still name both types.

## 2026-09-22

### Candid 0.10.36

* Bug fixes:
  + Scope the decode fast paths of a map to their own half of an entry, so a map entry's key and value each decode under their own declared type. `deserialize_map` derives a big-integer fast path from the map's value type and a text fast path from its key type; each previously stayed active for the whole entry. The big-integer path is now cleared for the duration of the key and restored for the value, the text path is cleared for the duration of the value, and the value's expected and wire types are re-established on every entry. Each half of an entry therefore goes through its own type's entry point, keeping its own encoding (SLEB128 for `int`, LEB128 for `nat`) and its own subtype check, for every combination of key and value type — including a value whose type shares an encoding with the key's, such as `blob` against `text`. The wire format is unchanged, and entries whose key and value types agree decode identically.
  + Share the undecoded argument queue behind a reference count. The option/backtracking path snapshots the deserializer to restore on a subtype mismatch, which previously copied the whole queue of remaining arguments on every present `opt`. The queue is only mutated at the top level, so it is now shared rather than copied and the snapshot is a refcount bump. Skipping many present optional arguments is no longer superlinear in the argument count; the decode result is unchanged.

## 2026-08-14

### candid_parser 0.4.1

* Bug fixes:
  + Escape the method names of a service type in the Rust binding. A Candid method name is an arbitrary text value, but `pp_ty_service` emitted it raw between the quotes of a Rust string literal inside `candid::define_service!`. A name containing `"` therefore closed the literal and the macro invocation, and the rest of the name was compiled as Rust — a `.did` file could inject arbitrary items into the bindings generated from it, and from there into the consumer's binary. Names are now escaped with `escape_debug`, as `pp_function` and the `#[serde(rename)]` attributes already were. The value seen by `define_service!` is unchanged, and names that are ordinary identifiers generate byte-identical output.

## 2026-08-11

### Candid 0.10.35

* Bug fixes:
  + Bound the allocation when reading a length-prefixed byte field in the type-table header. A byte vector (a future type's payload, or a service method's name) previously reserved its full declared length up front, so a length larger than the remaining input requested a correspondingly large allocation instead of failing on the short read. These fields now grow their buffer incrementally, so an out-of-range or truncated length surfaces as an ordinary parse error. The wire format is unchanged and valid messages decode identically.

## 2026-07-27

### Candid 0.10.34

* Bug fixes:
  + Fix decoding a `vec` of fixed-width primitives into newtype elements (e.g. `struct EventIndex(u32)`), which failed with a spurious subtyping error since 0.10.27. The bulk decode fast path fed each element through serde's value deserializers, which do not implement `deserialize_newtype_struct`; they now go through a wrapper that forwards it, as the main deserializer does. Nested newtypes are unwrapped recursively.
  + Fix `is_human_readable()` reporting `true` for elements of a `vec` of fixed-width primitives, also since 0.10.27. The bulk decode fast path inherited serde's default from the same value deserializers, so a `Deserialize` impl that branches on it took its human-readable path inside a `vec` while taking the binary path everywhere else, silently decoding to a different value with no error. It now reports `false` for the whole decoder, as candid is a binary format.

### Candid 0.10.33

* Breaking changes:
  + Migrated from the deprecated [`binread`](https://github.com/jam1garner/binread) crate to its successor `binrw`. The types in the `candid::binary_parser` module (`Header`, `PrincipalBytes`, `Len`, `BoolValue`) now implement `binrw::BinRead` instead of `binread::BinRead`, and `From<binread::Error> for candid::Error` is replaced by `From<binrw::Error>`.

    Released as a patch rather than a minor bump because the affected surface is limited to those trait impls. `binary_parser` is an internal wire-format parsing module that is `pub` only incidentally — it is used nowhere outside candid's own deserializer, and it is now `#[doc(hidden)]` to say so. Code is affected only if it depends on `binread` directly *and* names these impls; the wire format, decoder error messages, byte offsets, type layouts, and all function signatures are unchanged, so the worst case is a compile error rather than a behaviour change.

* Non-breaking changes:
  + Decoding is faster as a side effect of the `binrw` migration, which drops `binread`'s `debug_template` codegen: up to 37% fewer instructions on variant-heavy payloads (`multi_arg` −36.6%, `result_variant` −10.3%, `large_variant` −9.5%, `subtype_decode` −8.0%, `double_option` −7.0%), with no regressions.
  + Dropped the duplicate `syn 1.x` dependency tree that `binread_derive` pinned (along with `rustversion`).
  + A future unrecognized `binrw::Error` variant now degrades to a label-less error instead of panicking, since `binrw::Error` is `#[non_exhaustive]` and decoding runs on untrusted input.

## 2026-07-06

### Candid 0.10.32

* Non-breaking changes:
  + A service reference now decodes where a `principal` is expected: `service <actortype>` is a subtype of `principal` (spec addition: `service <: principal`, modelled analogously to `nat <: int`). The subtype checker and the deserializer accept a service reference at type `principal`; the two share an identical wire encoding, so the coercion is the identity on the reference. The reverse (a `principal` at a `service` type) remains rejected.

## 2026-07-03

### ic_principal 0.1.5

* Non-breaking changes:
  + Make `Principal::as_slice()`, `Principal::len()` and `Principal::as_fixed_bytes()` const functions.

## 2026-07-02

### ic_principal 0.1.4

* Non-breaking changes:
  + Add `Principal::as_fixed_bytes()`, returning a reference to the underlying fixed-size `[u8; MAX_LENGTH_IN_BYTES]` backing array. Bytes at index `len()` and beyond are always zero.
  + Add `Principal::len()`, returning the number of significant bytes in the `Principal` (equivalent to `as_slice().len()`).

## 2026-06-25

### Candid 0.10.31

* Non-breaking changes:
  + Encode and decode large `Nat`/`Int` values in linear time. Values beyond the `u64`/`i64` fast path were previously processed one LEB128/SLEB128 group at a time, shifting the whole bignum on every byte (O(n²) in the encoded length); they now build the value in a single O(n) pass.

### didc 0.6.2

* Non-breaking changes:
  + Upgrade candid_parser dependency to v0.4.0.

## 2026-06-23

### Candid 0.10.30

* Non-breaking changes:
  + Add `pretty::utils::sep_enclose` and `sep_enclose_space`: list/tuple pretty-printing combinators that separate items and enclose them in delimiters, emitting a trailing separator on multi-line layouts.
  + Add `TypeEnv::to_sorted_iter()` to iterate bindings in a deterministic, key-sorted order.

### candid_parser 0.4.0

* Breaking changes:
  + Parse and preserve **named function arguments and results**. The AST now carries argument names so consumers (e.g. binding generators) can emit meaningful parameter names:
    - New `syntax::IDLArgType { typ: IDLType, name: Option<String> }` with `IDLArgType::new` / `IDLArgType::new_with_name`. Purely numeric names are normalized to `None`.
    - `syntax::FuncType::{args, rets}`, `syntax::IDLType::ClassT`, `syntax::IDLTypes::args`, and `syntax::IDLInitArgs::args` now hold `Vec<IDLArgType>` instead of `Vec<IDLType>`.
    - The pretty-printer now round-trips argument names (e.g. `(from : principal)`).
  + Type checking is unchanged: names are dropped when lowering to `candid::types::Function`, so the `candid` crate is unaffected.

## 2026-05-27

### Candid 0.10.29

* Bug fixes:
  + Fix `text_fast_path` leakage between nested maps: an inner map with non-text keys would fail with a "Type mismatch" error when enclosed in an outer map with text keys

## 2026-05-20

### Candid 0.10.28

* Bug fixes:
  + Fix LEB128/SLEB128 fast path silently truncating `Nat`/`Int` values near the `u64`/`i64` boundary during decoding
  + Fix `Int::decode` truncating large magnitudes due to fast-path leakage

### candid_parser 0.3.2

* **Breaking changes:**
  + Motoko binding: type alias names are now emitted in PascalCase (e.g. `my_type` → `MyType`, `list` → `List`). Names that cannot be unambiguously converted — those not starting with a lowercase letter, those where two names would collide to the same PascalCase form, or those whose PascalCase form is already taken by another type — fall back to the original escaped name. Any code referencing generated Motoko type aliases by name will need to be updated.

* Bug fixes:
  + Motoko binding: emit `Float32` for Candid `float32` instead of panicking. `float32` support was added to Motoko in version 1.4.0.

## 2026-04-08

### didc 0.6.1

* Non-breaking changes:
  + `didc check` now reports **all** incompatible changes at once, grouped by method, instead of stopping at the first error
  + Clearer error messages: e.g. "missing in new interface" and "function annotation changed from query to update"

### candid_parser 0.3.1

* Non-breaking changes:
  + Add `service_compatibility_report()` returning a full grouped compatibility report as a string

### Candid 0.10.27

* Non-breaking changes:
  + Add `subtype_check_all()` to collect all subtype errors in one pass (previously stopped at the first)
  + Add `Incompatibility` type and `format_report()` for structured, hierarchical error reporting

## 2026-03-18

### Candid 0.10.26

* Bug fixes:
  + Fix decoding failure when a trailing argument is a primitive vector

## 2026-03-16

### Candid 0.10.25

* Non-breaking changes:
  + Preserve Rust doc comments on exported Candid types, record fields, and variant members when generating `.did` files via `#[derive(CandidType)]`

## 2026-02-27

### Candid 0.10.24

* Non-breaking changes:
  + Implement `DataSize` for `Principal`, enabling `Principal` as an element type in `BoundedVec`

## 2026-02-20

### Candid 0.10.23

* Non-breaking changes:
  + Add `BoundedVec` type to `candid::types::bounded_vec` for bounding a vector by number of elements, total data size, and per-element data size during deserialization

## 2026-02-10

### Candid 0.10.22

* Non-breaking changes:
  + Enhance recursion guard
    - Use `target_family = "wasm"` for platform detection to cover both wasm32 and wasm64; skip recursion check on wasm (sandboxed), use stack-based check on native platforms and a conservative depth limit on other niche platforms
    - Apply recursion guard to all recursive functions on deserialization path: type environment operations (`TypeEnv::is_empty`, `trace_type`, `rec_find_type`, `as_func`, `as_service`), value type annotation (`IDLValue::annotate_type`), subtype checking (`subtype_()`, `equal()`), and all deserializer methods (`deserialize_option`, `deserialize_seq`, `deserialize_map`, `deserialize_tuple`, `deserialize_tuple_struct`, `deserialize_struct`, `deserialize_enum`)
    - Refactor to use RAII guard pattern (`RecursionDepth` with `DepthGuard`) for automatic depth management, eliminating manual increment/decrement operations

## 2026-02-03

### Candid 0.10.21

* Non-breaking changes:
  + Add `max_type_len` to `DecoderConfig` to configure the type table size limit (default: 10,000) during binary parsing.

## 2026-01-09

### candid_parser 0.3.0 & didc 0.6.0

* Breaking changes:
  + Changed imports generated by `candid_parser::bindings::typescript::compile` from `@dfinity/*` to `@icp-sdk/core/*`

### ic_principal 0.1.2

* Non-breaking changes:
  + Implement `rangemap::StepLite` for `Principal` (requires the optional `rangemap` feature flag)

## 2025-12-18

### candid_parser 0.2.4 & didc 0.5.4

* Non-breaking changes:
  + fix: escape `*/` to prevent premature JS doc comment termination

## 2025-10-26

### Candid 0.10.20

* Non-breaking changes:
  + fix: subtyping and coercion rules for optional types
  + fix: coercion of values into nested optional types
  + fix: values of types `reserved` at any context do not coerce into values of type `null`
  + fix: missing record fields of type `null` in the textual format are decoded into a default value

### candid_parser 0.2.3 & didc 0.5.3

* Non-breaking changes:
  + Rust binding: Sets `service_name` based on top level name config
  + Rust binding: Makes struct field and function names are more intuitive and predictable.
    - Rust binding convert identifiers into cases conforms to Rust naming convention.
        Since `didc` v0.5, some identifiers started to be renamed. E.g. struct field `amount_e8s` was renamed to `amount_e_8_s`.
        Now, field name like `amount_e8s` won't be renamed.
    - Please check `to_identifier_case()` in [rust/candid_parser/src/bindings/rust/identifier.rs](rust/candid_parser/src/bindings/rust/identifier.rs) for more details.
    - Note: different identifiers might be converted to the same one, potentially causing naming conflicts.
        If this happens, you'll need to use the [Type Selector Config](spec/Type-selector.md) to specify custom names.
 
## 2025-10-02

### candid_parser 0.2.2

* Non-breaking changes:
  + fix: ignore inline comments or separated by newlines

### didc 0.5.2

* Non-breaking changes:
  + fix: ignore inline comments or separated by newlines

## 2025-09-15

### Candid 0.10.19

* Non-breaking changes:
  + Fixes a compatibility issue with `serde` v1.0.220 and later.

## 2025-09-03

### Candid 0.10.18

* Non-breaking changes:
  + Implement `serde::Serialize` and `PartialOrd`, `Ord`, `Hash` for the `Reserved` type.

## 2025-08-04

### Candid 0.10.17

* Non-breaking changes:
  + Fixes a regression in pretty printing when concatenating an empty list of documents

## 2025-07-29

### Candid 0.10.16

* Non-breaking changes:
  + Makes the warning message for the special opt subtyping rule more explicit in the `candid::types::subtype::subtype` and `candid::types::subtype::subtype_with_config` functions.
  + Added `pp_label_raw` in `pretty::candid` module.

### candid_parser 0.2.1

* Breaking changes:
  + The `candid_parser::types` module has been renamed to `candid_parser::syntax`.

* Non-breaking changes:
  + Supports collecting line comments as doc comments in the following cases:
    - above services:
      ```
      // This is a valid doc comment for the service
      service : {
        greet : (text) -> (text);
      }
      ```
    - above actor methods:
      ```
      service : {
        // This is a valid doc comment for greet
        greet : (text) -> (text);
      }
      ```
    - above type declarations:
      ```
      // This is a valid doc comment for type A
      type A = record {
        my_field : text;
      };
      ```
    - above record and variant fields:
      ```
      type A = record {
        // This is a valid doc comment for my_field
        my_field : text;
      };

      type B = record {
        // This is a valid doc comment for nat element
        nat;
        text;
      }

      type C = variant {
        // This is a valid doc comment for my_variant_field
        my_variant_field : nat;
      };
      ```
  + Adds the `IDLMergedProg` struct, used to collect the syntax types when parsing Candid declarations.
  + Supports reflecting doc comments from Candid declarations to the generated bindings. To enable this feature, we had to change the following:
    - The `candid_parser::bindings::motoko::compile` function now takes an additional `&IDLMergedProg` parameter.
    - The `candid_parser::bindings::rust::compile` function now takes an additional `&IDLMergedProg` parameter.
    - The `candid_parser::bindings::typescript::compile` function now takes an additional `&IDLMergedProg` parameter.
    - The `candid::pretty::syntax` module has been added. It exposes the `pretty_print` function, which is used to pretty print the `IDLMergedProg` struct. The behavior is similar to the already existing `candid::pretty::candid::compile` function, but uses the syntax types instead of the candid types.
  + Supports reflecting doc comments from Rust canister methods to the Candid generated bindings. Example:
    ```rust
    /// Doc comment for greet,
    /// even on multiple lines
    #[candid_method(query)]
    fn greet(name: &str) -> String {
      format!("Hello, {name}!")
    }
    ```
    The generated Candid bindings will then look like this:
    ```candid
    service : {
      // Doc comment for greet,
      // even on multiple lines
      greet : (text) -> (text);
    }
    ```

    To support this feature, hhe following have been added:
    - `candid::pretty::candid::DocComments` struct, which is used to collect doc comments from Rust canister methods, in the `candid_derive::export_service` macro.
    - `candid::pretty::candid::compile_with_docs` function, which takes a `&DocComments` parameter.

### candid_derive 0.10.16

* Starting this release, candid_derive is versioned in lockstep with candid.
* Keeps argument names for Rust functions.

### didc 0.5.0

* Breaking changes:
  + The `didc test` subcommand has been removed.

### candiff

The source code of this tool has been removed, as it was deprecated in [PR#405](https://github.com/dfinity/candid/pull/405).

## 2025-05-15

### Candid 0.10.14

* Add a series of decoder functions which provide convenience for ic-cdk macros usage.

## 2025-01-22

### Candid 0.10.13

* Add `ArgumentEncoder::encode_ref`, `utils::{write_args, encode_args}` that don't consume the value when encoding.

## 2025-01-15

### Candid 0.10.12

* Implement `CandidType` for `std::marker::PhantomData`.

## 2024-12-10

### Candid 0.10.11

* Add `IDLBuilder.try_reserve_value_serializer_capacity()` to reserve capacity before serializing a large amount of data.

## 2024-05-03

### Candid 0.10.10

* Add `candid::MotokoResult` type. Use `motoko_result.into_result()` to convert the value into Rust result, and `rust_result.into()` to get Motoko result.

### candid_parser 0.2.0-beta

* Breaking changes:
  + Rewrite `configs` and `random` modules, adapting TOML format as the parser. `configs` module is no longer under a feature flag, and no longer depend on dhall.
  + Rewrite Rust bindgen to use the new `configs` module. Use `emit_bindgen` to generate type bindings, and use `output_handlebar` to provide a handlebar template for the generated module. `compile` function provides a default template. The generated file without config is exactly the same as before.
* Non-breaking changes:
  + `utils::check_rust_type` function to check if a Rust type implements the provided candid type.

## 2024-04-11

### Candid 0.10.5 -- 0.10.9

* Switch `HashMap` to `BTreeMap` in serialization and `T::ty()`. This leads to around 20% perf improvement for serializing complicated types.
* Disable memoization for unrolled types in serialization to save cycle cost. In some cases, type table can get slightly larger, but it's worth the trade off.
* Fix bug in `text_size`
* Fix decoding cost calculation overflow
* Fix length check in decoding principal type
* Implement `CandidType` for `serde_bytes::ByteArray`
* Add `pretty::candid::pp_init_args` function to pretty print init args

## 2024-02-27

### Candid 0.10.4

* Support `#[serde(rename = "")]` with arbitrary string.
* Fix a performance bug in the type table parsing.
* Allow setting decoding quota for deserialization with the following new functions: `candid::decode_args_with_config`, `candid::utils::decode_args_with_config_debug`, `candid::decode_one_with_config`, `candid::Decode!([config]; &bytes, T)`, `candid::Decode!(@Debug [config]; &bytes, T)`, `IDLArgs::from_bytes_with_types_with_config` and `IDLArgs::from_bytes_with_config`. The original decoding method remains to be non-metered.

### candid_parser 0.1.4

* Fix Typescript binding for init args.

## 2024-01-30

### Candid 0.10.3

* Fix parser when converting `vec { number }` into `blob` type.

### candid_parser 0.1.3

* Add Typescript binding for init args.

### Candid UI

* Fix HTTP header.
* Fix agent routing when running in remote environments.

## 2024-01-03

### Candid 0.10.2

* Fix display `IDLValue::Blob` to allow "\n\t" in ascii characters.

### candid_parser 0.1.2

* Add an "assist" feature. Given a type, construct Candid value in the terminal with interactive dialogue.

### didc 0.3.6

* Add `didc assist` command.
* Fix `didc decode --format blob`.

## 2023-12-15

### Candid 0.10.1

* Add `candid::types::value::try_from_candid_type` to convert Rust type to `IDLValue`.
* Display `IDLValue::Blob` in ascii character only when the whole blob are ascii characters.

### candid_parser 0.1.1

* Add `import service` in parser to allow merging services.

### ic_principal 0.1.1

* Export `PRINCIPAL_MAX_LENGTH` as a public constant.
* Make all dependencies optional.

### Candid UI

* Add II integration with URL parameter `ii` and `origin`.

## 2023-11-16 (Rust 0.10.0)

### Breaking changes

* The original `candid` crate is split into three crates:
  * `candid`: mainly for Candid data (de-)serialization.
    + `candid::bindings::candid` moves to `candid::pretty::candid`. `candid::pretty` moves to `candid::pretty::utils`. These modules are only available under feature flag `printer` (enabled by default).
    + `candid::{Int, Nat}` is only available under feature flag `bignum` (enabled by default). If this feature is not enabled, you can use `i128/u128` for `int/nat` type.
    + Remove operator for `i32` and `Nat`.
    + Add `IDLValue::Blob(Vec<u8>)` enum for efficient handling of blob value.
    + `candid::types::number::pp_num_str` moves to `candid::utils::pp_num_str`.
    + `candid::types::value` module is only availble under feature flag `value`.
    + `mute_warning` feature flag is removed, use `candid::types::subtype_with_config` instead.
  * `candid_parser`: used to be the `parser` and `bindings` module in `candid` crate.
    + Remove `FromStr` trait for `IDLArgs` and `IDLValue`. Use `parse_idl_args` and `parse_idl_value` respectively instead.
    + `TypeEnv.ast_to_type` becomes `candid_parser::typing::ast_to_type`.
    + `bindings::rust::Config` uses builder pattern.
    + `candid` is re-exported in `candid_parser::candid`.
    + `candid::*` is re-exported in `candid_parser`.
  * `ic_principal`: only for `Principal` and `PrincipalError`.

### Non-breaking changes

* Add `candid::types::subtype_with_config` to control the error reporting level of special opt rule.
* Add `Type.is_blob(env)` method to check if a type is a blob type.
* Fix TS binding for `variant {}`.

## Rust 0.9.9 -- 0.9.11

* Set different config values for `full_error_message` and `zero_sized_values` for Wasm and non-Wasm target.
* Fix subtyping error message for empty type.
* Remove name duplication check in `candid_method` to avoid errors on certain IDEs.
* Improvements in Candid UI
  + Add II button, thanks to @Web3NL.
  + Support streaming download of profiling data.

## 2023-09-27

### Rust 0.9.8

* Implement `CandidType` for `std::cmp::Reverse`.
* Rust codegen: add `pub` for struct fields.
* Fix `merge_init_types` and `instantiate_candid` when the main actor refers to a variable.

### Candid UI

* Draw flamegraph for canister upgrade
* Upstream fix from `merge_init_types`

## Rust 0.9.7

* Add `utils::merge_init_args` to parse and merge `candid:args` metadata, and add the same endpoint in Candid UI.
* Add `record!` and `variant!` macro to generate record and variant type AST.
* Allow trailing comma in `func!` macro.
* Add `minize_error_message` to `IDLDeserialize::Config`.

## 2023-09-05 (Rust 0.9.6)

* Improve Rust binding generation: 1) Fix generated code for agent; 2) Generated names conform to Rust convention: Pascal case for type names and enum tags; snake case for function names.
* Fix a bug when deriving empty struct/tuple enum tag, e.g., `#[derive(CandidType)] enum T { A{}, B() }`.
* Add `IDLDeserialize::new_with_config` to control deserializer behavior. For now, you can only bound the size of zero sized values.

## 2023-07-25 (Rust 0.9.2--0.9.5)

* Fix error message for `subtype::equal` to report the correct missing label.
* Recover subtype error from custom deserializer. This fixes some custom types for not applying special opt rule.
* Fix Candid UI to support composite query.
* Internally, move away from `BigInt::try_into` to allow more build targets, e.g. WASI and iOS.
* Spec change: allow `record {} <: record {null}`.
* Fix length counting of zero sized values.
* Remove `arc_type` feature.

## 2023-07-11

### Rust (0.9.1)

* `utils::service_equal` to check if two service are structurally equal under variable renaming.
* `utils::instantiate_candid` to generate metadata from did file: separate init args, flatten imports. For now, comments in the original did file is not preserved.
* `impl From<Func/Service>` trait for `define_function/define_service` macros.
* Make `bindings::candid::pp_args` a public method.
* Bump dependencies, notably `pretty`, `logos` and `syn`.

### Candid UI

* Bump agent-js to fix the new response code change
* Bump candid to 0.9

### didc

* Add a strict mode for `didc check` which checks for structural equality instead of backward compatibility.

## 2023-06-30 (Rust 0.9.0)

### Breaking changes:

* Deserializer only checks subtyping for reference types, fully conforming to Candid spec 1.4. You can now decode `opt variant` even if the variant tags are not the same, allowing upgrading variant types without breaking the client code.
* The old `candid::Type` is now `candid::TypeInner`, and `Type` is a newtype of `Rc<TypeInner>`. This change significantly improves deserialization performance (25% -- 50% improvements)
* `candid::parser` module is only available under feature flag `"parser"`. This significantly cuts down compilation time and Wasm binary size
* Disable the use of `candid::Func` and `candid::Service` to avoid footguns. Use `define_function!` and `define_service!` macro instead
* `candid::parser::typing::TypeEnv` moved to `candid::types::TypeEnv`. Use of `candid::TypeEnv` is not affected
* `candid::parser::types::FuncMode` moved to `candid::types::FuncMode`
* `candid::parser::value` moved to `candid::types::value`
* `candid::parser::pretty` moved to `candid::bindings::candid::value`
* Deprecate `ToDoc` trait for pretty printing `IDLProg`, use `candid::bindings::candid` module instead
* Deprecate `candid::codegen`, use `candid::bindings` instead
* In `candid::bindings::rust`, there is a `Config` struct to control how Rust bindings are generated

### Non-breaking changes:

* Macros for constructing type AST nodes: `service!`, `func!` and `field!`
* Support future types
* Bound recursion depth in deserialization for non-Wasm target (Wasm canister doesn't have a specified C ABI, and runs in a sandbox. It's okay to stack overflow)
* Limit the size of vec null/reversed in deserialization
* `Nat` serialization for JSON and CBOR
* Support custom candid path for `export_service!`
* Support `composite_query` function annotation

## 2022-11-17 (Rust 0.8.3 -- 0.8.4)

* Bug fix in TS bindings
* Pretty print numbers

## 2022-10-06 (Rust 0.8.2)

* Downgrade `serde_dhall` for license issue.

## 2022-10-04 (Rust 0.8.1)

* Fix: missing impl serde traits for `Principal`

## 2022-09-27 (Rust 0.8.0)

* Move `Principal` into this crate, no more re-export `ic-types`

## 2022-09-22 (Rust 0.7.17)

* Bump `ic-types` to `0.5` (fixing `lookup_path` for hash trees)

## 2022-08-09 (Rust 0.7.16)

* Implement `CandidType` for `Rc` and `Arc`
* Fix TS binding for TypedArray
* Fix float tokenizer
* Derive `Serialize` for `Int` and `Nat`

## 2022-07-13

### Rust (0.7.15)

* Fix parser: underscore for hexnum; semicolon at the EOF
* Fix semicolon in Rust binding
* Derive `Copy`, `Eq`, `Default` for `Reserved`
* Bump `ic-types` to `0.4`

### Candid UI

* Fetch did file from canister metadata
* Deprecate `localhost/_/candid` endpoint
* Fetch name section from metadata (instrumented code)
* Bug fix for encoding `vec nat8` types
* Disable profiler for query methods

## 2022-03-30 (Rust 0.7.11 -- 0.7.14)

* Update service methods in TS bindings to use ActorMethod, the type used by agent-js's Actor class
* Infer the type of `vec {}` to `vec empty` to satisfy subtype checking
* Expose more internal structures

## 2022-01-06 (Rust 0.7.10)

* Bump ic-types to 0.3
* `candid::utils::service_compatible` to check for upgrade compatibility of two service types

## 2021-12-20 

### Rust (0.7.9)

* Generate Rust binding from Candid file (experimental)
* Ignore init args for subtype checking
* Pretty print text value with escape_debug
* More visitors for Nat and Int type

### Candid UI

* Flamegraph when profiling feature is enabled

## 2021-09-30 (Rust 0.7.8)

* Fix `subtype` function to take only one env. To check subtyping from two did files, use `env.merge_type(env2, ty2)` to merge the env and rename variable names.

## 2021-09-09

* Release ARM binary for `didc`
* Refine the spec for opt rules

## 2021-08-17

### Rust (0.7.5 -- 0.7.7)

* Support import when parsing did files with `check_file` function 
* Fix TypeScript binding for reference types

### Candid UI

* Report profiling info when `__get_cycles` method is available
* Add binding generation and subtype checking for Candid UI canister

## 2021-07-07 (Rust 0.7.2 -- 0.7.4)

* Update TypeScript binding to better integrate with dfx
* Set `is_human_readable` to false in Deserializer

## 2021-06-30 (Rust 0.7.1)

* Update JS binding to use `Principal` from `@dfinity/principal`
* Add `#[candid_path("path_to_candid")]` helper attribute to the candid derive macro
* Update `ic-types` to 0.2.0

## 2021-06-03 

### Spec

* Update spec to introduce subtyping check in deserialization [#168](https://github.com/dfinity/candid/pull/168)
* Coq proof for subtype check
* Update test suite to conform with the new spec

### Rust (0.7.0)

#### Breaking changes

* Require full subtype checking in deserialization. This removes undefined behavior when trying to decode
  variant and empty vector at types that are not supertype of the wire type.
* Deserialization requires both `Deserialize` and `CandidType` trait.
* `de::ArgumentDecoder`, `ser::ArgumentEncoder` moved to `utils::{ArgumentDecoder, ArgumentEncoder}`.
* `types::subtype` returns `Result<()>` instead of `bool` for better error message.
* Disable subtyping conversion for opt rules in `IDLValue.annotate_type`.
* Display type annotations for number types.

#### Non-breaking changes

* Better error messages in deserialization
* Remove unnessary `reqwest` dependency
* Implement CandidType for `str`

### Tools

* `didc bind` to support Motoko bindings
* `didc hash` to compute hash of a field name
* `didc decode` can decode blob format
* Candid UI canister

## 2021-04-07 (Rust 0.6.19 -- 0.6.21)

* Fix a bug for serializing recursive values in Rust CDK [#210](https://github.com/dfinity/candid/pull/210)
* Use BigInt in JS/TS binding
* Fix TypeScript binding for tuple
* Rust support for Func and Service value

## 2021-03-17 

### Rust (0.6.18)

* `#[candid_method(init)]` to support init arguments in service actor
* Subtyping check for Candid types
* Handle subtyping for `reserved` and `int` in decoding

### Other

* Benchmark for Rust library with criterion
* `didc check` and `didc subtype` command to check for subtyping
* Conditional running CI for Coq or Rust library

## 2021-03-04 (Rust 0.6.17)

* Support `serde_bytes` for efficient handling of `&[u8]` and `Vec<u8>`

## 2021-02-11

### Rust (0.6.16)

* Typescript binding for Candid
* Support more native Rust types: Path, PathBuf, VecDeque, LinkedList, BinaryHeap, Cow, Cell, RefCell

### Other

* Documentation for type mapping and howto section
* `didc bind` to generate typescript binding

## 2021-02-01

### Rust (0.6.14 -- 0.6.15)

* Generate random Candid values
* Sort method names lexicographically

### Other

* Candid user guide
* More Coq proof for MiniCandid
* `didc random` command and an experimental config file

## 2021-01-12 (Rust 0.6.13)

* Better pretty printer for Candid value

## 2021-01-06

### Rust (0.6.12)

* Support reference types
* Support more native Rust types: HashMap, HashSet, BTreeMap, BTreeSet, i128, u128
* Bug fix for empty record detection when deserializing to native Rust types

### Other

* Test suites for reference types
* `didc encode` supports outputing blob format

## 2020-12-07

### Spec

* Bug fix for opt subtyping
* Formalize definitions of IDL-soundness in Coq

### Rust (0.6.11)

* Support the opt subtyping rules
* Allow using Rust keyword as field label

### Tests

* Add opt subtyping tests

## 2020-11-05

### Spec

* Rewrite description of deserialization [#128](https://github.com/dfinity/candid/pull/128)

### Rust (0.6.9 -- 0.6.10)

* Add result getter for serializer
* Implement CandidType for std::time::SystemTime and Duration

## 2020-10-20

### Spec

* Add service initialization parameters [#88](https://github.com/dfinity/candid/pull/88)
* Reverse subtyping on records and variants [#110](https://github.com/dfinity/candid/pull/110)

### Rust (0.6.4 -- 0.6.8)

* Support service constructor
* Export `init` types in JS binding for service constructor
* Improve pretty-printing for Candid values: underscore for numerals, blob shorthand for `vec nat8`.
* Disable pretty-printing for large vectors.
* Add attribute `#[candid_method]` to derive Candid types for functions.
* Add a feature flag `cdk` to generate candid path specifically for Rust CDK.

### Tools

* Candid UI canister to render a web UI for all running canisters on the network.

## 2020-09-10 (Rust 0.6.2 -- 0.6.3)

* Fix a bug when decoding nested record values.

## 2020-09-10 (Rust 0.6.1)

* Add `encode_args` and `decode_args` functions to encode/decode sequence of arguments.

## 2020-09-02 (Rust 0.6.0)

* Use `ic-types` for Principal (breaking change)
* Support type annotations in parsing Candid values
* Support float e notation
* Support nested comments
* Pretty print decoded candid values
* New lexer using the `logos` crate
* Use `codespan-reporting` to report Rust-like parsing errors

## 2020-08-24

### Rust (0.5.3)

* Fix deserialization to validate type table and detect infinite loop in `type T = record { T }`
* Fix serialization for newtype struct
* Display trait for pretty printing `types::Type`

### Tests

* More test suites for prim and construct types
* Tools for emitting JavaScript tests from Candid test suites

## 2020-08-18

### Tools

* Publish `didc` and `candiff` binary in the release
* Generate JS tests from the Candid test suites

## 2020-08-14

### Spec

* No longer requires the shortest LEB128 number in deserialization [#79](https://github.com/dfinity/candid/pull/79)

### Rust 

* Parser improvements:
  + Floats in fractional number, no e-notation yet
  + Comments (no nested comments)
  + Blob shorthand for `vec nat8` value
  + Fix text parser to valiate utf-8 encoding
* Bounds check for bool and text
* Type annotation for reserved

### Tools

* Initial commit for didc and candiff tools
* Add Candid test suite
