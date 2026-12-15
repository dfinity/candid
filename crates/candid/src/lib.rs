//! Candid for Rust types: the crate a canister or a client depends on.
//!
//! A Rust type has a Candid type through [`CandidType`], which adds it to a
//! [`TypeBuilder`] the caller owns: there is no global state, so a type's table does not
//! depend on what was derived before it. Its values go in and out of a message through
//! `candid_binary`'s `Encode` and `Decode`, which this crate re-exports.
//!
//! The Rust types with a Candid type here:
//!
//! | Rust | Candid |
//! |---|---|
//! | `()` | `null` |
//! | `bool` | `bool` |
//! | `u8`, `u16`, `u32`, `u64` | `nat8`, `nat16`, `nat32`, `nat64` |
//! | `i8`, `i16`, `i32`, `i64` | `int8`, `int16`, `int32`, `int64` |
//! | `f32`, `f64` | `float32`, `float64` |
//! | `u128`, `i128` | `nat`, `int` |
//! | `usize`, `isize` | `nat64`, `int64`, whatever the target |
//! | `str`, `String` | `text` |
//! | [`Nat`], [`Int`] | `nat`, `int` |
//! | [`Principal`] | `principal` |
//! | `Option<T>` | `opt T` |
//! | `[T]`, `Vec<T>` | `vec T` |
//! | `Box<T>`, `&T` | `T` |
//! | `(A, B, ...)`, up to 16 | `record { 0 : A; 1 : B; ... }` |
//!
//! A blob is `Vec<u8>` or `&[u8]`, which is `vec nat8`, read and written in one step.
//!
//! `u128` and `i128` hold only some of their type's values, and so do `usize` and `isize`
//! on wasm32. A message with a value one cannot hold is rejected
//! ([`candid_binary::Rejection::OutOfRange`]): never read as another value, and never as a
//! failure, which an enclosing `opt` would make `null`.
//!
//! A struct or an enum has a Candid type through `#[derive(CandidType)]`: see
//! [`CandidType`](derive@CandidType) for what it makes of each shape of type.
//!
//! ```
//! use candid::{CandidType, Nat};
//!
//! /// `record { id : nat; name : text; tags : vec text }`
//! #[derive(CandidType)]
//! struct Profile {
//!     id: Nat,
//!     #[candid(rename = "name")]
//!     display_name: String,
//!     tags: Vec<String>,
//! }
//!
//! /// `variant { active; suspended : text }`
//! #[derive(CandidType)]
//! enum Status {
//!     #[candid(rename = "active")]
//!     Active,
//!     #[candid(rename = "suspended")]
//!     Suspended(String),
//! }
//! ```
//!
//! The derive rejects what has no Candid type, or no one type. Two fields with one id:
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! struct Twice {
//!     a: u8,
//!     #[candid(rename = "a")]
//!     b: u8,
//! }
//! ```
//!
//! Two variants with one id:
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! enum Twice {
//!     A,
//!     #[candid(rename = "A")]
//!     B,
//! }
//! ```
//!
//! An attribute it does not know, or one where it does not apply:
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! struct Skipped {
//!     #[candid(skip)]
//!     a: u8,
//! }
//! ```
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! #[candid(rename = "Other")]
//! struct Renamed {
//!     a: u8,
//! }
//! ```
//!
//! A rename that would do nothing, on the one field of a newtype:
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! struct Id(#[candid(rename = "id")] u64);
//! ```
//!
//! A union, and a const generic parameter:
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! union Either {
//!     a: u8,
//!     b: i8,
//! }
//! ```
//!
//! ```compile_fail
//! #[derive(candid::CandidType)]
//! struct Fixed<const N: usize> {
//!     a: u8,
//! }
//! ```
//!
//! A constant where the type is defined, named as the derive's local for a field is --
//! `__field` and the field's position:
//!
//! ```compile_fail
//! #![allow(non_upper_case_globals)]
//! const __field0: u8 = 5;
//!
//! #[derive(candid::CandidType)]
//! struct Fields {
//!     a: u8,
//! }
//! ```
//!
//! A hand-written [`CandidType`], [`Encode`] or [`Decode`] needs the other items here: the
//! builder and its [`Slot`]s and [`Composite`]s, and the readers and writers of values.
//! The derive's code names the same items, and no others.
//!
//! A message is a list of arguments, which is a tuple here ([`ArgumentList`]): `()` is
//! none, `(T,)` is one. [`encode_arguments`] writes one and [`decode_arguments`] reads
//! one, building the tuple's types for that one message. A canister keeps
//! [`ArgumentTypes`] instead, built once for each list of its methods, so that a message
//! costs only its values:
//!
//! ```
//! use candid::{decode_arguments, encode_arguments, ArgumentError};
//!
//! let bytes = encode_arguments(&(5u8, "five"))?;
//! // The second argument is read as an `Option`, and the third, which the message does
//! // not have, is `null`.
//! let (n, text, more): (u8, Option<String>, Option<u8>) = decode_arguments(&bytes)?;
//! assert_eq!((n, text.as_deref(), more), (5, Some("five"), None));
//!
//! // A `text` does not coerce to a `nat8`, and the error says which argument it is.
//! let wrong: Result<(u8, u8), _> = decode_arguments(&bytes);
//! assert_eq!(wrong, Err(ArgumentError::DoesNotCoerce { argument: 1 }));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! No serde.

mod arguments;
mod candid_type;
mod type_builder;

pub use arguments::{
    ArgumentError, ArgumentList, ArgumentTypes, DecodeArgumentList, decode_arguments,
    encode_arguments,
};
pub use candid_binary::{
    Decode, DecodeError, DecodeOwned, Decoder, Encode, EncodeError, Encoder, Header, Limits,
    RecordReader, RecordWriter, ValueReader, ValueWriter, VecWriter, WrittenHeader,
};
pub use candid_derive::CandidType;
pub use candid_type::CandidType;
pub use candid_types::{Composite, FieldId, Slot};
pub use candid_value::{Int, Nat, Principal, Value};
pub use type_builder::{TypeBuilder, TypeIdentity, TypeKey};
