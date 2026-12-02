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
//! Still to come: the derive, and encoding and decoding an argument list.
//!
//! No serde.

mod candid_type;
mod type_builder;

pub use candid_binary::{Decode, Encode};
pub use candid_type::CandidType;
pub use candid_value::{Int, Nat, Principal, Value};
pub use type_builder::{TypeBuilder, TypeKey};
