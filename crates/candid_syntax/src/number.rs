//! What a number literal is at a numeric type (`lean/Spec/TextValues.md`, Section 5.3):
//! `intAt` in `lean/Candid/Text/Elaborate.lean`, and `roundLiteral` in
//! `lean/Candid/Float.lean`.
//!
//! The lexer keeps a literal's digits; only here, where the type is known, are they
//! converted. At an integer type of fixed width, a literal with more digits than any value
//! of the type has is out of range without being converted. At `nat` and `int` the digits
//! are bounded by [`Limits::digits`](crate::Limits::digits), since converting from decimal
//! takes time quadratic in them.
//!
//! A float literal, always decimal, is rounded once, directly to the target format, with
//! roundTiesToEven, by Rust's own parser, `f32::from_str` and `f64::from_str`, which rounds
//! correctly, directly to each format, in time linear in the digits, and decides a
//! magnitude far outside the format without multiplying it out. Nothing here rounds.

use alloc::format;
use alloc::string::String;
use core::str::FromStr;

use candid_types::Primitive;
use candid_value::{Float32, Float64, Int, Nat, Value};
use num_bigint::{BigInt, BigUint, Sign};

use crate::error::Rejection;
use crate::lex::{FloatLiteral, IntLiteral};

/// The digits that matter: without leading zeros. `""` is zero.
fn significant(digits: &str) -> &str {
    digits.trim_start_matches('0')
}

fn radix(hexadecimal: bool) -> u32 {
    if hexadecimal { 16 } else { 10 }
}

/// `digits`, at least one, in `radix`.
fn natural(digits: &str, radix: u32) -> BigUint {
    BigUint::parse_bytes(digits.as_bytes(), radix)
        .expect("the lexer keeps only digits of the radix")
}

/// The literal's value if it fits an `i128`, which every integer type of fixed width does.
/// `None` if it does not, so is out of range for all of them.
fn small(z: &IntLiteral) -> Option<i128> {
    let digits = significant(&z.digits);
    // 38 decimal or 31 hexadecimal digits are below 2^127.
    let longest = if z.hexadecimal { 31 } else { 38 };
    if digits.len() > longest {
        return None;
    }
    let magnitude = if digits.is_empty() {
        0
    } else {
        u128::from_str_radix(digits, radix(z.hexadecimal))
            .expect("the lexer keeps only digits of the radix")
    };
    let magnitude = i128::try_from(magnitude).expect("below 2^127");
    Some(if z.negative { -magnitude } else { magnitude })
}

/// An integer literal at the integer type `p`: `intAt`. `p` must be an integer type.
pub(crate) fn int_at(z: &IntLiteral, p: Primitive, digits: usize) -> Result<Value, Rejection> {
    let fixed = |f: fn(i128) -> Option<Value>| small(z).and_then(f).ok_or(Rejection::OutOfRange);
    match p {
        Primitive::Nat | Primitive::Int => {
            let significant = significant(&z.digits);
            if p == Primitive::Nat && z.negative && !significant.is_empty() {
                return Err(Rejection::OutOfRange);
            }
            if significant.len() > digits {
                return Err(Rejection::TooManyDigits);
            }
            let magnitude = if significant.is_empty() {
                BigUint::default()
            } else {
                natural(significant, radix(z.hexadecimal))
            };
            Ok(if p == Primitive::Nat {
                Value::Nat(Nat::from(magnitude))
            } else {
                let sign = if z.negative { Sign::Minus } else { Sign::Plus };
                Value::Int(Int::from(BigInt::from_biguint(sign, magnitude)))
            })
        }
        Primitive::Nat8 => fixed(|v| u8::try_from(v).ok().map(Value::Nat8)),
        Primitive::Nat16 => fixed(|v| u16::try_from(v).ok().map(Value::Nat16)),
        Primitive::Nat32 => fixed(|v| u32::try_from(v).ok().map(Value::Nat32)),
        Primitive::Nat64 => fixed(|v| u64::try_from(v).ok().map(Value::Nat64)),
        Primitive::Int8 => fixed(|v| i8::try_from(v).ok().map(Value::Int8)),
        Primitive::Int16 => fixed(|v| i16::try_from(v).ok().map(Value::Int16)),
        Primitive::Int32 => fixed(|v| i32::try_from(v).ok().map(Value::Int32)),
        Primitive::Int64 => fixed(|v| i64::try_from(v).ok().map(Value::Int64)),
        _ => Err(Rejection::NotOfType),
    }
}

/// Whether `p` is an integer type, at which an integer literal may elaborate.
pub(crate) fn is_integer(p: Primitive) -> bool {
    matches!(
        p,
        Primitive::Nat
            | Primitive::Int
            | Primitive::Nat8
            | Primitive::Nat16
            | Primitive::Nat32
            | Primitive::Nat64
            | Primitive::Int8
            | Primitive::Int16
            | Primitive::Int32
            | Primitive::Int64
    )
}

/// The decimal literal as text that Rust's parser reads as the same number: the
/// significant digits with the point after the first, and the exponent that goes with
/// them. An exponent past `±100,000`, where every format is infinity or zero, is written
/// as that bound, so the parser is never given one it might saturate.
fn decimal_text(x: &FloatLiteral) -> String {
    const BOUND: i64 = 100_000;
    let sign = if x.negative { "-" } else { "" };
    let digits = significant(&x.digits);
    if digits.is_empty() {
        return format!("{sign}0");
    }
    // The lexer's exponent is far from overflowing (`EXPONENT_CEILING`), and the digits
    // are no longer than the text.
    let exponent = (x.exponent + (digits.len() as i64 - 1)).clamp(-BOUND, BOUND);
    format!("{sign}{}.{}e{exponent}", &digits[..1], &digits[1..])
}

/// A float literal at `float32`.
pub(crate) fn float32(x: &FloatLiteral) -> Value {
    let f = f32::from_str(&decimal_text(x)).expect("Rust reads the text of a literal");
    Value::Float32(Float32::new(f))
}

/// A float literal at `float64`.
pub(crate) fn float64(x: &FloatLiteral) -> Value {
    let f = f64::from_str(&decimal_text(x)).expect("Rust reads the text of a literal");
    Value::Float64(Float64::new(f))
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use super::*;

    fn literal(negative: bool, digits: &str, exponent: i64) -> FloatLiteral {
        FloatLiteral {
            negative,
            digits: digits.to_string(),
            exponent,
        }
    }

    fn f64_of(x: &FloatLiteral) -> f64 {
        match float64(x) {
            Value::Float64(f) => f.get(),
            _ => unreachable!(),
        }
    }

    fn f32_of(x: &FloatLiteral) -> f32 {
        match float32(x) {
            Value::Float32(f) => f.get(),
            _ => unreachable!(),
        }
    }

    /// The text given to Rust's parser: the point after the first significant digit, and
    /// an exponent far past every format written as the bound.
    #[test]
    fn decimal_text_is_scientific() {
        assert_eq!(decimal_text(&literal(false, "00150", -3)), "1.50e-1");
        assert_eq!(decimal_text(&literal(true, "000", 7)), "-0");
        assert_eq!(decimal_text(&literal(false, "1", 1 << 62)), "1.e100000");
        assert_eq!(decimal_text(&literal(false, "1", -(1 << 62))), "1.e-100000");
        let ones = "1".repeat(100_000);
        assert_eq!(
            f64_of(&literal(false, &ones, -100_000)),
            0.111_111_111_111_111_1
        );
        assert_eq!(f64_of(&literal(false, "1", 999_999_999)), f64::INFINITY);
        assert_eq!(f64_of(&literal(false, "1", -999_999_999)), 0.0);
        let z = f64_of(&literal(true, "1", -400));
        assert_eq!(z.to_bits(), (-0.0f64).to_bits());
        let z = f32_of(&literal(true, "0", 0));
        assert_eq!(z.to_bits(), (-0.0f32).to_bits());
        // Rounded to float32 directly, not by way of float64: this is just above the
        // halfway point between two float32s, and rounding first to the nearest float64
        // would land on the halfway point and then on the even one, below.
        let x = literal(false, "1000000059604644775390625000000001", -33);
        assert_eq!(f32_of(&x), 1.0000001);
    }

    #[test]
    fn digits_are_bounded() {
        let long = "1".repeat(101);
        // Leading zeros do not count.
        let padded = format!("{}1", "0".repeat(1000));
        let z = |d: &str| IntLiteral {
            negative: false,
            signed: false,
            hexadecimal: false,
            digits: d.to_string(),
        };
        assert_eq!(
            int_at(&z(&long), Primitive::Nat, 100),
            Err(Rejection::TooManyDigits)
        );
        assert!(int_at(&z(&padded), Primitive::Nat, 100).is_ok());
        assert_eq!(
            int_at(&z(&long), Primitive::Nat64, 100),
            Err(Rejection::OutOfRange)
        );
    }
}
