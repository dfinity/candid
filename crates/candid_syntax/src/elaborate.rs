//! Elaboration: what an expression means at a type (`lean/Spec/TextValues.md`, Section 5).
//! A transcription of `lean/Candid/Text/Elaborate.lean`.
//!
//! [`elaborate`] is the rule `e ⇐ t ⇝ v`. It recurses on the expression, so it terminates
//! whatever the type graph, and goes no deeper than the parse did: a recursive type is
//! unfolded only as far as the expression goes.
//!
//! **Annotations** carry a type of their own. It is flattened into a table of its own
//! ([`annotation`]), checked for well-formedness, and compared with the expected type by
//! [`is_equivalent`]; the expression inside is then elaborated in the annotation's table.
//!
//! **Well-annotated** expressions (Section 5.1) are checked by [`check_annotations`],
//! first, as in the model: every annotation must hold, even one that elaboration ignores --
//! inside a field the type does not have, at `reserved`, or in an argument past the types.
//!
//! The model's `wellAnnotated` elaborates each annotation's expression, then looks for
//! annotations inside it again, so text with annotations nested `d` deep is elaborated `d`
//! times: with the default depth, 256 times over. Here [`elaborate`] checks the annotations
//! in what it ignores itself, so that elaborating an expression checks every annotation in
//! it, and [`check_annotations`] need not look inside an annotation it has elaborated. Each
//! pass reads each expression once, and the answer is the model's: an annotation
//! elaboration reaches holds if elaboration succeeds, and one it does not reach is checked
//! where it is ignored.

use alloc::boxed::Box;
use alloc::vec::Vec;

use candid_types::{Composite, FieldId, Primitive, Slot, TypeTable, is_equivalent};
use candid_value::{Record, Value};

use crate::error::{ReadError, Rejection, Span};
use crate::expression::{Expression, ExpressionKind};
use crate::interface::annotation;
use crate::number::{float32, float64, int_at, is_integer};

/// `null <: t`: `null`, `reserved` and the options.
fn accepts_null(table: &TypeTable, t: Slot) -> bool {
    match t {
        Slot::Primitive(p) => matches!(p, Primitive::Null | Primitive::Reserved),
        Slot::Ref(r) => matches!(table.lookup(r), Some(Composite::Opt(_))),
    }
}

/// The type of field `id`. A checked table's fields are in order of id.
fn field_at(fields: &[(FieldId, Slot)], id: FieldId) -> Option<Slot> {
    fields
        .binary_search_by_key(&id, |&(f, _)| f)
        .ok()
        .map(|i| fields[i].1)
}

/// `e ⇐ t ⇝ v`, for `t` in `table`. `digits` is [`Limits::digits`](crate::Limits::digits).
pub(crate) fn elaborate(
    table: &TypeTable,
    e: &Expression,
    t: Slot,
    digits: usize,
) -> Result<Value, ReadError> {
    use ExpressionKind as E;
    let reject = |rejection| ReadError::new(e.span, rejection);
    if let E::Annotated(inner, written) = &e.kind {
        let (own, s) = annotation(written)?;
        let left = own.root(s).expect("an annotation's root resolves");
        let equivalent = table
            .root(t)
            .is_some_and(|right| is_equivalent(left, right));
        if !equivalent {
            return Err(reject(Rejection::NotEquivalent));
        }
        return elaborate(&own, inner, s, digits);
    }
    match (&e.kind, t) {
        (_, Slot::Primitive(Primitive::Reserved)) => {
            check_annotations(e, digits)?;
            Ok(Value::Null)
        }
        (E::Int(z), Slot::Primitive(p)) if is_integer(p) => int_at(z, p, digits).map_err(reject),
        (E::Float(x), Slot::Primitive(Primitive::Float32)) => Ok(float32(x)),
        (E::Float(x), Slot::Primitive(Primitive::Float64)) => Ok(float64(x)),
        (E::Text(bytes), Slot::Primitive(Primitive::Text)) => {
            alloc::string::String::from_utf8(bytes.clone())
                .map(Value::Text)
                .map_err(|_| reject(Rejection::NotUtf8))
        }
        (E::Bool(b), Slot::Primitive(Primitive::Bool)) => Ok(Value::Bool(*b)),
        (E::Null, Slot::Primitive(Primitive::Null)) => Ok(Value::Null),
        (E::Principal(p), Slot::Primitive(Primitive::Principal)) => Ok(Value::Principal(p.clone())),
        (kind, Slot::Ref(r)) => match (kind, table.lookup(r)) {
            (E::Null, Some(Composite::Opt(_))) => Ok(Value::Null),
            (E::Opt(e), Some(Composite::Opt(t))) => {
                Ok(Value::Opt(Box::new(elaborate(table, e, *t, digits)?)))
            }
            (E::Vec(es), Some(Composite::Vec(t))) => Ok(Value::Vec(
                es.iter()
                    .map(|e| elaborate(table, e, *t, digits))
                    .collect::<Result<_, _>>()?,
            )),
            (E::Blob(bytes), Some(Composite::Vec(Slot::Primitive(Primitive::Nat8)))) => {
                Ok(Value::Blob(bytes.clone()))
            }
            (E::Record(fields), Some(Composite::Record(types))) => {
                record(table, fields, types, e.span, digits)
            }
            (E::Variant(id, e), Some(Composite::Variant(types))) => {
                let Some(t) = field_at(types, *id) else {
                    return Err(reject(Rejection::UnknownAlternative(*id)));
                };
                Ok(Value::Variant(
                    *id,
                    Box::new(elaborate(table, e, t, digits)?),
                ))
            }
            (E::Service(p), Some(Composite::Service(_))) => Ok(Value::Service(p.clone())),
            (E::Func(p, m), Some(Composite::Func { .. })) => Ok(Value::Func(p.clone(), m.clone())),
            _ => Err(reject(Rejection::NotOfType)),
        },
        _ => Err(reject(Rejection::NotOfType)),
    }
}

/// A record expression at a record type: the fields the type has, elaborated in the order
/// written; the others ignored, but for their annotations; then each field of the type the expression lacks, `null`
/// if its type accepts it.
fn record(
    table: &TypeTable,
    fields: &[(FieldId, Expression)],
    types: &[(FieldId, Slot)],
    span: Span,
    digits: usize,
) -> Result<Value, ReadError> {
    let mut values = Vec::with_capacity(types.len());
    for (id, e) in fields {
        match field_at(types, *id) {
            Some(t) => values.push((*id, elaborate(table, e, t, digits)?)),
            None => check_annotations(e, digits)?,
        }
    }
    let mut given: Vec<FieldId> = fields.iter().map(|&(id, _)| id).collect();
    given.sort_unstable();
    for &(id, t) in types {
        if given.binary_search(&id).is_ok() {
            continue;
        }
        if !accepts_null(table, t) {
            return Err(ReadError::new(span, Rejection::MissingField(id)));
        }
        values.push((id, Value::Null));
    }
    Ok(Value::Record(
        Record::from_fields(values).expect("a record expression's ids are distinct"),
    ))
}

/// Every annotation in the expression holds (Section 5.1): `wellAnnotated`. An
/// annotation holds if its expression elaborates at its type, which checks every annotation
/// inside it too.
pub(crate) fn check_annotations(e: &Expression, digits: usize) -> Result<(), ReadError> {
    use ExpressionKind as E;
    match &e.kind {
        E::Annotated(inner, written) => {
            let (own, s) = annotation(written)?;
            elaborate(&own, inner, s, digits).map(drop)
        }
        E::Opt(e) | E::Variant(_, e) => check_annotations(e, digits),
        E::Vec(es) => es.iter().try_for_each(|e| check_annotations(e, digits)),
        E::Record(fields) => fields
            .iter()
            .try_for_each(|(_, e)| check_annotations(e, digits)),
        E::Int(_)
        | E::Float(_)
        | E::Text(_)
        | E::Bool(_)
        | E::Null
        | E::Blob(_)
        | E::Principal(_)
        | E::Service(_)
        | E::Func(..) => Ok(()),
    }
}

/// Arguments at their types, position by position (Section 5.9): `elaborateArguments`.
/// Every argument must be well-annotated, first. Arguments beyond the types are then
/// ignored, and types beyond the arguments must accept `null`; such a missing argument is
/// rejected at `span`, the argument list's.
pub(crate) fn elaborate_arguments(
    table: &TypeTable,
    arguments: &[Expression],
    types: &[Slot],
    span: Span,
    digits: usize,
) -> Result<Vec<Value>, ReadError> {
    for e in arguments {
        check_annotations(e, digits)?;
    }
    types
        .iter()
        .enumerate()
        .map(|(i, &t)| match arguments.get(i) {
            Some(e) => elaborate(table, e, t, digits),
            None if accepts_null(table, t) => Ok(Value::Null),
            None => Err(ReadError::new(span, Rejection::MissingArgument(i))),
        })
        .collect()
}
