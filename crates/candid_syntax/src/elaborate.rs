//! Elaboration: what an expression means at a type (`lean/Spec/TextValues.md`, Section 5).
//! A transcription of `lean/Candid/Text/Elaborate.lean`.
//!
//! [`Elaborator::elaborate`] is the rule `e ⇐ t ⇝ v`. It recurses on the expression, so it terminates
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
//! times: with the default depth, 256 times over. Here elaboration checks the annotations
//! in what it ignores itself, so that elaborating an expression checks every annotation in
//! it, and [`check_annotations`] need not look inside an annotation it has elaborated. Each
//! pass reads each expression once, and the answer is the model's: an annotation
//! elaboration reaches holds if elaboration succeeds, and one it does not reach is checked
//! where it is ignored.
//!
//! Checking an annotation builds no value ([`Mode::Check`]), and a record expression is
//! checked against the fields its type requires, found once for each type, so that what an
//! ignored annotation costs is bounded by the text, not by the text times its types.

use alloc::boxed::Box;
use alloc::vec::Vec;

use candid_types::{Composite, FieldId, Primitive, Slot, TypeRef, TypeTable, is_equivalent};
use candid_value::{Record, Value};

use crate::Limits;
use crate::error::{ReadError, Rejection, Span};
use crate::expression::{Expression, ExpressionKind};
use crate::interface::annotation;
use crate::number::{float32, float64, int_at, is_integer};

/// `null <: t`: `null`, `reserved` and the options.
pub(crate) fn accepts_null(table: &TypeTable, t: Slot) -> bool {
    match t {
        Slot::Primitive(p) => matches!(p, Primitive::Null | Primitive::Reserved),
        Slot::Ref(r) => matches!(table.lookup(r), Some(Composite::Opt(_))),
    }
}

/// The type of field `id`. A checked table's fields are in order of id.
pub(crate) fn field_at(fields: &[(FieldId, Slot)], id: FieldId) -> Option<Slot> {
    fields
        .binary_search_by_key(&id, |&(f, _)| f)
        .ok()
        .map(|i| fields[i].1)
}

/// Whether elaboration builds the value, or only checks that there is one. An annotation
/// that elaboration ignores is checked, and its value would be thrown away: building it
/// could take memory the product of two sizes in the text -- a vector of `record {}` under
/// an annotation of a record type with as many optional fields -- where checking takes
/// none.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Build,
    Check,
}

/// Elaboration at the types of one table. `digits` is [`Limits::digits`](crate::Limits::digits).
struct Elaborator<'a> {
    table: &'a TypeTable,
    digits: usize,
    /// How many more values may be built: what is left of
    /// [`Limits::values`](crate::Limits::values). Checking builds none.
    values: u64,
    /// For each record type reached so far, by index, the ids of its fields that do not
    /// accept `null`, in order: what a record expression must give. Computed once for each
    /// type, so that a record expression costs what it gives, not what its type has.
    required: Vec<Option<Vec<FieldId>>>,
}

impl<'a> Elaborator<'a> {
    fn new(table: &'a TypeTable, digits: usize, values: u64) -> Self {
        Elaborator {
            table,
            digits,
            values,
            required: Vec::new(),
        }
    }

    /// Count `n` values about to be built, at `span`, when building.
    fn count(&mut self, n: u64, span: Span, mode: Mode) -> Result<(), ReadError> {
        if mode == Mode::Check {
            return Ok(());
        }
        self.values = self
            .values
            .checked_sub(n)
            .ok_or_else(|| ReadError::new(span, Rejection::TooManyValues))?;
        Ok(())
    }

    /// `e ⇐ t ⇝ v`, for `t` in the table: `Some(v)` when building, `None` when checking.
    fn elaborate(
        &mut self,
        e: &Expression,
        t: Slot,
        mode: Mode,
    ) -> Result<Option<Value>, ReadError> {
        use ExpressionKind as E;
        let reject = |rejection| ReadError::new(e.span, rejection);
        let built = |v: Value| (mode == Mode::Build).then_some(v);
        if let E::Annotated(inner, written) = &e.kind {
            let (own, s) = annotation(written)?;
            let left = own.root(s).expect("an annotation's root resolves");
            let equivalent = self
                .table
                .root(t)
                .is_some_and(|right| is_equivalent(left, right));
            if !equivalent {
                return Err(reject(Rejection::NotEquivalent));
            }
            let mut annotated = Elaborator::new(&own, self.digits, self.values);
            let value = annotated.elaborate(inner, s, mode);
            self.values = annotated.values;
            return value;
        }
        self.count(1, e.span, mode)?;
        let table = self.table;
        match (&e.kind, t) {
            (_, Slot::Primitive(Primitive::Reserved)) => {
                check_annotations(e, self.digits)?;
                Ok(built(Value::Null))
            }
            (E::Int(z), Slot::Primitive(p)) if is_integer(p) => {
                int_at(z, p, self.digits).map(built).map_err(reject)
            }
            (E::Float(x), Slot::Primitive(Primitive::Float32)) => Ok(built(float32(x))),
            (E::Float(x), Slot::Primitive(Primitive::Float64)) => Ok(built(float64(x))),
            (E::Text(bytes), Slot::Primitive(Primitive::Text)) => {
                let text = core::str::from_utf8(bytes).map_err(|_| reject(Rejection::NotUtf8))?;
                Ok(built(Value::Text(text.into())))
            }
            (E::Bool(b), Slot::Primitive(Primitive::Bool)) => Ok(built(Value::Bool(*b))),
            (E::Null, Slot::Primitive(Primitive::Null)) => Ok(built(Value::Null)),
            (E::Principal(p), Slot::Primitive(Primitive::Principal)) => {
                Ok(built(Value::Principal(p.clone())))
            }
            (kind, Slot::Ref(r)) => match (kind, table.lookup(r)) {
                (E::Null, Some(Composite::Opt(_))) => Ok(built(Value::Null)),
                (E::Opt(e), Some(Composite::Opt(t))) => Ok(self
                    .elaborate(e, *t, mode)?
                    .map(|v| Value::Opt(Box::new(v)))),
                (E::Vec(es), Some(Composite::Vec(t))) => {
                    // Every element, each checked when only checking: collecting into
                    // an `Option` would stop at the first `None`.
                    let mut values = Vec::new();
                    for e in es {
                        values.extend(self.elaborate(e, *t, mode)?);
                    }
                    Ok(built(Value::Vec(values)))
                }
                (E::Blob(bytes), Some(Composite::Vec(Slot::Primitive(Primitive::Nat8)))) => {
                    // A value for each byte, as for the elements of a `vec nat8`.
                    self.count(bytes.len() as u64, e.span, mode)?;
                    Ok(built(Value::Blob(bytes.clone())))
                }
                (E::Record(fields), Some(Composite::Record(types))) => {
                    self.record(r, fields, types, e.span, mode)
                }
                (E::Variant(id, e), Some(Composite::Variant(types))) => {
                    let Some(t) = field_at(types, *id) else {
                        return Err(reject(Rejection::UnknownAlternative(*id)));
                    };
                    Ok(self
                        .elaborate(e, t, mode)?
                        .map(|v| Value::Variant(*id, Box::new(v))))
                }
                (E::Service(p), Some(Composite::Service(_))) => {
                    Ok(built(Value::Service(p.clone())))
                }
                (E::Func(p, m), Some(Composite::Func { .. })) => {
                    Ok(built(Value::Func(p.clone(), m.clone())))
                }
                _ => Err(reject(Rejection::NotOfType)),
            },
            _ => Err(reject(Rejection::NotOfType)),
        }
    }

    /// A record expression at record type `r`: the fields the type has, elaborated in the
    /// order written; the others ignored, but for their annotations; then each field of the
    /// type the expression lacks, `null` if its type accepts it.
    fn record(
        &mut self,
        r: TypeRef,
        fields: &[(FieldId, Expression)],
        types: &[(FieldId, Slot)],
        span: Span,
        mode: Mode,
    ) -> Result<Option<Value>, ReadError> {
        let mut values = Vec::new();
        for (id, e) in fields {
            match field_at(types, *id) {
                Some(t) => {
                    if let Some(v) = self.elaborate(e, t, mode)? {
                        values.push((*id, v));
                    }
                }
                None => check_annotations(e, self.digits)?,
            }
        }
        let mut given: Vec<FieldId> = fields.iter().map(|&(id, _)| id).collect();
        given.sort_unstable();
        let missing = |id: &FieldId| given.binary_search(id).is_err();
        if let Some(&id) = self.required(r, types).iter().find(|id| missing(id)) {
            return Err(ReadError::new(span, Rejection::MissingField(id)));
        }
        if mode == Mode::Check {
            return Ok(None);
        }
        // Count the fields to fill before building them.
        let filled = types.len() - values.len();
        self.count(filled as u64, span, mode)?;
        values.extend(
            types
                .iter()
                .filter(|(id, _)| missing(id))
                .map(|&(id, _)| (id, Value::Null)),
        );
        Ok(Some(Value::Record(
            Record::from_fields(values).expect("a record expression's ids are distinct"),
        )))
    }

    /// The fields of record type `r`, with `types`, that do not accept `null`.
    fn required(&mut self, r: TypeRef, types: &[(FieldId, Slot)]) -> &[FieldId] {
        let i = r.index();
        if self.required.len() <= i {
            self.required.resize(i + 1, None);
        }
        let table = self.table;
        self.required[i].get_or_insert_with(|| {
            types
                .iter()
                .filter(|&&(_, t)| !accepts_null(table, t))
                .map(|&(id, _)| id)
                .collect()
        })
    }
}

/// Every annotation in the expression holds (Section 5.1): `wellAnnotated`. An
/// annotation holds if its expression elaborates at its type, which checks every annotation
/// inside it too; nothing is built.
fn check_annotations(e: &Expression, digits: usize) -> Result<(), ReadError> {
    use ExpressionKind as E;
    match &e.kind {
        E::Annotated(inner, written) => {
            let (own, s) = annotation(written)?;
            Elaborator::new(&own, digits, 0)
                .elaborate(inner, s, Mode::Check)
                .map(drop)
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
    limits: &Limits,
) -> Result<Vec<Value>, ReadError> {
    let digits = limits.digits;
    for e in arguments {
        check_annotations(e, digits)?;
    }
    let mut elaborator = Elaborator::new(table, digits, limits.values);
    types
        .iter()
        .enumerate()
        .map(|(i, &t)| match arguments.get(i) {
            Some(e) => Ok(elaborator
                .elaborate(e, t, Mode::Build)?
                .expect("building builds a value")),
            None if accepts_null(table, t) => {
                elaborator.count(1, span, Mode::Build)?;
                Ok(Value::Null)
            }
            None => Err(ReadError::new(span, Rejection::MissingArgument(i))),
        })
        .collect()
}
