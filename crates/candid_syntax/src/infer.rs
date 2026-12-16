//! Inference: the types of text read without any (`lean/Spec/TextValues.md`, Section 6).
//! A transcription of `lean/Candid/Text/Infer.lean`.
//!
//! [`infer`] is the rule `e ⇒ t`. A vector's element type is the join of its elements'
//! types ([`join`]), taken from the left, starting from `empty`. An annotation infers its
//! type as written ([`Inferred::Written`]), which is rigid: it joins only with a type that
//! fits it ([`Written::fits`]), and the join stays written.
//!
//! Inference gives types, never values: [`read`] flattens the types into one table and
//! elaborates the text at them, as at any types, so there is one way to read a value.
//!
//! **Cost.** A vector's elements are joined into one type in place, each costing what the
//! element is, not what the type joined so far is (Section 8). A record type counts its
//! fields that do not accept `null`, so that an element can be checked to have them all
//! without visiting the others; and a written record type counts them once, for each
//! record type in its table.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use candid_types::{
    Composite, FieldId, Primitive, RawTypeTable, Slot, TypeRef, TypeTable, is_equivalent,
};
use candid_value::Value;

use crate::Limits;
use crate::elaborate::{accepts_null, elaborate_arguments, field_at};
use crate::error::{ReadError, Rejection, Span};
use crate::expression::{Expression, ExpressionKind};
use crate::interface::annotation;

/// An inferred type (Section 6.1). The variants but [`Inferred::Written`] are types that
/// inference chose; `Service` is `service {}`, `Func` is `func () → ()`, and `Blob` is
/// `vec nat8`, kept apart since a blob elaborates at `vec nat8` alone.
enum Inferred {
    Primitive(Primitive),
    Opt(Box<Inferred>),
    Vec(Box<Inferred>),
    Record(RecordType),
    Variant(BTreeMap<FieldId, Inferred>),
    Service,
    Func,
    Blob,
    /// An annotation's type, as written.
    Written(Box<Written>),
}

/// A record type that inference chose.
struct RecordType {
    fields: BTreeMap<FieldId, Inferred>,
    /// How many of `fields` do not accept `null`: those every record joined into this one
    /// must have.
    required: usize,
}

/// An annotation's type: its table, checked, and its root.
struct Written {
    table: TypeTable,
    slot: Slot,
    /// For each record type in `table` reached so far, by index, how many of its fields do
    /// not accept `null`.
    required: Vec<Option<usize>>,
}

impl Inferred {
    /// Whether the type accepts `null`: `null`, an option, or a written `null`, `reserved`
    /// or option.
    fn accepts_null(&self) -> bool {
        match self {
            Inferred::Primitive(Primitive::Null) | Inferred::Opt(_) => true,
            Inferred::Written(w) => accepts_null(&w.table, w.slot),
            _ => false,
        }
    }
}

impl Written {
    /// `t` fits this type (Section 6.3): every expression that infers `t` elaborates at it.
    fn fits(&mut self, t: &Inferred) -> bool {
        let Written {
            table,
            slot,
            required,
        } = self;
        fits(table, required, t, *slot)
    }
}

/// `t` fits `s`, a type in `table`. `required` is [`Written::required`].
fn fits(table: &TypeTable, required: &mut Vec<Option<usize>>, t: &Inferred, s: Slot) -> bool {
    let lookup = |s: Slot| match s {
        Slot::Ref(r) => table.lookup(r),
        Slot::Primitive(_) => None,
    };
    match t {
        Inferred::Primitive(Primitive::Empty) => true,
        Inferred::Written(w) => match (w.table.root(w.slot), table.root(s)) {
            (Some(left), Some(right)) => is_equivalent(left, right),
            _ => false,
        },
        _ if s == Slot::Primitive(Primitive::Reserved) => true,
        Inferred::Primitive(Primitive::Null) => {
            s == Slot::Primitive(Primitive::Null) || matches!(lookup(s), Some(Composite::Opt(_)))
        }
        Inferred::Primitive(p) => s == Slot::Primitive(*p),
        Inferred::Opt(t) => match lookup(s) {
            Some(&Composite::Opt(s)) => fits(table, required, t, s),
            _ => false,
        },
        Inferred::Vec(t) => match lookup(s) {
            Some(&Composite::Vec(s)) => fits(table, required, t, s),
            _ => false,
        },
        Inferred::Record(record) => {
            let (Slot::Ref(r), Some(Composite::Record(types))) = (s, lookup(s)) else {
                return false;
            };
            // Each field the type has fits there; count those it requires.
            let mut given = 0;
            for (&id, t) in &record.fields {
                if let Some(s) = field_at(types, id) {
                    if !fits(table, required, t, s) {
                        return false;
                    }
                    if !accepts_null(table, s) {
                        given += 1;
                    }
                }
            }
            given == required_count(table, required, r, types)
        }
        Inferred::Variant(alternatives) => match lookup(s) {
            Some(Composite::Variant(types)) => alternatives
                .iter()
                .all(|(&id, t)| field_at(types, id).is_some_and(|s| fits(table, required, t, s))),
            _ => false,
        },
        Inferred::Service => matches!(lookup(s), Some(Composite::Service(_))),
        Inferred::Func => matches!(lookup(s), Some(Composite::Func { .. })),
        Inferred::Blob => matches!(
            lookup(s),
            Some(Composite::Vec(Slot::Primitive(Primitive::Nat8)))
        ),
    }
}

/// How many fields of record type `r`, with `types`, do not accept `null`: counted once.
fn required_count(
    table: &TypeTable,
    required: &mut Vec<Option<usize>>,
    r: TypeRef,
    types: &[(FieldId, Slot)],
) -> usize {
    let i = r.index();
    if required.len() <= i {
        required.resize(i + 1, None);
    }
    *required[i].get_or_insert_with(|| {
        types
            .iter()
            .filter(|&&(_, t)| !accepts_null(table, t))
            .count()
    })
}

/// `t ⊔ t'` (Section 6.3): the first rule that applies, or `None` if none does. `t` is
/// what has been joined so far, and is joined into in place: the cost is `t'`'s.
fn join(t: Inferred, u: Inferred) -> Option<Inferred> {
    use Inferred as I;
    match (t, u) {
        (I::Primitive(Primitive::Empty), u) => Some(u),
        (t, I::Primitive(Primitive::Empty)) => Some(t),
        (I::Written(mut w), u) => w.fits(&u).then_some(I::Written(w)),
        (t, I::Written(mut w)) => w.fits(&t).then_some(I::Written(w)),
        (I::Primitive(Primitive::Null), I::Opt(t)) | (I::Opt(t), I::Primitive(Primitive::Null)) => {
            Some(I::Opt(t))
        }
        (I::Opt(t), I::Opt(u)) => Some(I::Opt(Box::new(join(*t, *u)?))),
        (I::Vec(t), I::Vec(u)) => Some(I::Vec(Box::new(join(*t, *u)?))),
        (I::Vec(t), I::Blob) | (I::Blob, I::Vec(t)) => {
            // `nat8` is a primitive: no table is looked in.
            let nat8 = Slot::Primitive(Primitive::Nat8);
            fits(&TypeTable::default(), &mut Vec::new(), &t, nat8).then_some(I::Blob)
        }
        (I::Record(t), I::Record(u)) => join_records(t, u).map(I::Record),
        (I::Variant(mut t), I::Variant(u)) => {
            for (id, u) in u {
                let joined = match t.remove(&id) {
                    Some(t) => join(t, u)?,
                    None => u,
                };
                t.insert(id, joined);
            }
            Some(I::Variant(t))
        }
        (I::Primitive(p), I::Primitive(q)) if p == q => Some(I::Primitive(p)),
        (I::Service, I::Service) => Some(I::Service),
        (I::Func, I::Func) => Some(I::Func),
        (I::Blob, I::Blob) => Some(I::Blob),
        _ => None,
    }
}

/// The record rule of the join: a field both have is joined, and one only one has must
/// accept `null`. The fields of `t` that `u` lacks are not visited: `u` must have every
/// field of `t` that does not accept `null`, which counting tells.
fn join_records(mut t: RecordType, u: RecordType) -> Option<RecordType> {
    let required = t.required;
    let mut given = 0;
    for (id, u) in u.fields {
        let joined = match t.fields.remove(&id) {
            Some(t_field) => {
                if !t_field.accepts_null() {
                    given += 1;
                    t.required -= 1;
                }
                join(t_field, u)?
            }
            None if u.accepts_null() => u,
            None => return None,
        };
        if !joined.accepts_null() {
            t.required += 1;
        }
        t.fields.insert(id, joined);
    }
    (given == required).then_some(t)
}

/// `e ⇒ t` (Section 6.2). A join that is undefined is rejected at the element that could
/// not be joined.
fn infer(e: &Expression) -> Result<Inferred, ReadError> {
    use ExpressionKind as E;
    Ok(match &e.kind {
        E::Int(_) => Inferred::Primitive(Primitive::Int),
        E::Float(_) => Inferred::Primitive(Primitive::Float64),
        E::Text(_) => Inferred::Primitive(Primitive::Text),
        E::Bool(_) => Inferred::Primitive(Primitive::Bool),
        E::Null => Inferred::Primitive(Primitive::Null),
        E::Opt(e) => Inferred::Opt(Box::new(infer(e)?)),
        E::Vec(es) => {
            let mut joined = Inferred::Primitive(Primitive::Empty);
            for e in es {
                joined = join(joined, infer(e)?)
                    .ok_or_else(|| ReadError::new(e.span, Rejection::NoJoin))?;
            }
            Inferred::Vec(Box::new(joined))
        }
        E::Blob(_) => Inferred::Blob,
        E::Record(fields) => {
            let mut record = RecordType {
                fields: BTreeMap::new(),
                required: 0,
            };
            for (id, e) in fields {
                let t = infer(e)?;
                if !t.accepts_null() {
                    record.required += 1;
                }
                record.fields.insert(*id, t);
            }
            Inferred::Record(record)
        }
        E::Variant(id, e) => Inferred::Variant(BTreeMap::from([(*id, infer(e)?)])),
        E::Principal(_) => Inferred::Primitive(Primitive::Principal),
        E::Service(_) => Inferred::Service,
        E::Func(..) => Inferred::Func,
        E::Annotated(_, written) => {
            let (table, slot) = annotation(written)?;
            Inferred::Written(Box::new(Written {
                table,
                slot,
                required: Vec::new(),
            }))
        }
    })
}

/// The entries of one table, built from inferred types.
struct Assembler {
    entries: Vec<Composite>,
}

impl Assembler {
    fn push(&mut self, c: Composite) -> Slot {
        self.entries.push(c);
        Slot::Ref(TypeRef::new(self.entries.len() - 1))
    }

    /// The slot of `t`, its entries pushed, parts first.
    fn slot(&mut self, t: Inferred) -> Slot {
        let fields = |a: &mut Self, fs: BTreeMap<FieldId, Inferred>| {
            fs.into_iter().map(|(id, t)| (id, a.slot(t))).collect()
        };
        match t {
            Inferred::Primitive(p) => Slot::Primitive(p),
            Inferred::Opt(t) => {
                let s = self.slot(*t);
                self.push(Composite::Opt(s))
            }
            Inferred::Vec(t) => {
                let s = self.slot(*t);
                self.push(Composite::Vec(s))
            }
            Inferred::Record(record) => {
                let fs = fields(self, record.fields);
                self.push(Composite::Record(fs))
            }
            Inferred::Variant(alternatives) => {
                let fs = fields(self, alternatives);
                self.push(Composite::Variant(fs))
            }
            Inferred::Service => self.push(Composite::Service(Vec::new())),
            Inferred::Blob => self.push(Composite::Vec(Slot::Primitive(Primitive::Nat8))),
            Inferred::Func => self.push(Composite::Func {
                parameters: Vec::new(),
                results: Vec::new(),
                annotations: Vec::new(),
            }),
            Inferred::Written(w) => self.copy(&w.table, w.slot),
        }
    }

    /// The slot of `s`, a type in `table`, its entries copied. An annotation's table is a
    /// tree, since it has no names, so each entry is copied once.
    fn copy(&mut self, table: &TypeTable, s: Slot) -> Slot {
        let Slot::Ref(r) = s else { return s };
        let c = table.lookup(r).expect("an annotation's slots resolve");
        let slots = |a: &mut Self, ss: &[Slot]| ss.iter().map(|&s| a.copy(table, s)).collect();
        let c = match c {
            Composite::Opt(s) => Composite::Opt(self.copy(table, *s)),
            Composite::Vec(s) => Composite::Vec(self.copy(table, *s)),
            Composite::Record(fs) => Composite::Record(
                fs.iter()
                    .map(|&(id, s)| (id, self.copy(table, s)))
                    .collect(),
            ),
            Composite::Variant(fs) => Composite::Variant(
                fs.iter()
                    .map(|&(id, s)| (id, self.copy(table, s)))
                    .collect(),
            ),
            Composite::Func {
                parameters,
                results,
                annotations,
            } => Composite::Func {
                parameters: slots(self, parameters),
                results: slots(self, results),
                annotations: annotations.clone(),
            },
            Composite::Service(methods) => Composite::Service(
                methods
                    .iter()
                    .map(|(m, s)| (m.clone(), self.copy(table, *s)))
                    .collect(),
            ),
            future @ Composite::Future { .. } => future.clone(),
        };
        self.push(c)
    }
}

/// Text read without types (Section 6), as parsed: the types inferred, in one table, and
/// the values that elaboration at them gives.
pub(crate) fn read(
    arguments: &[Expression],
    span: Span,
    limits: &Limits,
) -> Result<(TypeTable, Vec<Slot>, Vec<Value>), ReadError> {
    let inferred = arguments.iter().map(infer).collect::<Result<Vec<_>, _>>()?;
    let mut assembler = Assembler {
        entries: Vec::new(),
    };
    let types: Vec<Slot> = inferred.into_iter().map(|t| assembler.slot(t)).collect();
    let table = RawTypeTable::from_entries(assembler.entries)
        .check()
        .expect("inferred types are well formed: annotations are checked as they are inferred");
    let values = elaborate_arguments(&table, arguments, &types, span, limits)?;
    Ok((table, types, values))
}
