//! Type equivalence: whether two types are the same type. Transcribes
//! `lean/Candid/Equiv.lean`; the reasoning behind each choice is there, and only the
//! Rust-specific choices are here.
//!
//! Two types are the same when they unfold to the same infinite tree
//! (`lean/Spec/Types.md`, Section 3.4), however their tables are laid out. That is not
//! subtyping both ways: `record {}` and `record { a : opt nat }` are each a subtype of the
//! other, and are not the same type.
//!
//! **The subtype procedure's worklist, in one direction** (see [`crate::is_subtype`]). A
//! pair of slots that is not two references is decided outright. A pair of references is
//! either assumed already, and dropped, or recorded and replaced by the obligations one
//! step in. Every rule's premises are a conjunction, so a `false` answers the whole
//! question.
//!
//! One departure from the model, which changes no answer: labels are paired by position,
//! where the model looks each one up. A checked table keeps a record's, a variant's and a
//! service's labels in strictly ascending order, so two lists with the same labels have
//! them at the same positions.

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use crate::composite::Composite;
use crate::slot::Slot;
use crate::subtype::width;
use crate::table::Root;

/// Whether `left` and `right` are the same type (`lean/Spec/Types.md`, Section 3.4).
///
/// The two may be in different tables. Each is checked against its own.
///
/// Lean's `decEquiv`. Every step either records a pair of references, of which there are
/// at most the product of the two tables' sizes, or discharges an obligation, so this
/// terminates without a depth limit. That can still be many steps, for two tables from
/// untrusted input: [`is_equivalent_within`] stops at a budget.
pub fn is_equivalent(left: Root<'_>, right: Root<'_>) -> bool {
    let mut steps = u64::MAX;
    is_equivalent_within(left, right, &mut steps) == Some(true)
}

/// Whether `left` and `right` are the same type, as [`is_equivalent`], within `steps`,
/// counted as [`is_subtype_within`](crate::is_subtype_within) counts them: each
/// obligation taken up is one, and unfolding a pair of entries is one more for each of
/// their parts. `steps` is left with what is not used. `None` if they run out first.
pub fn is_equivalent_within(left: Root<'_>, right: Root<'_>, steps: &mut u64) -> Option<bool> {
    let (a, b) = (left.table(), right.table());
    let mut assumed = BTreeSet::new();
    let mut goals = vec![(left.slot(), right.slot())];
    while let Some(goal) = goals.pop() {
        *steps = steps.checked_sub(1)?;
        match goal {
            (Slot::Ref(i), Slot::Ref(j)) => {
                // Both resolve: the roots do, and in a checked table so does every slot
                // an entry holds.
                let (Some(x), Some(y)) = (a.lookup(i), b.lookup(j)) else {
                    return Some(false);
                };
                if !assumed.insert((i, j)) {
                    continue;
                }
                *steps = steps.checked_sub(width(x).saturating_add(width(y)))?;
                match expand(x, y) {
                    // Reversed, so that they are taken in order: the model puts them at
                    // the front of its list, and this pops from the back.
                    Some(next) => goals.extend(next.into_iter().rev()),
                    None => return Some(false),
                }
            }
            // A primitive is only ever the same type as itself, and never the same as
            // a composite.
            (s, v) => {
                if s != v {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

/// The obligations one step in, on the composites a pair of references names. `None` if
/// they are not the same type whatever their parts are.
fn expand(x: &Composite, y: &Composite) -> Option<Vec<(Slot, Slot)>> {
    match (x, y) {
        (Composite::Opt(x), Composite::Opt(y)) | (Composite::Vec(x), Composite::Vec(y)) => {
            Some(vec![(*x, *y)])
        }
        (Composite::Record(fs), Composite::Record(gs))
        | (Composite::Variant(fs), Composite::Variant(gs)) => pair_labels(fs, gs),
        (
            Composite::Func {
                parameters: ps,
                results: rs,
                annotations: ns,
            },
            Composite::Func {
                parameters: qs,
                results: ss,
                annotations: ms,
            },
        ) => {
            // A checked table repeats no annotation and keeps them in order, so as sets
            // they are equal exactly when they are equal as lists.
            if ns != ms || ps.len() != qs.len() || rs.len() != ss.len() {
                return None;
            }
            Some(
                ps.iter()
                    .zip(qs)
                    .chain(rs.iter().zip(ss))
                    .map(|(&p, &q)| (p, q))
                    .collect(),
            )
        }
        (Composite::Service(ms), Composite::Service(ns)) => pair_labels(ms, ns),
        (
            Composite::Future { opcode, data },
            Composite::Future {
                opcode: opcode_other,
                data: data_other,
            },
        ) => (opcode == opcode_other && data == data_other).then(Vec::new),
        _ => None,
    }
}

/// The same labels, paired up as obligations; `None` if the label sets differ. Both lists
/// are in strictly ascending order of label, as a checked table keeps them.
fn pair_labels<K: PartialEq>(fs: &[(K, Slot)], gs: &[(K, Slot)]) -> Option<Vec<(Slot, Slot)>> {
    if fs.len() != gs.len() {
        return None;
    }
    fs.iter()
        .zip(gs)
        .map(|((k, f), (l, g))| (k == l).then_some((*f, *g)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::composite::Annotation;
    use crate::hash::FieldId;
    use crate::slot::{Primitive, TypeRef};
    use crate::table::{RawTypeTable, TypeTable};

    fn r(i: usize) -> Slot {
        Slot::Ref(TypeRef::new(i))
    }

    fn table(entries: Vec<Composite>) -> TypeTable {
        RawTypeTable::from(entries).check().unwrap()
    }

    fn same(a: &TypeTable, s: Slot, b: &TypeTable, v: Slot) -> bool {
        is_equivalent(a.root(s).unwrap(), b.root(v).unwrap())
    }

    #[test]
    fn primitives() {
        let none = TypeTable::default();
        assert!(same(&none, Slot::NAT, &none, Slot::NAT));
        assert!(!same(&none, Slot::NAT, &none, Slot::INT));
        let opt = table(vec![Composite::Opt(Slot::NAT)]);
        assert!(!same(&none, Slot::RESERVED, &opt, r(0)));
        assert!(!same(&opt, r(0), &none, Slot::RESERVED));
    }

    #[test]
    fn a_recursive_type_and_its_unrolling() {
        let next = FieldId::new(0);
        let extra = FieldId::new(1);
        let one = table(vec![Composite::Record(vec![
            (next, r(0)),
            (extra, Slot::NAT),
        ])]);
        let two = |second| {
            table(vec![
                Composite::Record(vec![(next, r(1)), (extra, Slot::NAT)]),
                Composite::Record(vec![(next, r(0)), (extra, second)]),
            ])
        };
        assert!(same(&one, r(0), &two(Slot::NAT), r(0)));
        assert!(same(&two(Slot::NAT), r(1), &one, r(0)));
        // A difference only in the second entry is found after the pair is assumed.
        assert!(!same(&one, r(0), &two(Slot::INT), r(0)));
        assert!(!same(&two(Slot::INT), r(0), &one, r(0)));
    }

    #[test]
    fn labels_must_be_the_same() {
        let a = table(vec![Composite::Record(vec![(FieldId::new(0), Slot::NAT)])]);
        let b = table(vec![Composite::Record(vec![(FieldId::new(1), Slot::NAT)])]);
        let c = table(vec![Composite::Variant(vec![(FieldId::new(0), Slot::NAT)])]);
        assert!(!same(&a, r(0), &b, r(0)));
        assert!(!same(&a, r(0), &c, r(0)));
        // Out of order in the raw table, in order once checked.
        let d = table(vec![Composite::Record(vec![
            (FieldId::new(1), Slot::TEXT),
            (FieldId::new(0), Slot::NAT),
        ])]);
        let e = table(vec![Composite::Record(vec![
            (FieldId::new(0), Slot::NAT),
            (FieldId::new(1), Slot::TEXT),
        ])]);
        assert!(same(&d, r(0), &e, r(0)));
    }

    #[test]
    fn functions() {
        let f = |parameters, results, annotations| {
            table(vec![Composite::Func {
                parameters,
                results,
                annotations,
            }])
        };
        let nat = || vec![Slot::NAT];
        assert!(same(
            &f(nat(), vec![], vec![]),
            r(0),
            &f(nat(), vec![], vec![]),
            r(0)
        ));
        assert!(!same(
            &f(nat(), vec![], vec![]),
            r(0),
            &f(vec![], nat(), vec![]),
            r(0)
        ));
        assert!(!same(
            &f(nat(), vec![], vec![]),
            r(0),
            &f(nat(), vec![], vec![Annotation::Query]),
            r(0)
        ));
    }

    #[test]
    fn a_budget_that_runs_out() {
        let t = table(vec![Composite::Opt(Slot::Primitive(Primitive::Nat))]);
        let (x, y) = (t.root(r(0)).unwrap(), t.root(r(0)).unwrap());
        // The pair of references, its one part each side, and the pair of `nat`s.
        let mut steps = 4;
        assert_eq!(is_equivalent_within(x, y, &mut steps), Some(true));
        assert_eq!(steps, 0);
        let mut steps = 3;
        assert_eq!(is_equivalent_within(x, y, &mut steps), None);
    }
}
