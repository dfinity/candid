//! What a description means (`lean/Spec/Did.md`, Section 6): an interface. A
//! transcription of `checkDescriptionWith` in `lean/Candid/Did/Check.lean`, and of
//! `lean/Candid/Text/Flatten.lean`.
//!
//! **The table.** Every definition whose right-hand side is a composite type, such as
//! `type list = opt record { head : nat; tail : list }`, owns one entry of the table,
//! reserved before anything is flattened, so that a name can refer to its entry before
//! the entry is written: that is how recursion becomes a cycle in the table. A definition
//! that is a primitive, or another name, owns nothing; its name denotes whatever the chain
//! of names reaches.
//!
//! **Productivity** (Section 6.1) is a chain of names that never reaches anything else.
//! Lean follows each name's chain to its end, with fuel; here each name is marked as its
//! chain is followed, and a chain that comes back to a marked name is the rejection. Each
//! name is followed once, so the check is linear in the number of definitions, where
//! following each chain afresh is quadratic (Section 8).
//!
//! **Well-formedness** (Section 6.3) is the table's: [`RawTypeTable::check`]. Every
//! definition is in the table, so every definition is checked, whether a root refers to it
//! or not.

use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use candid_types::{Composite, Malformation, RawTypeTable, Root, Slot, TypeRef, TypeTable};

use crate::description::{Definition, Description};
use crate::error::{ReadError, Rejection};
use crate::parser::{TypeExpression, TypeKind, primitive_of_name};

/// The meaning of a description (`lean/Spec/Did.md`, Section 6.4): the type each name
/// defines, and the service declaration's, as slots in one table.
///
/// A type defined once may be held as two entries, and two names as one: two interfaces
/// agree when their names denote equivalent types ([`candid_types::is_equivalent`]), not
/// when their tables are equal.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Interface {
    table: TypeTable,
    types: Vec<(String, Slot)>,
    service: Option<ServiceDeclaration>,
}

/// What a service declaration means (`lean/Spec/Did.md`, Section 6.4). Each slot is in the
/// interface's table.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ServiceDeclaration {
    /// `service : s`: a service type.
    Service(Slot),
    /// `service : (t₁, …) -> s`: a service, and the arguments it is initialized with.
    Constructor {
        /// The initialization arguments' types.
        arguments: Vec<Slot>,
        /// The service type.
        service: Slot,
    },
}

impl ServiceDeclaration {
    /// The service type.
    pub fn service(&self) -> Slot {
        match self {
            ServiceDeclaration::Service(s) | ServiceDeclaration::Constructor { service: s, .. } => {
                *s
            }
        }
    }
}

impl Interface {
    /// An interface of these parts, as given: for tests, of a table no description
    /// flattens to.
    #[cfg(test)]
    pub(crate) fn from_parts(
        table: TypeTable,
        types: Vec<(String, Slot)>,
        service: Option<ServiceDeclaration>,
    ) -> Interface {
        Interface {
            table,
            types,
            service,
        }
    }

    /// The table every slot of the interface is in.
    pub fn table(&self) -> &TypeTable {
        &self.table
    }

    /// Each defined name, in the order defined, and the type it denotes.
    pub fn types(&self) -> impl ExactSizeIterator<Item = (&str, Root<'_>)> {
        self.types.iter().map(|(name, slot)| {
            (
                name.as_str(),
                self.table
                    .root(*slot)
                    .expect("an interface's slots resolve"),
            )
        })
    }

    /// The type `name` denotes, if it is defined.
    pub fn get(&self, name: &str) -> Option<Root<'_>> {
        self.types.iter().find(|(n, _)| n == name).map(|(_, slot)| {
            self.table
                .root(*slot)
                .expect("an interface's slots resolve")
        })
    }

    /// The service declaration, if the description has one.
    pub fn service(&self) -> Option<&ServiceDeclaration> {
        self.service.as_ref()
    }
}

/// How far a name's chain of definitions has been followed.
#[derive(Clone, Copy)]
enum Resolution {
    Unvisited,
    /// On the chain being followed: reaching it again is a cycle of names.
    Following,
    Resolved(Slot),
}

/// The meaning of a description without imports, with the service declarations in `also`
/// checked to be well-formed in its environment too: those of the descriptions it was
/// expanded from, each of which must be valid on its own (`lean/Spec/Did.md`, Section
/// 5.3). Their entries are checked, then left out of the interface's table.
pub(crate) fn check(
    description: &Description,
    also: &[&crate::description::ServiceDeclaration],
) -> Result<Interface, ReadError> {
    let definitions = &description.definitions;
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, d) in definitions.iter().enumerate() {
        if index.insert(d.name.as_str(), i).is_some() {
            return Err(ReadError::new(
                d.name_span,
                Rejection::DuplicateDefinition(d.name.clone()),
            ));
        }
    }
    if let Some(d) = definitions
        .iter()
        .find(|d| primitive_of_name(&d.name).is_some())
    {
        return Err(ReadError::new(
            d.name_span,
            Rejection::PrimitiveTypeName(d.name.clone()),
        ));
    }

    // Each composite definition owns an entry, in the order defined.
    let owners: Vec<&Definition> = definitions
        .iter()
        .filter(|d| owns_entry(&d.type_expression))
        .collect();
    let mut next = 0;
    let owned: Vec<Option<Slot>> = definitions
        .iter()
        .map(|d| {
            owns_entry(&d.type_expression).then(|| {
                next += 1;
                Slot::Ref(TypeRef::new(next - 1))
            })
        })
        .collect();

    // The slot each name denotes, each followed once.
    let mut resolution = alloc::vec![Resolution::Unvisited; definitions.len()];
    let mut chain = Vec::new();
    for i in 0..definitions.len() {
        let mut j = i;
        let slot = loop {
            match resolution[j] {
                Resolution::Resolved(s) => break s,
                Resolution::Following => {
                    let d = &definitions[i];
                    return Err(ReadError::new(
                        d.name_span,
                        Rejection::NotProductive(d.name.clone()),
                    ));
                }
                Resolution::Unvisited => {}
            }
            resolution[j] = Resolution::Following;
            chain.push(j);
            let t = &definitions[j].type_expression;
            match &t.kind {
                TypeKind::Name(name) => match index.get(name.as_str()) {
                    Some(&k) => j = k,
                    None => {
                        return Err(ReadError::new(t.span, Rejection::UnboundName(name.clone())));
                    }
                },
                TypeKind::Primitive(p) => break Slot::Primitive(*p),
                _ => break owned[j].expect("a composite definition owns an entry"),
            }
        };
        for k in chain.drain(..) {
            resolution[k] = Resolution::Resolved(slot);
        }
    }
    let environment = TypeEnv {
        names: index
            .iter()
            .map(|(&name, &i)| match resolution[i] {
                Resolution::Resolved(s) => (name, s),
                _ => unreachable!("every name is resolved"),
            })
            .collect(),
    };

    // Flatten each composite definition into the entry reserved for it, then the service
    // declaration.
    let mut flattener = Flattener {
        environment: &environment,
        entries: Vec::new(),
        written: Vec::new(),
    };
    flattener
        .entries
        .resize(owners.len(), Composite::Record(Vec::new()));
    flattener
        .written
        .extend(owners.iter().map(|d| &d.type_expression));
    for (k, d) in owners.iter().enumerate() {
        flattener.entries[k] = flattener.composite(&d.type_expression)?;
    }
    let service = match &description.service {
        None => None,
        Some(s) => {
            let arguments = match &s.arguments {
                None => None,
                Some(ts) => Some(
                    ts.iter()
                        .map(|t| flattener.slot(t))
                        .collect::<Result<Vec<_>, _>>()?,
                ),
            };
            let service = flattener.slot(&s.service)?;
            Some((arguments, service, s.service.span))
        }
    };
    let own = flattener.entries.len();
    for s in also {
        for t in s.arguments.iter().flatten() {
            flattener.slot(t)?;
        }
        flattener.slot(&s.service)?;
    }
    let Flattener {
        mut entries,
        written,
        ..
    } = flattener;
    let malformed = |e| malformed(&written, e);
    // The other declarations' entries come after the description's own, and refer to
    // them, never the other way: the description's own are a table by themselves.
    let all = (entries.len() > own).then(|| entries.clone());
    entries.truncate(own);
    let table = RawTypeTable::from_entries(entries)
        .check()
        .map_err(malformed)?;
    let service = match service {
        None => None,
        Some((arguments, service, span)) => {
            let is_service = matches!(
                table.root(service).and_then(|r| r.composite()),
                Some(Composite::Service(_))
            );
            if !is_service {
                return Err(ReadError::new(span, Rejection::NotServiceType));
            }
            Some(match arguments {
                None => ServiceDeclaration::Service(service),
                Some(arguments) => ServiceDeclaration::Constructor { arguments, service },
            })
        }
    };
    if let Some(all) = all {
        RawTypeTable::from_entries(all).check().map_err(malformed)?;
    }
    let types = definitions
        .iter()
        .map(|d| (d.name.clone(), environment.names[d.name.as_str()]))
        .collect();
    Ok(Interface {
        table,
        types,
        service,
    })
}

/// A malformed table's error, at the entry as written; for a method that is not a
/// function, at the method's type, which a merged service has from the description that
/// declares it.
fn malformed(written: &[&TypeExpression], e: candid_types::MalformedTable) -> ReadError {
    let t = written[e.entry().index()];
    let span = match (e.malformation(), &t.kind) {
        (Malformation::MethodNotFunction(name), TypeKind::Service(methods)) => methods
            .iter()
            .find(|(m, _)| m == name)
            .map_or(t.span, |(_, t)| t.span),
        _ => t.span,
    };
    ReadError::new(span, Rejection::Malformed(e.malformation().clone()))
}

/// The table an annotation's type is flattened into, and its root: `TypeExpression.toTable?`
/// in `lean/Candid/Text/Flatten.lean`. The environment is empty, so a name is unbound, as
/// in the model.
#[cfg(feature = "value")]
pub(crate) fn annotation(t: &TypeExpression) -> Result<(TypeTable, Slot), ReadError> {
    let environment = TypeEnv {
        names: BTreeMap::new(),
    };
    let mut flattener = Flattener {
        environment: &environment,
        entries: Vec::new(),
        written: Vec::new(),
    };
    let root = flattener.slot(t)?;
    let Flattener {
        entries, written, ..
    } = flattener;
    let table = RawTypeTable::from_entries(entries)
        .check()
        .map_err(|e| malformed(&written, e))?;
    Ok((table, root))
}

/// Whether a definition owns an entry: whether it is a composite type.
fn owns_entry(t: &TypeExpression) -> bool {
    !matches!(t.kind, TypeKind::Name(_) | TypeKind::Primitive(_))
}

/// The name-keyed environment of type definitions: the slot each defined name denotes.
pub(crate) struct TypeEnv<'a> {
    names: BTreeMap<&'a str, Slot>,
}

/// Flattening: a nested type expression, as written, into entries of a table. Each
/// composite becomes an entry, pushed after the entries of its parts, and a name becomes
/// the slot the environment gives it.
struct Flattener<'e, 'a, 't> {
    environment: &'e TypeEnv<'a>,
    entries: Vec<Composite>,
    /// The type expression each entry was written as, to say where a malformed one is.
    written: Vec<&'t TypeExpression>,
}

impl<'t> Flattener<'_, '_, 't> {
    fn slot(&mut self, t: &'t TypeExpression) -> Result<Slot, ReadError> {
        match &t.kind {
            TypeKind::Primitive(p) => Ok(Slot::Primitive(*p)),
            TypeKind::Name(name) => self
                .environment
                .names
                .get(name.as_str())
                .copied()
                .ok_or_else(|| ReadError::new(t.span, Rejection::UnboundName(name.to_string()))),
            _ => {
                let c = self.composite(t)?;
                let r = TypeRef::new(self.entries.len());
                self.entries.push(c);
                self.written.push(t);
                Ok(Slot::Ref(r))
            }
        }
    }

    fn slots(&mut self, ts: &'t [TypeExpression]) -> Result<Vec<Slot>, ReadError> {
        ts.iter().map(|t| self.slot(t)).collect()
    }

    /// The entry a composite type expression is, its parts pushed first.
    fn composite(&mut self, t: &'t TypeExpression) -> Result<Composite, ReadError> {
        Ok(match &t.kind {
            TypeKind::Opt(t) => Composite::Opt(self.slot(t)?),
            TypeKind::Vec(t) => Composite::Vec(self.slot(t)?),
            TypeKind::Record(fields) => Composite::Record(
                fields
                    .iter()
                    .map(|(id, t)| Ok((*id, self.slot(t)?)))
                    .collect::<Result<_, ReadError>>()?,
            ),
            TypeKind::Variant(fields) => Composite::Variant(
                fields
                    .iter()
                    .map(|(id, t)| Ok((*id, self.slot(t)?)))
                    .collect::<Result<_, ReadError>>()?,
            ),
            TypeKind::Func {
                parameters,
                results,
                annotations,
            } => Composite::Func {
                parameters: self.slots(parameters)?,
                results: self.slots(results)?,
                annotations: annotations.clone(),
            },
            TypeKind::Service(methods) => Composite::Service(
                methods
                    .iter()
                    .map(|(name, t)| Ok((name.clone(), self.slot(t)?)))
                    .collect::<Result<_, ReadError>>()?,
            ),
            TypeKind::Primitive(_) | TypeKind::Name(_) => {
                unreachable!("only a composite type expression is an entry")
            }
        })
    }
}
