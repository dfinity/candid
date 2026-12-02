//! Building a type table from Rust types, with no global state.

use std::collections::HashMap;

use candid_types::{Composite, MalformedTable, RawTypeTable, Slot, TypeRef, TypeTable};

use crate::CandidType;

/// A type table being built from Rust types: what [`CandidType::intern_type`] adds its
/// type's entries to.
///
/// It is the only state type derivation has, and the caller owns it: a type's entries
/// depend on the builder they go into and nothing else. Two things are shared, so a table
/// stays small:
///
/// - **Equal entries.** [`TypeBuilder::intern`] gives back the slot of an entry equal to
///   the one asked for, if there is one, so two `vec nat8` fields share an entry.
/// - **Named types.** [`TypeBuilder::named`] gives each [`TypeKey`] one entry. That is
///   how a recursive type is built: its entry is reserved before its parts are, so a part
///   that refers back to it finds it.
///
/// ```
/// # use candid::{CandidType, TypeBuilder};
/// # use candid_types::Slot;
/// let mut types = TypeBuilder::new();
/// let pair = <(Vec<u8>, Vec<u8>)>::intern_type(&mut types);
/// let table = types.finish().unwrap();
/// // `vec nat8` once, and the record.
/// assert_eq!(table.len(), 2);
/// # let _ = pair;
/// ```
#[derive(Debug, Default)]
pub struct TypeBuilder {
    /// The entries so far. A named type's is `record {}` while its parts are built, and
    /// is never shared then.
    entries: Vec<Composite>,
    /// Each complete entry's slot, so that an equal one is shared rather than added.
    shared: HashMap<Composite, Slot>,
    /// Each named type's slot, from the moment its entry is reserved.
    named: HashMap<TypeKey, Slot>,
}

impl TypeBuilder {
    /// An empty builder.
    pub fn new() -> Self {
        TypeBuilder::default()
    }

    /// The slot of `T`'s type, adding its entries first if they are not here yet.
    pub fn add<T: CandidType + ?Sized>(&mut self) -> Slot {
        T::intern_type(self)
    }

    /// The slot of an entry equal to `c`: one already here, or `c`, added.
    ///
    /// Equal entries denote equal types, so sharing one changes no type. Entries that are
    /// not equal may still denote equal types; those are not looked for.
    pub fn intern(&mut self, c: Composite) -> Slot {
        if let Some(&slot) = self.shared.get(&c) {
            return slot;
        }
        let slot = self.next_slot();
        self.entries.push(c.clone());
        self.shared.insert(c, slot);
        slot
    }

    /// The slot of the type named `key`: its entry if it has one already, or else a new
    /// entry, reserved before `build` makes it, so that a part of the type can refer to it.
    ///
    /// This is what a recursive type needs, and what the derive calls. A type that is not
    /// recursive can call it too: it is then built once per builder.
    pub fn named(
        &mut self,
        key: TypeKey,
        build: impl FnOnce(&mut TypeBuilder) -> Composite,
    ) -> Slot {
        if let Some(&slot) = self.named.get(&key) {
            return slot;
        }
        let slot = self.next_slot();
        let index = self.entries.len();
        self.entries.push(Composite::Record(Vec::new()));
        self.named.insert(key, slot);
        let c = build(self);
        // Shared from now on, as an entry `intern` added would be. An equal entry added
        // before this one stays, and so both do.
        self.shared.entry(c.clone()).or_insert(slot);
        self.entries[index] = c;
        slot
    }

    /// The table, checked.
    ///
    /// The types of this crate always make a well-formed one. A hand-written
    /// [`CandidType`] can make a malformed one -- a record with a field twice, say -- and
    /// that is the error.
    pub fn finish(self) -> Result<TypeTable, MalformedTable> {
        RawTypeTable::from_entries(self.entries).check()
    }

    fn next_slot(&self) -> Slot {
        Slot::Ref(TypeRef::new(self.entries.len()))
    }
}

/// What names a Rust type in a [`TypeBuilder`]: its path, and the types of its generic
/// arguments.
///
/// The path is the type's, as `concat!(module_path!(), "::", "Name")` writes it. The
/// arguments are the slots of the type's generic type arguments, interned in the same
/// builder first: so `Node<u8>` and `Node<u16>` are two types, and `Node<A>` and
/// `Node<B>` are one when `A` and `B` have one slot -- one Rust type, or two whose
/// entries the builder shares. Two Rust types of one Candid type may still have two slots,
/// and then `Node` has two entries, which are the same type.
///
/// **A key must name one type.** Two Rust types with one key share an entry, whatever
/// their Candid types: the same type from two versions of one crate, or two types of one
/// name declared in two functions of one module, which `module_path!()` does not tell
/// apart. Give each a path of its own.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TypeKey {
    path: &'static str,
    arguments: Vec<Slot>,
}

impl TypeKey {
    /// The key of the type at `path`, with the slots of its generic type arguments.
    pub fn new(path: &'static str, arguments: Vec<Slot>) -> Self {
        TypeKey { path, arguments }
    }
}
