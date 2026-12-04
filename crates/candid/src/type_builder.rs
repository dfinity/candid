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
///   that refers back to it finds it. [`TypeBuilder::alias`] does the same for a type that
///   is another's, as a newtype is, and reserves an entry only if a part refers back.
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
    /// Each named type's slot, from the moment its entry is reserved, and each alias's
    /// while it is built.
    named: HashMap<TypeKey, Named>,
    /// Each alias's reserved entry, and the entry it is a copy of: copied in
    /// [`TypeBuilder::finish`], once every entry is complete.
    copies: Vec<(usize, usize)>,
}

/// A [`TypeKey`]'s state in a builder.
#[derive(Debug, Clone, Copy)]
enum Named {
    /// The type's slot: an entry reserved for it, or the slot of the type it is an alias
    /// of, once built.
    Slot(Slot),
    /// An alias being built, with the entry reserved for it if a part of it has referred
    /// back to it.
    Alias(Option<Slot>),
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
        if let Some(slot) = self.find(&key) {
            return slot;
        }
        let slot = self.reserve();
        self.named.insert(key, Named::Slot(slot));
        let c = build(self);
        self.complete(slot, c);
        slot
    }

    /// The slot of the type named `key`, which is the type `build` gives the slot of: a
    /// newtype's, which is its field's type.
    ///
    /// No entry is added for it unless a part of the type refers back to it, as
    /// `struct Tree(Vec<Tree>)`'s does. Then that part gets an entry reserved for the
    /// type, which becomes a copy of the entry `build` gives: `vec Tree`, here. It is
    /// copied when the table is finished: the entry `build` gives may be one still being
    /// built, by a type this one is a part of.
    ///
    /// # Panics
    ///
    /// If the type is only itself, as `struct Loop(Box<Loop>)` is. It has no values, and
    /// no Candid type.
    pub fn alias(&mut self, key: TypeKey, build: impl FnOnce(&mut TypeBuilder) -> Slot) -> Slot {
        if let Some(slot) = self.find(&key) {
            return slot;
        }
        self.named.insert(key.clone(), Named::Alias(None));
        let built = build(self);
        let Some(&Named::Alias(reserved)) = self.named.get(&key) else {
            unreachable!("an alias stays one until it is built");
        };
        let Some(slot) = reserved else {
            self.named.insert(key, Named::Slot(built));
            return built;
        };
        // A part referred back: the reserved entry is the built one's copy, made once the
        // built one is complete, which it need not be yet: an alias reached from inside
        // the build of a type it is, through a generic argument of a key, gives that
        // type's placeholder. A key can refer back without the type doing so: then the
        // alias may be a primitive, and the reserved entry is left unused, as no type
        // refers to it.
        let r = match built {
            Slot::Primitive(_) => {
                self.named.insert(key, Named::Slot(built));
                return built;
            }
            Slot::Ref(_) if built == slot => {
                panic!("a type that is only itself has no Candid type")
            }
            Slot::Ref(r) => r,
        };
        let Slot::Ref(own) = slot else {
            unreachable!("a reserved slot is an entry's");
        };
        self.copies.push((own.index(), r.index()));
        self.named.insert(key, Named::Slot(slot));
        slot
    }

    /// The slot of `key`, if it has one already. An alias being built gets an entry
    /// reserved for it here, for a part that refers back to it.
    fn find(&mut self, key: &TypeKey) -> Option<Slot> {
        match *self.named.get(key)? {
            Named::Slot(slot) => Some(slot),
            Named::Alias(Some(slot)) => Some(slot),
            Named::Alias(None) => {
                let slot = self.reserve();
                self.named.insert(key.clone(), Named::Alias(Some(slot)));
                Some(slot)
            }
        }
    }

    /// A new entry, `record {}` until [`TypeBuilder::complete`] makes it. It is not shared
    /// until then.
    fn reserve(&mut self) -> Slot {
        let slot = self.next_slot();
        self.entries.push(Composite::Record(Vec::new()));
        slot
    }

    /// The reserved entry at `slot`, made `c`.
    fn complete(&mut self, slot: Slot, c: Composite) {
        let Slot::Ref(r) = slot else {
            unreachable!("a reserved slot is an entry's");
        };
        // Shared from now on, as an entry `intern` added would be. An equal entry added
        // before this one stays, and so both do.
        self.shared.entry(c.clone()).or_insert(slot);
        self.entries[r.index()] = c;
    }

    /// The table, checked.
    ///
    /// The types of this crate always make a well-formed one. A hand-written
    /// [`CandidType`] can make a malformed one -- a record with a field twice, say -- and
    /// that is the error.
    pub fn finish(mut self) -> Result<TypeTable, MalformedTable> {
        // An alias's copy may be of another alias's reserved entry, which is a copy too,
        // made before or after this one: follow the copies to an entry that is not one.
        let copied: HashMap<usize, usize> = self.copies.iter().copied().collect();
        for &(own, mut of) in &self.copies {
            let mut steps = 0;
            while let Some(&next) = copied.get(&of) {
                // Aliases that are only one another, as `A(Box<B>)` and `B(Box<A>)` are.
                steps += 1;
                assert!(
                    steps <= copied.len(),
                    "a type that is only itself has no Candid type"
                );
                of = next;
            }
            self.entries[own] = self.entries[of].clone();
        }
        RawTypeTable::from_entries(self.entries).check()
    }

    fn next_slot(&self) -> Slot {
        Slot::Ref(TypeRef::new(self.entries.len()))
    }
}

/// What names a Rust type in a [`TypeBuilder`]: its path, and the types of its generic
/// arguments.
///
/// The path is the type's, as `concat!(module_path!(), "::", "Name")` writes it; the
/// derive adds the line and column of the type's definition. The arguments are the slots
/// of the type's generic type arguments, interned in the same builder first: so
/// `Node<u8>` and `Node<u16>` are two types, and `Node<A>` and `Node<B>` are one when `A`
/// and `B` have one slot -- one Rust type, or two whose entries the builder shares. Two
/// Rust types of one Candid type may still have two slots, and then `Node` has two
/// entries, which are the same type.
///
/// **A key must name one type.** Two Rust types with one key share an entry, whatever
/// their Candid types. The derive's keys can meet in three ways:
///
/// - the same type from two versions of one crate;
/// - two types of one name in two functions of one module, both written by one
///   `macro_rules!` invocation, which gives them one line and column;
/// - a generic type whose Candid type depends on more than its arguments' Candid types,
///   as `struct S<T: Trait> { a: T::Output }` does: `S<A>` and `S<B>` are one key when
///   `A` and `B` have one slot, whatever their `Output`s.
///
/// A hand-written [`CandidType`] avoids these by giving each type a path of its own.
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
