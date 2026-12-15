//! Where a decoder is in a message's values, and what it has spent: the position, the
//! values counted against [`Limits::values`], and the receiver's depth. Reads values at
//! the sender's types alone: a scalar, to hand to a receiver, and any value, to skip it.
//!
//! Skipping is `decodeValue` of `lean/Candid/Wire.lean` with the value thrown away, and
//! counts and rejects exactly as it does, so that a value the receiver drops costs what
//! one it keeps does and is checked as well. It is a loop over a stack of what is left to
//! read, not a recursion, and the stack holds an entry or two for each level open: so a
//! skipped value nests no deeper than [`Limits::depth`], counted on from the receiver's.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use candid_types::{Composite, FieldId, Primitive, Root, Slot, TypeTable, is_subtype_within};

use crate::decoder::Limits;
use crate::error::Rejection;
use crate::reader::{Read, Reader};

/// The most bytes a principal has (`lean/Spec/Types.md`, Section 3.1).
const MAX_PRINCIPAL_LENGTH: u64 = 29;

/// A value of the message not read yet: its type in the sender's table, and how many
/// records on the way to it started where it does (`lean/Candid/Wire.lean`,
/// "Termination").
#[derive(Clone, Copy, Debug)]
pub(crate) struct Pending {
    pub(crate) slot: Slot,
    pub(crate) stall: usize,
}

/// A scalar value, as read at the sender's type.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Scalar<'a> {
    /// `null` or `reserved`, which take no bytes.
    Null,
    Bool(bool),
    /// The bytes of a LEB128 `nat`.
    Nat(&'a [u8]),
    /// The bytes of an SLEB128 `int`.
    Int(&'a [u8]),
    /// A fixed-width number's bytes, least significant first.
    Fixed(&'a [u8]),
    Text(&'a str),
    /// A principal's bytes.
    Principal(&'a [u8]),
}

/// What is left to skip, and how deep: the level of the values it stands for.
enum Work<'t> {
    Value(Pending, usize),
    /// This many more elements of this type.
    Elements(Slot, u64, usize),
    /// These fields of a record, the next with this stall unless bytes were read since
    /// `start`.
    Fields {
        fields: &'t [(FieldId, Slot)],
        stall: usize,
        start: usize,
        level: usize,
    },
}

#[derive(Debug)]
pub(crate) struct Cursor<'a> {
    pub(crate) reader: Reader<'a>,
    limits: Limits,
    /// Values counted so far.
    used: u64,
    /// Values handed to the receiver so far.
    received: u64,
    /// Steps the subtype checks of references have taken so far.
    subtype_steps: u64,
    /// How deep the receiver is: the level of the value it is reading, an argument's
    /// being 0.
    depth: usize,
    /// The value handed to a receiver that it has not started on. Whoever handed it out
    /// skips it if the receiver never does.
    pub(crate) pending: Option<Pending>,
    /// Subtype answers for references, by sender's entry and receiver's entry. Only for
    /// one receiver's table at a time: cleared for each argument.
    subtypes: BTreeMap<(usize, usize), bool>,
    /// Which of the receiver's entries are infinite options, as they are asked about. For
    /// the same receiver's table as `subtypes`.
    infinite_options: BTreeMap<usize, bool>,
    /// Where a value at an infinite option was, once one has been: its coercion is
    /// undefined (`lean/Spec/Types.md`, Section 6.1), and so is the message's. The message
    /// is still read to its end first, as `decodeAt` reads it, so that an error in its
    /// bytes or a limit it runs into is the answer instead.
    pub(crate) undefined: Option<usize>,
}

impl<'a> Cursor<'a> {
    pub(crate) fn new(reader: Reader<'a>, limits: Limits) -> Self {
        Cursor {
            reader,
            limits,
            used: 0,
            received: 0,
            subtype_steps: 0,
            depth: 0,
            pending: None,
            subtypes: BTreeMap::new(),
            infinite_options: BTreeMap::new(),
            undefined: None,
        }
    }

    pub(crate) fn position(&self) -> usize {
        self.reader.position()
    }

    pub(crate) fn fail<T>(&mut self, rejection: Rejection) -> Read<T> {
        let at = self.position();
        self.reader.fail(at, rejection)
    }

    /// What a receiver returned, as the answer for its value. Once the message is
    /// rejected, that is the first rejection, which the receiver may have dropped or
    /// followed with another. An `Err` the receiver made elsewhere, such as in another
    /// decoder, rejects this message too: it is kept as the first.
    pub(crate) fn returned<T>(&mut self, v: Read<T>) -> Read<T> {
        if let Some(e) = self.reader.rejected() {
            return Err(e.clone());
        }
        match v {
            Ok(v) => Ok(v),
            Err(e) => self.reader.reject(e),
        }
    }

    /// A new receiver's table: forget the answers about the last one.
    pub(crate) fn new_receiver(&mut self) {
        self.subtypes.clear();
        self.infinite_options.clear();
    }

    /// Whether the receiver's type `u` is an infinite option, such as `type R = opt R`: a
    /// chain of options that does not end (`optLayers` in `lean/Candid/Coerce.lean`).
    ///
    /// Every entry on the chain has the same answer -- it ends, or it does not -- so the
    /// walk records it for all of them, and stops at one already known: each entry of the
    /// receiver's table is walked over once, however many layers are read through.
    pub(crate) fn is_infinite_option(&mut self, u: Root<'_>) -> bool {
        let table = u.table();
        let mut chain = Vec::new();
        let mut slot = u.slot();
        let infinite = loop {
            let Slot::Ref(r) = slot else {
                break false;
            };
            if let Some(&known) = self.infinite_options.get(&r.index()) {
                break known;
            }
            // A chain longer than the table has come back to an entry on it.
            if chain.len() > table.len() {
                break true;
            }
            chain.push(r.index());
            match table.lookup(r) {
                Some(Composite::Opt(inner)) => slot = *inner,
                _ => break false,
            }
        };
        for entry in chain {
            self.infinite_options.insert(entry, infinite);
        }
        infinite
    }

    /// Count one value against the limit, as `charge` in `lean/Candid/Wire.lean`.
    pub(crate) fn charge(&mut self) -> Read<()> {
        if self.used >= self.limits.values {
            return self.fail(Rejection::TooManyValues);
        }
        self.used += 1;
        Ok(())
    }

    /// Count one value handed to the receiver against [`Limits::received`]. Nothing is
    /// handed out once the message is rejected: the rejection is returned instead.
    pub(crate) fn receive(&mut self) -> Read<()> {
        if let Some(e) = self.reader.rejected() {
            return Err(e.clone());
        }
        if self.received >= self.limits.received {
            return self.fail(Rejection::TooManyReceived);
        }
        self.received += 1;
        Ok(())
    }

    /// One level deeper in the receiver.
    pub(crate) fn enter(&mut self) -> Read<()> {
        if self.depth >= self.limits.depth {
            return self.fail(Rejection::TooDeep);
        }
        self.depth += 1;
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// Skip the value handed out, if the receiver did not start on it.
    pub(crate) fn settle(&mut self, table: &TypeTable) -> Read<()> {
        match self.pending.take() {
            Some(p) => self.skip(table, p),
            None => Ok(()),
        }
    }

    /// Read a primitive value of type `p`, which has been counted.
    pub(crate) fn primitive(&mut self, p: Primitive) -> Read<Scalar<'a>> {
        let r = &mut self.reader;
        let fixed = |r: &mut Reader<'a>, n: u64| r.bytes(n).map(Scalar::Fixed);
        match p {
            Primitive::Null | Primitive::Reserved => Ok(Scalar::Null),
            Primitive::Empty => self.fail(Rejection::ValueOfEmpty),
            Primitive::Bool => {
                let at = r.position();
                match r.byte()? {
                    0 => Ok(Scalar::Bool(false)),
                    1 => Ok(Scalar::Bool(true)),
                    b => r.fail(at, Rejection::NotABool(b)),
                }
            }
            Primitive::Nat => r.leb128_bytes().map(Scalar::Nat),
            Primitive::Int => r.leb128_bytes().map(Scalar::Int),
            Primitive::Nat8 | Primitive::Int8 => fixed(r, 1),
            Primitive::Nat16 | Primitive::Int16 => fixed(r, 2),
            Primitive::Nat32 | Primitive::Int32 | Primitive::Float32 => fixed(r, 4),
            Primitive::Nat64 | Primitive::Int64 | Primitive::Float64 => fixed(r, 8),
            Primitive::Text => r.text().map(Scalar::Text),
            Primitive::Principal => self.id().map(Scalar::Principal),
        }
    }

    /// `M(id(v*))`: flag 1, then at most 29 bytes.
    pub(crate) fn id(&mut self) -> Read<&'a [u8]> {
        self.reference_flag()?;
        // Its length is checked before its bytes are read, as `readId` in
        // `lean/Candid/Wire.lean` does: too long is too long, whatever follows.
        let at = self.position();
        let n = self.reader.unsigned()?;
        if n > MAX_PRINCIPAL_LENGTH {
            return self.reader.fail(at, Rejection::PrincipalTooLong);
        }
        self.reader.bytes(n)
    }

    /// A function reference: flag 1, the service's principal, the method's name.
    pub(crate) fn func(&mut self) -> Read<(&'a [u8], &'a str)> {
        self.reference_flag()?;
        let id = self.id()?;
        Ok((id, self.reader.text()?))
    }

    fn reference_flag(&mut self) -> Read<()> {
        let at = self.position();
        match self.reader.byte()? {
            1 => Ok(()),
            0 => self.reader.fail(at, Rejection::OpaqueReference),
            b => self.reader.fail(at, Rejection::NotAReferenceFlag(b)),
        }
    }

    /// An `opt` tag: whether a value follows.
    pub(crate) fn opt_tag(&mut self) -> Read<bool> {
        let at = self.position();
        match self.reader.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            b => self.reader.fail(at, Rejection::NotAnOptTag(b)),
        }
    }

    /// A variant's alternative: its id and type, from its index.
    pub(crate) fn alternative(
        &mut self,
        alternatives: &[(FieldId, Slot)],
    ) -> Read<(FieldId, Slot)> {
        let at = self.position();
        let i = self.reader.unsigned()?;
        match usize::try_from(i).ok().and_then(|i| alternatives.get(i)) {
            Some(&a) => Ok(a),
            None => self.reader.fail(at, Rejection::VariantIndexOutOfRange),
        }
    }

    /// The check of a record's value (`lean/Candid/Wire.lean`, "Termination"): a record
    /// entered where as many records as the table has entries started already has no
    /// value.
    pub(crate) fn record_stall(&mut self, table: &TypeTable, stall: usize) -> Read<()> {
        if stall < table.len() {
            Ok(())
        } else {
            self.fail(Rejection::RecordWithoutValue)
        }
    }

    /// `n` elements of a fixed-width type, `width` bytes each, handed to the receiver and
    /// counted: their bytes, all at once.
    ///
    /// The one step the elements one by one would take, and the same rejection at the
    /// same byte: each element is handed out, counted, then read, so the elements before
    /// one of those runs out are read, and the next one fails at the byte after them.
    pub(crate) fn elements_counted(&mut self, n: u64, width: u64) -> Read<&'a [u8]> {
        let handed = self.limits.received - self.received;
        let room = self.limits.values - self.used;
        let left = self.reader.rest().len() as u64 / width;
        let whole = n.min(handed).min(room).min(left);
        // At most the bytes left, so no overflow.
        let bytes = self.reader.bytes(whole * width)?;
        self.received += whole;
        self.used += whole;
        if whole == n {
            return Ok(bytes);
        }
        // The next element: it cannot be handed out, or its count runs out, or else its
        // bytes do.
        self.receive()?;
        self.charge()?;
        self.fail(Rejection::EndOfInput)
    }

    /// Whether a reference of the sender's type `t` coerces to the receiver's `u`: whether
    /// `t` is a subtype of `u`. Asked once for each pair of entries, within what is left
    /// of [`Limits::subtype_steps`].
    pub(crate) fn coerces(&mut self, t: Root<'_>, u: Root<'_>) -> Read<bool> {
        let key = match (t.slot(), u.slot()) {
            (Slot::Ref(a), Slot::Ref(b)) => Some((a.index(), b.index())),
            _ => None,
        };
        if let Some(&known) = key.and_then(|k| self.subtypes.get(&k)) {
            return Ok(known);
        }
        let mut left = self.limits.subtype_steps.saturating_sub(self.subtype_steps);
        let answer = is_subtype_within(t, u, &mut left);
        self.subtype_steps = self.limits.subtype_steps - left;
        let Some(answer) = answer else {
            return self.fail(Rejection::TooManySubtypeSteps);
        };
        if let Some(k) = key {
            self.subtypes.insert(k, answer);
        }
        Ok(answer)
    }

    /// Skip the value the receiver is at: read it at the sender's type, count it and
    /// everything in it, and throw it away.
    pub(crate) fn skip(&mut self, table: &TypeTable, value: Pending) -> Read<()> {
        let level = self.depth;
        self.skip_all(table, &mut Vec::from([Work::Value(value, level)]))
    }

    /// Skip a part of the value the receiver is at: a field or an alternative, one level
    /// deeper.
    pub(crate) fn skip_part(&mut self, table: &TypeTable, value: Pending) -> Read<()> {
        let level = self.depth.saturating_add(1);
        self.skip_all(table, &mut Vec::from([Work::Value(value, level)]))
    }

    /// `n` more elements of type `slot`, of the vector the receiver is at.
    pub(crate) fn skip_elements(&mut self, table: &TypeTable, slot: Slot, n: u64) -> Read<()> {
        let level = self.depth.saturating_add(1);
        let mut work = Vec::from([Work::Elements(slot, n, level)]);
        self.skip_all(table, &mut work)
    }

    fn skip_all<'t>(&mut self, table: &'t TypeTable, work: &mut Vec<Work<'t>>) -> Read<()> {
        while let Some(w) = work.pop() {
            match w {
                Work::Value(p, level) => self.skip_one(table, p, level, work)?,
                Work::Elements(slot, n, level) => {
                    if n > 0 {
                        work.push(Work::Elements(slot, n - 1, level));
                        work.push(Work::Value(Pending { slot, stall: 0 }, level));
                    }
                }
                Work::Fields {
                    fields,
                    stall,
                    start,
                    level,
                } => {
                    if let [(_, slot), rest @ ..] = fields {
                        let here = self.position();
                        let stall = if here == start { stall } else { 0 };
                        work.push(Work::Fields {
                            fields: rest,
                            stall,
                            start: here,
                            level,
                        });
                        work.push(Work::Value(Pending { slot: *slot, stall }, level));
                    }
                }
            }
        }
        Ok(())
    }

    /// One value, at `level`: count it, read what comes before its parts, and leave its
    /// parts on `work`, one level deeper. Past the receiver's limit on depth, as
    /// [`Cursor::enter`] is.
    fn skip_one<'t>(
        &mut self,
        table: &'t TypeTable,
        p: Pending,
        level: usize,
        work: &mut Vec<Work<'t>>,
    ) -> Read<()> {
        if level > self.limits.depth {
            return self.fail(Rejection::TooDeep);
        }
        let deeper = level + 1;
        self.charge()?;
        let r = match p.slot {
            Slot::Primitive(q) => return self.primitive(q).map(drop),
            Slot::Ref(r) => r,
        };
        match table.lookup(r) {
            Some(Composite::Opt(inner)) => {
                if self.opt_tag()? {
                    let value = Pending {
                        slot: *inner,
                        stall: 0,
                    };
                    work.push(Work::Value(value, deeper));
                }
            }
            Some(Composite::Vec(inner)) => {
                let n = self.reader.unsigned()?;
                work.push(Work::Elements(*inner, n, deeper));
            }
            Some(Composite::Record(fields)) => {
                self.record_stall(table, p.stall)?;
                work.push(Work::Fields {
                    fields,
                    stall: p.stall + 1,
                    start: self.position(),
                    level: deeper,
                });
            }
            Some(Composite::Variant(alternatives)) => {
                let (_, inner) = self.alternative(alternatives)?;
                let value = Pending {
                    slot: inner,
                    stall: 0,
                };
                work.push(Work::Value(value, deeper));
            }
            Some(Composite::Service(_)) => {
                self.id()?;
            }
            Some(Composite::Func { .. }) => {
                self.func()?;
            }
            Some(Composite::Future { .. }) => {
                // Two lengths, then that many bytes; the references are not in the message.
                let m = self.reader.unsigned()?;
                self.reader.unsigned()?;
                self.reader.bytes(m)?;
            }
            // A table's every reference resolves, and a header's argument types do.
            None => {}
        }
        Ok(())
    }
}

/// How many bytes a value of `p` takes, if always the same: the fixed-width numbers, which
/// [`Cursor::primitive`] reads as [`Scalar::Fixed`].
pub(crate) fn fixed_width(p: Primitive) -> Option<u64> {
    match p {
        Primitive::Nat8 | Primitive::Int8 => Some(1),
        Primitive::Nat16 | Primitive::Int16 => Some(2),
        Primitive::Nat32 | Primitive::Int32 | Primitive::Float32 => Some(4),
        Primitive::Nat64 | Primitive::Int64 | Primitive::Float64 => Some(8),
        Primitive::Null
        | Primitive::Reserved
        | Primitive::Empty
        | Primitive::Bool
        | Primitive::Nat
        | Primitive::Int
        | Primitive::Text
        | Primitive::Principal => None,
    }
}

/// `null <: t`: `null`, `reserved` and the options (`TypeTable.acceptsNull`).
pub(crate) fn accepts_null(table: &TypeTable, slot: Slot) -> bool {
    match slot {
        Slot::Primitive(p) => matches!(p, Primitive::Null | Primitive::Reserved),
        Slot::Ref(r) => matches!(table.lookup(r), Some(Composite::Opt(_))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use candid_types::{RawTypeTable, TypeRef};

    fn r(i: usize) -> Slot {
        Slot::Ref(TypeRef::new(i))
    }

    /// The answer for each entry of `entries`, asked from the first, and how many entries
    /// that one question walked over.
    fn chain(entries: Vec<Composite>) -> (bool, Vec<(usize, bool)>) {
        let table = RawTypeTable::from(entries).check().unwrap();
        let mut cursor = Cursor::new(Reader::new(&[]), Limits::default());
        let answer = cursor.is_infinite_option(table.root(r(0)).unwrap());
        (answer, cursor.infinite_options.into_iter().collect())
    }

    #[test]
    fn a_fixed_width_is_what_a_value_takes() {
        let bytes = [0u8; 16];
        for p in Primitive::ALL {
            let mut cursor = Cursor::new(Reader::new(&bytes), Limits::default());
            let read = cursor.primitive(p).map(|s| matches!(s, Scalar::Fixed(_)));
            let fixed = matches!(read, Ok(true)).then_some(cursor.position() as u64);
            assert_eq!(fixed, fixed_width(p), "{p:?}");
        }
    }

    #[test]
    fn a_chain_is_walked_once() {
        // `opt opt opt nat`: it ends, and every entry on the way is known to.
        let ends = chain(vec![
            Composite::Opt(r(1)),
            Composite::Opt(r(2)),
            Composite::Opt(Slot::NAT),
        ]);
        assert_eq!(ends, (false, vec![(0, false), (1, false), (2, false)]));
        // `opt` of a loop of two: it does not end.
        let loops = chain(vec![
            Composite::Opt(r(1)),
            Composite::Opt(r(2)),
            Composite::Opt(r(1)),
        ]);
        assert_eq!(loops, (true, vec![(0, true), (1, true), (2, true)]));
        // Not an option at all.
        let not = chain(vec![Composite::Vec(Slot::NAT)]);
        assert_eq!(not, (false, vec![(0, false)]));
    }
}
