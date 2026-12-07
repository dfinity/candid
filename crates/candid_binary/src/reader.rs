//! A reader over a message: the bytes and a position in them. Mirrors the "Reading bytes"
//! section of `lean/Candid/Wire.lean`.
//!
//! Every read either consumes at least one byte or fails, so a loop over a count read
//! from the message ends when the bytes do, however large the count. Nothing is
//! allocated in advance for a count.

use crate::error::{DecodeError, Rejection};
use crate::leb128::{self, Signed};

#[derive(Debug)]
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    position: usize,
    /// The first rejection, which decides the message: once there is one, nothing read
    /// after it means anything, so it is the answer whatever its reader does with it.
    rejected: Option<DecodeError>,
}

pub(crate) type Read<T> = Result<T, DecodeError>;

impl<'a> Reader<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Self {
        Reader {
            bytes,
            position: 0,
            rejected: None,
        }
    }

    /// A reader of `bytes` that has read up to `position`, which is at most their length.
    pub(crate) fn starting_at(bytes: &'a [u8], position: usize) -> Self {
        debug_assert!(position <= bytes.len());
        Reader {
            bytes,
            position: position.min(bytes.len()),
            rejected: None,
        }
    }

    pub(crate) fn position(&self) -> usize {
        self.position
    }

    /// The bytes not read yet.
    pub(crate) fn rest(&self) -> &'a [u8] {
        &self.bytes[self.position..]
    }

    /// A rejection at `position`, unless the message is rejected already: then the
    /// first rejection, which decides it.
    pub(crate) fn fail<T>(&mut self, position: usize, rejection: Rejection) -> Read<T> {
        if let Some(e) = &self.rejected {
            return Err(e.clone());
        }
        self.reject(DecodeError::new(position, rejection))
    }

    /// `e` as the rejection, unless the message is rejected already: then the first
    /// rejection. The first is kept, as [`Reader::rejected`].
    pub(crate) fn reject<T>(&mut self, e: DecodeError) -> Read<T> {
        Err(self.rejected.get_or_insert(e).clone())
    }

    /// The first rejection, if there has been one.
    pub(crate) fn rejected(&self) -> Option<&DecodeError> {
        self.rejected.as_ref()
    }

    pub(crate) fn byte(&mut self) -> Read<u8> {
        match self.rest().first() {
            Some(&b) => {
                self.position += 1;
                Ok(b)
            }
            None => self.fail(self.position, Rejection::EndOfInput),
        }
    }

    /// Unsigned LEB128, saturated at `u64::MAX`; see [`leb128`].
    pub(crate) fn unsigned(&mut self) -> Read<u64> {
        match leb128::read_unsigned(self.rest()) {
            Some((n, used)) => {
                self.position += used;
                Ok(n)
            }
            None => self.fail(self.position, Rejection::EndOfInput),
        }
    }

    /// The bytes of a LEB128 or SLEB128 number, whatever its size: up to and including the
    /// first byte without its continuation bit.
    pub(crate) fn leb128_bytes(&mut self) -> Read<&'a [u8]> {
        let rest = self.rest();
        match rest.iter().position(|&b| b < 0x80) {
            Some(last) => {
                self.position += last + 1;
                Ok(&rest[..=last])
            }
            None => self.fail(self.position, Rejection::EndOfInput),
        }
    }

    /// Signed LEB128.
    pub(crate) fn signed(&mut self) -> Read<Signed> {
        match leb128::read_signed(self.rest()) {
            Some((n, used)) => {
                self.position += used;
                Ok(n)
            }
            None => self.fail(self.position, Rejection::EndOfInput),
        }
    }

    /// `n` bytes.
    pub(crate) fn bytes(&mut self, n: u64) -> Read<&'a [u8]> {
        let rest = self.rest();
        match usize::try_from(n).ok().filter(|&n| n <= rest.len()) {
            Some(n) => {
                self.position += n;
                Ok(&rest[..n])
            }
            None => self.fail(self.position, Rejection::EndOfInput),
        }
    }

    /// A blob: a length, then that many bytes.
    pub(crate) fn blob(&mut self) -> Read<&'a [u8]> {
        let n = self.unsigned()?;
        self.bytes(n)
    }

    /// Text: a blob that is UTF-8.
    pub(crate) fn text(&mut self) -> Read<&'a str> {
        let start = self.position;
        let blob = self.blob()?;
        match core::str::from_utf8(blob) {
            Ok(s) => Ok(s),
            Err(_) => self.fail(start, Rejection::TextNotUtf8),
        }
    }
}
