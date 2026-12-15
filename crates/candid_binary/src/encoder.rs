//! Writing a message. Mirrors `encode` in `lean/Candid/Wire.lean`.

use alloc::vec::Vec;

use crate::error::EncodeError;
use crate::header::{Header, WrittenHeader};
use crate::writer::{Sink, ValueWriter};

/// A message being written: its header, then a value for each argument type in order.
///
/// [`Encoder::argument`] gives the writer for each value in turn, and
/// [`Encoder::finish`] gives the message once every one is written.
///
/// It borrows its header, so one header serves every message of its types. Kept as a
/// [`WrittenHeader`], it is not even written again: each message copies its bytes.
///
/// ```
/// # use candid_binary::{Encoder, Header};
/// # use candid_types::{Slot, TypeTable};
/// let header = Header::new(TypeTable::default(), vec![Slot::NAT, Slot::TEXT]).unwrap();
/// let mut encoder = Encoder::new(&header);
/// encoder.argument()?.nat(&[5])?;
/// encoder.argument()?.text("hi")?;
/// let bytes = encoder.finish()?;
/// assert_eq!(bytes, b"DIDL\x00\x02\x7d\x71\x05\x02hi");
/// # Ok::<(), candid_binary::EncodeError>(())
/// ```
#[derive(Clone, Debug)]
pub struct Encoder<'h> {
    sink: Sink,
    header: &'h Header,
    /// How many arguments have been handed a writer.
    next: usize,
}

impl<'h> Encoder<'h> {
    /// Start a message with this header.
    pub fn new(header: &'h Header) -> Self {
        Encoder::with_buffer(header, Vec::new())
    }

    /// Start a message with this header, appended to `out`: reusing a buffer saves an
    /// allocation per message. Whatever `out` already holds is kept, in front of the
    /// message, so clear it first unless it is meant to be a prefix.
    pub fn with_buffer(header: &'h Header, mut out: Vec<u8>) -> Self {
        header.encode(&mut out);
        Encoder::after_header(header, out)
    }

    /// Start a message with this header, written already, appended to `out` as
    /// [`Encoder::with_buffer`] appends: its bytes are copied, not written again.
    pub fn with_written_header(written: &'h WrittenHeader, mut out: Vec<u8>) -> Self {
        out.extend_from_slice(written.bytes());
        Encoder::after_header(written.header(), out)
    }

    /// The encoder of a message whose header, `header`, `out` ends with.
    fn after_header(header: &'h Header, out: Vec<u8>) -> Self {
        Encoder {
            sink: Sink { out, owed: 0 },
            header,
            next: 0,
        }
    }

    /// The message's header.
    pub fn header(&self) -> &'h Header {
        self.header
    }

    /// The writer for the next argument's value, once the one before it is written.
    pub fn argument(&mut self) -> Result<ValueWriter<'_>, EncodeError> {
        if self.sink.owed != 0 {
            return Err(EncodeError::Unfinished);
        }
        let types = self.header.types();
        let Some(&slot) = types.get(self.next) else {
            return Err(EncodeError::TooManyArguments {
                expected: types.len(),
            });
        };
        self.next += 1;
        self.sink.owed = 1;
        Ok(ValueWriter::new(&mut self.sink, self.header.table(), slot))
    }

    /// The finished message, once every argument has its value.
    pub fn finish(self) -> Result<Vec<u8>, EncodeError> {
        if self.sink.owed != 0 {
            return Err(EncodeError::Unfinished);
        }
        let expected = self.header.types().len();
        if self.next < expected {
            return Err(EncodeError::MissingArguments {
                expected,
                written: self.next,
            });
        }
        Ok(self.sink.out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Decoder;
    use alloc::vec;
    use candid_types::{Slot, TypeTable};

    #[test]
    fn a_message_with_no_arguments() {
        let header = Header::new(TypeTable::default(), vec![]).unwrap();
        let bytes = Encoder::new(&header).finish().unwrap();
        assert_eq!(bytes, b"DIDL\x00\x00");
        let decoder = Decoder::new(&bytes).unwrap();
        assert_eq!((decoder.header(), decoder.position()), (&header, 6));
    }

    #[test]
    fn a_buffer_is_appended_to() {
        let header = Header::new(TypeTable::default(), vec![]).unwrap();
        let bytes = Encoder::with_buffer(&header, b"x".to_vec())
            .finish()
            .unwrap();
        assert_eq!(bytes, b"xDIDL\x00\x00");
    }

    #[test]
    fn a_written_header_starts_a_message_as_the_header_does() {
        let header = Header::new(TypeTable::default(), vec![Slot::NAT, Slot::TEXT]).unwrap();
        let written = WrittenHeader::new(header.clone());
        let message = |mut encoder: Encoder<'_>| {
            encoder.argument().unwrap().nat(&[5]).unwrap();
            encoder.argument().unwrap().text("hi").unwrap();
            encoder.finish().unwrap()
        };
        let bytes = message(Encoder::new(&header));
        assert_eq!(
            message(Encoder::with_written_header(&written, Vec::new())),
            bytes
        );
        assert_eq!(
            message(Encoder::with_written_header(&written, b"x".to_vec())),
            [b"x".as_slice(), &bytes].concat()
        );
    }

    #[test]
    fn no_value_past_the_last_argument() {
        let header = Header::new(TypeTable::default(), vec![Slot::NULL]).unwrap();
        let mut encoder = Encoder::new(&header);
        encoder.argument().unwrap().null().unwrap();
        assert_eq!(
            encoder.argument().map(drop),
            Err(EncodeError::TooManyArguments { expected: 1 })
        );
        assert_eq!(encoder.finish().unwrap(), b"DIDL\x00\x01\x7f");
    }

    #[test]
    fn every_argument_needs_a_value() {
        let header = Header::new(TypeTable::default(), vec![Slot::NAT]).unwrap();
        assert_eq!(
            Encoder::new(&header).finish(),
            Err(EncodeError::MissingArguments {
                expected: 1,
                written: 0
            })
        );
    }
}
