//! Argument lists: tuples written as messages and read back, coerced, and the errors
//! that name an argument.

use candid::{
    ArgumentError, ArgumentTypes, CandidType, DecodeOwned, Encoder, Header, Limits,
    decode_arguments, encode_arguments,
};
use candid_binary::Rejection;

#[derive(CandidType, Debug, PartialEq, Clone)]
struct Transfer {
    to: String,
    amount: u64,
    memo: Option<Vec<u8>>,
}

fn transfer() -> Transfer {
    Transfer {
        to: "bob".into(),
        amount: 5,
        memo: Some(vec![1, 2]),
    }
}

/// `bytes` read as `A`, within the default limits.
fn read<A: candid::DecodeArgumentList<'static>>(bytes: &'static [u8]) -> Result<A, ArgumentError> {
    decode_arguments(bytes)
}

/// The longest argument list.
type Sixteen = (
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
);

fn rejection<T>(r: Result<T, ArgumentError>) -> Rejection {
    match r {
        Err(ArgumentError::Rejected(e)) => e.rejection().clone(),
        Err(e) => panic!("not a rejection: {e:?}"),
        Ok(_) => panic!("read"),
    }
}

#[test]
fn no_arguments() {
    let bytes = encode_arguments(&()).unwrap();
    assert_eq!(bytes, b"DIDL\x00\x00");
    let () = decode_arguments(&bytes).unwrap();
}

#[test]
fn lists_come_back() {
    let bytes = encode_arguments(&(transfer(),)).unwrap();
    assert_eq!(decode_arguments::<(Transfer,)>(&bytes), Ok((transfer(),)));

    let list = (
        1u8,
        -2i64,
        "three".to_string(),
        Some(4u32),
        vec![transfer()],
    );
    let bytes = encode_arguments(&list).unwrap();
    assert_eq!(decode_arguments(&bytes), Ok(list));

    let sixteen = (
        0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8,
    );
    let bytes = encode_arguments(&sixteen).unwrap();
    // The standard library compares tuples of up to twelve.
    let read: Sixteen = decode_arguments(&bytes).unwrap();
    assert_eq!((read.0, read.7, read.15), (0, 7, 15));
}

#[test]
fn each_argument_is_a_value_of_the_message() {
    // Two arguments, not one record of two fields.
    let bytes = encode_arguments(&(5u8, true)).unwrap();
    assert_eq!(bytes, b"DIDL\x00\x02\x7b\x7e\x05\x01");
}

#[test]
fn kept_types_write_what_built_ones_do() {
    let types = ArgumentTypes::<(Transfer, u8)>::new();
    for n in 0..3u8 {
        let arguments = (transfer(), n);
        let bytes = types.encode(&arguments).unwrap();
        assert_eq!(bytes, encode_arguments(&arguments).unwrap());
        assert_eq!(types.decode(&bytes), Ok(arguments));
    }
}

#[test]
fn a_header_kept_writes_what_one_read_does() {
    let types = ArgumentTypes::<(Transfer, Option<String>)>::new();
    let bytes = types.encode(&(transfer(), None)).unwrap();
    // A header read from a message has no bytes kept, and is written afresh.
    let read = candid::Decoder::new(&bytes).unwrap().header().clone();
    assert_eq!(&read, types.header());
    let message_of = |header: &Header| {
        let mut encoder = Encoder::new(header);
        candid::Encode::encode(&transfer(), encoder.argument().unwrap()).unwrap();
        candid::Encode::encode(&None::<String>, encoder.argument().unwrap()).unwrap();
        encoder.finish().unwrap()
    };
    assert_eq!(message_of(&read), bytes);
    assert_eq!(message_of(types.header()), bytes);
}

#[test]
fn arguments_are_coerced() {
    let bytes = encode_arguments(&(5u8, "five")).unwrap();
    // An argument the message lacks is `null`, where its type has it.
    assert_eq!(
        decode_arguments::<(u8, &str, Option<u8>)>(&bytes),
        Ok((5, "five", None))
    );
    // Arguments past the receiver's are skipped.
    assert_eq!(decode_arguments::<(u8,)>(&bytes), Ok((5,)));
    // A value is read as an `opt` of it.
    assert_eq!(
        decode_arguments::<(Option<u8>, Option<String>)>(&bytes),
        Ok((Some(5), Some("five".into())))
    );
}

#[test]
fn a_failure_names_its_argument() {
    let bytes = encode_arguments(&(5u8, "five")).unwrap();
    assert_eq!(
        decode_arguments::<(u8, u8)>(&bytes),
        Err(ArgumentError::DoesNotCoerce { argument: 1 })
    );
    assert_eq!(
        decode_arguments::<(u8, &str, u8)>(&bytes),
        Err(ArgumentError::DoesNotCoerce { argument: 2 })
    );
    assert_eq!(
        decode_arguments::<(String,)>(&bytes),
        Err(ArgumentError::DoesNotCoerce { argument: 0 })
    );
}

#[test]
fn a_rejection_after_a_failure_is_the_answer() {
    let mut bytes = encode_arguments(&(5u8, "five")).unwrap();
    bytes.push(0);
    let bytes: &'static [u8] = bytes.leak();
    // The first argument fails, but the message is malformed: that is its answer.
    assert_eq!(
        rejection(read::<(String,)>(bytes)),
        Rejection::BytesAfterValues
    );
    assert_eq!(rejection(read::<(u8,)>(bytes)), Rejection::BytesAfterValues);
}

#[test]
fn a_malformed_message_is_rejected() {
    assert_eq!(
        rejection(read::<(u8,)>(b"DIDM\x00\x01\x7b\x05")),
        Rejection::MissingMagicNumber
    );
    assert_eq!(
        rejection(read::<(u8,)>(b"DIDL\x00\x01\x7b")),
        Rejection::EndOfInput
    );
}

#[test]
fn a_message_is_read_within_the_limits_kept() {
    let arguments = (vec![(); 100],);
    let bytes = encode_arguments(&arguments).unwrap();
    let types = ArgumentTypes::<(Vec<()>,)>::new();
    assert_eq!(types.decode(&bytes), Ok(arguments));
    let mut limits = Limits::default();
    limits.values = 50;
    let types = types.with_limits(limits);
    assert!(rejection(types.decode(&bytes)).is_resource_limit());
}

#[test]
fn arguments_borrow_from_the_message() {
    let bytes = encode_arguments(&("text", vec![1u8, 2, 3])).unwrap();
    let (text, blob): (&str, &[u8]) = decode_arguments(&bytes).unwrap();
    assert_eq!((text, blob), ("text", &[1, 2, 3][..]));
}

#[test]
fn owned_arguments_outlive_the_message() {
    fn read_owned<T: DecodeOwned + CandidType>(bytes: Vec<u8>) -> T {
        let (t,) = decode_arguments::<(T,)>(&bytes).unwrap();
        t
    }
    let bytes = encode_arguments(&(transfer(),)).unwrap();
    assert_eq!(read_owned::<Transfer>(bytes), transfer());
}

#[test]
fn kept_types_are_shared_between_threads() {
    fn shared<T: Send + Sync>(_: &T) {}
    shared(&ArgumentTypes::<(Transfer,)>::new());
    // Even of a list that borrows.
    shared(&ArgumentTypes::<(&str,)>::new());
}
