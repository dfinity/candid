//! `rust/bench/bench.rs`, for the rewrite: each benchmark writes and reads the values
//! 0.10's does, through the facade, and reports the same scopes, so that the two suites'
//! instruction counts compare benchmark by benchmark.
//!
//! Left out: `btreemap`, since the rewrite has no `CandidType` for maps yet, and `nns`,
//! which parses `.did` text, which is `candid_syntax`'s, a later step. Changed:
//! `option_list` and `variant_list` raise `Limits::depth` for their 4,096 levels, and
//! `extra_args` stops at 10,000 values, not the default 2^22, as 0.10's skips 10,000.
//! Added: `small_message`, where building a message's types is most of its cost.

use canbench_rs::{BenchResult, bench_fn, bench_scope};
use candid::{
    ArgumentTypes, CandidType, DecodeArgumentList, Int, Limits, Nat, Principal, decode_arguments,
    encode_arguments,
};

#[allow(clippy::all)]
mod nns;

const N: usize = 2097152;

/// A message of `value`, its one argument.
fn encode<T: CandidType>(value: &T) -> Vec<u8> {
    encode_arguments(&(value,)).unwrap()
}

/// The one argument of `bytes`, read as a `T`.
fn decode<'a, T>(bytes: &'a [u8]) -> T
where
    (T,): DecodeArgumentList<'a>,
{
    decode_arguments::<(T,)>(bytes).unwrap().0
}

/// [`round_trip`], within a `Limits::depth` of `depth`: for a value nested deeper than the
/// default 1024, as the two lists of 2,048 are, each element two levels. 0.10 has no
/// limit on Wasm, and reads these.
fn deep_round_trip<T: CandidType + for<'a> candid::Decode<'a>>(
    value: T,
    depth: usize,
) -> BenchResult {
    let mut limits = Limits::default();
    limits.depth = depth;
    bench_fn(|| {
        let bytes = {
            let _p = bench_scope("1. Encoding");
            encode(&value)
        };
        {
            // The types built for the message, as `decode_arguments` builds them.
            let _p = bench_scope("2. Decoding");
            let types = ArgumentTypes::<(T,)>::new().with_limits(limits);
            types.decode(&bytes).unwrap();
        }
    })
}

/// The usual benchmark: `value` written, then read back as a `T`.
fn round_trip<T: CandidType + for<'a> candid::Decode<'a>>(value: T) -> BenchResult {
    bench_fn(|| {
        let bytes = {
            let _p = bench_scope("1. Encoding");
            encode(&value)
        };
        {
            let _p = bench_scope("2. Decoding");
            decode::<T>(&bytes);
        }
    })
}

fn blob() -> BenchResult {
    round_trip::<Vec<u8>>(vec![0x61; N])
}

fn text() -> BenchResult {
    round_trip(String::from_utf8(vec![0x61; N]).unwrap())
}

fn vec_int16() -> BenchResult {
    round_trip::<Vec<i16>>(vec![-1; N])
}

fn vec_nat() -> BenchResult {
    round_trip::<Vec<Nat>>((0u64..262144).map(Nat::from).collect())
}

fn vec_nat64() -> BenchResult {
    round_trip::<Vec<u64>>((0u64..N as u64).collect())
}

fn vec_nat32() -> BenchResult {
    round_trip::<Vec<u32>>((0u32..N as u32).collect())
}

fn option_list() -> BenchResult {
    let n = 2048;
    #[derive(CandidType)]
    struct List {
        head: Int,
        tail: Option<Box<List>>,
    }
    let list: Option<Box<List>> = (0..n).fold(None, |acc, x| {
        Some(Box::new(List {
            head: Int::from(x),
            tail: acc,
        }))
    });
    deep_round_trip(list, 2 * n as usize + 1)
}

fn variant_list() -> BenchResult {
    let n = 2048;
    #[derive(CandidType)]
    enum VariantList {
        Nil,
        Cons(Int, Box<VariantList>),
    }
    let list: VariantList = (0..n).fold(VariantList::Nil, |acc, x| {
        VariantList::Cons(Int::from(x), Box::new(acc))
    });
    deep_round_trip(list, 2 * n as usize + 1)
}

fn nns_list_proposal() -> BenchResult {
    use crate::nns::{ListProposalInfoResponse, ProposalInfo};
    let proposal = ProposalInfo {
        id: None,
        status: 42,
        topic: 42,
        failure_reason: None,
        ballots: vec![],
        proposal_timestamp_seconds: 42,
        reward_event_round: 42,
        deadline_timestamp_seconds: Some(42),
        failed_timestamp_seconds: 42,
        reject_cost_e8s: 42,
        derived_proposal_information: None,
        latest_tally: None,
        reward_status: 42,
        decided_timestamp_seconds: 42,
        proposal: None,
        proposer: None,
        executed_timestamp_seconds: 42,
    };
    round_trip(ListProposalInfoResponse {
        proposal_info: std::iter::repeat_n(proposal, 1000).collect(),
    })
}

fn extra_args() -> BenchResult {
    let vec_null = hex::decode("4449444c036c01d6fca702016d026c00010080ade204").unwrap();
    let vec_opt_record = hex::decode("4449444c176c02017f027f6c02010002006c02000101016c02000201026c02000301036c02000401046c02000501056c02000601066c02000701076c02000801086c02000901096c02000a010a6c02000b010b6c02000c010c6c02000d020d6c02000e010e6c02000f010f6c02001001106c02001101116c02001201126c02001301136e146d150116050101010101").unwrap();
    // 0.10's skips 10,000 values before it rejects. The default `Limits::values` is 2^22.
    let mut limits = Limits::default();
    limits.values = 10_000;
    let types = ArgumentTypes::<()>::new().with_limits(limits);
    bench_fn(|| {
        assert!(types.decode(&vec_null).is_err());
        assert!(types.decode(&vec_opt_record).is_err());
    })
}

fn nns_list_neurons() -> BenchResult {
    use crate::nns::*;

    let make_neuron = |i: u64| Neuron {
        id: Some(NeuronId { id: i }),
        staked_maturity_e8s_equivalent: Some(1_000_000),
        controller: Some(Principal::from_slice(&i.to_be_bytes())),
        recent_ballots: (0..100)
            .map(|j| BallotInfo {
                vote: if j % 2 == 0 { 1 } else { 2 },
                proposal_id: Some(NeuronId { id: j }),
            })
            .collect(),
        kyc_verified: true,
        neuron_type: Some(1),
        not_for_profit: false,
        maturity_e8s_equivalent: 500_000,
        cached_neuron_stake_e8s: 10_000_000_000,
        created_timestamp_seconds: 1_700_000_000 + i,
        auto_stake_maturity: Some(true),
        aging_since_timestamp_seconds: 1_700_000_000,
        hot_keys: (0..5)
            .map(|j| Principal::from_slice(&[j as u8; 10]))
            .collect(),
        account: vec![i as u8; 32],
        joined_community_fund_timestamp_seconds: Some(1_700_000_000),
        dissolve_state: Some(DissolveState::DissolveDelaySeconds(15_778_800)),
        followees: (0..10)
            .map(|topic| {
                (
                    topic,
                    Followees {
                        followees: (0..5).map(|f| NeuronId { id: f as u64 }).collect(),
                    },
                )
            })
            .collect(),
        neuron_fees_e8s: 10_000,
        transfer: Some(NeuronStakeTransfer {
            to_subaccount: vec![0u8; 32],
            neuron_stake_e8s: 10_000_000_000,
            from: Some(Principal::from_slice(&[1u8; 10])),
            memo: 42,
            from_subaccount: vec![0u8; 32],
            transfer_timestamp: 1_700_000_000,
            block_height: 1_000_000,
        }),
        known_neuron_data: Some(KnownNeuronData {
            name: format!("neuron-{}", i),
            description: Some(format!("A known neuron #{}", i)),
        }),
        spawn_at_timestamp_seconds: None,
    };

    let neuron_infos: Vec<(u64, nns::NeuronInfo)> = (0..100)
        .map(|i| {
            (
                i,
                nns::NeuronInfo {
                    dissolve_delay_seconds: 15_778_800,
                    recent_ballots: (0..100)
                        .map(|j| BallotInfo {
                            vote: 1,
                            proposal_id: Some(NeuronId { id: j }),
                        })
                        .collect(),
                    neuron_type: Some(1),
                    created_timestamp_seconds: 1_700_000_000,
                    state: 1,
                    stake_e8s: 10_000_000_000,
                    joined_community_fund_timestamp_seconds: Some(1_700_000_000),
                    retrieved_at_timestamp_seconds: 1_700_000_000,
                    known_neuron_data: Some(KnownNeuronData {
                        name: format!("neuron-{}", i),
                        description: Some(format!("Known neuron #{}", i)),
                    }),
                    voting_power: 20_000_000_000,
                    age_seconds: 31_557_600,
                },
            )
        })
        .collect();

    round_trip(nns::ListNeuronsResponse {
        neuron_infos,
        full_neurons: (0..100).map(make_neuron).collect(),
    })
}

fn subtype_decode() -> BenchResult {
    #[derive(CandidType)]
    struct RecordV2 {
        id: u64,
        name: String,
        balance: u64,
        active: bool,
        score: f64,
        owner: Principal,
        data: Vec<u8>,
        count: u32,
        extra_field_1: String,
        extra_field_2: u64,
        extra_field_3: Option<String>,
        extra_field_4: Vec<u8>,
        extra_field_5: bool,
        extra_field_6: f64,
        extra_field_7: Principal,
        extra_field_8: u32,
    }

    #[derive(CandidType)]
    struct RecordV1 {
        id: u64,
        name: String,
        balance: u64,
        active: bool,
    }

    let records: Vec<RecordV2> = (0..1000)
        .map(|i| RecordV2 {
            id: i as u64,
            name: format!("record-{}", i),
            balance: i as u64 * 1000,
            active: i % 2 == 0,
            score: i as f64 * 1.5,
            owner: Principal::from_slice(&(i as u32).to_be_bytes()),
            data: vec![i as u8; 64],
            count: i as u32,
            extra_field_1: format!("extra-{}", i),
            extra_field_2: i as u64 * 42,
            extra_field_3: Some(format!("optional-{}", i)),
            extra_field_4: vec![i as u8; 16],
            extra_field_5: i % 3 == 0,
            extra_field_6: i as f64 * 2.7,
            extra_field_7: Principal::from_slice(&(i as u32 + 1000).to_be_bytes()),
            extra_field_8: i as u32 * 7,
        })
        .collect();

    bench_fn(|| {
        let bytes = {
            let _p = bench_scope("1. Encoding");
            encode(&records)
        };
        {
            let _p = bench_scope("2. Decoding");
            decode::<Vec<RecordV1>>(&bytes);
        }
    })
}

/// A `vec` of service references, of a service of 20 methods: the one benchmark that
/// checks references' types, by subtyping. Written and read as `Value`s, at a table
/// written by hand, as 0.10's are `IDLValue`s.
fn vec_service() -> BenchResult {
    use candid::{Decoder, Encode, Encoder, Header, Slot, Value};
    use candid_types::{Composite, RawTypeTable, TypeRef};

    let method = Composite::Func {
        parameters: vec![Slot::TEXT],
        results: vec![Slot::NAT64],
        annotations: vec![],
    };
    let methods = (0..20)
        .map(|i| (format!("method_{:02}", i), Slot::Ref(TypeRef::new(0))))
        .collect();
    let service = Composite::Service(methods);
    let vec_service = Composite::Vec(Slot::Ref(TypeRef::new(1)));
    let table = RawTypeTable::from(vec![method, service, vec_service])
        .check()
        .unwrap();
    let slot = Slot::Ref(TypeRef::new(2));
    let header = Header::new(table, vec![slot]).unwrap();
    let services = Value::Vec(
        (0..1000u64)
            .map(|i| Value::Service(Box::new(Principal::from_slice(&i.to_be_bytes()))))
            .collect(),
    );

    bench_fn(|| {
        let bytes = {
            let _p = bench_scope("1. Encoding");
            let mut encoder = Encoder::new(&header);
            services.encode(encoder.argument().unwrap()).unwrap();
            encoder.finish().unwrap()
        };
        {
            let _p = bench_scope("2. Decoding");
            let mut decoder = Decoder::new(&bytes).unwrap();
            let expected = header.table().root(slot).unwrap();
            decoder.argument::<Value>(expected).unwrap().unwrap();
            decoder.finish().unwrap();
        }
    })
}

fn result_variant() -> BenchResult {
    #[derive(CandidType)]
    struct AccountResponse {
        account: Principal,
        balance_real: i128,
        balance_fake: i128,
        balance_ledger: i128,
        last_update: u64,
        overdraft_limit: u128,
        name: String,
    }

    #[derive(CandidType)]
    enum AccountError {
        NotAuthorized(Principal),
        AccountNotFound,
        InsufficientBalance { needed: u128, available: i128 },
        InternalError(String),
    }

    #[derive(CandidType)]
    enum AccountResult {
        Ok(AccountResponse),
        Err(AccountError),
    }

    let results: Vec<AccountResult> = (0..1000)
        .map(|i| {
            if i % 4 == 0 {
                AccountResult::Err(AccountError::InsufficientBalance {
                    needed: i as u128 * 1000,
                    available: i as i128 * 100,
                })
            } else if i % 4 == 1 {
                AccountResult::Err(AccountError::NotAuthorized(Principal::from_slice(
                    &(i as u32).to_be_bytes(),
                )))
            } else {
                AccountResult::Ok(AccountResponse {
                    account: Principal::from_slice(&(i as u32).to_be_bytes()),
                    balance_real: i as i128 * 1_000_000,
                    balance_fake: 0,
                    balance_ledger: i as i128 * 1_000_000,
                    last_update: 1_700_000_000 + i as u64,
                    overdraft_limit: 10_000_000_000,
                    name: format!("account-{}", i),
                })
            }
        })
        .collect();
    round_trip(results)
}

fn wide_record() -> BenchResult {
    use crate::nns::GovernanceCachedMetrics;

    let buckets: Vec<(u64, f64)> = (0..20)
        .map(|i| (i * 15_778_800, i as f64 * 1_000_000.0))
        .collect();
    let count_buckets: Vec<(u64, u64)> = (0..20).map(|i| (i * 15_778_800, i * 100)).collect();

    let metrics = GovernanceCachedMetrics {
        total_maturity_e8s_equivalent: 50_000_000_000_000,
        not_dissolving_neurons_e8s_buckets: buckets.clone(),
        dissolving_neurons_staked_maturity_e8s_equivalent_sum: 1_000_000_000,
        garbage_collectable_neurons_count: 42,
        dissolving_neurons_staked_maturity_e8s_equivalent_buckets: buckets.clone(),
        neurons_with_invalid_stake_count: 3,
        not_dissolving_neurons_count_buckets: count_buckets.clone(),
        ect_neuron_count: 100,
        total_supply_icp: 500_000_000_000_000_000,
        neurons_with_less_than_6_months_dissolve_delay_count: 5_000,
        dissolved_neurons_count: 10_000,
        community_fund_total_maturity_e8s_equivalent: 1_000_000_000_000,
        total_staked_e8s_seed: 2_000_000_000_000,
        total_staked_maturity_e8s_equivalent_ect: 500_000_000,
        total_staked_e8s: 100_000_000_000_000_000,
        not_dissolving_neurons_count: 30_000,
        total_locked_e8s: 80_000_000_000_000_000,
        neurons_fund_total_active_neurons: 200,
        total_staked_maturity_e8s_equivalent: 5_000_000_000_000,
        not_dissolving_neurons_e8s_buckets_ect: buckets.clone(),
        total_staked_e8s_ect: 3_000_000_000_000,
        not_dissolving_neurons_staked_maturity_e8s_equivalent_sum: 2_000_000_000,
        dissolved_neurons_e8s: 500_000_000_000,
        dissolving_neurons_e8s_buckets_seed: buckets.clone(),
        neurons_with_less_than_6_months_dissolve_delay_e8s: 1_000_000_000_000,
        not_dissolving_neurons_staked_maturity_e8s_equivalent_buckets: buckets.clone(),
        dissolving_neurons_count_buckets: count_buckets.clone(),
        dissolving_neurons_e8s_buckets_ect: buckets.clone(),
        dissolving_neurons_count: 15_000,
        dissolving_neurons_e8s_buckets: buckets.clone(),
        total_staked_maturity_e8s_equivalent_seed: 700_000_000,
        community_fund_total_staked_e8s: 5_000_000_000_000,
        not_dissolving_neurons_e8s_buckets_seed: buckets,
        timestamp_seconds: 1_700_000_000,
        seed_neuron_count: 500,
    };

    round_trip::<Vec<GovernanceCachedMetrics>>(std::iter::repeat_n(metrics, 100).collect())
}

fn large_variant() -> BenchResult {
    #[derive(CandidType, Clone)]
    enum LargeAction {
        Transfer {
            from: Principal,
            to: Principal,
            amount: u64,
            memo: Option<u64>,
        },
        Approve {
            spender: Principal,
            amount: u64,
            expires_at: Option<u64>,
        },
        Burn {
            amount: u64,
        },
        Mint {
            to: Principal,
            amount: u64,
        },
        SetFee(u64),
        SetAdmin(Principal),
        Pause,
        Unpause,
        Upgrade(Vec<u8>),
        AddMinter(Principal),
        RemoveMinter(Principal),
        SetName(String),
        SetSymbol(String),
        SetLogo(String),
        SetMetadata {
            key: String,
            value: String,
        },
        CreateProposal {
            title: String,
            summary: String,
            url: String,
        },
        Vote {
            proposal_id: u64,
            vote: bool,
        },
        Execute(u64),
        Reject(u64),
        RegisterNeuron {
            stake: u64,
            dissolve_delay: u64,
        },
        DisburseNeuron {
            neuron_id: u64,
            to: Principal,
            amount: Option<u64>,
        },
    }

    let actions: Vec<LargeAction> = (0..2100)
        .map(|i| {
            let p = Principal::from_slice(&(i as u32).to_be_bytes());
            match i % 21 {
                0 => LargeAction::Transfer {
                    from: p,
                    to: p,
                    amount: i as u64 * 100,
                    memo: Some(42),
                },
                1 => LargeAction::Approve {
                    spender: p,
                    amount: i as u64,
                    expires_at: Some(1_700_000_000),
                },
                2 => LargeAction::Burn {
                    amount: i as u64 * 50,
                },
                3 => LargeAction::Mint {
                    to: p,
                    amount: i as u64 * 1000,
                },
                4 => LargeAction::SetFee(i as u64),
                5 => LargeAction::SetAdmin(p),
                6 => LargeAction::Pause,
                7 => LargeAction::Unpause,
                8 => LargeAction::Upgrade(vec![i as u8; 32]),
                9 => LargeAction::AddMinter(p),
                10 => LargeAction::RemoveMinter(p),
                11 => LargeAction::SetName(format!("name-{}", i)),
                12 => LargeAction::SetSymbol(format!("SYM{}", i)),
                13 => LargeAction::SetLogo(format!("https://example.com/logo-{}.png", i)),
                14 => LargeAction::SetMetadata {
                    key: format!("key-{}", i),
                    value: format!("val-{}", i),
                },
                15 => LargeAction::CreateProposal {
                    title: format!("Proposal {}", i),
                    summary: format!("Summary for {}", i),
                    url: format!("https://example.com/{}", i),
                },
                16 => LargeAction::Vote {
                    proposal_id: i as u64,
                    vote: i % 2 == 0,
                },
                17 => LargeAction::Execute(i as u64),
                18 => LargeAction::Reject(i as u64),
                19 => LargeAction::RegisterNeuron {
                    stake: i as u64 * 100_000_000,
                    dissolve_delay: 15_778_800,
                },
                _ => LargeAction::DisburseNeuron {
                    neuron_id: i as u64,
                    to: p,
                    amount: Some(i as u64 * 100),
                },
            }
        })
        .collect();
    round_trip(actions)
}

fn double_option() -> BenchResult {
    #[derive(CandidType)]
    struct UpdateRequest {
        target_balance: Option<Option<i128>>,
        expiration: Option<Option<u64>>,
        spending_limit: Option<Option<u128>>,
        description: Option<Option<String>>,
        account: Principal,
    }

    let requests: Vec<UpdateRequest> = (0..1000)
        .map(|i| match i % 3 {
            0 => UpdateRequest {
                target_balance: None,
                expiration: None,
                spending_limit: None,
                description: None,
                account: Principal::from_slice(&(i as u32).to_be_bytes()),
            },
            1 => UpdateRequest {
                target_balance: Some(None),
                expiration: Some(None),
                spending_limit: Some(None),
                description: Some(None),
                account: Principal::from_slice(&(i as u32).to_be_bytes()),
            },
            _ => UpdateRequest {
                target_balance: Some(Some(i as i128 * 1_000_000)),
                expiration: Some(Some(1_700_000_000 + i as u64)),
                spending_limit: Some(Some(i as u128 * 500)),
                description: Some(Some(format!("update-{}", i))),
                account: Principal::from_slice(&(i as u32).to_be_bytes()),
            },
        })
        .collect();
    round_trip(requests)
}

fn multi_arg() -> BenchResult {
    let principals: Vec<Principal> = (0..1000)
        .map(|i| Principal::from_slice(&(i as u64).to_be_bytes()))
        .collect();
    let amounts: Vec<u64> = (0..1000).map(|i| i * 1_000_000).collect();
    let memos: Vec<String> = (0..1000).map(|i| format!("memo-{}", i)).collect();

    bench_fn(|| {
        let bytes = {
            let _p = bench_scope("1. Encoding");
            encode_arguments(&(&principals, &amounts, &memos)).unwrap()
        };
        {
            let _p = bench_scope("2. Decoding");
            decode_arguments::<(Vec<Principal>, Vec<u64>, Vec<String>)>(&bytes).unwrap();
        }
    })
}

/// The encoded length of the `nat` and `int` of the bignum benchmarks.
const BIGNUM_LEN: usize = 1 << 20;

/// A message of one `nat` (0x7d) or `int` (0x7c), of LEB128 `body`.
fn single_nat_int_arg(type_opcode: u8, body: &[u8]) -> Vec<u8> {
    let mut bytes = b"DIDL\x00\x01".to_vec();
    bytes.push(type_opcode);
    bytes.extend_from_slice(body);
    bytes
}

fn nat_bignum() -> BenchResult {
    let mut body = vec![0xffu8; BIGNUM_LEN - 1];
    body.push(0x7f);
    let value: Nat = decode(&single_nat_int_arg(0x7d, &body));
    round_trip(value)
}

fn int_bignum() -> BenchResult {
    let mut body = vec![0xffu8; BIGNUM_LEN - 1];
    body.push(0x00);
    let value: Int = decode(&single_nat_int_arg(0x7c, &body));
    round_trip(value)
}

/// 1,000 messages of one small record, an ICRC-1 transfer's: where building a message's
/// types costs more than its values. Each message is written and read with its types built
/// for it, as `encode_arguments` and `decode_arguments` do, and then with types built
/// once, as [`ArgumentTypes`] keeps them.
fn small_message() -> BenchResult {
    #[derive(CandidType)]
    struct Account {
        owner: Principal,
        subaccount: Option<Vec<u8>>,
    }

    #[derive(CandidType)]
    struct TransferArg {
        from_subaccount: Option<Vec<u8>>,
        to: Account,
        amount: Nat,
        fee: Option<Nat>,
        memo: Option<Vec<u8>>,
        created_at_time: Option<u64>,
    }

    let arguments = (TransferArg {
        from_subaccount: None,
        to: Account {
            owner: Principal::from_slice(&[1; 29]),
            subaccount: Some(vec![0; 32]),
        },
        amount: Nat::from(1_000_000u64),
        fee: Some(Nat::from(10_000u64)),
        memo: Some(vec![7; 8]),
        created_at_time: Some(1_700_000_000_000_000_000),
    },);
    let messages = 1000;

    bench_fn(|| {
        let bytes = {
            let _p = bench_scope("1. Encoding");
            let mut bytes = Vec::new();
            for _ in 0..messages {
                bytes = encode_arguments(&arguments).unwrap();
            }
            bytes
        };
        {
            let _p = bench_scope("2. Decoding");
            for _ in 0..messages {
                decode_arguments::<(TransferArg,)>(&bytes).unwrap();
            }
        }
        let types = {
            let _p = bench_scope("3. Building the types once");
            ArgumentTypes::<(TransferArg,)>::new()
        };
        {
            let _p = bench_scope("4. Encoding, types kept");
            for _ in 0..messages {
                types.encode(&arguments).unwrap();
            }
        }
        {
            let _p = bench_scope("5. Decoding, types kept");
            for _ in 0..messages {
                types.decode(&bytes).unwrap();
            }
        }
    })
}

/// Each benchmark as the query canbench calls, `__canbench__<name>`. canbench's own
/// `#[bench]` cannot be used: it expands to `#[ic_cdk::query]`, whose code names a crate
/// `candid`, meaning 0.10, and here `candid` is the rewrite's facade.
macro_rules! benchmarks {
    ($($name:ident),* $(,)?) => {$(
        const _: () = {
            #[unsafe(export_name = concat!("canister_query __canbench__", stringify!($name)))]
            extern "C" fn query() {
                ic_cdk::api::call::reply(($name(),));
            }
        };
    )*};
}

benchmarks!(
    blob,
    text,
    vec_int16,
    vec_nat,
    vec_nat64,
    vec_nat32,
    option_list,
    variant_list,
    nns_list_proposal,
    extra_args,
    nns_list_neurons,
    subtype_decode,
    vec_service,
    result_variant,
    wide_record,
    large_variant,
    double_option,
    multi_arg,
    nat_bignum,
    int_bignum,
    small_message
);

fn main() {}
