# Token-transfer example

One B-SLH-DSA-128 signature authorizes a SOL or token transfer in one Solana
version-1 transaction. The program links the [verifier](../../verify/) directly
and receives the 3,692-byte signature as instruction data.

## What it shows

- A SOL transfer and a token transfer, each authorized by one signature and carried in one version-1 transaction
  within the 4,096-byte limit: `Transfer` and `TransferChecked` with SPL Token or Token-2022, and Token-2022's
  `TransferCheckedWithFee`.
- Token-2022 mints with a transfer fee or a transfer hook, and a destination that requires a memo on incoming
  transfers.
- The requests the program refuses: the signature presented with another amount, destination, wallet, token
  program or memo, the signature with one byte changed, and the signature presented a second time. Token-2022
  itself refuses a plain `Transfer` on a mint with a transfer fee or a transfer hook, and a transfer without a memo
  to a destination that requires one.

## How it works

The state account holds SOL and owns the token accounts. Its program-derived
address uses the seeds `"wallet" ∥ public key`. A bump is the extra byte Solana
uses to derive that address. A nonce counts successful transfers.

Initialization takes `0 ∥ public key` and three accounts in order, the paying
signer, writable state and System program. The state stores 41 bytes.

```text
public key (32) ∥ bump (1) ∥ nonce (8)
```

### Transfer requests

The tag and decimals each take one byte. Amount, fee and nonce are unsigned
64-bit little-endian integers. Brackets mark optional fields and the memo can be empty.

```text
tag ∥ amount ∥ [decimals] ∥ [fee] ∥ memo ∥ signature
```

| Tag | Action | Fields between amount and memo |
| ---: | --- | --- |
| 1 | SOL transfer | None |
| 2 | `Transfer` | None |
| 3 | `TransferChecked` | Decimals |
| 4 | Token-2022 `TransferCheckedWithFee` | Decimals, fee |

SOL uses the state and destination. Token transfers use the state, source token
account, mint (tags 3 and 4 only), destination and token program, in that order.
The program accepts only SPL Token and Token-2022.

- Tag 3 calls `TransferChecked` with SPL Token. With Token-2022 it calls `TransferCheckedWithFee` with an
  expected fee of zero, so a transfer between two different accounts credits exactly the signed amount, or
  fails, for example when the mint charges a fee.
- Tag 4 calls Token-2022 `TransferCheckedWithFee` with the signed fee. SPL Token refuses it.

Amounts and fees are in the token’s base units. The mint’s own settings still apply: a transfer hook, a pause,
frozen or default-frozen accounts, or a CPI guard on the source can refuse a transfer. Interest-bearing and
scaled-UI mints change the displayed amount, not the base units. A permanent delegate can move balances on its
own, confidential balances are outside these instructions, and the extra accounts a transfer hook reads are not
signed.

### What the signature covers

The program reconstructs this 32-byte message from the accounts and instruction
data. For SOL, the state is also the source. Switching token programs changes
the message and invalidates the signature.

```text
SHA-256(domain ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination
        ∥ [token program] ∥ [mint] ∥ amount ∥ [decimals] ∥ [fee] ∥ memo)
```

A context is a label that separates requests from other uses of the same key.
The program supplies `token-transfer sample` locally, so it adds no transaction
bytes. Solana charges the same for hashing this 21-byte context as for an empty one.

Hedged signing mixes fresh randomness into each signing operation
(`sign(ctx, msg, None)`). Signatures on identical messages usually differ but
can repeat. The nonce prevents replay because a successful transfer changes the
message the program expects next.

An ordinary Ed25519 account pays the transaction fee. Paying gives it no authority
over the funds.

### Memos and hooks

A transfer hook is a program the mint selects to run during a transfer.

- **Memo.** When the memo is not empty, the next account is the SPL Memo program, and the program passes it the
  memo just before the transfer: Token-2022 checks that instruction when the destination requires memos.
- **Transfer hook.** The accounts that follow go to the token program after the wallet's authority, writable or
  read-only as in the transaction and without signer privileges: a transfer-hook program and the accounts it uses. The signed
  message does not name them.
- **Account permissions.** The program refuses a request that lists the state among them, or as the source or the
  destination: the state reaches the token program only as the authority, read-only. The source and the destination
  go writable, and the mint read-only in the account the program names. Solana merges the privileges of repeated
  accounts, so the same mint repeated among the accounts that follow carries whatever the transaction marks.
  Token-2022 calls the hook program that the mint names, and passes it the wallet's state read-only, without its
  signature.
- **Account limit.** The program reads the first 10
  accounts of an instruction and ignores the others: that leaves a hook on `TransferChecked` 5 accounts, its program
  and validation account included, and 4 with a memo. `hook/` is a hook that accepts every transfer and reads no
  account.

`program/src/lib.rs` is the program, `hook/src/lib.rs` the transfer hook, and `client/src/main.rs` builds, signs,
sends and measures the transactions.

## Run

Run from the repository root on macOS with Rust, the platform tools and the Agave
command-line tools, as for `scripts/localnet.sh`. The script runs Cargo offline,
so fetch the dependencies for the workspace (including the client), program and hook first.

```sh
cargo fetch
cargo fetch --manifest-path examples/token-transfer/program/Cargo.toml
cargo fetch --manifest-path examples/token-transfer/hook/Cargo.toml
bash scripts/sample.sh
```

Compute units (CU) measure execution work. Cost units measure the share of the block budget charged to a transaction.

The script also runs `fee_change_after_signing`, which raises a mint fee after signing and checks that the transfer fails.

The script builds the program and hook with the Solana platform tools v1.57. Standalone LiteSVM runs the
transfers, including the oversized case with a separate instruction to create the associated token account.

A temporary local validator on IPv4 and IPv6 loopback runs the cases that fit. Each validator transaction also
runs in a LiteSVM mirror with copies of the validator's SPL Token, Token-2022 and Memo programs. The script checks
compute units against that mirror. Other layouts are sized only. The records are in [litesvm.jsonl](litesvm.jsonl)
and [localnet.jsonl](localnet.jsonl).

## Measured

The measurements come from `bash scripts/sample.sh` on 20 December 2026 ([localnet.jsonl](localnet.jsonl),
[litesvm.jsonl](litesvm.jsonl)). The Token-2022 `TransferChecked` rows are tag 3 requests, which the wallet runs as
`TransferCheckedWithFee` with an expected fee of zero.
The program was built with the platform tools v1.57 and run on a local Agave 4.5.0-rc.1 test validator with its own SPL Token,
Token-2022 and Memo programs, which reported the same compute units as its LiteSVM 0.18 mirror.

Each row covers eight transfers with fresh hedged signatures. The median is the higher of the two middle values.

### Space in a version-1 transaction

The recorded sizes include the fee payer’s Ed25519 signature, both resource limits
and the B-SLH-DSA-128 signature. A priority fee takes eight more bytes.
The memo case uses a six-byte memo.

| Transfer | Bytes | Free bytes | Free bytes with priority fee |
| --- | ---: | ---: | ---: |
| SOL | 3,949 | 147 | 139 |
| SPL Token `Transfer` | 4,015 | 81 | 73 |
| SPL Token `TransferChecked` | 4,049 | 47 | 39 |
| Token-2022 `Transfer` | 4,015 | 81 | 73 |
| Token-2022 `TransferChecked` | 4,049 | 47 | 39 |
| Token-2022 `TransferCheckedWithFee`, transfer-fee mint | 4,057 | 39 | 31 |
| Token-2022 `TransferChecked`, transfer-hook mint | 4,082 | 14 | 6 |
| Token-2022 `TransferChecked`, required memo | 4,088 | 8 | 0 |

### Execution and block cost

| Transfer | Median CU | Minimum CU | Maximum CU | Cost units |
| --- | ---: | ---: | ---: | ---: |
| SOL | 55,989 | 55,879 | 56,039 | 58,550 |
| SPL Token `Transfer` | 57,470 | 57,411 | 57,523 | 60,355 |
| SPL Token `TransferChecked` | 57,635 | 57,580 | 57,692 | 60,520 |
| Token-2022 `Transfer` | 59,216 | 59,151 | 59,250 | 62,197 |
| Token-2022 `TransferChecked` | 59,654 | 59,570 | 59,693 | 62,635 |
| Token-2022 `TransferCheckedWithFee`, transfer-fee mint | 60,764 | 60,648 | 60,809 | 63,747 |
| Token-2022 `TransferChecked`, transfer-hook mint | 65,187 | 65,151 | 65,247 | 68,168 |
| Token-2022 `TransferChecked`, required memo | 64,790 | 64,724 | 64,848 | 67,797 |

### Execution by program

| Transfer | Wallet including verification (CU) | Verification alone (CU) | Token program (CU) |
| --- | ---: | ---: | ---: |
| SOL | 55,989 | 55,590 | – |
| SPL Token `Transfer` | 57,394 | 55,573 | 76 |
| SPL Token `TransferChecked` | 57,530 | 55,632 | 105 |
| Token-2022 `Transfer` | 57,391 | 55,563 | 1,825 |
| Token-2022 `TransferChecked` | 57,562 | 55,551 | 2,092 |
| Token-2022 `TransferCheckedWithFee`, transfer-fee mint | 57,547 | 55,582 | 3,217 |
| Token-2022 `TransferChecked`, transfer-hook mint | 57,641 | 55,524 | 7,546 |
| Token-2022 `TransferChecked`, required memo | 58,552 | 55,552 | 2,649 |

- Wallet and verification: the compute units of the transaction less those of the token program, and less those
  of the Memo program in the memo row (3,589).
- The wallet's own share, besides verification (request parsing,
  hashing and calls to other programs), is measured separately in standalone LiteSVM. Its `rest_median` is the
  upper median of each reference transaction's compute units less its token cost and the verifier cost from its
  paired instrumented run. This remainder includes Memo and account creation when present. The wallet's own
  share is about 1,850 to 2,100 units for a token transfer, 450 for SOL and 3,000 with a memo (excluding the
  Memo program).
- Verification alone covers the verifier call, measured in LiteSVM with a build that logs the compute units
  around it (`--features measure`).
- Token program: the compute units the token program reports, the transfer hook included (56 units in the hook
  itself). At each transfer, Token-2022 derives the address of the hook's validation account, about 1,500 units per
  bump seed tried, so the hook row varies with the mint and hook addresses: 7,415 units here, 7,248 in the
  LiteSVM part of the same run.
- Cost units: what the validator counts against the block limit (`costUnits` from `getTransaction`), with the
  compute-unit and loaded-data limits of each transaction set from a simulation of it.
- LiteSVM 0.18 bundles other builds of Token-2022 and of the Memo program than the test validator (its Memo
  program uses 274 units instead of 3,589), so the LiteSVM part of the run reports other token-program figures.

### Rejected requests

Signature failures return custom error 65,536 (0x10000). Neither token program
uses this code. Both return 1 for insufficient funds.

- Changing the amount, destination, wallet, token program or memo, or replaying
  a request, changes the expected message. The measured cases failed the initial
  check for 19 zero bits in the digest and used 735 to 878 CU per transaction.
  A changed message passes that first check with probability 2^−19 (about one in 524,000).
- Changing the last signature byte required full verification, at 55,858 to 56,092 CU.
- Token-2022 accepts a plain `Transfer` on a mint without extensions (fourth row). It refuses one on a mint with a
  transfer fee or a transfer hook (custom error 31, `MintRequiredForTransfer`), and a transfer without a memo to a
  destination that requires one (custom error 36, `NoMemo`). These refusals come after the signature check, and the
  whole transaction fails, nonce included: 58,708 to 59,671 compute units.

[Throughput on Solana](../../README.md#throughput-on-solana) turns these figures into transfers per block and per
second.

### On devnet

Set `TPS_KEYS` to the directory containing `devnet-payer.json` and `devnet-program.json`. If the deployed program
matches the build, the script reuses it. Otherwise it uses `devnet-buffer.json` in the same directory to deploy or
upgrade before measuring. Medians use the higher middle value, with two-transaction cases counted separately.

Measured on devnet on 20 December 2026, with `TPS_DEVNET=1 TPS_PARTS=devnet bash scripts/tps.sh`: the
program, deployed at `5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M`, received one transaction at a time, each
transfer with a fresh hedged signature.

The program at that address is an upgradeable test deployment (see [What it
is not](#what-it-is-not)) and holds test funds only.

Every transaction used exactly the compute units of the same
transaction run locally in LiteSVM with copies of devnet's SPL Token, Token-2022 and associated token account
programs. [devnet.jsonl](devnet.jsonl) lists the 102 transactions that landed, with their ids, slots, bytes, compute
units, cost units and fees (5,000 lamports each). The token program's share comes from the log messages of the same
transactions (`getTransaction`), which the file does not keep.

Ten transfers per row. Token program figures come from transaction logs.

| Transfer | Bytes | Median CU | Minimum CU | Maximum CU | Token program (CU) | Cost units |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SOL | 3,949 | 55,956 | 55,865 | 56,052 | – | 58,517 |
| SPL Token `Transfer` | 4,015 | 57,458 | 57,409 | 57,526 | 76 | 60,343 |
| SPL Token `TransferChecked` | 4,049 | 57,629 | 57,570 | 57,642 | 105 | 60,514 |
| Token-2022 `TransferChecked` | 4,049 | 59,686 | 59,637 | 59,738 | 2,172 | 62,723 |
| Token-2022 `TransferCheckedWithFee`, transfer-fee mint | 4,057 | 61,186 | 61,113 | 61,283 | 3,681 | 64,225 |

Devnet’s Token-2022 used 80 more CU than the local validator for `TransferChecked`
and 464 more with a fee. The run measured cost per transaction, not throughput.
Besides setup, it covered these cases.

- Ten SPL Token transfers used accounts created in the preceding transaction
  (57,393 to 57,681 CU). The RPC rejected combined creation and transfer at
  4,154 and 4,156 bytes.
- Four signed requests each succeeded once. Changes to amount, destination,
  token program or signature and attempts to replay produced 19 refusals
  (error 65,536). The tests swapped SPL Token and Token-2022 in both directions.
- Six ordinary Ed25519 transfers took 228 to 292 bytes and 76 to 150 CU.

## What fits in one transaction

All eight local transfers fit, with 8 to 147 bytes left. The Memo program takes
33 bytes plus the memo itself. A `TransferChecked` memo can use up to 14 bytes,
or 6 with a priority fee.

A hook can read the source, mint, destination and authority. The remaining 14 bytes
cannot hold another distinct address and its index (33 bytes). Resolving extra
accounts requires the validation list.

The local sample ran the separate account creation
instruction with the transfer in standalone LiteSVM only. The remaining layouts are size estimates.

The paired layouts apply to either token program.
Negative values show how many bytes exceed the limit.

| Account creation | Transfer bytes | Free bytes | TransferChecked bytes | Free bytes |
| --- | ---: | ---: | ---: | ---: |
| Associated account, separate instruction | 4,154 | −58 | 4,156 | −60 |
| Associated account, wallet calls associated token program | 4,148 | −52 | 4,149 | −53 |
| Same, recipient pays fee | 4,115 | −19 | 4,116 | −20 |
| Wallet derives and funds token account | 4,113 | −17 | 4,114 | −18 |
| Same, recipient pays fee | 4,082 | 14 | 4,083 | 13 |

| Other layouts | Bytes | Free bytes |
| --- | ---: | ---: |
| Hook with validation account, before extra accounts | 4,115 | −19 |
| Confidential transfer with three proofs verified in advance | 4,303 | −207 |

Only one creation layout fits. The recipient sends the transaction and pays its fee,
so its address is already present. The wallet derives the token account address
from the recipient and mint. This differs from the associated token account address
that wallets and explorers look up.

The example measures the
bytes of that transaction and does not implement the creation. Otherwise the recipient's account is created first,
in its own transaction.

For the [typed-signer estimate](../../README.md#throughput-on-solana), the two Ed25519 SOL transfers in
[devnet.jsonl](devnet.jsonl) each leave 228 − 64 = 164 message bytes, including both limits. Adding a typed signer
to this proxy gives 3,890 bytes for B-SLH-DSA-128 and 3,898 for ML-DSA-44.

Shortening the request does not close the other gaps:

- Each program the wallet calls must be among the transaction's accounts, 32 bytes and an index: the Memo program,
  a transfer hook, the System program and the associated token account program each take 33 bytes.
- The compute-unit and loaded-data limits, 8 bytes, stay: in a version-1 transaction an absent limit counts as
  zero.
- The request itself is 9 to 18 bytes: the tag, the amount, the decimals and the fee.

Transactions of 8,192 bytes, proposed for version 1 in
[SIMD-0742](../../docs/REFERENCES.md#simd-0742-increase-txv1-size-limit-to-8192-bytes), would hold every
layout above.

For confidential `Transfer` (Token-2022 interface 4.0.0), the estimate keeps the wallet tag and replaces the
amount and decimals with a 36-byte decryptable balance and two 64-byte auditor ciphertexts. The transfer requires
three proofs of equality, ciphertext validity and range. The ZK ElGamal proof program verifies each one, in the
same transaction or beforehand into a context account. With all three verified beforehand, the transfer names the
three context accounts, each holding the verified context of its proof. The wallet supplies the three zero proof
offsets in the inner instruction. The outer transaction takes 4,049 − 9 + 36 + 128 + 3 × 33 = 4,303 bytes,
207 over the limit.

The other common extensions add nothing to the transaction: they act through the mint or the accounts.
A non-transferable mint, for example, refuses every transfer.

## What it is not

This example demonstrates transfers. It is not a wallet. Nobody outside this project has reviewed it.

A wallet deployment also addresses the following points.

- **Sample keys.** The client derives its signing keys from small fixed numbers, and on devnet from the slot
  the run starts at. Anyone can recompute them. They exist to make a run reproducible: never fund one of these
  wallets with anything whose safety depends on the key staying secret.
- **Upgrade authority.** The scripts deploy the program upgradeable, with an ordinary Ed25519 key as its upgrade
  authority. Whoever holds that key can replace the program and move every wallet's funds, which the post-quantum
  signature does not protect. A wallet deploys its program immutable, or puts the upgrade authority under the same
  protection as the funds.
- **Account types.** The program recognizes the state by its owner and its length, 41 bytes, and the signed message
  names the state's address. A program with more than one account type adds a discriminator to each, or derives
  the state's address again from its seeds at each transfer.
- **Cluster binding.** The message names the program and the state, not the cluster. Where the same program
  address and key exist on two clusters, a request signed for one can be replayed on the other. A wallet binds the
  cluster in the message: a constant compiled into each deployment, or a recent slot hash that the program checks
  against the `SlotHashes` sysvar.
- **Expiry.** A signed request stays valid until the nonce moves. A wallet adds a last valid slot to the message
  and checks it against the `Clock` sysvar.
- **Fee sponsor.** The fee payer is an Ed25519 account that the signed message does not name. A wallet without
  any Ed25519 account needs a sponsor that pays the fee and is repaid from the wallet, with the sponsor and the
  amount in the signed message.
- **Key rotation.** The key is fixed at `init`. A wallet adds an instruction, signed by the current key, that
  moves the funds and the authority to a new key.
- **Signing budget.** The signature budget is the maximum number of signing operations per key.
  For B-SLH-DSA-128 it is 2^34, about 17.2 billion, enough for about 136 per second for four years.
  The example counts only accepted transfers. A signer counts or bounds all operations across devices,
  including repeats, failures and unsent signatures, and rotates the key before reaching the limit
  ([Signature budget](../../docs/SPEC.md#signature-budget)).
