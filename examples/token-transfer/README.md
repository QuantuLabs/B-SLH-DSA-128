# Token-transfer example

A small Solana program that holds SOL and tokens, of SPL Token or Token-2022, for one B-SLH-DSA-128 public key and
moves them when a request carries a valid signature by that key. Each transfer is one version-1 transaction: the
3,692-byte signature travels as instruction data, and the program checks it with the verifier crate of this
repository (`verify/`), linked into the program.

## What it shows

- A SOL transfer and a token transfer, each authorised by one signature and carried in one version-1 transaction
  within the 4,096-byte limit: `Transfer` and `TransferChecked` with SPL Token or Token-2022, and Token-2022's
  `TransferCheckedWithFee`.
- Token-2022 mints with a transfer fee or a transfer hook, and a destination that requires a memo on incoming
  transfers.
- The requests the program refuses: the signature presented with another amount, destination, wallet, token
  program or memo, the signature with one byte changed, and the signature presented a second time. Token-2022
  itself refuses a plain `Transfer` on a mint with a transfer fee or a transfer hook, and a transfer without a memo
  to a destination that requires one.
- Both parameter sets. The program records the set with the key (set byte 0 for `B34_37C`, 1 for `B32_37`, as in
  `program/`) and verifies under the recorded set.

## How it works

- **State.** A program-derived account at `"wallet" ∥ set ∥ public key` holds 42 bytes: the public key, the set,
  the bump seed and a 64-bit nonce. It holds the SOL and owns the token accounts. The `init` instruction creates it.
- **Request.** The instruction data is a tag, the fields of the transfer, a memo and the signature. Tag 1 moves
  SOL and 2 is `Transfer`, each with the amount; 3 is `TransferChecked`, with the amount and the decimals; 4 is
  Token-2022's `TransferCheckedWithFee`, with the amount, the decimals and the fee. The memo may be empty. The
  accounts are the state, the source token account, the mint for tags 3 and 4, the destination and the token
  program; a SOL transfer takes the state and the destination only.
- **Signed message.** `SHA-256(domain ∥ program id ∥ state ∥ nonce ∥ tag ∥ source ∥ destination ∥ [token
  program] ∥ [mint] ∥ amount ∥ [decimals] ∥ [fee] ∥ memo)`, signed under the context string `token-transfer
  sample`, which keeps the requests apart from what the key signs under any other context. The program holds the
  context, so it adds no byte to the transaction, and the SHA-256 syscall charges the same for 21 bytes as for an
  empty context. The program rebuilds the message from the accounts and the instruction data, so the signature
  covers the token program, the source, the destination, the mint, the amount, the fee and the memo. The program
  accepts SPL Token and Token-2022 only, and a request signed for one of them fails with the other.
- **Memo.** When the memo is not empty, the next account is the SPL Memo program, and the program passes it the
  memo just before the transfer: Token-2022 checks that instruction when the destination requires memos.
- **Transfer hook.** The accounts that follow go to the token program after the wallet's authority, writable or
  read-only as in the transaction but never as signers: a transfer-hook program and the accounts it uses. The signed
  message does not name them. The program refuses a request that lists the state among them, or as the source or the
  destination: the state reaches the token program only as the authority, read-only. The source and the destination
  go writable and the mint read-only, whatever the transaction marks. Token-2022 calls the hook program that the
  mint names, and passes it the wallet's state read-only, without its signature. The program reads the first 10
  accounts of an instruction and ignores the others: that leaves a hook on `TransferChecked` 5 accounts, its program
  and validation account included, and 4 with a memo. `hook/` is a hook that accepts every transfer and reads no
  account.
- **Replay.** A transfer increments the nonce, so the next request needs a new signature. Signing is hedged
  (`sign(ctx, msg, None)`). Signing the same message twice normally gives different signatures, but they can
  repeat. Replay protection rests on the nonce in the message, never on the signature bytes.
- **Fees.** An ordinary Ed25519 account pays the transaction fee. It has no authority over the funds.

`program/src/lib.rs` is the program, `hook/src/lib.rs` the transfer hook, and `client/src/main.rs` builds, signs,
sends and measures the transactions.

## Run

```sh
bash scripts/sample.sh
```

The script builds the program and hook with the Solana platform tools v1.57. Standalone LiteSVM runs the
transfers, including the oversized case with a separate instruction to create the associated token account.
A throwaway local validator on IPv4 and IPv6 loopback runs the cases that fit. Each validator transaction also
runs in a LiteSVM mirror with copies of the validator's SPL Token, Token-2022 and Memo programs. The script checks
compute units against that mirror. Other layouts are sized only. The records are in [litesvm.jsonl](litesvm.jsonl)
and [localnet.jsonl](localnet.jsonl). It needs what `scripts/localnet.sh`
needs: Rust, the platform tools, the Agave command-line tools and macOS. Cargo runs offline: fetch the pinned crates
first with `cargo fetch` at the root of the repository, whose workspace holds `client/`, and with
`cargo fetch --manifest-path examples/token-transfer/program/Cargo.toml`, and the same for `hook/`.

## Measured

`B34_37C`, measured with `bash scripts/sample.sh` ([localnet.jsonl](localnet.jsonl), [litesvm.jsonl](litesvm.jsonl)):
program built with the platform tools v1.57, run on a local Agave 4.5.0-rc.1 test validator with its own SPL Token,
Token-2022 and Memo programs, which reported the same compute units as its LiteSVM 0.18 mirror. Eight
transfers of each kind, each with a fresh hedged signature; the median is the higher of the two middle values.

| Transfer | Bytes (of 4,096) | Left (with a priority fee) | Compute units, median (range) | Wallet and verification | Of which verification | Token program | Cost units |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| SOL | 3,949 | 147 (139) | 56,039 (55,977 to 56,114) | 56,039 | 55,551 | – | 58,600 |
| SPL Token `Transfer` | 4,015 | 81 (73) | 57,491 (57,437 to 57,531) | 57,415 | 55,568 | 76 | 60,376 |
| SPL Token `TransferChecked` | 4,049 | 47 (39) | 57,617 (57,585 to 57,703) | 57,512 | 55,549 | 105 | 60,502 |
| Token-2022 `Transfer` | 4,015 | 81 (73) | 59,243 (59,157 to 59,287) | 57,418 | 55,564 | 1,825 | 62,224 |
| Token-2022 `TransferChecked` | 4,049 | 47 (39) | 59,494 (59,427 to 59,598) | 57,533 | 55,573 | 1,961 | 62,475 |
| Token-2022 `TransferCheckedWithFee`, transfer-fee mint | 4,057 | 39 (31) | 60,725 (60,688 to 60,828) | 57,508 | 55,549 | 3,217 | 63,716 |
| Token-2022 `TransferChecked`, transfer-hook mint | 4,082 | 14 (6) | 65,052 (65,009 to 65,146) | 57,637 | 55,551 | 7,415 | 68,041 |
| Token-2022 `TransferChecked`, memo required, 6-byte memo | 4,088 | 8 (0) | 64,665 (64,602 to 64,743) | 58,558 | 55,560 | 2,518 | 67,672 |

- Bytes: the fee payer's Ed25519 signature, the message with its compute-unit and loaded-data limits, and the
  3,692-byte signature. Left: what remains of the 4,096 bytes; in parentheses, with a priority fee (8 bytes).
- Wallet and verification: the compute units of the transaction less those of the token program, and less those
  of the Memo program in the memo row (3,589). The wallet's own share, besides verification (request parsing,
  hashing and calls to other programs), is measured separately in standalone LiteSVM. Its `rest_median` is the
  upper median of each reference transaction's compute units less its token cost and the verifier cost from its
  paired instrumented run. This remainder includes Memo and account creation when present. The wallet's own
  share is about 1,850 to 2,100 units for a token transfer, 450 for SOL and 3,000 with a memo (excluding the
  Memo program).
- Of which verification: the verifier call alone, measured in LiteSVM with a build that logs the compute units
  around it (`--features measure`).
- Token program: the compute units the token program reports, the transfer hook included (56 units in the hook
  itself). At each transfer, Token-2022 derives the address of the hook's validation account, about 1,500 units per
  bump seed tried, so the hook row varies with the mint and hook addresses: 7,415 units here, 7,248 in the
  LiteSVM part of the same run.
- Cost units: what the validator counts against the block limit (`costUnits` from `getTransaction`), with the
  compute-unit and loaded-data limits of each transaction set from a simulation of it.
- LiteSVM 0.18 bundles other builds of Token-2022 and of the Memo program than the test validator (its Memo
  program uses 274 units instead of 3,589), so the LiteSVM part of the run reports other token-program figures.
- `B32_37`: the same bytes and about 500 fewer compute units (SOL 55,495, SPL Token `Transfer` 57,004 and
  `TransferChecked` 57,133; Token-2022 `Transfer` 58,736, `TransferChecked` 58,994, with fee 60,264, with hook
  64,560, with memo 64,185).
- A refused request fails with custom error 65,536 (0x10000), a code that neither token program uses: both
  return 1 for insufficient funds. Another amount, destination, wallet, token program or memo, or a replay, changes
  the message; the verifier then rejects the signature at the 19 zero bits of the message digest, which a changed
  message passes with probability 2^−19 (about one in 524,000): 769 to 912 compute units for the whole
  transaction. A signature with its last byte changed costs a full verification: 55,963 to 56,134 units.
- Token-2022 accepts a plain `Transfer` on a mint without extensions (fourth row). It refuses one on a mint with a
  transfer fee or a transfer hook (custom error 31, `MintRequiredForTransfer`), and a transfer without a memo to a
  destination that requires one (custom error 36, `NoMemo`). These refusals come after the signature check, and the
  whole transaction fails, nonce included: 58,825 to 59,658 compute units.

[Throughput on Solana](../../README.md#throughput-on-solana) turns these figures into transfers per block and per
second.

### On devnet

Set `TPS_KEYS` to the directory containing `devnet-payer.json` and `devnet-program.json`. If the deployed program
matches the build, the script reuses it. Otherwise it uses `devnet-buffer.json` in the same directory to deploy or
upgrade before measuring. Medians use the higher middle value, with two-transaction cases counted separately.

Measured on devnet on 19 December 2026, `B34_37C`, with `TPS_DEVNET=1 TPS_PARTS=devnet bash scripts/tps.sh`: the
program, deployed at `5Lps1YY5ibGB7gqcuSQxoJkCDwZnYoheqW4daueHce3M`, received one transaction at a time, each
transfer with a fresh hedged signature. The program at that address is an upgradeable test deployment (see [What it
is not](#what-it-is-not)) and holds test funds only. Every transaction used exactly the compute units of the same
transaction run locally in LiteSVM with copies of devnet's SPL Token, Token-2022 and associated token account
programs. [devnet.jsonl](devnet.jsonl) lists the 102 transactions that landed, with their ids, slots, bytes, compute
units, cost units and fees (5,000 lamports each). The token program's share comes from the log messages of the same
transactions (`getTransaction`), which the file does not keep.

| Transfer, ten of each | Bytes (of 4,096) | Compute units, median (range) | Token program (transaction logs) | Cost units |
| --- | ---: | --- | ---: | ---: |
| SOL | 3,949 | 55,996 (55,916 to 56,070) | – | 58,557 |
| SPL Token `Transfer` | 4,015 | 57,504 (57,416 to 57,596) | 76 | 60,389 |
| SPL Token `TransferChecked` | 4,049 | 57,646 (57,568 to 57,707) | 105 | 60,531 |
| Token-2022 `TransferChecked` | 4,049 | 59,600 (59,490 to 59,687) | 2,031 | 62,637 |
| Token-2022 `TransferCheckedWithFee`, transfer-fee mint | 4,057 | 61,236 (61,173 to 61,303) | 3,681 | 64,275 |

Besides set-up transactions, the run landed ten SPL Token transfers to an account created in the transaction before
(57,495 to 57,646 units); four signed requests, each accepted once and refused, with custom error 65,536, when
presented with another amount, destination or token program, with a changed signature, or a second time (19
refusals), among them a signature made for SPL Token presented with Token-2022 and one made for Token-2022 presented
with SPL Token; and six transfers signed by an ordinary Ed25519 account for comparison (228 to 292 bytes, 76 to 150
units). The RPC refused, as too large, the two transactions that create the recipient's account and transfer in one
(4,154 and 4,156 bytes). Devnet's Token-2022 takes 70 more units than the test validator's for `TransferChecked` and
464 more with the fee. The run measures the cost of each transaction, not a rate.

## What fits in one transaction

Every transfer of the table fits, with 8 to 147 bytes left. A memo takes 33 bytes for the Memo program, then its
own length: on `TransferChecked`, up to 14 bytes, or 6 with a priority fee. A hook can read the source, mint,
destination and authority. The 14 bytes left cannot hold another distinct address and its index (33 bytes).
Resolving extra accounts requires the validation list. The local sample ran the separate account creation
instruction with the transfer in standalone LiteSVM only. The remaining layouts are size estimates. Paired
figures are for `Transfer` and `TransferChecked`, the same with either token program.

| Case | Bytes | Left of 4,096 |
| --- | ---: | ---: |
| Transfer hook with its validation account, before any extra accounts | 4,115 | −19 |
| Recipient's associated token account created in its own instruction | 4,154, 4,156 | −58, −60 |
| The same account created by the wallet, through the associated token account program | 4,148, 4,149 | −52, −53 |
| The same, the recipient paying the fee | 4,115, 4,116 | −19, −20 |
| A token account for the recipient, at an address the wallet derives, funded by the wallet | 4,113, 4,114 | −17, −18 |
| The same, the recipient paying the fee | 4,082, 4,083 | 14, 13 |
| Confidential transfer, its three proofs verified beforehand (computed) | 4,303 | −207 |

One case fits: the recipient sends the transaction and pays its fee, so its address is already in the
transaction, and the wallet creates the recipient's token account at an address derived from the recipient and the
mint, not at the associated token account address that wallets and explorers look up. The example measures the
bytes of that transaction and does not implement the creation. Otherwise the recipient's account is created first,
in its own transaction.

For the [typed-signer estimate](../../README.md#throughput-on-solana), the two Ed25519 SOL transfers in
[devnet.jsonl](devnet.jsonl) each leave 228 − 64 = 164 message bytes, including both limits. Adding a typed signer
to this proxy gives 3,890 bytes for `B34_37C` and 3,898 for ML-DSA-44.

Shortening the request does not close the other gaps:

- Each program the wallet calls must be among the transaction's accounts, 32 bytes and an index: the Memo program,
  a transfer hook, the System program and the associated token account program each take 33 bytes.
- The compute-unit and loaded-data limits, 8 bytes, stay: in a version-1 transaction an absent limit counts as
  zero.
- The request itself is 9 to 18 bytes: the tag, the amount, the decimals and the fee.

Transactions of 8,192 bytes, proposed for version 1 in
[SIMD-0742](../../docs/REFERENCES.md#simd-0742-increase-txv1-size-limit-to-8192-bytes) (a draft), would hold every
case of the table.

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

An example, not a wallet, and nobody outside this project has reviewed it. It leaves out what a wallet must add:

- **Upgrade authority.** The scripts deploy the program upgradeable, with an ordinary Ed25519 key as its upgrade
  authority. Whoever holds that key can replace the program and move every wallet's funds, which the post-quantum
  signature does not protect. A wallet deploys its program immutable, or puts the upgrade authority under the same
  protection as the funds.
- **Account types.** The program recognises the state by its owner and its length, 42 bytes, and the signed message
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
- **Budget counter.** Nothing counts signing operations. The budget, 2^34 (about 17.2 billion) for `B34_37C` and
  2^32 (about 4.3 billion) for `B32_37`, counts every signing operation, repeats, failures and unsent signatures
  included, while the nonce counts accepted transfers only. The signer counts its operations, or bounds them, and
  the wallet rotates the key before the count reaches the budget
  ([Signature budget](../../docs/SPEC.md#signature-budget)).
