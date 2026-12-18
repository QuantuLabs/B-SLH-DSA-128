# Token-transfer example

A small Solana program that holds SOL and SPL tokens for one B-SLH-DSA-128 public key and moves them when a
request carries a valid signature by that key. Each transfer is one version-1 transaction: the 3,692-byte
signature travels as instruction data, and the program checks it with the verifier crate of this repository
(`verify/`), linked into the program.

## What it shows

- A SOL transfer and an SPL token transfer (`Transfer` or `TransferChecked`), each authorised by one signature
  and carried in one version-1 transaction within the 4,096-byte limit.
- The requests the program refuses: the signature presented with another amount, another destination or another
  wallet, the signature with one byte changed, and the signature presented a second time.
- Both parameter sets. The program records the set with the key (set byte 0 for `B34_37C`, 1 for `B32_37`, as in
  `program/`) and verifies under the recorded set.

## How it works

- **State.** A program-derived account at `"wallet" ∥ set ∥ public key` holds 42 bytes: the public key, the set,
  the bump seed and a 64-bit nonce. It holds the SOL and owns the token account. The `init` instruction creates it.
- **Signed message.** `SHA-256(domain ∥ program id ∥ state ∥ nonce ∥ instruction tag ∥ source ∥ destination ∥
  [mint] ∥ amount ∥ [decimals])`, signed under an empty context. The program rebuilds it from the accounts and the
  instruction data, so the signature covers the source, the destination, the mint and the amount.
- **Replay.** A transfer increments the nonce, so the next request needs a new signature. Signing is hedged
  (`sign(ctx, msg, None)`) and gives a different signature at each call: replay protection rests on the nonce in
  the message, never on the signature bytes.
- **Fees.** An ordinary Ed25519 account pays the transaction fee. It has no authority over the funds.

`program/src/lib.rs` is the program; `client/src/main.rs` builds, signs, sends and measures the transactions.

## Run

```sh
bash scripts/sample.sh
```

The script builds the program with the Solana platform tools v1.57 and runs every transaction in LiteSVM, then on
a throwaway local validator bound to 127.0.0.1, where it checks that the validator reports the same compute units
as LiteSVM for each transaction. It prints a summary and writes every transaction to
`examples/token-transfer/litesvm.jsonl` and `localnet.jsonl`. It needs what `scripts/localnet.sh` needs: Rust, the
platform tools, the Agave command-line tools and macOS. Cargo runs offline: fetch the pinned crates first with
`cargo fetch --manifest-path examples/token-transfer/program/Cargo.toml`, and the same for `client/`.

## Measured

`B34_37C`, measured with `bash scripts/sample.sh`: program built with the platform tools v1.57, run in LiteSVM 0.18
and on a local Agave 4.5.0-rc.1 test validator, which reported the same compute units as LiteSVM for every
transaction. Eight transfers of each kind, each with a fresh hedged signature; the median is the higher of
the two middle values.

| Transfer | Transaction bytes (of 4,096) | Compute units, median (range) | Of which verification | Cost units |
| --- | --- | --- | --- | --- |
| SOL | 3,949 | 56,025 (55,936 to 56,046) | 55,571 | 58,586 |
| SPL Token `Transfer` | 4,015 | 57,321 (57,235 to 57,351) | 55,538 | 60,206 |
| SPL Token `TransferChecked` | 4,049 | 57,466 (57,377 to 57,526) | 55,555 | 60,351 |

- Transaction bytes: the fee payer's Ed25519 signature, the message with its compute-unit and loaded-data
  limits, and the 3,692-byte signature. That leaves 147, 81 and 47 bytes for another instruction. A priority fee
  takes 8 of them.
- Of which verification: the verifier call alone, measured in LiteSVM with a build that logs the compute units
  around it (`--features measure`).
- Cost units: what the validator counts against the block limit (`costUnits` from `getTransaction`), with the
  compute-unit and loaded-data limits of each transaction set from a simulation of it.
- `B32_37`: the same bytes and about 500 fewer compute units (SOL 55,482, `Transfer` 56,788, `TransferChecked`
  56,961).
- A refused request fails with custom error 1. Another amount, destination or wallet, or a replay, changes the
  message; the verifier then rejects the signature at the 19 zero bits of the message digest, which a changed
  message passes with probability 2^−19 (about one in 524,000): 740 to 788 compute units for the whole
  transaction. A signature with its last byte changed costs a full verification: 55,988 to 56,054 units.
- Creating the recipient's token account in the same transaction does not fit: 4,154 bytes with `Transfer`,
  4,156 with `TransferChecked`. The account is created first, in its own transaction.

[Throughput on Solana](../../README.md#throughput-on-solana) turns these figures into transfers per block and per
second.

## What it is not

An example, not a wallet, and nobody outside this project has reviewed it. It leaves out what a wallet must add:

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
