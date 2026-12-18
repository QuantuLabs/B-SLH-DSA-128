#!/usr/bin/env bash
# Token-transfer sample: builds the wallet of examples/token-transfer, measures it in LiteSVM, then on a throwaway
# local validator (127.0.0.1 only, ports 28001-28100, 28899-28900, 29900).
# Usage: bash scripts/sample.sh [TUNED]. TUNED is a revision of this repository whose verify/src/lib.rs and
# verify/src/hash.rs replace the verifier in a scratch copy, measured as two more LiteSVM lanes and deployed on the
# local validator. Scratch files go under SAMPLE_CACHE (default ~/.cache).
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
ex="$repo/examples/token-transfer"
cache="${SAMPLE_CACHE:-$HOME/.cache}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$cache/slh-dsa-fv-target-sample}"
export NO_DNA=1
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
bin=$(dirname -- "$(realpath -- "$(command -v solana-test-validator)")")
url=http://127.0.0.1:28899
ports=(-iTCP:28001-28100 -iUDP:28001-28100 -iTCP:28899-28900 -iUDP:28899-28900 -iTCP:29900 -iUDP:29900)

sbf() {
  local manifest=$1 out=$2
  shift 2
  mkdir -p "$out"
  cargo-build-sbf --manifest-path "$manifest" --tools-version v1.57 --skip-tools-install --offline --arch v3 \
    --sbf-out-dir "$out" -- --locked "$@" > "$out/build.log" 2>&1 || { cat "$out/build.log" >&2; return 1; }
  if grep -q "maximum allowed frame space" "$out/build.log"; then
    echo "a stack frame exceeds the 4,096-byte limit" >&2
    return 1
  fi
}

verifier=$(bash "$repo/scripts/build-sbf.sh" | sed -n 1p)
sbf "$ex/program/Cargo.toml" "$CARGO_TARGET_DIR/sample"
sbf "$ex/program/Cargo.toml" "$CARGO_TARGET_DIR/sample-measure" --features measure
wallet="$CARGO_TARGET_DIR/sample/token_transfer_sample.so"
cargo build --release --offline --locked --manifest-path "$ex/client/Cargo.toml"
client="$CARGO_TARGET_DIR/release/token-transfer-client"
lanes=("current=$wallet,$verifier" "measure=$CARGO_TARGET_DIR/sample-measure/token_transfer_sample.so,$verifier")

if [ $# -ge 1 ]; then
  rev=$(git -C "$repo" rev-parse --short "$1^{commit}")
  scratch="$cache/slh-dsa-fv-sample-tuned"
  rm -rf "$scratch"
  mkdir -p "$scratch/examples/token-transfer"
  cp -R "$repo/verify" "$repo/program" "$scratch/"
  cp -R "$ex/program" "$scratch/examples/token-transfer/"
  git -C "$repo" show "$rev:verify/src/lib.rs" > "$scratch/verify/src/lib.rs"
  git -C "$repo" show "$rev:verify/src/hash.rs" > "$scratch/verify/src/hash.rs"
  echo "tuned verifier from $rev" >&2
  CARGO_TARGET_DIR="$scratch/target" sbf "$scratch/program/Cargo.toml" "$scratch/out-verifier"
  CARGO_TARGET_DIR="$scratch/target" sbf "$scratch/examples/token-transfer/program/Cargo.toml" "$scratch/out-wallet"
  CARGO_TARGET_DIR="$scratch/target" sbf "$scratch/examples/token-transfer/program/Cargo.toml" "$scratch/out-measure" \
    --features measure
  lanes+=("tuned=$scratch/out-wallet/token_transfer_sample.so,$scratch/out-verifier/slh_dsa_fv_program.so"
    "measure-tuned=$scratch/out-measure/token_transfer_sample.so,$scratch/out-verifier/slh_dsa_fv_program.so")
  wallet="$scratch/out-wallet/token_transfer_sample.so"
  verifier="$scratch/out-verifier/slh_dsa_fv_program.so"
fi

"$client" litesvm "$ex/litesvm.jsonl" "${lanes[@]}"

mkdir -p "$cache/slh-dsa-fv-localnet"
work=$(mktemp -d "$cache/slh-dsa-fv-localnet/sample.XXXXXX")
pid=
cleanup() {
  status=$?
  if [ -n "$pid" ]; then
    kill "$pid" 2>/dev/null || true
    for _ in $(seq 120); do kill -0 "$pid" 2>/dev/null || break; sleep 0.5; done
    kill -9 "$pid" 2>/dev/null || true
    [ "$status" -eq 0 ] || tail -n 20 "$work/validator.out" "$work/ledger/validator.log" >&2 || true
    if kill -0 "$pid" 2>/dev/null; then
      echo "validator $pid still running" >&2
      status=1
    fi
  fi
  echo "run directory $(du -sh "$work" | cut -f1), deleted" >&2
  rm -rf "$work"
  if lsof -nP "${ports[@]}" >&2; then
    echo "ports still in use after stopping the validator" >&2
    status=1
  fi
  exit "$status"
}
trap cleanup EXIT
trap 'exit 130' INT TERM

if lsof -nP "${ports[@]}" >&2; then
  echo "a port of the local validator range is in use" >&2
  exit 1
fi
"$bin/solana-keygen" new --no-bip39-passphrase --silent -o "$work/payer.json" >/dev/null
"$bin/solana-keygen" new --no-bip39-passphrase --silent -o "$work/program.json" >/dev/null
"$bin/solana-keygen" new --no-bip39-passphrase --silent -o "$work/buffer.json" >/dev/null
printf 'json_rpc_url: "%s"\nwebsocket_url: ""\nkeypair_path: %s\naddress_labels: {}\ncommitment: confirmed\n' \
  "$url" "$work/payer.json" > "$work/config.yml"
cli=(--url "$url" --keypair "$work/payer.json" --config "$work/config.yml")
cc -O2 -Wall -dynamiclib -o "$work/loopback.dylib" "$repo/localnet/loopback.c"

env -u SOLANA_METRICS_CONFIG DYLD_INSERT_LIBRARIES="$work/loopback.dylib" "$bin/solana-test-validator" \
  --config "$work/config.yml" --ledger "$work/ledger" --mint "$("$bin/solana-keygen" pubkey "$work/payer.json")" \
  --bind-address 127.0.0.1 --rpc-port 28899 --faucet-port 29900 --gossip-port 28001 \
  --dynamic-port-range 28010-28100 --upgradeable-program "$("$client" verifier-id)" "$verifier" none \
  --quiet > "$work/validator.out" 2>&1 &
pid=$!
for i in $(seq 120); do
  kill -0 "$pid"
  curl -s -m 2 -H 'Content-Type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "$url" \
    | grep -q '"ok"' && break
  [ "$i" -lt 120 ] || { echo "the validator did not become healthy" >&2; exit 1; }
  sleep 0.5
done
if lsof -nP -a -p "$pid" -i | tail -n +2 | grep -v -E -- '(127\.0\.0\.1|\[::1\]):' >&2; then
  echo "the validator has a socket outside 127.0.0.1" >&2
  exit 1
fi
[ "$(lsof -nP -t -iTCP:28899 -sTCP:LISTEN)" = "$pid" ]
genesis=$("$bin/agave-ledger-tool" genesis-hash --ledger "$work/ledger" 2>/dev/null)
[ "$("$bin/solana" genesis-hash "${cli[@]}")" = "$genesis" ]
echo "local validator pid $pid, genesis $genesis, $("$bin/solana-test-validator" --version)" >&2
"$bin/solana" feature status "${cli[@]}" txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL \
  ptokFjwyJtrwCa9Kgo9xoDS59V4QccBGEaRFnRPnSdP >&2

"$bin/solana" program deploy "$wallet" --program-id "$work/program.json" --buffer "$work/buffer.json" --use-rpc "${cli[@]}" >&2
"$client" localnet "$ex/localnet.jsonl" "$url" "$work/payer.json" "$("$bin/solana-keygen" pubkey "$work/program.json")" \
  "$wallet" "$verifier"
