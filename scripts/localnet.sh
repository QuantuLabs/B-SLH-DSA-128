#!/usr/bin/env bash
# Verifies signatures on a throwaway local validator (IPv4 and IPv6 loopback, ports 18001-18100, 18899-18900, 19900)
# and runs the same transactions in LiteSVM. Usage: bash scripts/localnet.sh [SET...]
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
bin=$(dirname -- "$(realpath -- "$(command -v solana-test-validator)")")
url=http://127.0.0.1:18899
ports=(-iTCP:18001-18100 -iUDP:18001-18100 -iTCP:18899-18900 -iUDP:18899-18900 -iTCP:19900 -iUDP:19900)

elf=$(bash "$repo/scripts/build-sbf.sh" | sed -n 1p)
cargo build --release --offline --locked --manifest-path "$repo/bench/Cargo.toml" --bin localnet
client=(cargo run -q --release --offline --locked --manifest-path "$repo/bench/Cargo.toml" --bin localnet --)

mkdir -p "$HOME/.cache/b-slh-dsa-128-localnet"
work=$(mktemp -d "$HOME/.cache/b-slh-dsa-128-localnet/run.XXXXXX")
pid=
cleanup() {
  status=$?
  if [ -n "$pid" ]; then
    kill "$pid" 2>/dev/null || true
    for _ in $(seq 120); do kill -0 "$pid" 2>/dev/null || break; sleep 0.5; done
    kill -9 "$pid" 2>/dev/null || true
    [ "$status" -eq 0 ] || tail -n 20 "$work/validator.out" "$work/ledger/validator.log" >&2 || true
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

"${client[@]}" sign "$work/signatures.json" "$@"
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
cc -O2 -Wall -dynamiclib -o "$work/loopback.dylib" "$repo/scripts/loopback.c"

env -u SOLANA_METRICS_CONFIG DYLD_INSERT_LIBRARIES="$work/loopback.dylib" "$bin/solana-test-validator" \
  --config "$work/config.yml" --ledger "$work/ledger" --mint "$("$bin/solana-keygen" pubkey "$work/payer.json")" \
  --bind-address 127.0.0.1 --rpc-port 18899 --faucet-port 19900 --gossip-port 18001 \
  --dynamic-port-range 18010-18100 --account-dir "$work/staged" --quiet > "$work/validator.out" 2>&1 &
pid=$!
for i in $(seq 120); do
  kill -0 "$pid"
  curl -s -m 2 -H 'Content-Type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "$url" \
    | grep -q '"ok"' && break
  [ "$i" -lt 120 ] || { echo "the validator did not become healthy" >&2; exit 1; }
  sleep 0.5
done
if lsof -nP -a -p "$pid" -i | tail -n +2 | grep -v -E -- '(127\.0\.0\.1|\[::1\]):' >&2; then
  echo "the validator has a socket outside loopback" >&2
  exit 1
fi
[ "$(lsof -nP -t -iTCP:18899 -sTCP:LISTEN)" = "$pid" ]
genesis=$("$bin/agave-ledger-tool" genesis-hash --ledger "$work/ledger" 2>/dev/null)
[ "$("$bin/solana" genesis-hash "${cli[@]}")" = "$genesis" ]
echo "local validator pid $pid, genesis $genesis, $("$bin/solana-test-validator" --version)" >&2
"$bin/solana" feature status "${cli[@]}" txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL \
  5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC >&2

"$bin/solana" program deploy "$elf" --program-id "$work/program.json" --buffer "$work/buffer.json" --use-rpc "${cli[@]}" >&2
"${client[@]}" send "$url" "$work/payer.json" "$("$bin/solana-keygen" pubkey "$work/program.json")" "$elf" \
  "$work/signatures.json"
