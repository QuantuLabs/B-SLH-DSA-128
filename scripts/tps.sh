#!/usr/bin/env bash
# Throughput of the token-transfer sample: native verification speed, a sustained-rate run on a throwaway local
# validator (127.0.0.1 only, ports 38001-38100, 38899-38900, 39900), the devnet measurement, and the model.
# Usage: bash scripts/tps.sh [REV]. REV is a revision whose verify/src/lib.rs and verify/src/hash.rs replace the
# verifier everywhere (default: this checkout). Environment:
#   TPS_OUT       output directory (default ~/.cache/slh-dsa-fv-tps/run-REV)
#   TPS_PARTS     parts to run, among speed,slots,load,devnet,model (default all)
#   TPS_WALLETS   wallets of each local run (default 48), TPS_PER_WALLET transfers each (default 200), sent one nonce
#                 level at a time, TPS_GAP_US microseconds apart (default 3000)
#   TPS_TICKS     ticks per slot of the raised run (default 45)
#   TPS_DEVNET    1 to send the devnet part, "local" to rehearse it on the local validator (default: skip)
#   TPS_KEYS      throwaway keys: devnet-payer.json, devnet-program.json (default ~/.cache/slh-dsa-fv-tps/keys)
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cache="$HOME/.cache/slh-dsa-fv-tps"
rev=$(git -C "$repo" rev-parse --short "${1:-HEAD}^{commit}")
out="${TPS_OUT:-$cache/run-$rev}"
parts="${TPS_PARTS:-speed,slots,load,devnet,model}"
keys="${TPS_KEYS:-$cache/keys}"
devnet_url=https://api.devnet.solana.com
devnet_genesis=EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG
export NO_DNA=1
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
bin=$(dirname -- "$(realpath -- "$(command -v solana-test-validator)")")
url=http://127.0.0.1:38899
ports=(-iTCP:38001-38100 -iUDP:38001-38100 -iTCP:38899-38900 -iUDP:38899-38900 -iTCP:39900 -iUDP:39900)
has() { [[ ",$parts," == *",$1,"* ]]; }
log() { echo "$(date '+%H:%M:%S') $*" | tee -a "$out/tps.log" >&2; }
mkdir -p "$out"

# Scratch copy whose verifier comes from REV.
src="$cache/src-$rev"
rm -rf "$src"
mkdir -p "$src/examples"
cp -R "$repo/verify" "$repo/sign" "$repo/program" "$src/"
cp -R "$repo/examples/token-transfer" "$src/examples/"
rm -f "$src/examples/token-transfer/"*.jsonl
git -C "$repo" show "$rev:verify/src/lib.rs" > "$src/verify/src/lib.rs"
git -C "$repo" show "$rev:verify/src/hash.rs" > "$src/verify/src/hash.rs"
export CARGO_TARGET_DIR="$cache/target-$rev"
sbf() {
  cargo-build-sbf --manifest-path "$1" --tools-version v1.57 --skip-tools-install --offline --arch v3 --sbf-out-dir "$2" \
    -- --locked > "$2.log" 2>&1 || { cat "$2.log" >&2; return 1; }
  ! grep -q "maximum allowed frame space" "$2.log"
}
sbf "$src/program/Cargo.toml" "$out/verifier"
sbf "$src/examples/token-transfer/program/Cargo.toml" "$out/wallet"
wallet="$out/wallet/token_transfer_sample.so"
verifier="$out/verifier/slh_dsa_fv_program.so"
cargo build -q --release --offline --locked --manifest-path "$src/examples/token-transfer/client/Cargo.toml"
client="$CARGO_TARGET_DIR/release/token-transfer-client"
log "verifier from $rev, wallet $(shasum -a 256 "$wallet" | cut -c1-16), $(wc -c < "$wallet" | tr -d ' ') B, load $(sysctl -n vm.loadavg)"

if has speed; then
  PQCLEAN=$(ls -d "$HOME"/.cargo/registry/src/*/pqcrypto-mldsa-0.1.2/pqclean 2>/dev/null | head -1) \
    cargo build -q --release --offline --manifest-path "$src/examples/token-transfer/speed/Cargo.toml"
  "$CARGO_TARGET_DIR/release/verify-speed" "$out/speed.jsonl" 3 | tee -a "$out/tps.log"
fi

work=
pid=
stop() {
  [ -n "$pid" ] || return 0
  kill "$pid" 2>/dev/null || true
  for _ in $(seq 120); do kill -0 "$pid" 2>/dev/null || break; sleep 0.5; done
  kill -9 "$pid" 2>/dev/null || true
  if kill -0 "$pid" 2>/dev/null; then echo "validator $pid still running" >&2; return 1; fi
  pid=
  grep 'datapoint: ' "$work/ledger/validator.log" > "$out/validator-$1.datapoints" || true
  rm -rf "$work"
  if lsof -nP "${ports[@]}" >&2; then echo "ports still in use after stopping the validator" >&2; return 1; fi
  log "validator stopped, ports free"
}
cleanup() {
  status=$?
  stop last || status=1
  exit "$status"
}
trap cleanup EXIT
trap 'exit 130' INT TERM

# Starts a throwaway validator with the wallet deployed; extra arguments go to solana-test-validator.
start() {
  if lsof -nP "${ports[@]}" >&2; then echo "a port of the local validator range is in use" >&2; return 1; fi
  work=$(mktemp -d "$cache/validator.XXXXXX")
  for k in payer program buffer; do "$bin/solana-keygen" new --no-bip39-passphrase --silent -o "$work/$k.json" >/dev/null; done
  printf 'json_rpc_url: "%s"\nwebsocket_url: ""\nkeypair_path: %s\naddress_labels: {}\ncommitment: confirmed\n' \
    "$url" "$work/payer.json" > "$work/config.yml"
  cli=(--url "$url" --keypair "$work/payer.json" --config "$work/config.yml")
  cc -O2 -Wall -dynamiclib -o "$work/loopback.dylib" "$repo/localnet/loopback.c"
  env -u SOLANA_METRICS_CONFIG DYLD_INSERT_LIBRARIES="$work/loopback.dylib" "$bin/solana-test-validator" \
    --config "$work/config.yml" --ledger "$work/ledger" --mint "$("$bin/solana-keygen" pubkey "$work/payer.json")" \
    --bind-address 127.0.0.1 --rpc-port 38899 --faucet-port 39900 --gossip-port 38001 \
    --dynamic-port-range 38010-38100 --upgradeable-program "$("$client" verifier-id)" "$verifier" none \
    --quiet "$@" > "$work/validator.out" 2>&1 &
  pid=$!
  for i in $(seq 120); do
    kill -0 "$pid"
    curl -s -m 2 -H 'Content-Type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "$url" \
      | grep -q '"ok"' && break
    [ "$i" -lt 120 ] || { echo "the validator did not become healthy" >&2; return 1; }
    sleep 0.5
  done
  if lsof -nP -a -p "$pid" -i | tail -n +2 | grep -v -E -- '(127\.0\.0\.1|\[::1\]):' >&2; then
    echo "the validator has a socket outside 127.0.0.1" >&2
    return 1
  fi
  [ "$(lsof -nP -t -iTCP:38899 -sTCP:LISTEN)" = "$pid" ]
  [ "$("$bin/solana" genesis-hash "${cli[@]}")" = "$("$bin/agave-ledger-tool" genesis-hash --ledger "$work/ledger" 2>/dev/null)" ]
  "$bin/solana" program deploy "$wallet" --program-id "$work/program.json" --buffer "$work/buffer.json" --use-rpc \
    "${cli[@]}" > /dev/null
  log "local validator pid $pid, $("$bin/solana-test-validator" --version) $*"
  local s0 s1
  until [ "$("$bin/solana" slot "${cli[@]}")" -ge 40 ]; do sleep 0.5; done
  s0=$("$bin/solana" slot "${cli[@]}")
  sleep 10
  s1=$("$bin/solana" slot "${cli[@]}")
  log "slot time $((10000 / (s1 - s0))) ms ($((s1 - s0)) slots in 10 s)"
  "$bin/solana" feature status "${cli[@]}" iBRLjhJnkmDZgNoZRDMW11d8ZV7HvsL3vAyRjZB5npW P1BCUMpAC7V2GRBRiJCNUgpMyWZhoqt3LKo712ePqsz \
    txv1aq4pp281K9um3tnPgkfX8UqtFT6wcVW3hNezGLL | grep -E '^[1-9A-Za-z]{32,44} ' >> "$out/tps.log"
}

slot_time=(iBRL5RuWhw4yqaAZu96RUULHckHTZAoe2b77qaV38JZ iBRLL3k18HST852F1Mf3Lv83waTNQmmqvKDxvYGwQFL
  iBRLMc81UjRa8fn8A6eE8bJTnRbgQoPTynM51akENCV iBRLjhJnkmDZgNoZRDMW11d8ZV7HvsL3vAyRjZB5npW)
# Slot-time features take effect at the first slot of the epoch after their activation, slot 0 here: a 32-slot epoch
# applies the 200 ms parameters of mainnet from slot 32 (50M compute units per block). The raised run turns them off,
# for the legacy 100M per block, with slots of TPS_TICKS ticks (default 45, about 200 ms).
mainnet=(--slots-per-epoch 32)
raised=(--deactivate-feature "${slot_time[@]}" --ticks-per-slot "${TPS_TICKS:-45}")

if has slots; then
  start
  stop slots-default
  start "${mainnet[@]}"
  stop slots-mainnet
  start "${raised[@]}"
  stop slots-raised
fi

# One fresh validator per run; extra arguments go to solana-test-validator.
load() {
  local tag=$1 op=$2
  shift 2
  start "$@"
  "$client" load "$out/load-$tag.jsonl" "$url" "$work/payer.json" "$("$bin/solana-keygen" pubkey "$work/program.json")" \
    "$wallet" "$verifier" "${TPS_WALLETS:-48}" "${TPS_PER_WALLET:-200}" "$op" "${TPS_GAP_US:-3000}" 2>> "$out/tps.log" \
    | tee -a "$out/tps.log"
  stop "$tag"
}

if has load; then
  load sol-mainnet 0 "${mainnet[@]}"
  load transfer-mainnet 1 "${mainnet[@]}"
  load sol-raised 0 "${raised[@]}"
fi

if has devnet && [ "${TPS_DEVNET:-}" = local ]; then
  start
  "$client" devnet "$out/devnet-rehearsal.jsonl" "$url" "$work/payer.json" \
    "$("$bin/solana-keygen" pubkey "$work/program.json")" "$wallet" "$verifier" 2>> "$out/tps.log" | tee -a "$out/tps.log"
  stop rehearsal
elif has devnet && [ "${TPS_DEVNET:-}" = 1 ]; then
  dcli=(--url "$devnet_url" --keypair "$keys/devnet-payer.json" --config "$cache/devnet-config.yml")
  printf 'json_rpc_url: "%s"\nwebsocket_url: ""\nkeypair_path: %s\naddress_labels: {}\ncommitment: confirmed\n' \
    "$devnet_url" "$keys/devnet-payer.json" > "$cache/devnet-config.yml"
  [ "$(solana genesis-hash "${dcli[@]}")" = "$devnet_genesis" ] || { echo "not devnet" >&2; exit 1; }
  id=$(solana-keygen pubkey "$keys/devnet-program.json")
  log "devnet payer $(solana-keygen pubkey "$keys/devnet-payer.json") balance $(solana balance "${dcli[@]}"), program $id"
  if solana program show "$id" "${dcli[@]}" > /dev/null 2>&1; then
    solana program deploy "$wallet" --program-id "$id" --buffer "$keys/devnet-buffer.json" --use-rpc "${dcli[@]}" \
      | tee -a "$out/tps.log"
  else
    solana program deploy "$wallet" --program-id "$keys/devnet-program.json" --buffer "$keys/devnet-buffer.json" --use-rpc \
      "${dcli[@]}" | tee -a "$out/tps.log"
  fi
  log "devnet deployed, balance $(solana balance "${dcli[@]}")"
  "$client" devnet "$out/devnet.jsonl" "$devnet_url" "$keys/devnet-payer.json" "$id" "$wallet" "$verifier" \
    2>> "$out/tps.log" | tee -a "$out/tps.log"
  log "devnet done, balance $(solana balance "${dcli[@]}")"
fi

if has model; then
  python3 -I "$repo/scripts/tps_model.py" "$out" | tee "$out/model.txt"
fi
