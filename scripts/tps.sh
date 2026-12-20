#!/usr/bin/env bash
# Throughput of the token-transfer example: native verification speed, a sustained-rate run on a throwaway local
# validator (IPv4 and IPv6 loopback, ports 38001-38100, 38899-38900, 39900), the devnet measurement, and the model.
# Usage: bash scripts/tps.sh. Environment:
#   TPS_OUT       output directory (default ~/.cache/b-slh-dsa-128-tps/run-REV, REV from git describe --dirty)
#   TPS_PARTS     parts to run, among speed,slots,load,devnet,model (default all)
#   TPS_WALLETS   wallets of each local run (default 48), TPS_PER_WALLET transfers each (default 200), sent one nonce
#                 level at a time, TPS_GAP_US microseconds apart (default 3000)
#   TPS_TICKS     ticks per slot of the raised run (default 45)
#   TPS_DEVNET    1 to send the devnet part, "local" to rehearse it on the local validator (default: skip); the devnet
#                 part writes its landed transactions to examples/token-transfer/devnet.jsonl
#   TPS_KEYS      directory with devnet-payer.json and devnet-program.json (default ~/.cache/b-slh-dsa-128-tps/keys).
#                 Unless the deployed bytes match, devnet deploys or upgrades first using devnet-buffer.json.
#   CARGO_TARGET_DIR  cargo's target directory (default ~/.cache/b-slh-dsa-128-tps/target)
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cache="$HOME/.cache/b-slh-dsa-128-tps"
rev=$(git -C "$repo" describe --always --dirty)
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
mkdir -p "$cache" "$out"

ex="$repo/examples/token-transfer"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$cache/target}"
sbf() {
  cargo metadata --offline --locked --format-version 1 --manifest-path "$1" > /dev/null
  cargo-build-sbf --manifest-path "$1" --tools-version v1.57 --skip-tools-install --offline --arch v3 --sbf-out-dir "$2" \
    -- --locked > "$2.log" 2>&1 || { cat "$2.log" >&2; return 1; }
  ! grep -q "maximum allowed frame space" "$2.log"
}
sbf "$ex/program/Cargo.toml" "$out/wallet"
wallet="$out/wallet/token_transfer_sample.so"
cargo build -q --release --offline --locked --manifest-path "$ex/client/Cargo.toml"
client="$CARGO_TARGET_DIR/release/token-transfer-client"
log "tree $rev, wallet $(shasum -a 256 "$wallet" | cut -c1-16), $(wc -c < "$wallet" | tr -d ' ') B, load $(sysctl -n vm.loadavg)"

if has speed; then
  pqclean=$(ls -d "$HOME"/.cargo/registry/src/*/pqcrypto-mldsa-0.1.2/pqclean 2>/dev/null | head -1) || true
  [ -n "$pqclean" ] || log "no PQClean tree in cargo's cache (crate pqcrypto-mldsa 0.1.2): speed skips Falcon-512 and the C lanes"
  PQCLEAN=$pqclean cargo build -q --profile speed --offline --locked --manifest-path "$repo/bench/Cargo.toml" --bin speed
  "$CARGO_TARGET_DIR/speed/speed" "$out/speed.jsonl" 3 | tee -a "$out/tps.log"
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
  cc -O2 -Wall -dynamiclib -o "$work/loopback.dylib" "$repo/scripts/loopback.c"
  env -u SOLANA_METRICS_CONFIG DYLD_INSERT_LIBRARIES="$work/loopback.dylib" "$bin/solana-test-validator" \
    --config "$work/config.yml" --ledger "$work/ledger" --mint "$("$bin/solana-keygen" pubkey "$work/payer.json")" \
    --bind-address 127.0.0.1 --rpc-port 38899 --faucet-port 39900 --gossip-port 38001 \
    --dynamic-port-range 38010-38100 --quiet "$@" > "$work/validator.out" 2>&1 &
  pid=$!
  for i in $(seq 120); do
    kill -0 "$pid"
    curl -s -m 2 -H 'Content-Type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "$url" \
      | grep -q '"ok"' && break
    [ "$i" -lt 120 ] || { echo "the validator did not become healthy" >&2; return 1; }
    sleep 0.5
  done
  if lsof -nP -a -p "$pid" -i | tail -n +2 | grep -v -E -- '(127\.0\.0\.1|\[::1\]):' >&2; then
    echo "the validator has a socket outside loopback" >&2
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
    "$wallet" "${TPS_WALLETS:-48}" "${TPS_PER_WALLET:-200}" "$op" "${TPS_GAP_US:-3000}" 2>> "$out/tps.log" \
    | tee -a "$out/tps.log"
  stop "$tag"
}

if has load; then
  load sol-mainnet 0 "${mainnet[@]}"
  load transfer-mainnet 1 "${mainnet[@]}"
  load sol-raised 0 "${raised[@]}"
fi

# The landed transactions of a devnet run, one per line: id, slot, what it did, bytes, compute units on the cluster and
# in LiteSVM, cost units, fee and error. Keep oversized RPC responses as separate rows.
landed() {
  python3 -I - "$1" <<'EOF'
import json, sys
for line in open(sys.argv[1]):
    r = json.loads(line)
    if "oversized" in r:
        print(json.dumps(r))
        continue
    c = next((x for x in r.get("results", []) if x["lane"] == "chain" and (x.get("extra") or {}).get("signature")), None)
    if c:
        l, e = next((x for x in r["results"] if x["lane"] == "litesvm"), {}), c["extra"]
        print(json.dumps({"signature": e["signature"], "slot": e["slot"], "what": r.get("setup") or r.get("group") or r.get("negative"),
                          "op": r.get("op"), "set": r.get("set"), "case": r.get("case"), "tx_bytes": r["tx_bytes"], "cu": c["cu"],
                          "litesvm_cu": l.get("cu"), "cost_units": e.get("cost_units"), "fee": e.get("fee"), "err": c.get("err")}))
EOF
}

if has devnet && [ "${TPS_DEVNET:-}" = local ]; then
  start
  "$client" devnet "$out/devnet-rehearsal.jsonl" "$url" "$work/payer.json" \
    "$("$bin/solana-keygen" pubkey "$work/program.json")" "$wallet" 2>> "$out/tps.log" | tee -a "$out/tps.log"
  landed "$out/devnet-rehearsal.jsonl" > "$out/devnet-rehearsal-landed.jsonl"
  stop rehearsal
elif has devnet && [ "${TPS_DEVNET:-}" = 1 ]; then
  dcli=(--url "$devnet_url" --keypair "$keys/devnet-payer.json" --config "$cache/devnet-config.yml")
  printf 'json_rpc_url: "%s"\nwebsocket_url: ""\nkeypair_path: %s\naddress_labels: {}\ncommitment: confirmed\n' \
    "$devnet_url" "$keys/devnet-payer.json" > "$cache/devnet-config.yml"
  [ "$(solana genesis-hash "${dcli[@]}")" = "$devnet_genesis" ] || { echo "not devnet" >&2; exit 1; }
  id=$(solana-keygen pubkey "$keys/devnet-program.json")
  log "devnet payer $(solana-keygen pubkey "$keys/devnet-payer.json") balance $(solana balance "${dcli[@]}"), program $id"
  if solana program dump "$id" "$out/devnet-deployed.so" "${dcli[@]}" > /dev/null 2>&1 && cmp -s "$wallet" "$out/devnet-deployed.so"; then
    log "devnet: this wallet is already deployed"
  elif solana program show "$id" "${dcli[@]}" > /dev/null 2>&1; then
    solana program deploy "$wallet" --program-id "$id" --buffer "$keys/devnet-buffer.json" --use-rpc "${dcli[@]}" \
      | tee -a "$out/tps.log"
  else
    solana program deploy "$wallet" --program-id "$keys/devnet-program.json" --buffer "$keys/devnet-buffer.json" --use-rpc \
      "${dcli[@]}" | tee -a "$out/tps.log"
  fi
  solana program show "$id" "${dcli[@]}" | tee -a "$out/tps.log"
  log "devnet deployed, balance $(solana balance "${dcli[@]}")"
  "$client" devnet "$out/devnet.jsonl" "$devnet_url" "$keys/devnet-payer.json" "$id" "$wallet" \
    2>> "$out/tps.log" | tee -a "$out/tps.log"
  landed "$out/devnet.jsonl" > "$ex/devnet.jsonl"
  log "devnet done, balance $(solana balance "${dcli[@]}")"
fi

if has model; then
  python3 -I "$repo/scripts/tps_model.py" "$out" | tee "$out/model.txt"
fi
