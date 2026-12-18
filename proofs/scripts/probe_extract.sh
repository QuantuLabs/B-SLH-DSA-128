#!/usr/bin/env bash
# Usage: probe_extract.sh SCRATCH [ITEM...]
# Runs Charon and Aeneas on a copy of `verify/` in SCRATCH, one item at a time (default: every function of the
# current verifier), and prints one line per item: Charon exit code, Aeneas exit code and its error messages.
# The copy drops the `sha2` dependency and keeps both hash functions opaque, so that only the crate itself is
# compiled. Runs killed by a signal are retried up to six times. Nothing is written outside SCRATCH.
set -uo pipefail
[[ $# -ge 1 ]] || { echo "usage: $0 SCRATCH [ITEM...]" >&2; exit 2; }
repo=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$1" && scratch=$(cd "$1" && pwd)
shift
items=("$@")
if [[ ${#items[@]} -eq 0 ]]; then
  items=(crate::Params::height crate::Params::is_valid crate::Params::signature_len crate::Params::hash_calls
         crate::Words::new crate::Words::bits crate::Words::digit crate::Words::zero crate::hash_at crate::put
         crate::climb crate::wots crate::verify crate::hash::set_adrs crate::hash::set_b7 crate::hash::set_b8
         crate::hash::bits crate::hash::zero_bits crate::hash::wots_sum crate::hash::message_digest
         crate::hash::trunc)
fi
export RUSTUP_TOOLCHAIN=nightly-2026-09-17 CARGO_TARGET_DIR="$scratch/target" CARGO_NET_OFFLINE=true LC_ALL=C
version() {  # prints the output of a successful run of the command, retried while it dies from a signal
  local out
  for _ in 1 2 3 4 5 6; do out=$("$@" 2>&1) && { echo "$out"; return; }; done
}
[[ $(version charon version) == '0.1.324 (695be3d6292e988eedd8afcb7a709146a0ff4f01)' ]] || { echo "charon 0.1.324 required"; exit 2; }
[[ $(version aeneas -version) == 'aeneas nightly-2026.11.25-fb44cb4' ]] || { echo "aeneas nightly-2026.11.25-fb44cb4 required"; exit 2; }
rm -rf "$scratch/crate" && mkdir -p "$scratch/crate/src" && cp "$repo"/verify/src/*.rs "$scratch/crate/src/"
python3 -I - "$repo/verify/Cargo.toml" "$scratch/crate" <<'PY'
import re, sys
from pathlib import Path
manifest, crate = Path(sys.argv[1]).read_text(), Path(sys.argv[2])
manifest = re.sub(r"\n\[target\.[^\n]*dependencies\]\n[^\[]*", "\n", manifest)
(crate/"Cargo.toml").write_text(manifest + "\n[workspace]\n")
hash_rs = crate/"src"/"hash.rs"
src = hash_rs.read_text()
body = re.search(r"pub fn sha256_uncounted\(parts: &\[&\[u8\]\]\) -> \[u8; 32\] \{\n(.*?)\n\}", src, re.S)
if not body:
    raise SystemExit("hash.rs: sha256_uncounted not found")
hash_rs.write_text(src.replace(body.group(1), "    let _ = parts;\n    [0u8; 32]"))
PY
run() {  # run LOG CMD...: retries while the command or a child dies from SIGKILL; prints the last exit code
  local log=$1 rc; shift
  for _ in 1 2 3 4 5 6; do
    "$@" > "$log" 2>&1; rc=$?
    (( rc < 128 )) && ! grep -q 'SIGKILL' "$log" && break
  done
  echo "$rc"
}
cd "$scratch/crate" || exit 2
for item in "${items[@]}"; do
  tag=${item//::/_}
  c=$(run "$scratch/$tag.charon.log" charon cargo --preset=aeneas --sysroot default --start-from "$item" \
      --opaque crate::hash::sha256_into --opaque crate::hash::sha256_uncounted \
      --dest-file "$scratch/$tag.llbc" -- --offline --lib)
  rm -rf "$scratch/$tag.lean" && mkdir -p "$scratch/$tag.lean"
  a=$(run "$scratch/$tag.aeneas.log" aeneas -backend lean -no-progress-bar -split-files \
      -dest "$scratch/$tag.lean" "$scratch/$tag.llbc")
  errs=$(sed 's/\x1b\[[0-9;]*m//g' "$scratch/$tag.aeneas.log" | grep '^\[Error\]' | sort -u | sed 's/^\[Error\] //' | paste -sd '|' -)
  echo "$item charon=$c aeneas=$a ${errs:-no errors}"
done
