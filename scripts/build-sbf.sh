#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
export NO_DNA=1
target=$(cargo metadata --offline --locked --format-version 1 --manifest-path "$repo/program/Cargo.toml" \
  | sed -n 's/.*"target_directory":"\([^"]*\)".*/\1/p')
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$target/sbf}"
mkdir -p "$CARGO_TARGET_DIR"
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
log="$CARGO_TARGET_DIR/build.log"
cargo-build-sbf --manifest-path "$repo/program/Cargo.toml" --tools-version v1.57 \
  --skip-tools-install --offline --arch v3 --sbf-out-dir "$CARGO_TARGET_DIR" -- --locked 2>&1 | tee "$log" >&2
if grep -q "maximum allowed frame space" "$log"; then
  echo "a stack frame exceeds the 4,096-byte limit" >&2
  exit 1
fi
elf="$CARGO_TARGET_DIR/b_slh_dsa_128_program.so"
echo "$elf"
wc -c < "$elf" | tr -d ' '
if command -v shasum > /dev/null; then shasum -a 256 "$elf"; else sha256sum "$elf"; fi | cut -d' ' -f1
