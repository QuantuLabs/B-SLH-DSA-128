#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
elf=$(bash "$repo/scripts/build-sbf.sh" | sed -n 1p)
cargo run --release --offline --locked --manifest-path "$repo/bench/Cargo.toml" --bin litesvm -- "$elf" "$@"
