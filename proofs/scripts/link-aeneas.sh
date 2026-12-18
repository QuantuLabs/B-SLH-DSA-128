#!/usr/bin/env bash
# Usage: scripts/link-aeneas.sh AENEAS_BACKEND LAKE_PACKAGES UNPACK_DIR | --check
# Links into vendor/ the prebuilt Lean libraries that the extracted verifier needs, writing nothing into them:
#   vendor/aeneas-lean    AENEAS_BACKEND, `backends/lean` of the Aeneas release nightly-2026.11.25-fb44cb4;
#                         refused unless its sources (every `.lean` file outside `.lake`, `lake-manifest.json`,
#                         `lean-toolchain`) have the digest of that release;
#   vendor/aeneas-build   UNPACK_DIR, where the release's prebuilt build `.lake/lean-build-aeneas-*.tar.gz`
#                         (checked by digest) is unpacked; UNPACK_DIR must be empty or hold an earlier unpacking;
#   vendor/lean-packages  LAKE_PACKAGES, a Lake `packages` directory with Mathlib and its dependencies built at
#                         the revisions of the release's lake-manifest.json (Cli, used by executables only, aside).
# `--check` checks the three existing links. Lake never runs on these libraries: check.py compiles the modules
# that import Aeneas with `lean` alone.
set -euo pipefail
cd "$(dirname "$0")/.."
want_src=74e8db1e0d1479de100f7daf2b7e0f9c35c6b6317c9fae3b3a70664425cdb07e
want_tar=9da28b09857d94c5aab126da890765fbd0de5862bad925b082b9f69587a6b46d
archive=.lake/lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz
fail() { echo "$*" >&2; exit 1; }

source_digest() {
  (cd "$1" && find . \( -name '*.lean' -o -name lake-manifest.json -o -name lean-toolchain \) \
    -not -path './.lake/*' | LC_ALL=C sort | while IFS= read -r f; do shasum -a 256 "$f"; done |
    shasum -a 256 | cut -d' ' -f1)
}
check_backend() {
  [ -f "$1/Aeneas.lean" ] && [ -f "$1/lakefile.lean" ] || fail "$1: not backends/lean of an Aeneas release"
  [ "$(source_digest "$1")" = $want_src ] || fail "$1: sources differ from the release nightly-2026.11.25-fb44cb4"
}
check_build() {
  [ "$(cat "$1/archive.sha256" 2>/dev/null)" = $want_tar ] && [ -f "$1/lib/lean/Aeneas.olean" ] ||
    fail "$1: not an unpacking of the release build"
}
check_packages() {
  python3 -I - "$1" "$2" <<'PY'
import json, sys
from pathlib import Path
manifest, packages = json.loads(Path(sys.argv[1]).read_text()), Path(sys.argv[2])
for p in manifest["packages"]:
    if p["name"] == "Cli":
        continue
    d = packages / p["name"]
    head = (d / ".git" / "HEAD").read_text().strip() if (d / ".git" / "HEAD").is_file() else "missing"
    if head != p["rev"]:
        sys.exit(f"{d}: revision {head}, want {p['rev']}")
    if not (d / ".lake" / "build" / "lib" / "lean").is_dir():
        sys.exit(f"{d}: not built")
PY
}

if [[ $# == 1 && $1 == --check ]]; then
  check_backend vendor/aeneas-lean
  check_build vendor/aeneas-build
  check_packages vendor/aeneas-lean/lake-manifest.json vendor/lean-packages
  exit 0
fi
[ $# -eq 3 ] || { echo "usage: $0 AENEAS_BACKEND LAKE_PACKAGES UNPACK_DIR | --check" >&2; exit 2; }
backend=$(cd "$1" && pwd -P)
packages=$(cd "$2" && pwd -P)
mkdir -p "$3" && unpack=$(cd "$3" && pwd -P)
check_backend "$backend"
check_packages "$backend/lake-manifest.json" "$packages"
if [ ! -f "$unpack/archive.sha256" ]; then
  [ -z "$(ls -A "$unpack")" ] || fail "$unpack: not empty"
  [ "$(shasum -a 256 "$backend/$archive" | cut -d' ' -f1)" = $want_tar ] || fail "$backend/$archive: digest differs"
  tar -xzf "$backend/$archive" -C "$unpack"
  echo $want_tar > "$unpack/archive.sha256"
fi
check_build "$unpack"
mkdir -p vendor
for link in aeneas-lean:"$backend" aeneas-build:"$unpack" lean-packages:"$packages"; do
  name=vendor/${link%%:*} target=${link#*:}
  [ -e "$name" ] && [ ! -L "$name" ] && fail "$name is a real file or directory: remove it first"
  ln -sfn "$target" "$name"
  [ "$(readlink "$name")" = "$target" ] || fail "$name: link not made"
  echo "$name -> $target"
done
