#!/usr/bin/env python3
"""Digest of the verifier sources that proofs/BSlhDsa128/Extracted is generated from: the SHA-256 of the list of
`sha256  path` lines of verify/Cargo.toml and every file under verify/src, in path order. Prints it."""
from hashlib import sha256
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]


def verify_digest():
    """Digest for the extraction headers. extract.sh --check compares the full translation."""
    files = [REPO / "verify" / "Cargo.toml", *(p for p in (REPO / "verify" / "src").rglob("*") if p.is_file())]
    listing = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(REPO).as_posix()}\n"
                      for p in sorted(files))
    return sha256(listing.encode()).hexdigest()


if __name__ == "__main__":
    print(verify_digest())
