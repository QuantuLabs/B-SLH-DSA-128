#!/usr/bin/env python3
"""Digest of the verifier sources that proofs/BSlhDsa128/Extracted is generated from: the SHA-256 of the list of
`sha256  path` lines of verify/Cargo.toml and every file under verify/src, in path order. Prints it."""
from hashlib import sha256
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]


def _crate_digest(crate_dir):
    files = [REPO / crate_dir / "Cargo.toml", *(p for p in (REPO / crate_dir / "src").rglob("*") if p.is_file())]
    listing = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(REPO).as_posix()}\n"
                      for p in sorted(files))
    return sha256(listing.encode()).hexdigest()


def verify_digest():
    """Digest for the verifier extraction headers. extract.sh --check compares the full translation."""
    return _crate_digest("verify")


def program_digest():
    """Digest for the Solana program extraction headers. extract.sh --check compares the full translation."""
    return _crate_digest("program")


def sign_digest():
    """Digest for the signer extraction headers. extract.sh --check compares the full translation."""
    return _crate_digest("sign")


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 2 and sys.argv[1] == "--program":
        print(program_digest())
    elif len(sys.argv) == 2 and sys.argv[1] == "--sign":
        print(sign_digest())
    else:
        print(verify_digest())
