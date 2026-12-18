#!/usr/bin/env python3
"""Checks the Lean proofs, from any directory: python3 proofs/scripts/check.py

1. Scans every owned source (`proofs/**/*.lean` and the audit template) and refuses the words that can
   hide an unchecked step: sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, and others.
2. Rebuilds every owned module from scratch with warnings as errors.
3. Checks that Fv/Spec/Sets.lean is the one verify/src/sets.rs gives (scripts/sets.py --check), and replays
   vectors/vectors.jsonl with the executable specification.
4. Audits every owned declaration, and checks that each theorem named in the "Proved" table of LEAN.md
   exists in an owned module and depends on propext, Classical.choice and Quot.sound only.

Lean runs with one thread and 8 GiB per process; every command runs in its own process group, killed when
the group's resident memory exceeds 10 GB. A command killed by a signal from outside is rerun."""
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
TOOLCHAIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
RSS_LIMIT_KIB = 10_000_000
RETRIES = 6
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|bv_decide|ofReduceBool|ofReduceNat|unsafe|partial|opaque|"
    r"implemented_by|extern|skipKernelTC|set_option)\b|\+\s*native\b")
KILLED = re.compile(r"exit code 137|signal 9|SIGKILL|Killed")


class MemoryLimit(Exception):
    pass


def run_once(args, log):
    """Runs `args` in a new process group with its output in `log`; returns the exit code."""
    with log.open("w") as out, subprocess.Popen(
            [str(a) for a in args], start_new_session=True, stdout=out, stderr=subprocess.STDOUT) as proc:
        try:
            while True:
                try:
                    return proc.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    rows = subprocess.check_output(["ps", "-axo", "pgid=,rss="], text=True)
                    rss = sum(int(size) for pgid, size in (row.split() for row in rows.splitlines())
                              if int(pgid) == proc.pid)
                    if rss > RSS_LIMIT_KIB:
                        raise MemoryLimit(f"process group exceeded the memory limit ({rss} KiB)")
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()


def guarded(args, log):
    """`run_once`, rerun while a process was killed by a signal from outside; exits on any other failure."""
    for attempt in range(1, RETRIES + 1):
        print("+", *args, flush=True)
        try:
            rc = run_once(args, log)
        except MemoryLimit as e:
            sys.exit(str(e))
        text = log.read_text(errors="replace")
        if rc == 0:
            return text
        if (rc < 0 or rc == 137 or KILLED.search(text)) and attempt < RETRIES:
            print(f"killed by a signal (exit {rc}), rerun {attempt}", flush=True)
            continue
        print(text, end="")
        sys.exit(f"failed with exit code {rc}")


def owned_sources():
    """Owned Lean files and the audit template, relative to `proofs/`."""
    found = []
    for folder, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in {".lake", "vendor"})
        for name in sorted(names):
            path = Path(folder, name).relative_to(ROOT)
            if path.suffix == ".lean" or path == Path("scripts/Audit.lean.in"):
                found.append(path)
    return found


def listed_theorems():
    """The names in the first column of the "Proved" table of LEAN.md."""
    text = (REPO / "LEAN.md").read_text()
    if "\n## Proved" not in text:
        sys.exit("LEAN.md has no Proved section")
    section = text.split("\n## Proved", 1)[1].split("\n## ", 1)[0]
    names = []
    for line in section.splitlines():
        if line.startswith("|"):
            names += re.findall(r"`([A-Za-z_][\w.']*)`", line.split("|")[1])
    if not names:
        sys.exit("LEAN.md lists no theorems")
    return names


def main():
    if len(sys.argv) != 1:
        sys.exit("usage: python3 proofs/scripts/check.py")
    os.chdir(ROOT)
    os.environ["PATH"] = f"{TOOLCHAIN}{os.pathsep}{os.environ['PATH']}"
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ["LAKE_NO_CACHE"] = "1"
    scratch = ROOT / ".lake" / "check"
    scratch.mkdir(parents=True, exist_ok=True)
    log = scratch / "last.log"

    sources = owned_sources()
    for path in sources:
        bad = sorted({m.group() for m in FORBIDDEN.finditer(path.read_text())})
        if bad:
            sys.exit(f"{path}: {', '.join(bad)}")
    lakefile = Path("lakefile.toml").read_text()
    if '"-DwarningAsError=true"' not in lakefile:
        sys.exit("lakefile.toml does not make warnings errors")
    modules = [".".join(p.with_suffix("").parts) for p in sources if p.suffix == ".lean"]
    print(f"Source scan passed: {len(sources)} files.", flush=True)

    shutil.rmtree(ROOT / ".lake" / "build", ignore_errors=True)
    guarded(["lake", "--wfail", "build", "Fv", "fv_vectors"], log)
    print(f"Built {len(modules)} modules and fv_vectors.", flush=True)

    sets = subprocess.run([sys.executable, "-I", ROOT / "scripts" / "sets.py", "--check"])
    if sets.returncode != 0:
        sys.exit("parameter sets out of date")
    print("Fv/Spec/Sets.lean matches verify/src/sets.rs.", flush=True)

    vectors = REPO / "vectors" / "vectors.jsonl"
    count = sum(1 for line in vectors.read_text().splitlines() if line.strip())
    out = guarded([ROOT / ".lake/build/bin/fv_vectors", vectors], log)
    if not re.search(rf"^PASS {count} vectors, \d+ mutations rejected$", out, re.MULTILINE):
        print(out, end="")
        sys.exit("vector replay did not pass every vector")
    print(out, end="", flush=True)

    names = listed_theorems()
    audit = scratch / "Audit.lean"
    audit.write_text("import Lean\n" + "".join(f"import {m}\n" for m in modules) +
                     Path("scripts/Audit.lean.in").read_text() +
                     f'\naudit_owned "{" ".join(modules)}"\n'
                     f'audit_listed "{" ".join(modules)}" "{" ".join(names)}"\n')
    out = guarded(["lake", "env", "lean", "-DwarningAsError=true", "-M8192", "-j1", audit], log)
    audited = re.findall(r"AUDITED (\S+): (\d+) declarations", out)
    listed = re.findall(r"LISTED (\S+):", out)
    if len(audited) != len(modules) + 1 or sorted(listed) != sorted(names):
        print(out, end="")
        sys.exit("audit output incomplete")
    total = sum(int(n) for m, n in audited if m in modules)
    print(f"Audited {total} declarations in {len(modules)} modules; "
          f"{len(listed)} theorems of LEAN.md depend on propext, Classical.choice, Quot.sound only.")
    print("CHECK PASSED")


if __name__ == "__main__":
    main()
