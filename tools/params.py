#!/usr/bin/env python3
"""Parameter search for B-SLH-DSA-128 (docs/SPEC.md, draft v0.2).

Enumerates hypertree shapes (1 or 2 layers), FORS+C and WOTS+C parameters and
the number of quaternary tree levels, and reports, for a signature cap, a
signature-size budget and a signer budget, the sets with the lowest estimated
verification cost on Solana.

Model
-----
* n = 16 bytes everywhere (NIST category 1, as SLH-DSA-128).
* Security of the few-time layer, per hash query of the adversary, after q
  signatures (SPHINCS+ submission, section 9.3.1, adapted to FORS+C):

      eps(q) = sum_g Pois(g; q / 2^h) * (1 - (1 - 2^-a)^g)^k * 2^-z

  Bits of security = min(128, -log2 eps).
* WOTS+C: l digits base w, fixed verifier step count T; the signer searches a
  counter (expected w^l / N(T) attempts, at most 2^24 by the specification).
* One SHA-256 syscall over b bytes costs 85 + max(10, b // 2) compute units,
  plus GLUE units of surrounding sBPF instructions (see bench/).
* Signer work is counted in SHA-256 compressions per signature. The top tree
  is built at key generation; the signer keeps its levels of at most
  2^CACHE_LEVELS nodes and rebuilds the rest. A lower tree, the FORS trees and
  the two counter searches are paid at every signature. Message of 32 bytes,
  empty context.

Usage: params.py [--cap LOG2Q ...] [--budget BYTES ...] [--sign LOG2 ...]
                 [--keygen LOG2] [--glue N] [--cache LOG2] [--show N]
"""
import argparse
import math
from functools import lru_cache

import numpy as np

N = 16
PREFIX = 28  # PK.seed (16) + ADRS (12)
GLUE = 20  # sBPF instructions around one syscall, until measured
CACHE_LEVELS = 20
MAX_GRIND = 24  # log2 of the WOTS+C counter search allowed by the specification
MAX_ZERO = 24
RATE = 2.1e8  # SHA-256 compressions per second of the signer on 12 threads (B32_F, Apple M3 Pro)
TX_OVERHEAD = 248  # bytes of a v1 transaction around the signature: payer signature, accounts, key, message

_lgamma = np.vectorize(math.lgamma)


def cu(nbytes):
    return 85 + max(10, nbytes // 2) + GLUE


def blocks(nbytes):
    """SHA-256 compressions for an input of nbytes."""
    return (nbytes + 9 + 63) // 64


@lru_cache(maxsize=None)
def _log2_cover(logq, h, a):
    """log2 of sum_g Pois(g; q / 2^h) * (1 - (1 - 2^-a)^g)^k for k = 0 .. 16."""
    lam = 2.0 ** (logq - h)
    lo = max(1, int(lam - 40 * math.sqrt(lam)))
    hi = int(lam + 40 * math.sqrt(lam) + 300)
    g = np.arange(lo, hi + 1, dtype=float)
    logp = -lam + g * math.log(lam) - _lgamma(g + 1)
    cover = np.log(-np.expm1(g * math.log1p(-(2.0 ** -a))))
    lt = logp[None, :] + np.arange(17)[:, None] * cover[None, :]
    m = lt.max(axis=1)
    return (m + np.log(np.exp(lt - m[:, None]).sum(axis=1))) / math.log(2)


def log2_eps(logq, h, a, k, z):
    return float(_log2_cover(logq, h, a)[k]) - z


def bits(logq, h, a, k, z):
    return -log2_eps(logq, h, a, k, z)


def min_k(logq, h, a, z, target):
    """Smallest number of FORS trees reaching the target, or None."""
    ok = np.nonzero(z - _log2_cover(logq, h, a)[2:] >= target)[0]
    return int(ok[0]) + 2 if len(ok) else None


@lru_cache(maxsize=None)
def _counts(l, w):
    c = [1]
    for _ in range(l):
        n = [0] * (len(c) + w - 1)
        for i, v in enumerate(c):
            for j in range(w):
                n[i + j] += v
        c = n
    return c


def wots_steps(w, l, grind_bits):
    """Smallest verifier step count T whose search costs at most 2^grind_bits attempts."""
    total = l * math.log2(w)
    for t, n in enumerate(_counts(l, w)):
        if n and total - math.log2(n) <= grind_bits:
            return t, total - math.log2(n)
    raise ValueError


def wots_choices(lgws=(2, 3, 4, 5, 6)):
    out = []
    for lgw in lgws:
        w, l = 1 << lgw, -(-128 // lgw)
        steps = dict(wots_steps(w, l, g) for g in range(8, MAX_GRIND + 1))
        for t, real in steps.items():
            out.append(dict(lgw=lgw, w=w, l=l, T=t, grind=real,
                            leaf=l * w + blocks(PREFIX + N * l)))
    return out


def nodes(height, quat):
    """Internal nodes of a tree with `quat` quaternary levels at the bottom."""
    n, width = 0, 1 << height
    for t in range(height - quat):
        width >>= 2 if t < quat else 1
        n += width
    return n


def tree_work(height, quat, leaf):
    return (1 << height) * leaf + 2 * nodes(height, quat)


def evaluate(heights, quat, k, a, fq, z, wo):
    """Size, calls, compute units and signer work of one parameter set."""
    d, h, l, t = len(heights), sum(heights), wo["l"], wo["T"]
    size = 20 + N * k * (1 + a + fq) + sum(4 + N * l + N * (x + q) for x, q in zip(heights, quat))
    calls = 1 + k * (a - fq) + sum(t + 2 + x - q for x, q in zip(heights, quat)) - (d - 1)
    units = 85 + (PREFIX + 2 * N + 2) // 2 + 32 // 2 + 10 + GLUE  # three input slices
    units += k * (cu(PREFIX + N) + (a - 2 * fq - 1) * cu(PREFIX + 2 * N) + fq * cu(PREFIX + 4 * N))
    for j, (x, q) in enumerate(zip(heights, quat)):
        fold = 1 if j < d - 1 else 0
        units += cu(PREFIX + (2 * N * k if j == 0 else 2 * N) + 4)
        units += t * cu(PREFIX + N) + cu(PREFIX + N * l)
        units += (x - 2 * q - fold) * cu(PREFIX + 2 * N) + q * cu(PREFIX + 4 * N)
    top, q = heights[-1], quat[-1]
    keygen = tree_work(top, q, wo["leaf"])
    # signer work: FORS trees, message search, WOTS+C searches, lower tree, top-tree part below the cache
    cut = next(s for s in (2 * t if t <= q else q + t for t in range(top - q + 1)) if top - s <= CACHE_LEVELS)
    parts = dict(fors=k * ((2 << a) + 2 * nodes(a, fq)), msg=1 << z,
                 wots=2 ** wo["grind"] * (blocks((PREFIX + 2 * N * k) % 64 + 4) + (2 if d == 2 else 0)),
                 lower=tree_work(heights[0], quat[0], wo["leaf"]) if d == 2 else 0,
                 top=tree_work(cut, min(q, cut // 2), wo["leaf"]) if cut else 0)
    return dict(heights=heights, quat=quat, h=h, k=k, a=a, fq=fq, z=z, wo=wo, size=size, calls=calls,
                cu=units, floor=units - GLUE * calls, parts=parts, sign=math.log2(sum(parts.values())),
                keygen=math.log2(keygen))


def fill(heights, k, a, spare):
    """Spend `spare` bytes on quaternary levels: tree levels first, then whole FORS levels."""
    d = len(heights)
    quat = []
    for j in reversed(range(d)):
        q = min(spare // N, (heights[j] - (1 if j < d - 1 else 0)) // 2)
        spare -= q * N
        quat.insert(0, q)
    fq = min(spare // (N * k), (a - 1) // 2)
    return tuple(quat), fq


def shapes(max_h=40):
    for h0 in range(14, 31):
        yield (h0,)
    for h0 in range(4, 25):
        for h1 in range(8, 33):
            if h0 + h1 <= max_h:
                yield (h0, h1)


def search(logq, budget, sign_budgets, max_keygen, target=128.0, show=3):
    """Best sets per signer budget (log2 compressions), lowest compute units first."""
    wots = wots_choices()
    best = {s: [] for s in sign_budgets}
    for heights in shapes():
        h = sum(heights)
        fors = []
        for a in range(6, 27):
            for z in (0,) + tuple(range(12, MAX_ZERO + 1, 2)):
                k = min_k(logq, h, a, z, target)
                if k is not None and k <= 16 and k * a + h + z <= 256:
                    fors.append((k, a, z))
        for wo in wots:
            if (1 << heights[-1]) * wo["leaf"] > 2 ** max_keygen:
                continue
            fixed = 20 + sum(4 + N * wo["l"] + N * x for x in heights)
            for k, a, z in fors:
                spare = budget - fixed - N * k * (1 + a)
                if spare < 0:
                    continue
                quat, fq = fill(heights, k, a, spare)
                r = evaluate(heights, quat, k, a, fq, z, wo)
                for s in sign_budgets:
                    if r["sign"] <= s:
                        best[s].append(r)
        for s in sign_budgets:
            best[s] = distinct(sorted(best[s], key=lambda r: (r["cu"], r["size"], r["sign"])), show)
    return best


def distinct(rows, n):
    """First n rows that differ in shape, WOTS base or FORS size."""
    seen, out = set(), []
    for r in rows:
        key = (r["heights"], r["wo"]["lgw"], r["k"], r["a"])
        if key not in seen:
            seen.add(key)
            out.append(r)
        if len(out) == n:
            break
    return out


def seconds(log2_work):
    return 2 ** log2_work / RATE


def frontier(logq, budgets, max_sign_ms, max_keygen_s, target=128.0):
    """Every set filled to each budget whose model signing and key generation fit the limits."""
    smax, kmax = max_sign_ms / 1e3 * RATE, max_keygen_s * RATE
    wots = wots_choices()
    out = []
    for heights in shapes():
        h, d = sum(heights), len(heights)
        fors = [(k, a, z) for a in range(4, 27) for z in range(MAX_ZERO + 1)
                if (k := min_k(logq, h, a, z, target)) is not None and k <= 16 and k * a + h + z <= 256
                and k * (2 << a) + (1 << z) <= smax]
        for wo in wots:
            if (1 << heights[-1]) * wo["leaf"] > kmax or (d == 2 and (1 << heights[0]) * wo["leaf"] > smax):
                continue
            fixed = 20 + sum(4 + N * wo["l"] + N * x for x in heights)
            for k, a, z in fors:
                for budget in budgets:
                    spare = budget - fixed - N * k * (1 + a)
                    if spare >= 0:
                        quat, fq = fill(heights, k, a, spare)
                        r = evaluate(heights, quat, k, a, fq, z, wo)
                        if seconds(r["sign"]) * 1e3 <= max_sign_ms:
                            out.append(dict(r, budget=budget))
    return out


def frow(r, logq):
    wo, h, q = r["wo"], list(r["heights"]) + [0], list(r["quat"]) + [0]
    s = f"set([{h[0]},{h[1]}],[{q[0]},{q[1]}],{r['k']},{r['a']},{r['fq']},{r['z']},{wo['lgw']},{wo['l']},{wo['T']})"
    return (f"{s:<41} {r['size']:>4} B, {4096 - TX_OVERHEAD - r['size']:>3} B left | {r['calls']:>4} calls,"
            f" floor {r['floor']:>6}, units {r['cu']:>6} | sign {seconds(r['sign']) * 1e3:5.1f} ms,"
            f" keygen {seconds(r['keygen']):4.1f} s | {bits(logq, r['h'], r['a'], r['k'], r['z']):.1f} bits")


def fmt(r, logqs=(24, 28, 32, 36, 40, 48)):
    wo = r["wo"]
    sec = " ".join(f"{min(128.0, bits(q, r['h'], r['a'], r['k'], r['z'])):4.0f}" for q in logqs)
    hs = "+".join(str(x) for x in r["heights"])
    qs = "+".join(str(x) for x in r["quat"])
    return (f"h={hs:<5} q={qs:<5} | FORS k={r['k']:>2} a={r['a']:>2} fq={r['fq']} z={r['z']:>2}"
            f" | WOTS lgw={wo['lgw']} l={wo['l']:>2} T={wo['T']:>3} search 2^{wo['grind']:4.1f}"
            f" | {r['size']:>4} B {r['calls']:>3} calls {r['cu'] / 1000:5.1f}k CU"
            f" | sign 2^{r['sign']:4.1f} keygen 2^{r['keygen']:4.1f} | bits@2^({','.join(map(str, logqs))}): {sec}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cap", type=int, nargs="*", default=[32, 36, 40])
    ap.add_argument("--budget", type=int, nargs="*", default=[3700])
    ap.add_argument("--sign", type=float, nargs="*", default=[22, 24, 26, 28])
    ap.add_argument("--keygen", type=float, default=34)
    ap.add_argument("--glue", type=int, default=GLUE, help="sBPF instructions per hash call")
    ap.add_argument("--cache", type=int, default=CACHE_LEVELS, help="log2 of the top-tree level the signer keeps")
    ap.add_argument("--show", type=int, default=2)
    ap.add_argument("--frontier", action="store_true",
                    help="lowest-unit set per budget, --sign-ms and --keygen-s limit (model times at --rate)")
    ap.add_argument("--sign-ms", type=float, nargs="*", default=[50, 100])
    ap.add_argument("--keygen-s", type=float, nargs="*", default=[20, 60])
    ap.add_argument("--rate", type=float, default=RATE, help="signer SHA-256 compressions per second")
    args = ap.parse_args()
    GLUE, CACHE_LEVELS, RATE = args.glue, args.cache, args.rate
    if args.frontier:
        for logq in args.cap:
            rows = frontier(logq, args.budget, 4 * max(args.sign_ms), max(args.keygen_s))
            for budget in args.budget:
                for kg in args.keygen_s:
                    fit = [r for r in rows if r["budget"] == budget and seconds(r["keygen"]) <= kg]
                    print(f"\n== cap 2^{logq}, signature <= {budget} B, keygen <= {kg:g} s ==")
                    for s in args.sign_ms:
                        ok = [r for r in fit if seconds(r["sign"]) * 1e3 <= s]
                        best = min(ok, key=lambda r: (r["cu"], r["size"], r["sign"]), default=None)
                        print(f"  sign <= {s:>3g} ms: " + (frow(best, logq) if best else "(none)"))
                    fast = min(fit, key=lambda r: r["sign"], default=None)
                    if fast is None:
                        print(f"  fastest: none under {4 * max(args.sign_ms):g} ms")
                    else:
                        share = " ".join(f"{n} {v / 2 ** fast['sign']:.0%}" for n, v in fast["parts"].items() if v)
                        print(f"  fastest: {seconds(fast['sign']) * 1e3:.1f} ms ({share})")
        raise SystemExit
    print(f"check: SLH-DSA-128s at 2^64 signatures -> {bits(64, 63, 12, 14, 0):.1f} bits (expected 133.7)")
    for logq in args.cap:
        for budget in args.budget:
            best = search(logq, budget, args.sign, args.keygen, show=args.show)
            for s in args.sign:
                print(f"\n== cap 2^{logq}, signature <= {budget} B, sign <= 2^{s:g}, keygen <= 2^{args.keygen:g} ==")
                if not best[s]:
                    print("  (no parameter set)")
                for r in best[s]:
                    print("  " + fmt(r))
