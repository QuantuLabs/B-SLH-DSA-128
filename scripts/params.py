#!/usr/bin/env python3
"""Parameters of B-SLH-DSA-128 (docs/SPEC.md).

`--named` prints the figures of the named sets. The default mode enumerates
hypertree shapes (1 or 2 layers), FORS+C and WOTS+C parameters and the number
of quaternary tree levels, and reports, for a signature budget, a
signature-size limit and a signer budget, the sets with the lowest estimated
verification cost on Solana.

Model
-----
* n = 16 bytes everywhere (NIST category 1, as SLH-DSA-128).
* Security of the few-time layer per fresh hash query of the adversary,
  averaged over q independent uniform draws of a FORS instance and its leaf
  indices (SPHINCS+ submission, section 9.3.3, adapted to FORS+C).
  The reference is the binomial form

      eps(q) = sum_{g >= 1} Bin(g; q, 2^-h) * (1 - (1 - 2^-a)^g)^k * 2^-z

  (`log2_eps_binomial`). The search uses its Poisson approximation, with
  Pois(g; q / 2^h) in place of Bin(g; q, 2^-h), which gives fewer bits and
  agrees to 1e-6 bits on the named sets. Bits of security = -log2 eps; the
  combined figure adds the 2^-128 chance of a generic preimage:
  -log2(2^-128 + eps).
* WOTS+C: l digits base w, fixed verifier step count T. Selection requires
  an unbounded mean w^l / N(T) at most 2^24. The counter allows 2^32 attempts.
* One SHA-256 syscall costs 85 compute units plus max(10, b // 2) per
  b-byte input slice. The model prices each four-child call at its
  cheapest split and adds GLUE units for surrounding sBPF instructions
  (see bench/).
* Signer work is counted in SHA-256 compressions per signature. The top tree
  is built at key generation; the signer keeps its levels of at most
  2^CACHE_LEVELS nodes and rebuilds the rest. A lower tree, the FORS trees and
  the two counter searches are paid at every signature, and the checks of
  "Signer integrity" pay the FORS trees, the lower tree and the WOTS+C searches
  a second time. Message of 32 bytes, empty context.

Usage: params.py [--named] [--cap LOG2Q ...] [--budget BYTES ...] [--sign LOG2 ...]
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
MAX_GRIND = 24  # log2 of the maximum mean WOTS+C search cost
MAX_ZERO = 24
RATE = 4.3e8  # SHA-256 compressions per second of the signer on 12 threads (B34_37C with its checks, Apple M3 Pro)
TX_OVERHEAD = 248  # bytes of a v1 transaction around the signature: payer signature, accounts, key, message

_lgamma = np.vectorize(math.lgamma)

# The named sets of docs/SPEC.md: tree heights and quaternary levels per layer, FORS k, a, fq, z, WOTS lgw, l, T, and
# log2 of the budget Q.
NAMED = {
    "B34_37C": dict(heights=(13, 22), quat=(0, 2), k=8, a=15, fq=0, z=19, lgw=4, l=32, T=136, budget=34),
    "B32_37": dict(heights=(12, 21), quat=(0, 4), k=8, a=15, fq=0, z=19, lgw=4, l=32, T=136, budget=32),
}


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


def log2_eps_binomial(logq, h, a, k, z):
    """Reference log2 eps for q = 2^logq independent uniform draws (integer logq)."""
    q, p = 2 ** logq, 2.0 ** -h
    lam = q * p
    hi = min(q, int(lam + 40 * math.sqrt(lam) + 300))
    terms, logc = [], 0.0
    for g in range(1, hi + 1):
        logc += math.log(q - g + 1) - math.log(g)
        cover = math.log(-math.expm1(g * math.log1p(-(2.0 ** -a))))
        terms.append(logc + g * math.log(p) + (q - g) * math.log1p(-p) + k * cover)
    m = max(terms)
    return (m + math.log(sum(math.exp(t - m) for t in terms))) / math.log(2) - z


def combined(log2e):
    """-log2(2^-128 + eps)."""
    return -math.log2(2.0 ** -128 + 2.0 ** log2e)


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
    """Smallest verifier step count T with unbounded mean search cost at most 2^grind_bits attempts."""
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
    calls = 2 + k * (a - fq) + sum(t + 2 + x - q for x, q in zip(heights, quat)) - (d - 1)
    units = cu(PREFIX + 13)  # parameter binding
    units += 85 + (PREFIX + 2 * N + 2) // 2 + 10 + 32 // 2 + 10 + GLUE  # message digest: header, empty context, message, counter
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
    parts = dict(fors=2 * k * ((2 << a) + 2 * nodes(a, fq)), msg=1 << z,
                 wots=2 * 2 ** wo["grind"] * (blocks((PREFIX + 2 * N * k) % 64 + 4) + (2 if d == 2 else 0)),
                 lower=2 * tree_work(heights[0], quat[0], wo["leaf"]) if d == 2 else 0,
                 top=tree_work(cut, min(q, cut // 2), wo["leaf"]) if cut else 0)
    return dict(heights=heights, quat=quat, h=h, k=k, a=a, fq=fq, z=z, wo=wo, size=size, calls=calls,
                cu=units, floor=units - GLUE * calls, parts=parts, sign=math.log2(sum(parts.values())),
                keygen=math.log2(keygen))


def wots_of(lgw, l, t):
    """The WOTS+C choice of base 2^lgw, l chains and target t, with its expected search cost."""
    w = 1 << lgw
    return dict(lgw=lgw, w=w, l=l, T=t, grind=l * lgw - math.log2(_counts(l, w)[t]), leaf=l * w + blocks(PREFIX + N * l))


def named():
    """Figures of the named sets and of SLH-DSA-SHA2-128s; eps from the binomial form."""
    for name, s in NAMED.items():
        wo = wots_of(s["lgw"], s["l"], s["T"])
        r = evaluate(s["heights"], s["quat"], s["k"], s["a"], s["fq"], s["z"], wo)
        q = s["budget"]
        print(f"{name}: h={s['heights']} q={s['quat']} k={s['k']} a={s['a']} fq={s['fq']} z={s['z']} w={wo['w']} l={s['l']}"
              f" T={s['T']} | {r['size']} B, {r['calls']} hash calls, model {r['cu']} CU")
        print(f"  signer 2^{r['sign']:.2f} compressions with checks ({seconds(r['sign']) * 1e3:.1f} ms at {RATE:.3g}/s),"
              f" WOTS+C search 2^{wo['grind']:.2f}, key generation 2^{r['keygen']:.2f} ({seconds(r['keygen']):.1f} s)")
        for m, label in ((0, "Q"), (1, "2Q"), (2, "4Q")):
            e = log2_eps_binomial(q + m, r["h"], s["a"], s["k"], s["z"])
            print(f"  at {label} = 2^{q + m}: binomial FORS+C {-e:.2f} bits, combined {combined(e):.2f}")
        print(f"  Poisson at Q: {-log2_eps(q, r['h'], s['a'], s['k'], s['z']):.6f} bits,"
              f" binomial {-log2_eps_binomial(q, r['h'], s['a'], s['k'], s['z']):.6f}")
    for q in (64, 65):
        e = log2_eps_binomial(q, 63, 12, 14, 0)
        print(f"SLH-DSA-SHA2-128s at 2^{q}: FORS {-e:.2f} bits, combined {combined(e):.2f}")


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
            f" keygen {seconds(r['keygen']):4.1f} s | {bits(logq, r['h'], r['a'], r['k'], r['z']):.1f} Poisson FORS bits")


def fmt(r, logqs=(24, 28, 32, 36, 40, 48)):
    wo = r["wo"]
    sec = " ".join(f"{min(128.0, bits(q, r['h'], r['a'], r['k'], r['z'])):4.0f}" for q in logqs)
    hs = "+".join(str(x) for x in r["heights"])
    qs = "+".join(str(x) for x in r["quat"])
    return (f"h={hs:<5} q={qs:<5} | FORS k={r['k']:>2} a={r['a']:>2} fq={r['fq']} z={r['z']:>2}"
            f" | WOTS lgw={wo['lgw']} l={wo['l']:>2} T={wo['T']:>3} search 2^{wo['grind']:4.1f}"
            f" | {r['size']:>4} B {r['calls']:>3} calls {r['cu'] / 1000:5.1f}k CU"
            f" | sign 2^{r['sign']:4.1f} keygen 2^{r['keygen']:4.1f} | min(128, Poisson FORS bits)@2^({','.join(map(str, logqs))}): {sec}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--named", action="store_true", help="figures of the named sets")
    ap.add_argument("--cap", type=int, nargs="*", default=[32, 34])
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
    if args.named:
        named()
        raise SystemExit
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
