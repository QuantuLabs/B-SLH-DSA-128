#!/usr/bin/env python3
"""Parameter search for SLH-DSA-FV.

Enumerates hypertree shapes (1 or 2 layers, unequal heights allowed), FORS+C,
WOTS+C and tree arities, and reports for a signature-size budget, a signature
cap and a signer budget the set with the lowest estimated verification cost on
Solana.

Model
-----
* n = 16 bytes everywhere (NIST category 1, as SLH-DSA-128).
* Security of the few-time layer, per hash query of the adversary, after q
  signatures (SPHINCS+ submission, section 9.3.1, adapted to FORS+C):

      eps(q) = sum_g Pois(g; q / 2^h) * (1 - (1 - 2^-a)^g)^k * 2^-z

  k = FORS trees present in the signature, z = digest bits forced to zero by
  grinding. Bits of security = min(128, -log2 eps).
* WOTS+C: l digits base w, fixed verifier step count T. Codewords with the
  same sum are pairwise incomparable, so no checksum chains are needed; the
  signer grinds a counter (expected w^l / N(T) tries).
* One SHA-256 syscall over b bytes costs 85 + max(10, b // 2) compute units,
  plus GLUE units of surrounding sBPF instructions (see bench/). Inputs follow
  docs/SPEC.md: a 28-byte prefix (PK.seed and address) and the payload.
* Signer work is counted in hash calls. The top tree is built once (key
  generation) and its upper levels are cached; lower layers, FORS and the two
  grinding loops are paid at every signature.

Usage: params.py [--budget BYTES ...] [--cap LOG2Q ...] [--sign LOG2 ...]
                 [--keygen LOG2 ...] [--show N]
"""
import argparse
import math
from functools import lru_cache

import numpy as np

N = 16
PREFIX = 28  # PK.seed (16) + ADRS (12)
GLUE = 20  # sBPF instructions around one syscall, until measured
CACHE_LEVELS = 16  # top-tree levels the signer keeps (2^16 nodes of 16 bytes)
DIGEST_TRY = 5  # hash calls per randomizer attempt (HMAC and message digest)

_lgamma = np.vectorize(math.lgamma)


def cu(nbytes):
    return 85 + max(10, nbytes // 2) + GLUE


@lru_cache(maxsize=None)
def log2_eps(logq, h, a, k, z):
    lam = 2.0 ** (logq - h)
    lo = max(1, int(lam - 40 * math.sqrt(lam)))
    hi = int(lam + 40 * math.sqrt(lam) + 300)
    g = np.arange(lo, hi + 1, dtype=float)
    logp = -lam + g * math.log(lam) - _lgamma(g + 1)
    cover = np.log(-np.expm1(g * math.log1p(-(2.0 ** -a))))
    lt = logp + k * cover
    m = lt.max()
    return (m + math.log(np.exp(lt - m).sum())) / math.log(2) - z


def bits(logq, h, a, k, z):
    return -log2_eps(logq, h, a, k, z)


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
    """Smallest verifier step count T whose grinding cost is <= 2^grind_bits."""
    total = l * math.log2(w)
    for t, n in enumerate(_counts(l, w)):
        if n and total - math.log2(n) <= grind_bits:
            return t, total - math.log2(n)
    raise ValueError


def wots_choices(grinds=(8, 12, 16, 20, 24, 28)):
    out = []
    for lgw in (1, 2, 3, 4):
        w = 1 << lgw
        l = -(-128 // lgw)
        for g in grinds:
            t, real = wots_steps(w, l, g)
            out.append(dict(w=w, l=l, T=t, grind=real,
                            size=4 + N * l,
                            calls=t + 2,
                            cu=cu(PREFIX + 20) + t * cu(PREFIX + N) + cu(PREFIX + N * l),
                            leaf=l * w + 1))
    return out


WOTS = wots_choices()


def fors_choices(logq, h, target, zs=(0, 16, 18, 20, 22, 24), a_range=range(8, 27)):
    """Non-dominated (size, cu, sign) FORS+C options for a hypertree of height h."""
    out = []
    for a in a_range:
        for z in zs:
            k = next((kk for kk in range(2, 17) if bits(logq, h, a, kk, z) >= target), None)
            if k is None or k * a + h + z > 256:
                continue
            for bf, q4 in [(1, q) for q in range(a // 2 + 1)] + [(3, 0), (4, 0)]:
                if a % bf:
                    continue
                if bf == 1:
                    calls, sibs = a - q4, a + q4
                    climb = (a - 2 * q4) * cu(PREFIX + 2 * N) + q4 * cu(PREFIX + 4 * N)
                    nodes = 2 - 2.0 ** (-2 * q4) * (2 / 3) if q4 else 2
                else:
                    af = 1 << bf
                    calls, sibs = a // bf, (a // bf) * (af - 1)
                    climb = calls * cu(PREFIX + N * af)
                    nodes = 1 + 1 / (af - 1)
                out.append(dict(a=a, k=k, z=z, bf=bf, fq=q4,
                                size=k * N * (1 + sibs),
                                calls=k * (1 + calls) + 1,
                                cu=k * (cu(PREFIX + N) + climb) + cu(PREFIX + N * k),
                                sign=k * (1 << a) * (1 + nodes) + DIGEST_TRY * (1 << z)))
    keep = []
    for r in sorted(out, key=lambda r: (r["cu"], r["size"], r["sign"])):
        if not any(o["size"] <= r["size"] and o["sign"] <= r["sign"] for o in keep):
            keep.append(r)
    return keep


def shapes(max_h=40):
    for h0 in range(16, 27):
        yield (h0,)
    for h0 in range(4, 25):
        for h1 in range(4, 27):
            if 24 <= h0 + h1 <= max_h:
                yield (h0, h1)


def search(budget, logq, max_sign, max_keygen, target=128.0):
    rows = []
    hmsg = cu(PREFIX + 34) + 16
    for heights in shapes():
        h, d = sum(heights), len(heights)
        fors = fors_choices(logq, h, target)
        if not fors:
            continue
        for bx, tq in [(1, q) for q in range(sum(x // 2 for x in heights) + 1)] + [(3, 0), (4, 0)]:
            if any(x % bx for x in heights):
                continue
            ax = 1 << bx
            if bx == 1:
                levels = h - tq
                path_size = N * (h + tq)
                path_cu = (h - 2 * tq) * cu(PREFIX + 2 * N) + tq * cu(PREFIX + 4 * N)
            else:
                levels = h // bx
                path_size = N * levels * (ax - 1)
                path_cu = levels * cu(PREFIX + N * ax)
            for wc in WOTS:
                top = heights[-1]
                keygen = (1 << top) * wc["leaf"]
                if keygen > max_keygen:
                    continue
                trees = sum(1 << x for x in heights[:-1]) * wc["leaf"]
                trees += (1 << (top - CACHE_LEVELS)) * wc["leaf"] if top > CACHE_LEVELS else 0
                sign_ht = trees + d * 2 ** wc["grind"]
                size_ht = N + d * wc["size"] + path_size
                cu_ht = hmsg + d * wc["cu"] + path_cu
                for f in fors:
                    size = size_ht + f["size"]
                    sign = sign_ht + f["sign"]
                    if size > budget or sign > max_sign:
                        continue
                    rows.append(dict(heights=heights, h=h, d=d, bx=bx, tq=tq, fq=f['fq'], size=size, sign=sign, keygen=keygen,
                                     calls=f["calls"] + d * wc["calls"] + levels + 1,
                                     cu=cu_ht + f["cu"], a=f["a"], k=f["k"], z=f["z"], bf=f["bf"],
                                     w=wc["w"], l=wc["l"], T=wc["T"], wgrind=wc["grind"]))
    rows.sort(key=lambda r: (r["cu"], r["size"], r["sign"]))
    return rows


def fmt(r, logqs=(24, 28, 32, 40)):
    sec = " ".join(f"{min(128.0, bits(q, r['h'], r['a'], r['k'], r['z'])):4.0f}" for q in logqs)
    hs = "+".join(str(x) for x in r["heights"])
    far = f"2+{r['fq']}x4" if r["bf"] == 1 else str(1 << r["bf"])
    tar = f"2+{r['tq']}x4" if r["bx"] == 1 else str(1 << r["bx"])
    return (f"h={hs:<5} | FORS k={r['k']:>2} a={r['a']:>2} z={r['z']:>2} ar={far:>6}"
            f" | WOTS w={r['w']:>2} l={r['l']:>3} T={r['T']:>3} g=2^{r['wgrind']:.0f} | tree ar={tar:>6}"
            f" | {r['size']:>5} B {r['calls']:>4} calls {r['cu'] / 1000:5.1f}k CU"
            f" | sign 2^{math.log2(r['sign']):.1f} keygen 2^{math.log2(r['keygen']):.1f} | bits@2^(24,28,32,40): {sec}")


def distinct(rows, n):
    """First n rows that differ in shape or WOTS choice, to show alternatives."""
    seen, out = set(), []
    for r in rows:
        key = (r["heights"], r["w"], r["k"], r["a"])
        if key not in seen:
            seen.add(key)
            out.append(r)
        if len(out) == n:
            break
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--budget", type=int, nargs="*", default=[3700, 7700])
    ap.add_argument("--cap", type=int, nargs="*", default=[24, 28])
    ap.add_argument("--sign", type=float, nargs="*", default=[22, 25.5, 28])
    ap.add_argument("--keygen", type=float, nargs="*", default=[25, 32])
    ap.add_argument("--show", type=int, default=3)
    ap.add_argument("--prefix", type=int, default=PREFIX, help="bytes hashed before the payload")
    ap.add_argument("--glue", type=int, default=GLUE, help="sBPF instructions per hash call")
    args = ap.parse_args()
    PREFIX, GLUE = args.prefix, args.glue
    WOTS = wots_choices()
    print(f"check: SLH-DSA-128s at 2^64 signatures -> {bits(64, 63, 12, 14, 0):.1f} bits (expected 133.7)")
    for logq in args.cap:
        for budget in args.budget:
            for kg in args.keygen:
                for sg in args.sign:
                    rows = search(budget, logq, 2 ** sg, 2 ** kg)
                    print(f"\n== cap 2^{logq}, signature <= {budget} B, sign <= 2^{sg:g}, keygen <= 2^{kg:g} ==")
                    if not rows:
                        print("  (no parameter set)")
                    for r in distinct(rows, args.show):
                        print("  " + fmt(r))
