#!/usr/bin/env python3
"""Parameter search for SLH-DSA-FV.

Enumerates (hypertree, FORS+C, WOTS+C, tree arity) choices and reports, for a
signature-size budget and a signature cap, the set with the lowest estimated
verification cost on Solana.

Model
-----
* n = 16 bytes everywhere (NIST category 1, as SLH-DSA-128).
* Security of the few-time layer, per hash query of the adversary, after q
  signatures (SPHINCS+ submission, section 9.3.1, adapted to FORS+C):

      eps(q) = sum_g Pois(g; q / 2^h) * (1 - (1 - 2^-a)^g)^k * 2^-z

  k = FORS trees actually present, z = digest bits forced to zero by grinding.
  Bits of security = min(128, -log2 eps).
* WOTS+C: l digits base w, fixed verifier step count T. Codewords with the
  same sum are pairwise incomparable, so no checksum chains are needed; the
  signer grinds a counter (expected w^l / N(T) tries).
* Cost of one SHA-256 syscall: 85 + bytes/2 compute units, plus GLUE units of
  surrounding sBPF instructions (calibrated against bench/ measurements).

Usage: params.py [--budget BYTES] [--cap LOG2Q] [--show N]
"""
import argparse
import math
from functools import lru_cache

import numpy as np

N = 16
ADRS = 16
GLUE = 20  # sBPF instructions around one syscall; see docs/MEASUREMENTS.md

_lgamma = np.vectorize(math.lgamma)


def cu(nbytes):
    return 85 + nbytes // 2 + GLUE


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


def wots_choices():
    out = []
    for w in (4, 8, 16):
        lgw = int(math.log2(w))
        l = -(-128 // lgw)
        for g in (8, 12, 16, 20):
            t, real = wots_steps(w, l, g)
            out.append(dict(w=w, l=l, T=t, grind=real))
    return out


def evaluate(hp, d, a, k, z, bf, bx, wc, top_cached=True):
    h = hp * d
    l, w, T = wc["l"], wc["w"], wc["T"]
    af, ax = 1 << bf, 1 << bx
    fors_levels, xmss_levels = a // bf, hp // bx
    size = N + k * N * (1 + fors_levels * (af - 1)) + d * (4 + N * l + N * xmss_levels * (ax - 1))
    calls = k * (1 + fors_levels) + 1 + d * (1 + T + 1 + xmss_levels) + 1
    cost = (
        cu(2 * N + ADRS + 64)  # H_msg over a 32-byte message plus context framing
        + k * (cu(3 * N) + fors_levels * cu(2 * N + N * af))
        + cu(2 * N + N * k)
        + d * (cu(2 * N + 4 + N) + T * cu(3 * N) + cu(2 * N + N * l) + xmss_levels * cu(2 * N + N * ax))
    )
    tree = (1 << hp) * (l + l * (w - 1) + 1) + (1 << hp)
    fors = k * (1 << a) * 3
    grind = (1 << z) + d * 2 ** wc["grind"]
    sign = fors + grind + (tree if top_cached else d * tree)
    return dict(size=size, calls=calls, cu=cost, sign=sign, keygen=tree, h=h)


def search(budget, logq, target=128.0, max_sign=2 ** 25.5, max_keygen=2 ** 25, z_choices=(0, 16, 18, 20)):
    rows = []
    for hp in range(8, 21):
        for d in (1, 2, 3):
            h = hp * d
            if h > 48 + hp:
                continue
            for a in range(8, 25):
                for z in z_choices:
                    k = next((kk for kk in range(2, 33) if bits(logq, h, a, kk, z) >= target), None)
                    if k is None or k * a + h + z > 256:
                        continue
                    for bf in (1, 2, 3, 4):
                        if a % bf:
                            continue
                        for bx in (1, 2, 3, 4):
                            if hp % bx:
                                continue
                            for wc in WOTS:
                                r = evaluate(hp, d, a, k, z, bf, bx, wc)
                                if r["size"] > budget or r["sign"] > max_sign or r["keygen"] > max_keygen:
                                    continue
                                r.update(hp=hp, d=d, a=a, k=k, z=z, bf=bf, bx=bx, w=wc["w"], l=wc["l"], T=wc["T"],
                                         wgrind=wc["grind"])
                                rows.append(r)
    rows.sort(key=lambda r: (r["cu"], r["size"]))
    return rows


def fmt(r, logqs=(20, 24, 28, 32, 40)):
    sec = " ".join(f"{min(128.0, bits(q, r['h'], r['a'], r['k'], r['z'])):5.0f}" for q in logqs)
    return (f"h={r['h']:>2} d={r['d']} h'={r['hp']:>2} | FORS k={r['k']:>2} a={r['a']:>2} z={r['z']:>2} arity={1 << r['bf']:>2}"
            f" | WOTS w={r['w']:>2} l={r['l']:>2} T={r['T']:>3} grind=2^{r['wgrind']:.0f} | tree arity={1 << r['bx']:>2}"
            f" | sig={r['size']:>5} B  calls={r['calls']:>4}  CU~{r['cu'] / 1000:5.1f}k"
            f" | sign~2^{math.log2(r['sign']):.1f} keygen~2^{math.log2(r['keygen']):.1f} | bits@2^(20,24,28,32,40): {sec}")


WOTS = wots_choices()

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--budget", type=int, nargs="*", default=[3700, 5000, 6000, 7700])
    ap.add_argument("--cap", type=int, nargs="*", default=[24, 28, 32])
    ap.add_argument("--show", type=int, default=3)
    args = ap.parse_args()
    ref = bits(64, 63, 12, 14, 0)
    print(f"check: SLH-DSA-128s at 2^64 signatures -> {ref:.1f} bits (expected 133.7)")
    for logq in args.cap:
        for budget in args.budget:
            rows = search(budget, logq)
            print(f"\n== 128 bits held up to 2^{logq} signatures, signature <= {budget} bytes ==")
            if not rows:
                print("  (no parameter set)")
            for r in rows[: args.show]:
                print("  " + fmt(r))
