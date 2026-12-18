#!/usr/bin/env python3
"""Sanity checks behind docs/SECURITY.md.

1. The few-time forgery formula against a simulation on toy parameters.
2. WOTS+C: same-sum codewords never dominate one another (exhaustive, toy).
3. WOTS+C: grinding cost for the chosen step counts, and the damage when one
   WOTS key signs under two different counters.
"""
import itertools
import math
import random

from params import _counts, log2_eps


def simulate(h, a, k, z, q, reps=40, seed=1):
    """Average forgery probability per adversary hash query, toy parameters."""
    rnd = random.Random(seed)
    t = 1 << a
    total = 0.0
    for _ in range(reps):
        instances = {}
        for _ in range(q):
            sets = instances.setdefault(rnd.randrange(1 << h), [set() for _ in range(k)])
            for s in sets:
                s.add(rnd.randrange(t))
        p = sum(math.prod(len(s) / t for s in sets) for sets in instances.values()) / (1 << h)
        total += p / (1 << z)
    return math.log2(total / reps)


def count_at_least(lower, w, steps_sum):
    """Codewords c with lower[i] <= c[i] <= w-1 and digit sum steps_sum."""
    c = [1]
    for lb in lower:
        n = [0] * (len(c) + w - 1)
        for i, v in enumerate(c):
            for j in range(lb, w):
                n[i + j] += v
        c = n
    return c[steps_sum] if steps_sum < len(c) else 0


def sample_codeword(rnd, w, l, digit_sum):
    mu = digit_sum / l
    while True:
        c = [min(w - 1, max(0, round(rnd.gauss(mu, 2.5)))) for _ in range(l)]
        if sum(c) == digit_sum:
            return c


if __name__ == "__main__":
    print(f"SLH-DSA-128s at 2^64 signatures: {-log2_eps(64, 63, 12, 14, 0):.1f} bits (expected 133.7)")

    print("\nformula vs simulation (log2 of forgery probability per query)")
    for h, a, k, z, q in [(4, 4, 2, 4, 32), (6, 5, 3, 5, 64), (4, 4, 3, 0, 32), (8, 6, 3, 6, 1024)]:
        print(f"  h={h} a={a} k={k} z={z} q={q}: formula {log2_eps(math.log2(q), h, a, k, z):7.2f}"
              f"  simulation {simulate(h, a, k, z, q):7.2f}")

    w, l = 4, 4
    words = [c for c in itertools.product(range(w), repeat=l) if sum(c) == 6]
    bad = sum(1 for x in words for y in words if x != y and all(b >= a_ for a_, b in zip(x, y)))
    print(f"\nWOTS+C toy (w=4, l=4, sum=6): dominating pairs = {bad} of {len(words) ** 2}")

    rnd = random.Random(7)
    for w, l, steps in [(16, 32, 197), (16, 32, 128), (4, 64, 56)]:
        digit_sum = l * (w - 1) - steps
        valid = _counts(l, w)[steps]
        bits_total = l * math.log2(w)
        print(f"\nWOTS+C w={w} l={l} T={steps}: valid codewords 2^{math.log2(valid):.1f},"
              f" signer grinding 2^{bits_total - math.log2(valid):.1f}")
        res = []
        for _ in range(20):
            x, y = sample_codeword(rnd, w, l, digit_sum), sample_codeword(rnd, w, l, digit_sum)
            low = [min(p, q_) for p, q_ in zip(x, y)]
            res.append(math.log2(count_at_least(low, w, digit_sum)) - bits_total)
        res.sort()
        print(f"  one key, two counters: forgery probability per query ~2^{res[len(res) // 2]:.0f}"
              f" (median of 20 random pairs) instead of 2^-{bits_total:.0f}")
