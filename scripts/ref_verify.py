#!/usr/bin/env python3
"""Reference verifier of B-SLH-DSA-128, written from docs/SPEC.md alone.

Usage: python3 -I scripts/ref_verify.py vectors/vectors.jsonl

Verifies every vector of the file and checks that it makes the number of hash calls the specification
states. Checks rejection of one bit flipped per 16-byte block of the signature and per field (each
16-byte value and each 4-byte counter), changes to the public key, context and message, the signature
one byte shorter or longer, and each scalar parameter and each entry of h and q moved by one, at a
fixed layer count. Exits with status 0 only if every vector is accepted and every changed input rejected.
"""
import hashlib
import json
import sys

N = 16


def adrs(typ, layer, index, b7, b8):
    return bytes([typ, layer]) + index.to_bytes(5, "big") + bytes([b7]) + b8.to_bytes(4, "big")


def bits(d, off, n):
    """n bits of d from bit off, most significant bit first."""
    return (int.from_bytes(d, "big") >> (len(d) * 8 - off - n)) & ((1 << n) - 1)


def valid(p):
    """The limits of the Parameters section."""
    d, hs, qs = p["d"], p["h"], p["q"]
    k, a, fq, z, lgw, l, T = (p[x] for x in ("k", "a", "fq", "z", "lgw", "l", "T"))
    if d not in (1, 2) or len(hs) != d or len(qs) != d:
        return False
    if any(not 1 <= hj <= 32 for hj in hs) or sum(hs) > 40:
        return False
    if any(qj < 0 or 2 * qj > hs[j] - (1 if j < d - 1 else 0) for j, qj in enumerate(qs)):
        return False
    if not (1 <= k <= 16 and a >= 1 and k << a <= 1 << 32 and 0 <= fq and 2 * fq <= a - 1):
        return False
    if not (0 <= z <= 24 and k * a + sum(hs) + z <= 256):
        return False
    if not (1 <= lgw <= 8 and 128 <= l * lgw <= 256 and l <= 128):
        return False
    return 0 < T < l * ((1 << lgw) - 1)


def enc(p):
    """ENC: one byte per parameter, h_1 and q_1 zero when d = 1, then T in two bytes."""
    h, q = p["h"] + [0], p["q"] + [0]
    return bytes([p["d"], h[0], h[1], q[0], q[1], p["k"], p["a"], p["fq"], p["z"], p["lgw"], p["l"]]) + p["T"].to_bytes(2, "big")


def size(p):
    k, a, fq, l = p["k"], p["a"], p["fq"], p["l"]
    return 20 + 16 * k * (1 + a + fq) + sum(4 + 16 * l + 16 * (hj + qj) for hj, qj in zip(p["h"], p["q"]))


def hash_calls(p):
    k, a, fq, T, d = p["k"], p["a"], p["fq"], p["T"], p["d"]
    return 2 + k * (a - fq) + sum(T + 2 + hj - qj for hj, qj in zip(p["h"], p["q"])) - (d - 1)


class Hash:
    """The hash calls of one verification, counted."""

    def __init__(self):
        self.calls = 0

    def __call__(self, data):
        self.calls += 1
        return hashlib.sha256(data).digest()


def s_of(t, Q):
    return 2 * t if t <= Q else Q + t


def climb(th, typ, layer, index, base, node, p, Q, sig, o, top):
    """Climbs from level 0 to level `top` of a tree with Q quaternary levels, the leaf at
    position p, the siblings read from sig[o:]. Node m of level t is hashed at node index base(t) + m.
    Returns the node of level `top` and the offset after the siblings read."""
    for t in range(1, top + 1):
        ar = 4 if t <= Q else 2
        slot = (p >> s_of(t - 1, Q)) % ar
        children = []
        for c in range(ar):
            if c == slot:
                children.append(node)
            else:
                children.append(sig[o : o + N])
                o += N
        node = th(typ, layer, index, t, base(t) + (p >> s_of(t, Q)), b"".join(children))[:N]
    return node, o


def fold(node, sib, slot):
    return node + sib if slot == 0 else sib + node


def verify(p, pk, ctx, M, sig):
    """(accepted, hash calls)."""
    H = Hash()
    if not valid(p) or len(pk) != 32 or len(ctx) > 255 or len(sig) != size(p):
        return False, H.calls
    d, hs, qs = p["d"], p["h"], p["q"]
    k, a, fq, z, lgw, l, T = (p[x] for x in ("k", "a", "fq", "z", "lgw", "l", "T"))
    w, h = 1 << lgw, sum(hs)
    seed0, root = pk[:N], pk[N:]

    seed = H(seed0 + adrs(9, 0, 1, 0, 0) + enc(p))[:N]

    def th(typ, layer, index, b7, b8, payload):
        return H(seed + adrs(typ, layer, index, b7, b8) + payload)

    R, ctr = sig[:16], sig[16:20]
    o = 20
    digest = th(6, 0, 0, 0, 0, R + root + bytes([0, len(ctx)]) + ctx + M + ctr)
    if z and bits(digest, k * a + h, z) != 0:
        return False, H.calls
    idx = bits(digest, k * a, h)

    P = b""
    L = a - fq
    for i in range(k):
        x = bits(digest, i * a, a)
        node = th(3, 0, idx, 0, (i << a) + x, sig[o : o + N])[:N]
        o += N
        node, o = climb(th, 3, 0, idx, lambda t: i << (a - s_of(t, fq)), node, x, fq, sig, o, L - 1)
        P += fold(node, sig[o : o + N], (x >> s_of(L - 1, fq)) % 2)
        o += N

    g = idx
    for j in range(d):
        hj, qj = hs[j], qs[j]
        c = th(5, j, g, 0, 0, P + sig[o : o + 4])
        o += 4
        digits = [bits(c, i * lgw, lgw) for i in range(l)]
        if sum(w - 1 - ci for ci in digits) != T:
            return False, H.calls
        ends = b""
        for i in range(l):
            v = sig[o : o + N]
            o += N
            for pos in range(digits[i], w - 1):
                v = th(0, j, g, i, pos, v)[:N]
            ends += v
        leaf, tree = g % (1 << hj), g >> hj
        node = th(1, j, g, 0, 0, ends)[:N]
        Lj = hj - qj
        if j < d - 1:
            node, o = climb(th, 2, j, tree, lambda t: 0, node, leaf, qj, sig, o, Lj - 1)
            P = fold(node, sig[o : o + N], (leaf >> s_of(Lj - 1, qj)) % 2)
            o += N
        else:
            node, o = climb(th, 2, j, tree, lambda t: 0, node, leaf, qj, sig, o, Lj)
        g = tree
    return o == len(sig) and node == root, H.calls


def params(v):
    return {
        "d": len(v["tree_heights"]),
        "h": list(v["tree_heights"]),
        "q": list(v["tree_quat"]),
        "k": v["fors_trees"],
        "a": v["fors_height"],
        "fq": v["fors_quat"],
        "z": v["zero_bits"],
        "lgw": v["wots_bits"],
        "l": v["wots_chains"],
        "T": v["wots_steps"],
    }


def flip(b, bit):
    b = bytearray(b)
    b[bit // 8] ^= 0x80 >> (bit % 8)
    return bytes(b)


def changes(p, pk, ctx, M, sig):
    """Changed inputs, each a (label, parameters, public key, context, message, signature)."""
    covered = set()
    for blk in range(0, len(sig), N):
        bit = 8 * blk + (13 * blk // N) % (8 * min(N, len(sig) - blk))
        covered.add(bit // 8)
        yield f"signature bit {bit}", p, pk, ctx, M, flip(sig, bit)
    widths = [N, 4] + [N] * (p["k"] * (1 + p["a"] + p["fq"]))
    for h, q in zip(p["h"], p["q"]):
        widths.extend([4] + [N] * (p["l"] + h + q))
    offset = 0
    for width in widths:
        if covered.isdisjoint(range(offset, offset + width)):
            yield f"signature bit {8 * offset}", p, pk, ctx, M, flip(sig, 8 * offset)
        offset += width
    yield "signature shorter", p, pk, ctx, M, sig[:-1]
    yield "signature longer", p, pk, ctx, M, sig + b"\0"
    for bit in (0, 127, 128, 255):
        yield f"public key bit {bit}", p, flip(pk, bit), ctx, M, sig
    yield "context longer", p, pk, ctx + b"\0", M, sig
    if ctx:
        yield "context bit 0", p, pk, flip(ctx, 0), M, sig
    yield "message longer", p, pk, ctx, M + b"\0", sig
    if M:
        yield "message bit 0", p, pk, ctx, flip(M, 0), sig
    for f in ("k", "a", "fq", "z", "lgw", "l", "T"):
        for delta in (-1, 1):
            yield f"{f} {delta:+d}", dict(p, **{f: p[f] + delta}), pk, ctx, M, sig
    for j in range(p["d"]):
        for f in ("h", "q"):
            for delta in (-1, 1):
                v = list(p[f])
                v[j] += delta
                yield f"{f}_{j} {delta:+d}", dict(p, **{f: v}), pk, ctx, M, sig


def main(path):
    ok = True
    expected = ["TOY_A", "TOY_B", "TOY_C", "TOY_D", "B_SLH_DSA_128"]
    vectors = changed = 0
    for line in open(path):
        v = json.loads(line)
        if vectors >= len(expected) or v["set"] != expected[vectors]:
            sys.exit("unexpected vector set or order")
        p = params(v)
        pk, ctx, M, sig = (bytes.fromhex(v[x]) for x in ("pk", "ctx", "msg", "sig"))
        accepted, calls = verify(p, pk, ctx, M, sig)
        good = accepted and calls == hash_calls(p) == v["hash_calls"]
        print(f"{v['set']}: {'accepted' if accepted else 'REJECTED'}, {calls} hash calls")
        ok &= good
        vectors += 1
        for label, *case in changes(p, pk, ctx, M, sig):
            changed += 1
            if verify(*case)[0]:
                print(f"{v['set']}: ACCEPTED with {label}")
                ok = False
    ok &= vectors == len(expected)
    print(f"{vectors} vectors, {changed} changed inputs: {'all as expected' if ok else 'FAILURES'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
