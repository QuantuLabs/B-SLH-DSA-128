use b_slh_dsa_128::sets::{ALL, TOYS};
use b_slh_dsa_128::Params;

/// The `Params` value whose encoding is `e`.
fn decode(e: &[u8; 13]) -> Params {
    Params {
        layers: e[0],
        tree_heights: [e[1], e[2]],
        tree_quat: [e[3], e[4]],
        fors_trees: e[5],
        fors_height: e[6],
        fors_quat: e[7],
        zero_bits: e[8],
        wots_bits: e[9],
        wots_chains: e[10],
        wots_steps: u16::from_be_bytes([e[11], e[12]]),
    }
}

/// `p` with field `f` (in declaration order, array entries apart) moved by `delta`, wrapping.
fn bump(p: &Params, f: usize, delta: u8) -> Params {
    let Params { layers, tree_heights, tree_quat, fors_trees, fors_height, fors_quat, zero_bits, wots_bits, wots_chains, wots_steps } =
        *p;
    let mut v = [
        layers as u16,
        tree_heights[0] as u16,
        tree_heights[1] as u16,
        tree_quat[0] as u16,
        tree_quat[1] as u16,
        fors_trees as u16,
        fors_height as u16,
        fors_quat as u16,
        zero_bits as u16,
        wots_bits as u16,
        wots_chains as u16,
        wots_steps,
    ];
    v[f] = v[f].wrapping_add(delta as u16);
    let b = |i: usize| v[i] as u8;
    Params {
        layers: b(0),
        tree_heights: [b(1), b(2)],
        tree_quat: [b(3), b(4)],
        fors_trees: b(5),
        fors_height: b(6),
        fors_quat: b(7),
        zero_bits: b(8),
        wots_bits: b(9),
        wots_chains: b(10),
        wots_steps: v[11],
    }
}

#[test]
fn encode_layout() {
    let p = Params {
        layers: 1,
        tree_heights: [2, 3],
        tree_quat: [4, 5],
        fors_trees: 6,
        fors_height: 7,
        fors_quat: 8,
        zero_bits: 9,
        wots_bits: 10,
        wots_chains: 11,
        wots_steps: 0x0c0d,
    };
    assert_eq!(p.encode(), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]);
}

#[test]
fn encode_is_injective() {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..1_000_000 {
        let mut e = [0u8; 13];
        for b in &mut e {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *b = x as u8;
        }
        let p = decode(&e);
        assert_eq!(p.encode(), e);
        assert_eq!(decode(&p.encode()), p);
    }
}

#[test]
fn every_field_changes_the_encoding() {
    for (name, p) in TOYS.iter().chain(ALL.iter()) {
        for f in 0..12 {
            for delta in [1, 128, 255] {
                let q = bump(p, f, delta);
                assert_ne!(&q, *p, "{name} field {f}");
                assert_ne!(q.encode(), p.encode(), "{name} field {f} by {delta}");
            }
        }
    }
}
