//! Parameter sets: toy sets for tests and the full sets indexed by the program's set byte.
use crate::Params;

#[allow(clippy::too_many_arguments)]
const fn set(h: [u8; 2], q: [u8; 2], k: u8, a: u8, fq: u8, z: u8, lgw: u8, l: u8, t: u16) -> Params {
    let layers = if h[1] == 0 { 1 } else { 2 };
    Params {
        layers,
        tree_heights: h,
        tree_quat: q,
        fors_trees: k,
        fors_height: a,
        fors_quat: fq,
        zero_bits: z,
        wots_bits: lgw,
        wots_chains: l,
        wots_steps: t,
    }
}

pub const B24_A: Params = set([21, 0], [0, 0], 6, 21, 2, 24, 2, 64, 51);
pub const B28_A: Params = set([16, 17], [0, 0], 5, 20, 1, 24, 3, 43, 76);

const _: () = assert!(B24_A.is_valid() && B24_A.signature_len() == 3688 && B24_A.hash_calls() == 189);
const _: () = assert!(B28_A.is_valid() && B28_A.signature_len() == 3692 && B28_A.hash_calls() == 284);

pub const TOY_A: Params = set([3, 4], [1, 2], 3, 3, 1, 4, 2, 64, 96);
pub const TOY_B: Params = set([4, 2], [0, 0], 4, 1, 0, 0, 3, 43, 150);
pub const TOY_C: Params = set([6, 0], [3, 0], 5, 4, 1, 3, 4, 32, 240);
pub const TOY_D: Params = set([5, 0], [0, 0], 2, 5, 2, 0, 2, 64, 96);

const _: () = assert!(TOY_A.is_valid() && TOY_B.is_valid() && TOY_C.is_valid() && TOY_D.is_valid());

pub const TOYS: [(&str, &Params); 4] = [("TOY_A", &TOY_A), ("TOY_B", &TOY_B), ("TOY_C", &TOY_C), ("TOY_D", &TOY_D)];

/// Full sets, in the order of the program's set byte.
pub const ALL: [(&str, &Params); 2] = [("B24_A", &B24_A), ("B28_A", &B28_A)];
