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

pub const B32_D1: Params = set([25, 0], [0, 0], 7, 22, 0, 24, 3, 43, 76);
pub const B32_A: Params = set([16, 21], [0, 1], 5, 20, 0, 24, 3, 43, 84);
pub const B32_F: Params = set([11, 24], [0, 10], 8, 14, 0, 20, 4, 32, 136);
pub const B32_G: Params = set([12, 25], [0, 3], 7, 15, 0, 20, 3, 43, 94);
pub const B40_A: Params = set([16, 24], [0, 10], 5, 22, 0, 24, 4, 32, 114);

const _: () = assert!(B32_D1.is_valid() && B32_D1.signature_len() == 3688 && B32_D1.hash_calls() == 258);
const _: () = assert!(B32_A.is_valid() && B32_A.signature_len() == 3692 && B32_A.hash_calls() == 308);
const _: () = assert!(B32_F.is_valid() && B32_F.signature_len() == 3692 && B32_F.hash_calls() == 413);
const _: () = assert!(B32_G.is_valid() && B32_G.signature_len() == 3836 && B32_G.hash_calls() == 331);
const _: () = assert!(B40_A.is_valid() && B40_A.signature_len() == 3692 && B40_A.hash_calls() == 372);

pub const B36_F: Params = set([12, 26], [0, 8], 7, 16, 0, 20, 4, 32, 128);
pub const B38_F: Params = set([12, 28], [0, 6], 7, 16, 0, 20, 4, 32, 128);
pub const B40_F: Params = set([12, 27], [0, 0], 7, 17, 0, 23, 4, 32, 128);
pub const B40_G: Params = set([12, 27], [0, 0], 7, 17, 0, 23, 4, 32, 136);
pub const B40_K: Params = set([12, 28], [0, 5], 6, 19, 0, 22, 4, 32, 128);
pub const B36_S: Params = set([12, 25], [0, 0], 8, 15, 0, 17, 4, 32, 136);
pub const B38_S: Params = set([12, 28], [0, 5], 8, 14, 0, 21, 4, 32, 136);

const _: () = assert!(B36_F.is_valid() && B36_F.signature_len() == 3692 && B36_F.hash_calls() == 402);
const _: () = assert!(B38_F.is_valid() && B38_F.signature_len() == 3692 && B38_F.hash_calls() == 406);
const _: () = assert!(B40_F.is_valid() && B40_F.signature_len() == 3692 && B40_F.hash_calls() == 418);
const _: () = assert!(B40_G.is_valid() && B40_G.signature_len() == 3692 && B40_G.hash_calls() == 434);
const _: () = assert!(B40_K.is_valid() && B40_K.signature_len() == 3692 && B40_K.hash_calls() == 409);
const _: () = assert!(B36_S.is_valid() && B36_S.signature_len() == 3692 && B36_S.hash_calls() == 433);
const _: () = assert!(B38_S.is_valid() && B38_S.signature_len() == 3692 && B38_S.hash_calls() == 423);

pub const TOY_A: Params = set([3, 4], [1, 2], 3, 3, 1, 4, 2, 64, 96);
pub const TOY_B: Params = set([4, 2], [0, 0], 4, 1, 0, 0, 3, 43, 150);
pub const TOY_C: Params = set([6, 0], [3, 0], 5, 4, 1, 3, 4, 32, 240);
pub const TOY_D: Params = set([5, 0], [0, 0], 2, 5, 2, 0, 2, 64, 96);

const _: () = assert!(TOY_A.is_valid() && TOY_B.is_valid() && TOY_C.is_valid() && TOY_D.is_valid());

pub const TOYS: [(&str, &Params); 4] = [("TOY_A", &TOY_A), ("TOY_B", &TOY_B), ("TOY_C", &TOY_C), ("TOY_D", &TOY_D)];

/// Full sets, in the order of the program's set byte.
pub const ALL: [(&str, &Params); 14] = [
    ("B24_A", &B24_A),
    ("B28_A", &B28_A),
    ("B32_D1", &B32_D1),
    ("B32_A", &B32_A),
    ("B32_F", &B32_F),
    ("B32_G", &B32_G),
    ("B40_A", &B40_A),
    ("B36_F", &B36_F),
    ("B38_F", &B38_F),
    ("B40_F", &B40_F),
    ("B40_G", &B40_G),
    ("B40_K", &B40_K),
    ("B36_S", &B36_S),
    ("B38_S", &B38_S),
];
