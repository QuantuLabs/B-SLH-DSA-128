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

const _: () = assert!(B32_D1.is_valid() && B32_D1.signature_len() == 3688 && B32_D1.hash_calls() == 258);
const _: () = assert!(B32_A.is_valid() && B32_A.signature_len() == 3692 && B32_A.hash_calls() == 308);
const _: () = assert!(B32_F.is_valid() && B32_F.signature_len() == 3692 && B32_F.hash_calls() == 413);

pub const B34_37A: Params = set([12, 23], [0, 2], 8, 15, 0, 18, 4, 32, 128);
pub const B34_37B: Params = set([12, 23], [0, 2], 8, 15, 0, 18, 4, 32, 136);
pub const B34_37C: Params = set([13, 22], [0, 2], 8, 15, 0, 18, 4, 32, 136);
pub const B34_35: Params = set([14, 22], [0, 3], 6, 18, 0, 22, 4, 32, 132);
pub const B34_33: Params = set([13, 23], [0, 2], 6, 18, 0, 22, 5, 26, 208);
pub const B32_37: Params = set([12, 21], [0, 4], 8, 15, 0, 18, 4, 32, 128);
pub const B32_35: Params = set([12, 22], [0, 0], 7, 16, 0, 20, 4, 32, 128);
pub const B32_33: Params = set([12, 22], [0, 4], 6, 18, 0, 22, 5, 26, 201);
pub const B34_37D: Params = set([13, 23], [0, 9], 8, 14, 0, 21, 4, 32, 125);
pub const B34_37E: Params = set([13, 23], [4, 11], 6, 18, 0, 22, 4, 32, 121);
pub const B34_35B: Params = set([13, 24], [0, 2], 6, 18, 0, 20, 4, 32, 132);
pub const B34_32: Params = set([12, 23], [0, 0], 7, 16, 0, 23, 6, 22, 333);
pub const B32_31: Params = set([13, 21], [0, 0], 6, 18, 0, 22, 6, 22, 346);

const _: () = assert!(B34_37A.is_valid() && B34_37A.signature_len() == 3692 && B34_37A.hash_calls() == 413);
const _: () = assert!(B34_37B.is_valid() && B34_37B.signature_len() == 3692 && B34_37B.hash_calls() == 429);
const _: () = assert!(B34_37C.is_valid() && B34_37C.signature_len() == 3692 && B34_37C.hash_calls() == 429);
const _: () = assert!(B34_35.is_valid() && B34_35.signature_len() == 3500 && B34_35.hash_calls() == 409);
const _: () = assert!(B34_33.is_valid() && B34_33.signature_len() == 3292 && B34_33.hash_calls() == 562);
const _: () = assert!(B32_37.is_valid() && B32_37.signature_len() == 3692 && B32_37.hash_calls() == 409);
const _: () = assert!(B32_35.is_valid() && B32_35.signature_len() == 3500 && B32_35.hash_calls() == 406);
const _: () = assert!(B32_33.is_valid() && B32_33.signature_len() == 3292 && B32_33.hash_calls() == 544);
const _: () = assert!(B34_37D.is_valid() && B34_37D.signature_len() == 3692 && B34_37D.hash_calls() == 393);
const _: () = assert!(B34_37E.is_valid() && B34_37E.signature_len() == 3692 && B34_37E.hash_calls() == 375);
const _: () = assert!(B34_35B.is_valid() && B34_35B.signature_len() == 3500 && B34_35B.hash_calls() == 411);
const _: () = assert!(B34_32.is_valid() && B34_32.signature_len() == 3196 && B34_32.hash_calls() == 817);
const _: () = assert!(B32_31.is_valid() && B32_31.signature_len() == 3100 && B32_31.hash_calls() == 838);

pub const TOY_A: Params = set([3, 4], [1, 2], 3, 3, 1, 4, 2, 64, 96);
pub const TOY_B: Params = set([4, 2], [0, 0], 4, 1, 0, 0, 3, 43, 150);
pub const TOY_C: Params = set([6, 0], [3, 0], 5, 4, 1, 3, 4, 32, 240);
pub const TOY_D: Params = set([5, 0], [0, 0], 2, 5, 2, 0, 2, 64, 96);

const _: () = assert!(TOY_A.is_valid() && TOY_B.is_valid() && TOY_C.is_valid() && TOY_D.is_valid());

pub const TOYS: [(&str, &Params); 4] = [("TOY_A", &TOY_A), ("TOY_B", &TOY_B), ("TOY_C", &TOY_C), ("TOY_D", &TOY_D)];

/// Full sets, in the order of the program's set byte.
pub const ALL: [(&str, &Params); 18] = [
    ("B24_A", &B24_A),
    ("B28_A", &B28_A),
    ("B32_D1", &B32_D1),
    ("B32_A", &B32_A),
    ("B32_F", &B32_F),
    ("B34_37A", &B34_37A),
    ("B34_37B", &B34_37B),
    ("B34_37C", &B34_37C),
    ("B34_35", &B34_35),
    ("B34_33", &B34_33),
    ("B32_37", &B32_37),
    ("B32_35", &B32_35),
    ("B32_33", &B32_33),
    ("B34_37D", &B34_37D),
    ("B34_37E", &B34_37E),
    ("B34_35B", &B34_35B),
    ("B34_32", &B34_32),
    ("B32_31", &B32_31),
];
