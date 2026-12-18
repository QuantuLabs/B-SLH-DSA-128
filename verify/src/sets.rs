//! Candidate parameter sets and the table indexed by the program's set byte.
use crate::{Params, FV_128_4K, FV_128_8K};

macro_rules! set {
    ($name:ident, $h:expr, $k:expr, $a:expr, $z:expr, $w:expr, $l:expr, $s:expr, $len:expr, $calls:expr) => {
        pub const $name: Params = Params {
            tree_heights: &$h,
            tree_bits: 1,
            fors_trees: $k,
            fors_height: $a,
            fors_bits: 1,
            zero_bits: $z,
            wots_bits: $w,
            wots_chains: $l,
            wots_steps: $s,
        };
        const _: () = assert!($name.is_valid() && $name.signature_len() == $len && $name.hash_calls() == $calls);
    };
}

set!(Q28_B, [16, 17], 5, 20, 24, 3, 43, 76, 3608, 296);
set!(Q28_C, [15, 16], 5, 21, 22, 3, 43, 84, 3656, 315);
set!(Q24_A, [14, 16], 6, 17, 22, 3, 43, 76, 3608, 296);
set!(Q24_B, [21], 7, 19, 20, 2, 64, 51, 3620, 216);
set!(Q24_C, [21], 6, 21, 24, 2, 64, 51, 3492, 208);

pub const ALL: [(&str, &Params); 7] = [
    ("FV_128_4K", &FV_128_4K),
    ("FV_128_8K", &FV_128_8K),
    ("Q28_B", &Q28_B),
    ("Q28_C", &Q28_C),
    ("Q24_A", &Q24_A),
    ("Q24_B", &Q24_B),
    ("Q24_C", &Q24_C),
];
