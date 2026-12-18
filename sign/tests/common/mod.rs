#![allow(dead_code)]
use slh_dsa_fv::{Params, FV_128_4K, FV_128_8K};
use slh_dsa_fv_sign::Signer;

pub const TOY_A: Params = toy(&[3, 3], 1, 3, 4, 1, 4, 4, 32, 240);
pub const TOY_B: Params = toy(&[4, 2], 2, 2, 6, 2, 3, 2, 64, 96);
pub const TOY_C: Params = toy(&[6], 3, 3, 6, 3, 0, 3, 43, 150);
pub const TOY_D: Params = toy(&[2, 2, 2], 1, 4, 4, 4, 5, 1, 128, 64);

pub const TOYS: [(&str, &Params); 4] = [("TOY_A", &TOY_A), ("TOY_B", &TOY_B), ("TOY_C", &TOY_C), ("TOY_D", &TOY_D)];
pub const FULL: [(&str, &Params); 2] = [("FV_128_4K", &FV_128_4K), ("FV_128_8K", &FV_128_8K)];

#[allow(clippy::too_many_arguments)]
const fn toy(tree_heights: &'static [u8], tree_bits: u8, fors_trees: u8, fors_height: u8, fors_bits: u8, zero_bits: u8, wots_bits: u8, wots_chains: u8, wots_steps: u16) -> Params {
    Params { tree_heights, tree_bits, fors_trees, fors_height, fors_bits, zero_bits, wots_bits, wots_chains, wots_steps }
}

/// JSON line of the fixed-seed deterministic test vector of `p`.
pub fn vector_line(name: &str, p: &'static Params) -> String {
    let s = Signer::new(p, [1; 16], [2; 16], [3; 16]);
    let ctx = b"fv-test";
    let msg: Vec<u8> = (0u8..32).collect();
    let sig = s.sign(ctx, &msg, None);
    format!(
        "{{\"set\":\"{name}\",\"tree_heights\":{:?},\"tree_bits\":{},\"fors_trees\":{},\"fors_height\":{},\"fors_bits\":{},\"zero_bits\":{},\"wots_bits\":{},\"wots_chains\":{},\"wots_steps\":{},\"pk\":\"{}\",\"ctx\":\"{}\",\"msg\":\"{}\",\"sig\":\"{}\"}}",
        p.tree_heights, p.tree_bits, p.fors_trees, p.fors_height, p.fors_bits, p.zero_bits, p.wots_bits, p.wots_chains, p.wots_steps,
        hex::encode(s.public_key()), hex::encode(ctx), hex::encode(&msg), hex::encode(&sig)
    )
}
