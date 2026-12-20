#![allow(dead_code)]
use b_slh_dsa_128::Params;
use b_slh_dsa_128_sign::Signer;

pub use b_slh_dsa_128::sets::{ALL as FULL, TOYS};

/// JSON line of the fixed-seed deterministic test vector of `p` (`rand = PK.seed`).
pub fn vector_line(name: &str, p: &Params) -> String {
    let s = Signer::new(p, [1; 16], [2; 16], [3; 16]);
    let ctx = b"fv-test";
    let msg: Vec<u8> = (0u8..32).collect();
    let sig = s.sign(ctx, &msg, Some([3; 16])).unwrap();
    let d = p.layers as usize;
    format!(
        "{{\"set\":\"{name}\",\"tree_heights\":{:?},\"tree_quat\":{:?},\"fors_trees\":{},\"fors_height\":{},\"fors_quat\":{},\"zero_bits\":{},\"wots_bits\":{},\"wots_chains\":{},\"wots_steps\":{},\"pk\":\"{}\",\"ctx\":\"{}\",\"msg\":\"{}\",\"sig\":\"{}\",\"hash_calls\":{}}}",
        &p.tree_heights[..d], &p.tree_quat[..d], p.fors_trees, p.fors_height, p.fors_quat, p.zero_bits, p.wots_bits, p.wots_chains, p.wots_steps,
        hex::encode(s.public_key()), hex::encode(ctx), hex::encode(&msg), hex::encode(&sig), p.hash_calls()
    )
}
