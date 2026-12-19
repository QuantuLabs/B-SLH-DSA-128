//! Builds the PQClean lanes of `src/bin/speed.rs` when `PQCLEAN` names a PQClean tree (`common/`, `crypto_sign/`).
use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo::rustc-check-cfg=cfg(pqclean)");
    println!("cargo:rerun-if-env-changed=PQCLEAN");
    let Some(root) = env::var("PQCLEAN").ok().filter(|r| !r.is_empty()) else { return };
    let root = PathBuf::from(root);
    let common = root.join("common");
    let arm = env::var("CARGO_CFG_TARGET_ARCH").unwrap() == "aarch64";
    let imp = if arm { "aarch64" } else { "clean" };
    let build = |name: &str, files: Vec<PathBuf>, dirs: &[PathBuf]| {
        let mut b = cc::Build::new();
        b.opt_level(3).warnings(false).include(&common);
        for d in dirs {
            b.include(d);
        }
        b.files(files).compile(name);
    };
    let sources = |d: &PathBuf| -> Vec<PathBuf> {
        let mut v: Vec<PathBuf> = fs::read_dir(d).unwrap().map(|e| e.unwrap().path()).collect();
        v.retain(|p| matches!(p.extension().and_then(|x| x.to_str()), Some("c" | "S")));
        v
    };
    build("pqclean_common", ["fips202.c", "sha2.c", "randombytes.c"].map(|f| common.join(f)).to_vec(), &[]);
    let falcon = root.join("crypto_sign/falcon-padded-512").join(imp);
    build("pqclean_falcon", sources(&falcon), &[falcon]);
    let mldsa = root.join("crypto_sign/ml-dsa-44").join(imp);
    let mut files = sources(&mldsa);
    if arm {
        files.extend(sources(&common.join("keccak2x")));
    }
    build("pqclean_mldsa", files, &[mldsa]);
    let sphincs = root.join("crypto_sign/sphincs-sha2-128s-simple/clean");
    build("pqclean_sphincs", sources(&sphincs), &[sphincs]);
    println!("cargo:rustc-cfg=pqclean");
}
