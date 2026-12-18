//! SHA-256 of four messages of equal length at once, on the ARM SHA-2 extension when the CPU has it.

use sha2::digest::generic_array::GenericArray;

pub const IV: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// A SHA-256 state after the bytes absorbed so far, the last partial block kept.
#[derive(Clone, Copy)]
pub struct State {
    h: [u32; 8],
    buf: [u8; 64],
    len: usize,
    total: u64,
}

impl State {
    pub fn new() -> Self {
        State { h: IV, buf: [0; 64], len: 0, total: 0 }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            let take = (64 - self.len).min(data.len());
            self.buf[self.len..self.len + take].copy_from_slice(&data[..take]);
            self.len += take;
            self.total += take as u64;
            data = &data[take..];
            if self.len == 64 {
                sha2::compress256(&mut self.h, &[GenericArray::clone_from_slice(&self.buf)]);
                self.len = 0;
            }
        }
    }

    /// SHA-256 of the absorbed bytes followed by `ends[i]`, for each `i`; the ends have equal lengths.
    pub fn finish4(&self, ends: [&[u8]; 4]) -> [[u8; 32]; 4] {
        let n = ends[0].len();
        let mut h = [self.h; 4];
        let mut b = [self.buf; 4];
        let (mut len, mut off) = (self.len, 0);
        while off < n {
            let take = (64 - len).min(n - off);
            for (bi, e) in b.iter_mut().zip(ends) {
                bi[len..len + take].copy_from_slice(&e[off..off + take]);
            }
            len += take;
            off += take;
            if len == 64 {
                compress4(&mut h, &b);
                len = 0;
            }
        }
        for bi in &mut b {
            bi[len] = 0x80;
            bi[len + 1..].fill(0);
        }
        if len >= 56 {
            compress4(&mut h, &b);
            b = [[0; 64]; 4];
        }
        let bits = ((self.total + n as u64) * 8).to_be_bytes();
        for bi in &mut b {
            bi[56..].copy_from_slice(&bits);
        }
        compress4(&mut h, &b);
        h.map(digest)
    }

    /// The search over a 4-byte counter appended to the absorbed bytes.
    pub fn search(&self) -> Search {
        let mut b = [0u8; 128];
        b[..self.len].copy_from_slice(&self.buf[..self.len]);
        b[self.len + 4] = 0x80;
        let two = self.len + 4 + 9 > 64;
        let end = if two { 128 } else { 64 };
        b[end - 8..end].copy_from_slice(&((self.total + 4) * 8).to_be_bytes());
        Search { h: self.h, b, at: self.len, two }
    }
}

/// The last block or two of a message ending with a 4-byte counter, counter left out.
pub struct Search {
    h: [u32; 8],
    b: [u8; 128],
    at: usize,
    two: bool,
}

impl Search {
    /// The digests with the counters `c .. c + 4`.
    pub fn hash4(&self, c: u32) -> [[u8; 32]; 4] {
        let mut b = [self.b; 4];
        for (i, bi) in b.iter_mut().enumerate() {
            bi[self.at..self.at + 4].copy_from_slice(&(c + i as u32).to_be_bytes());
        }
        let mut h = [self.h; 4];
        compress4(&mut h, &b.map(|bi| bi[..64].try_into().unwrap()));
        if self.two {
            compress4(&mut h, &b.map(|bi| bi[64..].try_into().unwrap()));
        }
        h.map(digest)
    }
}

/// SHA-256 of four messages of `L ≤ 119` bytes.
pub fn hash4<const L: usize>(m: &[[u8; L]; 4]) -> [[u8; 32]; 4] {
    let two = L + 9 > 64;
    let end = if two { 128 } else { 64 };
    let b = m.map(|mi| {
        let mut bi = [0u8; 128];
        bi[..L].copy_from_slice(&mi);
        bi[L] = 0x80;
        bi[end - 8..end].copy_from_slice(&(8 * L as u64).to_be_bytes());
        bi
    });
    let mut h = [IV; 4];
    compress4(&mut h, &b.map(|bi| bi[..64].try_into().unwrap()));
    if two {
        compress4(&mut h, &b.map(|bi| bi[64..].try_into().unwrap()));
    }
    h.map(digest)
}

/// The padded block of a 44-byte message `PK.seed′ ∥ ADRS ∥ value`; the value is at bytes 28..44.
pub fn block44(prefix: &[u8; 28], value: &[u8; 16]) -> [u8; 64] {
    let mut b = [0u8; 64];
    b[..28].copy_from_slice(prefix);
    b[28..44].copy_from_slice(value);
    b[44] = 0x80;
    b[62] = 0x01;
    b[63] = 0x60;
    b
}

/// `Trunc16(SHA-256)` of four padded one-block messages.
pub fn trunc4(b: &[[u8; 64]; 4]) -> [[u8; 16]; 4] {
    let mut h = [IV; 4];
    compress4(&mut h, b);
    h.map(|s| {
        let mut out = [0u8; 16];
        for (o, w) in out.as_chunks_mut::<4>().0.iter_mut().zip(s) {
            *o = w.to_be_bytes();
        }
        out
    })
}

fn digest(s: [u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (o, w) in out.as_chunks_mut::<4>().0.iter_mut().zip(s) {
        *o = w.to_be_bytes();
    }
    out
}

/// One compression of each state with its block.
#[inline]
fn compress4(h: &mut [[u32; 8]; 4], b: &[[u8; 64]; 4]) {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("sha2") {
        // SAFETY: the CPU has the SHA-2 extension that `arm::compress4` is compiled for.
        unsafe { arm::compress4(h, b) };
        return;
    }
    for (hi, bi) in h.iter_mut().zip(b) {
        sha2::compress256(hi, &[GenericArray::clone_from_slice(bi)]);
    }
}

#[cfg(target_arch = "aarch64")]
mod arm {
    use std::arch::aarch64::*;

    static K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
        0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
        0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
        0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    /// The four compressions interleaved four rounds at a time, so that the SHA-2 units work on one while
    /// another waits; every round group written out to keep the message words in registers.
    #[target_feature(enable = "sha2")]
    pub unsafe fn compress4(h: &mut [[u32; 8]; 4], b: &[[u8; 64]; 4]) {
        let mut abcd = [vdupq_n_u32(0); 4];
        let mut efgh = [vdupq_n_u32(0); 4];
        let mut w = [[vdupq_n_u32(0); 4]; 4];
        for i in 0..4 {
            abcd[i] = vld1q_u32(h[i].as_ptr());
            efgh[i] = vld1q_u32(h[i].as_ptr().add(4));
            for (j, wj) in w.iter_mut().enumerate() {
                wj[i] = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(b[i].as_ptr().add(16 * j))));
            }
        }
        let [mut w0, mut w1, mut w2, mut w3] = w;
        let (abcd0, efgh0) = (abcd, efgh);
        macro_rules! group {
            ($r:expr, $x:ident) => {
                let k = vld1q_u32(K.as_ptr().add(4 * $r));
                for i in 0..4 {
                    let t = vaddq_u32($x[i], k);
                    let prev = abcd[i];
                    abcd[i] = vsha256hq_u32(prev, efgh[i], t);
                    efgh[i] = vsha256h2q_u32(efgh[i], prev, t);
                }
            };
            ($r:expr, $x:ident, $y:ident, $z:ident, $v:ident) => {
                group!($r, $x);
                for i in 0..4 {
                    $x[i] = vsha256su1q_u32(vsha256su0q_u32($x[i], $y[i]), $z[i], $v[i]);
                }
            };
        }
        group!(0, w0, w1, w2, w3);
        group!(1, w1, w2, w3, w0);
        group!(2, w2, w3, w0, w1);
        group!(3, w3, w0, w1, w2);
        group!(4, w0, w1, w2, w3);
        group!(5, w1, w2, w3, w0);
        group!(6, w2, w3, w0, w1);
        group!(7, w3, w0, w1, w2);
        group!(8, w0, w1, w2, w3);
        group!(9, w1, w2, w3, w0);
        group!(10, w2, w3, w0, w1);
        group!(11, w3, w0, w1, w2);
        group!(12, w0);
        group!(13, w1);
        group!(14, w2);
        group!(15, w3);
        for i in 0..4 {
            vst1q_u32(h[i].as_mut_ptr(), vaddq_u32(abcd[i], abcd0[i]));
            vst1q_u32(h[i].as_mut_ptr().add(4), vaddq_u32(efgh[i], efgh0[i]));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    fn sha(parts: &[&[u8]]) -> [u8; 32] {
        let mut s = Sha256::new();
        for p in parts {
            s.update(p);
        }
        s.finalize().into()
    }

    #[test]
    fn four_lanes_match_sha256() {
        for (pre, n) in [(0, 0), (16, 28), (28, 16), (60, 4), (94, 4), (0, 55), (0, 56), (5, 200), (16, 524)] {
            let mut s = State::new();
            s.update(&vec![7u8; pre]);
            let ends: Vec<Vec<u8>> = (0..4u8).map(|i| (0..n).map(|j| (j as u8) ^ i).collect()).collect();
            let got = s.finish4([&ends[0], &ends[1], &ends[2], &ends[3]]);
            for (e, g) in ends.iter().zip(got) {
                assert_eq!(g, sha(&[&vec![7u8; pre], e]), "prefix {pre}, end {n}");
            }
        }
        for pre in [0, 28, 59, 60, 61, 63, 94, 349] {
            let mut s = State::new();
            s.update(&vec![3u8; pre]);
            for (i, g) in s.search().hash4(0xfffffff0).into_iter().enumerate() {
                assert_eq!(g, sha(&[&vec![3u8; pre], &(0xfffffff0u32 + i as u32).to_be_bytes()]), "search after {pre}");
            }
        }
        let m: [[u8; 92]; 4] = core::array::from_fn(|i| core::array::from_fn(|j| (i * 92 + j) as u8));
        for (mi, g) in m.iter().zip(hash4(&m)) {
            assert_eq!(g, sha(&[mi]));
        }
        let m: [[u8; 60]; 4] = core::array::from_fn(|i| core::array::from_fn(|j| (i + j) as u8));
        for (mi, g) in m.iter().zip(hash4(&m)) {
            assert_eq!(g, sha(&[mi]));
        }
        let (p, v) = ([9u8; 28], [4u8; 16]);
        assert_eq!(trunc4(&[block44(&p, &v); 4])[2], sha(&[&p, &v])[..16]);
    }
}
