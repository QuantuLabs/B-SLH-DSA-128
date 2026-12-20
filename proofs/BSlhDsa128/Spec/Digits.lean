import BSlhDsa128.Spec.Params

/-! # WOTS+C digit decoding

`digits p c` decodes a WOTS+C digest into `l` digits below `w`, or rejects it. `BSlhDsa128.Theorems.Wots` proves
`digits_length`, `digits_lt`, `digits_steps` and `digits_determined`. Extraction also uses the fact that
equal raw digits on 32-byte digests imply equal first 128 bits for valid parameters.

Here (SPEC "Verification", step 3): the first `l·lgw` bits split into `l` digits of `lgw` bits, and
the digest is accepted when `Σ (w − 1 − c_i) = T`. -/

namespace BSlhDsa128

/-- The `l` digits of `lgw` bits at the start of `c`. -/
def rawDigits (p : Params) (c : Bytes) : List Nat :=
  (List.range p.l).map fun i => bitsAt c (i * p.lgw) p.lgw

/-- Chain steps the verifier walks for the digits `cs`: `Σ (w − 1 − c_i)`. -/
def steps (p : Params) (cs : List Nat) : Nat := (cs.map fun c => p.w - 1 - c).sum

/-- The remaining chain lengths must sum to `T`, so the digits sum to `l·(w − 1) − T`. -/
def digits (p : Params) (c : Bytes) : Option (List Nat) :=
  let cs := rawDigits p c
  if steps p cs = p.T then some cs else none

end BSlhDsa128
