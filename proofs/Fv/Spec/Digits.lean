import Fv.Spec.Params

/-! # WOTS+C digit decoding

`digits p c` decodes a WOTS+C digest into `l` digits below `w`, or rejects it. The rest of the
specification and the proofs use the decoding only through the properties proved in
`Fv.Theorems.Digits` (`digits_length`, `digits_lt`, `digits_sum`, `digits_determined`); another
injective constant-sum decoding replaces this module and those proofs only.

Here (SPEC "Verification", step 3): the first `l·lgw` bits split into `l` digits of `lgw` bits, and
the digest is accepted when `Σ (w − 1 − c_i) = T`. -/

namespace Fv

/-- The `l` digits of `lgw` bits at the start of `c`. -/
def rawDigits (p : Params) (c : Bytes) : List Nat :=
  (List.range p.l).map fun i => bitsAt c (i * p.lgw) p.lgw

/-- Chain steps the verifier walks for the digits `cs`: `Σ (w − 1 − c_i)`. -/
def steps (p : Params) (cs : List Nat) : Nat := (cs.map fun c => p.w - 1 - c).sum

/-- The WOTS+C decoding: the digits when their step count is `T`, nothing otherwise. -/
def digits (p : Params) (c : Bytes) : Option (List Nat) :=
  let cs := rawDigits p c
  if steps p cs = p.T then some cs else none

end Fv
