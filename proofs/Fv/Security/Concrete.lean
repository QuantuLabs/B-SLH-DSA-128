import Fv.Security.Rom
import Fv.Spec.Sets

/-! # Concrete kernel-checked security bounds for all 18 production parameter sets

Proves by kernel evaluation (`decide` on exact `Nat` Touchard/Stirling numerators) that for every
production parameter set in `Fv/Spec/Sets.lean` (`verify/src/sets.rs`) at its signature cap:

- `B24_A`  (`q ≤ 2^24`, `hashCalls = 189`): `epsBin q ≤ epsTouchard (2^24) ≤ 2^(−129) < 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 379) / 2^128`;
- `B28_A`  (`q ≤ 2^28`, `hashCalls = 284`): `epsBin q ≤ epsTouchard (2^28) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 569) / 2^128`;
- `B32_D1` (`q ≤ 2^32`, `hashCalls = 258`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 517) / 2^128`;
- `B32_A`  (`q ≤ 2^32`, `hashCalls = 308`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 617) / 2^128`;
- `B32_F`  (`q ≤ 2^32`, `hashCalls = 413`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−129) < 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 827) / 2^128`;
- `B34_37A` (`q ≤ 2^34`, `hashCalls = 413`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−129) < 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 827) / 2^128`;
- `B34_37B` (`q ≤ 2^34`, `hashCalls = 429`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−129) < 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 859) / 2^128`;
- `B34_37C` (`q ≤ 2^34`, `hashCalls = 429`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−129) < 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 859) / 2^128`;
- `B34_35`  (`q ≤ 2^34`, `hashCalls = 409`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 819) / 2^128`;
- `B34_33`  (`q ≤ 2^34`, `hashCalls = 562`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 1125) / 2^128`;
- `B32_37`  (`q ≤ 2^32`, `hashCalls = 409`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−129) < 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 819) / 2^128`;
- `B32_35`  (`q ≤ 2^32`, `hashCalls = 406`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 813) / 2^128`;
- `B32_33`  (`q ≤ 2^32`, `hashCalls = 544`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 1089) / 2^128`;
- `B34_37D` (`q ≤ 2^34`, `hashCalls = 393`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 787) / 2^128`;
- `B34_37E` (`q ≤ 2^34`, `hashCalls = 375`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 751) / 2^128`;
- `B34_35B` (`q ≤ 2^34`, `hashCalls = 411`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 823) / 2^128`;
- `B34_32`  (`q ≤ 2^34`, `hashCalls = 817`): `epsBin q ≤ epsTouchard (2^34) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 1635) / 2^128`;
- `B32_31`  (`q ≤ 2^32`, `hashCalls = 838`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 1677) / 2^128`. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Generic cap-to-SUF-CMA bridge -/

/-- Exact `Nat` criterion certifying `epsTouchard q h a k z ≤ 1 / 2^bits`. -/
theorem epsTouchard_le_inv_two_pow {q h a k z bits : Nat}
    (hdec : touchardNum q (2 ^ h) k * 2 ^ bits ≤ 2 ^ (k * h + k * a + z)) :
    epsTouchard q h a k z ≤ ofFrac 1 (2 ^ bits) (Nat.two_pow_pos bits) := by
  unfold epsTouchard
  rw [NNQ.le_iff, Nat.one_mul]
  exact hdec

/-- Rescaled Touchard numerator for `q = 2^c`, `M = 2^h` with `2^(k · min c h)` factored out. -/
def scaledTouchard (c h k : Nat) : Nat :=
  natSum (k + 1) fun j => stirling2 k j * 2 ^ (c * j + h * (k - j) - k * min c h)

theorem touchardNum_pow2 (c h k : Nat) :
    touchardNum (2 ^ c) (2 ^ h) k = scaledTouchard c h k * 2 ^ (k * min c h) := by
  unfold touchardNum scaledTouchard
  rw [← natSum_mul_right]
  refine natSum_congr fun j hj => ?_
  have hle : k * min c h ≤ c * j + h * (k - j) := by
    have h1 : min c h ≤ c := Nat.min_le_left c h
    have h2 : min c h ≤ h := Nat.min_le_right c h
    have hsplit : k * min c h = j * min c h + (k - j) * min c h := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : j ≤ k)]
    rw [hsplit]
    exact Nat.add_le_add (by rw [Nat.mul_comm c j]; exact Nat.mul_le_mul_left j h1)
      (by rw [Nat.mul_comm h (k - j)]; exact Nat.mul_le_mul_left (k - j) h2)
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_add_cancel hle]

/-- Power-of-2 cap criterion: factors out `2^(k · min c h + bits)` so every exponent stays tiny
(≤ 50 bits for all production sets) and `decide` checks in milliseconds in the kernel. -/
theorem epsTouchard_pow2_le_inv_two_pow {c h a k z bits : Nat}
    (hge : k * min c h + bits ≤ k * h + k * a + z)
    (hdec : scaledTouchard c h k ≤ 2 ^ (k * h + k * a + z - k * min c h - bits)) :
    epsTouchard (2 ^ c) h a k z ≤ ofFrac 1 (2 ^ bits) (Nat.two_pow_pos bits) := by
  apply epsTouchard_le_inv_two_pow
  rw [touchardNum_pow2 c h k, Nat.mul_assoc, ← Nat.pow_add]
  have hrhs : 2 ^ (k * h + k * a + z) =
      2 ^ (k * h + k * a + z - k * min c h - bits) * 2 ^ (k * min c h + bits) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hrhs]
  exact Nat.mul_le_mul_right _ hdec

/-- Monotonicity + Touchard bridge: certifying `epsTouchard cap ≤ 1 / 2^bits` certifies
`epsBin q ≤ 1 / 2^bits` for every `q ≤ cap`. -/
theorem epsBin_le_inv_two_pow_of_cap {q cap h a k z bits : Nat} (hq : q ≤ cap)
    (hcap : epsTouchard cap h a k z ≤ ofFrac 1 (2 ^ bits) (Nat.two_pow_pos bits)) :
    epsBin q h a k z ≤ ofFrac 1 (2 ^ bits) (Nat.two_pow_pos bits) :=
  le_trans (fors_binomial_le_touchard q h a k z) (le_trans (epsTouchard_mono hq) hcap)

private theorem inv_two_pow_129_le_128 :
    ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  rw [NNQ.le_iff]
  decide

/-- Combining `rom_suf_cma_security_touchard` with a `2^(−128)` cap bound on `epsTouchard` yields
`prob (sufCmaGame ...) ≤ (4·Q + 2·p.hashCalls + 1) / 2^128` for every `q ≤ cap`. -/
theorem rom_suf_cma_of_cap {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {cap Q q : Nat} (hq : q ≤ cap)
    (hcap : epsTouchard cap p.h p.a p.k p.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 2 * p.hashCalls + 1) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have h1 := rom_suf_cma_security_touchard hv hseed hpub Q q A
  have h2 : epsTouchard q p.h p.a p.k p.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
    le_trans (epsTouchard_mono hq) hcap
  have h3 := add_le_add (le_refl (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128)))
    (mul_le_mul_left (ofNat (Q + 1)) h2)
  refine le_trans (le_trans h1 h3) ?_
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (Q + 1) (2 ^ 128) (Nat.two_pow_pos 128) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) = _
    rw [mul_ofFrac, eq_iff]
    simp
  rw [hmul, add_ofFrac_same]
  have hnum : 3 * Q + 2 * p.hashCalls + (Q + 1) = 4 * Q + 2 * p.hashCalls + 1 := by omega
  rw [hnum]
  exact le_refl _

/-! ## Kernel-checked FORS+C cap bounds for all 18 production parameter sets -/

/-- `B24_A` at cap `2^24`: `epsTouchard ≤ 2^(−129)` (≈ 129.97 bits). -/
theorem B24_A_touchard_cap :
    epsTouchard (2 ^ 24) B24_A.h B24_A.a B24_A.k B24_A.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B24_A`: for all `q ≤ 2^24`, `epsBin q ≤ 2^(−129) < 2^(−128)`. -/
theorem B24_A_fors_cap {q : Nat} (hq : q ≤ 2 ^ 24) :
    epsBin q B24_A.h B24_A.a B24_A.k B24_A.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsBin_le_inv_two_pow_of_cap hq B24_A_touchard_cap

/-- `B28_A` at cap `2^28`: `epsTouchard ≤ 2^(−128)` (≈ 128.42 bits). -/
theorem B28_A_touchard_cap :
    epsTouchard (2 ^ 28) B28_A.h B28_A.a B28_A.k B28_A.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B28_A`: for all `q ≤ 2^28`, `epsBin q ≤ 2^(−128)`. -/
theorem B28_A_fors_cap {q : Nat} (hq : q ≤ 2 ^ 28) :
    epsBin q B28_A.h B28_A.a B28_A.k B28_A.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B28_A_touchard_cap

/-- `B32_D1` at cap `2^32`: `epsTouchard ≤ 2^(−128)` (≈ 128.77 bits). -/
theorem B32_D1_touchard_cap :
    epsTouchard (2 ^ 32) B32_D1.h B32_D1.a B32_D1.k B32_D1.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_D1`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−128)`. -/
theorem B32_D1_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_D1.h B32_D1.a B32_D1.k B32_D1.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B32_D1_touchard_cap

/-- `B32_A` at cap `2^32`: `epsTouchard ≤ 2^(−128)` (≈ 128.42 bits). -/
theorem B32_A_touchard_cap :
    epsTouchard (2 ^ 32) B32_A.h B32_A.a B32_A.k B32_A.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_A`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−128)`. -/
theorem B32_A_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_A.h B32_A.a B32_A.k B32_A.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B32_A_touchard_cap

/-- `B32_F` at cap `2^32`: `epsTouchard ≤ 2^(−129)` (≈ 129.85 bits). -/
theorem B32_F_touchard_cap :
    epsTouchard (2 ^ 32) B32_F.h B32_F.a B32_F.k B32_F.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_F`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−129) < 2^(−128)`. -/
theorem B32_F_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_F.h B32_F.a B32_F.k B32_F.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsBin_le_inv_two_pow_of_cap hq B32_F_touchard_cap

/-- `B34_37A` at cap `2^34`: `epsTouchard ≤ 2^(−129)` (≈ 129.79 bits). -/
theorem B34_37A_touchard_cap :
    epsTouchard (2 ^ 34) B34_37A.h B34_37A.a B34_37A.k B34_37A.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_37A`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−129) < 2^(−128)`. -/
theorem B34_37A_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37A.h B34_37A.a B34_37A.k B34_37A.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsBin_le_inv_two_pow_of_cap hq B34_37A_touchard_cap

/-- `B34_37B` at cap `2^34`: `epsTouchard ≤ 2^(−129)` (≈ 129.79 bits). -/
theorem B34_37B_touchard_cap :
    epsTouchard (2 ^ 34) B34_37B.h B34_37B.a B34_37B.k B34_37B.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_37B`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−129) < 2^(−128)`. -/
theorem B34_37B_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37B.h B34_37B.a B34_37B.k B34_37B.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsBin_le_inv_two_pow_of_cap hq B34_37B_touchard_cap

/-- `B34_37C` at cap `2^34`: `epsTouchard ≤ 2^(−129)` (≈ 129.79 bits). -/
theorem B34_37C_touchard_cap :
    epsTouchard (2 ^ 34) B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_37C`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−129) < 2^(−128)`. -/
theorem B34_37C_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsBin_le_inv_two_pow_of_cap hq B34_37C_touchard_cap

/-- `B34_35` at cap `2^34`: `epsTouchard ≤ 2^(−128)` (≈ 128.05 bits). -/
theorem B34_35_touchard_cap :
    epsTouchard (2 ^ 34) B34_35.h B34_35.a B34_35.k B34_35.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_35`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−128)`. -/
theorem B34_35_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_35.h B34_35.a B34_35.k B34_35.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B34_35_touchard_cap

/-- `B34_33` at cap `2^34`: `epsTouchard ≤ 2^(−128)` (≈ 128.05 bits). -/
theorem B34_33_touchard_cap :
    epsTouchard (2 ^ 34) B34_33.h B34_33.a B34_33.k B34_33.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_33`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−128)`. -/
theorem B34_33_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_33.h B34_33.a B34_33.k B34_33.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B34_33_touchard_cap

/-- `B32_37` at cap `2^32`: `epsTouchard ≤ 2^(−129)` (≈ 129.79 bits). -/
theorem B32_37_touchard_cap :
    epsTouchard (2 ^ 32) B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_37`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−129) < 2^(−128)`. -/
theorem B32_37_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 1 (2 ^ 129) (Nat.two_pow_pos 129) :=
  epsBin_le_inv_two_pow_of_cap hq B32_37_touchard_cap

/-- `B32_35` at cap `2^32`: `epsTouchard ≤ 2^(−128)` (≈ 128.62 bits). -/
theorem B32_35_touchard_cap :
    epsTouchard (2 ^ 32) B32_35.h B32_35.a B32_35.k B32_35.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_35`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−128)`. -/
theorem B32_35_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_35.h B32_35.a B32_35.k B32_35.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B32_35_touchard_cap

/-- `B32_33` at cap `2^32`: `epsTouchard ≤ 2^(−128)` (≈ 128.05 bits). -/
theorem B32_33_touchard_cap :
    epsTouchard (2 ^ 32) B32_33.h B32_33.a B32_33.k B32_33.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_33`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−128)`. -/
theorem B32_33_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_33.h B32_33.a B32_33.k B32_33.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B32_33_touchard_cap

/-- `B34_37D` at cap `2^34`: `epsTouchard ≤ 2^(−128)` (≈ 128.04 bits). -/
theorem B34_37D_touchard_cap :
    epsTouchard (2 ^ 34) B34_37D.h B34_37D.a B34_37D.k B34_37D.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_37D`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−128)`. -/
theorem B34_37D_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37D.h B34_37D.a B34_37D.k B34_37D.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B34_37D_touchard_cap

/-- `B34_37E` at cap `2^34`: `epsTouchard ≤ 2^(−128)` (≈ 128.05 bits). -/
theorem B34_37E_touchard_cap :
    epsTouchard (2 ^ 34) B34_37E.h B34_37E.a B34_37E.k B34_37E.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_37E`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−128)`. -/
theorem B34_37E_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37E.h B34_37E.a B34_37E.k B34_37E.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B34_37E_touchard_cap

/-- `B34_35B` at cap `2^34`: `epsTouchard ≤ 2^(−128)` (≈ 128.32 bits). -/
theorem B34_35B_touchard_cap :
    epsTouchard (2 ^ 34) B34_35B.h B34_35B.a B34_35B.k B34_35B.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_35B`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−128)`. -/
theorem B34_35B_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_35B.h B34_35B.a B34_35B.k B34_35B.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B34_35B_touchard_cap

/-- `B34_32` at cap `2^34`: `epsTouchard ≤ 2^(−128)` (≈ 128.67 bits). -/
theorem B34_32_touchard_cap :
    epsTouchard (2 ^ 34) B34_32.h B34_32.a B34_32.k B34_32.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_32`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−128)`. -/
theorem B34_32_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_32.h B34_32.a B34_32.k B34_32.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B34_32_touchard_cap

/-- `B32_31` at cap `2^32`: `epsTouchard ≤ 2^(−128)` (≈ 128.05 bits). -/
theorem B32_31_touchard_cap :
    epsTouchard (2 ^ 32) B32_31.h B32_31.a B32_31.k B32_31.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_31`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−128)`. -/
theorem B32_31_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_31.h B32_31.a B32_31.k B32_31.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B32_31_touchard_cap

/-- Combined FORS+C cap certificate for all 18 production parameter sets of `verify/src/sets.rs`. -/
theorem all_production_sets_fors_cap :
    (∀ q ≤ 2 ^ 24, epsBin q B24_A.h B24_A.a B24_A.k B24_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 28, epsBin q B28_A.h B28_A.a B28_A.k B28_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_D1.h B32_D1.a B32_D1.k B32_D1.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_A.h B32_A.a B32_A.k B32_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_F.h B32_F.a B32_F.k B32_F.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_37A.h B34_37A.a B34_37A.k B34_37A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_37B.h B34_37B.a B34_37B.k B34_37B.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_35.h B34_35.a B34_35.k B34_35.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_33.h B34_33.a B34_33.k B34_33.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_35.h B32_35.a B32_35.k B32_35.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_33.h B32_33.a B32_33.k B32_33.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_37D.h B34_37D.a B34_37D.k B34_37D.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_37E.h B34_37E.a B34_37E.k B34_37E.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_35B.h B34_35B.a B34_35B.k B34_35B.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 34, epsBin q B34_32.h B34_32.a B34_32.k B34_32.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_31.h B32_31.a B32_31.k B32_31.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) :=
  ⟨fun _ hq => le_trans (B24_A_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => B28_A_fors_cap hq,
   fun _ hq => B32_D1_fors_cap hq,
   fun _ hq => B32_A_fors_cap hq,
   fun _ hq => le_trans (B32_F_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => le_trans (B34_37A_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => le_trans (B34_37B_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => le_trans (B34_37C_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => B34_35_fors_cap hq,
   fun _ hq => B34_33_fors_cap hq,
   fun _ hq => le_trans (B32_37_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => B32_35_fors_cap hq,
   fun _ hq => B32_33_fors_cap hq,
   fun _ hq => B34_37D_fors_cap hq,
   fun _ hq => B34_37E_fors_cap hq,
   fun _ hq => B34_35B_fors_cap hq,
   fun _ hq => B34_32_fors_cap hq,
   fun _ hq => B32_31_fors_cap hq⟩

/-! ## Concrete end-to-end ROM SUF-CMA bounds for all 18 production parameter sets -/

/-- `B24_A` (`q ≤ 2^24`, `hashCalls = 189`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 379) / 2^128`. -/
theorem B24_A_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B24_A Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 24)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B24_A seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 379) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B24_A.Valid := (Params.valid_iff B24_A).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B24_A_touchard_cap inv_two_pow_129_le_128) A
  have hc : B24_A.hashCalls = 189 := by decide
  rw [hc] at h
  exact h

/-- `B28_A` (`q ≤ 2^28`, `hashCalls = 284`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 569) / 2^128`. -/
theorem B28_A_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B28_A Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 28)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B28_A seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 569) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B28_A.Valid := (Params.valid_iff B28_A).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B28_A_touchard_cap A
  have hc : B28_A.hashCalls = 284 := by decide
  rw [hc] at h
  exact h

/-- `B32_D1` (`q ≤ 2^32`, `hashCalls = 258`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 517) / 2^128`. -/
theorem B32_D1_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_D1 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_D1 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 517) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_D1.Valid := (Params.valid_iff B32_D1).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B32_D1_touchard_cap A
  have hc : B32_D1.hashCalls = 258 := by decide
  rw [hc] at h
  exact h

/-- `B32_A` (`q ≤ 2^32`, `hashCalls = 308`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 617) / 2^128`. -/
theorem B32_A_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_A Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_A seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 617) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_A.Valid := (Params.valid_iff B32_A).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B32_A_touchard_cap A
  have hc : B32_A.hashCalls = 308 := by decide
  rw [hc] at h
  exact h

/-- `B32_F` (`q ≤ 2^32`, `hashCalls = 413`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 827) / 2^128`. -/
theorem B32_F_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_F Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_F seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 827) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_F.Valid := (Params.valid_iff B32_F).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B32_F_touchard_cap inv_two_pow_129_le_128) A
  have hc : B32_F.hashCalls = 413 := by decide
  rw [hc] at h
  exact h

/-- `B34_37A` (`q ≤ 2^34`, `hashCalls = 413`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 827) / 2^128`. -/
theorem B34_37A_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37A Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37A seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 827) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_37A.Valid := (Params.valid_iff B34_37A).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B34_37A_touchard_cap inv_two_pow_129_le_128) A
  have hc : B34_37A.hashCalls = 413 := by decide
  rw [hc] at h
  exact h

/-- `B34_37B` (`q ≤ 2^34`, `hashCalls = 429`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 859) / 2^128`. -/
theorem B34_37B_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37B Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37B seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 859) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_37B.Valid := (Params.valid_iff B34_37B).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B34_37B_touchard_cap inv_two_pow_129_le_128) A
  have hc : B34_37B.hashCalls = 429 := by decide
  rw [hc] at h
  exact h

/-- `B34_37C` (`q ≤ 2^34`, `hashCalls = 429`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 859) / 2^128`. -/
theorem B34_37C_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37C Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37C seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 859) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B34_37C_touchard_cap inv_two_pow_129_le_128) A
  have hc : B34_37C.hashCalls = 429 := by decide
  rw [hc] at h
  exact h

/-- `B34_35` (`q ≤ 2^34`, `hashCalls = 409`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 819) / 2^128`. -/
theorem B34_35_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_35 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_35 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 819) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_35.Valid := (Params.valid_iff B34_35).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B34_35_touchard_cap A
  have hc : B34_35.hashCalls = 409 := by decide
  rw [hc] at h
  exact h

/-- `B34_33` (`q ≤ 2^34`, `hashCalls = 562`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 1125) / 2^128`. -/
theorem B34_33_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_33 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_33 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 1125) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_33.Valid := (Params.valid_iff B34_33).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B34_33_touchard_cap A
  have hc : B34_33.hashCalls = 562 := by decide
  rw [hc] at h
  exact h

/-- `B32_37` (`q ≤ 2^32`, `hashCalls = 409`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 819) / 2^128`. -/
theorem B32_37_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_37 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_37 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 819) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B32_37_touchard_cap inv_two_pow_129_le_128) A
  have hc : B32_37.hashCalls = 409 := by decide
  rw [hc] at h
  exact h

/-- `B32_35` (`q ≤ 2^32`, `hashCalls = 406`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 813) / 2^128`. -/
theorem B32_35_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_35 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_35 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 813) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_35.Valid := (Params.valid_iff B32_35).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B32_35_touchard_cap A
  have hc : B32_35.hashCalls = 406 := by decide
  rw [hc] at h
  exact h

/-- `B32_33` (`q ≤ 2^32`, `hashCalls = 544`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 1089) / 2^128`. -/
theorem B32_33_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_33 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_33 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 1089) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_33.Valid := (Params.valid_iff B32_33).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B32_33_touchard_cap A
  have hc : B32_33.hashCalls = 544 := by decide
  rw [hc] at h
  exact h

/-- `B34_37D` (`q ≤ 2^34`, `hashCalls = 393`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 787) / 2^128`. -/
theorem B34_37D_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37D Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37D seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 787) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_37D.Valid := (Params.valid_iff B34_37D).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B34_37D_touchard_cap A
  have hc : B34_37D.hashCalls = 393 := by decide
  rw [hc] at h
  exact h

/-- `B34_37E` (`q ≤ 2^34`, `hashCalls = 375`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 751) / 2^128`. -/
theorem B34_37E_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37E Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37E seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 751) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_37E.Valid := (Params.valid_iff B34_37E).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B34_37E_touchard_cap A
  have hc : B34_37E.hashCalls = 375 := by decide
  rw [hc] at h
  exact h

/-- `B34_35B` (`q ≤ 2^34`, `hashCalls = 411`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 823) / 2^128`. -/
theorem B34_35B_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_35B Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_35B seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 823) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_35B.Valid := (Params.valid_iff B34_35B).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B34_35B_touchard_cap A
  have hc : B34_35B.hashCalls = 411 := by decide
  rw [hc] at h
  exact h

/-- `B34_32` (`q ≤ 2^34`, `hashCalls = 817`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 1635) / 2^128`. -/
theorem B34_32_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_32 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_32 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 1635) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_32.Valid := (Params.valid_iff B34_32).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B34_32_touchard_cap A
  have hc : B34_32.hashCalls = 817 := by decide
  rw [hc] at h
  exact h

/-- `B32_31` (`q ≤ 2^32`, `hashCalls = 838`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 1677) / 2^128`. -/
theorem B32_31_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_31 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_31 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 1677) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_31.Valid := (Params.valid_iff B32_31).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B32_31_touchard_cap A
  have hc : B32_31.hashCalls = 838 := by decide
  rw [hc] at h
  exact h

end Security
end Fv
