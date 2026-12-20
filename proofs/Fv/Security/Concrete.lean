import Fv.Security.Rom
import Fv.Spec.Sets

/-! # Concrete kernel-checked security bounds for the production parameter sets

Proves by kernel evaluation (`decide` on exact `Nat` Touchard/Stirling numerators) that for both
production parameter sets in `Fv/Spec/Sets.lean` (`verify/src/sets.rs`) at their signature
budgets and at twice and four times those budgets. The binomial estimates in `scripts/params.py`
are separate calculations.

- `B34_37C` (`q ≤ 2^34` (about 17.2 billion), `h = (13, 22)`, `k = 8`, `a = 15`, `z = 19`, `hashCalls = 430`):
  - `epsBin q ≤ epsTouchard (2^34) = 75905 / 2^147 ≤ 2^(−130) < 2^(−128)` (≈ 130.788 bits; `params.py` binomial: 130.788624 bits);
  - combined per-query bound `2^(−128) + epsBin q ≤ 600193 / 2^147` (≈ 127.80493 bits,
    binomial estimate 127.81 bits),
  - degradation: `epsBin (2^35) ≤ 4140 / 2^139 ≤ 2^(−126)` (≈ 126.985 bits),
    `epsBin (2^36) ≤ 89918 / 2^139 ≤ 2^(−122)` (≈ 122.544 bits);
  - SUF-CMA advantage in the fixed-table game `sufCmaGame` `≤ (13·Q + 3441) / 2^130 ≤ (4·Q + 861) / 2^128`
    (accounting for all 430 calls including the step-0 seed-derivation call).
- `B32_37` (`q ≤ 2^32` (about 4.3 billion), `h = (12, 21)`, `k = 8`, `a = 15`, `z = 19`, `hashCalls = 426`):
  - `epsBin q ≤ epsTouchard (2^32) = 75905 / 2^147 ≤ 2^(−130) < 2^(−128)` (≈ 130.788 bits; `params.py` binomial: 130.788624 bits);
  - combined per-query bound `2^(−128) + epsBin q ≤ 600193 / 2^147` (≈ 127.80493 bits,
    binomial estimate 127.81 bits),
  - degradation: `epsBin (2^33) ≤ 4140 / 2^139 ≤ 2^(−126)` (≈ 126.985 bits),
    `epsBin (2^34) ≤ 89918 / 2^139 ≤ 2^(−122)` (≈ 122.544 bits);
  - SUF-CMA advantage in the fixed-table game `sufCmaGame` `≤ (13·Q + 3409) / 2^130 ≤ (4·Q + 853) / 2^128`
    (accounting for all 426 calls including the step-0 seed-derivation call).

`Fv.Security.UniformOracle` proves the same bounds for the random-oracle game `sufCmaGameUniformPub`.
- `B34_37C_suf_cma_uniform_pub_tight` gives `(13·Q + 3441) / 2^130` and
  `B34_37C_suf_cma_uniform_pub` gives `(4·Q + 861) / 2^128`.
- `B32_37_suf_cma_uniform_pub_tight` gives `(13·Q + 3409) / 2^130` and
  `B32_37_suf_cma_uniform_pub` gives `(4·Q + 853) / 2^128`. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Generic cap-to-SUF-CMA bridges -/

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

/-- Exact rescaled fraction for `epsTouchard (2^c) h a k z`. -/
theorem epsTouchard_pow2_eq {c h a k z : Nat} (hle : k * min c h ≤ k * h + k * a + z) :
    epsTouchard (2 ^ c) h a k z =
      ofFrac (scaledTouchard c h k) (2 ^ (k * h + k * a + z - k * min c h)) (Nat.two_pow_pos _) := by
  unfold epsTouchard
  rw [touchardNum_pow2 c h k, NNQ.eq_iff]
  have hrhs : 2 ^ (k * h + k * a + z) =
      2 ^ (k * h + k * a + z - k * min c h) * 2 ^ (k * min c h) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  rw [hrhs]
  ac_rfl

/-- Power-of-2 cap criterion: factors out `2^(k · min c h + bits)` so every exponent stays tiny
and `decide` checks in milliseconds in the kernel. -/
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

/-- Monotonicity + Touchard bridge: certifying `epsTouchard cap ≤ bound` certifies
`epsBin q ≤ bound` for every `q ≤ cap`. -/
theorem epsBin_le_of_cap {q cap h a k z : Nat} {bound : NNQ} (hq : q ≤ cap)
    (hcap : epsTouchard cap h a k z ≤ bound) :
    epsBin q h a k z ≤ bound :=
  le_trans (fors_binomial_le_touchard q h a k z) (le_trans (epsTouchard_mono hq) hcap)

/-- Specialization of `epsBin_le_of_cap` to `1 / 2^bits`. -/
theorem epsBin_le_inv_two_pow_of_cap {q cap h a k z bits : Nat} (hq : q ≤ cap)
    (hcap : epsTouchard cap h a k z ≤ ofFrac 1 (2 ^ bits) (Nat.two_pow_pos bits)) :
    epsBin q h a k z ≤ ofFrac 1 (2 ^ bits) (Nat.two_pow_pos bits) :=
  epsBin_le_of_cap hq hcap

private theorem inv_two_pow_130_le_128 :
    ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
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

/-- Tighter bridge when `epsTouchard cap ≤ 2^(−130)`: yields
`prob (sufCmaGame ...) ≤ (13·Q + 8·p.hashCalls + 1) / 2^130` (i.e. `(3.25·Q + 2·p.hashCalls + 0.25) / 2^128`). -/
theorem rom_suf_cma_of_cap_130 {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {cap Q q : Nat} (hq : q ≤ cap)
    (hcap : epsTouchard cap p.h p.a p.k p.z ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130))
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame p seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (13 * Q + 8 * p.hashCalls + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have h1 := rom_suf_cma_security_touchard hv hseed hpub Q q A
  have h2 : epsTouchard q p.h p.a p.k p.z ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
    le_trans (epsTouchard_mono hq) hcap
  have h3 := add_le_add (le_refl (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128)))
    (mul_le_mul_left (ofNat (Q + 1)) h2)
  refine le_trans (le_trans h1 h3) ?_
  have hleft : ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (12 * Q + 8 * p.hashCalls) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [NNQ.eq_iff]
    have hpow : 2 ^ 130 = 4 * 2 ^ 128 := by decide
    rw [hpow]
    omega
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, eq_iff]
    simp
  rw [hleft, hmul, add_ofFrac_same]
  have hnum : 12 * Q + 8 * p.hashCalls + (Q + 1) = 13 * Q + 8 * p.hashCalls + 1 := by omega
  rw [hnum]
  exact le_refl _

/-! ## Kernel-checked FORS+C bounds for `B34_37C` (budget `2^34`) and `B32_37` (budget `2^32`) -/

/-- `B34_37C` at budget `2^34`: exact reduced Touchard bound `75905 / 2^147` (≈ 130.788 bits). -/
theorem B34_37C_touchard_exact :
    epsTouchard (2 ^ 34) B34_37C.h B34_37C.a B34_37C.k B34_37C.z =
      ofFrac 75905 (2 ^ 147) (Nat.two_pow_pos 147) := by
  have h := epsTouchard_pow2_eq (c := 34) (h := B34_37C.h) (a := B34_37C.a)
    (k := B34_37C.k) (z := B34_37C.z) (by decide)
  have hnum : scaledTouchard 34 B34_37C.h B34_37C.k = 75905 := by decide
  have hexp : B34_37C.k * B34_37C.h + B34_37C.k * B34_37C.a + B34_37C.z -
      B34_37C.k * min 34 B34_37C.h = 147 := by decide
  rw [h, hnum, hexp]

/-- `B34_37C` at budget `2^34`: `epsTouchard ≤ 2^(−130)` (≈ 130.788 bits). -/
theorem B34_37C_touchard_cap :
    epsTouchard (2 ^ 34) B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B34_37C`: for all `q ≤ 2^34`, `epsBin q ≤ 75905 / 2^147` (≈ 130.788 bits). -/
theorem B34_37C_fors_exact {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 75905 (2 ^ 147) (Nat.two_pow_pos 147) :=
  epsBin_le_of_cap hq (B34_37C_touchard_exact ▸ le_refl _)

/-- `B34_37C`: for all `q ≤ 2^34`, `epsBin q ≤ 2^(−130) < 2^(−128)`. -/
theorem B34_37C_fors_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
  epsBin_le_inv_two_pow_of_cap hq B34_37C_touchard_cap

/-- `B34_37C` combined per-query bound at `q ≤ 2^34`:
`2^(−128) + epsBin q ≤ 600193 / 2^147` (≈ 127.80493 bits). The binomial estimate rounds to 127.81 bits. -/
theorem B34_37C_combined_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) + epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 600193 (2 ^ 147) (Nat.two_pow_pos 147) := by
  have h1 := add_le_add (le_refl (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))) (B34_37C_fors_exact hq)
  have h2 : ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) + ofFrac 75905 (2 ^ 147) (Nat.two_pow_pos 147) =
      ofFrac 600193 (2 ^ 147) (Nat.two_pow_pos 147) := by
    have h128 : ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) =
        ofFrac (2 ^ 19) (2 ^ 147) (Nat.two_pow_pos 147) := by
      rw [NNQ.eq_iff]
    rw [h128, add_ofFrac_same, NNQ.eq_iff]
  exact h2 ▸ h1

/-- `B34_37C` at `2×` budget (`q ≤ 2^35`): `epsBin q ≤ 4140 / 2^139 ≤ 2^(−126)` (≈ 126.985 bits). -/
theorem B34_37C_fors_2Q_cap {q : Nat} (hq : q ≤ 2 ^ 35) :
    epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 4140 (2 ^ 139) (Nat.two_pow_pos 139) := by
  refine epsBin_le_of_cap hq ?_
  have h := epsTouchard_pow2_eq (c := 35) (h := B34_37C.h) (a := B34_37C.a)
    (k := B34_37C.k) (z := B34_37C.z) (by decide)
  have hnum : scaledTouchard 35 B34_37C.h B34_37C.k = 4140 := by decide
  have hexp : B34_37C.k * B34_37C.h + B34_37C.k * B34_37C.a + B34_37C.z -
      B34_37C.k * min 35 B34_37C.h = 139 := by decide
  rw [h, hnum, hexp]
  exact le_refl _

/-- `B34_37C` at `4×` budget (`q ≤ 2^36`): `epsBin q ≤ 89918 / 2^139 ≤ 2^(−122)` (≈ 122.544 bits). -/
theorem B34_37C_fors_4Q_cap {q : Nat} (hq : q ≤ 2 ^ 36) :
    epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤
      ofFrac 89918 (2 ^ 139) (Nat.two_pow_pos 139) := by
  refine epsBin_le_of_cap hq ?_
  have h := epsTouchard_pow2_eq (c := 36) (h := B34_37C.h) (a := B34_37C.a)
    (k := B34_37C.k) (z := B34_37C.z) (by decide)
  have hnum : scaledTouchard 36 B34_37C.h B34_37C.k = 89918 := by decide
  have hexp : B34_37C.k * B34_37C.h + B34_37C.k * B34_37C.a + B34_37C.z -
      B34_37C.k * min 36 B34_37C.h = 139 := by decide
  rw [h, hnum, hexp]
  exact le_refl _

/-- `B32_37` at budget `2^32`: exact reduced Touchard bound `75905 / 2^147` (≈ 130.788 bits). -/
theorem B32_37_touchard_exact :
    epsTouchard (2 ^ 32) B32_37.h B32_37.a B32_37.k B32_37.z =
      ofFrac 75905 (2 ^ 147) (Nat.two_pow_pos 147) := by
  have h := epsTouchard_pow2_eq (c := 32) (h := B32_37.h) (a := B32_37.a)
    (k := B32_37.k) (z := B32_37.z) (by decide)
  have hnum : scaledTouchard 32 B32_37.h B32_37.k = 75905 := by decide
  have hexp : B32_37.k * B32_37.h + B32_37.k * B32_37.a + B32_37.z -
      B32_37.k * min 32 B32_37.h = 147 := by decide
  rw [h, hnum, hexp]

/-- `B32_37` at budget `2^32`: `epsTouchard ≤ 2^(−130)` (≈ 130.788 bits). -/
theorem B32_37_touchard_cap :
    epsTouchard (2 ^ 32) B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_37`: for all `q ≤ 2^32`, `epsBin q ≤ 75905 / 2^147` (≈ 130.788 bits). -/
theorem B32_37_fors_exact {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 75905 (2 ^ 147) (Nat.two_pow_pos 147) :=
  epsBin_le_of_cap hq (B32_37_touchard_exact ▸ le_refl _)

/-- `B32_37`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−130) < 2^(−128)`. -/
theorem B32_37_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
  epsBin_le_inv_two_pow_of_cap hq B32_37_touchard_cap

/-- `B32_37` combined per-query bound at `q ≤ 2^32`:
`2^(−128) + epsBin q ≤ 600193 / 2^147` (≈ 127.80493 bits). The binomial estimate rounds to 127.81 bits. -/
theorem B32_37_combined_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) + epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 600193 (2 ^ 147) (Nat.two_pow_pos 147) := by
  have h1 := add_le_add (le_refl (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))) (B32_37_fors_exact hq)
  have h2 : ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) + ofFrac 75905 (2 ^ 147) (Nat.two_pow_pos 147) =
      ofFrac 600193 (2 ^ 147) (Nat.two_pow_pos 147) := by
    have h128 : ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) =
        ofFrac (2 ^ 19) (2 ^ 147) (Nat.two_pow_pos 147) := by
      rw [NNQ.eq_iff]
    rw [h128, add_ofFrac_same, NNQ.eq_iff]
  exact h2 ▸ h1

/-- `B32_37` at `2×` budget (`q ≤ 2^33`): `epsBin q ≤ 4140 / 2^139 ≤ 2^(−126)` (≈ 126.985 bits). -/
theorem B32_37_fors_2Q_cap {q : Nat} (hq : q ≤ 2 ^ 33) :
    epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 4140 (2 ^ 139) (Nat.two_pow_pos 139) := by
  refine epsBin_le_of_cap hq ?_
  have h := epsTouchard_pow2_eq (c := 33) (h := B32_37.h) (a := B32_37.a)
    (k := B32_37.k) (z := B32_37.z) (by decide)
  have hnum : scaledTouchard 33 B32_37.h B32_37.k = 4140 := by decide
  have hexp : B32_37.k * B32_37.h + B32_37.k * B32_37.a + B32_37.z -
      B32_37.k * min 33 B32_37.h = 139 := by decide
  rw [h, hnum, hexp]
  exact le_refl _

/-- `B32_37` at `4×` budget (`q ≤ 2^34`): `epsBin q ≤ 89918 / 2^139 ≤ 2^(−122)` (≈ 122.544 bits). -/
theorem B32_37_fors_4Q_cap {q : Nat} (hq : q ≤ 2 ^ 34) :
    epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤
      ofFrac 89918 (2 ^ 139) (Nat.two_pow_pos 139) := by
  refine epsBin_le_of_cap hq ?_
  have h := epsTouchard_pow2_eq (c := 34) (h := B32_37.h) (a := B32_37.a)
    (k := B32_37.k) (z := B32_37.z) (by decide)
  have hnum : scaledTouchard 34 B32_37.h B32_37.k = 89918 := by decide
  have hexp : B32_37.k * B32_37.h + B32_37.k * B32_37.a + B32_37.z -
      B32_37.k * min 34 B32_37.h = 139 := by decide
  rw [h, hnum, hexp]
  exact le_refl _

/-- Combined FORS+C cap certificate for both production parameter sets of `verify/src/sets.rs`. -/
theorem all_production_sets_fors_cap :
    (∀ q ≤ 2 ^ 34, epsBin q B34_37C.h B34_37C.a B34_37C.k B34_37C.z ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_37.h B32_37.a B32_37.k B32_37.z ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130)) :=
  ⟨fun _ hq => B34_37C_fors_cap hq,
   fun _ hq => B32_37_fors_cap hq⟩

/-! ## Fixed-table SUF-CMA bounds for `B34_37C` and `B32_37`

These are bounds for `sufCmaGame`, worst case over the public table `Y_pub`; the random-oracle statements
are `*_suf_cma_uniform_pub` in `Fv.Security.UniformOracle`. -/

/-- `B34_37C` (`q ≤ 2^34`, `hashCalls = 430`): adaptive SUF-CMA advantage in the fixed-table game,
for every `Y_pub` with `ValidPubTable`, `≤ (4·Q + 861) / 2^128`. -/
theorem B34_37C_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37C Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37C seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B34_37C_touchard_cap inv_two_pow_130_le_128) A
  have hc : B34_37C.hashCalls = 430 := by decide
  rw [hc] at h
  exact h

/-- `B34_37C` (`q ≤ 2^34`, `hashCalls = 430`): tighter adaptive SUF-CMA advantage in the fixed-table
game, for every `Y_pub` with `ValidPubTable`, `≤ (13·Q + 3441) / 2^130` (i.e. `(3.25·Q + 860.25) / 2^128`). -/
theorem B34_37C_suf_cma_tight {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B34_37C Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 34)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B34_37C seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  have h := rom_suf_cma_of_cap_130 hv hseed hpub hq B34_37C_touchard_cap A
  have hc : B34_37C.hashCalls = 430 := by decide
  rw [hc] at h
  exact h

/-- `B32_37` (`q ≤ 2^32`, `hashCalls = 426`): adaptive SUF-CMA advantage in the fixed-table game,
for every `Y_pub` with `ValidPubTable`, `≤ (4·Q + 853) / 2^128`. -/
theorem B32_37_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_37 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_37 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 853) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq
    (le_trans B32_37_touchard_cap inv_two_pow_130_le_128) A
  have hc : B32_37.hashCalls = 426 := by decide
  rw [hc] at h
  exact h

/-- `B32_37` (`q ≤ 2^32`, `hashCalls = 426`): tighter adaptive SUF-CMA advantage in the fixed-table
game, for every `Y_pub` with `ValidPubTable`, `≤ (13·Q + 3409) / 2^130` (i.e. `(3.25·Q + 852.25) / 2^128`). -/
theorem B32_37_suf_cma_tight {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_37 Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_37 seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  have h := rom_suf_cma_of_cap_130 hv hseed hpub hq B32_37_touchard_cap A
  have hc : B32_37.hashCalls = 426 := by decide
  rw [hc] at h
  exact h

end Security
end Fv
