import Fv.Security.Rom
import Fv.Spec.Sets

/-! # Concrete kernel-checked security bounds for all 7 production parameter sets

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
- `B32_G`  (`q ≤ 2^32`, `hashCalls = 331`): `epsBin q ≤ epsTouchard (2^32) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 663) / 2^128`;
- `B40_A`  (`q ≤ 2^40`, `hashCalls = 372`): `epsBin q ≤ epsTouchard (2^40) ≤ 2^(−128)`,
  SUF-CMA advantage `≤ (4·Q + 745) / 2^128`. -/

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

/-! ## Kernel-checked FORS+C cap bounds for all 7 production parameter sets -/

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

/-- `B32_G` at cap `2^32`: `epsTouchard ≤ 2^(−128)` (≈ 128.29 bits). -/
theorem B32_G_touchard_cap :
    epsTouchard (2 ^ 32) B32_G.h B32_G.a B32_G.k B32_G.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B32_G`: for all `q ≤ 2^32`, `epsBin q ≤ 2^(−128)`. -/
theorem B32_G_fors_cap {q : Nat} (hq : q ≤ 2 ^ 32) :
    epsBin q B32_G.h B32_G.a B32_G.k B32_G.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B32_G_touchard_cap

/-- `B40_A` at cap `2^40`: `epsTouchard ≤ 2^(−128)` (≈ 128.30 bits). -/
theorem B40_A_touchard_cap :
    epsTouchard (2 ^ 40) B40_A.h B40_A.a B40_A.k B40_A.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsTouchard_pow2_le_inv_two_pow (by decide) (by decide)

/-- `B40_A`: for all `q ≤ 2^40`, `epsBin q ≤ 2^(−128)`. -/
theorem B40_A_fors_cap {q : Nat} (hq : q ≤ 2 ^ 40) :
    epsBin q B40_A.h B40_A.a B40_A.k B40_A.z ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) :=
  epsBin_le_inv_two_pow_of_cap hq B40_A_touchard_cap

/-- Combined FORS+C cap certificate for all 7 production parameter sets of `verify/src/sets.rs`. -/
theorem all_production_sets_fors_cap :
    (∀ q ≤ 2 ^ 24, epsBin q B24_A.h B24_A.a B24_A.k B24_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 28, epsBin q B28_A.h B28_A.a B28_A.k B28_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_D1.h B32_D1.a B32_D1.k B32_D1.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_A.h B32_A.a B32_A.k B32_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_F.h B32_F.a B32_F.k B32_F.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 32, epsBin q B32_G.h B32_G.a B32_G.k B32_G.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) ∧
    (∀ q ≤ 2 ^ 40, epsBin q B40_A.h B40_A.a B40_A.k B40_A.z ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) :=
  ⟨fun _ hq => le_trans (B24_A_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => B28_A_fors_cap hq,
   fun _ hq => B32_D1_fors_cap hq,
   fun _ hq => B32_A_fors_cap hq,
   fun _ hq => le_trans (B32_F_fors_cap hq) inv_two_pow_129_le_128,
   fun _ hq => B32_G_fors_cap hq,
   fun _ hq => B40_A_fors_cap hq⟩

/-! ## Concrete end-to-end ROM SUF-CMA bounds for all 7 production parameter sets -/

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

/-- `B32_G` (`q ≤ 2^32`, `hashCalls = 331`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 663) / 2^128`. -/
theorem B32_G_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B32_G Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 32)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B32_G seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 663) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B32_G.Valid := (Params.valid_iff B32_G).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B32_G_touchard_cap A
  have hc : B32_G.hashCalls = 331 := by decide
  rw [hc] at h
  exact h

/-- `B40_A` (`q ≤ 2^40`, `hashCalls = 372`): adaptive ROM SUF-CMA advantage `≤ (4·Q + 745) / 2^128`. -/
theorem B40_A_suf_cma {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable B40_A Y_pub wctr) {Q q : Nat} (hq : q ≤ 2 ^ 40)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGame B40_A seed Y_pub wctr Q q A) (· = true) ≤
      ofFrac (4 * Q + 745) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hv : B40_A.Valid := (Params.valid_iff B40_A).mp (by decide)
  have h := rom_suf_cma_of_cap hv hseed hpub hq B40_A_touchard_cap A
  have hc : B40_A.hashCalls = 372 := by decide
  rw [hc] at h
  exact h

end Security
end Fv
