import Fv.Theorems.Basic
import Fv.Spec.Sets

/-! # Parameter sets (theorem group f)

The size of a signature in the closed form of SPEC "Signature", and, for every named set, validity,
signature length and hash calls of an accepting verification, by kernel computation. -/

namespace Fv

theorem pathLen_replicate (n b : Nat) : pathLen (List.replicate n b) = n * (16 * (2 ^ b - 1)) := by
  induction n with
  | zero => simp [pathLen]
  | succ n ih =>
    simp only [pathLen, List.replicate_succ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- `size = 16 + 16·k·(1 + (a/bf)·(Af − 1)) + Σ_j (4 + 16·l + 16·(h_j/bx)·(Ax − 1))`. -/
theorem Params.sigLen_eq (p : Params) :
    p.sigLen = 16 + 16 * p.k * (1 + p.a / p.bf * (2 ^ p.bf - 1)) +
      (p.heights.map fun hj => 4 + 16 * p.l + 16 * (hj / p.bx) * (2 ^ p.bx - 1)).sum := by
  have hf : p.k * p.forsPartLen = 16 * p.k * (1 + p.a / p.bf * (2 ^ p.bf - 1)) := by
    simp only [Params.forsPartLen, Params.forsSchedule, pathLen_replicate]
    generalize p.a / p.bf = A
    generalize 2 ^ p.bf - 1 = B
    grind
  have hl : p.heights.map p.layerPartLen =
      p.heights.map fun hj => 4 + 16 * p.l + 16 * (hj / p.bx) * (2 ^ p.bx - 1) := by
    apply List.map_congr_left
    intro hj _
    simp only [Params.layerPartLen, Params.treeSchedule, pathLen_replicate]
    generalize hj / p.bx = A
    generalize 2 ^ p.bx - 1 = B
    grind
  rw [Params.sigLen, hf, hl]

namespace Sets

/-- Validity, signature length and hash calls of an accepting verification, for every named set. -/
theorem checked :
    (FV_128_4K.valid ∧ FV_128_4K.sigLen = 3448 ∧ FV_128_4K.hashCalls = 412) ∧
    (FV_128_8K.valid ∧ FV_128_8K.sigLen = 5528 ∧ FV_128_8K.hashCalls = 194) ∧
    (Q28_B.valid ∧ Q28_B.sigLen = 3608 ∧ Q28_B.hashCalls = 296) ∧
    (Q28_C.valid ∧ Q28_C.sigLen = 3656 ∧ Q28_C.hashCalls = 315) ∧
    (Q24_A.valid ∧ Q24_A.sigLen = 3608 ∧ Q24_A.hashCalls = 296) ∧
    (Q24_B.valid ∧ Q24_B.sigLen = 3620 ∧ Q24_B.hashCalls = 216) ∧
    (Q24_C.valid ∧ Q24_C.sigLen = 3492 ∧ Q24_C.hashCalls = 208) := by
  decide

end Sets

end Fv
