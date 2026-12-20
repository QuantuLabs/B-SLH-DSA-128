import BSlhDsa128.Theorems.Shape
import BSlhDsa128.Spec.Sets

/-! # Signature size

The size of a signature in the closed form of SPEC "Signature". The named sets of `verify/src/sets.rs`
are checked in `BSlhDsa128.Spec.Sets` (`BSlhDsa128.Sets.checked`, generated from that file). -/

namespace BSlhDsa128

/-- `size = 20 + 16·k·(1 + a + fq) + Σ_j (4 + 16·l + 16·(h_j + q_j))` for valid parameters. -/
theorem Params.sigLen_eq {p : Params} (hp : p.valid = true) :
    p.sigLen = 20 + 16 * p.k * (1 + p.a + p.fq) +
      (p.trees.map fun t => 4 + 16 * p.l + 16 * (t.1 + t.2)).sum := by
  have hv := (Params.valid_iff p).mp hp
  have hf : p.k * p.forsPartLen = 16 * p.k * (1 + p.a + p.fq) := by
    rw [Params.forsPartLen, pathLen_sched _ _ (by have := hv.fq_lt; omega)]
    rw [show 16 + 16 * (p.a + p.fq) = 16 * (1 + p.a + p.fq) by omega, ← Nat.mul_assoc, Nat.mul_comm p.k 16]
  have hl : p.trees.map p.layerPartLen = p.trees.map fun t => 4 + 16 * p.l + 16 * (t.1 + t.2) := by
    apply List.map_congr_left
    intro t ht
    rw [Params.layerPartLen, pathLen_sched _ _ (treesOK_mem hv.trees_ok t ht).2.2]
  rw [Params.sigLen, hf, hl]

end BSlhDsa128
