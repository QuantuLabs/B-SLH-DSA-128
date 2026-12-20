import BSlhDsa128.Spec.Merkle

/-! # FORS+C (SPEC "Verification", step 2)

The `k` trees of FORS instance `g0` share one index space: leaf `x` of tree `i` has index `i·2^a + x`, and
its ancestor at level `t` is node `(i·2^a + x) >> s(t) = i·2^(a − s(t)) + (x >> s(t))`. The top level of
each tree is binary and is not hashed: the verifier keeps the two children of each root, which make `P_0`. -/

namespace BSlhDsa128

variable [HashModel]

/-- Address of node `m` at level `t` of FORS instance `g0`. -/
def forsAdrs (g0 : Nat) (t m : Nat) : Adrs := .forsTree g0 t m

/-- The children of the roots of the FORS trees `i, i+1, …`, recomputed from their signature parts and the
digest `dg`; their concatenation is `P_0`. -/
def forsTops (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) : Nat → List ForsPart → Traced (List Bytes)
  | _, [] => pure []
  | i, f :: fs => do
    let start := i * 2 ^ p.a + forsIndex p dg i
    let leaf ← th seed (forsAdrs g0 0 start) f.sk
    let top ← climbTop seed (forsAdrs g0) (sched (p.a - 1) p.fq) start leaf f.path
    let tops ← forsTops p seed g0 dg (i + 1) fs
    pure (top :: tops)

end BSlhDsa128
