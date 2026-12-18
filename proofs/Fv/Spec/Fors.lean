import Fv.Spec.Merkle

/-! # FORS+C (SPEC "Verification", step 2)

The `k` trees of FORS instance `g0` share one index space: leaf `x` of tree `i` has index `i·2^a + x`, and
node `m` of level `t` covers leaves `m·Af^t …`, which gives the SPEC index `i·2^(a − bf·t) + (x_i >> bf·t)`. -/

namespace Fv

variable [HashModel]

/-- Address of node `m` at level `t` of FORS instance `g0`. -/
def forsAdrs (g0 : Nat) (t m : Nat) : Adrs := .forsTree g0 t m

/-- The roots of the FORS trees `i, i+1, …` recomputed from their signature parts and the digest `dg`. -/
def forsRoots (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) : Nat → List ForsPart → Traced (List Bytes)
  | _, [] => pure []
  | i, f :: fs => do
    let start := i * 2 ^ p.a + forsIndex p dg i
    let leaf ← th seed (forsAdrs g0 0 start) f.sk
    let root ← climb seed (forsAdrs g0) p.forsSchedule 0 start leaf f.path
    let roots ← forsRoots p seed g0 dg (i + 1) fs
    pure (root :: roots)

/-- The FORS public key of instance `g0` recomputed from a signature of the digest `dg`. -/
def forsPkFromSig (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) (fors : List ForsPart) : Traced Bytes := do
  let roots ← forsRoots p seed g0 dg 0 fors
  th seed (.forsPk g0) roots.flatten

end Fv
