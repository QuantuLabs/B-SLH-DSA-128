import Fv.Spec.Wots
import Fv.Spec.Fors

/-! # Verification (SPEC "Verification")

`verifyT` is the verification algorithm, with the inputs of its hash evaluations; `verify` is its result.
Both are generic in the hash interpretation. -/

namespace Fv

variable [HashModel]

/-- Address of node `m` at level `t` of tree `tr` of layer `j`. -/
def treeAdrs (j tr : Nat) (t m : Nat) : Adrs := .tree j tr t m

/-- The hypertree layers `j, j+1, …` of heights `hs`, from `node`, the value signed at layer `j`; `idx` is
the hypertree leaf index and `s = s_j`. Returns the root of the top tree, or nothing when a WOTS+C digest
is rejected. -/
def layers (p : Params) (seed : Bytes) (idx : Nat) :
    Nat → Nat → List Nat → List LayerPart → Bytes → Traced (Option Bytes)
  | _, _, [], _, node => pure (some node)
  | _, _, _ :: _, [], _ => pure none
  | j, s, hj :: hs, L :: Ls, node => do
    let g := idx / 2 ^ s
    let r ← wotsPkFromSig p seed j g node L.ctr L.chains
    match r with
    | none => pure none
    | some pk => do
      let root ← climb seed (treeAdrs j (g / 2 ^ hj)) (p.treeSchedule hj) 0 (g % 2 ^ hj) pk L.path
      layers p seed idx (j + 1) (s + hj) hs Ls root

/-- Verification of `sig` on `msg` under `ctx` and the public key `pk = PK.seed ∥ PK.root`, with the
inputs of every hash evaluation it makes. -/
def verifyT (p : Params) (pk ctx msg sig : Bytes) : Traced Bool :=
  if p.valid ∧ pk.length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen then
    let seed := pk.take 16
    let root := pk.drop 16
    let s := parse p sig
    do
      let dg ← hash (msgInput seed root s.r ctx msg)
      if zeroOK p dg then
        let idx := leafIndex p dg
        let node ← forsPkFromSig p seed idx dg s.fors
        let top ← layers p seed idx 0 0 p.heights s.layers node
        pure (decide (top = some root))
      else pure false
  else pure false

/-- Verification of `sig` on `msg` under `ctx` and the public key `pk`. -/
def verify (p : Params) (pk ctx msg sig : Bytes) : Bool := (verifyT p pk ctx msg sig).val

end Fv
