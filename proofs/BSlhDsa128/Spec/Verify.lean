import BSlhDsa128.Spec.Wots
import BSlhDsa128.Spec.Fors

/-! # Verification (SPEC "Verification")

`verifyT` is the verification algorithm, with the inputs of its hash evaluations; `verify` is its result.
Both are generic in the hash interpretation. -/

namespace BSlhDsa128

variable [HashModel]

/-- Address of node `m` at level `t` of tree `tr` of layer `j`. -/
def treeAdrs (j tr : Nat) (t m : Nat) : Adrs := .tree j tr t m

/-- The hypertree layers `j, j+1, …` with trees `ts` (`(h_j, q_j)` each), from `P`, the value signed at
layer `j`; `idx` is the hypertree leaf index and `s = s_j`. Below the top layer the tree top is folded and
the two children of its root are the value signed at the next layer; at the top layer the climb reaches
the root. Returns that root, or nothing when a WOTS+C digest is rejected. -/
def layers (p : Params) (seed : Bytes) (idx : Nat) :
    Nat → Nat → List (Nat × Nat) → List LayerPart → Bytes → Traced (Option Bytes)
  | _, _, [], _, _ => pure none
  | _, _, _ :: _, [], _ => pure none
  | j, s, (hj, qj) :: ts, L :: Ls, P => do
    let g := idx / 2 ^ s
    let r ← wotsPkFromSig p seed j g P L.ctr L.chains
    match r with
    | none => pure none
    | some pk =>
      match ts with
      | [] => do
        let root ← climb seed (treeAdrs j (g / 2 ^ hj)) (sched hj qj) 0 (g % 2 ^ hj) pk L.path
        pure (some root)
      | _ :: _ => do
        let next ← climbTop seed (treeAdrs j (g / 2 ^ hj)) (sched (hj - 1) qj) (g % 2 ^ hj) pk L.path
        layers p seed idx (j + 1) (s + hj) ts Ls next

/-- `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))`, traced (SPEC "Parameter binding"). -/
def boundSeedT (p : Params) (seed : Bytes) : Traced Bytes := th seed .params p.enc

/-- `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))` (SPEC "Parameter binding"). -/
def boundSeed (p : Params) (seed : Bytes) : Bytes := (boundSeedT p seed).val

/-- Verification of `sig` on `msg` under `ctx` and the public key `pk = PK.seed ∥ PK.root`, with the
inputs of every hash evaluation it makes. -/
def verifyT (p : Params) (pk ctx msg sig : Bytes) : Traced Bool :=
  if p.valid ∧ pk.length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen then
    let seed0 := pk.take 16
    let root := pk.drop 16
    let s := parse p sig
    do
      let seed ← boundSeedT p seed0
      let dg ← hash (msgInput seed root s.r ctx msg s.ctr)
      if zeroOK p dg then
        let idx := leafIndex p dg
        let tops ← forsTops p seed idx dg 0 s.fors
        let top ← layers p seed idx 0 0 p.trees s.layers tops.flatten
        pure (decide (top = some root))
      else pure false
  else pure false

/-- Verification of `sig` on `msg` under `ctx` and the public key `pk`. -/
def verify (p : Params) (pk ctx msg sig : Bytes) : Bool := (verifyT p pk ctx msg sig).val

end BSlhDsa128
