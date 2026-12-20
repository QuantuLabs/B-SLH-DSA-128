import BSlhDsa128.Spec.Basic

/-! # Parameters (SPEC "Parameters", "Tree shape")

A parameter set, its validity (every limit of the SPEC table), the arity schedule of a tree, and the
derived quantities: the signature length and the number of hash calls of a verification. -/

namespace BSlhDsa128

/-- A parameter set. `heights` lists `h_0 … h_{d−1}` and `quats` lists `q_0 … q_{d−1}`, layer 0 first. -/
structure Params where
  heights : List Nat
  quats : List Nat
  /-- `k`, FORS trees in the signature. -/
  k : Nat
  /-- `a`, height of each FORS tree. -/
  a : Nat
  /-- `fq`, quaternary levels at the bottom of each FORS tree. -/
  fq : Nat
  /-- `z`, digest bits that must be zero. -/
  z : Nat
  /-- `lgw`, log2 of the Winternitz base. -/
  lgw : Nat
  /-- `l`, number of WOTS chains. -/
  l : Nat
  /-- `T`, chain steps the verifier walks per WOTS signature. -/
  T : Nat
  deriving Repr, DecidableEq

/-- Log2 arities of the levels of a tree of height `H` with `Q` quaternary levels, lowest level first:
`Q` levels of 4 children, then `H − 2·Q` levels of 2 (SPEC "Tree shape"). -/
def sched (H Q : Nat) : List Nat := List.replicate Q 2 ++ List.replicate (H - 2 * Q) 1

/-- `s(t)` of SPEC "Tree shape": the ancestor at level `t` of leaf `p` is node `p >> s(t)`. -/
def shift (Q t : Nat) : Nat := if t ≤ Q then 2 * t else Q + t

/-- Bytes of the authentication path for a schedule: `Σ 16·(2^b − 1)`. -/
def pathLen (bs : List Nat) : Nat := (bs.map fun b => 16 * (2 ^ b - 1)).sum

/-- The limits on the trees of the layers, layer 0 first: `1 ≤ h_j ≤ 32`, and `2·q_j ≤ h_j − 1` below the
top layer (its top level is binary), `2·q_j ≤ h_j` at the top. -/
def treesOK : List (Nat × Nat) → Bool
  | [] => true
  | [(h, q)] => 1 ≤ h && h ≤ 32 && 2 * q ≤ h
  | (h, q) :: t :: ts => 1 ≤ h && h ≤ 32 && 2 * q + 1 ≤ h && treesOK (t :: ts)

namespace Params

variable (p : Params)

/-- `d`, the number of hypertree layers. -/
def d : Nat := p.heights.length
/-- `h = Σ h_j`. -/
def h : Nat := p.heights.sum
/-- `w = 2^lgw`. -/
def w : Nat := 2 ^ p.lgw
/-- `(h_j, q_j)` for each layer, layer 0 first. -/
def trees : List (Nat × Nat) := p.heights.zip p.quats

/-- Every limit of the SPEC "Parameters" table. -/
def valid : Bool :=
  (p.d == 1 || p.d == 2) && p.quats.length == p.d && treesOK p.trees && p.h ≤ 40 &&
  1 ≤ p.k && p.k ≤ 16 && 1 ≤ p.a && p.k * 2 ^ p.a ≤ 2 ^ 32 && 2 * p.fq + 1 ≤ p.a &&
  p.z ≤ 24 && p.k * p.a + p.h + p.z ≤ 256 &&
  1 ≤ p.lgw && p.lgw ≤ 8 && 128 ≤ p.l * p.lgw && p.l * p.lgw ≤ 256 && p.l ≤ 128 &&
  0 < p.T && p.T < p.l * (p.w - 1)

/-- Bytes of one FORS tree in the signature: secret value and path. -/
def forsPartLen : Nat := 16 + pathLen (sched p.a p.fq)

/-- Bytes of the hypertree layer with trees of height `hj` and `qj` quaternary levels: counter, chain
values and path. -/
def layerPartLen (t : Nat × Nat) : Nat := 4 + 16 * p.l + pathLen (sched t.1 t.2)

/-- `size` (SPEC "Signature"). -/
def sigLen : Nat := 20 + p.k * p.forsPartLen + (p.trees.map p.layerPartLen).sum

/-- Hash calls of an accepting verification (SPEC "Verification"):
`2 + k·(a − fq) + Σ_j (T + 2 + h_j − q_j) − (d − 1)` (includes step 0 parameter binding). -/
def hashCalls : Nat :=
  2 + p.k * (p.a - p.fq) + (p.trees.map fun t => p.T + 2 + t.1 - t.2).sum - (p.d - 1)

end Params
end BSlhDsa128
