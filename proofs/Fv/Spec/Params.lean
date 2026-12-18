import Fv.Spec.Basic

/-! # Parameters (SPEC "Parameters")

A parameter set, its validity (every limit of the SPEC table), and the derived quantities: the arity
schedules of the trees, the signature length and the number of hash calls of a verification. -/

namespace Fv

/-- A parameter set. `heights` lists `h_0 … h_{d−1}`, layer 0 first. -/
structure Params where
  heights : List Nat
  /-- `bx`, log2 of the arity of hypertree nodes. -/
  bx : Nat
  /-- `k`, FORS trees in the signature. -/
  k : Nat
  /-- `a`, height of each FORS tree. -/
  a : Nat
  /-- `bf`, log2 of the arity of FORS nodes. -/
  bf : Nat
  /-- `z`, digest bits that must be zero. -/
  z : Nat
  /-- `lgw`, log2 of the Winternitz base. -/
  lgw : Nat
  /-- `l`, number of WOTS chains. -/
  l : Nat
  /-- `T`, chain steps the verifier walks per WOTS signature. -/
  T : Nat
  deriving Repr, DecidableEq

/-- Bytes of the authentication path for a schedule: `Σ 16·(2^b − 1)`. -/
def pathLen (bs : List Nat) : Nat := (bs.map fun b => 16 * (2 ^ b - 1)).sum

namespace Params

variable (p : Params)

/-- `d`, the number of hypertree layers. -/
def d : Nat := p.heights.length
/-- `h = Σ h_j`. -/
def h : Nat := p.heights.sum
/-- `w = 2^lgw`. -/
def w : Nat := 2 ^ p.lgw

/-- Every limit of the SPEC "Parameters" table, with `k ≥ 1` and `a ≥ 1`. -/
def valid : Bool :=
  1 ≤ p.d && p.d ≤ 3 && 1 ≤ p.bx && p.bx ≤ 4 &&
  p.heights.all (fun hj => 1 ≤ hj && hj ≤ 32 && hj % p.bx == 0) && p.h ≤ 40 &&
  1 ≤ p.k && p.k ≤ 16 && 1 ≤ p.a && p.k * 2 ^ p.a ≤ 2 ^ 32 &&
  1 ≤ p.bf && p.bf ≤ 4 && p.a % p.bf == 0 &&
  p.k * p.a + p.h + p.z ≤ 256 &&
  1 ≤ p.lgw && p.lgw ≤ 8 && 128 ≤ p.l * p.lgw && p.l * p.lgw ≤ 256 && p.l ≤ 128 &&
  0 < p.T && p.T < p.l * (p.w - 1)

/-- Log2 arities of the levels of a FORS tree, lowest level first. -/
def forsSchedule : List Nat := List.replicate (p.a / p.bf) p.bf

/-- Log2 arities of the levels of a hypertree tree of height `hj`, lowest level first. -/
def treeSchedule (hj : Nat) : List Nat := List.replicate (hj / p.bx) p.bx

/-- Bytes of one FORS tree in the signature: secret value and path. -/
def forsPartLen : Nat := 16 + pathLen p.forsSchedule

/-- Bytes of the hypertree layer of height `hj`: counter, chain values and path. -/
def layerPartLen (hj : Nat) : Nat := 4 + 16 * p.l + pathLen (p.treeSchedule hj)

/-- `size` (SPEC "Signature"). -/
def sigLen : Nat := 16 + p.k * p.forsPartLen + (p.heights.map p.layerPartLen).sum

/-- Hash calls of an accepting verification (SPEC "Verification"). -/
def hashCalls : Nat :=
  p.k * (1 + p.a / p.bf) + 1 + (p.heights.map fun hj => p.T + 2 + hj / p.bx).sum + 1

end Params
end Fv
