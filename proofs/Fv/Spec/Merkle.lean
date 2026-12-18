import Fv.Spec.Layout

/-! # Tweaked hash and Merkle trees

`th` is the hash of SPEC "Hashing" truncated to 16 bytes. Trees are generic in an arity schedule: a list
of log2 arities, one per level, lowest level first, so that binary and wider levels can be mixed.
`climb` is the verifier's walk from a node to the root; `treeNode` and `authPath` are the signer's full
tree and authentication path. -/

namespace Fv

variable [HashModel]

/-- `Trunc16(SHA-256(PK.seed ∥ ADRS ∥ payload))`. -/
def th (seed : Bytes) (a : Adrs) (payload : Bytes) : Traced Bytes := do
  let dg ← hash (tweakInput seed a payload)
  pure (dg.take 16)

/-- The children of a parent: the siblings `sib` (in increasing position) with `node` placed at `slot`. -/
def withNode (sib node : Bytes) (slot : Nat) : Bytes := sib.take (16 * slot) ++ node ++ sib.drop (16 * slot)

/-- Climbs from `node`, at level `t` and position `pos`, through the levels of log2 arities `bs`.
`path` holds, level after level, the `2^b − 1` other children of the parent; `adrs t m` is the
address of node `m` at level `t`. Returns the node reached. -/
def climb (seed : Bytes) (adrs : Nat → Nat → Adrs) : List Nat → Nat → Nat → Bytes → Bytes → Traced Bytes
  | [], _, _, node, _ => pure node
  | b :: bs, t, pos, node, path => do
    let parent ← th seed (adrs (t + 1) (pos / 2 ^ b)) (withNode (path.take (16 * (2 ^ b - 1))) node (pos % 2 ^ b))
    climb seed adrs bs (t + 1) (pos / 2 ^ b) parent (path.drop (16 * (2 ^ b - 1)))

/-- Node `m` at the top of a subtree whose levels have log2 arities `rs`, highest level first, over the
leaves `leaf`. Its level is the length of `rs`. -/
def treeNode (seed : Bytes) (adrs : Nat → Nat → Adrs) (leaf : Nat → Traced Bytes) :
    List Nat → Nat → Traced Bytes
  | [], m => leaf m
  | b :: rs, m => do
    let cs ← Traced.forList (fun c => treeNode seed adrs leaf rs (m * 2 ^ b + c)) (List.range (2 ^ b))
    th seed (adrs (rs.length + 1) m) cs.flatten

/-- The other children, in increasing position, of the parent `q` of slot `slot` at the top of `rs`. -/
def siblings (seed : Bytes) (adrs : Nat → Nat → Adrs) (leaf : Nat → Traced Bytes) (rs : List Nat)
    (b q slot : Nat) : Bytes :=
  (((List.range (2 ^ b)).filter (· ≠ slot)).map fun c => (treeNode seed adrs leaf rs (q * 2 ^ b + c)).val).flatten

/-- The authentication path of leaf `pos` through the levels `bs`, above the levels `pre` already climbed
(lowest first). -/
def authPath (seed : Bytes) (adrs : Nat → Nat → Adrs) (leaf : Nat → Traced Bytes) :
    List Nat → List Nat → Nat → Bytes
  | [], _, _ => []
  | b :: bs, pre, pos =>
    let q := pos / 2 ^ pre.sum
    siblings seed adrs leaf pre.reverse b (q / 2 ^ b) (q % 2 ^ b) ++ authPath seed adrs leaf bs (pre ++ [b]) pos

end Fv
