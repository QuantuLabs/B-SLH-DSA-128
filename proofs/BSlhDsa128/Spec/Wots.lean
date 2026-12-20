import BSlhDsa128.Spec.Merkle
import BSlhDsa128.Spec.Digits

/-! # WOTS+C (SPEC "Verification", step 3) -/

namespace BSlhDsa128

variable [HashModel]

/-- `steps` chain steps on chain `i` of WOTS key `(j, g)`, from the value `x` at position `start`. -/
def chain (seed : Bytes) (j g i : Nat) : Bytes → Nat → Nat → Traced Bytes
  | x, _, 0 => pure x
  | x, start, s + 1 => do
    let y ← th seed (.wotsHash j g i start) x
    chain seed j g i y (start + 1) s

/-- Chain ends from the chain values `vals` (16 bytes each), for the digits `cs`, from chain `i` on. -/
def chainEnds (p : Params) (seed : Bytes) (j g : Nat) : List Nat → Bytes → Nat → Traced (List Bytes)
  | [], _, _ => pure []
  | c :: cs, vals, i => do
    let e ← chain seed j g i (vals.take 16) c (p.w - 1 - c)
    let es ← chainEnds p seed j g cs (vals.drop 16) (i + 1)
    pure (e :: es)

/-- The WOTS+C public key of key `(j, g)` recomputed from the counter and chain values of a signature of
`P`, or nothing when the digest is rejected. -/
def wotsPkFromSig (p : Params) (seed : Bytes) (j g : Nat) (P ctr vals : Bytes) : Traced (Option Bytes) := do
  let c ← hash (wotsDigestInput seed j g P ctr)
  match digits p c with
  | none => pure none
  | some cs => do
    let ends ← chainEnds p seed j g cs vals 0
    let pk ← th seed (.wotsPk j g) ends.flatten
    pure (some pk)

end BSlhDsa128
