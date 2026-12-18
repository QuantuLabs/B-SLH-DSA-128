import Fv.Spec.Verify
import Fv.Sha256
import Lean.Data.Json

/-! # Vector replay

`fv_vectors FILE` reads one JSON object per line (parameters, public key, context, message, signature, in
hexadecimal, and the hash calls of the Rust verifier) and checks, with SHA-256 as the hash: the signature
is accepted with exactly `hashCalls` hash evaluations, the number in the file; every signature with one
bit flipped in one byte is rejected, for every byte; and the message, context, public key and length
mutations below are rejected. -/

open Fv Lean

instance : HashModel := ⟨Sha256.hash⟩

private def nibble (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then .ok (c.toNat - 'A'.toNat + 10)
  else .error s!"non-hex character {c}"

private def unhex : List Char → Except String Bytes
  | [] => .ok []
  | a :: b :: rest => do
    let x ← nibble a
    let y ← nibble b
    return UInt8.ofNat (16 * x + y) :: (← unhex rest)
  | [_] => .error "odd hex length"

private def field (j : Json) (key : String) : Except String Json := j.getObjVal? key

private def natField (j : Json) (key : String) : Except String Nat := do
  (← field j key).getNat?

private def hexField (j : Json) (key : String) : Except String Bytes := do
  unhex (← (← field j key).getStr?).toList

private def natList (j : Json) (key : String) : Except String (List Nat) := do
  (← (← field j key).getArr?).toList.mapM fun x => x.getNat?

private def paramsOf (j : Json) : Except String Params := do
  return { heights := ← natList j "tree_heights", quats := ← natList j "tree_quat",
           k := ← natField j "fors_trees", a := ← natField j "fors_height", fq := ← natField j "fors_quat",
           z := ← natField j "zero_bits", lgw := ← natField j "wots_bits", l := ← natField j "wots_chains",
           T := ← natField j "wots_steps" }

private def ok (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def flipBit (x : Bytes) (pos : Nat) (mask : UInt8) : Bytes := x.set pos (x[pos]! ^^^ mask)

/-- Checks one vector line; returns the number of rejected mutations. -/
def checkLine (line : String) : IO Nat := do
  let j ← ok (Json.parse line)
  let name ← ok (do (← field j "set").getStr?)
  let p ← ok (paramsOf j)
  let pk ← ok (hexField j "pk")
  let ctx ← ok (hexField j "ctx")
  let msg ← ok (hexField j "msg")
  let sig ← ok (hexField j "sig")
  let calls ← ok (natField j "hash_calls")
  unless p.valid do throw (IO.userError s!"{name}: invalid parameters")
  unless sig.length == p.sigLen do throw (IO.userError s!"{name}: signature length {sig.length} ≠ {p.sigLen}")
  let run := verifyT p pk ctx msg sig
  unless run.val do throw (IO.userError s!"{name}: valid signature rejected")
  unless run.log.length == p.hashCalls && calls == p.hashCalls do
    throw (IO.userError s!"{name}: {run.log.length} hash evaluations, hashCalls = {p.hashCalls}, file {calls}")
  let mut rejected := 0
  for pos in [0:sig.length] do
    if verify p pk ctx msg (flipBit sig pos (UInt8.ofNat (1 <<< (pos % 8)))) then
      throw (IO.userError s!"{name}: signature with byte {pos} changed accepted")
    rejected := rejected + 1
  let others : List (String × Bytes × Bytes × Bytes × Bytes) :=
    [("message extended", pk, ctx, msg ++ [0], sig),
     ("context changed", pk, (if ctx.isEmpty then [0] else flipBit ctx 0 1), msg, sig),
     ("context of 256 bytes", pk, List.replicate 256 0, msg, sig),
     ("public key byte 0 changed", flipBit pk 0 0x80, ctx, msg, sig),
     ("public key byte 31 changed", flipBit pk 31 0x80, ctx, msg, sig),
     ("signature shortened", pk, ctx, msg, sig.dropLast),
     ("signature extended", pk, ctx, msg, sig ++ [0])]
  for (what, pk', ctx', msg', sig') in others do
    if verify p pk' ctx' msg' sig' then throw (IO.userError s!"{name}: {what} accepted")
    rejected := rejected + 1
  IO.println s!"PASS {name}: accepted with {run.log.length} hash evaluations, {rejected} mutations rejected"
  return rejected

def main (args : List String) : IO UInt32 := do
  let path ← match args with
    | [path] => pure path
    | _ => throw (IO.userError "usage: fv_vectors FILE.jsonl")
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· ≠ "")
  if lines.isEmpty then throw (IO.userError "no vectors")
  let mut total := 0
  for line in lines do
    total := total + (← checkLine line)
  IO.println s!"PASS {lines.length} vectors, {total} mutations rejected"
  return 0
