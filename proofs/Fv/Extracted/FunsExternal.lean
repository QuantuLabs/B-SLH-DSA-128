import Aeneas
import Fv.Extracted.Types
import Fv.Spec.Basic

/-! # The hash primitive of the extracted verifier

The extraction leaves out the body of `hash::sha256_into`, the Solana syscall or the `sha2` crate. Here it
is the SHA-256 of `Fv.HashModel` over the concatenation of `parts`, which replaces `out` whole. The model is
a class argument, not an assumption: every theorem about the extracted code holds for any interpretation of
SHA-256, as the theorems of `Fv` do. -/

open Aeneas Aeneas.Std

set_option linter.concreteInstances false

namespace slh_dsa_fv

/-- The byte string of a list of extracted bytes. -/
def toBytes (xs : List Std.U8) : Fv.Bytes := xs.map fun b => UInt8.ofBitVec b.bv

/-- The extracted bytes of a byte string. -/
def ofBytes (xs : Fv.Bytes) : List Std.U8 := xs.map fun b => ⟨b.toBitVec⟩

/-- SHA-256 over the concatenation of `parts`, written to `out`. -/
def hash.sha256_into [Fv.HashModel] (parts : Slice (Slice Std.U8)) (_out : Array Std.U8 32#usize) :
    Result (Array Std.U8 32#usize) :=
  .ok (Array.from (ofBytes (Fv.HashModel.sha256 (toBytes (parts.val.flatMap Slice.val))).toList)
    (by simp [ofBytes]))

end slh_dsa_fv
