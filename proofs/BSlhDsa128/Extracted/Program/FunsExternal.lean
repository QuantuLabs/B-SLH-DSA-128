import Aeneas
import BSlhDsa128.Extracted.Funs
import BSlhDsa128.Extracted.Program.Types

/-! # External functions for the extracted Solana program (`program/src/lib.rs`)

Links `b_slh_dsa_128.verify` and `b_slh_dsa_128.sets.B_SLH_DSA_128` directly to the extracted Rust
verifier (`BSlhDsa128.Extracted.Funs`) with zero extra abstraction, and models the five Pinocchio /
`solana-account-view` methods called by `process`:

- `InstructionContext.remaining`: returns the number of remaining accounts as `U64`.
- `InstructionContext.next_account`: pops the head account (or returns `NotEnoughAccountKeys` when
  empty), matching `pinocchio 0.10.2` (`src/entrypoint/lazy.rs`).
- `InstructionContext.instruction_data`: returns `Ok data` once all accounts have been consumed, or
  `Err InvalidInstructionData` if accounts remain, matching `pinocchio 0.10.2`.
- `AccountView.try_borrow`: returns `Ok account.data` if `canBorrow = true`, else
  `Err AccountBorrowFailed`, matching `solana-account-view 1.0.0`.
- `Ref.deref`: returns the referenced slice unchanged. -/

open Aeneas Aeneas.Std Result
open b_slh_dsa_128_program

set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-- Model of `InstructionContext::remaining(&self) -> u64`. -/
def pinocchio.entrypoint.lazy.InstructionContext.remaining
    (ctx : pinocchio.entrypoint.lazy.InstructionContext) : Result Std.U64 :=
  .ok (UScalar.ofNatCore ctx.accounts.length (by have := ctx.accounts_le; scalar_tac))

/-- Model of `InstructionContext::next_account(&mut self) -> Result<MaybeAccount, ProgramError>`. -/
def pinocchio.entrypoint.lazy.InstructionContext.next_account
    (ctx : pinocchio.entrypoint.lazy.InstructionContext) :
    Result ((core.result.Result pinocchio.entrypoint.lazy.MaybeAccount
      solana_program_error.ProgramError) × pinocchio.entrypoint.lazy.InstructionContext) :=
  match ctx with
  | ⟨[], data, hle⟩ =>
    .ok (core.result.Result.Err solana_program_error.ProgramError.NotEnoughAccountKeys,
         ⟨[], data, hle⟩)
  | ⟨.account a :: rest, data, hle⟩ =>
    .ok (core.result.Result.Ok (pinocchio.entrypoint.lazy.MaybeAccount.Account a),
         ⟨rest, data, Nat.le_trans (Nat.le_succ _) hle⟩)
  | ⟨.duplicated idx :: rest, data, hle⟩ =>
    .ok (core.result.Result.Ok (pinocchio.entrypoint.lazy.MaybeAccount.Duplicated idx),
         ⟨rest, data, Nat.le_trans (Nat.le_succ _) hle⟩)

/-- Model of `InstructionContext::instruction_data(&self) -> Result<&[u8], ProgramError>`. -/
def pinocchio.entrypoint.lazy.InstructionContext.instruction_data
    (ctx : pinocchio.entrypoint.lazy.InstructionContext) :
    Result (core.result.Result (Slice Std.U8) solana_program_error.ProgramError) :=
  if ctx.accounts.isEmpty then
    .ok (core.result.Result.Ok ctx.data)
  else
    .ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData)

/-- Model of `AccountView::try_borrow(&self) -> Result<Ref<'_, [u8]>, ProgramError>`. -/
def solana_account_view.AccountView.try_borrow
    (acct : solana_account_view.AccountView) :
    Result (core.result.Result (solana_account_view.Ref (Slice Std.U8))
      solana_program_error.ProgramError) :=
  if acct.canBorrow then
    .ok (core.result.Result.Ok acct.data)
  else
    .ok (core.result.Result.Err solana_program_error.ProgramError.AccountBorrowFailed)

/-- Model of `<Ref<'_, T> as Deref>::deref(&self) -> &T`. -/
def solana_account_view.Ref.Insts.CoreOpsDerefDeref.deref {T : Type _}
    (r : solana_account_view.Ref T) : Result T :=
  .ok r
