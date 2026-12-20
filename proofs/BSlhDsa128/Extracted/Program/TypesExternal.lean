import Aeneas
import BSlhDsa128.Extracted.Types

/-! # External types for the extracted Solana program (`program/src/lib.rs`)

Models the three Pinocchio / `solana-account-view` types that `program/src/lib.rs` receives from the
SVM runtime (`InstructionContext`, `AccountView`, `Ref`), while reusing `b_slh_dsa_128.Params`
directly from `BSlhDsa128.Extracted.Types`.

- `solana_account_view.AccountView` holds the account's byte slice `data` and a boolean `canBorrow`
  indicating whether an immutable data borrow succeeds (matching `AccountView::try_borrow` in
  `solana-account-view 1.0.0`).
- `solana_account_view.Ref T` is modeled as `T` (its `Deref` target).
- `pinocchio.entrypoint.lazy.AccountItem` is either a non-duplicate account or a duplicate account
  index `U8`.
- `pinocchio.entrypoint.lazy.InstructionContext` holds the remaining accounts list (bounded by
  `U64.max`, matching Pinocchio's `remaining : u64`) and the instruction data slice `data`.

That Pinocchio's `lazy_program_entrypoint!` and `InstructionContext` deserialize the SVM input
buffer according to this model is trusted, not proved. -/

open Aeneas Aeneas.Std

set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-- Model of `solana_account_view::AccountView`. -/
structure solana_account_view.AccountView where
  data : Slice Std.U8
  canBorrow : Bool := true

/-- Model of `solana_account_view::Ref<'_, T>`. -/
abbrev solana_account_view.Ref (T : Type _) : Type _ := T

/-- One entry in an instruction's remaining account list: either an `AccountView` or a duplicated
account index (`MaybeAccount::Duplicated`). -/
inductive pinocchio.entrypoint.lazy.AccountItem where
  | account : solana_account_view.AccountView → pinocchio.entrypoint.lazy.AccountItem
  | duplicated : Std.U8 → pinocchio.entrypoint.lazy.AccountItem

/-- Model of `pinocchio::entrypoint::lazy::InstructionContext`. -/
structure pinocchio.entrypoint.lazy.InstructionContext where
  accounts : List pinocchio.entrypoint.lazy.AccountItem
  data : Slice Std.U8
  accounts_le : accounts.length ≤ U64.max
