import BSlhDsa128.Extracted.Program.Funs
import BSlhDsa128.Refine.Security

/-! # Refinement of the Solana verification program (`program/src/lib.rs`)

Proves total correctness and exact equivalence with SPEC "Solana program" and `BSlhDsa128.verify`
(for `B_SLH_DSA_128`) for the translated Solana program `b_slh_dsa_128_program.process`,
`b_slh_dsa_128_program.dispatch`, and `b_slh_dsa_128_program.verify_set`, under every
`[BSlhDsa128.HashModel]` and on every `InstructionContext` (every instruction byte slice and every
account list):

- `specParseInline` / `specParseStaged` and their exact byte-layout characterizations
  (`specParseInline_eq_some_iff`, `specParseStaged_eq_some_iff`):
  inline `len(ctx) (1) ∥ ctx ∥ pk (32) ∥ msg (32) ∥ sig` (no set byte),
  staged `len(ctx) (1) ∥ ctx ∥ pk (32) ∥ msg (32)` with `sig` in the single account.
- `verify_set_refines` and `dispatch_refines`: total correctness of `verify_set` and `dispatch`
  against `BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128` (returning `Ok ()` on acceptance and
  `Err (Custom 1)` on rejection).
- `process_refines`: for every `InstructionContext`, `b_slh_dsa_128_program.process context`
  terminates without panic, parses according to `parseProgramIx`, and returns `Ok ()` when valid and
  accepted, `Err (Custom 1)` when validly parsed and rejected by verification, and the exact
  `ProgramError` (`InvalidInstructionData` or `AccountBorrowFailed`) otherwise.
- `process_refines_rust_verify`: connects `process` directly to `runRustVerify b_slh_dsa_128.sets.B_SLH_DSA_128`
  (the extracted Rust verifier).
- `process_ok_iff`, `process_inline_ok_iff`, `process_staged_ok_iff`,
  `process_duplicated_rejects`, `process_many_accounts_rejects`: top-level characterizations for
  inline, staged, duplicated-account, and multi-account calls. -/

open Aeneas Aeneas.Std Result WP
open b_slh_dsa_128_program

set_option linter.concreteInstances false

namespace BSlhDsa128.Refine

/-! ### 1. SPEC "Solana program" instruction layout -/

/-- Parsed fields of a Solana verification instruction (no set byte; message is 32 bytes). -/
structure ParsedProgramIx where
  ctx : Bytes
  pk : Bytes
  msg : Bytes
  sig : Bytes
  deriving DecidableEq

/-- SPEC inline instruction parser (0 accounts):
`len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32) ∥ signature`. -/
def specParseInline (data : Bytes) : Option ParsedProgramIx :=
  match data with
  | [] => none
  | b0 :: rest =>
    let n := b0.toNat
    if 64 + n ≤ rest.length then
      some ⟨rest.take n, (rest.drop n).take 32, (rest.drop (n + 32)).take 32, rest.drop (n + 64)⟩
    else
      none

/-- SPEC staged instruction parser (1 account carrying the signature):
`len(ctx) (1) ∥ ctx ∥ public key (32) ∥ message (32)` with exact length `65 + len(ctx)`. -/
def specParseStaged (data sigAcct : Bytes) : Option ParsedProgramIx :=
  match data with
  | [] => none
  | b0 :: rest =>
    let n := b0.toNat
    if rest.length = 64 + n then
      some ⟨rest.take n, (rest.drop n).take 32, (rest.drop (n + 32)).take 32, sigAcct⟩
    else
      none

/-- Full instruction-context parser matching `program/src/lib.rs` and SPEC "Solana program":
- 0 accounts: inline layout (`InvalidInstructionData` if malformed);
- 1 non-duplicated account: staged layout (`InvalidInstructionData` if malformed,
  `AccountBorrowFailed` if `canBorrow = false`);
- 1 duplicated account or `≥ 2` accounts: `InvalidInstructionData`. -/
def parseProgramIx (context : pinocchio.entrypoint.lazy.InstructionContext) :
    Except solana_program_error.ProgramError ParsedProgramIx :=
  match context.accounts with
  | [] =>
    match specParseInline (b_slh_dsa_128.toBytes context.data.val) with
    | some ix => .ok ix
    | none => .error solana_program_error.ProgramError.InvalidInstructionData
  | [.account acct] =>
    match specParseStaged (b_slh_dsa_128.toBytes context.data.val) (b_slh_dsa_128.toBytes acct.data.val) with
    | some ix =>
      if acct.canBorrow then .ok ix
      else .error solana_program_error.ProgramError.AccountBorrowFailed
    | none => .error solana_program_error.ProgramError.InvalidInstructionData
  | [.duplicated _] => .error solana_program_error.ProgramError.InvalidInstructionData
  | _ :: _ :: _ => .error solana_program_error.ProgramError.InvalidInstructionData

private theorem uint8_ofNat_toNat_of_le {n : Nat} (hn : n ≤ 255) :
    (UInt8.ofNat n).toNat = n := by
  have hlt : n < 256 := by omega
  change n % 256 = n
  exact Nat.mod_eq_of_lt hlt

/-- Exact round-trip characterization of `specParseInline`: it returns `some ix` if and only if
`ctx.length ≤ 255`, `pk.length = 32`, `msg.length = 32`, and
`data = [len(ctx)] ++ ctx ++ pk ++ msg ++ sig`. -/
theorem specParseInline_eq_some_iff (data : Bytes) (ix : ParsedProgramIx) :
    specParseInline data = some ix ↔
      ix.ctx.length ≤ 255 ∧ ix.pk.length = 32 ∧ ix.msg.length = 32 ∧
      data = [UInt8.ofNat ix.ctx.length] ++ ix.ctx ++ ix.pk ++ ix.msg ++ ix.sig := by
  constructor
  · intro h
    cases data with
    | nil => simp [specParseInline] at h
    | cons b0 rest =>
      simp only [specParseInline] at h
      split at h
      · rename_i hlen
        simp only [Option.some.injEq] at h
        subst h
        have hb0 : b0.toNat ≤ 255 := Nat.lt_succ_iff.mp b0.toNat_lt
        have hctx : (rest.take b0.toNat).length = b0.toNat := by simp; omega
        have hctx_le : (rest.take b0.toNat).length ≤ 255 := by rw [hctx]; exact hb0
        have hpk : ((rest.drop b0.toNat).take 32).length = 32 := by simp; omega
        have hmsg : ((rest.drop (b0.toNat + 32)).take 32).length = 32 := by simp; omega
        refine ⟨hctx_le, hpk, hmsg, ?_⟩
        have hb0_eq : UInt8.ofNat (rest.take b0.toNat).length = b0 := by
          rw [hctx]; exact UInt8.ofNat_toNat
        rw [hb0_eq]
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
        have h1 : rest.drop (b0.toNat + 32) = (rest.drop b0.toNat).drop 32 := by
          rw [List.drop_drop]
        have h2 : rest.drop (b0.toNat + 64) = ((rest.drop b0.toNat).drop 32).drop 32 := by
          rw [List.drop_drop, List.drop_drop]
        rw [h1, h2, List.append_assoc, List.append_assoc, List.take_append_drop,
          List.take_append_drop, List.take_append_drop]
      · cases h
  · rintro ⟨hctx, hpk, hmsg, rfl⟩
    simp only [List.cons_append, List.nil_append, specParseInline]
    have hlen : (UInt8.ofNat ix.ctx.length).toNat = ix.ctx.length := uint8_ofNat_toNat_of_le hctx
    rw [hlen]
    have hge : 64 + ix.ctx.length ≤ (ix.ctx ++ ix.pk ++ ix.msg ++ ix.sig).length := by
      simp [hpk, hmsg]; omega
    rw [ite_eq_left hge]
    congr 1
    cases ix with
    | mk ctx pk msg sig =>
      simp only [List.append_assoc]
      congr 1
      · rw [List.take_left' rfl]
      · rw [List.drop_left' rfl, List.take_left' hpk]
      · rw [← List.drop_drop, List.drop_left' rfl, List.drop_left' hpk, List.take_left' hmsg]
      · have h64 : ctx.length + 64 = (ctx.length + 32) + 32 := by omega
        rw [h64, ← List.drop_drop, ← List.drop_drop, List.drop_left' rfl,
          List.drop_left' hpk, List.drop_left' hmsg]

/-- Exact round-trip characterization of `specParseStaged`: it returns `some ix` if and only if
`ctx.length ≤ 255`, `pk.length = 32`, `msg.length = 32`, `sig = sigAcct`, and
`data = [len(ctx)] ++ ctx ++ pk ++ msg`. -/
theorem specParseStaged_eq_some_iff (data sigAcct : Bytes) (ix : ParsedProgramIx) :
    specParseStaged data sigAcct = some ix ↔
      ix.ctx.length ≤ 255 ∧ ix.pk.length = 32 ∧ ix.msg.length = 32 ∧ ix.sig = sigAcct ∧
      data = [UInt8.ofNat ix.ctx.length] ++ ix.ctx ++ ix.pk ++ ix.msg := by
  constructor
  · intro h
    cases data with
    | nil => simp [specParseStaged] at h
    | cons b0 rest =>
      simp only [specParseStaged] at h
      split at h
      · rename_i hlen
        simp only [Option.some.injEq] at h
        subst h
        have hb0 : b0.toNat ≤ 255 := Nat.lt_succ_iff.mp b0.toNat_lt
        have hctx : (rest.take b0.toNat).length = b0.toNat := by simp; omega
        have hctx_le : (rest.take b0.toNat).length ≤ 255 := by rw [hctx]; exact hb0
        have hpk : ((rest.drop b0.toNat).take 32).length = 32 := by simp; omega
        have hmsg : ((rest.drop (b0.toNat + 32)).take 32).length = 32 := by simp; omega
        refine ⟨hctx_le, hpk, hmsg, rfl, ?_⟩
        have hb0_eq : UInt8.ofNat (rest.take b0.toNat).length = b0 := by
          rw [hctx]; exact UInt8.ofNat_toNat
        rw [hb0_eq]
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
        have h1 : rest.drop (b0.toNat + 32) = (rest.drop b0.toNat).drop 32 := by
          rw [List.drop_drop]
        have htail : ((rest.drop b0.toNat).drop 32).drop 32 = [] := by
          rw [List.drop_eq_nil_iff]; simp; omega
        rw [h1, List.append_assoc, ← List.append_nil (((rest.drop b0.toNat).drop 32).take 32),
          ← htail, List.take_append_drop, List.take_append_drop, List.take_append_drop]
      · cases h
  · rintro ⟨hctx, hpk, hmsg, hsig, rfl⟩
    simp only [List.cons_append, List.nil_append, specParseStaged]
    have hlen : (UInt8.ofNat ix.ctx.length).toNat = ix.ctx.length := uint8_ofNat_toNat_of_le hctx
    rw [hlen]
    have heq : (ix.ctx ++ ix.pk ++ ix.msg).length = 64 + ix.ctx.length := by
      simp [hpk, hmsg]; omega
    rw [ite_eq_left heq]
    congr 1
    cases ix with
    | mk ctx pk msg sig =>
      dsimp only at hctx hpk hmsg hsig
      subst hsig
      simp only [List.append_assoc]
      congr 1
      · rw [List.take_left' rfl]
      · rw [List.drop_left' rfl, List.take_left' hpk]
      · rw [← List.drop_drop, List.drop_left' rfl, List.drop_left' hpk,
          List.take_of_length_le (by omega)]

/-! ### 2. Slice/array Aeneas helpers -/

private theorem array_index_rangeTo_spec {T : Type _} {N : Usize}
    (a : Array T N) (r : core.ops.range.RangeTo Usize) (h : r.end ≤ N) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a r
    ⦃ (s : Slice T) => s.val = a.val.take r.end ∧ s.length = r.end.val ⦄ := by
  simp only [Array.index_SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have hle : r.end.val ≤ a.to_slice.length := by simp [Array.to_slice, Slice.length]; scalar_tac
  rw [ite_eq_left hle]
  simp only [spec_ok, List.slice, List.drop_zero, Nat.sub_zero, Slice.from_val,
    Array.to_slice, Slice.length]
  refine ⟨trivial, ?_⟩
  rw [List.length_take]
  have ha : a.val.length = N.val := a.property
  scalar_tac

private theorem array_index_rangeFrom_spec' {T : Type _} {N : Usize}
    (a : Array T N) (r : core.ops.range.RangeFrom Usize) (h : r.start ≤ N) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a r
    ⦃ (s : Slice T) => s.val = a.val.drop r.start ∧ s.length = N.val - r.start.val ⦄ := by
  simp only [Array.index_SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.drop, show (r.start : Usize) ≤ a.to_slice.length from by simp [Array.to_slice, Slice.length]; scalar_tac]
  simp [Array.to_slice, Slice.length]

private theorem slice_index_range_spec {T : Type _} (s : Slice T)
    (r : core.ops.range.Range Usize) (h1 : r.start.val ≤ r.end.val) (h2 : r.end.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s r
    ⦃ (out : Slice T) => out.val = (s.val.drop r.start.val).take (r.end.val - r.start.val) ∧
      out.length = r.end.val - r.start.val ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hcond : r.start ≤ r.end ∧ r.end.val ≤ s.length := ⟨by scalar_tac, h2⟩
  rw [ite_eq_left hcond]
  simp only [spec_ok, List.slice, Slice.from_val, Slice.length]
  refine ⟨trivial, ?_⟩
  rw [List.length_take, List.length_drop]
  have hlen : s.val.length = s.length := rfl
  omega

private theorem slice_index_rangeFrom_spec {T : Type _} (s : Slice T)
    (r : core.ops.range.RangeFrom Usize) (h : r.start.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s r
    ⦃ (out : Slice T) => out.val = s.val.drop r.start.val ∧ out.length = s.length - r.start.val ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [ite_eq_left h]
  simp only [spec_ok, Slice.drop, Slice.from_val, Slice.length]
  refine ⟨trivial, ?_⟩
  rw [List.length_drop]

private theorem result_unwrap_ok_spec {T E : Type _} (inst : core.fmt.Debug E) (v : T) :
    core.result.Result.unwrap inst (core.result.Result.Ok v) ⦃ x => x = v ⦄ := by
  simp [core.result.Result.unwrap, spec_ok]

private theorem toBytes_take (xs : List U8) (n : Nat) :
    b_slh_dsa_128.toBytes (xs.take n) = (b_slh_dsa_128.toBytes xs).take n := by
  simp [b_slh_dsa_128.toBytes]

private theorem toBytes_drop (xs : List U8) (n : Nat) :
    b_slh_dsa_128.toBytes (xs.drop n) = (b_slh_dsa_128.toBytes xs).drop n := by
  simp [b_slh_dsa_128.toBytes]

/-! ### 3. Refinement of `verify_set` and `dispatch` -/

/-- `verify_set` never panics and returns `BSlhDsa128.verify B_SLH_DSA_128` on `pk_msg[..32]`,
`ctx`, `pk_msg[32..]`, and `sig`. -/
theorem verify_set_refines [HashModel] (pk_msg : Array Std.U8 64#usize)
    (ctx sig : Slice Std.U8) :
    b_slh_dsa_128_program.verify_set pk_msg ctx sig ⦃ b =>
      b = BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128
        (b_slh_dsa_128.toBytes (pk_msg.val.take 32))
        (b_slh_dsa_128.toBytes ctx.val)
        (b_slh_dsa_128.toBytes (pk_msg.val.drop 32))
        (b_slh_dsa_128.toBytes sig.val) ⦄ := by
  unfold b_slh_dsa_128_program.verify_set
  apply spec_bind (array_index_rangeTo_spec pk_msg { «end» := 32#usize } (by decide))
  intro s ⟨hs_val, hs_len⟩
  apply spec_bind (tryFromShared_spec 32#usize s hs_len)
  intro r hr
  rw [hr]
  apply spec_bind (result_unwrap_ok_spec core.fmt.DebugTryFromSliceError _)
  intro pk hpk
  rw [hpk]
  apply spec_bind sets_B_SLH_DSA_128_spec
  intro p ⟨hp_can, hp_spec⟩
  apply spec_bind (array_index_rangeFrom_spec' pk_msg { start := 32#usize } (by decide))
  intro s1 ⟨hs1_val, _⟩
  apply spec_mono (verify_refines_valid p _ ctx s1 sig hp_can)
  intro b hb
  rw [hb, hp_spec, Array.from_val, hs_val, hs1_val]
  rfl

/-- `dispatch` never panics and returns `Ok ()` iff `BSlhDsa128.verify B_SLH_DSA_128` accepts,
otherwise `Err (ProgramError.Custom 1)`. -/
theorem dispatch_refines [HashModel] (pk_msg : Array Std.U8 64#usize)
    (ctx sig : Slice Std.U8) :
    b_slh_dsa_128_program.dispatch pk_msg ctx sig ⦃ r =>
      r = if BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128
            (b_slh_dsa_128.toBytes (pk_msg.val.take 32))
            (b_slh_dsa_128.toBytes ctx.val)
            (b_slh_dsa_128.toBytes (pk_msg.val.drop 32))
            (b_slh_dsa_128.toBytes sig.val)
          then core.result.Result.Ok ()
          else core.result.Result.Err (solana_program_error.ProgramError.Custom 1#u32) ⦄ := by
  unfold b_slh_dsa_128_program.dispatch
  apply spec_bind (verify_set_refines pk_msg ctx sig)
  intro b hb
  rw [hb]
  split <;> simp [spec_ok, b_slh_dsa_128_program.INVALID_SIGNATURE]

/-! ### 4. Refinement of `process` on every `InstructionContext` -/

private theorem head_fields_of_cons {val : Slice Std.U8} {b0 : U8} {rest : List U8}
    (hcons : val.val = b0 :: rest) :
    let head := 65 + b0.val
    let i5 := 1 + b0.val
    let ctxBytes := b_slh_dsa_128.toBytes ((val.val.drop 1).take (i5 - 1))
    let pkMsgRaw := (val.val.drop i5).take (head - i5)
    let pkBytes := b_slh_dsa_128.toBytes (pkMsgRaw.take 32)
    let msgBytes := b_slh_dsa_128.toBytes (pkMsgRaw.drop 32)
    let sigBytes := b_slh_dsa_128.toBytes (val.val.drop head)
    let restBytes := b_slh_dsa_128.toBytes rest
    ctxBytes = restBytes.take b0.val ∧
    pkBytes = (restBytes.drop b0.val).take 32 ∧
    msgBytes = (restBytes.drop (b0.val + 32)).take 32 ∧
    sigBytes = restBytes.drop (b0.val + 64) := by
  dsimp only
  have hdiff : 65 + b0.val - (1 + b0.val) = 64 := by omega
  have hctx : (val.val.drop 1).take (1 + b0.val - 1) = rest.take b0.val := by
    rw [hcons]; simp
  have hpkMsg : (val.val.drop (1 + b0.val)).take 64 = (rest.drop b0.val).take 64 := by
    rw [hcons, show 1 + b0.val = b0.val + 1 by omega, List.drop_succ_cons]
  have hpk : ((rest.drop b0.val).take 64).take 32 = (rest.drop b0.val).take 32 := by
    rw [List.take_take, show min 32 64 = 32 by decide]
  have hmsg : ((rest.drop b0.val).take 64).drop 32 = (rest.drop (b0.val + 32)).take 32 := by
    rw [List.drop_take, List.drop_drop]
  have hsig : val.val.drop (65 + b0.val) = rest.drop (b0.val + 64) := by
    rw [hcons, show 65 + b0.val = (b0.val + 64) + 1 by omega, List.drop_succ_cons]
  rw [hdiff, hctx, hpkMsg, hpk, hmsg, hsig]
  refine ⟨toBytes_take rest b0.val, ?_, ?_, toBytes_drop rest (b0.val + 64)⟩
  · rw [toBytes_take, toBytes_drop]
  · rw [toBytes_take, toBytes_drop]

private theorem u8_toNat_eq_val (b : U8) : (UInt8.ofBitVec b.bv).toNat = b.val := rfl

private theorem usize_max_ge_320 : 320 ≤ Usize.max := by scalar_tac

private theorem remaining_spec (context : pinocchio.entrypoint.lazy.InstructionContext) :
    pinocchio.entrypoint.lazy.InstructionContext.remaining context ⦃ i =>
      i.val = context.accounts.length ⦄ := by
  simp [pinocchio.entrypoint.lazy.InstructionContext.remaining, spec_ok]

private theorem instruction_data_empty_spec (data : Slice Std.U8) (hle : ([] : List pinocchio.entrypoint.lazy.AccountItem).length ≤ U64.max) :
    pinocchio.entrypoint.lazy.InstructionContext.instruction_data ⟨[], data, hle⟩ ⦃ r =>
      r = core.result.Result.Ok data ⦄ := by
  simp [pinocchio.entrypoint.lazy.InstructionContext.instruction_data, spec_ok]

private theorem next_account_acct_spec (acct : solana_account_view.AccountView) (data : Slice Std.U8)
    (hle : ([pinocchio.entrypoint.lazy.AccountItem.account acct]).length ≤ U64.max) :
    pinocchio.entrypoint.lazy.InstructionContext.next_account ⟨[.account acct], data, hle⟩ ⦃ p =>
      p.1 = core.result.Result.Ok (pinocchio.entrypoint.lazy.MaybeAccount.Account acct) ∧
      p.2.accounts = [] ∧ p.2.data = data ⦄ := by
  simp [pinocchio.entrypoint.lazy.InstructionContext.next_account, spec_ok]

private theorem next_account_dup_spec (idx : Std.U8) (data : Slice Std.U8)
    (hle : ([pinocchio.entrypoint.lazy.AccountItem.duplicated idx]).length ≤ U64.max) :
    pinocchio.entrypoint.lazy.InstructionContext.next_account ⟨[.duplicated idx], data, hle⟩ ⦃ p =>
      p.1 = core.result.Result.Ok (pinocchio.entrypoint.lazy.MaybeAccount.Duplicated idx) ⦄ := by
  simp [pinocchio.entrypoint.lazy.InstructionContext.next_account, spec_ok]

private theorem branch_ok_spec {T E : Type _} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) ⦃ cf =>
      cf = core.ops.control_flow.ControlFlow.Continue v ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTry.branch, spec_ok]

private theorem branch_err_spec {T E : Type _} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) ⦃ cf =>
      cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTry.branch, spec_ok]

private theorem try_borrow_true_spec (acct : solana_account_view.AccountView) (h : acct.canBorrow = true) :
    solana_account_view.AccountView.try_borrow acct ⦃ r =>
      r = core.result.Result.Ok acct.data ⦄ := by
  simp [solana_account_view.AccountView.try_borrow, h, spec_ok]

private theorem try_borrow_false_spec (acct : solana_account_view.AccountView) (h : acct.canBorrow = false) :
    solana_account_view.AccountView.try_borrow acct ⦃ r =>
      r = core.result.Result.Err solana_program_error.ProgramError.AccountBorrowFailed ⦄ := by
  simp [solana_account_view.AccountView.try_borrow, h, spec_ok]

private theorem deref_spec {T : Type _} (r : solana_account_view.Ref T) :
    solana_account_view.Ref.Insts.CoreOpsDerefDeref.deref r ⦃ x => x = r ⦄ := by
  simp [solana_account_view.Ref.Insts.CoreOpsDerefDeref.deref, spec_ok]

private theorem from_residual_same_spec {T E : Type _} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (core.result.Result.Err e) ⦃ r =>
      r = core.result.Result.Err e ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, spec_ok]

private theorem slice_index0_spec (data : Slice Std.U8) (b0 : U8) (rest : List U8)
    (hval : data.val = b0 :: rest) :
    Slice.index_usize data 0#usize ⦃ x => x = b0 ⦄ := by
  simp [Slice.index_usize, hval, spec_ok]

private theorem lift_cast_u8_spec (b0 : U8) :
    lift (UScalar.cast .Usize b0) ⦃ x => x.val = b0.val ⦄ := by
  have hb0 : b0.val ≤ 255 := Nat.lt_succ_iff.mp (by scalar_tac)
  have hU := usize_max_ge_320
  simp only [lift, spec_ok]
  scalar_tac

/-- **Main refinement of `program/src/lib.rs`**: for every `[HashModel]` and every
`InstructionContext`, `b_slh_dsa_128_program.process context` terminates without panic and returns:
- `Err err` whenever `parseProgramIx context = .error err` (`InvalidInstructionData` or
  `AccountBorrowFailed`),
- `Ok ()` when `parseProgramIx context = .ok ix` and `BSlhDsa128.verify B_SLH_DSA_128` accepts,
- `Err (Custom 1)` when `parseProgramIx context = .ok ix` and `BSlhDsa128.verify B_SLH_DSA_128`
  rejects. -/
theorem process_refines [HashModel] (context : pinocchio.entrypoint.lazy.InstructionContext) :
    b_slh_dsa_128_program.process context ⦃ r =>
      r = match parseProgramIx context with
        | .error err => core.result.Result.Err err
        | .ok ix =>
          if BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128 ix.pk ix.ctx ix.msg ix.sig then
            core.result.Result.Ok ()
          else
            core.result.Result.Err (solana_program_error.ProgramError.Custom 1#u32) ⦄ := by
  rcases context with ⟨accounts, data, hle⟩
  unfold b_slh_dsa_128_program.process
  apply spec_bind (remaining_spec ⟨accounts, data, hle⟩)
  intro i hi
  split
  · -- Branch `0#uscalar`: must have `accounts = []`
    cases accounts with
    | cons _ _ =>
      have h0 : (0 : Nat) = _ := hi
      simp at h0
    | nil =>
      apply spec_bind (instruction_data_empty_spec data hle)
      intro r hr; subst hr
      apply spec_bind (branch_ok_spec data)
      intro cf hcf; subst hcf
      dsimp only
      by_cases hlt65 : data.len < 65#usize
      · rw [ite_eq_left hlt65]
        have hlen_lt : data.length < 65 := by
          simpa [UScalar.lt_equiv, Slice.len] using hlt65
        have hparse : parseProgramIx ⟨[], data, hle⟩ =
            .error solana_program_error.ProgramError.InvalidInstructionData := by
          unfold parseProgramIx specParseInline
          cases hval : data.val with
          | nil => simp [b_slh_dsa_128.toBytes]
          | cons b0 rest =>
            simp only [b_slh_dsa_128.toBytes, List.map_cons]
            have hrl : rest.length < 64 := by
              have hl : data.val.length = data.length := rfl
              rw [hval] at hl; simp only [List.length_cons] at hl; omega
            have hnot : ¬ 64 + (UInt8.ofBitVec b0.bv).toNat ≤ (rest.map fun b => UInt8.ofBitVec b.bv).length := by
              simp; omega
            rw [ite_eq_right hnot]
        rw [hparse, spec_ok]
      · rw [ite_eq_right hlt65]
        have hge65 : 65 ≤ data.length := by
          have : ¬ data.len.val < 65 := by simpa [UScalar.lt_equiv] using hlt65
          have hl : data.len.val = data.length := by simp [Slice.len]
          omega
        cases hval : data.val with
        | nil =>
          have hl : data.val.length = data.length := rfl
          rw [hval] at hl; simp only [List.length_nil] at hl; omega
        | cons b0 rest =>
          apply spec_bind (slice_index0_spec data b0 rest hval)
          intro i2 hi2; subst i2
          apply spec_bind (lift_cast_u8_spec b0)
          intro i3 hi3
          have hadd : (65#usize + i3) ⦃ head => head.val = 65 + b0.val ⦄ := by
            have hb0 : b0.val ≤ 255 := Nat.lt_succ_iff.mp (by scalar_tac)
            have hU := usize_max_ge_320
            step; scalar_tac
          apply spec_bind hadd
          intro head hhead_val
          by_cases hltH : data.len < head
          · rw [ite_eq_left hltH]
            have hlen_lt : data.length < 65 + b0.val := by
              have : data.len.val < head.val := by simpa [UScalar.lt_equiv] using hltH
              have hl : data.len.val = data.length := by simp [Slice.len]
              omega
            have hparse : parseProgramIx ⟨[], data, hle⟩ =
                .error solana_program_error.ProgramError.InvalidInstructionData := by
              unfold parseProgramIx specParseInline
              rw [hval]
              simp only [b_slh_dsa_128.toBytes, List.map_cons, u8_toNat_eq_val]
              have hnot : ¬ 64 + b0.val ≤ (rest.map fun b => UInt8.ofBitVec b.bv).length := by
                have hl : data.val.length = data.length := rfl
                rw [hval] at hl; simp only [List.length_cons] at hl; simp only [List.length_map]; omega
              rw [ite_eq_right hnot]
            rw [hparse, spec_ok]
          · rw [ite_eq_right hltH]
            have hgeH : 65 + b0.val ≤ data.length := by
              have : ¬ data.len.val < head.val := by simpa [UScalar.lt_equiv] using hltH
              have hl : data.len.val = data.length := by simp [Slice.len]
              omega
            rw [ite_eq_right (show ¬ core.option.Option.is_some (none : Option solana_account_view.AccountView) = true by decide)]
            have hsub : (head - 64#usize) ⦃ i5 => i5.val = 1 + b0.val ⦄ := by
              step; omega
            apply spec_bind hsub
            intro i5 hi5_val
            apply spec_bind (slice_index_range_spec data { start := 1#usize, «end» := i5 }
              (by dsimp only; change 1 ≤ i5.val; omega)
              (by dsimp only; omega))
            intro ctxS ⟨hctx_val, _⟩
            apply spec_bind (slice_index_range_spec data { start := i5, «end» := head }
              (by dsimp only; omega) (by dsimp only; omega))
            intro sS ⟨hs_val, hs_len⟩
            have hs_len64 : sS.length = (64#usize).val := by simp [hs_len]; omega
            apply spec_bind (tryFromShared_spec 64#usize sS hs_len64)
            intro r1 hr1
            rw [hr1]
            apply spec_bind (result_unwrap_ok_spec core.fmt.DebugTryFromSliceError _)
            intro pk_msg hpk_msg
            rw [hpk_msg]
            apply spec_bind (slice_index_rangeFrom_spec data { start := head } (by dsimp only; omega))
            intro sigS ⟨hsig_val, _⟩
            apply spec_mono (dispatch_refines _ ctxS sigS)
            intro res hres
            rw [hres]
            have hfields := head_fields_of_cons hval
            have hparse : parseProgramIx ⟨[], data, hle⟩ =
                .ok ⟨(b_slh_dsa_128.toBytes rest).take b0.val,
                     ((b_slh_dsa_128.toBytes rest).drop b0.val).take 32,
                     ((b_slh_dsa_128.toBytes rest).drop (b0.val + 32)).take 32,
                     (b_slh_dsa_128.toBytes rest).drop (b0.val + 64)⟩ := by
              unfold parseProgramIx specParseInline
              rw [hval]
              simp only [b_slh_dsa_128.toBytes, List.map_cons, u8_toNat_eq_val]
              have hge' : 64 + b0.val ≤ (rest.map fun b => UInt8.ofBitVec b.bv).length := by
                have hl : data.val.length = data.length := rfl
                rw [hval] at hl; simp only [List.length_cons] at hl; simp only [List.length_map]; omega
              rw [ite_eq_left hge']
            rw [hparse]
            dsimp only at hfields ⊢
            have hctx_eq : b_slh_dsa_128.toBytes ctxS.val = (b_slh_dsa_128.toBytes rest).take b0.val := by
              rw [hctx_val]; dsimp only; rw [hi5_val]; simpa using hfields.1
            have hpk_eq : b_slh_dsa_128.toBytes ((Array.from sS.val hs_len64).val.take 32) =
                ((b_slh_dsa_128.toBytes rest).drop b0.val).take 32 := by
              rw [Array.from_val, hs_val]; dsimp only; rw [hi5_val, hhead_val]; exact hfields.2.1
            have hmsg_eq : b_slh_dsa_128.toBytes ((Array.from sS.val hs_len64).val.drop 32) =
                ((b_slh_dsa_128.toBytes rest).drop (b0.val + 32)).take 32 := by
              rw [Array.from_val, hs_val]; dsimp only; rw [hi5_val, hhead_val]; exact hfields.2.2.1
            have hsig_eq : b_slh_dsa_128.toBytes sigS.val =
                (b_slh_dsa_128.toBytes rest).drop (b0.val + 64) := by
              rw [hsig_val]; dsimp only; rw [hhead_val]; exact hfields.2.2.2
            rw [hctx_eq, hpk_eq, hmsg_eq, hsig_eq]
  · -- Branch `1#uscalar`: must have `accounts = [a0]`
    cases accounts with
    | nil =>
      have h1 : (1 : Nat) = 0 := hi
      cases h1
    | cons a0 restAccts =>
      cases restAccts with
      | cons _ _ =>
        have h1 : (1 : Nat) = _ := hi
        simp at h1
      | nil =>
        cases a0 with
        | duplicated idx =>
          apply spec_bind (next_account_dup_spec idx data hle)
          rintro ⟨r, ctx1⟩ hr
          dsimp only at hr; subst hr
          apply spec_bind (branch_ok_spec _)
          intro cf hcf; subst hcf
          simp [parseProgramIx, spec_ok]
        | account acct =>
          apply spec_bind (next_account_acct_spec acct data hle)
          rintro ⟨r, ⟨accts1, data1, hle1⟩⟩ ⟨hr, haccts1, hdata1⟩
          dsimp only at hr haccts1 hdata1; subst hr; subst accts1; subst data1
          apply spec_bind (branch_ok_spec _)
          intro cf hcf; subst hcf
          dsimp only
          apply spec_bind (instruction_data_empty_spec data hle1)
          intro r1 hr1; subst hr1
          apply spec_bind (branch_ok_spec data)
          intro cf1 hcf1; subst hcf1
          dsimp only
          by_cases hlt65 : data.len < 65#usize
          · rw [ite_eq_left hlt65]
            have hlen_lt : data.length < 65 := by
              simpa [UScalar.lt_equiv, Slice.len] using hlt65
            have hparse : parseProgramIx ⟨[.account acct], data, hle⟩ =
                .error solana_program_error.ProgramError.InvalidInstructionData := by
              unfold parseProgramIx specParseStaged
              cases hval : data.val with
              | nil => simp [b_slh_dsa_128.toBytes]
              | cons b0 rest =>
                simp only [b_slh_dsa_128.toBytes, List.map_cons]
                have hrl : rest.length < 64 := by
                  have hl : data.val.length = data.length := rfl
                  rw [hval] at hl; simp only [List.length_cons] at hl; omega
                have hne : (rest.map fun b => UInt8.ofBitVec b.bv).length ≠ 64 + (UInt8.ofBitVec b0.bv).toNat := by
                  simp; omega
                rw [ite_eq_right hne]
            rw [hparse, spec_ok]
          · rw [ite_eq_right hlt65]
            have hge65 : 65 ≤ data.length := by
              have : ¬ data.len.val < 65 := by simpa [UScalar.lt_equiv] using hlt65
              have hl : data.len.val = data.length := by simp [Slice.len]
              omega
            cases hval : data.val with
            | nil =>
              have hl : data.val.length = data.length := rfl
              rw [hval] at hl; simp only [List.length_nil] at hl; omega
            | cons b0 rest =>
              apply spec_bind (slice_index0_spec data b0 rest hval)
              intro i2 hi2; subst i2
              apply spec_bind (lift_cast_u8_spec b0)
              intro i3 hi3
              have hadd : (65#usize + i3) ⦃ head => head.val = 65 + b0.val ⦄ := by
                have hb0 : b0.val ≤ 255 := Nat.lt_succ_iff.mp (by scalar_tac)
                have hU := usize_max_ge_320
                step; scalar_tac
              apply spec_bind hadd
              intro head hhead_val
              by_cases hltH : data.len < head
              · rw [ite_eq_left hltH]
                have hlen_lt : data.length < 65 + b0.val := by
                  have : data.len.val < head.val := by simpa [UScalar.lt_equiv] using hltH
                  have hl : data.len.val = data.length := by simp [Slice.len]
                  omega
                have hparse : parseProgramIx ⟨[.account acct], data, hle⟩ =
                    .error solana_program_error.ProgramError.InvalidInstructionData := by
                  unfold parseProgramIx specParseStaged
                  rw [hval]
                  simp only [b_slh_dsa_128.toBytes, List.map_cons, u8_toNat_eq_val]
                  have hne : (rest.map fun b => UInt8.ofBitVec b.bv).length ≠ 64 + b0.val := by
                    have hl : data.val.length = data.length := rfl
                    rw [hval] at hl; simp only [List.length_cons] at hl; simp only [List.length_map]; omega
                  rw [ite_eq_right hne]
                rw [hparse, spec_ok]
              · rw [ite_eq_right hltH]
                have hgeH : 65 + b0.val ≤ data.length := by
                  have : ¬ data.len.val < head.val := by simpa [UScalar.lt_equiv] using hltH
                  have hl : data.len.val = data.length := by simp [Slice.len]
                  omega
                rw [ite_eq_left (show core.option.Option.is_some (some acct) = true by rfl)]
                by_cases hneH : (data.len != head) = true
                · rw [ite_eq_left hneH]
                  have hlen_ne : data.length ≠ 65 + b0.val := by
                    intro heq
                    have hsame : data.len = head := by
                      apply UScalar.eq_of_val_eq
                      have hl : data.len.val = data.length := by simp [Slice.len]
                      omega
                    simp [hsame] at hneH
                  have hparse : parseProgramIx ⟨[.account acct], data, hle⟩ =
                      .error solana_program_error.ProgramError.InvalidInstructionData := by
                    unfold parseProgramIx specParseStaged
                    rw [hval]
                    simp only [b_slh_dsa_128.toBytes, List.map_cons, u8_toNat_eq_val]
                    have hne : (rest.map fun b => UInt8.ofBitVec b.bv).length ≠ 64 + b0.val := by
                      have hl : data.val.length = data.length := rfl
                      rw [hval] at hl; simp only [List.length_cons] at hl; simp only [List.length_map]; omega
                    rw [ite_eq_right hne]
                  rw [hparse, spec_ok]
                · rw [ite_eq_right hneH]
                  have hlen_eq : data.length = 65 + b0.val := by
                    have heq : data.len = head := by
                      by_contra hne
                      have : (data.len != head) = true := bne_iff_ne.mpr hne
                      exact hneH this
                    have hl : data.len.val = data.length := by simp [Slice.len]
                    rw [← hl, heq, hhead_val]
                  have hsub : (head - 64#usize) ⦃ i6 => i6.val = 1 + b0.val ⦄ := by
                    step; omega
                  apply spec_bind hsub
                  intro i6 hi6_val
                  apply spec_bind (slice_index_range_spec data { start := 1#usize, «end» := i6 }
                    (by dsimp only; change 1 ≤ i6.val; omega)
                    (by dsimp only; omega))
                  intro ctxS ⟨hctx_val, _⟩
                  apply spec_bind (slice_index_range_spec data { start := i6, «end» := head }
                    (by dsimp only; omega) (by dsimp only; omega))
                  intro sS ⟨hs_val, hs_len⟩
                  have hs_len64 : sS.length = (64#usize).val := by simp [hs_len]; omega
                  apply spec_bind (tryFromShared_spec 64#usize sS hs_len64)
                  intro r2 hr2
                  rw [hr2]
                  apply spec_bind (result_unwrap_ok_spec core.fmt.DebugTryFromSliceError _)
                  intro pk_msg hpk_msg
                  rw [hpk_msg]
                  have hstaged_some :
                      specParseStaged (b_slh_dsa_128.toBytes data.val) (b_slh_dsa_128.toBytes acct.data.val) =
                      some ⟨(b_slh_dsa_128.toBytes rest).take b0.val,
                            ((b_slh_dsa_128.toBytes rest).drop b0.val).take 32,
                            ((b_slh_dsa_128.toBytes rest).drop (b0.val + 32)).take 32,
                            b_slh_dsa_128.toBytes acct.data.val⟩ := by
                    unfold specParseStaged
                    rw [hval]
                    simp only [b_slh_dsa_128.toBytes, List.map_cons, u8_toNat_eq_val]
                    have heq' : (rest.map fun b => UInt8.ofBitVec b.bv).length = 64 + b0.val := by
                      have hl : data.val.length = data.length := rfl
                      rw [hval] at hl; simp only [List.length_cons] at hl; simp only [List.length_map]; omega
                    rw [ite_eq_left heq']
                  cases hcb : acct.canBorrow with
                  | false =>
                    apply spec_bind (try_borrow_false_spec acct hcb)
                    intro r3 hr3; subst hr3
                    apply spec_bind (branch_err_spec _)
                    intro cf2 hcf2; subst hcf2
                    dsimp only
                    apply spec_mono (from_residual_same_spec _)
                    intro res hres
                    rw [hres]
                    simp [parseProgramIx, hstaged_some, hcb]
                  | true =>
                    apply spec_bind (try_borrow_true_spec acct hcb)
                    intro r3 hr3; subst hr3
                    apply spec_bind (branch_ok_spec _)
                    intro cf2 hcf2; subst hcf2
                    dsimp only
                    apply spec_bind (deref_spec acct.data)
                    intro s1 hs1; subst hs1
                    apply spec_mono (dispatch_refines _ ctxS acct.data)
                    intro res hres
                    rw [hres]
                    have hfields := head_fields_of_cons hval
                    have hparse : parseProgramIx ⟨[.account acct], data, hle⟩ =
                        .ok ⟨(b_slh_dsa_128.toBytes rest).take b0.val,
                             ((b_slh_dsa_128.toBytes rest).drop b0.val).take 32,
                             ((b_slh_dsa_128.toBytes rest).drop (b0.val + 32)).take 32,
                             b_slh_dsa_128.toBytes acct.data.val⟩ := by
                      simp [parseProgramIx, hstaged_some, hcb]
                    rw [hparse]
                    dsimp only at hfields ⊢
                    have hctx_eq : b_slh_dsa_128.toBytes ctxS.val = (b_slh_dsa_128.toBytes rest).take b0.val := by
                      rw [hctx_val]; dsimp only; rw [hi6_val]; simpa using hfields.1
                    have hpk_eq : b_slh_dsa_128.toBytes ((Array.from sS.val hs_len64).val.take 32) =
                        ((b_slh_dsa_128.toBytes rest).drop b0.val).take 32 := by
                      rw [Array.from_val, hs_val]; dsimp only; rw [hi6_val, hhead_val]; exact hfields.2.1
                    have hmsg_eq : b_slh_dsa_128.toBytes ((Array.from sS.val hs_len64).val.drop 32) =
                        ((b_slh_dsa_128.toBytes rest).drop (b0.val + 32)).take 32 := by
                      rw [Array.from_val, hs_val]; dsimp only; rw [hi6_val, hhead_val]; exact hfields.2.2.1
                    rw [hctx_eq, hpk_eq, hmsg_eq]
  · -- Branch `_`: `i ≠ 0#u64` and `i ≠ 1#u64`, so `accounts.length ≥ 2`
    rename_i x hne0 hne1
    cases accounts with
    | nil =>
      exact absurd (UScalar.eq_of_val_eq hi) hne0
    | cons a0 restAccts =>
      cases restAccts with
      | nil =>
        exact absurd (UScalar.eq_of_val_eq hi) hne1
      | cons a1 rest2 =>
        simp [parseProgramIx, spec_ok]

/-! ### 5. Exact corollaries: Rust `verify`, `BSlhDsa128.verify`, inline, and staged forms -/

private theorem spec_eq_ok_prog {α : Type _} {m : Result α} {a : α} (h : m ⦃ x => x = a ⦄) :
    m = Result.ok a := by
  cases m with
  | ret x => rw [spec_ok] at h; rw [h]
  | vis e k => simp [spec_vis] at h
  | div => simp [spec_div] at h

/-- `process` expressed directly in terms of the extracted Rust verifier `runRustVerify` with
`b_slh_dsa_128.sets.B_SLH_DSA_128`: for every `InstructionContext`, `process` succeeds (`Ok ()`)
exactly when `parseProgramIx` succeeds and `runRustVerify b_slh_dsa_128.sets.B_SLH_DSA_128` accepts. -/
theorem process_refines_rust_verify [HashModel]
    (context : pinocchio.entrypoint.lazy.InstructionContext) :
    b_slh_dsa_128_program.process context =
      .ok (match parseProgramIx context with
        | .error err => core.result.Result.Err err
        | .ok ix =>
          if (runRustVerify b_slh_dsa_128.sets.B_SLH_DSA_128 ix.pk ix.ctx ix.msg ix.sig).reducesTo true then
            core.result.Result.Ok ()
          else
            core.result.Result.Err (solana_program_error.ProgramError.Custom 1#u32)) := by
  rw [spec_eq_ok_prog (process_refines context)]
  congr 1
  cases hp : parseProgramIx context with
  | error err => rfl
  | ok ix =>
    dsimp only
    have hmsg32 : ix.msg.length = 32 := by
      rcases context with ⟨accounts, data, hle⟩
      cases accounts with
      | nil =>
        unfold parseProgramIx at hp
        cases hs : specParseInline (b_slh_dsa_128.toBytes data.val) with
        | none => rw [hs] at hp; cases hp
        | some ix' =>
          rw [hs] at hp; cases hp
          exact ((specParseInline_eq_some_iff _ _).mp hs).2.2.1
      | cons a0 rest =>
        cases rest with
        | nil =>
          cases a0 with
          | duplicated _ => simp [parseProgramIx] at hp
          | account acct =>
            unfold parseProgramIx at hp
            dsimp only at hp
            cases hs : specParseStaged (b_slh_dsa_128.toBytes data.val) (b_slh_dsa_128.toBytes acct.data.val) with
            | none => rw [hs] at hp; cases hp
            | some ix' =>
              rw [hs] at hp
              cases hcb : acct.canBorrow with
              | false => simp [hcb] at hp
              | true =>
                simp [hcb] at hp; subst hp
                exact ((specParseStaged_eq_some_iff _ _ _).mp hs).2.2.1
        | cons _ _ => simp [parseProgramIx] at hp
    have hU : 32 ≤ Usize.max := by scalar_tac
    have hrr := runRustVerify_B_SLH_DSA_128 (pk := ix.pk) (ctx := ix.ctx) (msg := ix.msg) (sig := ix.sig) (by omega)
    rw [hrr]
    rfl

/-- Top-level equivalence: for every `[HashModel]` and every `InstructionContext`,
`b_slh_dsa_128_program.process context` accepts (`Ok ()`) if and only if the instruction parses
under SPEC "Solana program" and `BSlhDsa128.verify B_SLH_DSA_128` accepts. -/
theorem process_ok_iff [HashModel] (context : pinocchio.entrypoint.lazy.InstructionContext) :
    b_slh_dsa_128_program.process context = .ok (core.result.Result.Ok ()) ↔
      ∃ ix : ParsedProgramIx,
        parseProgramIx context = .ok ix ∧
        BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128 ix.pk ix.ctx ix.msg ix.sig = true := by
  rw [spec_eq_ok_prog (process_refines context)]
  cases hp : parseProgramIx context with
  | error err =>
    simp only [Result.ok.injEq, reduceCtorEq, false_iff, not_exists]
    intro ix ⟨h, _⟩; cases h
  | ok ix =>
    simp only [Result.ok.injEq]
    cases hv : BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128 ix.pk ix.ctx ix.msg ix.sig with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨ix, rfl, hv⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
      intro ix' ⟨heq, htrue⟩
      cases heq
      rw [hv] at htrue; cases htrue

/-- Inline form (0 accounts): `b_slh_dsa_128_program.process` accepts if and only if
`data = len(ctx) (1) ∥ ctx ∥ pk (32) ∥ msg (32) ∥ sig` with `ctx.length ≤ 255` and
`BSlhDsa128.verify B_SLH_DSA_128 pk ctx msg sig = true`. -/
theorem process_inline_ok_iff [HashModel] (data : Slice Std.U8) :
    b_slh_dsa_128_program.process ⟨[], data, by scalar_tac⟩ = .ok (core.result.Result.Ok ()) ↔
      ∃ ctx pk msg sig : Bytes,
        ctx.length ≤ 255 ∧ pk.length = 32 ∧ msg.length = 32 ∧
        b_slh_dsa_128.toBytes data.val = [UInt8.ofNat ctx.length] ++ ctx ++ pk ++ msg ++ sig ∧
        BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128 pk ctx msg sig = true := by
  rw [process_ok_iff]
  constructor
  · rintro ⟨ix, hp, hv⟩
    unfold parseProgramIx at hp
    cases hs : specParseInline (b_slh_dsa_128.toBytes data.val) with
    | none => rw [hs] at hp; cases hp
    | some ix' =>
      rw [hs] at hp; cases hp
      obtain ⟨hctx, hpk, hmsg, hdata⟩ := (specParseInline_eq_some_iff _ _).mp hs
      exact ⟨ix.ctx, ix.pk, ix.msg, ix.sig, hctx, hpk, hmsg, hdata, hv⟩
  · rintro ⟨ctx, pk, msg, sig, hctx, hpk, hmsg, hdata, hv⟩
    refine ⟨⟨ctx, pk, msg, sig⟩, ?_, hv⟩
    unfold parseProgramIx
    rw [(specParseInline_eq_some_iff _ ⟨ctx, pk, msg, sig⟩).mpr ⟨hctx, hpk, hmsg, hdata⟩]

/-- Staged form (1 non-duplicated borrowable account): `b_slh_dsa_128_program.process` accepts if and
only if `data = len(ctx) (1) ∥ ctx ∥ pk (32) ∥ msg (32)` with `ctx.length ≤ 255` and
`BSlhDsa128.verify B_SLH_DSA_128 pk ctx msg acct.data = true`. -/
theorem process_staged_ok_iff [HashModel] (acct : solana_account_view.AccountView)
    (hcb : acct.canBorrow = true) (data : Slice Std.U8) :
    b_slh_dsa_128_program.process ⟨[.account acct], data, by scalar_tac⟩ = .ok (core.result.Result.Ok ()) ↔
      ∃ ctx pk msg : Bytes,
        ctx.length ≤ 255 ∧ pk.length = 32 ∧ msg.length = 32 ∧
        b_slh_dsa_128.toBytes data.val = [UInt8.ofNat ctx.length] ++ ctx ++ pk ++ msg ∧
        BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128 pk ctx msg (b_slh_dsa_128.toBytes acct.data.val) = true := by
  rw [process_ok_iff]
  constructor
  · rintro ⟨ix, hp, hv⟩
    unfold parseProgramIx at hp
    dsimp only at hp
    cases hs : specParseStaged (b_slh_dsa_128.toBytes data.val) (b_slh_dsa_128.toBytes acct.data.val) with
    | none => rw [hs] at hp; cases hp
    | some ix' =>
      rw [hs, hcb] at hp; simp only [↓reduceIte, Except.ok.injEq] at hp; subst hp
      obtain ⟨hctx, hpk, hmsg, hsig, hdata⟩ := (specParseStaged_eq_some_iff _ _ _).mp hs
      rw [hsig] at hv
      exact ⟨ix'.ctx, ix'.pk, ix'.msg, hctx, hpk, hmsg, hdata, hv⟩
  · rintro ⟨ctx, pk, msg, hctx, hpk, hmsg, hdata, hv⟩
    refine ⟨⟨ctx, pk, msg, b_slh_dsa_128.toBytes acct.data.val⟩, ?_, hv⟩
    unfold parseProgramIx
    dsimp only
    rw [(specParseStaged_eq_some_iff _ _ ⟨ctx, pk, msg, b_slh_dsa_128.toBytes acct.data.val⟩).mpr
      ⟨hctx, hpk, hmsg, rfl, hdata⟩, hcb]
    rfl

/-- A duplicated account is always rejected with `InvalidInstructionData` without panic. -/
theorem process_duplicated_rejects [HashModel] (idx : Std.U8) (data : Slice Std.U8) :
    b_slh_dsa_128_program.process ⟨[.duplicated idx], data, by scalar_tac⟩ =
      .ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  rw [spec_eq_ok_prog (process_refines _)]
  simp [parseProgramIx]

/-- Two or more accounts are always rejected with `InvalidInstructionData` without panic. -/
theorem process_many_accounts_rejects [HashModel]
    (a0 a1 : pinocchio.entrypoint.lazy.AccountItem)
    (rest : List pinocchio.entrypoint.lazy.AccountItem)
    (data : Slice Std.U8) (hle : (a0 :: a1 :: rest).length ≤ U64.max) :
    b_slh_dsa_128_program.process ⟨a0 :: a1 :: rest, data, hle⟩ =
      .ok (core.result.Result.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  rw [spec_eq_ok_prog (process_refines _)]
  simp [parseProgramIx]

end BSlhDsa128.Refine
