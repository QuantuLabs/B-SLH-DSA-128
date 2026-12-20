import BSlhDsa128.Refine.Climb
import BSlhDsa128.Theorems.Parse
import BSlhDsa128.Spec.Sets

/-! # Refinement: top-level `verify` and named parameter sets

Full total-correctness refinement of `b_slh_dsa_128.verify` (`verify/src/lib.rs`) against `BSlhDsa128.verify`
(`proofs/BSlhDsa128/Spec/Verify.lean`) for EVERY parameter set (valid or invalid), public key, context, message,
and signature, under any `[HashModel]` for the two hash primitives `hash::sha256` and `hash::sha256_to`:

- `verify_loop0_spec` / `verify_loop1_spec`: the FORS tree loop computes `(BSlhDsa128.forsTops …).val.flatten`
  into `workBuf[28..28 + 32*k]`.
- `verify_refines`: for every `rp : b_slh_dsa_128.Params`, `pk : Array U8 32#usize`, `ctx msg sig : Slice U8`,
  `b_slh_dsa_128.verify rp pk ctx msg sig` terminates without panic and returns
  `canonical rp && BSlhDsa128.verify (toSpec rp) (toBytes pk.val) (toBytes ctx.val) (toBytes msg.val) (toBytes sig.val)`.
- `verify_refines_valid`, `verify_rejects_invalid`, `verify_rejects_long_ctx`, `verify_rejects_wrong_len`:
  direct corollaries covering rejection of invalid parameters, overlong contexts, and wrong signature lengths.
- `verify_accept_hash_calls`: whenever `b_slh_dsa_128.verify` accepts (`ok true`), the specification's hash-call
  trace length equals `(toSpec rp).hashCalls` and `rp.hash_calls` returns that exact count. This counts the
  hash inputs of `BSlhDsa128.verifyT`, not the calls the Rust code makes; those are tested, not proved.
- `sets_set_spec`, `sets_B_SLH_DSA_128_spec`, `sets_TOY_A_spec` .. `sets_TOY_D_spec`,
  `sets_ALL_spec`, `sets_TOYS_spec`, `verify_refines_B_SLH_DSA_128`: exact refinement
  of every constant and helper in `verify/src/sets.rs`. -/

open Aeneas Aeneas.Std Result WP

set_option linter.concreteInstances false

namespace BSlhDsa128.Refine

private theorem hN_eq' : b_slh_dsa_128.hash.N = 16#usize := by unfold b_slh_dsa_128.hash.N; rfl

/-! ### Byte-list injectivity and slice equality -/

private theorem u8_ofBitVec_inj {x y : U8} (h : UInt8.ofBitVec x.bv = UInt8.ofBitVec y.bv) : x = y := by
  apply UScalar.eq_of_val_eq
  have hx : (UInt8.ofBitVec x.bv).toNat = x.val := rfl
  have hy : (UInt8.ofBitVec y.bv).toNat = y.val := rfl
  rw [← hx, ← hy, h]

theorem toBytes_injective : ∀ {a b : List U8}, b_slh_dsa_128.toBytes a = b_slh_dsa_128.toBytes b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [b_slh_dsa_128.toBytes] at h
  | _ :: _, [], h => by simp [b_slh_dsa_128.toBytes] at h
  | x :: xs, y :: ys, h => by
    simp only [b_slh_dsa_128.toBytes, List.map_cons, List.cons.injEq] at h
    exact congrArg₂ List.cons (u8_ofBitVec_inj h.1) (toBytes_injective h.2)

private theorem slice_eq_u8_spec (s1 s2 : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2 ⦃ b =>
      b = decide (b_slh_dsa_128.toBytes s1.val = b_slh_dsa_128.toBytes s2.val) ⦄ := by
  apply spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s1 s2 (fun x y => by
    simp [spec_ok]))
  intro b hb
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hb, Slice.eq_iff]
  exact ⟨fun h => by rw [h], toBytes_injective⟩

private theorem array_index_rangeFrom_spec {T : Type _} {N : Usize}
    (a : Array T N) (r : core.ops.range.RangeFrom Usize) (h : r.start ≤ N) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a r
    ⦃ (s : Slice T) => s.val = a.val.drop r.start ∧ s.length = N.val - r.start.val ⦄ := by
  simp only [Array.index_SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Slice.drop, show (r.start : Usize) ≤ a.to_slice.length from by simp [Array.to_slice, Slice.length]; scalar_tac]
  simp [Array.to_slice, Slice.length]

/-! ### Pure-Lean `parseFors` / `forsTops` / `parseLayers` helpers -/

theorem parseFors_add (pl : Nat) : ∀ (n m : Nat) (x : Bytes),
    parseFors pl (n + m) x = parseFors pl n x ++ parseFors pl m (x.drop (n * (16 + pl)))
  | 0, m, x => by simp [parseFors]
  | n + 1, m, x => by
    rw [Nat.succ_add, parseFors, parseFors, List.cons_append, parseFors_add pl n m,
      List.drop_drop, Nat.succ_mul, Nat.add_comm (n * (16 + pl))]

theorem parseFors_succ_right (pl n : Nat) (x : Bytes) :
    parseFors pl (n + 1) x =
      parseFors pl n x ++ [⟨BSlhDsa128.slice x (n * (16 + pl)) 16, BSlhDsa128.slice x (n * (16 + pl) + 16) pl⟩] := by
  rw [parseFors_add pl n 1 x]
  simp only [parseFors, BSlhDsa128.slice, List.drop_drop]

theorem forsTops_append [HashModel] (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs1 fs2 : List ForsPart),
    (forsTops p seed g0 dg i (fs1 ++ fs2)).val =
      (forsTops p seed g0 dg i fs1).val ++ (forsTops p seed g0 dg (i + fs1.length) fs2).val
  | i, [], fs2 => by simp [forsTops]
  | i, f :: fs1, fs2 => by
    simp only [List.cons_append, forsTops, Traced.val_bind, Traced.val_pure, List.length_cons,
      forsTops_append p seed g0 dg (i + 1) fs1 fs2, show i + 1 + fs1.length = i + (fs1.length + 1) by omega]

theorem forsTops_snoc [HashModel] (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes)
    (i : Nat) (fs : List ForsPart) (f : ForsPart) :
    (forsTops p seed g0 dg i (fs ++ [f])).val.flatten =
      (forsTops p seed g0 dg i fs).val.flatten ++
        (BSlhDsa128.climbTop seed (forsAdrs g0) (BSlhDsa128.sched (p.a - 1) p.fq)
          ((i + fs.length) * 2 ^ p.a + forsIndex p dg (i + fs.length))
          (BSlhDsa128.th seed (forsAdrs g0 0 ((i + fs.length) * 2 ^ p.a + forsIndex p dg (i + fs.length))) f.sk).val
          f.path).val := by
  rw [forsTops_append, List.flatten_append]
  simp [forsTops]

private theorem toBytes_repeat_zero' (n : Usize) :
    b_slh_dsa_128.toBytes (Array.repeat n 0#u8).val = List.replicate n.val 0 := by
  simp [b_slh_dsa_128.toBytes, Array.repeat, List.map_replicate]

/-! ### 1. FORS tree loop (`verify_loop0`, `verify_loop1`) -/

/-- `verify_loop0` computes FORS trees `i .. k - 1` into `buf[28 + 32*i .. 28 + 32*k]`, preserving
`buf[0..16] = seed` and bytes `0..23` of both halves of `xy`, and matching `(BSlhDsa128.forsTops …).val.flatten`. -/
theorem verify_loop0_spec [HashModel] (rp : b_slh_dsa_128.Params) (seed : Bytes) (_hseed : seed.length = 16)
    (md_raw : Array U8 32#usize) (wd : Array U64 5#usize)
    (hwd : ∀ m < 5, (wd.val[m]!).val = bitsAt (digest40 md_raw) (64 * m) 64)
    (sig : Slice U8) (k a fq : Usize) (buf : Slice U8) (xy : Array U8 152#usize)
    (fsz i o bo : Usize) (idx : U64)
    (hk_eq : k.val = rp.fors_trees.val) (ha_eq : a.val = rp.fors_height.val)
    (hfq_eq : fq.val = rp.fors_quat.val)
    (hk1 : 1 ≤ k.val) (hk16 : k.val ≤ 16) (ha1 : 1 ≤ a.val) (ha32 : a.val ≤ 32)
    (hka_pow : k.val * 2 ^ a.val ≤ 2 ^ 32) (hfq : 2 * fq.val + 1 ≤ a.val)
    (hka256 : k.val * a.val ≤ 256)
    (hfsz : fsz.val = 16 * (1 + a.val + fq.val))
    (hsig : 20 + k.val * fsz.val ≤ sig.length)
    (hi_le : i.val ≤ k.val) (ho_eq : o.val = 20 + i.val * fsz.val) (hbo_eq : bo.val = 28 + 32 * i.val)
    (hbuf_len : buf.length = 2092)
    (hbuf_seed : (b_slh_dsa_128.toBytes buf.val).take 16 = seed)
    (hx : (halfX xy).take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5)
    (hy : (halfY xy).take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5)
    (htops : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf.val) 28 (32 * i.val) =
      (BSlhDsa128.forsTops (toSpec rp) seed idx.val (b_slh_dsa_128.toBytes md_raw.val) 0
        (BSlhDsa128.parseFors (16 * (a.val + fq.val)) i.val ((b_slh_dsa_128.toBytes sig.val).drop 20))).val.flatten) :
    b_slh_dsa_128.verify_loop0 sig k a fq wd buf xy fsz i o bo ⦃ (buf', xy') =>
      buf'.length = 2092 ∧
      (b_slh_dsa_128.toBytes buf'.val).take 16 = seed ∧
      (halfX xy').take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5 ∧
      (halfY xy').take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf'.val) 28 (32 * k.val) =
        (BSlhDsa128.forsTops (toSpec rp) seed idx.val (b_slh_dsa_128.toBytes md_raw.val) 0
          (BSlhDsa128.parseFors (16 * (a.val + fq.val)) k.val ((b_slh_dsa_128.toBytes sig.val).drop 20))).val.flatten ⦄ := by
  unfold b_slh_dsa_128.verify_loop0
  have hmaxs : sig.length ≤ Usize.max := sig.property
  set pre23 := seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5 with hpre23_def
  have hadrs : adrsPre (forsAdrs idx.val) seed pre23 := adrsPre_fors seed idx.val
  have hfsz_eq : 16 + 16 * (a.val + fq.val) = fsz.val := by omega
  apply loop.spec_decr_nat
    (measure := fun st : Slice U8 × Array U8 152#usize × Usize × Usize × Usize => k.val - st.2.2.1.val)
    (inv := fun st =>
      let (buf1, xy1, i1, o1, bo1) := st
      i1.val ≤ k.val ∧
      o1.val = 20 + i1.val * fsz.val ∧
      bo1.val = 28 + 32 * i1.val ∧
      buf1.length = 2092 ∧
      (b_slh_dsa_128.toBytes buf1.val).take 16 = seed ∧
      (halfX xy1).take 23 = pre23 ∧
      (halfY xy1).take 23 = pre23 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf1.val) 28 (32 * i1.val) =
        (BSlhDsa128.forsTops (toSpec rp) seed idx.val (b_slh_dsa_128.toBytes md_raw.val) 0
          (BSlhDsa128.parseFors (16 * (a.val + fq.val)) i1.val ((b_slh_dsa_128.toBytes sig.val).drop 20))).val.flatten)
  · rintro ⟨buf1, xy1, i1, o1, bo1⟩ ⟨hi1_le, ho1, hbo1, hbl1, hseed1, hx1, hy1, htops1⟩
    dsimp only
    unfold b_slh_dsa_128.verify_loop0.body
    split
    · rename_i hlt
      have hi1_lt : i1.val < k.val := by scalar_tac
      have hi1a_le : (i1.val + 1) * a.val ≤ k.val * a.val := Nat.mul_le_mul_right a.val hi1_lt
      have hi1a_256 : i1.val * a.val + a.val ≤ 256 := by rw [Nat.succ_mul] at hi1a_le; omega
      step as ⟨i_off, hi_off⟩
      apply spec_bind (bits_digest_spec md_raw wd hwd i_off a ha1 (by omega) (by rw [hi_off]; exact hi1a_256))
      intro leaf hleaf
      step as ⟨i2, hi2⟩
      have hi2_val : i2.val = i1.val := by
        rw [hi2, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
      step as ⟨i3, hi3, _⟩
      have hpow_le : (i1.val + 1) * 2 ^ a.val ≤ 2 ^ 32 :=
        Nat.le_trans (Nat.mul_le_mul_right _ hi1_lt) hka_pow
      have hi3_mul_lt : i1.val * 2 ^ a.val < 2 ^ 32 := by
        have hpos : 0 < 2 ^ a.val := Nat.two_pow_pos a.val
        rw [Nat.succ_mul] at hpow_le; omega
      have hi3_val : i3.val = i1.val * 2 ^ a.val := by
        rw [hi3, hi2_val, Nat.shiftLeft_eq,
          show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_eq_of_lt (by omega)]
      step as ⟨pos, hpos_raw, _⟩
      have hleaf_lt : leaf.val < 2 ^ a.val := by rw [hleaf]; exact bitsAt_lt _ _ _
      have hpos_val : pos.val = i1.val * 2 ^ a.val + leaf.val := by
        rw [hpos_raw, UScalar.val_or, hi3_val, Nat.mul_comm i1.val (2 ^ a.val),
          ← Nat.two_pow_add_eq_or_of_lt hleaf_lt, Nat.mul_comm]
      have hpos_lt : pos.val < 2 ^ 32 := by rw [hpos_val]; rw [Nat.succ_mul] at hpow_le; omega
      have ho1_bound : o1.val + 16 * (1 + a.val + fq.val) ≤ sig.length := by
        have h1 : (i1.val + 1) * fsz.val ≤ k.val * fsz.val := Nat.mul_le_mul_right _ hi1_lt
        rw [Nat.succ_mul] at h1; omega
      apply spec_bind (fors_tree_spec seed pre23 idx.val hadrs xy1 sig o1 pos a fq buf1 bo1
        ha1 ha32 hfq hpos_lt ho1_bound (by omega) hx1 hy1)
      rintro ⟨xy2, buf2⟩ ⟨hx2, hy2, hbl2, htake2, hslice2⟩
      rw [hN_eq']
      step as ⟨i4, hi4⟩
      step as ⟨o2, ho2⟩
      step as ⟨i5, hi5⟩
      step as ⟨bo2, hbo2⟩
      refine ⟨by omega, ?_, ?_, by rw [hbl2, hbl1], ?_, hx2, hy2, ?_, by omega⟩
      · rw [ho2, ho1, hi4, Nat.succ_mul]; omega
      · rw [hbo2, hbo1, hi5, hi4]; omega
      · have := congrArg (List.take 16) htake2
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), hseed1] at this
        exact this
      · rw [hi4, show 32 * (i1.val + 1) = 32 * i1.val + 32 by omega, BSlhDsa128.slice, List.take_add,
          ← BSlhDsa128.slice, List.drop_drop, ← BSlhDsa128.slice]
        have hprev : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf2.val) 28 (32 * i1.val) =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes buf1.val) 28 (32 * i1.val) := by
          have h1 := congrArg (List.drop 28) htake2
          rw [hbo1, List.drop_take, List.drop_take, show 28 + 32 * i1.val - 28 = 32 * i1.val by omega] at h1
          exact h1
        rw [hprev, htops1, show 28 + 32 * i1.val = bo1.val by omega, hslice2, parseFors_succ_right,
          forsTops_snoc, parseFors_length, Nat.zero_add]
        congr 1
        have ha_spec : (toSpec rp).a = a.val := ha_eq.symm
        have hfq_spec : (toSpec rp).fq = fq.val := hfq_eq.symm
        have hfi : forsIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val) i1.val = leaf.val := by
          rw [hleaf, hi_off, forsIndex, ha_spec]
        have hsk : BSlhDsa128.slice ((b_slh_dsa_128.toBytes sig.val).drop 20) (i1.val * (16 + 16 * (a.val + fq.val))) 16 =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o1.val 16 := by
          rw [BSlhDsa128.slice, BSlhDsa128.slice, List.drop_drop, hfsz_eq, ho1]
        have hpa : BSlhDsa128.slice ((b_slh_dsa_128.toBytes sig.val).drop 20)
              (i1.val * (16 + 16 * (a.val + fq.val)) + 16) (16 * (a.val + fq.val)) =
            BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1.val + 16) (16 * (a.val + fq.val)) := by
          rw [BSlhDsa128.slice, BSlhDsa128.slice, List.drop_drop, hfsz_eq, show 20 + (i1.val * fsz.val + 16) = o1.val + 16 by omega]
        rw [ha_spec, hfq_spec, hfi, ← hpos_val, hsk, hpa]
    · rename_i hge
      simp only [spec_ok]
      have hieq : i1.val = k.val := by scalar_tac
      rw [hieq] at htops1
      exact ⟨hbl1, hseed1, hx1, hy1, htops1⟩
  · exact ⟨hi_le, ho_eq, hbo_eq, hbuf_len, hbuf_seed, hx, hy, htops⟩

theorem verify_loop1_eq_loop0 [HashModel] :
    b_slh_dsa_128.verify_loop1 = b_slh_dsa_128.verify_loop0 := rfl

theorem verify_loop1_spec [HashModel] (rp : b_slh_dsa_128.Params) (seed : Bytes) (hseed : seed.length = 16)
    (md_raw : Array U8 32#usize) (wd : Array U64 5#usize)
    (hwd : ∀ m < 5, (wd.val[m]!).val = bitsAt (digest40 md_raw) (64 * m) 64)
    (sig : Slice U8) (k a fq : Usize) (buf : Slice U8) (xy : Array U8 152#usize)
    (fsz i o bo : Usize) (idx : U64)
    (hk_eq : k.val = rp.fors_trees.val) (ha_eq : a.val = rp.fors_height.val)
    (hfq_eq : fq.val = rp.fors_quat.val)
    (hk1 : 1 ≤ k.val) (hk16 : k.val ≤ 16) (ha1 : 1 ≤ a.val) (ha32 : a.val ≤ 32)
    (hka_pow : k.val * 2 ^ a.val ≤ 2 ^ 32) (hfq : 2 * fq.val + 1 ≤ a.val)
    (hka256 : k.val * a.val ≤ 256)
    (hfsz : fsz.val = 16 * (1 + a.val + fq.val))
    (hsig : 20 + k.val * fsz.val ≤ sig.length)
    (hi_le : i.val ≤ k.val) (ho_eq : o.val = 20 + i.val * fsz.val) (hbo_eq : bo.val = 28 + 32 * i.val)
    (hbuf_len : buf.length = 2092)
    (hbuf_seed : (b_slh_dsa_128.toBytes buf.val).take 16 = seed)
    (hx : (halfX xy).take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5)
    (hy : (halfY xy).take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5)
    (htops : BSlhDsa128.slice (b_slh_dsa_128.toBytes buf.val) 28 (32 * i.val) =
      (BSlhDsa128.forsTops (toSpec rp) seed idx.val (b_slh_dsa_128.toBytes md_raw.val) 0
        (BSlhDsa128.parseFors (16 * (a.val + fq.val)) i.val ((b_slh_dsa_128.toBytes sig.val).drop 20))).val.flatten) :
    b_slh_dsa_128.verify_loop1 sig k a fq wd buf xy fsz i o bo ⦃ (buf', xy') =>
      buf'.length = 2092 ∧
      (b_slh_dsa_128.toBytes buf'.val).take 16 = seed ∧
      (halfX xy').take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5 ∧
      (halfY xy').take 23 = seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5 ∧
      BSlhDsa128.slice (b_slh_dsa_128.toBytes buf'.val) 28 (32 * k.val) =
        (BSlhDsa128.forsTops (toSpec rp) seed idx.val (b_slh_dsa_128.toBytes md_raw.val) 0
          (BSlhDsa128.parseFors (16 * (a.val + fq.val)) k.val ((b_slh_dsa_128.toBytes sig.val).drop 20))).val.flatten ⦄ := by
  rw [verify_loop1_eq_loop0]
  exact verify_loop0_spec rp seed hseed md_raw wd hwd sig k a fq buf xy fsz i o bo idx
    hk_eq ha_eq hfq_eq hk1 hk16 ha1 ha32 hka_pow hfq hka256 hfsz hsig hi_le ho_eq hbo_eq
    hbuf_len hbuf_seed hx hy htops

/-! ### 2. Shared post-zero-check verification body -/

set_option maxHeartbeats 1000000 in
private theorem verify_after_idx_spec [HashModel]
    (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize) (sig : Slice U8)
    (k a fq : Usize) (seed_arr md_raw : Array U8 32#usize) (wd : Array U64 5#usize) (idx : U64)
    (hcanon : canonical rp = true) (hvalid : (toSpec rp).valid = true)
    (hsig_len : sig.length = (toSpec rp).sigLen)
    (hk_eq : k.val = rp.fors_trees.val) (ha_eq : a.val = rp.fors_height.val)
    (hfq_eq : fq.val = rp.fors_quat.val)
    (hwd : ∀ m < 5, (wd.val[m]!).val = bitsAt (digest40 md_raw) (64 * m) 64)
    (hidx_eq : idx.val = leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val)) :
    (do
      let work := Array.repeat 2244#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut work)
      let i7 ← b_slh_dsa_128.NB
      let i8 ← 2#usize * i7
      let ((xy_s, buf), split_at_mut_back) ← core.slice.Slice.split_at_mut s i8
      let (r, try_from_back) ← core.array.TryFromMutArraySlice.try_from 152#usize xy_s
      let (xy, unwrap_back) ← core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r
      let s1 ← lift (Array.to_slice seed_arr)
      let buf1 ← b_slh_dsa_128.put buf 0#usize s1 0#usize
      let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut xy)
      let s3 ← lift (Array.to_slice seed_arr)
      let s4 ← b_slh_dsa_128.put s2 0#usize s3 0#usize
      let xy1 := to_slice_mut_back1 s4
      let (s5, to_slice_mut_back2) ← lift (Array.to_slice_mut xy1)
      let s6 ← lift (Array.to_slice seed_arr)
      let s7 ← b_slh_dsa_128.put s5 i7 s6 0#usize
      let i9 ← 1#usize + a
      let i10 ← i9 + fq
      let fsz ← b_slh_dsa_128.hash.N * i10
      let xy2 := to_slice_mut_back2 s7
      let xy3 ← b_slh_dsa_128.set_adrs2 xy2 b_slh_dsa_128.hash.FORS_TREE 0#u8 idx
      let bo ← b_slh_dsa_128.hash.PREFIX
      let (buf2, xy4) ← b_slh_dsa_128.verify_loop0 sig k a fq wd buf1 xy3 fsz 0#usize 20#usize bo
      let d ← lift (UScalar.cast .Usize rp.layers)
      let l ← lift (UScalar.cast .Usize rp.wots_chains)
      let i11 ← k * fsz
      let o0 ← 20#usize + i11
      let r1 := unwrap_back xy4
      let xy_s1 := try_from_back r1
      let s8 := split_at_mut_back (xy_s1, buf2)
      let work1 := to_slice_mut_back s8
      let i12 ← 2#usize * b_slh_dsa_128.hash.N
      let i13 ← i12 * k
      let (b1, work2) ← b_slh_dsa_128.layer rp work1 sig o0 0#usize idx i13
      if b1
      then
        if d = 2#usize
        then
          let i14 ← Array.index_usize rp.tree_heights 0#usize
          let h0 ← lift (UScalar.cast .Usize i14)
          let i15 ← o0 + 4#usize
          let i16 ← b_slh_dsa_128.hash.N * l
          let i17 ← i15 + i16
          let i18 ← Array.index_usize rp.tree_quat 0#usize
          let i19 ← lift (UScalar.cast .Usize i18)
          let i20 ← h0 + i19
          let i21 ← b_slh_dsa_128.hash.N * i20
          let o1 ← i17 + i21
          let i22 ← idx >>> h0
          let (b2, work3) ← b_slh_dsa_128.layer rp work2 sig o1 1#usize i22 i12
          if b2
          then
            let i23 ← 2#usize * i7
            let i24 ← 2#usize * i7
            let i25 ← i24 + b_slh_dsa_128.hash.N
            let s9 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
                work3 { start := i23, «end» := i25 }
            let s10 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
                pk { start := b_slh_dsa_128.hash.N }
            core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s9 s10
          else ok false
        else
          let i14 ← 2#usize * i7
          let i15 ← 2#usize * i7
          let i16 ← i15 + b_slh_dsa_128.hash.N
          let s9 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) work2
              { start := i14, «end» := i16 }
          let s10 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) pk
              { start := b_slh_dsa_128.hash.N }
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s9 s10
      else ok false) ⦃ b =>
        let p := toSpec rp
        let seed := (b_slh_dsa_128.toBytes seed_arr.val).take 16
        let root := (b_slh_dsa_128.toBytes pk.val).drop 16
        let sp := BSlhDsa128.parse p (b_slh_dsa_128.toBytes sig.val)
        let tops := (BSlhDsa128.forsTops p seed (leafIndex p (b_slh_dsa_128.toBytes md_raw.val))
          (b_slh_dsa_128.toBytes md_raw.val) 0 sp.fors).val
        let top := (BSlhDsa128.layers p seed (leafIndex p (b_slh_dsa_128.toBytes md_raw.val))
          0 0 p.trees sp.layers tops.flatten).val
        b = decide (top = some root) ⦄ := by
  -- Extract parameter bounds from `checks rp = true`
  have hchk : checks rp = true := by rw [checks_eq, hcanon, hvalid]; rfl
  simp only [checks, layersOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  have hd_cases : (rp.layers.val = 1 ∧ 1 ≤ hgt rp 0 ∧ hgt rp 0 ≤ 32 ∧ 2 * qt rp 0 ≤ hgt rp 0 ∧
      hgt rp 1 = 0 ∧ qt rp 1 = 0) ∨
      (rp.layers.val = 2 ∧ 1 ≤ hgt rp 0 ∧ hgt rp 0 ≤ 32 ∧ 2 * qt rp 0 < hgt rp 0 ∧
      1 ≤ hgt rp 1 ∧ hgt rp 1 ≤ 32 ∧ 2 * qt rp 1 ≤ hgt rp 1) := by omega
  have hd_12 : rp.layers.val = 1 ∨ rp.layers.val = 2 := by omega
  have hk1 : 1 ≤ k.val := by omega
  have hk16 : k.val ≤ 16 := by omega
  have ha1 : 1 ≤ a.val := by omega
  have ha32 : a.val ≤ 32 := by omega
  have hka_pow : k.val * 2 ^ a.val ≤ 2 ^ 32 := by rw [hk_eq, ha_eq]; omega
  have hfq : 2 * fq.val + 1 ≤ a.val := by omega
  have hka256 : k.val * a.val ≤ 256 := by
    have : rp.fors_trees.val * rp.fors_height.val + (hgt rp 0 + hgt rp 1) + rp.zero_bits.val ≤ 256 := by omega
    rw [hk_eq, ha_eq]; omega
  have hlgw1 : 1 ≤ rp.wots_bits.val := by omega
  have hlgw8 : rp.wots_bits.val ≤ 8 := by omega
  have hl128 : rp.wots_chains.val ≤ 128 := by omega
  have hllgw : rp.wots_chains.val * rp.wots_bits.val ≤ 256 := by omega
  have hsig_formula : sig.length = 20 + 16 * rp.fors_trees.val * (1 + rp.fors_height.val + rp.fors_quat.val) +
      rp.layers.val * (4 + 16 * rp.wots_chains.val) + 16 * (hgt rp 0 + hgt rp 1 + (qt rp 0 + qt rp 1)) := by
    rw [hsig_len]
    exact sigLen_rust rp hvalid (by rcases hd_cases with ⟨h1, _, _, _, h5, h6⟩ | ⟨h1, _⟩ <;> [exact Or.inl ⟨h1, h5, h6⟩; exact Or.inr h1])
  clear hchk
  have hmaxs : sig.length ≤ Usize.max := sig.property
  set seed := (b_slh_dsa_128.toBytes seed_arr.val).take 16 with hseed_def
  have hseed16 : seed.length = 16 := by simp [hseed_def]
  set root := (b_slh_dsa_128.toBytes pk.val).drop 16 with hroot_def
  -- Allocate `work`, split into `(xy, buf)`, copy `seed` into `buf[0..16]`, `xy[0..16]`, `xy[76..92]`
  step as ⟨s, to_slice_mut_back, hs, hback_w⟩
  have hsl : s.length = 2244 := by
    change s.val.length = 2244; rw [hs]; exact (Array.repeat 2244#usize 0#u8).property
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨xy_s, buf, split_at_mut_back, hlen_xys, hlen_buf, hsplit1, hsplit2, hsplit3⟩
  have hxys_152 : xy_s.length = 152 := by omega
  have hbuf_2092 : buf.length = 2092 := by omega
  step as ⟨r, try_from_back, hr_raw, hback_r⟩
  step as ⟨xy, unwrap_back, hxy_raw, hback_u⟩
  step as ⟨s1, hs1⟩
  have hs1l : s1.length = 32 := by change s1.val.length = 32; rw [hs1]; simp
  apply spec_bind (put_toBytes buf 0#usize s1 0#usize (by rw [hbuf_2092]; decide) (by rw [hs1l]; decide))
  intro buf1 ⟨hbuf1, hbuf1l⟩
  step as ⟨s2, to_slice_mut_back1, hs2, hback_xy1⟩
  step as ⟨s3, hs3⟩
  have hs2l : s2.length = 152 := by change s2.val.length = 152; rw [hs2]; simp
  have hs3l : s3.length = 32 := by change s3.val.length = 32; rw [hs3]; simp
  apply spec_bind (put_toBytes s2 0#usize s3 0#usize (by rw [hs2l]; decide) (by rw [hs3l]; decide))
  intro s4 ⟨hs4, hs4l⟩
  step as ⟨s5, to_slice_mut_back2, hs5, hback_xy2⟩
  step as ⟨s6, hs6⟩
  have hs5l : s5.length = 152 := by change s5.val.length = 152; rw [hs5]; simp
  have hs6l : s6.length = 32 := by change s6.val.length = 32; rw [hs6]; simp
  apply spec_bind (put_toBytes s5 i7 s6 0#usize (by rw [hi7, hs5l]; decide) (by rw [hs6l]; decide))
  intro s7 ⟨hs7, hs7l⟩
  rw [hN_eq']
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨fsz, hfsz⟩
  -- Compute exact `seed` prefixes in `buf1`, `xy2`, `xy3`
  have hseed_slice : BSlhDsa128.slice (b_slh_dsa_128.toBytes seed_arr.val) 0 16 = seed := by
    rw [BSlhDsa128.slice, List.drop_zero, hseed_def]
  have hbuf1_seed : (b_slh_dsa_128.toBytes buf1.val).take 16 = seed := by
    rw [hbuf1, BSlhDsa128.Loop.put, hs1, show seed_arr.to_slice.val = seed_arr.val by simp,
      show (0#usize).val = 0 from rfl, hseed_slice, BSlhDsa128.Loop.writeAt, List.take_zero, List.nil_append,
      List.take_left' hseed16]
  have hxy1_bytes : b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val =
      BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes xy.val) 0 seed := by
    rw [hback_xy1, from_slice_val _ _ (by rw [hs4l, hs2l]; rfl), hs4, hs2, hs3,
      show seed_arr.to_slice.val = seed_arr.val by simp, show (0#usize).val = 0 from rfl,
      BSlhDsa128.Loop.put, hseed_slice]
  have hxy2_bytes : b_slh_dsa_128.toBytes (to_slice_mut_back2 s7).val =
      BSlhDsa128.Loop.writeAt (b_slh_dsa_128.toBytes (to_slice_mut_back1 s4).val) 76 seed := by
    rw [hback_xy2, from_slice_val _ _ (by rw [hs7l, hs5l]; rfl), hs7, hs5, hs6, hi7,
      show seed_arr.to_slice.val = seed_arr.val by simp, show (0#usize).val = 0 from rfl,
      BSlhDsa128.Loop.put, hseed_slice]
  have hxy2_X16 : b_slh_dsa_128.toBytes ((to_slice_mut_back2 s7).val.take 16) = seed := by
    rw [toBytes_array_take, hxy2_bytes, BSlhDsa128.Loop.take_writeAt _ _ _ _ (by omega) (by simp),
      hxy1_bytes, BSlhDsa128.Loop.writeAt, List.take_zero, List.nil_append, List.take_left' hseed16]
  have hxy2_Y16 : b_slh_dsa_128.toBytes (((to_slice_mut_back2 s7).val.drop 76).take 16) = seed := by
    rw [toBytes_array_take, toBytes_array_drop, hxy2_bytes, BSlhDsa128.Loop.writeAt,
      List.append_assoc, List.drop_left' (by simp), List.take_left' hseed16]
  -- `set_adrs2` for `FORS_TREE`
  apply spec_bind (set_adrs2_toBytes (to_slice_mut_back2 s7) b_slh_dsa_128.hash.FORS_TREE 0#u8 idx)
  intro xy3 ⟨hxy3X, hxy3Y⟩
  step as ⟨bo, hbo⟩
  have hFT : b_slh_dsa_128.hash.FORS_TREE.val = 3 := by unfold b_slh_dsa_128.hash.FORS_TREE; rfl
  set pre23 := seed ++ be 3 1 ++ be 0 1 ++ be idx.val 5 with hpre23_def
  have h23_len : pre23.length = 23 := by simp [hpre23_def, hseed16, be_length]
  have hxy3X_23 : (halfX xy3).take 23 = pre23 := by
    have := congrArg (List.take 23) hxy3X
    rw [show b_slh_dsa_128.toBytes (xy3.val.take 76) = halfX xy3 from rfl, hxy2_X16, hFT,
      show (0#u8).val = 0 from rfl] at this
    rw [this, show seed ++ (be 3 1 ++ be 0 1 ++ be idx.val 5 ++ be 0 1 ++ be 0 4) ++
        b_slh_dsa_128.toBytes (((to_slice_mut_back2 s7).val.take 76).drop 28) =
      pre23 ++ (be 0 1 ++ be 0 4 ++ b_slh_dsa_128.toBytes (((to_slice_mut_back2 s7).val.take 76).drop 28)) by
        simp [hpre23_def, List.append_assoc], List.take_left' h23_len]
  have hxy3Y_23 : (halfY xy3).take 23 = pre23 := by
    have := congrArg (List.take 23) hxy3Y
    rw [show b_slh_dsa_128.toBytes (xy3.val.drop 76) = halfY xy3 from rfl, hxy2_Y16, hFT,
      show (0#u8).val = 0 from rfl] at this
    rw [this, show seed ++ (be 3 1 ++ be 0 1 ++ be idx.val 5 ++ be 0 1 ++ be 0 4) ++
        b_slh_dsa_128.toBytes (((to_slice_mut_back2 s7).val.drop 76).drop 28) =
      pre23 ++ (be 0 1 ++ be 0 4 ++ b_slh_dsa_128.toBytes (((to_slice_mut_back2 s7).val.drop 76).drop 28)) by
        simp [hpre23_def, List.append_assoc], List.take_left' h23_len]
  -- Run FORS loop `verify_loop0`
  have hfsz_val : fsz.val = 16 * (1 + a.val + fq.val) := by rw [hfsz, hi10, hi9]
  have hsig_fors : 20 + k.val * fsz.val ≤ sig.length := by
    rw [hsig_formula, hfsz_val, hk_eq, ha_eq, hfq_eq]
    have : rp.fors_trees.val * (16 * (1 + rp.fors_height.val + rp.fors_quat.val)) =
      16 * rp.fors_trees.val * (1 + rp.fors_height.val + rp.fors_quat.val) := by ring
    omega
  apply spec_bind (verify_loop0_spec rp seed hseed16 md_raw wd hwd sig k a fq buf1 xy3 fsz
    0#usize 20#usize bo idx hk_eq ha_eq hfq_eq hk1 hk16 ha1 ha32 hka_pow hfq hka256
    hfsz_val hsig_fors (by simp) (by simp) (by simp [hbo]) (by rw [hbuf1l, hbuf_2092])
    hbuf1_seed hxy3X_23 hxy3Y_23 (by simp [BSlhDsa128.slice, BSlhDsa128.parseFors, BSlhDsa128.forsTops]))
  rintro ⟨buf2, xy4⟩ ⟨hbuf2l, hbuf2_seed, hxy4X_23, hxy4Y_23, hbuf2_tops⟩
  -- Repack `work1` and prepare layer 0
  step as ⟨d, hd⟩
  step as ⟨l, hl⟩
  step as ⟨i11, hi11⟩
  step as ⟨o0, ho0⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  have hd_val : d.val = rp.layers.val := by rw [hd, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have hl_val : l.val = rp.wots_chains.val := by rw [hl, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have hwork1_bytes : b_slh_dsa_128.toBytes (to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy4), buf2))).val =
      b_slh_dsa_128.toBytes xy4.val ++ b_slh_dsa_128.toBytes buf2.val := by
    have htry_val : (try_from_back (unwrap_back xy4)).val = xy4.val := by rw [hback_u, hback_r]
    have htry_len : (try_from_back (unwrap_back xy4)).length = i8.val := by
      change (try_from_back (unwrap_back xy4)).val.length = i8.val; rw [htry_val, hi8, hi7]; simp
    have hbf_len' : buf2.length = s.length - i8.val := by rw [hbuf2l, hsl, hi8, hi7]
    obtain ⟨hsp, hlen⟩ := hsplit3 (try_from_back (unwrap_back xy4)) buf2 htry_len hbf_len'
    rw [htry_val] at hsp
    rw [hback_w, from_slice_val _ _ (by rw [hlen, hsl]; rfl), hsp, toBytes_append]
  set work1 := to_slice_mut_back (split_at_mut_back (try_from_back (unwrap_back xy4), buf2)) with hwork1_def
  have hxy4l : (b_slh_dsa_128.toBytes xy4.val).length = 152 := by simp
  have hwork1X : (workX work1).take 16 = seed := by
    have h1 := congrArg (List.take 16) hxy4X_23
    rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
      List.take_left' hseed16] at h1
    rw [workX, hwork1_bytes, List.take_append_of_le_length (by omega), ← toBytes_array_take]
    exact h1
  have hwork1Y : (workY work1).take 16 = seed := by
    have h1 := congrArg (List.take 16) hxy4Y_23
    rw [List.take_take, Nat.min_eq_left (by omega), List.append_assoc, List.append_assoc,
      List.take_left' hseed16] at h1
    have hYeq : workY work1 = halfY xy4 := by
      rw [workY, halfY, hwork1_bytes, BSlhDsa128.slice, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), toBytes_array_drop]
    rw [hYeq]; exact h1
  have hwork1B : workBuf work1 = b_slh_dsa_128.toBytes buf2.val := by
    rw [workBuf, hwork1_bytes, List.drop_left' hxy4l]
  -- Connect `o0`, `forsPartLen`, and `parse`
  have hpl_fors : pathLen (BSlhDsa128.sched (toSpec rp).a (toSpec rp).fq) = 16 * (a.val + fq.val) := by
    rw [pathLen_sched _ _ (by simp [toSpec]; omega)]
    simp only [toSpec]; omega
  have hfpl : (toSpec rp).forsPartLen = fsz.val := by
    rw [Params.forsPartLen, hpl_fors, hfsz_val]; omega
  have ho0_val : o0.val = 20 + (toSpec rp).k * (toSpec rp).forsPartLen := by
    rw [ho0, hi11, hfpl, hk_eq]; rfl
  have hP0_eq : BSlhDsa128.slice (workBuf work1) 28 i13.val =
      (BSlhDsa128.forsTops (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
        (b_slh_dsa_128.toBytes md_raw.val) 0 (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).fors).val.flatten := by
    rw [hwork1B, hi13, hi12, show 2 * 16 * k.val = 32 * k.val by omega, hbuf2_tops, hidx_eq]
    simp only [BSlhDsa128.parse, hpl_fors]
    rw [show (toSpec rp).k = k.val from hk_eq.symm]
  -- Layer 0 call
  have h0_lt : (0#usize).val < rp.layers.val := by simp; omega
  have hh0_lo : 1 ≤ (rp.tree_heights.val[(0#usize).val]!).val := by
    change 1 ≤ hgt rp 0; rcases hd_cases with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hh0_hi : (rp.tree_heights.val[(0#usize).val]!).val ≤ 32 := by
    change hgt rp 0 ≤ 32; rcases hd_cases with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
  have hq0_ok : if (0#usize).val + 1 < rp.layers.val
      then 2 * (rp.tree_quat.val[(0#usize).val]!).val + 1 ≤ (rp.tree_heights.val[(0#usize).val]!).val
      else 2 * (rp.tree_quat.val[(0#usize).val]!).val ≤ (rp.tree_heights.val[(0#usize).val]!).val := by
    rcases hd_cases with ⟨h1, _, _, hq, _, _⟩ | ⟨h1, _, _, hq, _, _, _⟩
    · simp only [show (0#usize).val = 0 from rfl, h1, Nat.lt_irrefl, ↓reduceIte]
      change 2 * qt rp 0 ≤ hgt rp 0; exact hq
    · simp only [show (0#usize).val = 0 from rfl, h1, show 0 + 1 < 2 by decide, ↓reduceIte]
      change 2 * qt rp 0 + 1 ≤ hgt rp 0; omega
  have hsig_L0 : o0.val + 4 + 16 * rp.wots_chains.val +
      16 * ((rp.tree_heights.val[(0#usize).val]!).val + (rp.tree_quat.val[(0#usize).val]!).val) ≤ sig.length := by
    change o0.val + 4 + 16 * rp.wots_chains.val + 16 * (hgt rp 0 + qt rp 0) ≤ sig.length
    rw [hsig_formula, ho0, hi11, hfsz_val, hk_eq, ha_eq, hfq_eq]
    have hm : rp.fors_trees.val * (16 * (1 + rp.fors_height.val + rp.fors_quat.val)) =
      16 * rp.fors_trees.val * (1 + rp.fors_height.val + rp.fors_quat.val) := by ring
    rcases hd_12 with h1 | h1 <;> rw [h1] <;> omega
  apply spec_bind (layer_spec rp seed hseed16 work1 sig o0 0#usize idx i13 h0_lt hd_12
    hh0_lo hh0_hi hq0_ok hlgw1 hlgw8 hl128 hllgw (by rw [hi13, hi12]; omega)
    hsig_L0 hwork1X hwork1Y (by rw [hwork1B]; exact hbuf2_seed))
  rintro ⟨b1, work2⟩ hL0
  change (if b1 = true then _ else ok false) ⦃ _ => _ ⦄
  -- Connect `parseLayers` for layer 0
  have hpl_L0 : pathLen (BSlhDsa128.sched (hgt rp 0) (qt rp 0)) = 16 * (hgt rp 0 + qt rp 0) := by
    rw [pathLen_sched _ _ (by rcases hd_cases with ⟨_, _, _, hq, _, _⟩ | ⟨_, _, _, hq, _, _, _⟩ <;> omega)]
  have hL0_ctr : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o0.val 4 =
      ((b_slh_dsa_128.toBytes sig.val).drop (20 + (toSpec rp).k * (toSpec rp).forsPartLen)).take 4 := by
    rw [← ho0_val, BSlhDsa128.slice]
  have hL0_ch : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4) (16 * rp.wots_chains.val) =
      BSlhDsa128.slice ((b_slh_dsa_128.toBytes sig.val).drop (20 + (toSpec rp).k * (toSpec rp).forsPartLen)) 4 (16 * (toSpec rp).l) := by
    rw [← ho0_val, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_drop]; rfl
  have hL0_path : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4 + 16 * rp.wots_chains.val)
        (16 * (hgt rp 0 + qt rp 0)) =
      BSlhDsa128.slice ((b_slh_dsa_128.toBytes sig.val).drop (20 + (toSpec rp).k * (toSpec rp).forsPartLen))
        (4 + 16 * (toSpec rp).l) (pathLen (BSlhDsa128.sched (hgt rp 0) (qt rp 0))) := by
    rw [← ho0_val, hpl_L0, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_drop]; congr 1; simp [toSpec]; omega
  -- Split on `d = 1` vs `d = 2`
  rcases hd_cases with ⟨hd1, hh0_1, hh0_32, hq0_le, hh1_0, hq1_0⟩ | ⟨hd2, hh0_1, hh0_32, hq0_lt, hh1_1, hh1_32, hq1_le⟩
  · -- Case `d = 1`
    have htrees1 : (toSpec rp).trees = [(hgt rp 0, qt rp 0)] := by simp [toSpec, Params.trees, hd1]
    have hlay_eq : (BSlhDsa128.layers (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
        0 0 (toSpec rp).trees (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).layers
        (BSlhDsa128.forsTops (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
          (b_slh_dsa_128.toBytes md_raw.val) 0 (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).fors).val.flatten).val =
      match (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 0 idx.val (BSlhDsa128.slice (workBuf work1) 28 i13.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o0.val 4)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4) (16 * rp.wots_chains.val))).val with
      | none => none
      | some pk0 => some (BSlhDsa128.climb seed (treeAdrs 0 (idx.val / 2 ^ hgt rp 0)) (BSlhDsa128.sched (hgt rp 0) (qt rp 0))
          0 (idx.val % 2 ^ hgt rp 0) pk0
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4 + 16 * rp.wots_chains.val) (16 * (hgt rp 0 + qt rp 0)))).val := by
      rw [← hP0_eq, BSlhDsa128.parse, htrees1]
      simp only [BSlhDsa128.parseLayers, BSlhDsa128.layers, Traced.val_bind, Nat.pow_zero, Nat.div_one,
        ← hidx_eq, ← hL0_ctr, ← hL0_ch, ← hL0_path]
      cases (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 0 idx.val (BSlhDsa128.slice (workBuf work1) 28 i13.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o0.val 4)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4) (16 * rp.wots_chains.val))).val with
      | none => simp [Traced.val_pure]
      | some _ => simp [Traced.val_bind, Traced.val_pure]
    dsimp only at hL0
    rw [show (0#usize).val = 0 from rfl] at hL0
    cases hw0 : (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 0 idx.val (BSlhDsa128.slice (workBuf work1) 28 i13.val)
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o0.val 4)
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4) (16 * rp.wots_chains.val))).val with
    | none =>
      rw [hw0] at hL0 hlay_eq
      subst hL0
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp only [hlay_eq, reduceCtorEq, decide_false]
    | some pk0 =>
      rw [hw0] at hL0 hlay_eq
      obtain ⟨rfl, hroot0⟩ := hL0
      simp only [hd1, Nat.lt_irrefl, ↓reduceIte] at hroot0
      have hd_ne2 : ¬ (d = 2#usize) := by intro h; have : d.val = 2 := congrArg UScalar.val h; omega
      simp only [↓reduceIte, ite_eq_right_of_eq_false _ _ (eq_false hd_ne2)]
      step as ⟨i14, hi14⟩
      step as ⟨i15, hi15⟩
      step as ⟨i16, hi16⟩
      apply spec_bind (Array.index_SliceIndexRangeUsizeSlice.step work2 { start := i14, «end» := i16 }
        (by scalar_tac) (by scalar_tac))
      intro s9 ⟨hs9, _⟩
      apply spec_bind (array_index_rangeFrom_spec pk { start := 16#usize } (by decide))
      intro s10 ⟨hs10, _⟩
      apply spec_mono (slice_eq_u8_spec s9 s10)
      intro b hb
      have hs9_bytes : b_slh_dsa_128.toBytes s9.val = (workBuf work2).take 16 := by
        rw [hs9, list_slice_eq, hi14, hi16, hi15, hi7, toBytes_slice, BSlhDsa128.slice, workBuf]
      have hs10_bytes : b_slh_dsa_128.toBytes s10.val = root := by
        rw [hs10, toBytes_array_drop, hroot_def]; rfl
      simp only [hb, hlay_eq, hs9_bytes, hs10_bytes, hroot0, Option.some.injEq]
      rfl
  · -- Case `d = 2`
    have htrees2 : (toSpec rp).trees = [(hgt rp 0, qt rp 0), (hgt rp 1, qt rp 1)] := by
      simp [toSpec, Params.trees, hd2]
    set o1_nat := o0.val + 4 + 16 * rp.wots_chains.val + 16 * (hgt rp 0 + qt rp 0) with ho1_nat_def
    have hL0_len : (toSpec rp).layerPartLen (hgt rp 0, qt rp 0) =
        4 + 16 * rp.wots_chains.val + 16 * (hgt rp 0 + qt rp 0) := by
      rw [Params.layerPartLen, hpl_L0]; rfl
    have hpl_L1 : pathLen (BSlhDsa128.sched (hgt rp 1) (qt rp 1)) = 16 * (hgt rp 1 + qt rp 1) := by
      rw [pathLen_sched _ _ (by omega)]
    have hL1_ctr : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o1_nat 4 =
        (((b_slh_dsa_128.toBytes sig.val).drop (20 + (toSpec rp).k * (toSpec rp).forsPartLen)).drop
          ((toSpec rp).layerPartLen (hgt rp 0, qt rp 0))).take 4 := by
      rw [← ho0_val, hL0_len, List.drop_drop, BSlhDsa128.slice]; congr 2; omega
    have hL1_ch : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1_nat + 4) (16 * rp.wots_chains.val) =
        BSlhDsa128.slice (((b_slh_dsa_128.toBytes sig.val).drop (20 + (toSpec rp).k * (toSpec rp).forsPartLen)).drop
          ((toSpec rp).layerPartLen (hgt rp 0, qt rp 0))) 4 (16 * (toSpec rp).l) := by
      rw [← ho0_val, hL0_len, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_drop, List.drop_drop]
      congr 1; simp; omega
    have hL1_path : BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1_nat + 4 + 16 * rp.wots_chains.val)
          (16 * (hgt rp 1 + qt rp 1)) =
        BSlhDsa128.slice (((b_slh_dsa_128.toBytes sig.val).drop (20 + (toSpec rp).k * (toSpec rp).forsPartLen)).drop
          ((toSpec rp).layerPartLen (hgt rp 0, qt rp 0)))
          (4 + 16 * (toSpec rp).l) (pathLen (BSlhDsa128.sched (hgt rp 1) (qt rp 1))) := by
      rw [← ho0_val, hL0_len, hpl_L1, BSlhDsa128.slice, BSlhDsa128.slice, List.drop_drop, List.drop_drop]
      congr 1; simp [toSpec]; omega
    dsimp only at hL0
    rw [show (0#usize).val = 0 from rfl] at hL0
    cases hw0 : (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 0 idx.val (BSlhDsa128.slice (workBuf work1) 28 i13.val)
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o0.val 4)
        (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4) (16 * rp.wots_chains.val))).val with
    | none =>
      rw [hw0] at hL0
      subst hL0
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hnone2 : (BSlhDsa128.layers (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
          0 0 (toSpec rp).trees (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).layers
          (BSlhDsa128.forsTops (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
            (b_slh_dsa_128.toBytes md_raw.val) 0 (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).fors).val.flatten).val = none := by
        rw [← hP0_eq, BSlhDsa128.parse, htrees2]
        simp only [BSlhDsa128.parseLayers, BSlhDsa128.layers, Traced.val_bind, Traced.val_pure, Nat.pow_zero, Nat.div_one,
          ← hidx_eq, ← hL0_ctr, ← hL0_ch, hw0]
      simp only [hnone2, reduceCtorEq, decide_false]
    | some pk0 =>
      rw [hw0] at hL0
      obtain ⟨rfl, hL0_out⟩ := hL0
      simp only [hd2, show 0 + 1 < 2 by decide, ↓reduceIte] at hL0_out
      obtain ⟨hX2, hY2, hB2, hnext0⟩ := hL0_out
      have hd_eq2 : d = 2#usize := UScalar.eq_of_val_eq (by rw [hd_val, hd2]; rfl)
      simp only [↓reduceIte, ite_eq_left_of_eq_true _ _ (eq_true hd_eq2)]
      step as ⟨i14, hi14⟩
      step as ⟨h0, hh0⟩
      have hh0_val : h0.val = hgt rp 0 := by
        rw [hh0, UScalar.cast_val_eq, hi14, hgt_eq rp 0 (by decide), Nat.mod_eq_of_lt (by scalar_tac)]
      step as ⟨i15, hi15⟩
      step as ⟨i16, hi16⟩
      step as ⟨i17, hi17⟩
      step as ⟨i18, hi18⟩
      step as ⟨i19, hi19⟩
      have hi19_val : i19.val = qt rp 0 := by
        rw [hi19, UScalar.cast_val_eq, hi18, qt_eq rp 0 (by decide), Nat.mod_eq_of_lt (by scalar_tac)]
      step as ⟨i20, hi20⟩
      step as ⟨i21, hi21⟩
      have hi17_i21 : i17.val + i21.val ≤ sig.length := by
        rw [hi17, hi15, hi16, hl_val, hi21, hi20, hh0_val, hi19_val, hsig_formula, ho0, hi11, hfsz_val,
          hk_eq, ha_eq, hfq_eq, hd2]
        have hm : rp.fors_trees.val * (16 * (1 + rp.fors_height.val + rp.fors_quat.val)) =
          16 * rp.fors_trees.val * (1 + rp.fors_height.val + rp.fors_quat.val) := by ring
        omega
      step as ⟨o1, ho1⟩
      have ho1_val : o1.val = o1_nat := by
        rw [ho1, hi17, hi15, hi16, hl_val, hi21, hi20, hh0_val, hi19_val, ho1_nat_def]
      step as ⟨i22, hi22, _⟩
      have hi22_val : i22.val = idx.val / 2 ^ hgt rp 0 := by
        rw [hi22, hh0_val, Nat.shiftRight_eq_div_pow]
      -- Layer 1 call
      have h1_lt : (1#usize).val < rp.layers.val := by simp [hd2]
      have hh1_lo : 1 ≤ (rp.tree_heights.val[(1#usize).val]!).val := hh1_1
      have hh1_hi : (rp.tree_heights.val[(1#usize).val]!).val ≤ 32 := hh1_32
      have hq1_ok : if (1#usize).val + 1 < rp.layers.val
          then 2 * (rp.tree_quat.val[(1#usize).val]!).val + 1 ≤ (rp.tree_heights.val[(1#usize).val]!).val
          else 2 * (rp.tree_quat.val[(1#usize).val]!).val ≤ (rp.tree_heights.val[(1#usize).val]!).val := by
        simp only [show (1#usize).val = 1 from rfl, hd2, Nat.lt_irrefl, ↓reduceIte]; exact hq1_le
      have hsig_L1 : o1.val + 4 + 16 * rp.wots_chains.val +
          16 * ((rp.tree_heights.val[(1#usize).val]!).val + (rp.tree_quat.val[(1#usize).val]!).val) ≤ sig.length := by
        change o1.val + 4 + 16 * rp.wots_chains.val + 16 * (hgt rp 1 + qt rp 1) ≤ sig.length
        rw [ho1_val, ho1_nat_def, hsig_formula, ho0, hi11, hfsz_val, hk_eq, ha_eq, hfq_eq, hd2]
        have hm : rp.fors_trees.val * (16 * (1 + rp.fors_height.val + rp.fors_quat.val)) =
          16 * rp.fors_trees.val * (1 + rp.fors_height.val + rp.fors_quat.val) := by ring
        omega
      apply spec_bind (layer_spec rp seed hseed16 work2 sig o1 1#usize i22 i12 h1_lt hd_12
        hh1_lo hh1_hi hq1_ok hlgw1 hlgw8 hl128 hllgw (by rw [hi12]; decide)
        hsig_L1 hX2 hY2 hB2)
      rintro ⟨b2, work3⟩ hL1
      change (if b2 = true then _ else ok false) ⦃ _ => _ ⦄
      dsimp only at hL1
      rw [show (1#usize).val = 1 from rfl] at hL1
      have hP1_eq : BSlhDsa128.slice (workBuf work2) 28 i12.val =
          (BSlhDsa128.climbTop seed (treeAdrs 0 (idx.val / 2 ^ hgt rp 0)) (BSlhDsa128.sched (hgt rp 0 - 1) (qt rp 0))
            (idx.val % 2 ^ hgt rp 0) pk0
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o0.val + 4 + 16 * rp.wots_chains.val)
              (16 * (hgt rp 0 + qt rp 0)))).val := by
        rw [hi12]; exact hnext0
      have hlay2_eq : (BSlhDsa128.layers (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
          0 0 (toSpec rp).trees (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).layers
          (BSlhDsa128.forsTops (toSpec rp) seed (leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val))
            (b_slh_dsa_128.toBytes md_raw.val) 0 (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).fors).val.flatten).val =
        match (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 1 i22.val (BSlhDsa128.slice (workBuf work2) 28 i12.val)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o1.val 4)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1.val + 4) (16 * rp.wots_chains.val))).val with
        | none => none
        | some pk1 => some (BSlhDsa128.climb seed (treeAdrs 1 (i22.val / 2 ^ hgt rp 1)) (BSlhDsa128.sched (hgt rp 1) (qt rp 1))
            0 (i22.val % 2 ^ hgt rp 1) pk1
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1.val + 4 + 16 * rp.wots_chains.val) (16 * (hgt rp 1 + qt rp 1)))).val := by
        rw [← hP0_eq, BSlhDsa128.parse, htrees2]
        simp only [BSlhDsa128.parseLayers, BSlhDsa128.layers, Traced.val_bind, Nat.pow_zero, Nat.div_one,
          Nat.zero_add, ← hidx_eq, ← hL0_ctr, ← hL0_ch, ← hL0_path, hw0]
        rw [← hP1_eq]
        simp only [← hi22_val, ← ho1_val, ← hL1_ctr, ← hL1_ch, ← hL1_path]
        cases (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 1 i22.val (BSlhDsa128.slice (workBuf work2) 28 i12.val)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o1.val 4)
            (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1.val + 4) (16 * rp.wots_chains.val))).val with
        | none => simp [Traced.val_pure]
        | some _ => simp [Traced.val_bind, Traced.val_pure]
      cases hw1 : (BSlhDsa128.wotsPkFromSig (toSpec rp) seed 1 i22.val (BSlhDsa128.slice (workBuf work2) 28 i12.val)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) o1.val 4)
          (BSlhDsa128.slice (b_slh_dsa_128.toBytes sig.val) (o1.val + 4) (16 * rp.wots_chains.val))).val with
      | none =>
        rw [hw1] at hL1 hlay2_eq
        subst hL1
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        simp only [hlay2_eq, reduceCtorEq, decide_false]
      | some pk1 =>
        rw [hw1] at hL1 hlay2_eq
        obtain ⟨rfl, hroot1⟩ := hL1
        simp only [hd2, Nat.lt_irrefl, ↓reduceIte] at hroot1
        simp only [↓reduceIte]
        step as ⟨i23, hi23⟩
        step as ⟨i24, hi24⟩
        step as ⟨i25, hi25⟩
        apply spec_bind (Array.index_SliceIndexRangeUsizeSlice.step work3 { start := i23, «end» := i25 }
          (by scalar_tac) (by scalar_tac))
        intro s9 ⟨hs9, _⟩
        apply spec_bind (array_index_rangeFrom_spec pk { start := 16#usize } (by decide))
        intro s10 ⟨hs10, _⟩
        apply spec_mono (slice_eq_u8_spec s9 s10)
        intro b hb
        have hs9_bytes : b_slh_dsa_128.toBytes s9.val = (workBuf work3).take 16 := by
          rw [hs9, list_slice_eq, hi23, hi25, hi24, hi7, toBytes_slice, BSlhDsa128.slice, workBuf]
        have hs10_bytes : b_slh_dsa_128.toBytes s10.val = root := by
          rw [hs10, toBytes_array_drop, hroot_def]; rfl
        simp only [hb, hlay2_eq, hs9_bytes, hs10_bytes, hroot1, Option.some.injEq]
        rfl

/-! ### 3. Top-level `verify` refinement -/

/-- Full top-level refinement of `b_slh_dsa_128.verify`: for every parameter set `rp`, public key `pk`,
context `ctx`, message `msg`, and signature `sig`, and every `[HashModel]`, the extracted verifier
terminates without panic and returns `canonical rp && BSlhDsa128.verify (toSpec rp) …`. -/
theorem verify_refines [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8) :
    b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b =>
      b = (canonical rp && BSlhDsa128.verify (toSpec rp) (b_slh_dsa_128.toBytes pk.val)
        (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val)) ⦄ := by
  unfold b_slh_dsa_128.verify
  apply spec_bind (is_valid_refines rp)
  intro b hb
  subst hb
  cases hcv : canonical rp && (toSpec rp).valid
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    cases hc : canonical rp
    · rfl
    · rw [hc, Bool.true_and] at hcv
      unfold BSlhDsa128.verify BSlhDsa128.verifyT
      simp [hcv]
  · simp only [Bool.and_eq_true] at hcv
    obtain ⟨hcanon, hvalid⟩ := hcv
    simp only [↓reduceIte, hcanon, Bool.true_and]
    split
    · rename_i hctx_gt
      simp only [spec_ok]
      have hgt : ¬ (b_slh_dsa_128.toBytes ctx.val).length ≤ 255 := by
        rw [b_slh_dsa_128.toBytes_length]; change ¬ ctx.length ≤ 255; scalar_tac
      unfold BSlhDsa128.verify BSlhDsa128.verifyT
      rw [ite_eq_right (fun h => hgt h.2.2.1)]; rfl
    · rename_i hctx_le
      have hctx_bound : ctx.length ≤ 255 := by scalar_tac
      apply spec_bind (signature_len_refines rp)
      intro i2 hi2
      have hi2_val : i2.val = (toSpec rp).sigLen := by rw [hi2, hcanon, hvalid]; rfl
      split
      · rename_i hne_sig
        simp only [spec_ok]
        have hne : (b_slh_dsa_128.toBytes sig.val).length ≠ (toSpec rp).sigLen := by
          rw [b_slh_dsa_128.toBytes_length, ← hi2_val]
          intro h
          exact bne_iff_ne.mp hne_sig (UScalar.eq_of_val_eq (by change sig.length = i2.val; exact h))
        unfold BSlhDsa128.verify BSlhDsa128.verifyT
        rw [ite_eq_right (fun h => hne h.2.2.2)]; rfl
      · rename_i heq_sig
        have hsig_len : sig.length = (toSpec rp).sigLen := by
          have : sig.len = i2 := by
            by_contra h; exact heq_sig (bne_iff_ne.mpr h)
          rw [← hi2_val, ← this]; rfl
        have hchk : checks rp = true := by rw [checks_eq, hcanon, hvalid]; rfl
        simp only [checks, layersOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        have hd_ge1 : 1 ≤ rp.layers.val := by omega
        have hsig20 : 20 ≤ sig.length := by
          rw [hsig_len, Params.sigLen]; omega
        step as ⟨k, hk⟩
        step as ⟨a, ha⟩
        step as ⟨fq, hfq⟩
        step as ⟨z, hz⟩
        have hk_eq : k.val = rp.fors_trees.val := by rw [hk, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
        have ha_eq : a.val = rp.fors_height.val := by rw [ha, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
        have hfq_eq : fq.val = rp.fors_quat.val := by rw [hfq, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
        have hz_eq : z.val = rp.zero_bits.val := by rw [hz, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
        apply spec_bind (height_refines rp hcanon hd_ge1)
        intro i3 hi3
        step as ⟨h, hh⟩
        have hh_eq : h.val = (toSpec rp).h := by
          rw [hh, UScalar.cast_val_eq, hi3, Nat.mod_eq_of_lt (by
            have := ((Params.valid_iff _).mp hvalid).h_le; scalar_tac)]
        have hh_sum : (toSpec rp).h = hgt rp 0 + hgt rp 1 := by
          rcases (show rp.layers.val = 1 ∨ rp.layers.val = 2 by omega) with h1 | h1
          · simp [toSpec, Params.h, h1]; omega
          · simp [toSpec, Params.h, h1]
        have hh_pos : 1 ≤ h.val := by rw [hh_eq, hh_sum]; omega
        have hh_40 : h.val ≤ 40 := by rw [hh_eq, hh_sum]; omega
        have hkahz : k.val * a.val + h.val + z.val ≤ 256 := by
          rw [hk_eq, ha_eq, hh_eq, hh_sum, hz_eq]; omega
        have hz_24 : z.val ≤ 24 := by omega
        -- `bound_seed`, `message_digest`, `words`
        apply spec_bind (bound_seed_refines rp pk hcanon hd_ge1)
        intro seed_arr ⟨_, hseed_take⟩
        apply spec_bind (message_digest_refines seed_arr pk ctx msg sig hctx_bound hsig20)
        intro md_raw hmd
        apply spec_bind (words_spec md_raw)
        intro wd hwd
        -- Unfold `BSlhDsa128.verify` / `BSlhDsa128.verifyT` into its valid branch
        have hcond_spec : (toSpec rp).valid = true ∧ (b_slh_dsa_128.toBytes pk.val).length = 32 ∧
            (b_slh_dsa_128.toBytes ctx.val).length ≤ 255 ∧ (b_slh_dsa_128.toBytes sig.val).length = (toSpec rp).sigLen :=
          ⟨hvalid, by simp, by rw [b_slh_dsa_128.toBytes_length]; exact hctx_bound,
           by rw [b_slh_dsa_128.toBytes_length]; exact hsig_len⟩
        have hverify_eq : BSlhDsa128.verify (toSpec rp) (b_slh_dsa_128.toBytes pk.val)
              (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val) =
            if zeroOK (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val) then
              let p := toSpec rp
              let seed := (b_slh_dsa_128.toBytes seed_arr.val).take 16
              let root := (b_slh_dsa_128.toBytes pk.val).drop 16
              let sp := BSlhDsa128.parse p (b_slh_dsa_128.toBytes sig.val)
              let tops := (BSlhDsa128.forsTops p seed (leafIndex p (b_slh_dsa_128.toBytes md_raw.val))
                (b_slh_dsa_128.toBytes md_raw.val) 0 sp.fors).val
              let top := (BSlhDsa128.layers p seed (leafIndex p (b_slh_dsa_128.toBytes md_raw.val))
                0 0 p.trees sp.layers tops.flatten).val
              decide (top = some root)
            else false := by
          unfold BSlhDsa128.verify BSlhDsa128.verifyT
          rw [ite_eq_left hcond_spec]
          simp only [Traced.val_bind]
          rw [← hseed_take]
          have hmd' : (BSlhDsa128.hash (msgInput ((b_slh_dsa_128.toBytes seed_arr.val).take 16)
              ((b_slh_dsa_128.toBytes pk.val).drop 16) (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).r
              (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val)
              (BSlhDsa128.parse (toSpec rp) (b_slh_dsa_128.toBytes sig.val)).ctr)).val =
              b_slh_dsa_128.toBytes md_raw.val := hmd.symm
          rw [hmd']
          split <;> simp [Traced.val_bind, Traced.val_pure]
        -- Split on `z > 0`
        split
        · rename_i hz_pos
          have hz1 : 1 ≤ z.val := by scalar_tac
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          apply spec_bind (bits_digest_spec md_raw wd hwd i5 z hz1 (by omega) (by rw [hi5, hi4]; omega))
          intro i6 hi6
          have hzero_eq : zeroOK (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val) = (i6.val == 0) := by
            rw [zeroOK, hi6, hi5, hi4, hk_eq, ha_eq, hh_eq, hz_eq]; rfl
          split
          · rename_i hnz
            simp only [spec_ok]
            have hi6_nz : i6.val ≠ 0 := fun h0 => bne_iff_ne.mp hnz (UScalar.eq_of_val_eq h0)
            rw [hverify_eq, hzero_eq, show (i6.val == 0) = false by simp [hi6_nz]]
            rfl
          · rename_i hiz
            have hi6_z : i6.val = 0 := by
              have : i6 = 0#u64 := by by_contra h; exact hiz (bne_iff_ne.mpr h)
              rw [this]; rfl
            apply spec_bind (bits_digest_spec md_raw wd hwd i4 h hh_pos (by omega) (by rw [hi4]; omega))
            intro idx hidx
            have hidx_eq : idx.val = leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val) := by
              rw [hidx, hi4, hk_eq, ha_eq, hh_eq, leafIndex]; rfl
            apply spec_mono (verify_after_idx_spec rp pk sig k a fq seed_arr md_raw wd idx
              hcanon hvalid hsig_len hk_eq ha_eq hfq_eq hwd hidx_eq)
            intro b hb
            rw [hb, hverify_eq, hzero_eq, hi6_z]; rfl
        · rename_i hz0
          have hz_zero : z.val = 0 := by scalar_tac
          have hzero_true : zeroOK (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val) = true := by
            have hz_spec : (toSpec rp).z = 0 := by change rp.zero_bits.val = 0; omega
            rw [zeroOK, hz_spec, bitsAt, Nat.pow_zero, Nat.mod_one]
            rfl
          step as ⟨i4, hi4⟩
          apply spec_bind (bits_digest_spec md_raw wd hwd i4 h hh_pos (by omega) (by rw [hi4]; omega))
          intro idx hidx
          have hidx_eq : idx.val = leafIndex (toSpec rp) (b_slh_dsa_128.toBytes md_raw.val) := by
            rw [hidx, hi4, hk_eq, ha_eq, hh_eq, leafIndex]; rfl
          rw [verify_loop1_eq_loop0]
          apply spec_mono (verify_after_idx_spec rp pk sig k a fq seed_arr md_raw wd idx
            hcanon hvalid hsig_len hk_eq ha_eq hfq_eq hwd hidx_eq)
          intro b hb
          rw [hb, hverify_eq, hzero_true]; rfl

/-- On any canonical parameter set, `b_slh_dsa_128.verify` returns exactly `BSlhDsa128.verify`. -/
theorem verify_refines_valid [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8) (hc : canonical rp = true) :
    b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b =>
      b = BSlhDsa128.verify (toSpec rp) (b_slh_dsa_128.toBytes pk.val)
        (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val) ⦄ := by
  apply spec_mono (verify_refines rp pk ctx msg sig)
  intro b hb; rw [hb, hc, Bool.true_and]

/-- `b_slh_dsa_128.verify` rejects every non-canonical or invalid parameter set without panic. -/
theorem verify_rejects_invalid [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8) (h : (canonical rp && (toSpec rp).valid) = false) :
    b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b => b = false ⦄ := by
  apply spec_mono (verify_refines rp pk ctx msg sig)
  intro b hb
  rw [hb]
  cases hc : canonical rp
  · rfl
  · rw [hc, Bool.true_and] at h
    unfold BSlhDsa128.verify BSlhDsa128.verifyT
    simp [h]

/-- `b_slh_dsa_128.verify` rejects every context longer than 255 bytes without panic. -/
theorem verify_rejects_long_ctx [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8) (h : 255 < ctx.length) :
    b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b => b = false ⦄ := by
  apply spec_mono (verify_refines rp pk ctx msg sig)
  intro b hb
  have hgt : ¬ (b_slh_dsa_128.toBytes ctx.val).length ≤ 255 := by
    rw [b_slh_dsa_128.toBytes_length]; change ¬ ctx.length ≤ 255; omega
  rw [hb]; unfold BSlhDsa128.verify BSlhDsa128.verifyT
  rw [ite_eq_right (fun hc => hgt hc.2.2.1)]
  simp

/-- `b_slh_dsa_128.verify` rejects every signature whose length differs from `(toSpec rp).sigLen` without panic. -/
theorem verify_rejects_wrong_len [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8) (h : sig.length ≠ (toSpec rp).sigLen) :
    b_slh_dsa_128.verify rp pk ctx msg sig ⦃ b => b = false ⦄ := by
  apply spec_mono (verify_refines rp pk ctx msg sig)
  intro b hb
  have hne : (b_slh_dsa_128.toBytes sig.val).length ≠ (toSpec rp).sigLen := by
    rw [b_slh_dsa_128.toBytes_length]; exact h
  rw [hb, (BSlhDsa128.verify_wrong_length hne).1, Bool.and_false]

/-- Whenever `b_slh_dsa_128.verify` accepts (`ok true`), the parameters are canonical and valid, the
specification's hash-call trace has exact length `(toSpec rp).hashCalls`, and `rp.hash_calls` returns
that exact count. The count is that of the specification's trace (`BSlhDsa128.verifyT`), not of the calls the
Rust code makes: those are counted by the tests with the vectors (feature `count`), not proved. -/
theorem verify_accept_hash_calls [HashModel] (rp : b_slh_dsa_128.Params) (pk : Array U8 32#usize)
    (ctx msg sig : Slice U8) (hacc : b_slh_dsa_128.verify rp pk ctx msg sig = ok true) :
    canonical rp = true ∧
    (toSpec rp).valid = true ∧
    (BSlhDsa128.verifyT (toSpec rp) (b_slh_dsa_128.toBytes pk.val) (b_slh_dsa_128.toBytes ctx.val)
      (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val)).log.length = (toSpec rp).hashCalls ∧
    rp.hash_calls ⦃ c =>
      c.val = (BSlhDsa128.verifyT (toSpec rp) (b_slh_dsa_128.toBytes pk.val) (b_slh_dsa_128.toBytes ctx.val)
        (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val)).log.length ⦄ := by
  have hv := verify_refines rp pk ctx msg sig
  rw [hacc, spec_ok] at hv
  have hboth : canonical rp = true ∧
      BSlhDsa128.verify (toSpec rp) (b_slh_dsa_128.toBytes pk.val) (b_slh_dsa_128.toBytes ctx.val)
        (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val) = true := by
    simpa [Bool.and_eq_true] using hv.symm
  have hval : (toSpec rp).valid = true := by
    cases hvf : (toSpec rp).valid with
    | true => rfl
    | false =>
      have := hboth.2
      unfold BSlhDsa128.verify BSlhDsa128.verifyT at this
      simp [hvf] at this
  have hcalls := BSlhDsa128.verify_hashCalls hboth.2
  refine ⟨hboth.1, hval, hcalls, ?_⟩
  apply spec_mono (hash_calls_refines rp)
  intro c hc
  rw [hc, hboth.1, hval, hcalls]; rfl

/-! ### 4. Parameter-set constants (`verify/src/sets.rs`) -/

/-- `sets::set` never panics and constructs the `Params` struct with `layers = 1` when `h[1] = 0`
and `layers = 2` otherwise. -/
theorem sets_set_spec (h q : Array U8 2#usize) (k a fq z lgw l : U8) (t : U16) :
    b_slh_dsa_128.sets.set h q k a fq z lgw l t ⦃ rp =>
      rp.layers = (if h.val[1]! = 0#u8 then 1#u8 else 2#u8) ∧
      rp.tree_heights = h ∧ rp.tree_quat = q ∧
      rp.fors_trees = k ∧ rp.fors_height = a ∧ rp.fors_quat = fq ∧
      rp.zero_bits = z ∧ rp.wots_bits = lgw ∧ rp.wots_chains = l ∧ rp.wots_steps = t ⦄ := by
  unfold b_slh_dsa_128.sets.set
  step as ⟨i, hi⟩
  have hi_eq : i = h.val[1]! := by rw [hi, getElem!_pos h.val 1 (by simp)]
  split
  · rename_i h0
    have h0' : h.val[1]! = 0#u8 := by rw [← hi_eq, h0]
    simp only [spec_ok, h0', ↓reduceIte, and_self]
  · rename_i hne
    have hne' : ¬ h.val[1]! = 0#u8 := by rw [← hi_eq]; exact hne
    simp only [spec_ok, hne', ↓reduceIte, and_self]

theorem sets_B_SLH_DSA_128_spec :
    b_slh_dsa_128.sets.B_SLH_DSA_128 ⦃ rp => canonical rp = true ∧ toSpec rp = BSlhDsa128.Sets.B_SLH_DSA_128 ⦄ := by
  unfold b_slh_dsa_128.sets.B_SLH_DSA_128
  apply spec_mono (sets_set_spec _ _ _ _ _ _ _ _ _)
  intro rp ⟨hl, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht⟩
  have h1 : rp.layers = 2#u8 := hl
  refine ⟨?_, ?_⟩
  · simp [canonical, h1]
  · simp [toSpec, BSlhDsa128.Sets.B_SLH_DSA_128, hgt, qt, h1, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht]

theorem sets_TOY_A_spec :
    b_slh_dsa_128.sets.TOY_A ⦃ rp => canonical rp = true ∧ toSpec rp = BSlhDsa128.Sets.TOY_A ⦄ := by
  unfold b_slh_dsa_128.sets.TOY_A
  apply spec_mono (sets_set_spec _ _ _ _ _ _ _ _ _)
  intro rp ⟨hl, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht⟩
  have h1 : rp.layers = 2#u8 := hl
  refine ⟨?_, ?_⟩
  · simp [canonical, h1]
  · simp [toSpec, BSlhDsa128.Sets.TOY_A, hgt, qt, h1, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht]

theorem sets_TOY_B_spec :
    b_slh_dsa_128.sets.TOY_B ⦃ rp => canonical rp = true ∧ toSpec rp = BSlhDsa128.Sets.TOY_B ⦄ := by
  unfold b_slh_dsa_128.sets.TOY_B
  apply spec_mono (sets_set_spec _ _ _ _ _ _ _ _ _)
  intro rp ⟨hl, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht⟩
  have h1 : rp.layers = 2#u8 := hl
  refine ⟨?_, ?_⟩
  · simp [canonical, h1]
  · simp [toSpec, BSlhDsa128.Sets.TOY_B, hgt, qt, h1, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht, Array.repeat]

theorem sets_TOY_C_spec :
    b_slh_dsa_128.sets.TOY_C ⦃ rp => canonical rp = true ∧ toSpec rp = BSlhDsa128.Sets.TOY_C ⦄ := by
  unfold b_slh_dsa_128.sets.TOY_C
  apply spec_mono (sets_set_spec _ _ _ _ _ _ _ _ _)
  intro rp ⟨hl, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht⟩
  have h1 : rp.layers = 1#u8 := hl
  refine ⟨?_, ?_⟩
  · simp [canonical, hgt, qt, h1, hh, hq]
  · simp [toSpec, BSlhDsa128.Sets.TOY_C, hgt, qt, h1, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht]

theorem sets_TOY_D_spec :
    b_slh_dsa_128.sets.TOY_D ⦃ rp => canonical rp = true ∧ toSpec rp = BSlhDsa128.Sets.TOY_D ⦄ := by
  unfold b_slh_dsa_128.sets.TOY_D
  apply spec_mono (sets_set_spec _ _ _ _ _ _ _ _ _)
  intro rp ⟨hl, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht⟩
  have h1 : rp.layers = 1#u8 := hl
  refine ⟨?_, ?_⟩
  · simp [canonical, hgt, qt, h1, hh, hq, Array.repeat]
  · simp [toSpec, BSlhDsa128.Sets.TOY_D, hgt, qt, h1, hh, hq, hk, ha, hfq, hz, hlgw, hlc, ht, Array.repeat]

theorem sets_ALL_spec :
    b_slh_dsa_128.sets.ALL ⦃ a =>
      canonical (a.val[0]'(by simp)).2 = true ∧ toSpec (a.val[0]'(by simp)).2 = BSlhDsa128.Sets.B_SLH_DSA_128 ⦄ := by
  unfold b_slh_dsa_128.sets.ALL
  apply spec_bind sets_B_SLH_DSA_128_spec
  intro p ⟨hc0, hs0⟩
  simp only [spec_ok]
  exact ⟨hc0, hs0⟩

theorem sets_TOYS_spec :
    b_slh_dsa_128.sets.TOYS ⦃ a =>
      canonical (a.val[0]'(by simp)).2 = true ∧ toSpec (a.val[0]'(by simp)).2 = BSlhDsa128.Sets.TOY_A ∧
      canonical (a.val[1]'(by simp)).2 = true ∧ toSpec (a.val[1]'(by simp)).2 = BSlhDsa128.Sets.TOY_B ∧
      canonical (a.val[2]'(by simp)).2 = true ∧ toSpec (a.val[2]'(by simp)).2 = BSlhDsa128.Sets.TOY_C ∧
      canonical (a.val[3]'(by simp)).2 = true ∧ toSpec (a.val[3]'(by simp)).2 = BSlhDsa128.Sets.TOY_D ⦄ := by
  unfold b_slh_dsa_128.sets.TOYS
  apply spec_bind sets_TOY_A_spec
  intro p ⟨hc0, hs0⟩
  apply spec_bind sets_TOY_B_spec
  intro p1 ⟨hc1, hs1⟩
  apply spec_bind sets_TOY_C_spec
  intro p2 ⟨hc2, hs2⟩
  apply spec_bind sets_TOY_D_spec
  intro p3 ⟨hc3, hs3⟩
  simp only [spec_ok]
  exact ⟨hc0, hs0, hc1, hs1, hc2, hs2, hc3, hs3⟩

/-- Production set `B_SLH_DSA_128`: `verify` refines `BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128` with no panic on any input. -/
theorem verify_refines_B_SLH_DSA_128 [HashModel] (pk : Array U8 32#usize) (ctx msg sig : Slice U8) :
    (do let rp ← b_slh_dsa_128.sets.B_SLH_DSA_128; b_slh_dsa_128.verify rp pk ctx msg sig) ⦃ b =>
      b = BSlhDsa128.verify BSlhDsa128.Sets.B_SLH_DSA_128 (b_slh_dsa_128.toBytes pk.val)
        (b_slh_dsa_128.toBytes ctx.val) (b_slh_dsa_128.toBytes msg.val) (b_slh_dsa_128.toBytes sig.val) ⦄ := by
  apply spec_bind sets_B_SLH_DSA_128_spec
  intro rp ⟨hc, hs⟩
  apply spec_mono (verify_refines_valid rp pk ctx msg sig hc)
  intro b hb; rw [hb, hs]

end BSlhDsa128.Refine
