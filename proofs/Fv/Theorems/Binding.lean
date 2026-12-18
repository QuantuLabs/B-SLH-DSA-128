import Fv.Theorems.Complete
import Fv.Theorems.Digest

/-! # Parameter binding theorems (SPEC v0.3 "Parameter binding")

Proves the three structural consequences of binding the parameter set into `PK.seed′ = Trunc16(SHA-256(PK.seed ∥ ADRS(9) ∥ ENC))`:

1. **`ENC` injectivity and field determination** (`Params.decode_enc`, `Params.enc_injective`,
   `bindInput_injective`): `ENC` is 13 bytes, determines every field of a valid `Params` via an
   explicit inverse `Params.decode`, and is injective on valid parameter sets.
2. **Domain separation** (`boundSeed_sep`, `verifyT_tail_first16_ne`, `verifyT_log_disjoint`,
   `verifyT_sep`): for two distinct valid parameter sets `p1 ≠ p2` and the same `PK.seed`, either
   `boundSeed p1 seed ≠ boundSeed p2 seed` or `Collision (bindInput p1 seed) (bindInput p2 seed)`.
   When the derived seeds differ, every post-derivation verification hash input (`log.tail`, steps 1–3)
   of `p1` differs from every post-derivation verification hash input of `p2` on its first 16 bytes,
   and the full verification logs `log1` and `log2` (including step 0) are completely disjoint.
3. **Cross-set forgery consequence** (`verifyT_accept_root_preimage`, `cross_set_forgery`,
   `cross_set_replay`): without probability, for every `HashModel`, if a signature is accepted under
   `p2 ≠ p1` with a public key `seed ∥ pkRoot p1 seed skSeed` generated under `p1`, then either
   `bindInput p1 seed` and `bindInput p2 seed` collide under `Trunc16`, or `boundSeed p1 seed ≠ boundSeed p2 seed`
   and the final hash input `u` of `verifyT p2` is a `Trunc16`-preimage of `PK.root` forming a
   cross-domain `Trunc16`-collision with `honestRootInput p1 seed skSeed` (differing on its first 16
   bytes) that is distinct from every hash input of `p1` (both `bindInput p1 seed` and every
   `tweakInput (boundSeed p1 seed) a payload`). -/

namespace Fv

/-! ## Part (a): `ENC` length, explicit decoding, and injectivity -/

theorem Params.enc_length (p : Params) : p.enc.length = 13 := by
  simp [Params.enc, be_length]

/-- `ENC` of `B34_37C` (SPEC "Parameter binding"): `02 0d 16 00 02 08 0f 00 13 04 20 00 88`. -/
theorem Params.enc_B34_37C :
    Sets.B34_37C.enc = [0x02, 0x0d, 0x16, 0x00, 0x02, 0x08, 0x0f, 0x00, 0x13, 0x04, 0x20, 0x00, 0x88] := by
  decide

/-- `ENC` of `B32_37` (SPEC "Parameter binding"): `02 0c 15 00 04 08 0f 00 13 04 20 00 88`. -/
theorem Params.enc_B32_37 :
    Sets.B32_37.enc = [0x02, 0x0c, 0x15, 0x00, 0x04, 0x08, 0x0f, 0x00, 0x13, 0x04, 0x20, 0x00, 0x88] := by
  decide

/-- Explicit inverse of `Params.enc`: recovers every parameter field from the 13 bytes of `ENC`. -/
def Params.decode (bs : Bytes) : Params :=
  let d := toNat (slice bs 0 1)
  { heights := [toNat (slice bs 1 1), toNat (slice bs 2 1)].take d
    quats := [toNat (slice bs 3 1), toNat (slice bs 4 1)].take d
    k := toNat (slice bs 5 1)
    a := toNat (slice bs 6 1)
    fq := toNat (slice bs 7 1)
    z := toNat (slice bs 8 1)
    lgw := toNat (slice bs 9 1)
    l := toNat (slice bs 10 1)
    T := toNat (slice bs 11 2) }

private theorem slice_append_right {xs ys : Bytes} {off len : Nat} (h : xs.length ≤ off) :
    slice (xs ++ ys) off len = slice ys (off - xs.length) len := by
  unfold slice
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem slice_be_head {x n : Nat} {rest : Bytes} :
    slice (be x n ++ rest) 0 n = be x n := by
  unfold slice
  rw [List.drop_zero, List.take_left' (be_length x n)]

private theorem toNat_be1 {x : Nat} (hx : x < 256) : toNat (be x 1) = x := by
  rw [toNat_be, Nat.pow_one, Nat.mod_eq_of_lt hx]

private theorem toNat_be2 {x : Nat} (hx : x < 65536) : toNat (be x 2) = x := by
  rw [toNat_be, show (256 : Nat) ^ 2 = 65536 by decide, Nat.mod_eq_of_lt hx]

private theorem enc_slices (p : Params) :
    slice p.enc 0 1 = be p.d 1 ∧
    slice p.enc 1 1 = be (p.heights.getD 0 0) 1 ∧
    slice p.enc 2 1 = be (p.heights.getD 1 0) 1 ∧
    slice p.enc 3 1 = be (p.quats.getD 0 0) 1 ∧
    slice p.enc 4 1 = be (p.quats.getD 1 0) 1 ∧
    slice p.enc 5 1 = be p.k 1 ∧
    slice p.enc 6 1 = be p.a 1 ∧
    slice p.enc 7 1 = be p.fq 1 ∧
    slice p.enc 8 1 = be p.z 1 ∧
    slice p.enc 9 1 = be p.lgw 1 ∧
    slice p.enc 10 1 = be p.l 1 ∧
    slice p.enc 11 2 = be p.T 2 := by
  have he : p.enc = be p.d 1 ++ (be (p.heights.getD 0 0) 1 ++ (be (p.heights.getD 1 0) 1 ++
      (be (p.quats.getD 0 0) 1 ++ (be (p.quats.getD 1 0) 1 ++ (be p.k 1 ++ (be p.a 1 ++
      (be p.fq 1 ++ (be p.z 1 ++ (be p.lgw 1 ++ (be p.l 1 ++ be p.T 2)))))))))) := by
    simp [Params.enc, List.append_assoc]
  rw [he]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact slice_be_head
  · rw [slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length])]; exact slice_be_head
  · rw [slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length]), slice_append_right (by simp [be_length]),
      slice_append_right (by simp [be_length])]
    simp only [be_length, Nat.sub_self, slice, List.drop_zero]
    exact List.take_of_length_le (by simp [be_length])

/-- `ENC` determines every field of a valid parameter set: `Params.decode` is a left inverse of
`Params.enc` on valid parameters. -/
theorem Params.decode_enc {p : Params} (hp : p.valid = true) : Params.decode p.enc = p := by
  have hv := (Params.valid_iff p).mp hp
  have hd_pos := hv.d_pos
  have hd_le := hv.d_le
  have hk_le := hv.k_le
  have ha_le := hv.a_le
  have hfq := hv.fq_lt
  have hz_le := hv.z_le
  have hlgw_le := hv.lgw_le
  have hl_le := hv.l_le
  have hw_le := hv.w_le
  have hT_lt : p.T < 65536 := by
    have h1 := hv.T_lt
    have h2 : p.l * (p.w - 1) ≤ 128 * 255 := Nat.mul_le_mul hl_le (by omega)
    omega
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := enc_slices p
  have hd : toNat (slice p.enc 0 1) = p.d := by rw [s0, toNat_be1 (by omega)]
  have hk : toNat (slice p.enc 5 1) = p.k := by rw [s5, toNat_be1 (by omega)]
  have ha : toNat (slice p.enc 6 1) = p.a := by rw [s6, toNat_be1 (by omega)]
  have hfq' : toNat (slice p.enc 7 1) = p.fq := by rw [s7, toNat_be1 (by omega)]
  have hz : toNat (slice p.enc 8 1) = p.z := by rw [s8, toNat_be1 (by omega)]
  have hlgw : toNat (slice p.enc 9 1) = p.lgw := by rw [s9, toNat_be1 (by omega)]
  have hl : toNat (slice p.enc 10 1) = p.l := by rw [s10, toNat_be1 (by omega)]
  have hT : toNat (slice p.enc 11 2) = p.T := by rw [s11, toNat_be2 hT_lt]
  have hhq :
      [toNat (slice p.enc 1 1), toNat (slice p.enc 2 1)].take p.d = p.heights ∧
      [toNat (slice p.enc 3 1), toNat (slice p.enc 4 1)].take p.d = p.quats := by
    rcases (show p.d = 1 ∨ p.d = 2 by omega) with hd1 | hd2
    · cases hh : p.heights with
      | nil => simp [Params.d, hh] at hd1
      | cons h0 hs =>
        cases hs with
        | cons _ _ => simp [Params.d, hh] at hd1
        | nil =>
          cases hq : p.quats with
          | nil => have := hv.quats_length; rw [hq, hd1] at this; simp at this
          | cons q0 qs =>
            cases qs with
            | cons _ _ => have := hv.quats_length; rw [hq, hd1] at this; simp at this
            | nil =>
              have ht := hv.trees_ok
              simp only [Params.trees, hh, hq, List.zip_cons_cons, List.zip_nil_right, treesOK,
                Bool.and_eq_true, decide_eq_true_eq] at ht
              rw [s1, s3, hh, hq]
              simp only [List.getD_cons_zero, hd1]
              rw [toNat_be1 (by omega), toNat_be1 (by omega)]
              simp
    · cases hh : p.heights with
      | nil => simp [Params.d, hh] at hd2
      | cons h0 hs =>
        cases hs with
        | nil => simp [Params.d, hh] at hd2
        | cons h1 hs2 =>
          cases hs2 with
          | cons _ _ => simp [Params.d, hh] at hd2
          | nil =>
            cases hq : p.quats with
            | nil => have := hv.quats_length; rw [hq, hd2] at this; simp at this
            | cons q0 qs =>
              cases qs with
              | nil => have := hv.quats_length; rw [hq, hd2] at this; simp at this
              | cons q1 qs2 =>
                cases qs2 with
                | cons _ _ => have := hv.quats_length; rw [hq, hd2] at this; simp at this
                | nil =>
                  have ht := hv.trees_ok
                  simp only [Params.trees, hh, hq, List.zip_cons_cons, List.zip_nil_right, treesOK,
                    Bool.and_eq_true, decide_eq_true_eq] at ht
                  rw [s1, s2, s3, s4, hh, hq]
                  simp only [List.getD_cons_zero, List.getD_cons_succ, hd2]
                  rw [toNat_be1 (by omega), toNat_be1 (by omega), toNat_be1 (by omega), toNat_be1 (by omega)]
                  simp
  cases p with
  | mk heights quats k a fq z lgw l T =>
    simp only [Params.decode, hd, hk, ha, hfq', hz, hlgw, hl, hT, hhq.1, hhq.2]

/-- `ENC` is injective on valid parameter sets: two valid parameter sets with the same 13-byte
encoding are equal (and hence agree in every field). -/
theorem Params.enc_injective {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    (h : p1.enc = p2.enc) : p1 = p2 := by
  rw [← Params.decode_enc h1, ← Params.decode_enc h2, h]

/-- For valid parameter sets and seeds of equal length, the seed-derivation input
`PK.seed ∥ ADRS(9) ∥ ENC` determines both `PK.seed` and the parameter set. -/
theorem bindInput_injective {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    {seed1 seed2 : Bytes} (hs : seed1.length = seed2.length)
    (h : bindInput p1 seed1 = bindInput p2 seed2) : seed1 = seed2 ∧ p1 = p2 := by
  obtain ⟨hseed, henc⟩ := bindInput_inj hs h
  exact ⟨hseed, Params.enc_injective h1 h2 henc⟩

/-! ## Part (b): Derived-seed separation and verification-log disjointness -/

variable [HashModel]

/-- For two distinct valid parameter sets and the same `PK.seed`, either the derived seeds differ or
the two seed-derivation inputs form a `Trunc16` collision. -/
theorem boundSeed_sep {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    (hne : p1 ≠ p2) (seed : Bytes) :
    boundSeed p1 seed ≠ boundSeed p2 seed ∨ Collision (bindInput p1 seed) (bindInput p2 seed) := by
  by_cases h : boundSeed p1 seed = boundSeed p2 seed
  · right
    refine ⟨fun heq => hne (bindInput_injective h1 h2 rfl heq).2, ?_⟩
    exact h
  · exact Or.inl h

private theorem climb_log_tweakInput (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (ha : ∀ lv m, adrs lv m ≠ .params) :
    ∀ (bs : List Nat) (t pos : Nat) (node path : Bytes),
      ∀ u ∈ (climb seed adrs bs t pos node path).log,
        ∃ a payload, a ≠ .params ∧ u = tweakInput seed a payload
  | [], _, _, _, _, _, hu => by simp [climb] at hu
  | b :: bs, t, pos, node, path, u, hu => by
    simp only [climb, Traced.log_bind, th_log, List.cons_append, List.nil_append, List.mem_cons] at hu
    rcases hu with rfl | hrest
    · exact ⟨adrs (t + 1) (pos / 2 ^ b), _, ha _ _, rfl⟩
    · exact climb_log_tweakInput seed adrs ha bs (t + 1) (pos / 2 ^ b) _ _ u hrest

private theorem chain_log_tweakInput (seed : Bytes) (j g i : Nat) :
    ∀ (x : Bytes) (start s : Nat),
      ∀ u ∈ (chain seed j g i x start s).log,
        ∃ a payload, a ≠ .params ∧ u = tweakInput seed a payload
  | _, _, 0, _, hu => by simp [chain] at hu
  | x, start, s + 1, u, hu => by
    simp only [chain, Traced.log_bind, th_log, List.cons_append, List.nil_append, List.mem_cons] at hu
    rcases hu with rfl | hrest
    · exact ⟨.wotsHash j g i start, x, (fun h => by cases h), rfl⟩
    · exact chain_log_tweakInput seed j g i _ (start + 1) s u hrest

private theorem chainEnds_log_tweakInput (p : Params) (seed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (vals : Bytes) (i : Nat),
      ∀ u ∈ (chainEnds p seed j g cs vals i).log,
        ∃ a payload, a ≠ .params ∧ u = tweakInput seed a payload
  | [], _, _, _, hu => by simp [chainEnds] at hu
  | c :: cs, vals, i, u, hu => by
    simp only [chainEnds, Traced.log_bind, Traced.log_pure, List.append_nil, List.mem_append] at hu
    rcases hu with h1 | h2
    · exact chain_log_tweakInput seed j g i _ c (p.w - 1 - c) u h1
    · exact chainEnds_log_tweakInput p seed j g cs (vals.drop 16) (i + 1) u h2

private theorem wotsPkFromSig_log_tweakInput (p : Params) (seed : Bytes) (j g : Nat) (P ctr vals : Bytes) :
    ∀ u ∈ (wotsPkFromSig p seed j g P ctr vals).log,
      ∃ a payload, a ≠ .params ∧ u = tweakInput seed a payload := by
  intro u hu
  unfold wotsPkFromSig at hu
  simp only [Traced.log_bind, hash_log] at hu
  split at hu
  · simp only [Traced.log_pure, List.append_nil, List.mem_singleton] at hu
    exact ⟨.wotsDigest j g, P ++ ctr, (fun h => by cases h), hu⟩
  · simp only [Traced.log_bind, Traced.log_pure, th_log, List.append_nil, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with rfl | h1 | rfl
    · exact ⟨.wotsDigest j g, P ++ ctr, (fun h => by cases h), rfl⟩
    · exact chainEnds_log_tweakInput p seed j g _ vals 0 u h1
    · exact ⟨.wotsPk j g, _, (fun h => by cases h), rfl⟩

private theorem forsTops_log_tweakInput (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart),
      ∀ u ∈ (forsTops p seed g0 dg i fs).log,
        ∃ a payload, a ≠ .params ∧ u = tweakInput seed a payload
  | _, [], _, hu => by simp [forsTops] at hu
  | i, f :: fs, u, hu => by
    simp only [forsTops, Traced.log_bind, Traced.log_pure, th_log, climbTop_log, List.append_nil,
      List.mem_append, List.mem_singleton] at hu
    rcases hu with rfl | h1 | h2
    · exact ⟨forsAdrs g0 0 (i * 2 ^ p.a + forsIndex p dg i), f.sk, (fun h => by cases h), rfl⟩
    · exact climb_log_tweakInput seed (forsAdrs g0) (fun _ _ h => by cases h) _ 0 _ _ _ u h1
    · exact forsTops_log_tweakInput p seed g0 dg (i + 1) fs u h2

private theorem layers_log_tweakInput (p : Params) (seed : Bytes) (idx : Nat) :
    ∀ (j s : Nat) (ts : List (Nat × Nat)) (Ls : List LayerPart) (P : Bytes),
      ∀ u ∈ (layers p seed idx j s ts Ls P).log,
        ∃ a payload, a ≠ .params ∧ u = tweakInput seed a payload
  | _, _, [], _, _, _, hu => by simp [layers] at hu
  | _, _, _ :: _, [], _, _, hu => by simp [layers] at hu
  | j, s, (hj, qj) :: ts, L :: Ls, P, u, hu => by
    unfold layers at hu
    simp only [Traced.log_bind, List.mem_append] at hu
    rcases hu with h1 | hrest
    · exact wotsPkFromSig_log_tweakInput p seed j (idx / 2 ^ s) P L.ctr L.chains u h1
    · split at hrest
      · simp at hrest
      · cases ts with
        | nil =>
          simp only [Traced.log_bind, Traced.log_pure, List.append_nil] at hrest
          exact climb_log_tweakInput seed (treeAdrs j _) (fun _ _ h => by cases h) _ 0 _ _ _ u hrest
        | cons t' ts' =>
          simp only [Traced.log_bind, climbTop_log, List.mem_append] at hrest
          rcases hrest with hc | hnext
          · exact climb_log_tweakInput seed (treeAdrs j _) (fun _ _ h => by cases h) _ 0 _ _ _ u hc
          · exact layers_log_tweakInput p seed idx (j + 1) (s + hj) (t' :: ts') Ls _ u hnext

/-- Every post-derivation hash input of `verifyT` (i.e. every entry of `log.tail`, covering
verification steps 1–3) is a tweak input under `boundSeed p (pk.take 16)` with address type in 0–6
(not type 9). -/
theorem verifyT_log_tail_tweakInput (p : Params) (pk ctx msg sig : Bytes) :
    ∀ u ∈ (verifyT p pk ctx msg sig).log.tail,
      ∃ a payload, a ≠ .params ∧ u = tweakInput (boundSeed p (pk.take 16)) a payload := by
  intro u hu
  unfold verifyT at hu
  split at hu
  · simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log, List.cons_append,
      List.nil_append, List.tail_cons] at hu
    split at hu
    · simp only [Traced.log_bind, Traced.log_pure, List.append_nil, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | hfors | hlay
      · exact ⟨.msgDigest, _, (fun h => by cases h), rfl⟩
      · exact forsTops_log_tweakInput p _ _ _ 0 _ u hfors
      · exact layers_log_tweakInput p _ _ 0 0 p.trees _ _ u hlay
    · simp only [Traced.log_pure, List.mem_singleton] at hu
      exact ⟨.msgDigest, _, (fun h => by cases h), hu⟩
  · simp at hu

/-- Every post-derivation hash input of `verifyT` (`log.tail`, steps 1–3) begins with the 16-byte
derived seed `boundSeed p (pk.take 16)`. -/
theorem verifyT_log_tail_take16 (p : Params) (pk ctx msg sig : Bytes) :
    ∀ u ∈ (verifyT p pk ctx msg sig).log.tail, u.take 16 = boundSeed p (pk.take 16) := by
  intro u hu
  obtain ⟨a, payload, -, rfl⟩ := verifyT_log_tail_tweakInput p pk ctx msg sig u hu
  unfold tweakInput
  rw [List.append_assoc, List.take_left' (boundSeed_length p (pk.take 16))]

/-- Every hash input of `verifyT` is either step 0's `bindInput p (pk.take 16)` or a post-derivation
tweak input under `boundSeed p (pk.take 16)` with address `a ≠ .params`. -/
theorem verifyT_log_mem (p : Params) (pk ctx msg sig : Bytes) :
    ∀ u ∈ (verifyT p pk ctx msg sig).log,
      u = bindInput p (pk.take 16) ∨
      ∃ a payload, a ≠ .params ∧ u = tweakInput (boundSeed p (pk.take 16)) a payload := by
  intro u hu
  cases hlog : (verifyT p pk ctx msg sig).log with
  | nil => rw [hlog] at hu; simp at hu
  | cons x xs =>
    rw [hlog, List.mem_cons] at hu
    rcases hu with rfl | htail
    · left
      unfold verifyT at hlog
      split at hlog
      · simp only [Traced.log_bind, boundSeedT_log, List.cons_append, List.nil_append,
          List.cons.injEq] at hlog
        exact hlog.1.symm
      · simp at hlog
    · right
      exact verifyT_log_tail_tweakInput p pk ctx msg sig u (by rw [hlog]; exact htail)

/-- When the derived seeds of two verifications differ, every post-derivation hash input (`log.tail`,
steps 1–3) of the first verification differs from every post-derivation hash input of the second on
its first 16 bytes. -/
theorem verifyT_tail_first16_ne {p1 p2 : Params} {pk1 pk2 ctx1 msg1 sig1 ctx2 msg2 sig2 : Bytes}
    (hsep : boundSeed p1 (pk1.take 16) ≠ boundSeed p2 (pk2.take 16)) :
    ∀ u1 ∈ (verifyT p1 pk1 ctx1 msg1 sig1).log.tail,
    ∀ u2 ∈ (verifyT p2 pk2 ctx2 msg2 sig2).log.tail,
      u1.take 16 ≠ u2.take 16 := by
  intro u1 hu1 u2 hu2
  rw [verifyT_log_tail_take16 p1 pk1 ctx1 msg1 sig1 u1 hu1,
    verifyT_log_tail_take16 p2 pk2 ctx2 msg2 sig2 u2 hu2]
  exact hsep

/-- For two distinct valid parameter sets and the same 16-byte `PK.seed`, when their derived seeds
differ, the full verification hash logs (including step 0) are completely disjoint. -/
theorem verifyT_log_disjoint {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    (hne : p1 ≠ p2) {seed root1 root2 ctx1 msg1 sig1 ctx2 msg2 sig2 : Bytes}
    (hseed : seed.length = 16)
    (hsep : boundSeed p1 seed ≠ boundSeed p2 seed) :
    ∀ u1 ∈ (verifyT p1 (seed ++ root1) ctx1 msg1 sig1).log,
    ∀ u2 ∈ (verifyT p2 (seed ++ root2) ctx2 msg2 sig2).log,
      u1 ≠ u2 := by
  intro u1 hu1 u2 hu2 heq
  have hm1 := verifyT_log_mem p1 (seed ++ root1) ctx1 msg1 sig1 u1 hu1
  have hm2 := verifyT_log_mem p2 (seed ++ root2) ctx2 msg2 sig2 u2 hu2
  rw [List.take_left' hseed] at hm1 hm2
  rcases hm1 with rfl | ⟨a1, pl1, ha1, rfl⟩ <;> rcases hm2 with rfl | ⟨a2, pl2, ha2, rfl⟩
  · exact hne (bindInput_injective h1 h2 rfl heq).2
  · exact tweakInput_ne_bindInput (by rw [boundSeed_length, hseed]) ha2 heq.symm
  · exact tweakInput_ne_bindInput (by rw [boundSeed_length, hseed]) ha1 heq
  · have ht := congrArg (List.take 16) heq
    unfold tweakInput at ht
    rw [List.append_assoc, List.append_assoc, List.take_left' (boundSeed_length p1 seed),
      List.take_left' (boundSeed_length p2 seed)] at ht
    exact hsep ht

/-- Combined separation theorem for two distinct valid parameter sets and the same 16-byte `PK.seed`:
either the two step-0 seed-derivation inputs collide under `Trunc16`, or the derived seeds differ,
every post-derivation verification input (`log.tail`, steps 1–3) of one differs from every
post-derivation input of the other on its first 16 bytes, and the full verification logs (including
step 0) are completely disjoint. -/
theorem verifyT_sep {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    (hne : p1 ≠ p2) {seed root1 root2 ctx1 msg1 sig1 ctx2 msg2 sig2 : Bytes}
    (hseed : seed.length = 16) :
    Collision (bindInput p1 seed) (bindInput p2 seed) ∨
    (boundSeed p1 seed ≠ boundSeed p2 seed ∧
      (∀ u1 ∈ (verifyT p1 (seed ++ root1) ctx1 msg1 sig1).log.tail,
       ∀ u2 ∈ (verifyT p2 (seed ++ root2) ctx2 msg2 sig2).log.tail,
         u1.take 16 ≠ u2.take 16) ∧
      (∀ u1 ∈ (verifyT p1 (seed ++ root1) ctx1 msg1 sig1).log,
       ∀ u2 ∈ (verifyT p2 (seed ++ root2) ctx2 msg2 sig2).log,
         u1 ≠ u2)) := by
  rcases boundSeed_sep h1 h2 hne seed with hsep | hcol
  · right
    refine ⟨hsep, ?_, verifyT_log_disjoint h1 h2 hne hseed hsep⟩
    have hsep' : boundSeed p1 ((seed ++ root1).take 16) ≠ boundSeed p2 ((seed ++ root2).take 16) := by
      rwa [List.take_left' hseed, List.take_left' hseed]
    exact verifyT_tail_first16_ne hsep'
  · exact Or.inl hcol

/-! ## Part (c): Cross-set forgery consequence (without probability) -/

/-- The address of the final Type-2 hash that produces `PK.root`: the root of tree 0 at the top
layer `d − 1`, at level `h_{d−1} − q_{d−1}`. -/
def honestRootAdrs (p : Params) : Adrs :=
  let t := p.trees.getLast?.getD (0, 0)
  .tree (p.d - 1) 0 (t.1 - t.2) 0

/-- The payload hashed at `honestRootAdrs p` to produce `pkRoot p seed skSeed`: the concatenated
children of the top-tree root. -/
def honestRootPayload (p : Params) (seed skSeed : Bytes) : Bytes :=
  let seed' := boundSeed p seed
  let t := p.trees.getLast?.getD (0, 0)
  match (sched t.1 t.2).reverse with
  | [] => []
  | b :: rs =>
    ((List.range (2 ^ b)).map fun c =>
      (treeNode seed' (treeAdrs (p.d - 1) 0) (wotsLeaf p seed' skSeed (p.d - 1) 0 t.1) rs c).val).flatten

/-- The exact Type-2 hash input whose truncated hash is `pkRoot p seed skSeed`. -/
def honestRootInput (p : Params) (seed skSeed : Bytes) : Bytes :=
  tweakInput (boundSeed p seed) (honestRootAdrs p) (honestRootPayload p seed skSeed)

omit [HashModel] in
private theorem trees_getLast_ok {p : Params} (hv : p.Valid) :
    let t := p.trees.getLast?.getD (0, 0)
    1 ≤ t.1 ∧ t.1 ≤ 32 ∧ 2 * t.2 ≤ t.1 := by
  have hne : p.trees ≠ [] := fun e => by
    have := hv.d_pos; rw [← hv.trees_length, e] at this; simp at this
  have hmem : p.trees.getLast?.getD (0, 0) ∈ p.trees := by
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact List.getLast_mem hne
  exact treesOK_mem hv.trees_ok _ hmem

/-- For valid parameters, `pkRoot p seed skSeed` is `Trunc16` of `honestRootInput p seed skSeed`. -/
theorem pkRoot_eq_trunc_honestRootInput {p : Params} (hp : p.valid = true) (seed skSeed : Bytes) :
    pkRoot p seed skSeed = trunc (honestRootInput p seed skSeed) := by
  have hv := (Params.valid_iff p).mp hp
  obtain ⟨h1, -, hq⟩ := trees_getLast_ok hv
  let t := p.trees.getLast?.getD (0, 0)
  have hlen : (sched t.1 t.2).reverse.length = t.1 - t.2 := by
    rw [List.length_reverse, sched_length t.1 t.2 hq]
  have hpos : 0 < (sched t.1 t.2).reverse.length := by dsimp only [t] at hlen ⊢; omega
  unfold pkRoot treeRoot honestRootInput honestRootAdrs honestRootPayload
  dsimp only [t] at hlen hpos ⊢
  cases hrev : (sched (p.trees.getLast?.getD (0, 0)).1 (p.trees.getLast?.getD (0, 0)).2).reverse with
  | nil => rw [hrev] at hpos; simp at hpos
  | cons b rs =>
    rw [hrev, List.length_cons] at hlen
    simp only [treeNode, Traced.val_bind, Traced.forList_val, th_val, Nat.zero_mul, Nat.zero_add,
      treeAdrs, hlen]

private theorem climb_val_eq_trunc_last (seed : Bytes) (adrs : Nat → Nat → Adrs) :
    ∀ (bs : List Nat) (t0 pos : Nat) (node path : Bytes), bs ≠ [] →
      ∃ payload,
        let u := tweakInput seed (adrs (t0 + bs.length) (pos / 2 ^ bs.sum)) payload
        (climb seed adrs bs t0 pos node path).log.getLast? = some u ∧
        (climb seed adrs bs t0 pos node path).val = trunc u
  | [], _, _, _, _, hne => absurd rfl hne
  | [b], t0, pos, node, path, _ =>
    ⟨withNode (path.take (16 * (2 ^ b - 1))) node (pos % 2 ^ b), by
      simp [climb]⟩
  | b :: b' :: bs, t0, pos, node, path, _ => by
    obtain ⟨payload, hlast, hval⟩ := climb_val_eq_trunc_last seed adrs (b' :: bs) (t0 + 1) (pos / 2 ^ b)
      (th seed (adrs (t0 + 1) (pos / 2 ^ b)) (withNode (path.take (16 * (2 ^ b - 1))) node (pos % 2 ^ b))).val
      (path.drop (16 * (2 ^ b - 1))) (by simp)
    have hlen_eq : t0 + 1 + (b' :: bs).length = t0 + (b :: b' :: bs).length := by simp; omega
    have hdiv_eq : pos / 2 ^ b / 2 ^ (b' :: bs).sum = pos / 2 ^ (b :: b' :: bs).sum := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      rfl
    refine ⟨payload, ?_, ?_⟩
    · conv => lhs; rw [climb]
      rw [Traced.log_bind, th_log, List.cons_append, List.nil_append]
      have hne_rec : (climb seed adrs (b' :: bs) (t0 + 1) (pos / 2 ^ b)
          (th seed (adrs (t0 + 1) (pos / 2 ^ b)) (withNode (path.take (16 * (2 ^ b - 1))) node (pos % 2 ^ b))).val
          (path.drop (16 * (2 ^ b - 1)))).log ≠ [] := by
        intro heq; rw [heq] at hlast; simp at hlast
      rw [List.getLast?_cons_of_ne_nil hne_rec, hlast, hlen_eq, hdiv_eq]
    · conv => lhs; rw [climb]
      rw [Traced.val_bind, hval, hlen_eq, hdiv_eq]

omit [HashModel] in
private theorem getLast?_append_of_ne_nil {α : Type} {xs ys : List α} (hy : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.getLast?_cons_of_ne_nil (by intro h; exact hy (List.append_eq_nil_iff.mp h).2), ih]

/-- Every accepting verification produces, as the final hash call in its log, a Type-2 input at
`honestRootAdrs p` under `boundSeed p (pk.take 16)` whose `Trunc16` digest equals `pk.drop 16`. -/
theorem verifyT_accept_root_preimage {p : Params} {pk ctx msg sig : Bytes}
    (h : verify p pk ctx msg sig = true) :
    ∃ payload,
      let u := tweakInput (boundSeed p (pk.take 16)) (honestRootAdrs p) payload
      (verifyT p pk ctx msg sig).log.getLast? = some u ∧
      u ∈ (verifyT p pk ctx msg sig).log ∧
      trunc u = pk.drop 16 := by
  unfold verify verifyT at h
  split at h
  · rename_i hc
    have hv := (Params.valid_iff p).mp hc.1
    have hwf := parse_wellFormed p sig hc.2.2.2
    simp only [Traced.val_bind, boundSeedT_val] at h
    split at h
    · rename_i hz
      simp only [Traced.val_bind, Traced.val_pure, decide_eq_true_eq] at h
      let seed' := boundSeed p (pk.take 16)
      let root := pk.drop 16
      let s := parse p sig
      let dg := (hash (msgInput seed' root s.r ctx msg s.ctr)).val
      let idx := leafIndex p dg
      let P0 := (forsTops p seed' idx dg 0 s.fors).val.flatten
      have hidx_lt : idx < 2 ^ p.h := leafIndex_lt p dg
      have hlog_ver : (verifyT p pk ctx msg sig).log =
          (bindInput p (pk.take 16) :: msgInput seed' root s.r ctx msg s.ctr ::
            (forsTops p seed' idx dg 0 s.fors).log) ++
          (layers p seed' idx 0 0 p.trees s.layers P0).log := by
        unfold verifyT
        rw [ite_eq_left hc]
        simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log, hz, ↓reduceIte,
          Traced.log_pure, List.append_nil, List.cons_append, List.nil_append, seed', root, s, dg, idx, P0]
      have hLlen := hwf.2.2.2.2.1
      have hlay_last : ∃ payload,
          let u := tweakInput seed' (honestRootAdrs p) payload
          (layers p seed' idx 0 0 p.trees s.layers P0).log.getLast? = some u ∧
          trunc u = root := by
        have hd_cases : p.d = 1 ∨ p.d = 2 := by have := hv.d_pos; have := hv.d_le; omega
        rcases hd_cases with hd1 | hd2
        · cases hh : p.heights with
          | nil => simp [Params.d, hh] at hd1
          | cons h0 hs =>
            cases hs with
            | cons _ _ => simp [Params.d, hh] at hd1
            | nil =>
              cases hq_eq : p.quats with
              | nil => have := hv.quats_length; rw [hq_eq, hd1] at this; simp at this
              | cons q0 qs_l =>
                cases qs_l with
                | cons _ _ => have := hv.quats_length; rw [hq_eq, hd1] at this; simp at this
                | nil =>
                  have htrees : p.trees = [(h0, q0)] := by simp [Params.trees, hh, hq_eq]
                  have hok := hv.trees_ok
                  rw [htrees] at hok hLlen h ⊢
                  simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
                  cases hLs : s.layers with
                  | nil => rw [hLs] at hLlen; simp at hLlen
                  | cons L0 Ls' =>
                    cases Ls' with
                    | cons _ _ => rw [hLs] at hLlen; simp at hLlen
                    | nil =>
                      have hph : p.h = h0 := by simp [Params.h, hh]
                      have hidx0 : idx < 2 ^ h0 := hph ▸ hidx_lt
                      change (layers p seed' idx 0 0 [(h0, q0)] s.layers P0).val = some root at h
                      rw [hLs] at h
                      simp only [layers, Nat.pow_zero, Nat.div_one, Traced.val_bind] at h
                      cases hr0 : (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).val with
                      | none => simp [hr0] at h
                      | some pk0 =>
                        rw [hr0] at h
                        simp only [Traced.val_bind, Traced.val_pure, Option.some.injEq,
                          Nat.div_eq_of_lt hidx0, Nat.mod_eq_of_lt hidx0] at h
                        have hne_s : sched h0 q0 ≠ [] := fun e => by
                          have := sched_length h0 q0 hok.2; rw [e] at this; simp at this; omega
                        obtain ⟨payload, hcl_last, hcl_val⟩ :=
                          climb_val_eq_trunc_last seed' (treeAdrs 0 0) (sched h0 q0) 0 idx pk0 L0.path hne_s
                        have hsum : (sched h0 q0).sum = h0 := sched_sum h0 q0 hok.2
                        have hlen_s : (sched h0 q0).length = h0 - q0 := sched_length h0 q0 hok.2
                        have hadrs : treeAdrs 0 0 (0 + (sched h0 q0).length) (idx / 2 ^ (sched h0 q0).sum) =
                            honestRootAdrs p := by
                          rw [Nat.zero_add, hlen_s, hsum, Nat.div_eq_of_lt hidx0]
                          simp [honestRootAdrs, htrees, hd1, treeAdrs]
                        rw [hadrs] at hcl_last hcl_val
                        refine ⟨payload, ?_, hcl_val.symm.trans h⟩
                        simp only [layers, Nat.pow_zero, Nat.div_one, Traced.log_bind, hr0, Traced.log_pure,
                          List.append_nil, Nat.div_eq_of_lt hidx0, Nat.mod_eq_of_lt hidx0]
                        have hne_log : (climb seed' (treeAdrs 0 0) (sched h0 q0) 0 idx pk0 L0.path).log ≠ [] := by
                          intro heq; rw [heq] at hcl_last; simp at hcl_last
                        rw [getLast?_append_of_ne_nil hne_log, hcl_last]
        · cases hh : p.heights with
          | nil => simp [Params.d, hh] at hd2
          | cons h0 hs =>
            cases hs with
            | nil => simp [Params.d, hh] at hd2
            | cons h1 hs2 =>
              cases hs2 with
              | cons _ _ => simp [Params.d, hh] at hd2
              | nil =>
                cases hq_eq : p.quats with
                | nil => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
                | cons q0 qs1 =>
                  cases qs1 with
                  | nil => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
                  | cons q1 qs2 =>
                    cases qs2 with
                    | cons _ _ => have := hv.quats_length; rw [hq_eq, hd2] at this; simp at this
                    | nil =>
                      have htrees : p.trees = [(h0, q0), (h1, q1)] := by simp [Params.trees, hh, hq_eq]
                      have hok := hv.trees_ok
                      rw [htrees] at hok hLlen h ⊢
                      obtain ⟨-, hok1⟩ := treesOK_cons hok
                      simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok1
                      cases hLs : s.layers with
                      | nil => rw [hLs] at hLlen; simp at hLlen
                      | cons L0 Ls1 =>
                        cases Ls1 with
                        | nil => rw [hLs] at hLlen; simp at hLlen
                        | cons L1 Ls2 =>
                          cases Ls2 with
                          | cons _ _ => rw [hLs] at hLlen; simp at hLlen
                          | nil =>
                            have hph : p.h = h0 + h1 := by simp [Params.h, hh]
                            have hg1_lt : idx / 2 ^ h0 < 2 ^ h1 := by
                              apply Nat.div_lt_of_lt_mul
                              rw [← Nat.pow_add]; exact hph ▸ hidx_lt
                            change (layers p seed' idx 0 0 [(h0, q0), (h1, q1)] s.layers P0).val = some root at h
                            rw [hLs] at h
                            simp only [layers, Nat.pow_zero, Nat.div_one, Nat.zero_add, Traced.val_bind] at h
                            cases hr0 : (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).val with
                            | none => simp [hr0] at h
                            | some pk0 =>
                              rw [hr0] at h
                              simp only [Traced.val_bind] at h
                              let P1 := (climbTop seed' (treeAdrs 0 (idx / 2 ^ h0)) (sched (h0 - 1) q0)
                                (idx % 2 ^ h0) pk0 L0.path).val
                              cases hr1 : (wotsPkFromSig p seed' 1 (idx / 2 ^ h0) P1 L1.ctr L1.chains).val with
                              | none =>
                                change (match (wotsPkFromSig p seed' 1 (idx / 2 ^ h0) P1 L1.ctr L1.chains).val with
                                  | none => pure none
                                  | some pk => do
                                    let r ← climb seed' (treeAdrs 1 (idx / 2 ^ h0 / 2 ^ h1)) (sched h1 q1) 0
                                      (idx / 2 ^ h0 % 2 ^ h1) pk L1.path
                                    pure (some r)).val = some root at h
                                simp [hr1] at h
                              | some pk1 =>
                                have hcl1 : (climb seed' (treeAdrs 1 0) (sched h1 q1) 0 (idx / 2 ^ h0) pk1 L1.path).val = root := by
                                  change (match (wotsPkFromSig p seed' 1 (idx / 2 ^ h0) P1 L1.ctr L1.chains).val with
                                    | none => pure none
                                    | some pk => do
                                      let r ← climb seed' (treeAdrs 1 (idx / 2 ^ h0 / 2 ^ h1)) (sched h1 q1) 0
                                        (idx / 2 ^ h0 % 2 ^ h1) pk L1.path
                                      pure (some r)).val = some root at h
                                  rw [hr1] at h
                                  simp only [Traced.val_bind, Traced.val_pure, Option.some.injEq,
                                    Nat.div_eq_of_lt hg1_lt, Nat.mod_eq_of_lt hg1_lt] at h
                                  exact h
                                have hne_s : sched h1 q1 ≠ [] := fun e => by
                                  have := sched_length h1 q1 hok1.2; rw [e] at this; simp at this; omega
                                obtain ⟨payload, hcl_last, hcl_val⟩ :=
                                  climb_val_eq_trunc_last seed' (treeAdrs 1 0) (sched h1 q1) 0 (idx / 2 ^ h0) pk1 L1.path hne_s
                                have hsum : (sched h1 q1).sum = h1 := sched_sum h1 q1 hok1.2
                                have hlen_s : (sched h1 q1).length = h1 - q1 := sched_length h1 q1 hok1.2
                                have hadrs : treeAdrs 1 0 (0 + (sched h1 q1).length) (idx / 2 ^ h0 / 2 ^ (sched h1 q1).sum) =
                                    honestRootAdrs p := by
                                  rw [Nat.zero_add, hlen_s, hsum, Nat.div_eq_of_lt hg1_lt]
                                  simp [honestRootAdrs, htrees, hd2, treeAdrs]
                                rw [hadrs] at hcl_last hcl_val
                                refine ⟨payload, ?_, hcl_val.symm.trans hcl1⟩
                                have hlog2 : (layers p seed' idx 0 0 [(h0, q0), (h1, q1)] [L0, L1] P0).log =
                                    ((wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).log ++
                                      (climbTop seed' (treeAdrs 0 (idx / 2 ^ h0)) (sched (h0 - 1) q0)
                                        (idx % 2 ^ h0) pk0 L0.path).log ++
                                      (wotsPkFromSig p seed' 1 (idx / 2 ^ h0) P1 L1.ctr L1.chains).log) ++
                                    (climb seed' (treeAdrs 1 0) (sched h1 q1) 0 (idx / 2 ^ h0) pk1 L1.path).log := by
                                  simp only [layers, Nat.pow_zero, Nat.div_one, Nat.zero_add,
                                    Traced.log_bind, hr0, hr1, Traced.log_pure, List.append_nil,
                                    Nat.div_eq_of_lt hg1_lt, Nat.mod_eq_of_lt hg1_lt, List.append_assoc, P1]
                                have hne_log : (climb seed' (treeAdrs 1 0) (sched h1 q1) 0 (idx / 2 ^ h0) pk1 L1.path).log ≠ [] := by
                                  intro heq; rw [heq] at hcl_last; simp at hcl_last
                                rw [hlog2, getLast?_append_of_ne_nil hne_log, hcl_last]
      obtain ⟨payload, hlast, htrunc⟩ := hlay_last
      have hne_lay : (layers p seed' idx 0 0 p.trees s.layers P0).log ≠ [] := by
        intro heq; rw [heq] at hlast; simp at hlast
      have hgl : (verifyT p pk ctx msg sig).log.getLast? =
          some (tweakInput seed' (honestRootAdrs p) payload) := by
        rw [hlog_ver, getLast?_append_of_ne_nil hne_lay, hlast]
      exact ⟨payload, hgl, List.mem_of_getLast? hgl, htrunc⟩
    · simp at h
  · simp at h

/-- **Cross-set forgery consequence (deterministic, any `HashModel`)**: if a public key
`seed ∥ pkRoot p1 seed skSeed` generated under a valid parameter set `p1` verifies any `(ctx, msg, sig)`
under a different valid parameter set `p2 ≠ p1`, then either:

1. `Collision (bindInput p1 seed) (bindInput p2 seed)` (a `Trunc16` collision of the two
   parameter-binding inputs), or
2. `boundSeed p1 seed ≠ boundSeed p2 seed` and the final hash input `u` of `verifyT p2` (at `p2`'s
   top-tree root address under `boundSeed p2 seed`) satisfies:
   - `trunc u = pkRoot p1 seed skSeed` (a `Trunc16`-preimage of `PK.root`),
   - `Collision u (honestRootInput p1 seed skSeed)` (a cross-domain `Trunc16` second-preimage collision),
   - `u.take 16 ≠ (honestRootInput p1 seed skSeed).take 16` (distinct first 16 bytes), and
   - `u` is distinct from `bindInput p1 seed` and from every `tweakInput (boundSeed p1 seed) a pl`
     (completely disjoint from every hash input of `p1`'s keygen, signing, and verification). -/
theorem cross_set_forgery {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    (hne : p1 ≠ p2) {seed skSeed ctx msg sig : Bytes} (hseed : seed.length = 16)
    (hver : verify p2 (seed ++ pkRoot p1 seed skSeed) ctx msg sig = true) :
    Collision (bindInput p1 seed) (bindInput p2 seed) ∨
    (boundSeed p1 seed ≠ boundSeed p2 seed ∧
      ∃ payload,
        let u := tweakInput (boundSeed p2 seed) (honestRootAdrs p2) payload
        (verifyT p2 (seed ++ pkRoot p1 seed skSeed) ctx msg sig).log.getLast? = some u ∧
        u ∈ (verifyT p2 (seed ++ pkRoot p1 seed skSeed) ctx msg sig).log ∧
        trunc u = pkRoot p1 seed skSeed ∧
        Collision u (honestRootInput p1 seed skSeed) ∧
        u.take 16 ≠ (honestRootInput p1 seed skSeed).take 16 ∧
        u ≠ bindInput p1 seed ∧
        ∀ (a : Adrs) (pl : Bytes), u ≠ tweakInput (boundSeed p1 seed) a pl) := by
  rcases boundSeed_sep h1 h2 hne seed with hsep | hcol
  · right
    obtain ⟨payload, hlast, hmem, htrunc⟩ := verifyT_accept_root_preimage hver
    rw [List.take_left' hseed] at hlast hmem htrunc
    rw [List.drop_left' hseed] at htrunc
    let u := tweakInput (boundSeed p2 seed) (honestRootAdrs p2) payload
    have hu16 : u.take 16 = boundSeed p2 seed := by
      unfold u tweakInput
      rw [List.append_assoc, List.take_left' (boundSeed_length p2 seed)]
    have hroot16 : (honestRootInput p1 seed skSeed).take 16 = boundSeed p1 seed := by
      unfold honestRootInput tweakInput
      rw [List.append_assoc, List.take_left' (boundSeed_length p1 seed)]
    have h16_ne : u.take 16 ≠ (honestRootInput p1 seed skSeed).take 16 := by
      rw [hu16, hroot16]; exact Ne.symm hsep
    have hu_ne_root : u ≠ honestRootInput p1 seed skSeed := fun heq => h16_ne (congrArg (List.take 16) heq)
    have hu_col : Collision u (honestRootInput p1 seed skSeed) :=
      ⟨hu_ne_root, htrunc.trans (pkRoot_eq_trunc_honestRootInput h1 seed skSeed)⟩
    have hu_ne_bind : u ≠ bindInput p1 seed :=
      tweakInput_ne_bindInput (by rw [boundSeed_length, hseed]) (fun h => by cases h)
    have hu_ne_p1 : ∀ (a : Adrs) (pl : Bytes), u ≠ tweakInput (boundSeed p1 seed) a pl := by
      intro a pl heq
      have ht := congrArg (List.take 16) heq
      rw [hu16] at ht
      unfold tweakInput at ht
      rw [List.append_assoc, List.take_left' (boundSeed_length p1 seed)] at ht
      exact hsep ht.symm
    exact ⟨hsep, payload, hlast, hmem, htrunc, hu_col, h16_ne, hu_ne_bind, hu_ne_p1⟩
  · exact Or.inl hcol

/-- Corollary for cross-set replay of an honest `p1` signature under `p2 ≠ p1`. -/
theorem cross_set_replay {p1 p2 : Params} (h1 : p1.valid = true) (h2 : p2.valid = true)
    (hne : p1 ≠ p2) {seed skSeed R ctr ctx msg : Bytes} {wctr : Nat → Nat → Bytes → Bytes}
    (hseed : seed.length = 16)
    (hver : verify p2 (seed ++ pkRoot p1 seed skSeed) ctx msg
      (sign p1 seed skSeed R ctr wctr ctx msg).bytes = true) :
    Collision (bindInput p1 seed) (bindInput p2 seed) ∨
    (boundSeed p1 seed ≠ boundSeed p2 seed ∧
      ∃ payload,
        let u := tweakInput (boundSeed p2 seed) (honestRootAdrs p2) payload
        (verifyT p2 (seed ++ pkRoot p1 seed skSeed) ctx msg
          (sign p1 seed skSeed R ctr wctr ctx msg).bytes).log.getLast? = some u ∧
        u ∈ (verifyT p2 (seed ++ pkRoot p1 seed skSeed) ctx msg
          (sign p1 seed skSeed R ctr wctr ctx msg).bytes).log ∧
        trunc u = pkRoot p1 seed skSeed ∧
        Collision u (honestRootInput p1 seed skSeed) ∧
        u.take 16 ≠ (honestRootInput p1 seed skSeed).take 16 ∧
        u ≠ bindInput p1 seed ∧
        ∀ (a : Adrs) (pl : Bytes), u ≠ tweakInput (boundSeed p1 seed) a pl) :=
  cross_set_forgery h1 h2 hne hseed hver

end Fv
