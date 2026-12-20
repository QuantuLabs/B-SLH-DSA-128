import Fv.Security.EagerLazy
import Fv.Security.Concrete

/-! # SUF-CMA security against a uniformly random oracle with real counter searches

Extends `Fv.Security.Rom` to a game with uniform public values and the real counter searches:

1. **Real message-digest counter search (`sufCmaGameRealMsgCtr`,
   `rom_suf_cma_security_real_msg_ctr`)**: instead of drawing pre-conditioned valid signing digests
   from `unifValidDigests` with pinned `ctr = 0`, every fresh deterministic signing query draws a
   uniform randomizer `r ← unifSecret` and runs the real bounded counter search `c = 0, …, maxCtr−1`
   against the game's oracle, which draws unconditioned `unifDigestVec` at new inputs, recording every
   rejected `(u_c, v_c)` (`zeroOK = false`) in the oracle so the adversary sees true rejected digests,
   and signing with the first accepted counter `be c* 4`. The public table `(Y_pub, wctr)` is still fixed
   under `ValidPubTable`. Proves the same bound
   `(3·Q + 2·p.hashCalls) / 2^128 + (Q + 1)·epsBin q p.h p.a p.k p.z`.
2. **Uniform public table + real WOTS+C counter search (`sufCmaGameUniformPub`,
   `rom_suf_cma_security_uniform_pub`)**: instead of fixing `(Y_pub, wctr)` under `ValidPubTable`,
   samples every non-digest public address (`.params`, `.wotsPk`, `.tree`, `.forsTree`) uniformly
   from `unifDigestVec`, runs the real bounded WOTS+C counter search `c = 0, …, maxWotsCtr−1`
   drawing unconditioned `unifDigestVec` for every in-domain WOTS key `(j, g)`, records every
   rejected WOTS+C counter digest in the oracle (`rejWots`), and runs `sufCmaGameRealMsgCtrWithRej`.
   Proves the same bound with no `ValidPubTable` hypothesis.
3. **Concrete parameter-set corollaries** (`B34_37C_suf_cma_uniform_pub`,
   `B34_37C_suf_cma_uniform_pub_tight`, `B32_37_suf_cma_uniform_pub`,
   `B32_37_suf_cma_uniform_pub_tight`).

What stays idealised in `sufCmaGameUniformPub`: the randomizer `R` is uniform (no HMAC-SHA-256, no
`SK.prf`); a repeated `(ctx, msg)` request gets the cached first answer, so signing is deterministic; the
game returns `false` (the adversary loses) when a WOTS+C counter search exhausts `maxWotsCtr`, and the
signer refuses when the message-counter search exhausts `maxMsgCtr`; neither probability is bounded here.
One key, classical queries. -/

namespace Fv
namespace Security

open NNQ Dist Fv.Sets

/-! ## Section 1: Accepting `verifyT` only logs accepted WOTS+C digests -/

private theorem be4_inj {c1 c2 : Nat} (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32)
    (heq : be c1 4 = be c2 4) : c1 = c2 := by
  have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  have ht := congrArg toNat heq
  rw [toNat_be, toNat_be, hpow, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
  exact ht

private theorem climb_log_ne_wotsDigest [HashModel] {seed seed' payload : Bytes}
    (hs : seed.length = 16) (hs' : seed'.length = 16)
    {adrs : Nat → Nat → Adrs} (hne : ∀ t m, (adrs t m).type ≠ 5) {j g : Nat} :
    ∀ (bs : List Nat) (t pos : Nat) (node path : Bytes),
      tweakInput seed' (.wotsDigest j g) payload ∉ (climb seed adrs bs t pos node path).log
  | [], _, _, _, _ => by simp [climb]
  | b :: bs, t, pos, node, path => by
    simp only [climb, Traced.log_bind, th_log, List.mem_append, List.mem_singleton]
    rintro (heq | hrest)
    · exact tweakInput_ne_of_type_ne (hs'.trans hs.symm)
        (by simp [Adrs.type, Adrs.fields]; exact (hne (t + 1) (pos / 2 ^ b)).symm) heq
    · exact climb_log_ne_wotsDigest hs hs' hne bs (t + 1) (pos / 2 ^ b) _ _ hrest

private theorem climbTop_log_ne_wotsDigest [HashModel] {seed seed' payload : Bytes}
    (hs : seed.length = 16) (hs' : seed'.length = 16)
    {adrs : Nat → Nat → Adrs} (hne : ∀ t m, (adrs t m).type ≠ 5) {j g : Nat}
    (bs : List Nat) (pos : Nat) (node path : Bytes) :
    tweakInput seed' (.wotsDigest j g) payload ∉ (climbTop seed adrs bs pos node path).log := by
  simp only [climbTop, Traced.log_bind, Traced.log_pure, List.append_nil]
  exact climb_log_ne_wotsDigest hs hs' hne bs 0 pos node path

private theorem forsTops_log_ne_wotsDigest [HashModel] {p : Params} {seed seed' payload : Bytes}
    (hs : seed.length = 16) (hs' : seed'.length = 16) {g0 : Nat} {dg : Bytes} {j g : Nat} :
    ∀ (i : Nat) (fs : List ForsPart),
      tweakInput seed' (.wotsDigest j g) payload ∉ (forsTops p seed g0 dg i fs).log
  | _, [] => by simp [forsTops]
  | i, f :: fs => by
    simp only [forsTops, Traced.log_bind, Traced.log_pure, th_log, List.mem_append,
      List.mem_singleton, List.append_nil]
    rintro (heq | hcl | hrest)
    · exact tweakInput_ne_of_type_ne (hs'.trans hs.symm) (by simp [forsAdrs, Adrs.type, Adrs.fields]) heq
    · exact climbTop_log_ne_wotsDigest hs hs' (fun _ _ => by simp [forsAdrs, Adrs.type, Adrs.fields])
        _ _ _ _ hcl
    · exact forsTops_log_ne_wotsDigest hs hs' (i + 1) fs hrest

private theorem chain_log_ne_wotsDigest [HashModel] {seed seed' payload : Bytes}
    (hs : seed.length = 16) (hs' : seed'.length = 16) {j0 g0 i0 j g : Nat} :
    ∀ (x : Bytes) (start s : Nat),
      tweakInput seed' (.wotsDigest j g) payload ∉ (chain seed j0 g0 i0 x start s).log
  | _, _, 0 => by simp [chain]
  | x, start, s + 1 => by
    simp only [chain, Traced.log_bind, th_log, List.mem_append, List.mem_singleton]
    rintro (heq | hrest)
    · exact tweakInput_ne_of_type_ne (hs'.trans hs.symm) (by simp [Adrs.type, Adrs.fields]) heq
    · exact chain_log_ne_wotsDigest hs hs' _ (start + 1) s hrest

private theorem chainEnds_log_ne_wotsDigest [HashModel] {p : Params} {seed seed' payload : Bytes}
    (hs : seed.length = 16) (hs' : seed'.length = 16) {j0 g0 j g : Nat} :
    ∀ (cs : List Nat) (vals : Bytes) (i : Nat),
      tweakInput seed' (.wotsDigest j g) payload ∉ (chainEnds p seed j0 g0 cs vals i).log
  | [], _, _ => by simp [chainEnds]
  | c :: cs, vals, i => by
    simp only [chainEnds, Traced.log_bind, Traced.log_pure, List.mem_append, List.append_nil]
    rintro (hc | hrest)
    · exact chain_log_ne_wotsDigest hs hs' _ c _ hc
    · exact chainEnds_log_ne_wotsDigest hs hs' cs _ (i + 1) hrest

private theorem wotsPkFromSig_some_wotsDigest_ok [HashModel] {p : Params}
    {seed seed' payload : Bytes} (hs : seed.length = 16) (hs' : seed'.length = 16)
    {j0 g0 j g : Nat} {P ctr vals pkOut : Bytes}
    (hval : (wotsPkFromSig p seed j0 g0 P ctr vals).val = some pkOut)
    (hmem : tweakInput seed' (.wotsDigest j g) payload ∈ (wotsPkFromSig p seed j0 g0 P ctr vals).log) :
    (digits p (hash (tweakInput seed' (.wotsDigest j g) payload)).val).isSome = true := by
  unfold wotsPkFromSig at hval hmem
  cases hdig : digits p (hash (wotsDigestInput seed j0 g0 P ctr)).val with
  | none =>
    simp [Traced.val_bind, Traced.val_pure, hdig] at hval
  | some cs =>
    simp only [Traced.log_bind, Traced.log_pure, hash_log, th_log, hdig, List.mem_append,
      List.mem_singleton, List.append_nil] at hmem
    rcases hmem with heq | (hch | hpk)
    · rw [heq, hdig]; rfl
    · exact absurd hch (chainEnds_log_ne_wotsDigest hs hs' cs vals 0)
    · exact absurd hpk (tweakInput_ne_of_type_ne (hs'.trans hs.symm) (by simp [Adrs.type, Adrs.fields]))

private theorem layers_some_wotsDigest_ok [HashModel] {p : Params}
    {seed seed' payload : Bytes} (hs : seed.length = 16) (hs' : seed'.length = 16)
    {idx j g : Nat} :
    ∀ (j0 s : Nat) (ts : List (Nat × Nat)) (Ls : List LayerPart) (P rootOut : Bytes),
      (layers p seed idx j0 s ts Ls P).val = some rootOut →
      tweakInput seed' (.wotsDigest j g) payload ∈ (layers p seed idx j0 s ts Ls P).log →
      (digits p (hash (tweakInput seed' (.wotsDigest j g) payload)).val).isSome = true
  | _, _, [], _, _, _, hval, _ => by simp [layers] at hval
  | _, _, _ :: _, [], _, _, hval, _ => by simp [layers] at hval
  | j0, s, (hj, qj) :: ts, L :: Ls, P, rootOut, hval, hmem => by
    unfold layers at hval hmem
    cases hw : (wotsPkFromSig p seed j0 (idx / 2 ^ s) P L.ctr L.chains).val with
    | none => simp [Traced.val_bind, Traced.val_pure, hw] at hval
    | some pk =>
      cases ts with
      | nil =>
        simp only [Traced.log_bind, Traced.log_pure, hw, List.mem_append, List.append_nil] at hmem
        rcases hmem with h1 | h2
        · exact wotsPkFromSig_some_wotsDigest_ok hs hs' hw h1
        · exact absurd h2 (climb_log_ne_wotsDigest hs hs'
            (fun _ _ => by simp [treeAdrs, Adrs.type, Adrs.fields]) _ _ _ _ _)
      | cons t' ts' =>
        simp only [Traced.val_bind, hw] at hval
        simp only [Traced.log_bind, hw, List.mem_append] at hmem
        rcases hmem with h1 | (h2 | h3)
        · exact wotsPkFromSig_some_wotsDigest_ok hs hs' hw h1
        · exact absurd h2 (climbTop_log_ne_wotsDigest hs hs'
            (fun _ _ => by simp [treeAdrs, Adrs.type, Adrs.fields]) _ _ _ _)
        · exact layers_some_wotsDigest_ok hs hs' (j0 + 1) (s + hj) (t' :: ts') Ls _ rootOut hval h3

/-- Any type-5 (`wotsDigest`) input appearing in the log of an accepting `Fv.verifyT` run must
produce an accepted WOTS+C digest (`(digits p ...).isSome = true`). -/
theorem verifyT_accept_wotsDigest_ok [HashModel] {p : Params} {pk ctx msg sig : Bytes}
    (hver : verify p pk ctx msg sig = true)
    {seed' payload : Bytes} (hs' : seed'.length = 16) {j g : Nat}
    (hmem : tweakInput seed' (.wotsDigest j g) payload ∈ (verifyT p pk ctx msg sig).log) :
    (digits p (hash (tweakInput seed' (.wotsDigest j g) payload)).val).isSome = true := by
  unfold verify verifyT at hver
  unfold verifyT at hmem
  by_cases hcond : p.valid = true ∧ pk.length = 32 ∧ ctx.length ≤ 255 ∧ sig.length = p.sigLen
  · rw [ite_eq_left hcond] at hver hmem
    have hseed0_len : (pk.take 16).length = 16 := by simp [hcond.2.1]
    have hseed_len : (boundSeed p (pk.take 16)).length = 16 := by
      rw [← boundSeedT_val]; exact th_length ..
    cases hz : zeroOK p (hash (msgInput (boundSeed p (pk.take 16)) (pk.drop 16)
        (parse p sig).r ctx msg (parse p sig).ctr)).val with
    | false =>
      simp [Traced.val_bind, hz] at hver
    | true =>
      simp only [Traced.val_bind, Traced.val_pure, boundSeedT_val, hz, ↓reduceIte, decide_eq_true_eq] at hver
      simp only [Traced.log_bind, Traced.log_pure, boundSeedT_log, boundSeedT_val, hash_log, hz, ↓reduceIte,
        List.mem_append, List.mem_singleton, List.append_nil] at hmem
      rcases hmem with h0 | (h1 | (h2 | h3))
      · exact absurd h0 (tweakInput_ne_bindInput (hs'.trans hseed0_len.symm) (fun h => by cases h))
      · exact absurd h1 (tweakInput_ne_of_type_ne (hs'.trans hseed_len.symm) (by simp [Adrs.type, Adrs.fields]))
      · exact absurd h2 (forsTops_log_ne_wotsDigest hseed_len hs' 0 _)
      · exact layers_some_wotsDigest_ok hseed_len hs' 0 0 p.trees (parse p sig).layers _ (pk.drop 16) hver h3
  · rw [ite_eq_right hcond] at hver; cases hver

/-! ## Section 2: Rejected WOTS+C counter oracle table (`ValidRejWots`) -/

/-- Well-formed table of rejected WOTS+C counter digests `(u_c, v_c)` (`c < c*` with
`digits p v_c = none`) recorded during the real WOTS+C counter search. -/
def ValidRejWots (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32)) : Prop :=
  (rejWots.map Prod.fst).Nodup ∧
  ∀ kv ∈ rejWots,
    (∃ j g c, j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) ∧ c.length = 4 ∧
      c ≠ wctr j g (honestPY p Y_pub j g) ∧
      kv.1 = wotsDigestInput (boundSeedY Y_pub) j g (honestPY p Y_pub j g) c) ∧
    digits p kv.2.toList = none

theorem validRejWots_nil (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) : ValidRejWots p Y_pub wctr [] :=
  ⟨List.nodup_nil, by simp⟩

theorem validRejWots_not_honest {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (hpub : ValidPubTable p Y_pub wctr)
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {kv : Bytes × Vector UInt8 32} (hkv : kv ∈ rejWots) :
    ∀ a, IsKeyDomain p a → kv.1 ≠ honestInputY p seed skSeed Y_pub Y_sec wctr a := by
  obtain ⟨⟨j, g, c, hj, hg, hc, hne, hu⟩, -⟩ := hrej.2 kv hkv
  intro a hdom heq
  rw [hu] at heq
  cases a with
  | params =>
    exact tweakInput_ne_bindInput ((boundSeedY_length Y_pub).trans hseed.symm)
      (fun h => by cases h) heq
  | wotsDigest j' g' =>
    have hvalid := (Params.valid_iff p).mpr hv
    have hd1 : (Adrs.wotsDigest j g).InDomain p := ⟨hj, hg⟩
    have hd2 : (Adrs.wotsDigest j' g').InDomain p := hdom.1
    have hc' : (wctr j' g' (honestPY p Y_pub j' g')).length = 4 := (hpub j' hdom.1.1 g' hdom.1.2).1
    have hinj := wotsDigestInput_inj hvalid hd1 hd2 hc hc' heq
    obtain ⟨rfl, rfl, -, heqc⟩ := hinj
    exact hne heqc
  | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | msgDigest
  | wotsPrf _ _ _ | forsPrf _ _ =>
    exact tweakInput_ne_of_type_ne rfl (by simp [Adrs.type, Adrs.fields]) heq

theorem validRejWots_not_hidden {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (hpub : ValidPubTable p Y_pub wctr)
    {Ds : List (Vector UInt8 32)} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {kv : Bytes × Vector UInt8 32} (hkv : kv ∈ rejWots) :
    ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds kv.1 := by
  rintro ⟨a, hdom, -, hu⟩
  exact validRejWots_not_honest hv hseed hpub hrej hkv a hdom hu

theorem validRejWots_ne_msgInput {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {kv : Bytes × Vector UInt8 32} (hkv : kv ∈ rejWots)
    (root r ctx msg ctr : Bytes) :
    kv.1 ≠ msgInput (boundSeedY Y_pub) root r ctx msg ctr := by
  obtain ⟨⟨j, g, c, -, -, -, -, hu⟩, -⟩ := hrej.2 kv hkv
  rw [hu]
  exact tweakInput_ne_of_type_ne rfl (by simp [Adrs.type, Adrs.fields])

/-! ## Section 3: Real bounded message-digest counter search (`searchMsgCtr`) -/

/-- Real bounded message-digest counter search against the game's oracle `(detLookup, tbl)`: tries
`c, c+1, …, c+rem−1`, drawing unconditioned `unifDigestVec` on misses and recording every freshly
sampled `(u_c, v_c)` (both rejected and accepted) in `signed`, stopping at the first counter with
`zeroOK p v.toList = true`. -/
def searchMsgCtr (p : Params) (seed' root r ctx msg : Bytes)
    (detLookup : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) :
    Nat → Nat → List (Bytes × Vector UInt8 32) →
    Dist (Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32))
  | _, 0, signed => .pure (none, signed)
  | c, rem + 1, signed =>
    let ctr := be c 4
    let u := msgInput seed' root r ctx msg ctr
    match totalLookup (detLookup signed) tbl u with
    | some v =>
      if zeroOK p v.toList then
        .pure (some (ctr, v), signed)
      else
        searchMsgCtr p seed' root r ctx msg detLookup tbl (c + 1) rem signed
    | none =>
      .bind unifDigestVec fun v =>
      let signed' := (u, v) :: signed
      if zeroOK p v.toList then
        .pure (some (ctr, v), signed')
      else
        searchMsgCtr p seed' root r ctx msg detLookup tbl (c + 1) rem signed'

/-- Prepend the rejected prefix `rej` (at counters `c, c+1, …`) and optional accepted digest `acc`
(at counter `c + rej.length`) to `signed`. -/
def addCtrTrace (seed' root r ctx msg : Bytes) (c : Nat) :
    List (Vector UInt8 32) → Option (Vector UInt8 32) →
    List (Bytes × Vector UInt8 32) → List (Bytes × Vector UInt8 32)
  | [], none, signed => signed
  | [], some d, signed => (msgInput seed' root r ctx msg (be c 4), d) :: signed
  | v :: vs, acc, signed =>
    addCtrTrace seed' root r ctx msg (c + 1) vs acc ((msgInput seed' root r ctx msg (be c 4), v) :: signed)

private theorem searchMsgCtr_eq_sampleCtrTrace {p : Params} {seed skSeed root r ctx msg : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hroot : root.length = 16) (hr : r.length = 16) (hctx : ctx.length ≤ 255)
    (tbl : List (Bytes × Vector UInt8 32)) :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32))
      (F : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ),
      c + rem ≤ 2 ^ 32 →
      (∀ c', c ≤ c' → c' < c + rem →
        totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
          (msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4)) = none) →
      expect (searchMsgCtr p (boundSeedY Y_pub) root r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl c rem signed) F =
        expect (sampleCtrTrace p rem) fun tr =>
          F (tr.acc.map fun d => (be (c + tr.rej.length) 4, d),
             addCtrTrace (boundSeedY Y_pub) root r ctx msg c tr.rej tr.acc signed)
  | 0, c, signed, F, _, _ => by
    simp [searchMsgCtr, sampleCtrTrace, addCtrTrace, expect_pure]
  | rem + 1, c, signed, F, hbound, hfresh => by
    have hlu0 := hfresh c (Nat.le_refl c) (by omega)
    rw [searchMsgCtr, sampleCtrTrace]
    dsimp only
    rw [hlu0, expect_bind, expect_bind]
    refine expect_congr unifDigestVec fun v => ?_
    cases hz : zeroOK p v.toList with
    | true =>
      simp [expect_pure, addCtrTrace]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, expect_bind, expect_pure]
      have hfresh' : ∀ c', c + 1 ≤ c' → c' < (c + 1) + rem →
          totalLookup (detReal p seed skSeed Y_pub Y_sec wctr
            ((msgInput (boundSeedY Y_pub) root r ctx msg (be c 4), v) :: signed)) tbl
            (msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4)) = none := by
        intro c' hc1 hc2
        have hprev := hfresh c' (by omega) (by omega)
        have hne : msgInput (boundSeedY Y_pub) root r ctx msg (be c 4) ≠
            msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4) := by
          intro heq
          have hinj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
            hroot hroot hr hr hctx hctx (be_length c 4) (be_length c' 4) heq
          have hceq := be4_inj (by omega) (by omega) hinj.2.2.2.2.2
          omega
        unfold totalLookup detReal at hprev ⊢
        cases hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr
            (msgInput (boundSeedY Y_pub) root r ctx msg (be c' 4)) with
        | some _ => rw [hlh] at hprev; cases hprev
        | none =>
          rw [hlh] at hprev
          rw [lookupAssoc_cons_ne hne v signed]
          exact hprev
      rw [searchMsgCtr_eq_sampleCtrTrace hroot hr hctx tbl rem (c + 1)
          ((msgInput (boundSeedY Y_pub) root r ctx msg (be c 4), v) :: signed) F (by omega) hfresh']
      refine expect_congr (sampleCtrTrace p rem) fun tr => ?_
      have hlen : c + 1 + tr.rej.length = c + (v :: tr.rej).length := by simp; omega
      simp only [addCtrTrace, hlen]

private theorem searchMsgCtr_eq_rej_valid {p : Params} (hv : p.Valid)
    {seed skSeed root r ctx msg : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hroot : root.length = 16) (hr : r.length = 16) (hctx : ctx.length ≤ 255)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    (tbl signed : List (Bytes × Vector UInt8 32))
    (hfresh : ∀ c < maxCtr,
      totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
        (msgInput (boundSeedY Y_pub) root r ctx msg (be c 4)) = none)
    (F : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ) :
    expect (searchMsgCtr p (boundSeedY Y_pub) root r ctx msg
        (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) F =
      expect (sampleRejTrace p maxCtr) fun rTr =>
      expect (unifValidDigest p) fun d =>
        let acc := if rTr.2 then some d else none
        F (acc.map fun d' => (be rTr.1.length 4, d'),
           addCtrTrace (boundSeedY Y_pub) root r ctx msg 0 rTr.1 acc signed) := by
  rw [searchMsgCtr_eq_sampleCtrTrace hroot hr hctx tbl maxCtr 0 signed F (by omega) (fun c' _ hc2 => hfresh c' (by omega))]
  rw [sampleCtrTrace_eq_rej_valid hv maxCtr]
  refine expect_congr (sampleRejTrace p maxCtr) fun rTr => expect_congr (unifValidDigest p) fun d => ?_
  simp only [Nat.zero_add]

private theorem addCtrTrace_mem_iff (seed' root r ctx msg : Bytes) :
    ∀ (c : Nat) (rej : List (Vector UInt8 32)) (acc : Option (Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32)) (kv : Bytes × Vector UInt8 32),
      kv ∈ addCtrTrace seed' root r ctx msg c rej acc signed ↔
        kv ∈ signed ∨
        (∃ i < rej.length, rej[i]? = some kv.2 ∧ kv.1 = msgInput seed' root r ctx msg (be (c + i) 4)) ∨
        (∃ d, acc = some d ∧ kv = (msgInput seed' root r ctx msg (be (c + rej.length) 4), d))
  | c, [], none, signed, kv => by simp [addCtrTrace]
  | c, [], some d, signed, kv => by
    simp only [addCtrTrace, List.mem_cons, List.length_nil, Nat.not_lt_zero, false_and,
      exists_false, false_or, Option.some.injEq, Nat.add_zero, exists_eq_left']
    exact Or.comm
  | c, v :: vs, acc, signed, kv => by
    simp only [addCtrTrace]
    rw [addCtrTrace_mem_iff seed' root r ctx msg (c + 1) vs acc _ kv]
    simp only [List.mem_cons, List.length_cons]
    constructor
    · rintro ((rfl | hs) | ⟨i, hi, hget, hu⟩ | ⟨d, hacc, hkv⟩)
      · right; left; exact ⟨0, Nat.zero_lt_succ _, rfl, by simp⟩
      · exact Or.inl hs
      · right; left
        exact ⟨i + 1, Nat.succ_lt_succ hi, hget, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hu⟩
      · right; right
        exact ⟨d, hacc, by simpa [Nat.add_assoc, Nat.add_comm 1 vs.length] using hkv⟩
    · rintro (hs | ⟨i, hi, hget, hu⟩ | ⟨d, hacc, hkv⟩)
      · exact Or.inl (Or.inr hs)
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hget hu
          left; left
          cases kv; simp_all
        | succ i =>
          right; left
          exact ⟨i, Nat.lt_of_succ_lt_succ hi, hget, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hu⟩
      · right; right
        exact ⟨d, hacc, by simpa [Nat.add_assoc, Nat.add_comm 1 vs.length] using hkv⟩

private theorem addCtrTrace_nodup {seed' root r ctx msg : Bytes}
    (hs : seed'.length = 16) (hroot : root.length = 16) (hr : r.length = 16) (hctx : ctx.length ≤ 255) :
    ∀ (c : Nat) (rej : List (Vector UInt8 32)) (acc : Option (Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32)),
      (signed.map Prod.fst).Nodup →
      c + rej.length + (if acc.isSome then 1 else 0) ≤ 2 ^ 32 →
      (∀ c', c ≤ c' → c' < 2 ^ 32 → msgInput seed' root r ctx msg (be c' 4) ∉ signed.map Prod.fst) →
      ((addCtrTrace seed' root r ctx msg c rej acc signed).map Prod.fst).Nodup
  | _, [], none, _, hnd, _, _ => hnd
  | c, [], some d, signed, hnd, hbound, hnot => by
    simp only [addCtrTrace, List.map_cons, List.nodup_cons]
    exact ⟨hnot c (Nat.le_refl c) (by simp at hbound; omega), hnd⟩
  | c, v :: vs, acc, signed, hnd, hbound, hnot => by
    simp only [addCtrTrace]
    refine addCtrTrace_nodup hs hroot hr hctx (c + 1) vs acc _ ?_ (by simp at hbound; omega) ?_
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨hnot c (Nat.le_refl c) (by simp at hbound; omega), hnd⟩
    · intro c' hc' hc'_lt hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with heq | hrest
      · have hinj := msgInput_inj hs hs hroot hroot hr hr hctx hctx (be_length c' 4) (be_length c 4) heq
        have hlt_c : c < 2 ^ 32 := by simp at hbound; omega
        have := be4_inj hc'_lt hlt_c hinj.2.2.2.2.2
        omega
      · exact hnot c' (by omega) hc'_lt hrest

/-! ## Section 4: Real counter-search game (`sufCmaGameRealMsgCtr`) and exact trace reduction -/

/-- State threaded through the real message-digest counter-search game. -/
structure CtrGameState where
  ctx : Bytes
  msg : Bytes
  sig : Bytes
  entries : List SignedEntry
  cache : List (Bytes × Bytes × Option SigParts)
  usedSlots : List (Option SignedEntry × Vector UInt8 32)
  remDs : List (Vector UInt8 32)
  signed : List (Bytes × Vector UInt8 32)
  tbl : List (Bytes × Vector UInt8 32)
  advQs : List Bytes
  badR : Bool

/-- Deterministic signing cache lookup returning the cached `Option SigParts` (both accepted
signatures and counter-exhausted failures). -/
def lookupCache (cache : List (Bytes × Bytes × Option SigParts)) (ctx msg : Bytes) :
    Option (Option SigParts) :=
  match cache.find? (fun x => x.1 == ctx && x.2.1 == msg) with
  | some (_, _, res) => some res
  | none => none

/-- Whether `tbl` already contains any query `msgInput seed' root r ctx msg ctr` for randomizer `r`. -/
def hasMsgHitInTbl (seed' root ctx msg r : Bytes) (tbl : List (Bytes × Vector UInt8 32)) : Bool :=
  tbl.any fun kv => isMsgInputFor seed' root ctx msg kv.1 && slice kv.1 28 16 == r

/-- Real execution with bounded message-counter search `0 .. maxCtr − 1` and unconditioned draws.
Each signing query uses one unit of budget. Contexts over 255 bytes are refused, messages have
arbitrary length, and a cached answer requires no new draw. -/
def runAdvRealMsgCtr (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Bytes × Option SigParts) →
      List (Bytes × Vector UInt8 32) → List (Bytes × Vector UInt8 32) → List Bytes →
      Dist CtrGameState
  | _, _, .output ctx msg sig, entries, cache, signed, tbl, advQs =>
    .pure ⟨ctx, msg, sig, entries, cache, [], [], signed, tbl, advQs, false⟩
  | _, _, .hashQuery u k, entries, cache, signed, tbl, advQs =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries cache signed tbl (u :: advQs)
    | none =>
      .bind unifDigestVec fun v =>
      runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries cache signed ((u, v) :: tbl) (u :: advQs)
  | _, _, .signQuery ctx msg k, entries, cache, signed, tbl, advQs =>
    if ctx.length ≤ 255 then
      match lookupCache cache ctx msg with
      | some res =>
        runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k res) entries cache signed tbl advQs
      | none =>
        .bind unifSecret fun r =>
        .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
        match res.1 with
        | some (ctr, v) =>
          let parts := signY p Y_pub Y_sec wctr r ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
          runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
            (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 tbl advQs
        | none =>
          runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
            entries ((ctx, msg, none) :: cache) res.2 tbl advQs
    else
      runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none) entries cache signed tbl advQs

/-- Real SUF-CMA game with real bounded message-digest counter search `0 .. maxCtr − 1` and initial
rejected WOTS+C counter table `rejWots`, for a public table `Y_pub` fixed as in `sufCmaGame`. -/
def sufCmaGameRealMsgCtrWithRej (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- Real message-digest counter-search SUF-CMA game (with empty initial `rejWots`). -/
def sufCmaGameRealMsgCtr (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (maxCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr [] maxCtr Q q A

/-- Pre-sampled trace execution (exact distributional copy of `runAdvRealMsgCtr` when
`(Rs, Ds) ← (sampleRejTraces p maxCtr q, unifValidDigests p q)`): consumes `(rTr, d)` whenever
`hasMsgHitInTbl = false`, and falls back to `searchMsgCtr` on `hasMsgHitInTbl = true`. -/
def runAdvTraceMsgCtr (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Bytes × Option SigParts) →
      List (Bytes × Vector UInt8 32) →
      List (List (Vector UInt8 32) × Bool) → List (Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, cache, signed, _, _, tbl, advQs =>
    .pure ⟨ctx, msg, sig, entries, cache, [], [], signed, tbl, advQs, false⟩
  | _, _, .hashQuery u k, entries, cache, signed, remRs, remDs, tbl, advQs =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries cache signed remRs remDs tbl (u :: advQs)
    | none =>
      .bind unifDigestVec fun v =>
      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries cache signed remRs remDs ((u, v) :: tbl) (u :: advQs)
  | _, _, .signQuery ctx msg k, entries, cache, signed, remRs, remDs, tbl, advQs =>
    if ctx.length ≤ 255 then
      match lookupCache cache ctx msg with
      | some res =>
        runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k res) entries cache signed remRs remDs tbl advQs
      | none =>
        match remRs, remDs with
        | rTr :: restRs, d :: restDs =>
          .bind unifSecret fun r =>
          if hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl then
            .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
            match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr r ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
              runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 restRs restDs tbl advQs
            | none =>
              runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                entries ((ctx, msg, none) :: cache) res.2 restRs restDs tbl advQs
          else
            let acc := if rTr.2 then some d else none
            let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
            match acc with
            | some d' =>
              let ctr := be rTr.1.length 4
              let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
              runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                (entry :: entries) ((ctx, msg, some parts) :: cache) signed' restRs restDs tbl advQs
            | none =>
              runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                entries ((ctx, msg, none) :: cache) signed' restRs restDs tbl advQs
        | _, _ =>
          runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none) entries cache signed remRs remDs tbl advQs
    else
      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none) entries cache signed remRs remDs tbl advQs

/-- Invariant tracking that every entry in `signed` is either in `rejWots` or is a `msgInput` for
a `(ctx', msg')` already recorded in `cache`. -/
def SignedCtrInv (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (rejWots : List (Bytes × Vector UInt8 32))
    (cache : List (Bytes × Bytes × Option SigParts))
    (signed : List (Bytes × Vector UInt8 32)) : Prop :=
  ∀ kv ∈ signed,
    kv ∈ rejWots ∨
    ∃ ctx' msg' r' ctr', ctx'.length ≤ 255 ∧ r'.length = 16 ∧ ctr'.length = 4 ∧
      (lookupCache cache ctx' msg').isSome = true ∧
      kv.1 = msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r' ctx' msg' ctr'

private theorem searchMsgCtr_preserves_signedCtrInv {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {rejWots : List (Bytes × Vector UInt8 32)} {cache : List (Bytes × Bytes × Option SigParts)}
    {r ctx msg : Bytes} (hr : r.length = 16) (hctx : ctx.length ≤ 255)
    (detLookup : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) (resOpt : Option SigParts) :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32)),
      SignedCtrInv p Y_pub rejWots ((ctx, msg, resOpt) :: cache) signed →
      ∀ (f g : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ),
        (∀ x, SignedCtrInv p Y_pub rejWots ((ctx, msg, resOpt) :: cache) x.2 → f x = g x) →
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg detLookup tbl c rem signed) f =
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg detLookup tbl c rem signed) g
  | 0, _, signed, hinv, _, _, hfg => hfg _ hinv
  | rem + 1, c, signed, hinv, f, g, hfg => by
    rw [searchMsgCtr]
    dsimp only
    cases totalLookup (detLookup signed) tbl (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)) with
    | some v =>
      dsimp only
      cases zeroOK p v.toList with
      | true => simp only [↓reduceIte, expect_pure]; exact hfg _ hinv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact searchMsgCtr_preserves_signedCtrInv hr hctx detLookup tbl resOpt rem (c + 1) signed hinv f g hfg
    | none =>
      dsimp only
      rw [expect_bind, expect_bind]
      refine expect_congr unifDigestVec fun v => ?_
      have hinv' : SignedCtrInv p Y_pub rejWots ((ctx, msg, resOpt) :: cache)
          ((msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4), v) :: signed) := by
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hrest
        · right
          refine ⟨ctx, msg, r, be c 4, hctx, hr, be_length c 4, ?_, rfl⟩
          simp [lookupCache]
        · exact hinv kv hrest
      cases zeroOK p v.toList with
      | true => simp only [↓reduceIte, expect_pure]; exact hfg _ hinv'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact searchMsgCtr_preserves_signedCtrInv hr hctx detLookup tbl resOpt rem (c + 1) _ hinv' f g hfg

private theorem signedCtrInv_cons_cache {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {rejWots : List (Bytes × Vector UInt8 32)} {cache : List (Bytes × Bytes × Option SigParts)}
    {signed : List (Bytes × Vector UInt8 32)} (hinv : SignedCtrInv p Y_pub rejWots cache signed)
    (ctx msg : Bytes) (resOpt : Option SigParts) :
    SignedCtrInv p Y_pub rejWots ((ctx, msg, resOpt) :: cache) signed := by
  intro kv hkv
  rcases hinv kv hkv with hrej | ⟨ctx', msg', r', ctr', hc', hr', hct', hlu, hu⟩
  · exact Or.inl hrej
  · right
    refine ⟨ctx', msg', r', ctr', hc', hr', hct', ?_, hu⟩
    unfold lookupCache at hlu ⊢
    simp only [List.find?_cons]
    cases hbeq : (ctx == ctx' && msg == msg') <;> simp [hlu]

private theorem signedCtrInv_lookup_none {p : Params} {seed skSeed : Bytes} (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {cache : List (Bytes × Bytes × Option SigParts)} {signed tbl : List (Bytes × Vector UInt8 32)}
    (hinv : SignedCtrInv p Y_pub rejWots cache signed)
    {ctx msg r : Bytes} (hctx : ctx.length ≤ 255) (hr : r.length = 16)
    (hcache : lookupCache cache ctx msg = none)
    (hnohit : hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl = false)
    (c : Nat) :
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)) = none := by
  let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)
  have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr u = none :=
    lookupHonest_eq_none_iff.mpr fun a ha => msgInput_ne_honestInputY hseed ha
  have hsig : lookupAssoc signed u = none := by
    rw [lookupAssoc_eq_none_iff]
    intro kv hkv heq
    rcases hinv kv hkv with hrw | ⟨ctx', msg', r', ctr', hc', hr', hct', hlu', hku⟩
    · exact validRejWots_ne_msgInput hrej hrw (pkRootY p Y_pub) r ctx msg (be c 4) heq
    · have hinj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
        (pkRootY_length p Y_pub) (pkRootY_length p Y_pub) hr' hr hc' hctx hct' (be_length c 4)
        (hku.symm.trans heq)
      obtain ⟨-, -, -, rfl, rfl, -⟩ := hinj
      rw [hcache] at hlu'; cases hlu'
  have htbl : lookupAssoc tbl u = none := by
    rw [lookupAssoc_eq_none_iff]
    intro kv hkv heq
    have hfalse := List.any_eq_false.mp hnohit kv hkv
    have his := isMsgInputFor_of_eq (boundSeedY_length Y_pub) (pkRootY_length p Y_pub) hr (be_length c 4)
      (ctx := ctx) (msg := msg)
    have hsl := slice_msgInput_r (boundSeedY_length Y_pub) hr (root := pkRootY p Y_pub) (ctx := ctx)
      (msg := msg) (ctr := be c 4)
    dsimp only [u] at heq
    rw [← heq] at his hsl
    simp [his, hsl] at hfalse
  change totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u = none
  simp [totalLookup, detReal, hhon, hsig, htbl]

/-- **Step 1 (exact distributional equivalence)**: for every fixed `(skSeed, Y_sec)`, running the
real message-digest counter-search game `runAdvRealMsgCtr` has the exact same expectation as
pre-sampling `(Rs, Ds) ← (sampleRejTraces p maxCtr m, unifValidDigests p m)` (`q ≤ m`) and running
`runAdvTraceMsgCtr`. -/
private theorem runAdvRealMsgCtr_eq_trace {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32) :
    ∀ {Q q : Nat} (A : Adv Q q) (m : Nat), q ≤ m →
      ∀ (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
        (signed tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes)
        (F : CtrGameState → NNQ),
        SignedCtrInv p Y_pub rejWots cache signed →
        expect (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed tbl advQs) F =
          expect (sampleRejTraces p maxCtr m) fun Rs =>
          expect (unifValidDigests p m) fun Ds =>
            expect (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed Rs Ds tbl advQs) F
  | _, _, .output ctx msg sig, m, _, entries, cache, signed, tbl, advQs, F, _ => by
    simp only [runAdvRealMsgCtr, runAdvTraceMsgCtr, expect_pure]
    rw [expect_congr (sampleRejTraces p maxCtr m) (fun _ => expect_const (unifValidDigests p m) _),
      expect_const]
  | _, _, .hashQuery u k, m, hqm, entries, cache, signed, tbl, advQs, F, hinv => by
    rw [runAdvRealMsgCtr]
    cases hl : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      rw [runAdvRealMsgCtr_eq_trace hv hseed hrej hmax (k v) m hqm entries cache signed tbl (u :: advQs) F hinv]
      refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
      rw [runAdvTraceMsgCtr, hl]
    | none =>
      rw [expect_bind]
      have hih : ∀ v : Vector UInt8 32,
          expect (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries cache signed ((u, v) :: tbl) (u :: advQs)) F =
          expect (sampleRejTraces p maxCtr m) fun Rs =>
          expect (unifValidDigests p m) fun Ds =>
            expect (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries cache signed Rs Ds ((u, v) :: tbl) (u :: advQs)) F :=
        fun v => runAdvRealMsgCtr_eq_trace hv hseed hrej hmax (k v) m hqm entries cache signed ((u, v) :: tbl) (u :: advQs) F hinv
      rw [expect_congr unifDigestVec hih, expect_swap]
      refine expect_congr (sampleRejTraces p maxCtr m) fun Rs => ?_
      rw [expect_swap]
      refine expect_congr (unifValidDigests p m) fun Ds => ?_
      rw [runAdvTraceMsgCtr, hl, expect_bind]
  | Q, q + 1, .signQuery ctx msg k, m, hqm, entries, cache, signed, tbl, advQs, F, hinv => by
    cases m with
    | zero => omega
    | succ m' =>
      by_cases hctx : ctx.length ≤ 255
      · cases hca : lookupCache cache ctx msg with
        | some res =>
          rw [runAdvRealMsgCtr]; dsimp only; rw [ite_eq_left hctx, hca]
          rw [runAdvRealMsgCtr_eq_trace hv hseed hrej hmax (k res) (m' + 1) (by omega) entries cache signed tbl advQs F hinv]
          refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
          have htr := runAdvTraceMsgCtr.eq_def p seed skSeed Y_pub Y_sec wctr maxCtr Q (q + 1)
            (.signQuery ctx msg k) entries cache signed Rs Ds tbl advQs
          dsimp only at htr
          rw [htr, ite_eq_left hctx, hca]
        | none =>
          rw [runAdvRealMsgCtr]; dsimp only; rw [ite_eq_left hctx, hca, expect_bind]
          -- Expand `sampleRejTraces p maxCtr (m' + 1)` and `unifValidDigests p (m' + 1)` on RHS
          have hR_exp :
              (expect (sampleRejTraces p maxCtr (m' + 1)) fun Rs =>
                expect (unifValidDigests p (m' + 1)) fun Ds =>
                expect (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                  entries cache signed Rs Ds tbl advQs) F) =
              expect unifSecret fun r =>
              expect (sampleRejTrace p maxCtr) fun rTr =>
              expect (unifValidDigest p) fun d =>
              expect (sampleRejTraces p maxCtr m') fun restRs =>
              expect (unifValidDigests p m') fun restDs =>
                expect (if hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl then
                  .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                      (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                  match res.1 with
                  | some (ctr, v) =>
                    let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                      (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 restRs restDs tbl advQs
                  | none =>
                    runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                      entries ((ctx, msg, none) :: cache) res.2 restRs restDs tbl advQs
                else
                  let acc := if rTr.2 then some d else none
                  let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
                  match acc with
                  | some d' =>
                    let ctr := be rTr.1.length 4
                    let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                    runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                      (entry :: entries) ((ctx, msg, some parts) :: cache) signed' restRs restDs tbl advQs
                  | none =>
                    runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                      entries ((ctx, msg, none) :: cache) signed' restRs restDs tbl advQs) F := by
            simp only [sampleRejTraces, unifValidDigests, expect_bind, expect_pure]
            let H := fun (rTr : List (Vector UInt8 32) × Bool) (restRs : List (List (Vector UInt8 32) × Bool))
                (d : Vector UInt8 32) (restDs : List (Vector UInt8 32)) (r : Bytes) =>
              expect (if hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl then
                .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                    (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                match res.1 with
                | some (ctr, v) =>
                  let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                  runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 restRs restDs tbl advQs
                | none =>
                  runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                    entries ((ctx, msg, none) :: cache) res.2 restRs restDs tbl advQs
              else
                let acc := if rTr.2 then some d else none
                let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
                match acc with
                | some d' =>
                  let ctr := be rTr.1.length 4
                  let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                  runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) ((ctx, msg, some parts) :: cache) signed' restRs restDs tbl advQs
                | none =>
                  runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                    entries ((ctx, msg, none) :: cache) signed' restRs restDs tbl advQs) F
            -- Step-by-step Fubini swaps to put `r` outermost, then `rTr`, `d`, `restRs`, `restDs`
            have hstep : ∀ rTr restRs d restDs,
                expect (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                  entries cache signed (rTr :: restRs) (d :: restDs) tbl advQs) F =
                expect unifSecret fun r => H rTr restRs d restDs r := fun _ _ _ _ => by
              rw [runAdvTraceMsgCtr]; dsimp only; rw [ite_eq_left hctx, hca, expect_bind]
            change (expect (sampleRejTrace p maxCtr) fun rTr =>
              expect (sampleRejTraces p maxCtr m') fun restRs =>
              expect (unifValidDigest p) fun d =>
              expect (unifValidDigests p m') fun restDs =>
                expect (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                  entries cache signed (rTr :: restRs) (d :: restDs) tbl advQs) F) =
              (expect unifSecret fun r =>
               expect (sampleRejTrace p maxCtr) fun rTr =>
               expect (unifValidDigest p) fun d =>
               expect (sampleRejTraces p maxCtr m') fun restRs =>
               expect (unifValidDigests p m') fun restDs => H rTr restRs d restDs r)
            have h1 : (expect (sampleRejTrace p maxCtr) fun rTr =>
                expect (sampleRejTraces p maxCtr m') fun restRs =>
                expect (unifValidDigest p) fun d =>
                expect (unifValidDigests p m') fun restDs =>
                  expect (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                    entries cache signed (rTr :: restRs) (d :: restDs) tbl advQs) F) =
                (expect (sampleRejTrace p maxCtr) fun rTr =>
                 expect (unifValidDigest p) fun d =>
                 expect (sampleRejTraces p maxCtr m') fun restRs =>
                 expect (unifValidDigests p m') fun restDs =>
                 expect unifSecret fun r => H rTr restRs d restDs r) := by
              refine expect_congr _ fun rTr => ?_
              rw [expect_congr _ fun restRs => expect_congr _ fun d => expect_congr _ fun restDs => hstep rTr restRs d restDs]
              exact expect_swap ..
            rw [h1]
            have h2 : ∀ rTr,
                (expect (unifValidDigest p) fun d =>
                 expect (sampleRejTraces p maxCtr m') fun restRs =>
                 expect (unifValidDigests p m') fun restDs =>
                 expect unifSecret fun r => H rTr restRs d restDs r) =
                (expect unifSecret fun r =>
                 expect (unifValidDigest p) fun d =>
                 expect (sampleRejTraces p maxCtr m') fun restRs =>
                 expect (unifValidDigests p m') fun restDs => H rTr restRs d restDs r) := fun rTr => by
              have ha : ∀ d restRs,
                  (expect (unifValidDigests p m') fun restDs => expect unifSecret fun r => H rTr restRs d restDs r) =
                  (expect unifSecret fun r => expect (unifValidDigests p m') fun restDs => H rTr restRs d restDs r) :=
                fun _ _ => expect_swap ..
              have hb : ∀ d,
                  (expect (sampleRejTraces p maxCtr m') fun restRs =>
                   expect (unifValidDigests p m') fun restDs =>
                   expect unifSecret fun r => H rTr restRs d restDs r) =
                  (expect unifSecret fun r =>
                   expect (sampleRejTraces p maxCtr m') fun restRs =>
                   expect (unifValidDigests p m') fun restDs => H rTr restRs d restDs r) := fun d => by
                rw [expect_congr _ (ha d)]; exact expect_swap ..
              rw [expect_congr _ hb]; exact expect_swap ..
            rw [expect_congr _ h2]
            exact expect_swap ..
          rw [hR_exp]
          -- Now compare pointwise for every `r` in the support of `unifSecret` (`r.length = 16`)
          unfold unifSecret
          simp only [expect_bind, expect_pure]
          refine expect_congr _ fun N => ?_
          let r := be N.val 16
          have hr_len : r.length = 16 := be_length N.val 16
          cases hhit : hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl with
          | true =>
            simp only [↓reduceIte, expect_bind]
            -- On hit, RHS does not depend on `rTr` or `d`, and matches LHS by IH + Fubini
            let G := fun (restRs : List (List (Vector UInt8 32) × Bool)) (restDs : List (Vector UInt8 32))
                (res : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32)) =>
              expect (match res.1 with
                | some (ctr, v) =>
                  let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                  runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 restRs restDs tbl advQs
                | none =>
                  runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                    entries ((ctx, msg, none) :: cache) res.2 restRs restDs tbl advQs) F
            have hconst :
                (expect (sampleRejTraces p maxCtr m') fun restRs =>
                 expect (unifValidDigests p m') fun restDs =>
                 expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                     (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                   G restRs restDs res) =
                expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                    (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                expect (match res.1 with
                  | some (ctr, v) =>
                    let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                    runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                      (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 tbl advQs
                  | none =>
                    runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                      entries ((ctx, msg, none) :: cache) res.2 tbl advQs) F := by
              have hswapA :
                  (expect (sampleRejTraces p maxCtr m') fun restRs =>
                   expect (unifValidDigests p m') fun restDs =>
                   expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                       (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res => G restRs restDs res) =
                  expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                      (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                  expect (sampleRejTraces p maxCtr m') fun restRs =>
                  expect (unifValidDigests p m') fun restDs => G restRs restDs res := by
                have h1 : ∀ restRs,
                    (expect (unifValidDigests p m') fun restDs =>
                     expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                         (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res => G restRs restDs res) =
                    expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                        (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                    expect (unifValidDigests p m') fun restDs => G restRs restDs res := fun _ => expect_swap ..
                simp only [h1]
                exact expect_swap ..
              rw [hswapA]
              symm
              refine searchMsgCtr_preserves_signedCtrInv hr_len hctx _ tbl none maxCtr 0 signed
                (signedCtrInv_cons_cache hinv ctx msg none) _ _ fun res hresInv => ?_
              cases hres1 : res.1 with
              | none =>
                dsimp only [G]; rw [hres1]; dsimp only
                exact runAdvRealMsgCtr_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax (k none) m' (by omega)
                  entries ((ctx, msg, none) :: cache) res.2 tbl advQs F hresInv
              | some p0 =>
                dsimp only [G]; rw [hres1]; dsimp only
                let parts := signY p Y_pub Y_sec wctr r p0.1 p0.2.toList
                have hinvP : SignedCtrInv p Y_pub rejWots ((ctx, msg, some parts) :: cache) res.2 := by
                  intro kv hkv
                  rcases hresInv kv hkv with h1 | ⟨ctx', msg', r', ctr', hc', hr', hct', hlu, hu⟩
                  · exact Or.inl h1
                  · right
                    refine ⟨ctx', msg', r', ctr', hc', hr', hct', ?_, hu⟩
                    unfold lookupCache at hlu ⊢
                    simp only [List.find?_cons] at hlu ⊢
                    cases hbeq : (ctx == ctx' && msg == msg') <;> simp [hbeq] at hlu ⊢ <;> exact hlu
                exact runAdvRealMsgCtr_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax (k (some parts)) m' (by omega)
                  (⟨⟨ctx, msg, r, p0.1⟩, parts, p0.2⟩ :: entries)
                  ((ctx, msg, some parts) :: cache) res.2 tbl advQs F hinvP
            rw [expect_congr (sampleRejTrace p maxCtr)
              (fun _ => expect_congr (unifValidDigest p) (fun _ => hconst)),
              expect_congr (sampleRejTrace p maxCtr) (fun _ => expect_const (unifValidDigest p) _),
              expect_const]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hfresh : ∀ c < maxCtr,
                totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
                  (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)) = none :=
              fun c _ => signedCtrInv_lookup_none hseed hrej hinv hctx hr_len hca hhit c
            rw [searchMsgCtr_eq_rej_valid hv (pkRootY_length p Y_pub) hr_len hctx hmax tbl signed hfresh]
            refine expect_congr (sampleRejTrace p maxCtr) fun rTr => expect_congr (unifValidDigest p) fun d => ?_
            cases hr2 : rTr.2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
              have hinv' : SignedCtrInv p Y_pub rejWots ((ctx, msg, none) :: cache)
                  (addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 none signed) := by
                intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, hc, _⟩
                · exact signedCtrInv_cons_cache hinv ctx msg none kv hs
                · right; exact ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], hu⟩
                · cases hc
              exact runAdvRealMsgCtr_eq_trace hv hseed hrej hmax (k none) m' (by omega)
                entries ((ctx, msg, none) :: cache) _ tbl advQs F hinv'
            | true =>
              simp only [↓reduceIte, Option.map_some]
              let ctr := be rTr.1.length 4
              let parts := signY p Y_pub Y_sec wctr r ctr d.toList
              have hinv' : SignedCtrInv p Y_pub rejWots ((ctx, msg, some parts) :: cache)
                  (addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 (some d) signed) := by
                intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨d', hd', rfl⟩
                · exact signedCtrInv_cons_cache hinv ctx msg (some parts) kv hs
                · right; exact ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], hu⟩
                · right; exact ⟨ctx, msg, r, be (0 + rTr.1.length) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], rfl⟩
              exact runAdvRealMsgCtr_eq_trace hv hseed hrej hmax (k (some parts)) m' (by omega)
                (⟨⟨ctx, msg, r, ctr⟩, parts, d⟩ :: entries)
                ((ctx, msg, some parts) :: cache) _ tbl advQs F hinv'
      · rw [runAdvRealMsgCtr]; dsimp only; rw [ite_eq_right hctx]
        rw [runAdvRealMsgCtr_eq_trace hv hseed hrej hmax (k none) (m' + 1) (by omega) entries cache signed tbl advQs F hinv]
        refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
        have htr := runAdvTraceMsgCtr.eq_def p seed skSeed Y_pub Y_sec wctr maxCtr Q (q + 1)
          (.signQuery ctx msg k) entries cache signed Rs Ds tbl advQs
        dsimp only at htr
        rw [htr, ite_eq_right hctx]

/-! ## Section 5: Decoupled ideal game, coupling, extraction, and 4-event bound -/

/-- Decoupled ideal execution with pre-sampled `(Rs, Ds)` (independent of `skSeed` and `Y_hid`). -/
def runAdvIdealMsgCtr (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Bytes × Option SigParts) →
      List (Option SignedEntry × Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) →
      List (List (Vector UInt8 32) × Bool) → List (Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Bool → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, cache, usedSlots, signed, _, remDs, tbl, advQs, badR =>
    .pure ⟨ctx, msg, sig, entries, cache, usedSlots, remDs, signed, tbl, advQs, badR⟩
  | _, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR =>
    match totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
    | some v =>
      runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k v) entries cache usedSlots signed remRs remDs tbl (u :: advQs) badR
    | none =>
      .bind unifDigestVec fun v =>
      runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k v) entries cache usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR
  | _, _, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR =>
    if ctx.length ≤ 255 then
      match lookupCache cache ctx msg with
      | some res =>
        runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k res) entries cache usedSlots signed remRs remDs tbl advQs badR
      | none =>
        match remRs, remDs with
        | rTr :: restRs, d :: restDs =>
          .bind unifSecret fun r =>
          if hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl then
            runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed restRs restDs tbl advQs true
          else
            let acc := if rTr.2 then some d else none
            let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
            match acc with
            | some d' =>
              let ctr := be rTr.1.length 4
              let parts := signY p Y_pub Y_exp wctr r ctr d'.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
              runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k (some parts))
                (entry :: entries) ((ctx, msg, some parts) :: cache)
                ((some entry, d) :: usedSlots) signed' restRs restDs tbl advQs badR
            | none =>
              runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                entries ((ctx, msg, none) :: cache)
                ((none, d) :: usedSlots) signed' restRs restDs tbl advQs badR
        | _, _ =>
          runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed remRs remDs tbl advQs badR
    else
      runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed remRs remDs tbl advQs badR

/-- Outcome of the decoupled ideal counter-search game. -/
structure CtrIdealOutcome where
  st : CtrGameState
  vr : VerifyOutcome

/-- Inner trace game for fixed `(Rs, Ds, skSeed, Y_sec)`. -/
def traceInner (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr : Nat) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] [] rejWots Rs Ds [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- Inner decoupled ideal counter-search game for fixed `(Rs, Ds, Y_exp)`. -/
def idealCtrInner (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    Dist CtrIdealOutcome :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (A pk) [] [] [] rejWots Rs Ds [] [] false) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure ⟨st, vr⟩

/-- Four bad events on `CtrIdealOutcome`. -/
def EvCtrBadR (o : CtrIdealOutcome) : Prop := o.st.badR = true

def EvCtrBadSec (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) (o : CtrIdealOutcome) : Prop :=
  ∃ u ∈ o.st.advQs ++ o.vr.logV, IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u

def EvCtrTargetCol (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (o : CtrIdealOutcome) : Prop :=
  ∃ kv ∈ o.vr.tblFinal, HitsTargetCol p Y_pub Y_sec kv.1 kv.2

def EvCtrForsHit (p : Params) (Ds : List (Vector UInt8 32)) (o : CtrIdealOutcome) : Prop :=
  ∃ kv ∈ o.vr.tblPre, digestHit p (trOpened (Ds.map (digestToPair p))) kv.2.toList = true

private theorem runAdvIdealMsgCtr_badR_true (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache usedSlots signed remRs remDs tbl advQs,
      prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A entries cache usedSlots signed remRs remDs tbl advQs true)
        (fun st => st.badR = true) = 1
  | _, _, .output .., _, _, _, _, _, _, _, _ => by simp [runAdvIdealMsgCtr, prob_pure]
  | _, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs => by
    rw [runAdvIdealMsgCtr]
    split
    · exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k v) ..
  | _, _, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs => by
    unfold runAdvIdealMsgCtr
    split
    · split
      · exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
      · cases remRs with
        | nil => exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
        | cons rTr restRs =>
          cases remDs with
          | nil => exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
          | cons d restDs =>
            rw [prob_bind, ← expect_const unifSecret 1]
            refine expect_congr unifSecret fun r => ?_
            split
            · exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
            · cases hr2 : rTr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
    · exact runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..

private theorem runAdvIdealMsgCtr_advQs_mono (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) (u0 : Bytes) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache usedSlots signed remRs remDs tbl advQs badR,
      u0 ∈ advQs →
      prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A entries cache usedSlots signed remRs remDs tbl advQs badR)
        (fun st => u0 ∈ st.advQs) = 1
  | _, _, .output .., _, _, _, _, _, _, _, _, _, hmem => by
    simp [runAdvIdealMsgCtr, prob_pure, ite_eq_left hmem]
  | _, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hmem => by
    rw [runAdvIdealMsgCtr]
    split
    · exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ _ _ _ (List.mem_cons_of_mem u hmem)
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k v) _ _ _ _ _ _ _ _ _ (List.mem_cons_of_mem u hmem)
  | _, _, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hmem => by
    unfold runAdvIdealMsgCtr
    split
    · split
      · exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ _ _ _ hmem
      · cases remRs with
        | nil => exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ hmem
        | cons rTr restRs =>
          cases remDs with
          | nil => exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ hmem
          | cons d restDs =>
            rw [prob_bind, ← expect_const unifSecret 1]
            refine expect_congr unifSecret fun r => ?_
            split
            · exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ hmem
            · cases hr2 : rTr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ _ _ _ hmem
    · exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ hmem

/-- Coupling between `runAdvTraceMsgCtr` and `runAdvIdealMsgCtr` until `EvCtrBadR ∨ EvCtrBadSec`. -/
private theorem runAdvTraceMsgCtr_coupled {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)} (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ d ∈ remDs, d ∈ Ds) →
      (∀ kv ∈ signed, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      (∀ kv ∈ tbl, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      prob (.bind (runAdvTraceMsgCtr p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr maxCtr A
              entries cache signed remRs remDs tbl advQs) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
        (· = true) ≤
      prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A
              entries cache usedSlots signed remRs remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure ⟨st, vr⟩)
        (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
          EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds o)
  | _, _, .output ctx msg sig, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, _, hsigned_nh, htbl_nh => by
    simp only [runAdvTraceMsgCtr, runAdvIdealMsgCtr]
    change prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
        fun vr => .pure (vr.ok && isFreshForgery entries ctx msg sig)) (· = true) ≤
      prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds signed) ctx msg sig tbl)
        fun vr => .pure (CtrIdealOutcome.mk ⟨ctx, msg, sig, entries, cache, usedSlots, remDs, signed, tbl, advQs, false⟩ vr)) _
    rw [prob_bind_pure, prob_bind_pure]
    have hL : prob (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
          (fun vr => (vr.ok && isFreshForgery entries ctx msg sig) = true) =
        prob (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
          (fun vr => vr.ok = true ∧ isFreshForgery entries ctx msg sig = true) :=
      prob_congr _ fun vr => Iff.of_eq (Bool.and_eq_true ..)
    rw [hL]
    refine le_trans (finishVerify_coupled hv hseed hpub signed ctx msg sig entries tbl hsigned_nh htbl_nh) ?_
    refine prob_mono _ fun vr h => ?_
    rcases h with hwin | ⟨u, hu, hhid⟩
    · exact Or.inl hwin
    · exact Or.inr (Or.inr ⟨u, List.mem_append_right _ hu, hhid⟩)
  | _, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, hrem, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    by_cases hhid : IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u
    · have hR1 : prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
              entries cache usedSlots signed remRs remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
          (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
            EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
        have hadv1 : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries cache usedSlots signed remRs remDs tbl advQs false) (fun st => u ∈ st.advQs) = 1 := by
          rw [runAdvIdealMsgCtr]
          split
          · exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u (k _) _ _ _ _ _ _ _ _ _ (List.mem_cons_self ..)
          · rw [prob_bind, ← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u (k v) _ _ _ _ _ _ _ _ _ (List.mem_cons_self ..)
        have hge : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries cache usedSlots signed remRs remDs tbl advQs false) (fun st => u ∈ st.advQs) ≤
            prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
                entries cache usedSlots signed remRs remDs tbl advQs false) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) := by
          rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hm : u ∈ st.advQs
          · rw [ite_eq_left hm]
            have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
              (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
              rw [prob_bind_pure]; unfold prob
              calc expect _ _ = expect _ (fun _ => 1) := expect_congr _ fun vr =>
                    ite_eq_left (Or.inr (Or.inr ⟨u, List.mem_append_left _ hm, hhid⟩))
                _ = 1 := expect_const _ 1
            unfold prob at hfin1; rw [hfin1]; exact le_refl 1
          · rw [ite_eq_right hm]; exact zero_le _
        rw [hadv1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      rw [hR1]; exact prob_le_one _ _
    · have hdet_eq : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u =
          totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u := by
        unfold totalLookup; dsimp only [Y_sec]; rw [detReal_eq_detIdeal hv hseed hpub signed hhid]
      rw [runAdvTraceMsgCtr, runAdvIdealMsgCtr, hdet_eq]
      cases totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
      | some v =>
        exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k v) entries cache usedSlots signed remRs remDs tbl (u :: advQs)
          hrem hsigned_nh htbl_nh
      | none =>
        rw [prob_bind, prob_bind]
        refine expect_le unifDigestVec fun v => ?_
        exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k v) entries cache usedSlots signed remRs remDs
          ((u, v) :: tbl) (u :: advQs) hrem hsigned_nh (fun kv hkv => by
            rcases List.mem_cons.mp hkv with rfl | hrest
            · exact hhid
            · exact htbl_nh kv hrest)
  | _, _, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, hrem, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    unfold runAdvTraceMsgCtr runAdvIdealMsgCtr
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases lookupCache cache ctx msg with
      | some res =>
        dsimp only
        exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k res) entries cache usedSlots signed remRs remDs tbl advQs
          hrem hsigned_nh htbl_nh
      | none =>
        dsimp only
        cases remRs with
        | nil =>
          exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k none) entries cache usedSlots signed [] remDs tbl advQs
            hrem hsigned_nh htbl_nh
        | cons rTr restRs =>
          cases remDs with
          | nil =>
            exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k none) entries cache usedSlots signed (rTr :: restRs) [] tbl advQs
              hrem hsigned_nh htbl_nh
          | cons d restDs =>
            rw [prob_bind, expect_bind, prob_bind, expect_bind]
            refine expect_le unifSecret fun r => ?_
            rw [← prob_bind, ← prob_bind]
            cases hhit : hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl with
            | true =>
              simp only [↓reduceIte]
              have hR1 : prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                    entries cache usedSlots signed restRs restDs tbl advQs true) fun st =>
                  .bind (finishVerify p seed (pkRootY p Y_pub)
                    (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                    st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                  (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                    EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
                have hbr1 := runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k none)
                  entries cache usedSlots signed restRs restDs tbl advQs
                have hge : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                    entries cache usedSlots signed restRs restDs tbl advQs true) (fun st => st.badR = true) ≤
                    prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                        entries cache usedSlots signed restRs restDs tbl advQs true) fun st =>
                      .bind (finishVerify p seed (pkRootY p Y_pub)
                        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                        st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                    (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                      EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) := by
                  rw [prob_bind]; unfold prob
                  refine expect_le _ fun st => ?_
                  by_cases hb : st.badR = true
                  · rw [ite_eq_left hb]
                    have h1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                        st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                      (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                        EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
                      rw [prob_bind_pure]; unfold prob
                      calc expect _ _ = expect _ (fun _ => 1) := expect_congr _ fun vr =>
                            ite_eq_left (Or.inr (Or.inl hb))
                        _ = 1 := expect_const _ 1
                    unfold prob at h1; rw [h1]; exact le_refl 1
                  · rw [ite_eq_right hb]; exact zero_le _
                rw [hbr1] at hge
                exact nnq_le_antisymm (prob_le_one _ _) hge
              rw [hR1]; exact prob_le_one _ _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hsigned_nh' : ∀ acc, ∀ kv ∈ addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed,
                  ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds kv.1 := by
                intro acc kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨_, _, _, hu⟩ | ⟨_, _, rfl⟩
                · exact hsigned_nh kv hs
                · rintro ⟨a, hdom, -, ha⟩; exact msgInput_ne_honestInputY hseed hdom (hu.symm.trans ha)
                · rintro ⟨a, hdom, -, ha⟩; exact msgInput_ne_honestInputY hseed hdom ha
              cases hr2 : rTr.2 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k none) entries ((ctx, msg, none) :: cache)
                  ((none, d) :: usedSlots) _ restRs restDs tbl advQs
                  (fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd'))
                  (hsigned_nh' none) htbl_nh
              | true =>
                simp only [↓reduceIte]
                have hd_mem : d ∈ Ds := hrem d (List.mem_cons_self ..)
                have hsign_eq := signY_depends_on_exp (Y_exp := Y_exp) (Y_hid := Y_hid) hv hpub hd_mem r (be rTr.1.length 4)
                rw [hsign_eq]
                exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k (some (signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList)))
                  (⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList, d⟩ :: entries)
                  ((ctx, msg, some (signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList)) :: cache)
                  ((some ⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList, d⟩, d) :: usedSlots)
                  _ restRs restDs tbl advQs
                  (fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd'))
                  (hsigned_nh' (some d)) htbl_nh
    · simp only [hctx, ↓reduceIte]
      exact runAdvTraceMsgCtr_coupled hv hseed hpub maxCtr (k none) entries cache usedSlots signed remRs remDs tbl advQs
        hrem hsigned_nh htbl_nh

/-! ### Invariant and extraction on `CtrIdealOutcome` -/

/-- Structural invariant of `runAdvIdealMsgCtr` (holding with probability 1). -/
def CtrIdealStateInv (p : Params) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (Ds : List (Vector UInt8 32)) (Q : Nat) (st : CtrGameState) : Prop :=
  st.advQs.length ≤ Q ∧
  (st.badR = false →
    (st.usedSlots.map Prod.snd).reverse ++ st.remDs = Ds ∧
    (st.signed.map Prod.fst).Nodup ∧
    SignedCtrInv p Y_pub rejWots st.cache st.signed ∧
    (∀ slot ∈ st.usedSlots, ∀ e, slot.1 = some e → e ∈ st.entries ∧ e.digest = slot.2) ∧
    (∀ e ∈ st.entries,
      e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4 ∧
      e.parts = signY p Y_pub Y_exp wctr e.record.r e.record.ctr e.digest.toList ∧
      (some e, e.digest) ∈ st.usedSlots ∧
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr, e.digest) ∈ st.signed) ∧
    (∀ kv ∈ st.signed,
      kv ∈ rejWots ∨
      (∃ e ∈ st.entries, kv = (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr, e.digest)) ∨
      (zeroOK p kv.2.toList = false ∧ ∃ r' ctx' msg' ctr', kv.1 = msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r' ctx' msg' ctr')))

private theorem runAdvIdealMsgCtr_inv {p : Params} (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32) (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) (badR : Bool),
      (∀ rTr ∈ remRs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false) →
      (badR = false →
        (usedSlots.map Prod.snd).reverse ++ remDs = Ds ∧
        (signed.map Prod.fst).Nodup ∧
        SignedCtrInv p Y_pub rejWots cache signed ∧
        (∀ slot ∈ usedSlots, ∀ e, slot.1 = some e → e ∈ entries ∧ e.digest = slot.2) ∧
        (∀ e ∈ entries,
          e.record.ctx.length ≤ 255 ∧ e.record.r.length = 16 ∧ e.record.ctr.length = 4 ∧
          e.parts = signY p Y_pub Y_exp wctr e.record.r e.record.ctr e.digest.toList ∧
          (some e, e.digest) ∈ usedSlots ∧
          (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr, e.digest) ∈ signed) ∧
        (∀ kv ∈ signed,
          kv ∈ rejWots ∨
          (∃ e ∈ entries, kv = (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) e.record.r e.record.ctx e.record.msg e.record.ctr, e.digest)) ∨
          (zeroOK p kv.2.toList = false ∧ ∃ r' ctx' msg' ctr', kv.1 = msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r' ctx' msg' ctr'))) →
      prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A entries cache usedSlots signed remRs remDs tbl advQs badR)
        (fun st => CtrIdealStateInv p Y_pub Y_exp wctr rejWots Ds (advQs.length + Q) st) = 1
  | Q, _, .output ctx msg sig, entries, cache, usedSlots, signed, _, remDs, tbl, advQs, badR, _, hinv => by
    simp only [runAdvIdealMsgCtr, prob_pure]
    exact ite_eq_left ⟨Nat.le_add_right advQs.length Q, hinv⟩
  | Q + 1, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hremR, hinv => by
    have hlen_eq : (u :: advQs).length + Q = advQs.length + (Q + 1) := by simp; omega
    rw [runAdvIdealMsgCtr]
    split
    · rw [← hlen_eq]
      exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k _) entries cache usedSlots signed remRs remDs tbl (u :: advQs) badR hremR hinv
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      rw [← hlen_eq]
      exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k v) entries cache usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR hremR hinv
  | Q, q + 1, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hremR, hinv => by
    unfold runAdvIdealMsgCtr
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases hca : lookupCache cache ctx msg with
      | some res =>
        dsimp only
        exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k res) entries cache usedSlots signed remRs remDs tbl advQs badR hremR hinv
      | none =>
        dsimp only
        cases remRs with
        | nil =>
          exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none) entries cache usedSlots signed [] remDs tbl advQs badR hremR hinv
        | cons rTr restRs =>
          cases remDs with
          | nil =>
            exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none) entries cache usedSlots signed (rTr :: restRs) [] tbl advQs badR hremR hinv
          | cons d restDs =>
            obtain ⟨hrTr_len, hrTr_ok, hrTr_zero⟩ := hremR rTr (List.mem_cons_self ..)
            have hrestR : ∀ r' ∈ restRs, r'.1.length ≤ maxCtr ∧ (r'.2 = true → r'.1.length < maxCtr) ∧
                ∀ v ∈ r'.1, zeroOK p v.toList = false :=
              fun r' hr' => hremR r' (List.mem_cons_of_mem _ hr')
            rw [prob_bind]
            unfold unifSecret
            rw [expect_bind, ← expect_const (.unif (2 ^ 128) (Nat.two_pow_pos 128)) 1]
            refine expect_congr _ fun N => ?_
            rw [expect_pure]
            let r := be N.val 16
            have hr_len : r.length = 16 := be_length N.val 16
            split
            · exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none)
                entries cache usedSlots signed restRs restDs tbl advQs true hrestR (fun h => by cases h)
            · have hnot_mem : ∀ c', SignedCtrInv p Y_pub rejWots cache signed →
                  msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c' 4) ∉ signed.map Prod.fst := by
                intro c' hsc hmem
                rw [List.mem_map] at hmem
                obtain ⟨kv, hkv, hkeq⟩ := hmem
                rcases hsc kv hkv with hrw | ⟨ctx', msg', r', ctr', hc', hr', hct', hlu', hku⟩
                · exact validRejWots_ne_msgInput hrej hrw (pkRootY p Y_pub) r ctx msg (be c' 4) hkeq
                · have hinj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
                    (pkRootY_length p Y_pub) (pkRootY_length p Y_pub) hr' hr_len hc' hctx hct' (be_length c' 4)
                    (hku.symm.trans hkeq)
                  obtain ⟨-, -, -, rfl, rfl, -⟩ := hinj
                  rw [hca] at hlu'; cases hlu'
              cases hr2 : rTr.2 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none)
                  entries ((ctx, msg, none) :: cache) ((none, d) :: usedSlots) _ restRs restDs tbl advQs badR hrestR fun hb => ?_
                obtain ⟨hDs, hndS, hsc, hslots, hent, hsigC⟩ := hinv hb
                have hndS' : ((addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 none signed).map Prod.fst).Nodup :=
                  addCtrTrace_nodup (boundSeedY_length Y_pub) (pkRootY_length p Y_pub) hr_len hctx
                    0 rTr.1 none signed hndS (by simp; omega) (fun c' _ _ => hnot_mem c' hsc)
                refine ⟨by simpa [List.append_assoc] using hDs, hndS', ?_, ?_, ?_, ?_⟩
                · intro kv hkv
                  rw [addCtrTrace_mem_iff] at hkv
                  rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, hc, _⟩
                  · exact signedCtrInv_cons_cache hsc ctx msg none kv hs
                  · right; exact ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], hu⟩
                  · cases hc
                · intro slot hslot e he
                  rcases List.mem_cons.mp hslot with rfl | hrest
                  · cases he
                  · exact hslots slot hrest e he
                · intro e he
                  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hent e he
                  exact ⟨h1, h2, h3, h4, List.mem_cons_of_mem _ h5, (addCtrTrace_mem_iff ..).mpr (Or.inl h6)⟩
                · intro kv hkv
                  rw [addCtrTrace_mem_iff] at hkv
                  rcases hkv with hs | ⟨i, hi, hget, hu⟩ | ⟨_, hc, _⟩
                  · exact hsigC kv hs
                  · right; right
                    have hv_mem : kv.2 ∈ rTr.1 := List.mem_of_getElem? hget
                    exact ⟨hrTr_zero kv.2 hv_mem, r, ctx, msg, be (0 + i) 4, hu⟩
                  · cases hc
              | true =>
                simp only [↓reduceIte]
                have hlt_max : rTr.1.length < maxCtr := hrTr_ok hr2
                let ctr := be rTr.1.length 4
                let parts := signY p Y_pub Y_exp wctr r ctr d.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d⟩
                refine runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k (some parts))
                  (entry :: entries) ((ctx, msg, some parts) :: cache) ((some entry, d) :: usedSlots)
                  _ restRs restDs tbl advQs badR hrestR fun hb => ?_
                obtain ⟨hDs, hndS, hsc, hslots, hent, hsigC⟩ := hinv hb
                have hndS' : ((addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 (some d) signed).map Prod.fst).Nodup :=
                  addCtrTrace_nodup (boundSeedY_length Y_pub) (pkRootY_length p Y_pub) hr_len hctx
                    0 rTr.1 (some d) signed hndS (by simp; omega) (fun c' _ _ => hnot_mem c' hsc)
                refine ⟨by simpa [List.append_assoc] using hDs, hndS', ?_, ?_, ?_, ?_⟩
                · intro kv hkv
                  rw [addCtrTrace_mem_iff] at hkv
                  rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, _, rfl⟩
                  · exact signedCtrInv_cons_cache hsc ctx msg (some parts) kv hs
                  · right; exact ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], hu⟩
                  · right; exact ⟨ctx, msg, r, be (0 + rTr.1.length) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], rfl⟩
                · intro slot hslot e he
                  rcases List.mem_cons.mp hslot with rfl | hrest
                  · simp only [Option.some.injEq] at he; subst he
                    exact ⟨List.mem_cons_self .., rfl⟩
                  · obtain ⟨hm, hd⟩ := hslots slot hrest e he
                    exact ⟨List.mem_cons_of_mem _ hm, hd⟩
                · intro e he
                  rcases List.mem_cons.mp he with rfl | hrest
                  · refine ⟨hctx, hr_len, be_length _ 4, rfl, List.mem_cons_self .., ?_⟩
                    exact (addCtrTrace_mem_iff ..).mpr (Or.inr (Or.inr ⟨d, rfl, by simp [entry, ctr, r]⟩))
                  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hent e hrest
                    exact ⟨h1, h2, h3, h4, List.mem_cons_of_mem _ h5, (addCtrTrace_mem_iff ..).mpr (Or.inl h6)⟩
                · intro kv hkv
                  rw [addCtrTrace_mem_iff] at hkv
                  rcases hkv with hs | ⟨i, hi, hget, hu⟩ | ⟨d', hd', rfl⟩
                  · rcases hsigC kv hs with h1 | ⟨e, he, h2⟩ | h3
                    · exact Or.inl h1
                    · exact Or.inr (Or.inl ⟨e, List.mem_cons_of_mem _ he, h2⟩)
                    · exact Or.inr (Or.inr h3)
                  · right; right
                    have hv_mem : kv.2 ∈ rTr.1 := List.mem_of_getElem? hget
                    exact ⟨hrTr_zero kv.2 hv_mem, r, ctx, msg, be (0 + i) 4, hu⟩
                  · simp only [Option.some.injEq] at hd'; subst hd'
                    right; left
                    exact ⟨entry, List.mem_cons_self .., by simp [entry, ctr, r]⟩
    · simp only [hctx, ↓reduceIte]
      exact runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none) entries cache usedSlots signed remRs remDs tbl advQs badR hremR hinv

/-- Structural invariant holding with probability 1 for every outcome `o` of `idealCtrInner`. -/
def CtrIdealOutcomeInv (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (Ds : List (Vector UInt8 32)) (Q : Nat) (o : CtrIdealOutcome) : Prop :=
  let detI := detIdeal p seed Y_pub Y_exp wctr Ds o.st.signed
  CtrIdealStateInv p Y_pub Y_exp wctr rejWots Ds Q o.st ∧
  o.vr.logV.length ≤ p.hashCalls ∧
  (∀ u ∈ o.vr.logV, (totalLookup detI o.vr.tblFinal u).isSome = true) ∧
  (o.vr.ok = true →
    verifyGuard p (seed ++ pkRootY p Y_pub) o.st.ctx o.st.sig = true ∧
    let u0 := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) (parse p o.st.sig).r o.st.ctx o.st.msg (parse p o.st.sig).ctr
    (totalLookup detI o.vr.tblPre u0).isSome = true ∧
    totalLookup detI o.vr.tblPre u0 = totalLookup detI o.vr.tblFinal u0 ∧
    @verifyT (tmpHashModel detI o.vr.tblFinal) p (seed ++ pkRootY p Y_pub) o.st.ctx o.st.msg o.st.sig =
      ⟨o.vr.ok, o.vr.logV⟩)

private theorem idealCtrInner_inv {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32))
    (hRs : ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
      ∀ v ∈ rTr.1, zeroOK p v.toList = false) :
    prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
      (CtrIdealOutcomeInv p seed Y_pub Y_exp wctr rejWots Ds Q) = 1 := by
  have hst := runAdvIdealMsgCtr_inv seed Y_pub Y_exp wctr hrej hmax Ds (A (seed ++ pkRootY p Y_pub))
    [] [] [] rejWots Rs Ds [] [] false hRs
    (fun _ => ⟨by simp, hrej.1, fun kv hkv => Or.inl hkv, by simp, by simp, fun kv hkv => Or.inl hkv⟩)
  simp only [List.length_nil, Nat.zero_add] at hst
  have hge : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (A (seed ++ pkRootY p Y_pub))
        [] [] [] rejWots Rs Ds [] [] false)
      (CtrIdealStateInv p Y_pub Y_exp wctr rejWots Ds Q) ≤
    prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
      (CtrIdealOutcomeInv p seed Y_pub Y_exp wctr rejWots Ds Q) := by
    unfold idealCtrInner
    rw [prob_bind]; unfold prob
    refine expect_le _ fun st => ?_
    by_cases hsi : CtrIdealStateInv p Y_pub Y_exp wctr rejWots Ds Q st
    · rw [ite_eq_left hsi]
      let detI := detIdeal p seed Y_pub Y_exp wctr Ds st.signed
      have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub) detI st.ctx st.msg st.sig st.tbl)
            fun vr => .pure ⟨st, vr⟩) (CtrIdealOutcomeInv p seed Y_pub Y_exp wctr rejWots Ds Q) = 1 := by
        rw [prob_bind_pure]
        unfold finishVerify; dsimp only
        cases hg : verifyGuard p (seed ++ pkRootY p Y_pub) st.ctx st.sig with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, prob_pure]
          exact ite_eq_left ⟨hsi, Nat.zero_le _, by simp, fun h => by cases h⟩
        | true =>
          simp only [↓reduceIte]
          have hhc := hashCalls_ge_two hv
          have hbindI : totalLookup detI st.tbl (bindInput p seed) = some (Y_pub .params) := by
            simp [totalLookup, detI, detIdeal_bindInput hv hseed st.signed]
          have hseed'I : ((totalLookup detI st.tbl (bindInput p seed)).getD defaultVec32).toList.take 16 =
              boundSeedY Y_pub := by rw [hbindI]; rfl
          rw [hseed'I]
          let u0 := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) (parse p st.sig).r st.ctx st.msg (parse p st.sig).ctr
          cases hl0 : totalLookup detI st.tbl u0 with
          | some v0 =>
            rw [prob_bind_pure]
            refine evalVerify_invariant p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig detI
              (p.hashCalls - 2) 2 st.tbl (by omega) (fun i hi u hget => by
                match i with
                | 0 =>
                  rw [verifyT_log_head0 hseed hg] at hget
                  simp only [Option.some.injEq] at hget; subst hget; rw [hbindI]; rfl
                | 1 =>
                  rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detIdeal hv hseed] at hget
                  simp only [Option.some.injEq] at hget; subst hget; rw [hl0]; rfl)
              _ (fun ok tblF logV hall hext _ _ hvT => by
                have hlenV : logV.length ≤ p.hashCalls := by
                  have := @verifyT_log_length_le (tmpHashModel detI tblF) p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig
                  rwa [hvT] at this
                exact ⟨hsi, hlenV, hall, fun _ => ⟨hg, by rw [hl0]; rfl, hl0.trans (hext u0 v0 hl0).symm, hvT⟩⟩)
          | none =>
            rw [prob_bind, ← expect_const unifDigestVec 1]
            refine expect_congr unifDigestVec fun v0 => ?_
            rw [prob_bind_pure]
            have hdetI0 : detI u0 = none := by
              unfold totalLookup at hl0
              cases hd : detI u0 with
              | none => rfl | some _ => rw [hd] at hl0; cases hl0
            have hl1 : totalLookup detI ((u0, v0) :: st.tbl) u0 = some v0 := by
              simp [totalLookup, hdetI0, lookupAssoc_cons_eq]
            refine evalVerify_invariant p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig detI
              (p.hashCalls - 2) 2 ((u0, v0) :: st.tbl) (by omega) (fun i hi u hget => by
                match i with
                | 0 =>
                  rw [verifyT_log_head0 hseed hg] at hget
                  simp only [Option.some.injEq] at hget; subst hget
                  simp [totalLookup, detI, detIdeal_bindInput hv hseed st.signed]
                | 1 =>
                  rw [verifyT_log_head1 hseed hg, boundSeed_tmpHashModel_detIdeal hv hseed] at hget
                  simp only [Option.some.injEq] at hget; subst hget; rw [hl1]; rfl)
              _ (fun ok tblF logV hall hext _ _ hvT => by
                have hlenV : logV.length ≤ p.hashCalls := by
                  have := @verifyT_log_length_le (tmpHashModel detI tblF) p (seed ++ pkRootY p Y_pub) st.ctx st.msg st.sig
                  rwa [hvT] at this
                exact ⟨hsi, hlenV, hall, fun _ => ⟨hg, by rw [hl1]; rfl, hl1.trans (hext u0 v0 hl1).symm, hvT⟩⟩)
      unfold prob at hfin1; rw [hfin1]; exact le_refl 1
    · rw [ite_eq_right hsi]; exact zero_le _
  rw [hst] at hge
  exact nnq_le_antisymm (prob_le_one _ _) hge

private def maxBytesLen' : List Bytes → Nat
  | [] => 0
  | x :: xs => max x.length (maxBytesLen' xs)

private theorem le_maxBytesLen' {xs : List Bytes} {x : Bytes} (hx : x ∈ xs) :
    x.length ≤ maxBytesLen' xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [maxBytesLen']
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hrest) (Nat.le_max_right ..)

private theorem msgInput_length_ge_msg' (seed root r ctx msg ctr : Bytes) :
    msg.length ≤ (msgInput seed root r ctx msg ctr).length := by
  simp only [msgInput, tweakInput, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Deterministic extraction on any valid winning outcome of `idealCtrInner`. -/
private theorem idealCtr_win_implies_col_or_fors {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {Ds : List (Vector UInt8 32)}
    (hDs_zero : ∀ d ∈ Ds, zeroOK p d.toList = true) {Q : Nat} {o : CtrIdealOutcome}
    (hinv : CtrIdealOutcomeInv p seed Y_pub Y_exp wctr rejWots Ds Q o)
    (hok : o.vr.ok = true)
    (hfresh : isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true)
    (hnR : ¬ EvCtrBadR o)
    (hnSec : ¬ EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds o) :
    EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) o ∨ EvCtrForsHit p Ds o := by
  let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
  let seed' := boundSeedY Y_pub
  let root := pkRootY p Y_pub
  let pk := seed ++ root
  let detI := detIdeal p seed Y_pub Y_exp wctr Ds o.st.signed
  have hseed'_len : seed'.length = 16 := boundSeedY_length Y_pub
  have hroot_len : root.length = 16 := pkRootY_length p Y_pub
  have hbadF : o.st.badR = false := by
    cases hb : o.st.badR
    · rfl
    · exact absurd hb hnR
  obtain ⟨⟨-, hstate⟩, -, hlog_ans, hok_inv⟩ := hinv
  obtain ⟨hDs_split, hsigned_nodup, -, hslots, hentries, hsigC⟩ := hstate hbadF
  obtain ⟨hguard, hu0_pre_is, hu0_pre_eq, hvT_ideal⟩ := hok_inv hok
  -- Pad every `none` slot in `usedSlots.reverse` and every remaining slot in `remDs` with a fresh `dummyRec s`
  let M := 1 + maxBytesLen' (o.st.msg :: o.vr.logV ++ o.vr.tblFinal.map Prod.fst ++ o.st.signed.map Prod.fst)
  let dummyRec (s : Nat) : SignRecord := ⟨[], List.replicate (M + s) 0, be 0 16, be 0 4⟩
  let dummyInp (s : Nat) : Bytes := msgInput seed' root (be 0 16) [] (List.replicate (M + s) 0) (be 0 4)
  let allSlots : List (Option SignedEntry × Vector UInt8 32) :=
    o.st.usedSlots.reverse ++ o.st.remDs.map (fun d => (none, d))
  have hallSlots_snd : allSlots.map Prod.snd = Ds := by
    simp only [allSlots, List.map_append, List.map_reverse, List.map_map]
    have hmap : (o.st.remDs.map (Prod.snd ∘ fun d => ((none : Option SignedEntry), d))) = o.st.remDs := by
      induction o.st.remDs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [hmap]; exact hDs_split
  have hallSlots_len : allSlots.length = Ds.length := by
    rw [← hallSlots_snd, List.length_map]
  let qsFull : List SignRecord :=
    (List.range Ds.length).map fun s =>
      match allSlots[s]? with
      | some (some e, _) => e.record
      | _ => dummyRec s
  let dummySigned : List (Bytes × Vector UInt8 32) :=
    (List.range Ds.length).map fun s => (dummyInp s, Ds.getD s defaultVec32)
  let signedFull := o.st.signed ++ dummySigned
  let Hfull : HashModel := mkHashModel p seed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal
  have hdummy_len : ∀ s, M ≤ (dummyInp s).length := fun s => by
    have h1 := msgInput_length_ge_msg' seed' root (be 0 16) [] (List.replicate (M + s) 0) (be 0 4)
    simp only [List.length_replicate] at h1
    dsimp only [dummyInp]; omega
  have hdummy_not_mem_all : ∀ s u,
      u ∈ o.st.msg :: o.vr.logV ++ o.vr.tblFinal.map Prod.fst ++ o.st.signed.map Prod.fst →
      dummyInp s ≠ u := fun s u hu heq => by
    have hle := le_maxBytesLen' hu
    have hge := hdummy_len s
    rw [heq] at hge; omega
  have hdummy_ne_log : ∀ s, ∀ u ∈ o.vr.logV, dummyInp s ≠ u := fun s u hu =>
    hdummy_not_mem_all s u (by simp [hu])
  have hdummy_ne_signed : ∀ s, ∀ kv ∈ o.st.signed, dummyInp s ≠ kv.1 := fun s kv hkv =>
    hdummy_not_mem_all s kv.1 (by simp [List.mem_map_of_mem hkv])
  have hdummy_inj : ∀ s1 s2, dummyInp s1 = dummyInp s2 → s1 = s2 := fun s1 s2 h => by
    have h1 := (msgInput_inj hseed'_len hseed'_len hroot_len hroot_len (be_length 0 16) (be_length 0 16)
      (by simp) (by simp) (be_length 0 4) (be_length 0 4) h).2.2.2.2.1
    have hl := congrArg List.length h1
    simp only [List.length_replicate] at hl; omega
  have hsignedFull_nodup : (signedFull.map Prod.fst).Nodup := by
    rw [List.map_append]
    have hdn : (dummySigned.map Prod.fst).Nodup := by
      simp only [dummySigned, List.map_map]
      have key : ∀ (xs : List Nat), xs.Nodup → (xs.map fun s => dummyInp s).Nodup := by
        intro xs
        induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd
          simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
          exact ⟨fun ⟨y, hy, heq⟩ => hnd.1 (hdummy_inj y x heq ▸ hy), ih hnd.2⟩
      exact key (List.range Ds.length) List.nodup_range
    rw [List.nodup_append]
    refine ⟨hsigned_nodup, hdn, fun u hu1 v hu2 heq => ?_⟩
    rw [List.mem_map] at hu1 hu2
    obtain ⟨kv, hkv, rfl⟩ := hu1
    obtain ⟨kv2, hkv2, rfl⟩ := hu2
    simp only [dummySigned, List.mem_map, List.mem_range] at hkv2
    obtain ⟨s, -, rfl⟩ := hkv2
    exact hdummy_ne_signed s kv hkv heq.symm
  -- `Hfull` agrees with `tmpHashModel detI o.vr.tblFinal` on every `u ∈ o.vr.logV`
  have hagree_log : ∀ u ∈ o.vr.logV,
      (tmpHashModel detI o.vr.tblFinal).sha256 u = Hfull.sha256 u := by
    intro u hu
    have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u :=
      fun hh => hnSec ⟨u, List.mem_append_right _ hu, hh⟩
    have hdet_eq : detReal p seed skSeed Y_pub Y_sec wctr o.st.signed u = detI u :=
      detReal_eq_detIdeal hv hseed hpub o.st.signed hnh
    have hnot_dummy : lookupAssoc dummySigned u = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv
      simp only [dummySigned, List.mem_map, List.mem_range] at hkv
      obtain ⟨s, -, rfl⟩ := hkv
      exact hdummy_ne_log s u hu
    change (totalLookup detI o.vr.tblFinal u).getD defaultVec32 =
      mkHashModelFn p seed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal u
    unfold totalLookup
    rw [← hdet_eq]
    unfold detReal mkHashModelFn
    cases hlh : lookupHonest p seed skSeed Y_pub Y_sec wctr u with
    | some v => rfl
    | none =>
      cases hls : lookupAssoc o.st.signed u with
      | some v => rw [lookupAssoc_append_left hls]; rfl
      | none =>
        rw [lookupAssoc_append_right hls, hnot_dummy]
        cases lookupAssoc o.vr.tblFinal u <;> rfl
  have hvT_full : @verifyT Hfull p pk o.st.ctx o.st.msg o.st.sig = ⟨o.vr.ok, o.vr.logV⟩ := by
    have heq := (verifyT_deterministicTrace p pk o.st.ctx o.st.msg o.st.sig).eq_of_agree
      (by rw [hvT_ideal]; exact hagree_log)
    rw [← heq, hvT_ideal]
  have hverify_full : @verify Hfull p (seed ++ @pkRoot Hfull p seed skSeed) o.st.ctx o.st.msg o.st.sig = true := by
    unfold verify
    rw [pkRoot_mkHashModel hv hseed, hvT_full]
    exact hok
  -- `qsFull` matches `Ds` 1-to-1 under `Hfull`
  have hqs_len : qsFull.length = Ds.length := by simp [qsFull]
  have hqs_dig : ∀ s < qsFull.length, ∀ e d, qsFull[s]? = some e → Ds[s]? = some d →
      @SignRecord.digest Hfull p seed skSeed e = d.toList := by
    intro s hs e d he hd
    have hsD : s < Ds.length := hqs_len ▸ hs
    have hsA : s < allSlots.length := hallSlots_len.symm ▸ hsD
    have hds_eq : allSlots[s].2 = d := by
      have h1 : (allSlots.map Prod.snd)[s]? = some d := by rw [hallSlots_snd]; exact hd
      rw [List.getElem?_map, List.getElem?_eq_getElem hsA] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      exact h1
    simp only [qsFull, List.getElem?_map, List.getElem?_range hsD, Option.map_some, Option.some.injEq] at he
    rw [List.getElem?_eq_getElem hsA] at he
    cases hslot : allSlots[s].1 with
    | some ent =>
      have hslot_eq : allSlots[s] = (some ent, allSlots[s].2) := by
        cases h0 : allSlots[s]; simp [h0] at hslot; exact Prod.ext hslot rfl
      rw [hslot_eq] at he
      simp only at he
      subst he
      have hmem_all : allSlots[s] ∈ allSlots := List.getElem_mem hsA
      have hmem_used : (some ent, allSlots[s].2) ∈ o.st.usedSlots := by
        rw [hslot_eq] at hmem_all
        simp only [allSlots, List.mem_append, List.mem_reverse, List.mem_map] at hmem_all
        rcases hmem_all with h1 | ⟨_, _, hc⟩
        · exact h1
        · cases hc
      obtain ⟨hent_mem, hent_dig⟩ := hslots _ hmem_used ent rfl
      have hpair_mem : (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr, ent.digest) ∈ signedFull :=
        List.mem_append_left _ (hentries ent hent_mem).2.2.2.2.2
      have hlook := lookupAssoc_of_nodup_mem hsignedFull_nodup hpair_mem
      unfold SignRecord.digest hash
      rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed]
      have hsha : Hfull.sha256 (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr) = ent.digest := by
        rw [mkHashModel_of_not_honest (fun a hdom => msgInput_ne_honestInputY hseed hdom), hlook]
      rw [hsha, hent_dig, hds_eq]
    | none =>
      have hslot_eq : allSlots[s] = (none, allSlots[s].2) := by
        cases h0 : allSlots[s]; simp [h0] at hslot; exact Prod.ext hslot rfl
      rw [hslot_eq] at he
      simp only at he
      subst he
      have hgetD : Ds.getD s defaultVec32 = d := by rw [List.getD_eq_getElem?_getD, hd]; rfl
      have hpair_mem : (dummyInp s, d) ∈ signedFull := by
        refine List.mem_append_right _ ?_
        rw [← hgetD]
        exact List.mem_map.mpr ⟨s, List.mem_range.mpr hsD, rfl⟩
      have hlook := lookupAssoc_of_nodup_mem hsignedFull_nodup hpair_mem
      unfold SignRecord.digest hash
      rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed]
      have hsha : Hfull.sha256 (dummyInp s) = d := by
        rw [mkHashModel_of_not_honest (fun a hdom => msgInput_ne_honestInputY hseed hdom), hlook]
      exact congrArg Vector.toList hsha
  -- `TranscriptValid` for `qsFull` under `Hfull`
  have htr_valid : @TranscriptValid Hfull p seed skSeed wctr qsFull := by
    intro e he
    obtain ⟨s, hs, hget⟩ := List.getElem_of_mem he
    have hsD : s < Ds.length := hqs_len ▸ hs
    have hsA : s < allSlots.length := hallSlots_len.symm ▸ hsD
    have hdig_s := hqs_dig s hs e Ds[s] (by rw [List.getElem?_eq_getElem hs, hget]) (List.getElem?_eq_getElem hsD)
    have hfields : e.ctx.length ≤ 255 ∧ e.r.length = 16 ∧ e.ctr.length = 4 := by
      have hget' : qsFull[s]? = some e := by rw [List.getElem?_eq_getElem hs, hget]
      simp only [qsFull, List.getElem?_map, List.getElem?_range hsD, Option.map_some, Option.some.injEq] at hget'
      rw [List.getElem?_eq_getElem hsA] at hget'
      cases hslot : allSlots[s].1 with
      | some ent =>
        have hslot_eq : allSlots[s] = (some ent, allSlots[s].2) := by
          cases h0 : allSlots[s]; simp [h0] at hslot; exact Prod.ext hslot rfl
        rw [hslot_eq] at hget'; simp only at hget'; subst hget'
        have hmem_all : allSlots[s] ∈ allSlots := List.getElem_mem hsA
        rw [hslot_eq] at hmem_all
        simp only [allSlots, List.mem_append, List.mem_reverse, List.mem_map] at hmem_all
        rcases hmem_all with h1 | ⟨_, _, hc⟩
        · obtain ⟨hent_mem, -⟩ := hslots _ h1 ent rfl
          have h := hentries ent hent_mem; exact ⟨h.1, h.2.1, h.2.2.1⟩
        · cases hc
      | none =>
        have hslot_eq : allSlots[s] = (none, allSlots[s].2) := by
          cases h0 : allSlots[s]; simp [h0] at hslot; exact Prod.ext hslot rfl
        rw [hslot_eq] at hget'; simp only at hget'; subst hget'
        exact ⟨by simp [dummyRec], be_length 0 16, be_length 0 4⟩
    refine ⟨hfields.1, hfields.2.1, hfields.2.2, ?_, ?_⟩
    · rw [hdig_s]; exact hDs_zero Ds[s] (List.getElem_mem hsD)
    · intro j hj
      have hleaf_lt : (@SignRecord.leaf Hfull p seed skSeed e) < 2 ^ p.h := leafIndex_lt p _
      have hs_le : (p.heights.take j).sum ≤ p.h := by
        unfold Params.h
        have := congrArg List.sum (List.take_append_drop j p.heights)
        rw [List.sum_append] at this; omega
      let g := (@SignRecord.leaf Hfull p seed skSeed e) / 2 ^ (p.heights.take j).sum
      have hg_lt : g < 2 ^ (p.h - (p.heights.take j).sum) := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, Nat.add_sub_of_le hs_le]
        exact hleaf_lt
      dsimp only
      rw [boundSeed_mkHashModel hv hseed, honestP_mkHashModel hv hseed hj hg_lt]
      have hp_ok := hpub j hj g hg_lt
      refine ⟨hp_ok.1, ?_⟩
      have hdom5 : IsKeyDomain p (.wotsDigest j g) := ⟨⟨hj, hg_lt⟩, fun h => by cases h⟩
      have hwd := mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal hdom5
      have hval : (@hash Hfull (wotsDigestInput seed' j g (honestPY p Y_pub j g)
            (wctr j g (honestPY p Y_pub j g)))).val =
          (Y_pub (.wotsDigest j g)).toList := by
        simpa [hash, wotsDigestInput, honestInputY, honestPayloadY, combineY, isSecAdrs, seed'] using
          congrArg Vector.toList hwd
      rw [hval]; exact hp_ok.2
  -- Freshness against `qsFull`
  have hfresh_full : ∀ e ∈ qsFull,
      (o.st.ctx, o.st.msg, o.st.sig) ≠ (e.ctx, e.msg, (@SignRecord.sig Hfull p seed skSeed wctr e).bytes) := by
    intro e he heq
    obtain ⟨s, hs, hget⟩ := List.getElem_of_mem he
    have hsD : s < Ds.length := hqs_len ▸ hs
    have hsA : s < allSlots.length := hallSlots_len.symm ▸ hsD
    have hget' : qsFull[s]? = some e := by rw [List.getElem?_eq_getElem hs, hget]
    simp only [qsFull, List.getElem?_map, List.getElem?_range hsD, Option.map_some, Option.some.injEq] at hget'
    rw [List.getElem?_eq_getElem hsA] at hget'
    cases hslot : allSlots[s].1 with
    | some ent =>
      have hslot_eq : allSlots[s] = (some ent, allSlots[s].2) := by
        cases h0 : allSlots[s]; simp [h0] at hslot; exact Prod.ext hslot rfl
      rw [hslot_eq] at hget'; simp only at hget'; subst hget'
      have hmem_all : allSlots[s] ∈ allSlots := List.getElem_mem hsA
      rw [hslot_eq] at hmem_all
      simp only [allSlots, List.mem_append, List.mem_reverse, List.mem_map] at hmem_all
      rcases hmem_all with h1 | ⟨_, _, hc⟩
      · obtain ⟨hent_mem, hent_dig⟩ := hslots _ h1 ent rfl
        have hpair_mem : (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr, ent.digest) ∈ signedFull :=
          List.mem_append_left _ (hentries ent hent_mem).2.2.2.2.2
        have hsha : Hfull.sha256 (msgInput seed' root ent.record.r ent.record.ctx ent.record.msg ent.record.ctr) = ent.digest := by
          rw [mkHashModel_of_not_honest (fun a hdom => msgInput_ne_honestInputY hseed hdom),
            lookupAssoc_of_nodup_mem hsignedFull_nodup hpair_mem]
        have hd_mem : ent.digest ∈ Ds := by
          rw [← hallSlots_snd]
          have hmem2 : (some ent, allSlots[s].2) ∈ allSlots := by rw [← hslot_eq]; exact List.getElem_mem hsA
          rw [hent_dig]
          exact List.mem_map.mpr ⟨_, hmem2, rfl⟩
        have hsig_eq : @SignRecord.sig Hfull p seed skSeed wctr ent.record = ent.parts := by
          unfold SignRecord.sig
          rw [sign_mkHashModel hv hseed hsha, signY_depends_on_exp hv hpub hd_mem]
          exact (hentries ent hent_mem).2.2.2.1.symm
        rw [hsig_eq] at heq
        simp only [Prod.mk.injEq] at heq
        simp only [isFreshForgery, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne] at hfresh
        rcases hfresh ent hent_mem with (h1 | h2) | h3
        · exact h1 heq.1
        · exact h2 heq.2.1
        · exact h3 heq.2.2
      · cases hc
    | none =>
      have hslot_eq : allSlots[s] = (none, allSlots[s].2) := by
        cases h0 : allSlots[s]; simp [h0] at hslot; exact Prod.ext hslot rfl
      rw [hslot_eq] at hget'; simp only at hget'; subst hget'
      simp only [Prod.mk.injEq] at heq
      have hmsg_le : o.st.msg.length ≤ maxBytesLen' (o.st.msg :: o.vr.logV ++ o.vr.tblFinal.map Prod.fst ++ o.st.signed.map Prod.fst) :=
        le_maxBytesLen' (by simp)
      have hl := congrArg List.length heq.2.1
      simp only [dummyRec, List.length_replicate] at hl
      omega
  -- Invoke deterministic extraction `suf_cma_extraction`
  have hvalid : p.valid = true := by
    simp only [verifyGuard, Bool.and_eq_true] at hguard
    exact hguard.1.1.1
  have hextract := @suf_cma_extraction Hfull p hvalid seed skSeed hseed wctr qsFull htr_valid
    o.st.ctx o.st.msg o.st.sig hverify_full hfresh_full
  have hlog_full : (@verifyT Hfull p (seed ++ @pkRoot Hfull p seed skSeed) o.st.ctx o.st.msg o.st.sig).log = o.vr.logV := by
    rw [pkRoot_mkHashModel hv hseed, hvT_full]
  rw [hlog_full] at hextract
  rcases hextract with hcol | hwots | hfors | hsub
  · -- Event (a): `TargetCollision` → `EvCtrTargetCol`
    left
    obtain ⟨a, x, y, hdom_a, hhon, hne, hu_mem, hcoll⟩ := hcol
    rw [boundSeed_mkHashModel hv hseed] at hhon hu_mem hcoll
    have ha_ne6 : a ≠ .msgDigest := by intro h6; subst h6; simp [honestPayload] at hhon
    have ha_ne9 : a ≠ .params := by intro h9; subst h9; simp [honestPayload] at hhon
    have hkd : IsKeyDomain p a := ⟨hdom_a, ha_ne6⟩
    have hy_eq : y = honestPayloadY p skSeed Y_pub Y_sec wctr a := by
      rw [honestPayload_mkHashModel hv hseed hkd ha_ne9, Option.some.injEq] at hhon
      exact hhon.symm
    subst hy_eq
    let u := tweakInput seed' a x
    have hu_not_hon : ∀ a', IsKeyDomain p a' → u ≠ honestInputY p seed skSeed Y_pub Y_sec wctr a' := by
      intro a' hkd' heq
      cases a' with
      | params =>
        exact tweakInput_ne_bindInput (hseed'_len.trans hseed.symm) ha_ne9 heq
      | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
      | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
        have hinj := tweakInput_inDomain_inj hv hdom_a hkd'.1 heq
        obtain ⟨rfl, hxy⟩ := hinj
        exact hne hxy
    -- `u` cannot be in `signedFull`: not `rejWots` (by `verifyT_accept_wotsDigest_ok`), not msgInput (type ≠ 6)
    have hu_not_signedFull : lookupAssoc signedFull u = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      rw [List.mem_append] at hkv
      rcases hkv with hs_mem | hd_mem
      · rcases hsigC kv hs_mem with hrw | ⟨ent, -, rfl⟩ | ⟨-, r', ctx', msg', ctr', hku⟩
        · -- `kv ∈ rejWots`: impossible because `verify = true` rejects `digits = none`!
          obtain ⟨⟨j, g, c, -, -, -, -, hku⟩, hdig_none⟩ := hrej.2 kv hrw
          unfold wotsDigestInput at hku
          have hu_in_log : tweakInput seed' (.wotsDigest j g) (honestPY p Y_pub j g ++ c) ∈
              (@verifyT Hfull p (seed ++ @pkRoot Hfull p seed skSeed) o.st.ctx o.st.msg o.st.sig).log := by
            dsimp only [seed']
            rw [hlog_full, ← hku, heq]; exact hu_mem
          have hok_dig := @verifyT_accept_wotsDigest_ok Hfull p _ _ _ _ hverify_full seed' _ hseed'_len j g hu_in_log
          have hsha_kv : Hfull.sha256 kv.1 = kv.2 := by
            rw [mkHashModel_of_not_honest (validRejWots_not_honest hv hseed hpub hrej hrw),
              lookupAssoc_of_nodup_mem hsignedFull_nodup (List.mem_append_left _ hs_mem)]
          have hval_eq : (@hash Hfull (tweakInput seed' (.wotsDigest j g) (honestPY p Y_pub j g ++ c))).val = kv.2.toList := by
            show (Hfull.sha256 _).toList = kv.2.toList
            dsimp only [seed']
            rw [← hku, hsha_kv]
          rw [hval_eq, hdig_none] at hok_dig
          cases hok_dig
        · exact tweakInput_ne_of_type_ne rfl (by
            cases a with
            | msgDigest => exact absurd rfl ha_ne6
            | _ => simp [Adrs.type, Adrs.fields]) heq.symm
        · rw [hku] at heq
          exact tweakInput_ne_of_type_ne rfl (by
            cases a with
            | msgDigest => exact absurd rfl ha_ne6
            | _ => simp [Adrs.type, Adrs.fields]) heq.symm
      · simp only [dummySigned, List.mem_map, List.mem_range] at hd_mem
        obtain ⟨s, -, rfl⟩ := hd_mem
        exact hdummy_ne_log s u hu_mem heq
    have hu_not_signed : lookupAssoc o.st.signed u = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      exact lookupAssoc_eq_none_iff.mp hu_not_signedFull kv (List.mem_append_left _ hkv) heq
    have hu_not_exp : lookupExposed p seed Y_pub Y_exp wctr Ds u = none := by
      have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u :=
        fun hh => hnSec ⟨u, List.mem_append_right _ hu_mem, hh⟩
      rw [← lookupHonest_eq_lookupExposed hv hseed hpub hnh]
      exact lookupHonest_eq_none_iff.mpr hu_not_hon
    have hu_tbl_is := hlog_ans u hu_mem
    unfold totalLookup detIdeal at hu_tbl_is
    rw [hu_not_exp, hu_not_signed] at hu_tbl_is
    cases hl : lookupAssoc o.vr.tblFinal u with
    | none => simp [hl] at hu_tbl_is
    | some v =>
      have hsha_u : Hfull.sha256 u = v := by
        rw [mkHashModel_of_not_honest hu_not_hon, hu_not_signedFull, hl]
      have hsha_y : Hfull.sha256 (honestInputY p seed skSeed Y_pub Y_sec wctr a) = combineY Y_pub Y_sec a :=
        mkHashModel_honestInputY hv hseed skSeed Y_pub Y_sec wctr signedFull o.vr.tblFinal hkd
      have ht16 : v.toList.take 16 = (combineY Y_pub Y_sec a).toList.take 16 := by
        have h1 : (@th Hfull seed' a x).val = v.toList.take 16 := by simp [th, hash, u, hsha_u]
        have h2 : (@th Hfull seed' a (honestPayloadY p skSeed Y_pub Y_sec wctr a)).val =
            (combineY Y_pub Y_sec a).toList.take 16 := by
          have h3 : tweakInput seed' a (honestPayloadY p skSeed Y_pub Y_sec wctr a) =
              honestInputY p seed skSeed Y_pub Y_sec wctr a := (honestInputY_of_ne_params ha_ne9).symm
          simp [th, hash, h3, hsha_y]
        rw [← h1, ← h2]; exact hcoll.2
      exact ⟨(u, v), lookupAssoc_eq_some_mem hl, a, x, hkd, ha_ne9, rfl, ht16⟩
  · -- Event (b): `WotsPreimage` → contradicts `¬ EvCtrBadSec`
    exfalso
    obtain ⟨u, hu, a, hkd, hnotexp, heq⟩ :=
      wotsPreimage_implies_hidden hv hseed hqs_len hqs_dig hwots
    exact hnSec ⟨u, List.mem_append_right _ hu, a, hkd, hnotexp, heq⟩
  · -- Event (c): `ForsPreimage` → contradicts `¬ EvCtrBadSec`
    exfalso
    obtain ⟨u, hu, a, hkd, hnotexp, heq⟩ :=
      forsPreimage_implies_hidden hv hseed hqs_len hqs_dig hfors
    exact hnSec ⟨u, List.mem_append_right _ hu, a, hkd, hnotexp, heq⟩
  · -- Event (d): `ForsSubsetHit` → `EvCtrForsHit`
    right
    obtain ⟨hfresh_inp, hz_ok, hall_open⟩ := hsub
    rw [boundSeed_mkHashModel hv hseed, pkRoot_mkHashModel hv hseed] at hfresh_inp hz_ok hall_open
    let u0 := msgInput seed' root (parse p o.st.sig).r o.st.ctx o.st.msg (parse p o.st.sig).ctr
    have hu0_not_signed : lookupAssoc o.st.signed u0 = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      rcases hsigC kv hkv with hrw | ⟨ent, hent, rfl⟩ | ⟨hz_false, r', ctx', msg', ctr', hku⟩
      · exact validRejWots_ne_msgInput hrej hrw root (parse p o.st.sig).r o.st.ctx o.st.msg (parse p o.st.sig).ctr heq
      · -- `ent ∈ o.st.entries`: `(some ent, ent.digest) ∈ allSlots` gives `ent.record ∈ qsFull`
        have hmem_all : (some ent, ent.digest) ∈ allSlots :=
          List.mem_append_left _ (List.mem_reverse.mpr (hentries ent hent).2.2.2.2.1)
        obtain ⟨s, hsA, hgetA⟩ := List.getElem_of_mem hmem_all
        have hsD : s < Ds.length := hallSlots_len ▸ hsA
        have hent_in_qs : ent.record ∈ qsFull := by
          simp only [qsFull, List.mem_map, List.mem_range]
          refine ⟨s, hsD, ?_⟩
          rw [List.getElem?_eq_getElem hsA, hgetA]
        exact hfresh_inp ent.record hent_in_qs heq.symm
      · -- Rejected message digest: `Hfull.sha256 u0 = kv.2` has `zeroOK = false`, contradicting `hz_ok`!
        have hsha_u0 : Hfull.sha256 u0 = kv.2 := by
          rw [← heq, mkHashModel_of_not_honest (fun a hkd => by
            rw [hku]; exact msgInput_ne_honestInputY hseed hkd),
            lookupAssoc_of_nodup_mem hsignedFull_nodup (List.mem_append_left _ hkv)]
        have hz_val : zeroOK p (@hash Hfull u0).val = false := by
          simpa [hash, hsha_u0] using hz_false
        dsimp only [u0, seed', root] at hz_val
        rw [hz_val] at hz_ok; cases hz_ok
    have hu0_not_signedFull : lookupAssoc signedFull u0 = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      rw [List.mem_append] at hkv
      rcases hkv with hs_mem | hd_mem
      · exact lookupAssoc_eq_none_iff.mp hu0_not_signed kv hs_mem heq
      · simp only [dummySigned, List.mem_map, List.mem_range] at hd_mem
        obtain ⟨s, hsD, rfl⟩ := hd_mem
        -- `u0 ∈ o.vr.logV` (at index 1), so `dummyInp s ≠ u0`!
        have hu0_log : o.vr.logV[1]? = some u0 := by
          have h1 := verifyT_log_head1 (msg := o.st.msg) hseed hguard (tmpHashModel detI o.vr.tblFinal)
          rw [hvT_ideal, boundSeed_tmpHashModel_detIdeal hv hseed] at h1
          exact h1
        exact hdummy_ne_log s u0 (List.mem_of_getElem? hu0_log) heq
    have hu0_not_exp : lookupExposed p seed Y_pub Y_exp wctr Ds u0 = none := by
      have hnh : ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u0 := by
        rintro ⟨a, hdom, -, hu⟩; exact msgInput_ne_honestInputY hseed hdom hu
      rw [← lookupHonest_eq_lookupExposed hv hseed hpub hnh]
      exact lookupHonest_eq_none_iff.mpr fun a hkd => msgInput_ne_honestInputY hseed hkd
    have hu0_pre_is' := hu0_pre_is
    unfold totalLookup detIdeal at hu0_pre_is'
    rw [hu0_not_exp, hu0_not_signed] at hu0_pre_is'
    change (lookupAssoc o.vr.tblPre u0).isSome = true at hu0_pre_is'
    cases hl0 : lookupAssoc o.vr.tblPre u0 with
    | none => simp [hl0] at hu0_pre_is'
    | some v0 =>
      have hlF : lookupAssoc o.vr.tblFinal u0 = some v0 := by
        have h1 : totalLookup detI o.vr.tblPre u0 = some v0 := by
          simp [totalLookup, detI, detIdeal, hu0_not_exp, hu0_not_signed, hl0]
        have h2 : totalLookup detI o.vr.tblFinal u0 = some v0 := hu0_pre_eq.symm.trans h1
        simpa [totalLookup, detI, detIdeal, hu0_not_exp, hu0_not_signed] using h2
      have hsha0 : Hfull.sha256 u0 = v0 := by
        rw [mkHashModel_of_not_honest (fun a hkd => msgInput_ne_honestInputY hseed hkd),
          hu0_not_signedFull, hlF]
      dsimp only [u0, seed', root] at hsha0
      refine ⟨(u0, v0), lookupAssoc_eq_some_mem hl0, ?_⟩
      unfold digestHit
      rw [Bool.and_eq_true]
      refine ⟨by simpa [hash, hsha0] using hz_ok, ?_⟩
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      obtain ⟨e, he_qs, hleaf_e, hfors_e⟩ := hall_open i hi
      obtain ⟨s, hs, hget_e⟩ := List.getElem_of_mem he_qs
      have hsD : s < Ds.length := hqs_len ▸ hs
      have hdig_e := hqs_dig s hs e Ds[s] (by rw [List.getElem?_eq_getElem hs, hget_e]) (List.getElem?_eq_getElem hsD)
      unfold trOpened
      rw [List.any_eq_true]
      refine ⟨digestToPair p Ds[s], List.mem_map_of_mem (List.getElem_mem hsD), ?_⟩
      simp only [digestToPair, Bool.and_eq_true, beq_iff_eq]
      unfold SignRecord.leaf at hleaf_e
      rw [hdig_e] at hleaf_e hfors_e
      simpa [hash, hsha0] using And.intro hleaf_e hfors_e

/-! ### Four concrete event bounds on `idealCtrInner` -/

private theorem runAdvIdealMsgCtr_badR_le {p : Params} {seed : Bytes}
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (cache : List (Bytes × Bytes × Option SigParts))
      (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ x ∈ cache, x.1.length ≤ 255) →
      let seed' := boundSeedY Y_pub
      let root := pkRootY p Y_pub
      let remTbl := tbl.filter fun kv => cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1
      prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A entries cache usedSlots signed remRs remDs tbl advQs false)
        (fun st => st.badR = true) ≤
      ofFrac (remTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)
  | _, _, .output .., _, _, _, _, _, _, _, _, _ => by
    simp only [runAdvIdealMsgCtr, prob_pure]
    rw [ite_eq_right (by decide)]; exact zero_le _
  | Q + 1, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, hca => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let remTbl := tbl.filter fun kv => cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1
    rw [runAdvIdealMsgCtr]
    split
    · refine le_trans (runAdvIdealMsgCtr_badR_le Y_pub Y_exp wctr Ds (k _) entries cache usedSlots signed remRs remDs tbl (u :: advQs) hca) ?_
      rw [le_iff]; exact Nat.mul_le_mul_right _ (by omega)
    · refine prob_bind_le unifDigestVec _ _ _ fun v => ?_
      refine le_trans (runAdvIdealMsgCtr_badR_le Y_pub Y_exp wctr Ds (k v) entries cache usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) hca) ?_
      have hlen : (((u, v) :: tbl).filter fun kv =>
          cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1).length ≤ remTbl.length + 1 := by
        simp only [List.filter_cons]; split <;> simp [remTbl]
      dsimp only [remTbl, seed', root] at hlen
      rw [le_iff]; exact Nat.mul_le_mul_right _ (by omega)
  | Q, q + 1, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, hca => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let remTbl := tbl.filter fun kv => cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1
    have hseed'_len : seed'.length = 16 := boundSeedY_length Y_pub
    have hroot_len : root.length = 16 := pkRootY_length p Y_pub
    dsimp only
    unfold runAdvIdealMsgCtr
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases hl : lookupCache cache ctx msg with
      | some res =>
        exact runAdvIdealMsgCtr_badR_le Y_pub Y_exp wctr Ds (k res) entries cache usedSlots signed remRs remDs tbl advQs hca
      | none =>
        cases remRs with
        | nil =>
          exact runAdvIdealMsgCtr_badR_le Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed [] remDs tbl advQs hca
        | cons rTr restRs =>
          cases remDs with
          | nil =>
            exact runAdvIdealMsgCtr_badR_le Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed (rTr :: restRs) [] tbl advQs hca
          | cons d restDs =>
            let hitTbl := remTbl.filter fun kv => isMsgInputFor seed' root ctx msg kv.1
            let nextRemTbl := remTbl.filter fun kv => !isMsgInputFor seed' root ctx msg kv.1
            have hsplit_len : hitTbl.length + nextRemTbl.length = remTbl.length := by
              have key : ∀ (xs : List (Bytes × Vector UInt8 32)) (P : Bytes × Vector UInt8 32 → Bool),
                  (xs.filter P).length + (xs.filter fun x => !P x).length = xs.length := by
                intro xs P
                induction xs with
                | nil => rfl
                | cons x xs ih => simp only [List.filter_cons]; cases P x <;> simp <;> omega
              exact key remTbl (fun kv => isMsgInputFor seed' root ctx msg kv.1)
            have hnext_eq : ∀ resOpt : Option SigParts, (tbl.filter fun kv =>
                ((ctx, msg, resOpt) :: cache).all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1) = nextRemTbl := fun _ => by
              simp only [nextRemTbl, remTbl, List.filter_filter]
              refine List.filter_congr fun kv _ => by simp [List.all_cons]
            have hhit_le : prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) ≤
                ofFrac hitTbl.length (2 ^ 128) (Nat.two_pow_pos 128) := by
              have hsub : prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) ≤
                  prob unifSecret (fun r => ∃ kv ∈ hitTbl, r = slice kv.1 28 16) := by
                refine prob_mono unifSecret fun r hhit => ?_
                unfold hasMsgHitInTbl at hhit
                rw [List.any_eq_true] at hhit
                obtain ⟨kv, hkv, hpred⟩ := hhit
                simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                have hmem_rem : kv ∈ remTbl := by
                  rw [List.mem_filter]
                  refine ⟨hkv, ?_⟩
                  rw [List.all_eq_true]
                  intro x hx
                  simp only [Bool.not_eq_true']
                  cases hmatch : isMsgInputFor seed' root x.1 x.2.1 kv.1 with
                  | false => rfl
                  | true =>
                    obtain ⟨hc_eq, hm_eq⟩ := isMsgInputFor_disj hseed'_len hroot_len (hca x hx) hctx hmatch hpred.1
                    unfold lookupCache at hl
                    cases hf : cache.find? (fun y => y.1 == ctx && y.2.1 == msg) with
                    | some _ => rw [hf] at hl; cases hl
                    | none =>
                      have hnone := List.find?_eq_none.mp hf x hx
                      simp [hc_eq, hm_eq] at hnone
                exact ⟨kv, List.mem_filter.mpr ⟨hmem_rem, hpred.1⟩, hpred.2.symm⟩
              refine le_trans hsub ?_
              have hub := prob_exists_list_le unifSecret hitTbl (fun kv r => r = slice kv.1 28 16)
                (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun kv _ => prob_unifSecret_eq_le (slice kv.1 28 16))
              refine le_trans hub ?_
              change ofFrac hitTbl.length 1 _ * ofFrac 1 (2 ^ 128) _ ≤ ofFrac hitTbl.length (2 ^ 128) _
              rw [mul_ofFrac, le_iff]; simp
            have hstep : prob (.bind unifSecret fun r =>
                  if hasMsgHitInTbl seed' root ctx msg r tbl then
                    runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed restRs restDs tbl advQs true
                  else
                    let acc := if rTr.2 then some d else none
                    let signed' := addCtrTrace seed' root r ctx msg 0 rTr.1 acc signed
                    match acc with
                    | some d' =>
                      let ctr := be rTr.1.length 4
                      let parts := signY p Y_pub Y_exp wctr r ctr d'.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                      runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k (some parts))
                        (entry :: entries) ((ctx, msg, some parts) :: cache)
                        ((some entry, d) :: usedSlots) signed' restRs restDs tbl advQs false
                    | none =>
                      runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                        entries ((ctx, msg, none) :: cache)
                        ((none, d) :: usedSlots) signed' restRs restDs tbl advQs false)
                  (fun st => st.badR = true) ≤
                prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) +
                ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by
              rw [prob_bind]
              have hpt : ∀ r : Bytes,
                  prob (if hasMsgHitInTbl seed' root ctx msg r tbl = true then
                      runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed restRs restDs tbl advQs true
                    else
                      let acc := if rTr.2 then some d else none
                      let signed' := addCtrTrace seed' root r ctx msg 0 rTr.1 acc signed
                      match acc with
                      | some d' =>
                        let ctr := be rTr.1.length 4
                        let parts := signY p Y_pub Y_exp wctr r ctr d'.toList
                        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                        runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k (some parts))
                          (entry :: entries) ((ctx, msg, some parts) :: cache)
                          ((some entry, d) :: usedSlots) signed' restRs restDs tbl advQs false
                      | none =>
                        runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                          entries ((ctx, msg, none) :: cache)
                          ((none, d) :: usedSlots) signed' restRs restDs tbl advQs false)
                    (fun st => st.badR = true) ≤
                  @ite NNQ (hasMsgHitInTbl seed' root ctx msg r tbl = true) (Classical.propDecidable _) 1 0 +
                  ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := fun r => by
                cases hhit : hasMsgHitInTbl seed' root ctx msg r tbl with
                | true =>
                  simp only [↓reduceIte]
                  exact le_trans (prob_le_one _ _) (le_add_right 1 _)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hr2 : rTr.2 with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hrec := runAdvIdealMsgCtr_badR_le (p := p) (seed := seed) Y_pub Y_exp wctr Ds
                      (k none) entries ((ctx, msg, none) :: cache) ((none, d) :: usedSlots)
                      (addCtrTrace seed' root r ctx msg 0 rTr.1 none signed) restRs restDs tbl advQs
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hrest
                        · exact hctx
                        · exact hca x hrest)
                    dsimp only at hrec; rw [hnext_eq none] at hrec
                    exact le_trans hrec (le_add_left _ _)
                  | true =>
                    simp only [↓reduceIte]
                    let ctr := be rTr.1.length 4
                    let parts := signY p Y_pub Y_exp wctr r ctr d.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d⟩
                    have hrec := runAdvIdealMsgCtr_badR_le (p := p) (seed := seed) Y_pub Y_exp wctr Ds
                      (k (some parts)) (entry :: entries) ((ctx, msg, some parts) :: cache)
                      ((some entry, d) :: usedSlots)
                      (addCtrTrace seed' root r ctx msg 0 rTr.1 (some d) signed) restRs restDs tbl advQs
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hrest
                        · exact hctx
                        · exact hca x hrest)
                    dsimp only at hrec; rw [hnext_eq (some parts)] at hrec
                    exact le_trans hrec (le_add_left _ _)
              calc expect unifSecret _
                  ≤ expect unifSecret (fun r =>
                      @ite NNQ (hasMsgHitInTbl seed' root ctx msg r tbl = true) (Classical.propDecidable _) 1 0 +
                      ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)) := expect_le unifSecret hpt
                _ = prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) +
                      ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by
                    rw [expect_add, expect_const]; rfl
            calc _ ≤ prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) +
                    ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := hstep
              _ ≤ ofFrac hitTbl.length (2 ^ 128) (Nat.two_pow_pos 128) +
                    ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) :=
                  add_le_add hhit_le (le_refl _)
              _ = ofFrac (hitTbl.length + (nextRemTbl.length + Q)) (2 ^ 128) (Nat.two_pow_pos 128) := add_ofFrac_same
              _ = ofFrac (remTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by rw [← Nat.add_assoc, hsplit_len]
    · simp only [hctx, ↓reduceIte]
      exact runAdvIdealMsgCtr_badR_le Y_pub Y_exp wctr Ds (k none) entries cache usedSlots signed remRs remDs tbl advQs hca

private theorem prob_idealCtr_badR_le {p : Params} (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR ≤
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) := by
  unfold idealCtrInner EvCtrBadR
  rw [prob_bind]
  have hinner : ∀ st : CtrGameState,
      prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl)
        fun vr => .pure (CtrIdealOutcome.mk st vr)) (fun o => o.st.badR = true) =
      @ite NNQ (st.badR = true) (Classical.propDecidable _) 1 0 := fun st => by
    rw [prob_bind_pure]; unfold prob
    by_cases hb : st.badR = true
    · rw [ite_eq_left hb]
      calc expect _ _ = expect _ (fun _ => 1) := expect_congr _ fun _ => ite_eq_left hb
        _ = 1 := expect_const _ 1
    · rw [ite_eq_right hb]
      calc expect _ _ = expect _ (fun _ => 0) := expect_congr _ fun _ => ite_eq_right hb
        _ = 0 := expect_zero _
  rw [expect_congr _ hinner]
  have h := runAdvIdealMsgCtr_badR_le (p := p) (seed := seed) Y_pub Y_exp wctr Ds
    (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots Rs Ds [] [] (by simp)
  dsimp only at h
  simp only [List.filter_nil, List.length_nil, Nat.zero_add] at h
  exact h

private theorem runAdvIdealMsgCtr_fresh_event_le (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32))
    (E : Bytes → Vector UInt8 32 → Prop) (B : NNQ)
    (hE : ∀ u, prob unifDigestVec (fun v => E u v) ≤ B)
    (cont : CtrGameState → Dist CtrIdealOutcome) (ev : CtrIdealOutcome → Prop) (kB : NNQ)
    (hcont : ∀ st, (∀ kv ∈ st.tbl, ¬ E kv.1 kv.2) → prob (cont st) ev ≤ kB) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache usedSlots signed remRs remDs tbl advQs badR,
      (∀ kv ∈ tbl, ¬ E kv.1 kv.2) →
      prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A entries cache usedSlots signed remRs remDs tbl advQs badR) cont) ev ≤
        ofNat Q * B + kB
  | Q, _, .output .., entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hnone => by
    simp only [runAdvIdealMsgCtr, prob_bind, expect_pure]
    exact le_trans (hcont _ hnone) (le_add_left _ _)
  | Q + 1, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hnone => by
    rw [runAdvIdealMsgCtr]
    split
    · refine le_trans (runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
          (k _) entries cache usedSlots signed remRs remDs tbl (u :: advQs) badR hnone) ?_
      exact add_le_add (mul_le_mul_right B (ofNat_le (Nat.le_succ Q))) (le_refl kB)
    · rw [prob_bind]
      have hstep : ∀ v : Vector UInt8 32,
          prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k v) entries cache usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR) cont) ev ≤
          @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + (ofNat Q * B + kB) := fun v => by
        by_cases he : E u v
        · rw [ite_eq_left he]; exact le_trans (prob_le_one _ _) (le_add_right 1 _)
        · rw [ite_eq_right he, zero_add]
          exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
            (k v) entries cache usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR (fun kv hkv => by
              rcases List.mem_cons.mp hkv with rfl | hrest
              · exact he
              · exact hnone kv hrest)
      calc expect unifDigestVec _
          ≤ expect unifDigestVec (fun v => @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + (ofNat Q * B + kB)) :=
              expect_le unifDigestVec hstep
        _ = prob unifDigestVec (fun v => E u v) + (ofNat Q * B + kB) := by rw [expect_add, expect_const]; rfl
        _ ≤ B + (ofNat Q * B + kB) := add_le_add (hE u) (le_refl _)
        _ = ofNat (Q + 1) * B + kB := by
              rw [← add_assoc, ofNat_add, right_distrib]
              change B + ofNat Q * B + kB = (ofNat Q * B + 1 * B) + kB
              rw [one_mul, add_comm B]
  | Q, q + 1, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hnone => by
    unfold runAdvIdealMsgCtr
    split
    · split
      · exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
          (k _) entries cache usedSlots signed remRs remDs tbl advQs badR hnone
      · cases remRs with
        | nil =>
          exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
            (k none) entries cache usedSlots signed [] remDs tbl advQs badR hnone
        | cons rTr restRs =>
          cases remDs with
          | nil =>
            exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
              (k none) entries cache usedSlots signed (rTr :: restRs) [] tbl advQs badR hnone
          | cons d restDs =>
            rw [prob_bind, expect_bind, ← expect_const unifSecret (ofNat Q * B + kB)]
            refine expect_le unifSecret fun r => ?_
            rw [← prob_bind]
            split
            · exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
                (k none) entries cache usedSlots signed restRs restDs tbl advQs true hnone
            · cases hr2 : rTr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
                  (k _) _ _ _ _ restRs restDs tbl advQs badR hnone
    · exact runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
        (k none) entries cache usedSlots signed remRs remDs tbl advQs badR hnone

private theorem prob_idealCtr_targetCol_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
      (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) ≤
    ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
  let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
  let B := ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)
  have h := runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds
    (HitsTargetCol p Y_pub Y_sec) B
    (fun u => prob_unifDigestVec_hitsTargetCol_le hv Y_pub Y_sec u)
    (fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
    (EvCtrTargetCol p Y_pub Y_sec)
    (ofNat p.hashCalls * B)
    (fun st hnone => by
      rw [prob_bind_pure]
      exact finishVerify_fresh_final_le hv seed (pkRootY p Y_pub) _ st.ctx st.msg st.sig
        (HitsTargetCol p Y_pub Y_sec) B (fun u => prob_unifDigestVec_hitsTargetCol_le hv Y_pub Y_sec u) st.tbl hnone)
    (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots Rs Ds [] [] false (by simp)
  refine le_trans h ?_
  have hmul : ∀ n : Nat, ofNat n * B = ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) := fun n => by
    change ofFrac n 1 (by decide) * ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) = _
    rw [mul_ofFrac, eq_iff]; simp
  rw [hmul Q, hmul p.hashCalls, add_ofFrac_same]
  exact le_refl _

private theorem prob_idealCtr_forsHit_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) ≤
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
  let opened := trOpened (Ds.map (digestToPair p))
  let B := fixedTranscriptProb p opened
  have hE : ∀ _ : Bytes, prob unifDigestVec (fun v => digestHit p opened v.toList = true) ≤ B :=
    fun _ => (prob_unifDigestVec_digestHit hv opened) ▸ le_refl B
  have h := runAdvIdealMsgCtr_fresh_event_le p seed Y_pub Y_exp wctr Ds
    (fun _ v => digestHit p opened v.toList = true) B hE
    (fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
    (EvCtrForsHit p Ds) B
    (fun st hnone => by
      rw [prob_bind_pure]
      exact finishVerify_fresh_pre_le p seed (pkRootY p Y_pub) _ st.ctx st.msg st.sig
        (fun _ v => digestHit p opened v.toList = true) B hE st.tbl hnone)
    (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots Rs Ds [] [] false (by simp)
  refine le_trans h ?_
  rw [ofNat_add, right_distrib]
  change ofNat Q * B + B ≤ ofNat Q * B + 1 * B
  rw [one_mul]; exact le_refl _

private theorem expect_idealCtr_badSec_le {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32))
    (hRs : ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
      ∀ v ∈ rTr.1, zeroOK p v.toList = false) :
    let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
    expect unifSecret (fun skSeed =>
      expect (sampleMap hidList) fun Y_hid =>
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
          (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) ≤
      ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
  dsimp only
  let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
  let dHid : Dist (Bytes × (Adrs → Vector UInt8 32)) :=
    .bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid)
  have hpack : expect unifSecret (fun skSeed =>
        expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) =
      expect dHid (fun p0 =>
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
          (EvCtrBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds)) := rfl
  rw [hpack]
  have hswap : expect dHid (fun p0 =>
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
          (EvCtrBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds)) =
      expect (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (fun o =>
        prob dHid (fun p0 => EvCtrBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds o)) := by
    unfold prob; exact expect_swap dHid (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) _
  rw [hswap]
  refine expect_le_of_prob_one (idealCtrInner_inv hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs)
    (fun o => prob_le_one dHid _) (fun o hinv => ?_)
  obtain ⟨⟨hQ, -⟩, hlog_le, -, -⟩ := hinv
  have hub := prob_exists_list_le dHid (o.st.advQs ++ o.vr.logV)
    (fun u p0 => IsHiddenInput p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds u)
    (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128))
    (fun u _ => prob_hidden_hit_le hv seed Y_pub Y_exp wctr Ds u)
  refine le_trans hub ?_
  change ofFrac (o.st.advQs ++ o.vr.logV).length 1 _ * ofFrac 1 (2 ^ 128) _ ≤
    ofFrac (Q + p.hashCalls) (2 ^ 128) _
  rw [mul_ofFrac, le_iff, List.length_append]
  simp only [Nat.mul_one, Nat.one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **SUF-CMA bound with real message-digest counter search and rejected WOTS+C counter table**:
the same bound as `rom_suf_cma_security`, for every fixed public table with `ValidPubTable`. -/
theorem rom_suf_cma_security_real_msg_ctr_with_rej {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  -- Step 1: exact reduction to pre-sampled `(Rs, Ds)` + `traceInner`
  have hstep1 : prob (sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) =
      expect (sampleRejTraces p maxCtr q) fun Rs =>
      expect (unifValidDigests p q) fun Ds =>
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) := by
    unfold sufCmaGameRealMsgCtrWithRej
    rw [prob_bind]
    have hinner : ∀ skSeed : Bytes,
        prob (.bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
              [] [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        expect (sampleRejTraces p maxCtr q) fun Rs =>
        expect (unifValidDigests p q) fun Ds =>
          prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) := fun skSeed => by
      rw [prob_bind]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      rw [prob_bind]
      have heq := runAdvRealMsgCtr_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax
        (A (seed ++ pkRootY p Y_pub)) q (Nat.le_refl q) [] [] rejWots [] []
        (fun st => prob (.bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
          fun vr => .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true))
        (fun kv hkv => Or.inl hkv)
      rw [heq]
      refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
      unfold traceInner
      exact (prob_bind ..).symm
    rw [expect_congr unifSecret hinner]
    -- Pull `Rs` and `Ds` outside `skSeed` and `Y_sec`
    have hs1 : ∀ skSeed : Bytes,
        (expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
         expect (sampleRejTraces p maxCtr q) fun Rs =>
         expect (unifValidDigests p q) fun Ds =>
           prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) =
        (expect (sampleRejTraces p maxCtr q) fun Rs =>
         expect (unifValidDigests p q) fun Ds =>
         expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
           prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) := fun skSeed => by
      rw [expect_swap]
      refine expect_congr (sampleRejTraces p maxCtr q) fun Rs => expect_swap ..
    rw [expect_congr unifSecret hs1, expect_swap]
    refine expect_congr (sampleRejTraces p maxCtr q) fun Rs => expect_swap ..
  rw [hstep1]
  -- Step 2: bound for every fixed `(Rs, Ds)` in support
  have hinner_RsDs : ∀ Rs Ds,
      (∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false) →
      (∀ d ∈ Ds, zeroOK p d.toList = true) →
      expect unifSecret (fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
    intro Rs Ds hRs hDs_zero
    let expList := (secDomainAdrs p).filter (isExposedSec p Y_pub Ds)
    let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
    have hsplit : expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) =
        expect (sampleMap expList) (fun Y_exp =>
          expect unifSecret fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (traceInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true)) := by
      have h1 : expect unifSecret (fun skSeed =>
            expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
              prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) =
          expect unifSecret (fun skSeed =>
            expect (sampleMap expList) fun Y_exp =>
            expect (sampleMap hidList) fun Y_hid =>
              prob (traceInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true)) :=
        expect_congr unifSecret fun skSeed =>
          sampleMap_split (isExposedSec p Y_pub Ds) (secDomainAdrs p) _
      rw [h1, expect_swap]
    rw [hsplit]
    rw [← expect_const (sampleMap expList)
      (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
       ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))))]
    refine expect_le (sampleMap expList) fun Y_exp => ?_
    have hpt_le : ∀ skSeed Y_hid,
        prob (traceInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true) ≤
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) := by
      intro skSeed Y_hid
      let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
      have hc := runAdvTraceMsgCtr_coupled (skSeed := skSeed) (Y_exp := Y_exp) (Y_hid := Y_hid)
        hv hseed hpub maxCtr (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots Rs Ds [] []
        (fun _ h => h) (fun kv hkv => validRejWots_not_hidden hv hseed hpub hrej hkv) (by simp)
      have hinv := idealCtrInner_inv hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs
      have hmono : prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) ≤
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (fun o => EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o ∨
              EvCtrTargetCol p Y_pub Y_sec o ∨ EvCtrForsHit p Ds o) := by
        rw [prob_and_of_prob_one hinv]
        refine prob_mono _ fun o ⟨hoi, hdisj⟩ => ?_
        rcases hdisj with ⟨hok, hfresh⟩ | hR | hSec
        · by_cases hbR : EvCtrBadR o
          · exact Or.inl hbR
          · by_cases hbSec : EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o
            · exact Or.inr (Or.inl hbSec)
            · rcases idealCtr_win_implies_col_or_fors hv hseed hpub hrej hDs_zero hoi hok hfresh hbR hbSec with hcol | hfors
              · exact Or.inr (Or.inr (Or.inl hcol))
              · exact Or.inr (Or.inr (Or.inr hfors))
        · exact Or.inl hR
        · exact Or.inr (Or.inl hSec)
      exact le_trans hc (le_trans hmono (prob_or4_le _ _ _ _ _))
    have hsum_le : expect unifSecret (fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (traceInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true)) ≤
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) +
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) := by
      calc expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (traceInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true))
          ≤ expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
                (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
                (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds)) :=
            expect_le unifSecret fun skSeed => expect_le (sampleMap hidList) fun Y_hid => hpt_le skSeed Y_hid
        _ = _ := by simp only [expect_add, expect_const]
    have hB1 := prob_idealCtr_badR_le (p := p) seed Y_pub Y_exp wctr rejWots A Rs Ds
    have hB2 := expect_idealCtr_badSec_le hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs
    have hB3 : expect unifSecret (fun _ => expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) ≤
        ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
      rw [← expect_const unifSecret (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      refine expect_le unifSecret fun _ => ?_
      rw [← expect_const (sampleMap hidList) (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      exact expect_le (sampleMap hidList) fun Y_hid => prob_idealCtr_targetCol_le hv seed Y_pub Y_exp Y_hid wctr rejWots A Rs Ds
    have hB4 := prob_idealCtr_forsHit_le hv seed Y_pub Y_exp wctr rejWots A Rs Ds
    refine le_trans hsum_le (le_trans (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4) ?_)
    rw [add_ofFrac_same, add_ofFrac_same]
    have hnum : Q + (Q + p.hashCalls) + (Q + p.hashCalls) = 3 * Q + 2 * p.hashCalls := by omega
    rw [hnum]; exact le_refl _
  -- Outer expectations over `Rs ← sampleRejTraces p maxCtr q` and `Ds ← unifValidDigests p q`
  have houter :
      (expect (sampleRejTraces p maxCtr q) fun Rs =>
       expect (unifValidDigests p q) fun Ds =>
       expect unifSecret fun skSeed =>
       expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
         prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) ≤
      expect (sampleRejTraces p maxCtr q) fun _ =>
      expect (unifValidDigests p q) fun Ds =>
        ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
    rw [expect_sampleRejTraces_support hv maxCtr q _
      (fun Rs => if ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
          ∀ v ∈ rTr.1, zeroOK p v.toList = false then
        expect (unifValidDigests p q) fun Ds => expect unifSecret fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) else 0)
      (fun Rs _ hRs => (ite_eq_left hRs).symm)]
    refine expect_le (sampleRejTraces p maxCtr q) fun Rs => ?_
    by_cases hRs : ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false
    · rw [ite_eq_left hRs]
      rw [expect_unifValidDigests_support hv q _
        (fun Ds => if ∀ d ∈ Ds, zeroOK p d.toList = true then
          expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (traceInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) else 0)
        (fun Ds _ hz => (ite_eq_left hz).symm)]
      refine expect_le (unifValidDigests p q) fun Ds => ?_
      by_cases hz : ∀ d ∈ Ds, zeroOK p d.toList = true
      · rw [ite_eq_left hz]; exact hinner_RsDs Rs Ds hRs hz
      · rw [ite_eq_right hz]; exact zero_le _
    · rw [ite_eq_right hRs]; exact zero_le _
  refine le_trans houter ?_
  rw [expect_const, expect_add, expect_const, expect_mul_left, expect_unifValidDigests_fixedProb hv q]
  exact le_refl _

/-- **SUF-CMA security with real message-digest counter search**: for every valid `p`, 16-byte
`PK.seed`, valid public table `(Y_pub, wctr)`, counter budget `maxCtr ≤ 2^32`, and adaptive
adversary `A`, the real message-digest counter-search game satisfies the exact same bound
`(3·Q + 2·p.hashCalls) / 2^128 + (Q + 1)·epsBin q p.h p.a p.k p.z`. -/
theorem rom_suf_cma_security_real_msg_ctr {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRealMsgCtr p seed Y_pub wctr maxCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  rom_suf_cma_security_real_msg_ctr_with_rej hv hseed hpub (validRejWots_nil p Y_pub wctr) hmax Q q A

/-! ## Section 6: Uniform public table + real WOTS+C counter search (`sufCmaGameUniformPub`) -/

/-- All public domain addresses except `.wotsDigest j g`: `.params`, `.wotsPk`, `.tree`, `.forsTree`. -/
def pubNonWotsDigAdrs (p : Params) : List Adrs :=
  .params :: (wotsPkAdrs p ++ treeDomAdrs p ++ forsTreeDomAdrs p)

/-- Enumeration of all in-domain `(j, g)` WOTS key pairs. -/
def wotsKeyPairs (p : Params) : List (Nat × Nat) :=
  (List.range p.d).flatMap fun j =>
  (List.range (2 ^ (p.h - (p.heights.take j).sum))).map fun g => (j, g)

/-- Real bounded WOTS+C counter search for one WOTS key `(j, g)` against unconditioned
`unifDigestVec`: records every rejected `(wotsDigestInput seed' j g P (be c 4), v)` in `rej`,
and returns `some (be c* 4, v*, rej')` at the first accepted digest. -/
def searchWotsCtr (p : Params) (seed' : Bytes) (j g : Nat) (P : Bytes) :
    Nat → Nat → List (Bytes × Vector UInt8 32) →
    Dist (Option (Bytes × Vector UInt8 32 × List (Bytes × Vector UInt8 32)))
  | _, 0, _ => .pure none
  | c, rem + 1, rej =>
    .bind unifDigestVec fun v =>
      let ctr := be c 4
      if (digits p v.toList).isSome then
        .pure (some (ctr, v, rej))
      else
        searchWotsCtr p seed' j g P (c + 1) rem ((wotsDigestInput seed' j g P ctr, v) :: rej)

/-- Run the real WOTS+C counter search across a list of WOTS keys `ks`. -/
def sampleWotsKeys (p : Params) (maxWotsCtr : Nat) (Y_base : Adrs → Vector UInt8 32) :
    List (Nat × Nat) →
    (Adrs → Vector UInt8 32) → (Nat → Nat → Bytes → Bytes) → List (Bytes × Vector UInt8 32) →
    Dist (Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)))
  | [], Y_cur, wctr_cur, rej => .pure (some (Y_cur, wctr_cur, rej))
  | (j, g) :: ks, Y_cur, wctr_cur, rej =>
    let P := honestPY p Y_base j g
    .bind (searchWotsCtr p (boundSeedY Y_base) j g P 0 maxWotsCtr rej) fun
      | none => .pure none
      | some (ctr, v, rej') =>
        let Y_next := fun a => if a = .wotsDigest j g then v else Y_cur a
        let wctr_next := fun j' g' P' => if j' = j && g' = g then ctr else wctr_cur j' g' P'
        sampleWotsKeys p maxWotsCtr Y_base ks Y_next wctr_next rej'

/-- Uniformly sample the entire public table and run real WOTS+C counter searches for all keys. -/
def samplePubWithWotsCtr (p : Params) (maxWotsCtr : Nat) :
    Dist (Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32))) :=
  .bind (sampleMap (pubNonWotsDigAdrs p)) fun Y_base =>
    sampleWotsKeys p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) []

/-- SUF-CMA game with a uniformly sampled public table, real WOTS+C counter searches, and real
message-digest counter searches. It returns `false` (the adversary loses) if any WOTS+C counter search
exhausts `maxWotsCtr` attempts; the signer refuses when a message-counter search exhausts `maxMsgCtr`. -/
def sufCmaGameUniformPub (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) : Dist Bool :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure false
    | some (Y_pub, wctr, rejWots) =>
      sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A

private theorem honestPY_eq_of_agree_nonWotsDig {p : Params} {Y1 Y2 : Adrs → Vector UInt8 32}
    (hagree : ∀ a, (∀ j g, a ≠ .wotsDigest j g) → Y1 a = Y2 a) :
    boundSeedY Y1 = boundSeedY Y2 ∧ ∀ j g, honestPY p Y1 j g = honestPY p Y2 j g := by
  have htree : ∀ (adrs : Nat → Nat → Adrs) (leaf1 leaf2 : Nat → Bytes),
      (∀ lv m j g, adrs lv m ≠ .wotsDigest j g) →
      (∀ m, leaf1 m = leaf2 m) →
      ∀ (rs : List Nat) (m : Nat), treeNodeY Y1 adrs leaf1 rs m = treeNodeY Y2 adrs leaf2 rs m := by
    intro adrs leaf1 leaf2 hne hleaf rs m
    cases rs with
    | nil => exact hleaf m
    | cons _ _ =>
      simp only [treeNodeY, truncY]
      rw [hagree _ (hne _ _)]
  refine ⟨by simp only [boundSeedY, truncY]; rw [hagree .params (fun _ _ h => by cases h)], ?_⟩
  intro j g
  cases j with
  | zero =>
    simp only [honestPY, forsMsgY]
    apply congrArg List.flatten
    refine List.map_congr_left fun i _ => ?_
    simp only [forsTopY]
    have hfl : ∀ m, forsLeafY Y1 g m = forsLeafY Y2 g m := fun m => by
      simp only [forsLeafY, truncY]; rw [hagree _ (fun _ _ h => by cases h)]
    rw [htree (forsAdrs g) _ _ (fun _ _ _ _ h => by cases h) hfl,
      htree (forsAdrs g) _ _ (fun _ _ _ _ h => by cases h) hfl]
  | succ j =>
    simp only [honestPY, treeTopY]
    have hwl : ∀ m, wotsLeafY Y1 j g (p.heights.getD j 0) m = wotsLeafY Y2 j g (p.heights.getD j 0) m := fun m => by
      simp only [wotsLeafY, truncY]; rw [hagree _ (fun _ _ h => by cases h)]
    rw [htree (treeAdrs j g) _ _ (fun _ _ _ _ h => by cases h) hwl,
      htree (treeAdrs j g) _ _ (fun _ _ _ _ h => by cases h) hwl]

private theorem wotsKeyPairs_nodup (p : Params) : (wotsKeyPairs p).Nodup := by
  unfold wotsKeyPairs
  have key : ∀ (js : List Nat), js.Nodup →
      (js.flatMap fun j => (List.range (2 ^ (p.h - (p.heights.take j).sum))).map fun g => (j, g)).Nodup := by
    intro js
    induction js with
    | nil => intro _; exact List.nodup_nil
    | cons j js ih =>
      intro hnd
      simp only [List.nodup_cons, List.flatMap_cons, List.nodup_append] at hnd ⊢
      refine ⟨?_, ih hnd.2, ?_⟩
      · have hm : ∀ (gs : List Nat), gs.Nodup → (gs.map fun g => (j, g)).Nodup := by
          intro gs; induction gs with
          | nil => intro _; exact List.nodup_nil
          | cons g gs ihg =>
            intro hg; simp only [List.nodup_cons, List.map_cons, List.mem_map] at hg ⊢
            exact ⟨fun ⟨g', hg', heq⟩ => hg.1 ((Prod.mk.inj heq).2 ▸ hg'), ihg hg.2⟩
        exact hm _ List.nodup_range
      · intro x hx1 y hx2 heq
        simp only [List.mem_map] at hx1
        simp only [List.mem_flatMap, List.mem_map] at hx2
        obtain ⟨g, -, rfl⟩ := hx1
        obtain ⟨j', hj', g', -, rfl⟩ := hx2
        exact hnd.1 ((Prod.mk.inj heq).1 ▸ hj')
  exact key (List.range p.d) List.nodup_range

private theorem mem_wotsKeyPairs (p : Params) (j g : Nat) :
    (j, g) ∈ wotsKeyPairs p ↔ j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) := by
  simp only [wotsKeyPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j', hj', g', hg', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hj', hg'⟩
  · rintro ⟨hj, hg⟩
    exact ⟨j, hj, g, hg, rfl⟩

private theorem searchWotsCtr_support {p : Params} (hv : p.Valid) {seed' P : Bytes}
    {j g : Nat} (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) :
    ∀ (rem c : Nat) (rej : List (Bytes × Vector UInt8 32)),
      c + rem ≤ 2 ^ 32 →
      (rej.map Prod.fst).Nodup →
      (∀ kv ∈ rej, ∀ c', c ≤ c' → c' < c + rem → kv.1 ≠ wotsDigestInput seed' j g P (be c' 4)) →
      ∀ (f gfn : Option (Bytes × Vector UInt8 32 × List (Bytes × Vector UInt8 32)) → NNQ),
        (f none = gfn none) →
        (∀ ctr v rej',
          (∃ cStar, c ≤ cStar ∧ cStar < c + rem ∧ ctr = be cStar 4) →
          (digits p v.toList).isSome = true →
          (rej'.map Prod.fst).Nodup →
          (∀ kv ∈ rej', kv ∈ rej ∨
            (∃ c0, c ≤ c0 ∧ c0 < c + rem ∧ be c0 4 ≠ ctr ∧
              kv.1 = wotsDigestInput seed' j g P (be c0 4) ∧ digits p kv.2.toList = none)) →
          f (some (ctr, v, rej')) = gfn (some (ctr, v, rej'))) →
        expect (searchWotsCtr p seed' j g P c rem rej) f =
        expect (searchWotsCtr p seed' j g P c rem rej) gfn
  | 0, _, _, _, _, _, _, _, hnone, _ => hnone
  | rem + 1, c, rej, hbound, hnd, hfresh, f, gfn, hnone, hsome => by
    rw [searchWotsCtr, expect_bind, expect_bind]
    refine expect_congr unifDigestVec fun v => ?_
    cases hdig : digits p v.toList with
    | some cs =>
      simp only [Option.isSome_some, ↓reduceIte, expect_pure]
      exact hsome (be c 4) v rej ⟨c, Nat.le_refl c, by omega, rfl⟩ (by simp [hdig]) hnd (fun kv hkv => Or.inl hkv)
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hnot_in : wotsDigestInput seed' j g P (be c 4) ∉ rej.map Prod.fst := by
        rw [List.mem_map]
        rintro ⟨kv, hkv, heq⟩
        exact hfresh kv hkv c (Nat.le_refl c) (by omega) heq
      have hnd' : (((wotsDigestInput seed' j g P (be c 4), v) :: rej).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons]; exact ⟨hnot_in, hnd⟩
      have hfresh' : ∀ kv ∈ (wotsDigestInput seed' j g P (be c 4), v) :: rej,
          ∀ c', c + 1 ≤ c' → c' < (c + 1) + rem → kv.1 ≠ wotsDigestInput seed' j g P (be c' 4) := by
        intro kv hkv c' hc1 hc2 heq
        rcases List.mem_cons.mp hkv with rfl | hrest
        · have hvalid := (Params.valid_iff p).mpr hv
          have hd : (Adrs.wotsDigest j g).InDomain p := ⟨hj, hg⟩
          have hinj := wotsDigestInput_inj hvalid hd hd (be_length c 4) (be_length c' 4) heq
          have := be4_inj (by omega) (by omega) hinj.2.2.2
          omega
        · exact hfresh kv hrest c' (by omega) (by omega) heq
      refine searchWotsCtr_support hv hj hg rem (c + 1) _ (by omega) hnd' hfresh' f gfn hnone ?_
      intro ctr v' rej' ⟨cStar, hc1, hc2, hctr⟩ hok hndF hmemF
      refine hsome ctr v' rej' ⟨cStar, by omega, by omega, hctr⟩ hok hndF ?_
      intro kv hkv
      rcases hmemF kv hkv with h1 | ⟨c0, hc0a, hc0b, hne0, hu0, hd0⟩
      · rcases List.mem_cons.mp h1 with rfl | hrest
        · right
          refine ⟨c, Nat.le_refl c, by omega, ?_, rfl, hdig⟩
          intro heq
          rw [hctr] at heq
          have := be4_inj (by omega) (by omega) heq
          omega
        · exact Or.inl hrest
      · exact Or.inr ⟨c0, by omega, by omega, hne0, hu0, hd0⟩

private theorem sampleWotsKeys_support {p : Params} (hv : p.Valid) {maxWotsCtr : Nat}
    (hmax : maxWotsCtr ≤ 2 ^ 32) (Y_base : Adrs → Vector UInt8 32) :
    ∀ (ks : List (Nat × Nat))
      (Y_cur : Adrs → Vector UInt8 32) (wctr_cur : Nat → Nat → Bytes → Bytes)
      (rej : List (Bytes × Vector UInt8 32)),
      ks.Nodup →
      (∀ k ∈ ks, k.1 < p.d ∧ k.2 < 2 ^ (p.h - (p.heights.take k.1).sum)) →
      (∀ a, (∀ j g, a ≠ .wotsDigest j g) → Y_cur a = Y_base a) →
      (∀ j g, j < p.d → g < 2 ^ (p.h - (p.heights.take j).sum) → (j, g) ∉ ks →
        (wctr_cur j g (honestPY p Y_base j g)).length = 4 ∧ (digits p (Y_cur (.wotsDigest j g)).toList).isSome = true) →
      (rej.map Prod.fst).Nodup →
      (∀ kv ∈ rej,
        (∃ j g c, j < p.d ∧ g < 2 ^ (p.h - (p.heights.take j).sum) ∧ (j, g) ∉ ks ∧
          c.length = 4 ∧ c ≠ wctr_cur j g (honestPY p Y_base j g) ∧
          kv.1 = wotsDigestInput (boundSeedY Y_base) j g (honestPY p Y_base j g) c) ∧
        digits p kv.2.toList = none) →
      ∀ (f gfn : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → NNQ),
        f none = gfn none →
        (∀ Y_pub wctr rejWots, ValidPubTable p Y_pub wctr → ValidRejWots p Y_pub wctr rejWots →
          f (some (Y_pub, wctr, rejWots)) = gfn (some (Y_pub, wctr, rejWots))) →
        expect (sampleWotsKeys p maxWotsCtr Y_base ks Y_cur wctr_cur rej) f =
        expect (sampleWotsKeys p maxWotsCtr Y_base ks Y_cur wctr_cur rej) gfn
  | [], Y_cur, wctr_cur, rej, _, _, hagree, hdone, hndR, hrejR, f, gfn, _, hsome => by
    simp only [sampleWotsKeys, expect_pure]
    obtain ⟨hbs_eq, hP_eq⟩ := honestPY_eq_of_agree_nonWotsDig (p := p) hagree
    have hpub : ValidPubTable p Y_cur wctr_cur := fun j hj g hg => by
      rw [hP_eq j g]
      exact hdone j g hj hg (by simp)
    have hrej : ValidRejWots p Y_cur wctr_cur rej := by
      refine ⟨hndR, fun kv hkv => ?_⟩
      obtain ⟨⟨j, g, c, hj, hg, -, hc, hne, hu⟩, hdn⟩ := hrejR kv hkv
      exact ⟨⟨j, g, c, hj, hg, hc, by rw [hP_eq j g]; exact hne, by rw [hbs_eq, hP_eq j g]; exact hu⟩, hdn⟩
    exact hsome Y_cur wctr_cur rej hpub hrej
  | (j, g) :: ks, Y_cur, wctr_cur, rej, hndK, hdomK, hagree, hdone, hndR, hrejR, f, gfn, hnone, hsome => by
    simp only [List.nodup_cons] at hndK
    obtain ⟨hj, hg⟩ := hdomK (j, g) (List.mem_cons_self ..)
    rw [sampleWotsKeys, expect_bind, expect_bind]
    have hfresh : ∀ kv ∈ rej, ∀ c', 0 ≤ c' → c' < 0 + maxWotsCtr →
        kv.1 ≠ wotsDigestInput (boundSeedY Y_base) j g (honestPY p Y_base j g) (be c' 4) := by
      intro kv hkv c' _ _ heq
      obtain ⟨⟨j', g', c', hj', hg', hnotK, hc', -, hu'⟩, -⟩ := hrejR kv hkv
      rw [hu'] at heq
      have hvalid := (Params.valid_iff p).mpr hv
      have hinj := wotsDigestInput_inj hvalid (p := p) ⟨hj', hg'⟩ ⟨hj, hg⟩ hc' (be_length _ 4) heq
      obtain ⟨rfl, rfl, -, -⟩ := hinj
      exact hnotK (List.mem_cons_self ..)
    refine searchWotsCtr_support hv hj hg maxWotsCtr 0 rej (by omega) hndR hfresh _ _ hnone ?_
    intro ctr v rej' ⟨cStar, _, _, hctr⟩ hok hndR' hmemR'
    have hctr_len : ctr.length = 4 := by rw [hctr]; exact be_length cStar 4
    let Y_next := fun a => if a = .wotsDigest j g then v else Y_cur a
    let wctr_next := fun j' g' P' => if j' = j && g' = g then ctr else wctr_cur j' g' P'
    refine sampleWotsKeys_support hv hmax Y_base ks Y_next wctr_next rej' hndK.2
      (fun k hk => hdomK k (List.mem_cons_of_mem _ hk))
      (fun a hne => by simp only [Y_next, ite_eq_right (hne j g)]; exact hagree a hne)
      (fun j' g' hj' hg' hnotK => by
        by_cases heq : j' = j ∧ g' = g
        · obtain ⟨rfl, rfl⟩ := heq
          simp [wctr_next, Y_next, hctr_len, hok]
        · have hne_adrs : Adrs.wotsDigest j' g' ≠ Adrs.wotsDigest j g := fun h => by
            cases h; exact heq ⟨rfl, rfl⟩
          have hnotK' : (j', g') ∉ (j, g) :: ks := by
            simp only [List.mem_cons, Prod.mk.injEq, not_or]; exact ⟨heq, hnotK⟩
          simpa [wctr_next, Y_next, heq, hne_adrs] using hdone j' g' hj' hg' hnotK')
      hndR'
      (fun kv hkv => by
        rcases hmemR' kv hkv with h1 | ⟨c0, _, _, hne0, hu0, hdn0⟩
        · obtain ⟨⟨j', g', c', hj', hg', hnotK, hc', hne', hu'⟩, hdn'⟩ := hrejR kv h1
          have hne_jg : ¬ (j' = j ∧ g' = g) := fun ⟨rfl, rfl⟩ => hnotK (List.mem_cons_self ..)
          have hnotK_tail : (j', g') ∉ ks := fun hm => hnotK (List.mem_cons_of_mem _ hm)
          exact ⟨⟨j', g', c', hj', hg', hnotK_tail, hc', by simpa [wctr_next, hne_jg] using hne', hu'⟩, hdn'⟩
        · exact ⟨⟨j, g, be c0 4, hj, hg, hndK.1, be_length c0 4, by simpa [wctr_next] using hne0, hu0⟩, hdn0⟩)
      f gfn hnone hsome

/-- With probability `1`, any successful outcome of `samplePubWithWotsCtr` satisfies both
`ValidPubTable` and `ValidRejWots`. -/
theorem prob_samplePubWithWotsCtr_valid {p : Params} (hv : p.Valid) {maxWotsCtr : Nat}
    (hmax : maxWotsCtr ≤ 2 ^ 32) :
    prob (samplePubWithWotsCtr p maxWotsCtr)
      (fun
        | none => True
        | some (Y_pub, wctr, rejWots) =>
          ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots) = 1 := by
  unfold samplePubWithWotsCtr
  rw [prob_bind, ← expect_const (sampleMap (pubNonWotsDigAdrs p)) 1]
  refine expect_congr (sampleMap (pubNonWotsDigAdrs p)) fun Y_base => ?_
  have hsup := sampleWotsKeys_support hv hmax Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) []
    (wotsKeyPairs_nodup p)
    (fun k hk => (mem_wotsKeyPairs p k.1 k.2).mp hk)
    (fun _ _ => rfl)
    (fun j g hj hg hnot => absurd ((mem_wotsKeyPairs p j g).mpr ⟨hj, hg⟩) hnot)
    List.nodup_nil (by simp)
    (fun opt => @ite NNQ
      (match opt with
       | none => True
       | some (Y_pub, wctr, rejWots) =>
         ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots)
      (Classical.propDecidable _) 1 0)
    (fun _ => 1)
    (ite_eq_left trivial)
    (fun Y_pub wctr rejWots hpub hrej => ite_eq_left ⟨hpub, hrej⟩)
  exact hsup.trans (expect_const _ 1)

/-- **SUF-CMA bound with a uniformly sampled public table, real WOTS+C counter searches, and
real message-digest counter searches**: the same bound
`(3·Q + 2·p.hashCalls) / 2^128 + (Q + 1)·epsBin q p.h p.a p.k p.z` with no `ValidPubTable`
hypothesis and no pre-conditioned digests. The game counts a failed WOTS+C search as a loss, so this
bounds winning with no failed search; it holds for every `maxWotsCtr, maxMsgCtr ≤ 2^32`. -/
theorem rom_suf_cma_security_uniform_pub {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  let B := ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  change prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤ B
  unfold sufCmaGameUniformPub samplePubWithWotsCtr
  rw [prob_bind, expect_bind, ← expect_const (sampleMap (pubNonWotsDigAdrs p)) B]
  refine expect_le (sampleMap (pubNonWotsDigAdrs p)) fun Y_base => ?_
  have hsup := sampleWotsKeys_support hv hmaxW Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) []
    (wotsKeyPairs_nodup p)
    (fun k hk => (mem_wotsKeyPairs p k.1 k.2).mp hk)
    (fun _ _ => rfl)
    (fun j g hj hg hnot => absurd ((mem_wotsKeyPairs p j g).mpr ⟨hj, hg⟩) hnot)
    List.nodup_nil (by simp)
    (fun opt => prob (match opt with
      | none => .pure false
      | some (Y_pub, wctr, rejWots) => sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true))
    (fun opt => match opt with
      | none => 0
      | some (Y_pub, wctr, rejWots) =>
        @ite NNQ (ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots) (Classical.propDecidable _)
          (prob (sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A) (· = true)) 0)
    (by simp [prob_pure])
    (fun Y_pub wctr rejWots hpub hrej => (ite_eq_left ⟨hpub, hrej⟩).symm)
  rw [hsup, ← expect_const (sampleWotsKeys p maxWotsCtr Y_base (wotsKeyPairs p) Y_base (fun _ _ _ => be 0 4) []) B]
  refine expect_le _ fun opt => ?_
  cases opt with
  | none => exact zero_le B
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    dsimp only
    by_cases hok : ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots
    · rw [ite_eq_left hok]
      exact rom_suf_cma_security_real_msg_ctr_with_rej hv hseed hok.1 hok.2 hmaxM Q q A
    · rw [ite_eq_right hok]; exact zero_le B

/-- Touchard upper-bound form of `rom_suf_cma_security_uniform_pub`. -/
theorem rom_suf_cma_security_uniform_pub_touchard {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsTouchard q p.h p.a p.k p.z :=
  le_trans (rom_suf_cma_security_uniform_pub hv hseed hmaxW hmaxM Q q A)
    (add_le_add (le_refl _) (mul_le_mul_left _ (fors_binomial_le_touchard q p.h p.a p.k p.z)))

/-! ## Concrete parameter-set corollaries without `ValidPubTable` -/

private theorem uniform_pub_of_cap_130 {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr cap Q q : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32) (hq : q ≤ cap)
    (hcap : epsTouchard cap p.h p.a p.k p.z ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130))
    (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 8 * p.hashCalls + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have h1 := rom_suf_cma_security_uniform_pub_touchard hv hseed hmaxW hmaxM Q q A
  have h2 : epsTouchard q p.h p.a p.k p.z ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
    le_trans (epsTouchard_mono hq) hcap
  have h3 := add_le_add (le_refl (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128)))
    (mul_le_mul_left (ofNat (Q + 1)) h2)
  refine le_trans (le_trans h1 h3) ?_
  have hleft : ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (12 * Q + 8 * p.hashCalls) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [NNQ.eq_iff]; have hpow : 2 ^ 130 = 4 * 2 ^ 128 := by decide
    rw [hpow, ← Nat.mul_assoc]; congr 1; omega
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, eq_iff]; simp
  rw [hleft, hmul, add_ofFrac_same]
  have hnum : 12 * Q + 8 * p.hashCalls + (Q + 1) = 13 * Q + 8 * p.hashCalls + 1 := by omega
  rw [hnum]; exact le_refl _

/-- `B34_37C` (`q ≤ 2^34`, `hashCalls = 430`) against a uniformly sampled public table and real
counter searches (no `ValidPubTable` assumption): advantage `≤ (13·Q + 3441) / 2^130`. -/
theorem B34_37C_suf_cma_uniform_pub_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub B34_37C seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have hv : B34_37C.Valid := (Params.valid_iff B34_37C).mp (by decide)
  have h := uniform_pub_of_cap_130 hv hseed hmaxW hmaxM hq B34_37C_touchard_cap A
  have hc : B34_37C.hashCalls = 430 := by decide
  rw [hc] at h; exact h

/-- `B34_37C` (`q ≤ 2^34`, `hashCalls = 430`) against a uniformly sampled public table and real
counter searches: advantage `≤ (4·Q + 861) / 2^128`. -/
theorem B34_37C_suf_cma_uniform_pub {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub B34_37C seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 861) (2 ^ 128) (Nat.two_pow_pos 128) := by
  refine le_trans (B34_37C_suf_cma_uniform_pub_tight hseed hmaxW hmaxM hq A) ?_
  rw [NNQ.le_iff]
  have hpow : 2 ^ 130 = 4 * 2 ^ 128 := by decide
  rw [hpow]; omega

/-- `B32_37` (`q ≤ 2^32`, `hashCalls = 426`) against a uniformly sampled public table and real
counter searches (no `ValidPubTable` assumption): advantage `≤ (13·Q + 3409) / 2^130`. -/
theorem B32_37_suf_cma_uniform_pub_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub B32_37 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3409) (2 ^ 130) (Nat.two_pow_pos 130) := by
  have hv : B32_37.Valid := (Params.valid_iff B32_37).mp (by decide)
  have h := uniform_pub_of_cap_130 hv hseed hmaxW hmaxM hq B32_37_touchard_cap A
  have hc : B32_37.hashCalls = 426 := by decide
  rw [hc] at h; exact h

/-- `B32_37` (`q ≤ 2^32`, `hashCalls = 426`) against a uniformly sampled public table and real
counter searches: advantage `≤ (4·Q + 853) / 2^128`. -/
theorem B32_37_suf_cma_uniform_pub {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 32) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPub B32_37 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 853) (2 ^ 128) (Nat.two_pow_pos 128) := by
  refine le_trans (B32_37_suf_cma_uniform_pub_tight hseed hmaxW hmaxM hq A) ?_
  rw [NNQ.le_iff]
  have hpow : 2 ^ 130 = 4 * 2 ^ 128 := by decide
  rw [hpow]; omega

/-! ## Section 7: Message-counter failure coupling and combined win-or-failure bound -/

/-- Coupling between `runAdvTraceMsgCtr` (tracking `win ∨ cache.any isNone`) and `runAdvIdealMsgCtr`
when every pre-sampled trace in `remRs` succeeded (`rTr.2 = true`) and `cache` has no `none`. -/
private theorem runAdvTraceMsgCtr_coupled_or_fail {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)} (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ d ∈ remDs, d ∈ Ds) →
      (∀ rTr ∈ remRs, rTr.2 = true) →
      (∀ x ∈ cache, x.2.2.isNone = false) →
      (∀ kv ∈ signed, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      (∀ kv ∈ tbl, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      prob (.bind (runAdvTraceMsgCtr p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr maxCtr A
              entries cache signed remRs remDs tbl advQs) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
              st.cache.any (fun x => x.2.2.isNone)))
        (· = true) ≤
      prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds A
              entries cache usedSlots signed remRs remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure ⟨st, vr⟩)
        (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
          EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds o)
  | _, _, .output ctx msg sig, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs,
      _, _, hcache, hsigned_nh, htbl_nh => by
    simp only [runAdvTraceMsgCtr, runAdvIdealMsgCtr]
    have hnone_false : cache.any (fun x => x.2.2.isNone) = false := by
      rw [List.any_eq_false]; intro x hx; rw [hcache x hx]; decide
    change prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
        fun vr => .pure ((vr.ok && isFreshForgery entries ctx msg sig) || cache.any (fun x => x.2.2.isNone)))
        (· = true) ≤
      prob (.bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds signed) ctx msg sig tbl)
        fun vr => .pure (CtrIdealOutcome.mk ⟨ctx, msg, sig, entries, cache, usedSlots, remDs, signed, tbl, advQs, false⟩ vr)) _
    rw [hnone_false, prob_bind_pure, prob_bind_pure]
    have hL : prob (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
          (fun vr => ((vr.ok && isFreshForgery entries ctx msg sig) || false) = true) =
        prob (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr signed) ctx msg sig tbl)
          (fun vr => vr.ok = true ∧ isFreshForgery entries ctx msg sig = true) :=
      prob_congr _ fun vr => by simp
    rw [hL]
    refine le_trans (finishVerify_coupled hv hseed hpub signed ctx msg sig entries tbl hsigned_nh htbl_nh) ?_
    refine prob_mono _ fun vr h => ?_
    rcases h with hwin | ⟨u, hu, hhid⟩
    · exact Or.inl hwin
    · exact Or.inr (Or.inr ⟨u, List.mem_append_right _ hu, hhid⟩)
  | _, _, .hashQuery u k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs,
      hrem, hremRs, hcache, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    by_cases hhid : IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u
    · have hR1 : prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
              entries cache usedSlots signed remRs remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
          (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
            EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
        have hadv1 : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries cache usedSlots signed remRs remDs tbl advQs false) (fun st => u ∈ st.advQs) = 1 := by
          rw [runAdvIdealMsgCtr]
          split
          · exact runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u (k _) _ _ _ _ _ _ _ _ _ (List.mem_cons_self ..)
          · rw [prob_bind, ← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvIdealMsgCtr_advQs_mono p seed Y_pub Y_exp wctr Ds u (k v) _ _ _ _ _ _ _ _ _ (List.mem_cons_self ..)
        have hge : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries cache usedSlots signed remRs remDs tbl advQs false) (fun st => u ∈ st.advQs) ≤
            prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
                entries cache usedSlots signed remRs remDs tbl advQs false) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) := by
          rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hm : u ∈ st.advQs
          · rw [ite_eq_left hm]
            have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
              (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
              rw [prob_bind_pure]; unfold prob
              calc expect _ _ = expect _ (fun _ => 1) := expect_congr _ fun vr =>
                    ite_eq_left (Or.inr (Or.inr ⟨u, List.mem_append_left _ hm, hhid⟩))
                _ = 1 := expect_const _ 1
            unfold prob at hfin1; rw [hfin1]; exact le_refl 1
          · rw [ite_eq_right hm]; exact zero_le _
        rw [hadv1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      rw [hR1]; exact prob_le_one _ _
    · have hdet_eq : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u =
          totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u := by
        unfold totalLookup; dsimp only [Y_sec]; rw [detReal_eq_detIdeal hv hseed hpub signed hhid]
      rw [runAdvTraceMsgCtr, runAdvIdealMsgCtr, hdet_eq]
      cases totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
      | some v =>
        exact runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr (k v) entries cache usedSlots signed remRs remDs tbl (u :: advQs)
          hrem hremRs hcache hsigned_nh htbl_nh
      | none =>
        rw [prob_bind, prob_bind]
        refine expect_le unifDigestVec fun v => ?_
        exact runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr (k v) entries cache usedSlots signed remRs remDs
          ((u, v) :: tbl) (u :: advQs) hrem hremRs hcache hsigned_nh (fun kv hkv => by
            rcases List.mem_cons.mp hkv with rfl | hrest
            · exact hhid
            · exact htbl_nh kv hrest)
  | _, _, .signQuery ctx msg k, entries, cache, usedSlots, signed, remRs, remDs, tbl, advQs,
      hrem, hremRs, hcache, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    unfold runAdvTraceMsgCtr runAdvIdealMsgCtr
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases lookupCache cache ctx msg with
      | some res =>
        dsimp only
        exact runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr (k res) entries cache usedSlots signed remRs remDs tbl advQs
          hrem hremRs hcache hsigned_nh htbl_nh
      | none =>
        dsimp only
        cases remRs with
        | nil =>
          exact runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr (k none) entries cache usedSlots signed [] remDs tbl advQs
            hrem hremRs hcache hsigned_nh htbl_nh
        | cons rTr restRs =>
          cases remDs with
          | nil =>
            exact runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr (k none) entries cache usedSlots signed (rTr :: restRs) [] tbl advQs
              hrem hremRs hcache hsigned_nh htbl_nh
          | cons d restDs =>
            have hr2 : rTr.2 = true := hremRs rTr (List.mem_cons_self ..)
            rw [prob_bind, expect_bind, prob_bind, expect_bind]
            refine expect_le unifSecret fun r => ?_
            rw [← prob_bind, ← prob_bind]
            cases hhit : hasMsgHitInTbl (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r tbl with
            | true =>
              simp only [↓reduceIte]
              have hR1 : prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                    entries cache usedSlots signed restRs restDs tbl advQs true) fun st =>
                  .bind (finishVerify p seed (pkRootY p Y_pub)
                    (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                    st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                  (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                    EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
                have hbr1 := runAdvIdealMsgCtr_badR_true p seed Y_pub Y_exp wctr Ds (k none)
                  entries cache usedSlots signed restRs restDs tbl advQs
                have hge : prob (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                    entries cache usedSlots signed restRs restDs tbl advQs true) (fun st => st.badR = true) ≤
                    prob (.bind (runAdvIdealMsgCtr p seed Y_pub Y_exp wctr Ds (k none)
                        entries cache usedSlots signed restRs restDs tbl advQs true) fun st =>
                      .bind (finishVerify p seed (pkRootY p Y_pub)
                        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                        st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                    (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                      EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) := by
                  rw [prob_bind]; unfold prob
                  refine expect_le _ fun st => ?_
                  by_cases hb : st.badR = true
                  · rw [ite_eq_left hb]
                    have h1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                        st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                      (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                        EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
                      rw [prob_bind_pure]; unfold prob
                      calc expect _ _ = expect _ (fun _ => 1) := expect_congr _ fun vr =>
                            ite_eq_left (Or.inr (Or.inl hb))
                        _ = 1 := expect_const _ 1
                    unfold prob at h1; rw [h1]; exact le_refl 1
                  · rw [ite_eq_right hb]; exact zero_le _
                rw [hbr1] at hge
                exact nnq_le_antisymm (prob_le_one _ _) hge
              rw [hR1]; exact prob_le_one _ _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hr2]
              have hsigned_nh' : ∀ kv ∈ addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 (some d) signed,
                  ¬ IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds kv.1 := by
                intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨_, _, _, hu⟩ | ⟨_, _, rfl⟩
                · exact hsigned_nh kv hs
                · rintro ⟨a, hdom, -, ha⟩; exact msgInput_ne_honestInputY hseed hdom (hu.symm.trans ha)
                · rintro ⟨a, hdom, -, ha⟩; exact msgInput_ne_honestInputY hseed hdom ha
              have hd_mem : d ∈ Ds := hrem d (List.mem_cons_self ..)
              have hsign_eq := signY_depends_on_exp (Y_exp := Y_exp) (Y_hid := Y_hid) hv hpub hd_mem r (be rTr.1.length 4)
              rw [hsign_eq]
              refine runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr
                (k (some (signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList)))
                (⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList, d⟩ :: entries)
                ((ctx, msg, some (signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList)) :: cache)
                ((some ⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList, d⟩, d) :: usedSlots)
                _ restRs restDs tbl advQs
                (fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd'))
                (fun r' hr' => hremRs r' (List.mem_cons_of_mem _ hr'))
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hrest
                  · rfl
                  · exact hcache x hrest)
                hsigned_nh' htbl_nh
    · simp only [hctx, ↓reduceIte]
      exact runAdvTraceMsgCtr_coupled_or_fail hv hseed hpub maxCtr (k none) entries cache usedSlots signed remRs remDs tbl advQs
        hrem hremRs hcache hsigned_nh htbl_nh

/-- **Win-or-message-search-failure bound for `sufCmaGameRealMsgCtrWithRej`**: counting any failed
message-counter search (`st.cache.any (·.2.2.isNone) = true`) alongside an adversary win adds only
`Pr[∃ rTr ∈ sampleRejTraces p maxCtr q, rTr.2 = false]`, with zero extra `Q / 2^128` loss. -/
theorem rom_suf_cma_security_real_msg_ctr_with_rej_or_fail {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} (hpub : ValidPubTable p Y_pub wctr)
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
            [] [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
            st.cache.any (fun x => x.2.2.isNone))) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z +
      prob (sampleRejTraces p maxCtr q) (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false) := by
  let traceOrFail : Bytes → (Adrs → Vector UInt8 32) →
      List (List (Vector UInt8 32) × Bool) → List (Vector UInt8 32) → Dist Bool :=
    fun skSeed Y_sec Rs Ds =>
    .bind (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
        [] [] rejWots Rs Ds [] []) fun st =>
    .bind (finishVerify p seed (pkRootY p Y_pub)
        (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
    .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
      st.cache.any (fun x => x.2.2.isNone))
  have hstep1 : prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
            [] [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
            st.cache.any (fun x => x.2.2.isNone))) (· = true) =
      expect (sampleRejTraces p maxCtr q) fun Rs =>
      expect (unifValidDigests p q) fun Ds =>
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        prob (traceOrFail skSeed Y_sec Rs Ds) (· = true) := by
    rw [prob_bind]
    have hinner : ∀ skSeed : Bytes,
        prob (.bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
              [] [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
            st.cache.any (fun x => x.2.2.isNone))) (· = true) =
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        expect (sampleRejTraces p maxCtr q) fun Rs =>
        expect (unifValidDigests p q) fun Ds =>
          prob (traceOrFail skSeed Y_sec Rs Ds) (· = true) := fun skSeed => by
      rw [prob_bind]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      rw [prob_bind]
      have heq := runAdvRealMsgCtr_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax
        (A (seed ++ pkRootY p Y_pub)) q (Nat.le_refl q) [] [] rejWots [] []
        (fun st => prob (.bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
          fun vr => .pure ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) ||
            st.cache.any (fun x => x.2.2.isNone))) (· = true))
        (fun kv hkv => Or.inl hkv)
      rw [heq]
      refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
      exact (prob_bind ..).symm
    rw [expect_congr unifSecret hinner]
    have hs1 : ∀ skSeed : Bytes,
        (expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
         expect (sampleRejTraces p maxCtr q) fun Rs =>
         expect (unifValidDigests p q) fun Ds =>
           prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) =
        (expect (sampleRejTraces p maxCtr q) fun Rs =>
         expect (unifValidDigests p q) fun Ds =>
         expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
           prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) := fun skSeed => by
      rw [expect_swap]
      refine expect_congr (sampleRejTraces p maxCtr q) fun Rs => expect_swap ..
    rw [expect_congr unifSecret hs1, expect_swap]
    refine expect_congr (sampleRejTraces p maxCtr q) fun Rs => expect_swap ..
  rw [hstep1]
  have hinner_RsDs : ∀ Rs Ds,
      (∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false) →
      (∀ rTr ∈ Rs, rTr.2 = true) →
      (∀ d ∈ Ds, zeroOK p d.toList = true) →
      expect unifSecret (fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
    intro Rs Ds hRs hRsOk hDs_zero
    let expList := (secDomainAdrs p).filter (isExposedSec p Y_pub Ds)
    let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
    have hsplit : expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) =
        expect (sampleMap expList) (fun Y_exp =>
          expect unifSecret fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (traceOrFail skSeed (mergeSec p Y_pub Ds Y_exp Y_hid) Rs Ds) (· = true)) := by
      have h1 : expect unifSecret (fun skSeed =>
            expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
              prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) =
          expect unifSecret (fun skSeed =>
            expect (sampleMap expList) fun Y_exp =>
            expect (sampleMap hidList) fun Y_hid =>
              prob (traceOrFail skSeed (mergeSec p Y_pub Ds Y_exp Y_hid) Rs Ds) (· = true)) :=
        expect_congr unifSecret fun skSeed =>
          sampleMap_split (isExposedSec p Y_pub Ds) (secDomainAdrs p) _
      rw [h1, expect_swap]
    rw [hsplit]
    rw [← expect_const (sampleMap expList)
      (ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
       ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))))]
    refine expect_le (sampleMap expList) fun Y_exp => ?_
    have hpt_le : ∀ skSeed Y_hid,
        prob (traceOrFail skSeed (mergeSec p Y_pub Ds Y_exp Y_hid) Rs Ds) (· = true) ≤
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) := by
      intro skSeed Y_hid
      let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
      have hc := runAdvTraceMsgCtr_coupled_or_fail (skSeed := skSeed) (Y_exp := Y_exp) (Y_hid := Y_hid)
        hv hseed hpub maxCtr (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots Rs Ds [] []
        (fun _ h => h) hRsOk (by simp) (fun kv hkv => validRejWots_not_hidden hv hseed hpub hrej hkv) (by simp)
      have hinv := idealCtrInner_inv hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs
      have hmono : prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) ≤
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (fun o => EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o ∨
              EvCtrTargetCol p Y_pub Y_sec o ∨ EvCtrForsHit p Ds o) := by
        rw [prob_and_of_prob_one hinv]
        refine prob_mono _ fun o ⟨hoi, hdisj⟩ => ?_
        rcases hdisj with ⟨hok, hfresh⟩ | hR | hSec
        · by_cases hbR : EvCtrBadR o
          · exact Or.inl hbR
          · by_cases hbSec : EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o
            · exact Or.inr (Or.inl hbSec)
            · rcases idealCtr_win_implies_col_or_fors hv hseed hpub hrej hDs_zero hoi hok hfresh hbR hbSec with hcol | hfors
              · exact Or.inr (Or.inr (Or.inl hcol))
              · exact Or.inr (Or.inr (Or.inr hfors))
        · exact Or.inl hR
        · exact Or.inr (Or.inl hSec)
      exact le_trans hc (le_trans hmono (prob_or4_le _ _ _ _ _))
    have hsum_le : expect unifSecret (fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (traceOrFail skSeed (mergeSec p Y_pub Ds Y_exp Y_hid) Rs Ds) (· = true)) ≤
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) +
        prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) := by
      calc expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (traceOrFail skSeed (mergeSec p Y_pub Ds Y_exp Y_hid) Rs Ds) (· = true))
          ≤ expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
                (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
                (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
              prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds)) :=
            expect_le unifSecret fun skSeed => expect_le (sampleMap hidList) fun Y_hid => hpt_le skSeed Y_hid
        _ = _ := by simp only [expect_add, expect_const]
    have hB1 := prob_idealCtr_badR_le (p := p) seed Y_pub Y_exp wctr rejWots A Rs Ds
    have hB2 := expect_idealCtr_badSec_le hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs
    have hB3 : expect unifSecret (fun _ => expect (sampleMap hidList) fun Y_hid =>
          prob (idealCtrInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) ≤
        ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
      rw [← expect_const unifSecret (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      refine expect_le unifSecret fun _ => ?_
      rw [← expect_const (sampleMap hidList) (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      exact expect_le (sampleMap hidList) fun Y_hid => prob_idealCtr_targetCol_le hv seed Y_pub Y_exp Y_hid wctr rejWots A Rs Ds
    have hB4 := prob_idealCtr_forsHit_le hv seed Y_pub Y_exp wctr rejWots A Rs Ds
    refine le_trans hsum_le (le_trans (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4) ?_)
    rw [add_ofFrac_same, add_ofFrac_same]
    have hnum : Q + (Q + p.hashCalls) + (Q + p.hashCalls) = 3 * Q + 2 * p.hashCalls := by omega
    rw [hnum]; exact le_refl _
  let B0 := ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  have houter :
      (expect (sampleRejTraces p maxCtr q) fun Rs =>
       expect (unifValidDigests p q) fun Ds =>
       expect unifSecret fun skSeed =>
       expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
         prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) ≤
      expect (sampleRejTraces p maxCtr q) fun Rs =>
        B0 + @ite NNQ (∃ rTr ∈ Rs, rTr.2 = false) (Classical.propDecidable _) 1 0 := by
    rw [expect_sampleRejTraces_support hv maxCtr q _
      (fun Rs => if ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
          ∀ v ∈ rTr.1, zeroOK p v.toList = false then
        expect (unifValidDigests p q) fun Ds => expect unifSecret fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (traceOrFail skSeed Y_sec Rs Ds) (· = true) else 0)
      (fun Rs _ hRs => (ite_eq_left hRs).symm)]
    refine expect_le (sampleRejTraces p maxCtr q) fun Rs => ?_
    by_cases hRs : ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false
    · rw [ite_eq_left hRs]
      by_cases hfail : ∃ rTr ∈ Rs, rTr.2 = false
      · rw [ite_eq_left hfail]
        have h1 : expect (unifValidDigests p q) (fun Ds => expect unifSecret fun skSeed =>
            expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
              prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) ≤ 1 := by
          rw [← expect_const (unifValidDigests p q) 1]
          refine expect_le _ fun _ => ?_
          rw [← expect_const unifSecret 1]
          refine expect_le _ fun _ => ?_
          rw [← expect_const (sampleMap (secDomainAdrs p)) 1]
          exact expect_le _ fun _ => prob_le_one _ _
        have := add_le_add (zero_le B0) h1
        rwa [zero_add] at this
      · rw [ite_eq_right hfail, add_zero]
        have hRsOk : ∀ rTr ∈ Rs, rTr.2 = true := fun rTr hr => by
          cases h2 : rTr.2 with
          | true => rfl
          | false => exact absurd ⟨rTr, hr, h2⟩ hfail
        have hDs_le : expect (unifValidDigests p q) (fun Ds =>
              expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
                prob (traceOrFail skSeed Y_sec Rs Ds) (· = true)) ≤
            expect (unifValidDigests p q) fun Ds =>
              ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
              ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
          rw [expect_unifValidDigests_support hv q _
            (fun Ds => if ∀ d ∈ Ds, zeroOK p d.toList = true then
              expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
                prob (traceOrFail skSeed Y_sec Rs Ds) (· = true) else 0)
            (fun Ds _ hz => (ite_eq_left hz).symm)]
          refine expect_le (unifValidDigests p q) fun Ds => ?_
          by_cases hz : ∀ d ∈ Ds, zeroOK p d.toList = true
          · rw [ite_eq_left hz]; exact hinner_RsDs Rs Ds hRs hRsOk hz
          · rw [ite_eq_right hz]; exact zero_le _
        refine le_trans hDs_le ?_
        rw [expect_add, expect_const, expect_mul_left, expect_unifValidDigests_fixedProb hv q]
        exact le_refl B0
    · rw [ite_eq_right hRs]; exact zero_le _
  refine le_trans houter ?_
  rw [expect_add, expect_const]
  exact le_refl _

/-- Direct `Q / 2^128` bound on `st.cache.any isNone` inside `runAdvTraceMsgCtr` when every
pre-sampled trace in `remRs` succeeded (`rTr.2 = true`). -/
private theorem runAdvTraceMsgCtr_msgFail_le {p : Params} {seed skSeed : Bytes}
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (cache : List (Bytes × Bytes × Option SigParts))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ x ∈ cache, x.1.length ≤ 255) →
      (∀ x ∈ cache, x.2.2.isNone = false) →
      (∀ rTr ∈ remRs, rTr.2 = true) →
      let seed' := boundSeedY Y_pub
      let root := pkRootY p Y_pub
      let remTbl := tbl.filter fun kv => cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1
      prob (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed remRs remDs tbl advQs)
        (fun st => st.cache.any (fun x => x.2.2.isNone) = true) ≤
      ofFrac (remTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)
  | _, _, .output .., _, cache, _, _, _, _, _, _, hcache, _ => by
    simp only [runAdvTraceMsgCtr, prob_pure]
    have hnone_false : cache.any (fun x => x.2.2.isNone) = false := by
      rw [List.any_eq_false]; intro x hx; rw [hcache x hx]; decide
    rw [hnone_false, ite_eq_right (by decide)]; exact zero_le _
  | Q + 1, _, .hashQuery u k, entries, cache, signed, remRs, remDs, tbl, advQs, hca, hcache, hremRs => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let remTbl := tbl.filter fun kv => cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1
    rw [runAdvTraceMsgCtr]
    split
    · refine le_trans (runAdvTraceMsgCtr_msgFail_le Y_pub Y_sec wctr maxCtr (k _) entries cache signed remRs remDs tbl (u :: advQs) hca hcache hremRs) ?_
      rw [le_iff]; exact Nat.mul_le_mul_right _ (by omega)
    · refine prob_bind_le unifDigestVec _ _ _ fun v => ?_
      refine le_trans (runAdvTraceMsgCtr_msgFail_le Y_pub Y_sec wctr maxCtr (k v) entries cache signed remRs remDs ((u, v) :: tbl) (u :: advQs) hca hcache hremRs) ?_
      have hlen : (((u, v) :: tbl).filter fun kv =>
          cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1).length ≤ remTbl.length + 1 := by
        simp only [List.filter_cons]; split <;> simp [remTbl]
      dsimp only [remTbl, seed', root] at hlen
      rw [le_iff]; exact Nat.mul_le_mul_right _ (by omega)
  | Q, q + 1, .signQuery ctx msg k, entries, cache, signed, remRs, remDs, tbl, advQs, hca, hcache, hremRs => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let remTbl := tbl.filter fun kv => cache.all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1
    have hseed'_len : seed'.length = 16 := boundSeedY_length Y_pub
    have hroot_len : root.length = 16 := pkRootY_length p Y_pub
    dsimp only
    unfold runAdvTraceMsgCtr
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases hl : lookupCache cache ctx msg with
      | some res =>
        exact runAdvTraceMsgCtr_msgFail_le Y_pub Y_sec wctr maxCtr (k res) entries cache signed remRs remDs tbl advQs hca hcache hremRs
      | none =>
        cases remRs with
        | nil =>
          exact runAdvTraceMsgCtr_msgFail_le Y_pub Y_sec wctr maxCtr (k none) entries cache signed [] remDs tbl advQs hca hcache hremRs
        | cons rTr restRs =>
          cases remDs with
          | nil =>
            exact runAdvTraceMsgCtr_msgFail_le Y_pub Y_sec wctr maxCtr (k none) entries cache signed (rTr :: restRs) [] tbl advQs hca hcache hremRs
          | cons d restDs =>
            have hr2 : rTr.2 = true := hremRs rTr (List.mem_cons_self ..)
            let hitTbl := remTbl.filter fun kv => isMsgInputFor seed' root ctx msg kv.1
            let nextRemTbl := remTbl.filter fun kv => !isMsgInputFor seed' root ctx msg kv.1
            have hsplit_len : hitTbl.length + nextRemTbl.length = remTbl.length := by
              have key : ∀ (xs : List (Bytes × Vector UInt8 32)) (P : Bytes × Vector UInt8 32 → Bool),
                  (xs.filter P).length + (xs.filter fun x => !P x).length = xs.length := by
                intro xs P
                induction xs with
                | nil => rfl
                | cons x xs ih => simp only [List.filter_cons]; cases P x <;> simp <;> omega
              exact key remTbl (fun kv => isMsgInputFor seed' root ctx msg kv.1)
            have hnext_eq : ∀ resOpt : Option SigParts, (tbl.filter fun kv =>
                ((ctx, msg, resOpt) :: cache).all fun x => !isMsgInputFor seed' root x.1 x.2.1 kv.1) = nextRemTbl := fun _ => by
              simp only [nextRemTbl, remTbl, List.filter_filter]
              refine List.filter_congr fun kv _ => by simp [List.all_cons]
            have hhit_le : prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) ≤
                ofFrac hitTbl.length (2 ^ 128) (Nat.two_pow_pos 128) := by
              have hsub : prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) ≤
                  prob unifSecret (fun r => ∃ kv ∈ hitTbl, r = slice kv.1 28 16) := by
                refine prob_mono unifSecret fun r hhit => ?_
                unfold hasMsgHitInTbl at hhit
                rw [List.any_eq_true] at hhit
                obtain ⟨kv, hkv, hpred⟩ := hhit
                simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                have hmem_rem : kv ∈ remTbl := by
                  rw [List.mem_filter]
                  refine ⟨hkv, ?_⟩
                  rw [List.all_eq_true]
                  intro x hx
                  simp only [Bool.not_eq_true']
                  cases hmatch : isMsgInputFor seed' root x.1 x.2.1 kv.1 with
                  | false => rfl
                  | true =>
                    obtain ⟨hc_eq, hm_eq⟩ := isMsgInputFor_disj hseed'_len hroot_len (hca x hx) hctx hmatch hpred.1
                    unfold lookupCache at hl
                    cases hf : cache.find? (fun y => y.1 == ctx && y.2.1 == msg) with
                    | some _ => rw [hf] at hl; cases hl
                    | none =>
                      have hnone := List.find?_eq_none.mp hf x hx
                      simp [hc_eq, hm_eq] at hnone
                exact ⟨kv, List.mem_filter.mpr ⟨hmem_rem, hpred.1⟩, hpred.2.symm⟩
              refine le_trans hsub ?_
              have hub := prob_exists_list_le unifSecret hitTbl (fun kv r => r = slice kv.1 28 16)
                (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun kv _ => prob_unifSecret_eq_le (slice kv.1 28 16))
              refine le_trans hub ?_
              change ofFrac hitTbl.length 1 _ * ofFrac 1 (2 ^ 128) _ ≤ ofFrac hitTbl.length (2 ^ 128) _
              rw [mul_ofFrac, le_iff]; simp
            have hstep : prob (.bind unifSecret fun r =>
                  if hasMsgHitInTbl seed' root ctx msg r tbl then
                    .bind (searchMsgCtr p seed' root r ctx msg (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                    match res.1 with
                    | some (ctr, v) =>
                      let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                        (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 restRs restDs tbl advQs
                    | none =>
                      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                        entries ((ctx, msg, none) :: cache) res.2 restRs restDs tbl advQs
                  else
                    let acc := if rTr.2 then some d else none
                    let signed' := addCtrTrace seed' root r ctx msg 0 rTr.1 acc signed
                    match acc with
                    | some d' =>
                      let ctr := be rTr.1.length 4
                      let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
                      let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                        (entry :: entries) ((ctx, msg, some parts) :: cache) signed' restRs restDs tbl advQs
                    | none =>
                      runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                        entries ((ctx, msg, none) :: cache) signed' restRs restDs tbl advQs)
                  (fun st => st.cache.any (fun x => x.2.2.isNone) = true) ≤
                prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) +
                ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by
              rw [prob_bind]
              have hpt : ∀ r : Bytes,
                  prob (if hasMsgHitInTbl seed' root ctx msg r tbl = true then
                      .bind (searchMsgCtr p seed' root r ctx msg (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                      match res.1 with
                      | some (ctr, v) =>
                        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                        runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                          (entry :: entries) ((ctx, msg, some parts) :: cache) res.2 restRs restDs tbl advQs
                      | none =>
                        runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                          entries ((ctx, msg, none) :: cache) res.2 restRs restDs tbl advQs
                    else
                      let acc := if rTr.2 then some d else none
                      let signed' := addCtrTrace seed' root r ctx msg 0 rTr.1 acc signed
                      match acc with
                      | some d' =>
                        let ctr := be rTr.1.length 4
                        let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
                        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                        runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                          (entry :: entries) ((ctx, msg, some parts) :: cache) signed' restRs restDs tbl advQs
                      | none =>
                        runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                          entries ((ctx, msg, none) :: cache) signed' restRs restDs tbl advQs)
                    (fun st => st.cache.any (fun x => x.2.2.isNone) = true) ≤
                  @ite NNQ (hasMsgHitInTbl seed' root ctx msg r tbl = true) (Classical.propDecidable _) 1 0 +
                    ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := fun r => by
                cases hhit : hasMsgHitInTbl seed' root ctx msg r tbl with
                | true =>
                  simp only [↓reduceIte]
                  exact le_trans (prob_le_one _ _) (by
                    have := add_le_add (le_refl (1 : NNQ)) (zero_le (ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)))
                    rwa [add_zero] at this)
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, hr2, zero_add]
                  have hrec := runAdvTraceMsgCtr_msgFail_le (p := p) (seed := seed) (skSeed := skSeed) Y_pub Y_sec wctr maxCtr
                    (k (some (signY p Y_pub Y_sec wctr r (be rTr.1.length 4) d.toList)))
                    (⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_sec wctr r (be rTr.1.length 4) d.toList, d⟩ :: entries)
                    ((ctx, msg, some (signY p Y_pub Y_sec wctr r (be rTr.1.length 4) d.toList)) :: cache)
                    (addCtrTrace seed' root r ctx msg 0 rTr.1 (some d) signed)
                    restRs restDs tbl advQs
                    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hrest; exact hctx; exact hca x hrest)
                    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hrest; rfl; exact hcache x hrest)
                    (fun r' hr' => hremRs r' (List.mem_cons_of_mem _ hr'))
                  dsimp only at hrec
                  rwa [hnext_eq] at hrec
              calc expect unifSecret _
                  ≤ expect unifSecret (fun r =>
                      @ite NNQ (hasMsgHitInTbl seed' root ctx msg r tbl = true) (Classical.propDecidable _) 1 0 +
                      ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128)) := expect_le unifSecret hpt
                _ = prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) +
                      ofFrac (nextRemTbl.length + Q) (2 ^ 128) (Nat.two_pow_pos 128) := by
                    rw [expect_add, expect_const]; rfl
            refine le_trans hstep (le_trans (add_le_add hhit_le (le_refl _)) ?_)
            rw [add_ofFrac_same, le_iff]
            exact Nat.mul_le_mul_right _ (by change (hitTbl.length + (nextRemTbl.length + Q)) ≤ remTbl.length + Q; omega)
    · simp only [hctx, ↓reduceIte]
      exact runAdvTraceMsgCtr_msgFail_le Y_pub Y_sec wctr maxCtr (k none) entries cache signed remRs remDs tbl advQs hca hcache hremRs

/-- Bound on the probability that any message-counter search fails below `maxCtr` inside
`runAdvRealMsgCtr`: at most `Q / 2^128 + Pr[∃ rTr ∈ sampleRejTraces p maxCtr q, rTr.2 = false]`. -/
theorem prob_msg_ctr_fail_real_with_rej_le {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32) (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
            [] [] rejWots [] []) fun st =>
          .pure (st.cache.any (fun x => x.2.2.isNone))) (· = true) ≤
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      prob (sampleRejTraces p maxCtr q) (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false) := by
  let B := ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      prob (sampleRejTraces p maxCtr q) (fun Rs => ∃ rTr ∈ Rs, rTr.2 = false)
  change _ ≤ B
  rw [prob_bind, ← expect_const unifSecret B]
  refine expect_le unifSecret fun skSeed => ?_
  rw [prob_bind, ← expect_const (sampleMap (secDomainAdrs p)) B]
  refine expect_le (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
  rw [prob_bind_pure]
  have heq := runAdvRealMsgCtr_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax
    (A (seed ++ pkRootY p Y_pub)) q (Nat.le_refl q) [] [] rejWots [] []
    (fun st => @ite NNQ (st.cache.any (fun x => x.2.2.isNone) = true) (Classical.propDecidable _) 1 0)
    (fun kv hkv => Or.inl hkv)
  change expect (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
    [] [] rejWots [] []) _ ≤ _
  rw [heq]
  have houter : expect (sampleRejTraces p maxCtr q) (fun Rs =>
        expect (unifValidDigests p q) fun Ds =>
          prob (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
            [] [] rejWots Rs Ds [] []) (fun st => st.cache.any (fun x => x.2.2.isNone) = true)) ≤
      expect (sampleRejTraces p maxCtr q) fun Rs =>
        ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
        @ite NNQ (∃ rTr ∈ Rs, rTr.2 = false) (Classical.propDecidable _) 1 0 := by
    refine expect_le (sampleRejTraces p maxCtr q) fun Rs => ?_
    by_cases hfail : ∃ rTr ∈ Rs, rTr.2 = false
    · rw [ite_eq_left hfail]
      have h1 : expect (unifValidDigests p q) (fun Ds =>
          prob (runAdvTraceMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
            [] [] rejWots Rs Ds [] []) (fun st => st.cache.any (fun x => x.2.2.isNone) = true)) ≤ 1 := by
        rw [← expect_const (unifValidDigests p q) 1]
        exact expect_le _ fun _ => prob_le_one _ _
      have := add_le_add (zero_le (ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128))) h1
      rwa [zero_add] at this
    · rw [ite_eq_right hfail, add_zero]
      have hRsOk : ∀ rTr ∈ Rs, rTr.2 = true := fun rTr hr => by
        cases h2 : rTr.2 with
        | true => rfl
        | false => exact absurd ⟨rTr, hr, h2⟩ hfail
      rw [← expect_const (unifValidDigests p q) (ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128))]
      refine expect_le _ fun Ds => ?_
      have hle := runAdvTraceMsgCtr_msgFail_le (p := p) (seed := seed) (skSeed := skSeed) Y_pub Y_sec wctr maxCtr
        (A (seed ++ pkRootY p Y_pub)) [] [] rejWots Rs Ds [] [] (by simp) (by simp) hRsOk
      simpa using hle
  refine le_trans houter ?_
  rw [expect_add, expect_const]
  exact le_refl _

end Security
end Fv
