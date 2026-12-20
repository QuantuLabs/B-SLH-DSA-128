import BSlhDsa128.Security.CounterBounds

/-! # Hedged signing security (fresh `R` at every signing query, no cache)

Models hedged signing where every signing query with `ctx.length ≤ 255` draws a fresh uniform
16-byte randomiser `R ← unifSecret` and runs the real bounded message-digest counter search
`0 .. maxMsgCtr − 1`, with NO cache for repeated `(ctx, msg)` pairs.

Main results:
- `rom_suf_cma_security_real_hedged_with_rej`, `rom_suf_cma_security_uniform_pub_hedged`:
  for every valid `p`, 16-byte `PK.seed`, `maxWotsCtr, maxMsgCtr ≤ 2^32`, and adaptive adversary
  with `Q` hash queries and `q` hedged signing queries:
  `Pr[win] ≤ (2·Q + 2·p.hashCalls) / 2^128 + (2·q·Q + q·(q − 1)) / 2^129 + (Q + 1) · epsBin q p.h p.a p.k p.z`.
- `B_SLH_DSA_128_suf_cma_uniform_pub_hedged_tight` (`q ≤ 2^34`):
  `Pr[win] ≤ (9·Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^129`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist BSlhDsa128.Sets

/-! ## Section 1: Hedged signing game (no cache for repeated `(ctx, msg)`) -/

/-- Whether randomiser `r` either hits an existing `msgInput` for `(ctx, msg)` in `tbl` or repeats
an earlier signing query's randomiser in `usedRs`. -/
def hasHedgedHit (seed' root ctx msg r : Bytes) (usedRs : List Bytes)
    (tbl : List (Bytes × Vector UInt8 32)) : Bool :=
  hasMsgHitInTbl seed' root ctx msg r tbl || usedRs.any (· == r)

/-- Real execution of an adversary against the hedged signing oracle: every signing query with
`ctx.length ≤ 255` draws a fresh uniform `r ← unifSecret` and runs `searchMsgCtr`, with no cache
for repeated `(ctx, msg)`. -/
def runAdvRealHedged (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, signed, tbl, advQs =>
    .pure ⟨ctx, msg, sig, entries, [], [], [], signed, tbl, advQs, false⟩
  | _, _, .hashQuery u k, entries, signed, tbl, advQs =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries signed tbl (u :: advQs)
    | none =>
      .bind unifDigestVec fun v =>
      runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries signed ((u, v) :: tbl) (u :: advQs)
  | _, _, .signQuery ctx msg k, entries, signed, tbl, advQs =>
    if ctx.length ≤ 255 then
      .bind unifSecret fun r =>
      .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs
    else
      runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none) entries signed tbl advQs

/-- Real hedged SUF-CMA game for a fixed public table and initial rejected WOTS+C table `rejWots`. -/
def sufCmaGameRealHedgedWithRej (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- Hedged SUF-CMA game with a uniformly sampled public table, real WOTS+C counter searches, real
message-digest counter searches, and a fresh randomiser `R` at every signing query (no cache). -/
def sufCmaGameUniformPubHedged (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) : Dist Bool :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure false
    | some (Y_pub, wctr, rejWots) =>
      sufCmaGameRealHedgedWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A

/-! ## Section 2: Pre-sampled trace reduction for hedged signing -/

/-- Pre-sampled trace execution for hedged signing (exact distributional copy of `runAdvRealHedged`). -/
def runAdvTraceHedged (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List Bytes → List (Bytes × Vector UInt8 32) →
      List (List (Vector UInt8 32) × Bool) → List (Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, _, signed, _, _, tbl, advQs =>
    .pure ⟨ctx, msg, sig, entries, [], [], [], signed, tbl, advQs, false⟩
  | _, _, .hashQuery u k, entries, usedRs, signed, remRs, remDs, tbl, advQs =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries usedRs signed remRs remDs tbl (u :: advQs)
    | none =>
      .bind unifDigestVec fun v =>
      runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries usedRs signed remRs remDs ((u, v) :: tbl) (u :: advQs)
  | _, _, .signQuery ctx msg k, entries, usedRs, signed, remRs, remDs, tbl, advQs =>
    if ctx.length ≤ 255 then
      match remRs, remDs with
      | rTr :: restRs, d :: restDs =>
        .bind unifSecret fun r =>
        if hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl then
          .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
              (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
          match res.1 with
          | some (ctr, v) =>
            let parts := signY p Y_pub Y_sec wctr r ctr v.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
            runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
              (entry :: entries) (r :: usedRs) res.2 restRs restDs tbl advQs
          | none =>
            runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
              entries (r :: usedRs) res.2 restRs restDs tbl advQs
        else
          let acc := if rTr.2 then some d else none
          let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
          match acc with
          | some d' =>
            let ctr := be rTr.1.length 4
            let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
            runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
              (entry :: entries) (r :: usedRs) signed' restRs restDs tbl advQs
          | none =>
            runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
              entries (r :: usedRs) signed' restRs restDs tbl advQs
      | _, _ =>
        runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none) entries usedRs signed remRs remDs tbl advQs
    else
      runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none) entries usedRs signed remRs remDs tbl advQs

/-- Invariant: every entry in `signed` is either in `rejWots` or is a `msgInput` whose randomiser
`r'` is recorded in `usedRs`. -/
def SignedHedgedInv (p : Params) (Y_pub : Adrs → Vector UInt8 32)
    (rejWots : List (Bytes × Vector UInt8 32)) (usedRs : List Bytes)
    (signed : List (Bytes × Vector UInt8 32)) : Prop :=
  ∀ kv ∈ signed,
    kv ∈ rejWots ∨
    ∃ ctx' msg' r' ctr', ctx'.length ≤ 255 ∧ r'.length = 16 ∧ ctr'.length = 4 ∧
      r' ∈ usedRs ∧
      kv.1 = msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r' ctx' msg' ctr'

private theorem signedHedgedInv_cons {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {rejWots : List (Bytes × Vector UInt8 32)} {usedRs : List Bytes}
    {signed : List (Bytes × Vector UInt8 32)} (hinv : SignedHedgedInv p Y_pub rejWots usedRs signed)
    (r : Bytes) :
    SignedHedgedInv p Y_pub rejWots (r :: usedRs) signed := fun kv hkv => by
  rcases hinv kv hkv with hrej | ⟨ctx', msg', r', ctr', hc', hr', hct', hm, hu⟩
  · exact Or.inl hrej
  · exact Or.inr ⟨ctx', msg', r', ctr', hc', hr', hct', List.mem_cons_of_mem r hm, hu⟩

private theorem searchMsgCtr_preserves_signedHedgedInv {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {rejWots : List (Bytes × Vector UInt8 32)} {usedRs : List Bytes}
    {r ctx msg : Bytes} (hr : r.length = 16) (hctx : ctx.length ≤ 255)
    (detLookup : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (tbl : List (Bytes × Vector UInt8 32)) :
    ∀ (rem c : Nat) (signed : List (Bytes × Vector UInt8 32)),
      SignedHedgedInv p Y_pub rejWots (r :: usedRs) signed →
      ∀ (f g : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ),
        (∀ x, SignedHedgedInv p Y_pub rejWots (r :: usedRs) x.2 → f x = g x) →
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
        exact searchMsgCtr_preserves_signedHedgedInv hr hctx detLookup tbl rem (c + 1) signed hinv f g hfg
    | none =>
      dsimp only
      rw [expect_bind, expect_bind]
      refine expect_congr unifDigestVec fun v => ?_
      have hinv' : SignedHedgedInv p Y_pub rejWots (r :: usedRs)
          ((msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4), v) :: signed) := fun kv hkv => by
        rcases List.mem_cons.mp hkv with rfl | hrest
        · exact Or.inr ⟨ctx, msg, r, be c 4, hctx, hr, be_length c 4, List.mem_cons_self .., rfl⟩
        · exact hinv kv hrest
      cases zeroOK p v.toList with
      | true => simp only [↓reduceIte, expect_pure]; exact hfg _ hinv'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact searchMsgCtr_preserves_signedHedgedInv hr hctx detLookup tbl rem (c + 1) _ hinv' f g hfg

private theorem signedHedgedInv_not_mem {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {usedRs : List Bytes}
    {signed : List (Bytes × Vector UInt8 32)} (hinv : SignedHedgedInv p Y_pub rejWots usedRs signed)
    {ctx msg r : Bytes} (hctx : ctx.length ≤ 255) (hr : r.length = 16)
    (hnotR : usedRs.any (· == r) = false) (c : Nat) :
    msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4) ∉ signed.map Prod.fst := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨kv, hkv, hkeq⟩ := hmem
  rcases hinv kv hkv with hrw | ⟨ctx', msg', r', ctr', hc', hr', hct', hr'_mem, hku⟩
  · exact validRejWots_ne_msgInput hrej hrw (pkRootY p Y_pub) r ctx msg (be c 4) hkeq
  · have hinj := msgInput_inj (boundSeedY_length Y_pub) (boundSeedY_length Y_pub)
      (pkRootY_length p Y_pub) (pkRootY_length p Y_pub) hr' hr hc' hctx hct' (be_length c 4)
      (hku.symm.trans hkeq)
    obtain ⟨-, -, rfl, -, -, -⟩ := hinj
    have hfalse := List.any_eq_false.mp hnotR r' hr'_mem
    simp at hfalse

private theorem signedHedgedInv_lookup_none {p : Params} {seed skSeed : Bytes} (hseed : seed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {usedRs : List Bytes} {signed tbl : List (Bytes × Vector UInt8 32)}
    (hinv : SignedHedgedInv p Y_pub rejWots usedRs signed)
    {ctx msg r : Bytes} (hctx : ctx.length ≤ 255) (hr : r.length = 16)
    (hnohit : hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl = false)
    (c : Nat) :
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
      (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)) = none := by
  unfold hasHedgedHit at hnohit
  rw [Bool.or_eq_false_iff] at hnohit
  obtain ⟨hnotTbl, hnotR⟩ := hnohit
  let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)
  have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr u = none :=
    lookupHonest_eq_none_iff.mpr fun a ha => msgInput_ne_honestInputY hseed ha
  have hsig : lookupAssoc signed u = none := by
    rw [lookupAssoc_eq_none_iff]
    intro kv hkv heq
    exact signedHedgedInv_not_mem hrej hinv hctx hr hnotR c
      (List.mem_map.mpr ⟨kv, hkv, heq⟩)
  have htbl : lookupAssoc tbl u = none := by
    rw [lookupAssoc_eq_none_iff]
    intro kv hkv heq
    have hfalse := List.any_eq_false.mp hnotTbl kv hkv
    have his := isMsgInputFor_of_eq (boundSeedY_length Y_pub) (pkRootY_length p Y_pub) hr (be_length c 4)
      (ctx := ctx) (msg := msg)
    have hsl := slice_msgInput_r (boundSeedY_length Y_pub) hr (root := pkRootY p Y_pub) (ctx := ctx)
      (msg := msg) (ctr := be c 4)
    dsimp only [u] at heq
    rw [← heq] at his hsl
    simp [his, hsl] at hfalse
  change totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u = none
  simp [totalLookup, detReal, hhon, hsig, htbl]

/-- **Step 1 (exact distributional equivalence for hedged signing)**: for every fixed
`(skSeed, Y_sec)`, `runAdvRealHedged` has the exact same expectation as pre-sampling
`(Rs, Ds) ← (sampleRejTraces p maxCtr m, unifValidDigests p m)` (`q ≤ m`) and running
`runAdvTraceHedged`. -/
private theorem runAdvRealHedged_eq_trace {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32) :
    ∀ {Q q : Nat} (A : Adv Q q) (m : Nat), q ≤ m →
      ∀ (entries : List SignedEntry) (usedRs : List Bytes)
        (signed tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes)
        (F : CtrGameState → NNQ),
        SignedHedgedInv p Y_pub rejWots usedRs signed →
        expect (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr A entries signed tbl advQs) F =
          expect (sampleRejTraces p maxCtr m) fun Rs =>
          expect (unifValidDigests p m) fun Ds =>
            expect (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr A entries usedRs signed Rs Ds tbl advQs) F
  | _, _, .output ctx msg sig, m, _, entries, usedRs, signed, tbl, advQs, F, _ => by
    simp only [runAdvRealHedged, runAdvTraceHedged, expect_pure]
    rw [expect_congr (sampleRejTraces p maxCtr m) (fun _ => expect_const (unifValidDigests p m) _),
      expect_const]
  | _, _, .hashQuery u k, m, hqm, entries, usedRs, signed, tbl, advQs, F, hinv => by
    rw [runAdvRealHedged]
    cases hl : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      rw [runAdvRealHedged_eq_trace hv hseed hrej hmax (k v) m hqm entries usedRs signed tbl (u :: advQs) F hinv]
      refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
      rw [runAdvTraceHedged, hl]
    | none =>
      rw [expect_bind]
      have hih : ∀ v : Vector UInt8 32,
          expect (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries signed ((u, v) :: tbl) (u :: advQs)) F =
          expect (sampleRejTraces p maxCtr m) fun Rs =>
          expect (unifValidDigests p m) fun Ds =>
            expect (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k v) entries usedRs signed Rs Ds ((u, v) :: tbl) (u :: advQs)) F :=
        fun v => runAdvRealHedged_eq_trace hv hseed hrej hmax (k v) m hqm entries usedRs signed ((u, v) :: tbl) (u :: advQs) F hinv
      rw [expect_congr unifDigestVec hih, expect_swap]
      refine expect_congr (sampleRejTraces p maxCtr m) fun Rs => ?_
      rw [expect_swap]
      refine expect_congr (unifValidDigests p m) fun Ds => ?_
      rw [runAdvTraceHedged, hl, expect_bind]
  | Q, q + 1, .signQuery ctx msg k, m, hqm, entries, usedRs, signed, tbl, advQs, F, hinv => by
    cases m with
    | zero => omega
    | succ m' =>
      by_cases hctx : ctx.length ≤ 255
      · rw [runAdvRealHedged]; dsimp only; rw [ite_eq_left hctx, expect_bind]
        have hR_exp :
            (expect (sampleRejTraces p maxCtr (m' + 1)) fun Rs =>
              expect (unifValidDigests p (m' + 1)) fun Ds =>
              expect (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                entries usedRs signed Rs Ds tbl advQs) F) =
            expect unifSecret fun r =>
            expect (sampleRejTrace p maxCtr) fun rTr =>
            expect (unifValidDigest p) fun d =>
            expect (sampleRejTraces p maxCtr m') fun restRs =>
            expect (unifValidDigests p m') fun restDs =>
              expect (if hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl then
                .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                    (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
                match res.1 with
                | some (ctr, v) =>
                  let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                  runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) (r :: usedRs) res.2 restRs restDs tbl advQs
                | none =>
                  runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                    entries (r :: usedRs) res.2 restRs restDs tbl advQs
              else
                let acc := if rTr.2 then some d else none
                let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
                match acc with
                | some d' =>
                  let ctr := be rTr.1.length 4
                  let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                  runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) (r :: usedRs) signed' restRs restDs tbl advQs
                | none =>
                  runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                    entries (r :: usedRs) signed' restRs restDs tbl advQs) F := by
          simp only [sampleRejTraces, unifValidDigests, expect_bind, expect_pure]
          let H := fun (rTr : List (Vector UInt8 32) × Bool) (restRs : List (List (Vector UInt8 32) × Bool))
              (d : Vector UInt8 32) (restDs : List (Vector UInt8 32)) (r : Bytes) =>
            expect (if hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl then
              .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                  (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed) fun res =>
              match res.1 with
              | some (ctr, v) =>
                let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                  (entry :: entries) (r :: usedRs) res.2 restRs restDs tbl advQs
              | none =>
                runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                  entries (r :: usedRs) res.2 restRs restDs tbl advQs
            else
              let acc := if rTr.2 then some d else none
              let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
              match acc with
              | some d' =>
                let ctr := be rTr.1.length 4
                let parts := signY p Y_pub Y_sec wctr r ctr d'.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                  (entry :: entries) (r :: usedRs) signed' restRs restDs tbl advQs
              | none =>
                runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                  entries (r :: usedRs) signed' restRs restDs tbl advQs) F
          have hstep : ∀ rTr restRs d restDs,
              expect (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                entries usedRs signed (rTr :: restRs) (d :: restDs) tbl advQs) F =
              expect unifSecret fun r => H rTr restRs d restDs r := fun _ _ _ _ => by
            rw [runAdvTraceHedged]; dsimp only; rw [ite_eq_left hctx, expect_bind]
          change (expect (sampleRejTrace p maxCtr) fun rTr =>
            expect (sampleRejTraces p maxCtr m') fun restRs =>
            expect (unifValidDigest p) fun d =>
            expect (unifValidDigests p m') fun restDs =>
              expect (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                entries usedRs signed (rTr :: restRs) (d :: restDs) tbl advQs) F) =
            (expect unifSecret fun r =>
             expect (sampleRejTrace p maxCtr) fun rTr =>
             expect (unifValidDigest p) fun d =>
             expect (sampleRejTraces p maxCtr m') fun restRs =>
             expect (unifValidDigests p m') fun restDs => H rTr restRs d restDs r)
          have h1 : (expect (sampleRejTrace p maxCtr) fun rTr =>
              expect (sampleRejTraces p maxCtr m') fun restRs =>
              expect (unifValidDigest p) fun d =>
              expect (unifValidDigests p m') fun restDs =>
                expect (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.signQuery ctx msg k)
                  entries usedRs signed (rTr :: restRs) (d :: restDs) tbl advQs) F) =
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
        unfold unifSecret
        simp only [expect_bind, expect_pure]
        refine expect_congr _ fun N => ?_
        let r := be N.val 16
        have hr_len : r.length = 16 := be_length N.val 16
        cases hhit : hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl with
        | true =>
          simp only [↓reduceIte, expect_bind]
          let G := fun (restRs : List (List (Vector UInt8 32) × Bool)) (restDs : List (Vector UInt8 32))
              (res : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32)) =>
            expect (match res.1 with
              | some (ctr, v) =>
                let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                  (entry :: entries) (r :: usedRs) res.2 restRs restDs tbl advQs
              | none =>
                runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                  entries (r :: usedRs) res.2 restRs restDs tbl advQs) F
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
                  runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) res.2 tbl advQs
                | none =>
                  runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (k none)
                    entries res.2 tbl advQs) F := by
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
            refine searchMsgCtr_preserves_signedHedgedInv hr_len hctx _ tbl maxCtr 0 signed
              (signedHedgedInv_cons hinv r) _ _ fun res hresInv => ?_
            cases hres1 : res.1 with
            | none =>
              dsimp only [G]; rw [hres1]; dsimp only
              exact runAdvRealHedged_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax (k none) m' (by omega)
                entries (r :: usedRs) res.2 tbl advQs F hresInv
            | some p0 =>
              dsimp only [G]; rw [hres1]; dsimp only
              let parts := signY p Y_pub Y_sec wctr r p0.1 p0.2.toList
              exact runAdvRealHedged_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax (k (some parts)) m' (by omega)
                (⟨⟨ctx, msg, r, p0.1⟩, parts, p0.2⟩ :: entries)
                (r :: usedRs) res.2 tbl advQs F hresInv
          rw [expect_congr (sampleRejTrace p maxCtr)
            (fun _ => expect_congr (unifValidDigest p) (fun _ => hconst)),
            expect_congr (sampleRejTrace p maxCtr) (fun _ => expect_const (unifValidDigest p) _),
            expect_const]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hfresh : ∀ c < maxCtr,
              totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl
                (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)) = none :=
            fun c _ => signedHedgedInv_lookup_none hseed hrej hinv hctx hr_len hhit c
          rw [searchMsgCtr_eq_rej_valid hv (pkRootY_length p Y_pub) hr_len hctx hmax tbl signed hfresh]
          refine expect_congr (sampleRejTrace p maxCtr) fun rTr => expect_congr (unifValidDigest p) fun d => ?_
          cases hr2 : rTr.2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
            have hinv' : SignedHedgedInv p Y_pub rejWots (r :: usedRs)
                (addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 none signed) := fun kv hkv => by
              rw [addCtrTrace_mem_iff] at hkv
              rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, hc, _⟩
              · exact signedHedgedInv_cons hinv r kv hs
              · exact Or.inr ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, List.mem_cons_self .., hu⟩
              · cases hc
            exact runAdvRealHedged_eq_trace hv hseed hrej hmax (k none) m' (by omega)
              entries (r :: usedRs) _ tbl advQs F hinv'
          | true =>
            simp only [↓reduceIte, Option.map_some]
            let ctr := be rTr.1.length 4
            let parts := signY p Y_pub Y_sec wctr r ctr d.toList
            have hinv' : SignedHedgedInv p Y_pub rejWots (r :: usedRs)
                (addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 (some d) signed) := fun kv hkv => by
              rw [addCtrTrace_mem_iff] at hkv
              rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, _, rfl⟩
              · exact signedHedgedInv_cons hinv r kv hs
              · exact Or.inr ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, List.mem_cons_self .., hu⟩
              · exact Or.inr ⟨ctx, msg, r, be (0 + rTr.1.length) 4, hctx, hr_len, be_length _ 4, List.mem_cons_self .., rfl⟩
            exact runAdvRealHedged_eq_trace hv hseed hrej hmax (k (some parts)) m' (by omega)
              (⟨⟨ctx, msg, r, ctr⟩, parts, d⟩ :: entries)
              (r :: usedRs) _ tbl advQs F hinv'
      · rw [runAdvRealHedged]; dsimp only; rw [ite_eq_right hctx]
        rw [runAdvRealHedged_eq_trace hv hseed hrej hmax (k none) (m' + 1) (by omega) entries usedRs signed tbl advQs F hinv]
        refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
        have htr := runAdvTraceHedged.eq_def p seed skSeed Y_pub Y_sec wctr maxCtr Q (q + 1)
          (.signQuery ctx msg k) entries usedRs signed Rs Ds tbl advQs
        dsimp only at htr
        rw [htr, ite_eq_right hctx]

/-! ## Section 3: Decoupled ideal hedged game, coupling, invariant, and 4-event bound -/

/-- Decoupled ideal hedged execution with pre-sampled `(Rs, Ds)` (independent of `skSeed` and `Y_hid`).
Records `(ctx, msg, res)` in `cache` purely as a ghost log (never consulted) so `CtrIdealOutcomeInv`
and `idealCtr_win_implies_col_or_fors` apply verbatim. -/
def runAdvIdealHedged (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Bytes × Option SigParts) → List Bytes →
      List (Option SignedEntry × Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) →
      List (List (Vector UInt8 32) × Bool) → List (Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Bool → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, cache, _, usedSlots, signed, _, remDs, tbl, advQs, badR =>
    .pure ⟨ctx, msg, sig, entries, cache, usedSlots, remDs, signed, tbl, advQs, badR⟩
  | _, _, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR =>
    match totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
    | some v =>
      runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k v) entries cache usedRs usedSlots signed remRs remDs tbl (u :: advQs) badR
    | none =>
      .bind unifDigestVec fun v =>
      runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k v) entries cache usedRs usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR
  | _, _, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR =>
    if ctx.length ≤ 255 then
      match remRs, remDs with
      | rTr :: restRs, d :: restDs =>
        .bind unifSecret fun r =>
        if hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl then
          runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none) entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true
        else
          let acc := if rTr.2 then some d else none
          let signed' := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 acc signed
          match acc with
          | some d' =>
            let ctr := be rTr.1.length 4
            let parts := signY p Y_pub Y_exp wctr r ctr d'.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
            runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k (some parts))
              (entry :: entries) ((ctx, msg, some parts) :: cache) (r :: usedRs)
              ((some entry, d) :: usedSlots) signed' restRs restDs tbl advQs badR
          | none =>
            runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none)
              entries ((ctx, msg, none) :: cache) (r :: usedRs)
              ((none, d) :: usedSlots) signed' restRs restDs tbl advQs badR
      | _, _ =>
        runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none) entries cache usedRs usedSlots signed remRs remDs tbl advQs badR
    else
      runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none) entries cache usedRs usedSlots signed remRs remDs tbl advQs badR

/-- Inner trace game for hedged signing. -/
def traceHedgedInner (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr : Nat) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvTraceHedged p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] [] rejWots Rs Ds [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- Inner decoupled ideal game for hedged signing. -/
def idealHedgedInner (p : Params) (seed : Bytes) (Y_pub Y_exp : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    Dist CtrIdealOutcome :=
  let pk := seed ++ pkRootY p Y_pub
  .bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (A pk) [] [] [] [] rejWots Rs Ds [] [] false) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure ⟨st, vr⟩

private theorem runAdvIdealHedged_badR_true (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache usedRs usedSlots signed remRs remDs tbl advQs,
      prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds A entries cache usedRs usedSlots signed remRs remDs tbl advQs true)
        (fun st => st.badR = true) = 1
  | _, _, .output .., _, _, _, _, _, _, _, _, _ => by simp [runAdvIdealHedged, prob_pure]
  | _, _, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs => by
    rw [runAdvIdealHedged]
    split
    · exact runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k v) ..
  | _, _, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs => by
    unfold runAdvIdealHedged
    split
    · cases remRs with
      | nil => exact runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
      | cons rTr restRs =>
        cases remDs with
        | nil => exact runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
        | cons d restDs =>
          rw [prob_bind, ← expect_const unifSecret 1]
          refine expect_congr unifSecret fun r => ?_
          split
          · exact runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..
          · cases hr2 : rTr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              exact runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k _) ..
    · exact runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k none) ..

private theorem runAdvIdealHedged_advQs_mono (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) (u0 : Bytes) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache usedRs usedSlots signed remRs remDs tbl advQs badR,
      u0 ∈ advQs →
      prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds A entries cache usedRs usedSlots signed remRs remDs tbl advQs badR)
        (fun st => u0 ∈ st.advQs) = 1
  | _, _, .output .., _, _, _, _, _, _, _, _, _, _, hmem => by
    simp [runAdvIdealHedged, prob_pure, ite_eq_left hmem]
  | _, _, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hmem => by
    rw [runAdvIdealHedged]
    split
    · exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ _ _ _ _ (List.mem_cons_of_mem u hmem)
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k v) _ _ _ _ _ _ _ _ _ _ (List.mem_cons_of_mem u hmem)
  | _, _, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hmem => by
    unfold runAdvIdealHedged
    split
    · cases remRs with
      | nil => exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ _ hmem
      | cons rTr restRs =>
        cases remDs with
        | nil => exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ _ hmem
        | cons d restDs =>
          rw [prob_bind, ← expect_const unifSecret 1]
          refine expect_congr unifSecret fun r => ?_
          split
          · exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ _ hmem
          · cases hr2 : rTr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k _) _ _ _ _ _ _ _ _ _ _ hmem
    · exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u0 (k none) _ _ _ _ _ _ _ _ _ _ hmem

/-- Coupling between `runAdvTraceHedged` and `runAdvIdealHedged` until `EvCtrBadR ∨ EvCtrBadSec`. -/
private theorem runAdvTraceHedged_coupled {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16)
    {Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {Ds : List (Vector UInt8 32)} (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (usedRs : List Bytes) (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      (∀ d ∈ remDs, d ∈ Ds) →
      (∀ kv ∈ signed, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      (∀ kv ∈ tbl, ¬ IsHiddenInput p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds kv.1) →
      prob (.bind (runAdvTraceHedged p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr maxCtr A
              entries usedRs signed remRs remDs tbl advQs) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
        (· = true) ≤
      prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds A
              entries cache usedRs usedSlots signed remRs remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure ⟨st, vr⟩)
        (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
          EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds o)
  | _, _, .output ctx msg sig, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, _, hsigned_nh, htbl_nh => by
    simp only [runAdvTraceHedged, runAdvIdealHedged]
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
  | _, _, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, hrem, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    by_cases hhid : IsHiddenInput p seed skSeed Y_pub Y_sec wctr Ds u
    · have hR1 : prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
              entries cache usedRs usedSlots signed remRs remDs tbl advQs false) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
              st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
          (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
            EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
        have hadv1 : prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries cache usedRs usedSlots signed remRs remDs tbl advQs false) (fun st => u ∈ st.advQs) = 1 := by
          rw [runAdvIdealHedged]
          split
          · exact runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u (k _) _ _ _ _ _ _ _ _ _ _ (List.mem_cons_self ..)
          · rw [prob_bind, ← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvIdealHedged_advQs_mono p seed Y_pub Y_exp wctr Ds u (k v) _ _ _ _ _ _ _ _ _ _ (List.mem_cons_self ..)
        have hge : prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
            entries cache usedRs usedSlots signed remRs remDs tbl advQs false) (fun st => u ∈ st.advQs) ≤
            prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (.hashQuery u k)
                entries cache usedRs usedSlots signed remRs remDs tbl advQs false) fun st =>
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
      rw [runAdvTraceHedged, runAdvIdealHedged, hdet_eq]
      cases totalLookup (detIdeal p seed Y_pub Y_exp wctr Ds signed) tbl u with
      | some v =>
        exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k v) entries cache usedRs usedSlots signed remRs remDs tbl (u :: advQs)
          hrem hsigned_nh htbl_nh
      | none =>
        rw [prob_bind, prob_bind]
        refine expect_le unifDigestVec fun v => ?_
        exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k v) entries cache usedRs usedSlots signed remRs remDs
          ((u, v) :: tbl) (u :: advQs) hrem hsigned_nh (fun kv hkv => by
            rcases List.mem_cons.mp hkv with rfl | hrest
            · exact hhid
            · exact htbl_nh kv hrest)
  | _, _, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, hrem, hsigned_nh, htbl_nh => by
    let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
    unfold runAdvTraceHedged runAdvIdealHedged
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases remRs with
      | nil =>
        exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k none) entries cache usedRs usedSlots signed [] remDs tbl advQs
          hrem hsigned_nh htbl_nh
      | cons rTr restRs =>
        cases remDs with
        | nil =>
          exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k none) entries cache usedRs usedSlots signed (rTr :: restRs) [] tbl advQs
            hrem hsigned_nh htbl_nh
        | cons d restDs =>
          rw [prob_bind, expect_bind, prob_bind, expect_bind]
          refine expect_le unifSecret fun r => ?_
          rw [← prob_bind, ← prob_bind]
          cases hhit : hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl with
          | true =>
            simp only [↓reduceIte]
            have hR1 : prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none)
                  entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true) fun st =>
                .bind (finishVerify p seed (pkRootY p Y_pub)
                  (detIdeal p seed Y_pub Y_exp wctr Ds st.signed)
                  st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
                (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
                  EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) = 1 := by
              have hbr1 := runAdvIdealHedged_badR_true p seed Y_pub Y_exp wctr Ds (k none)
                entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs
              have hge : prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none)
                  entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true) (fun st => st.badR = true) ≤
                  prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none)
                      entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true) fun st =>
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
              exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k none) entries ((ctx, msg, none) :: cache)
                (r :: usedRs) ((none, d) :: usedSlots) _ restRs restDs tbl advQs
                (fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd'))
                (hsigned_nh' none) htbl_nh
            | true =>
              simp only [↓reduceIte]
              have hd_mem : d ∈ Ds := hrem d (List.mem_cons_self ..)
              have hsign_eq := signY_depends_on_exp (Y_exp := Y_exp) (Y_hid := Y_hid) hv hpub hd_mem r (be rTr.1.length 4)
              rw [hsign_eq]
              exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k (some (signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList)))
                (⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList, d⟩ :: entries)
                ((ctx, msg, some (signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList)) :: cache)
                (r :: usedRs)
                ((some ⟨⟨ctx, msg, r, be rTr.1.length 4⟩, signY p Y_pub Y_exp wctr r (be rTr.1.length 4) d.toList, d⟩, d) :: usedSlots)
                _ restRs restDs tbl advQs
                (fun d' hd' => hrem d' (List.mem_cons_of_mem _ hd'))
                (hsigned_nh' (some d)) htbl_nh
    · simp only [hctx, ↓reduceIte]
      exact runAdvTraceHedged_coupled hv hseed hpub maxCtr (k none) entries cache usedRs usedSlots signed remRs remDs tbl advQs
        hrem hsigned_nh htbl_nh

private theorem signedCtrInv_cons_cache' {p : Params} {Y_pub : Adrs → Vector UInt8 32}
    {rejWots : List (Bytes × Vector UInt8 32)} {cache : List (Bytes × Bytes × Option SigParts)}
    {signed : List (Bytes × Vector UInt8 32)} (hinv : SignedCtrInv p Y_pub rejWots cache signed)
    (ctx msg : Bytes) (resOpt : Option SigParts) :
    SignedCtrInv p Y_pub rejWots ((ctx, msg, resOpt) :: cache) signed := fun kv hkv => by
  rcases hinv kv hkv with hrej | ⟨ctx', msg', r', ctr', hc', hr', hct', hlu, hu⟩
  · exact Or.inl hrej
  · right
    refine ⟨ctx', msg', r', ctr', hc', hr', hct', ?_, hu⟩
    unfold lookupCache at hlu ⊢
    simp only [List.find?_cons]
    cases (ctx == ctx' && msg == msg') <;> simp [hlu]

private theorem runAdvIdealHedged_inv {p : Params} (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32) (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entries : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (usedRs : List Bytes) (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) (badR : Bool),
      (∀ rTr ∈ remRs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false) →
      (badR = false →
        (usedSlots.map Prod.snd).reverse ++ remDs = Ds ∧
        (signed.map Prod.fst).Nodup ∧
        SignedCtrInv p Y_pub rejWots cache signed ∧
        SignedHedgedInv p Y_pub rejWots usedRs signed ∧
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
      prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds A entries cache usedRs usedSlots signed remRs remDs tbl advQs badR)
        (fun st => CtrIdealStateInv p Y_pub Y_exp wctr rejWots Ds (advQs.length + Q) st) = 1
  | Q, _, .output ctx msg sig, entries, cache, _, usedSlots, signed, _, remDs, tbl, advQs, badR, _, hinv => by
    simp only [runAdvIdealHedged, prob_pure]
    exact ite_eq_left ⟨Nat.le_add_right advQs.length Q, fun hb => by
      obtain ⟨h1, h2, h3, -, h4, h5, h6⟩ := hinv hb
      exact ⟨h1, h2, h3, h4, h5, h6⟩⟩
  | Q + 1, _, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hremR, hinv => by
    have hlen_eq : (u :: advQs).length + Q = advQs.length + (Q + 1) := by simp; omega
    rw [runAdvIdealHedged]
    split
    · rw [← hlen_eq]
      exact runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k _) entries cache usedRs usedSlots signed remRs remDs tbl (u :: advQs) badR hremR hinv
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      rw [← hlen_eq]
      exact runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k v) entries cache usedRs usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR hremR hinv
  | Q, q + 1, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hremR, hinv => by
    unfold runAdvIdealHedged
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte]
      cases remRs with
      | nil =>
        exact runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none) entries cache usedRs usedSlots signed [] remDs tbl advQs badR hremR hinv
      | cons rTr restRs =>
        cases remDs with
        | nil =>
          exact runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none) entries cache usedRs usedSlots signed (rTr :: restRs) [] tbl advQs badR hremR hinv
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
          cases hhit : hasHedgedHit (boundSeedY Y_pub) (pkRootY p Y_pub) ctx msg r usedRs tbl with
          | true =>
            simp only [↓reduceIte]
            exact runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none)
              entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true hrestR (fun h => by cases h)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnotR : usedRs.any (· == r) = false := by
              unfold hasHedgedHit at hhit
              exact (Bool.or_eq_false_iff.mp hhit).2
            cases hr2 : rTr.2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none)
                entries ((ctx, msg, none) :: cache) (r :: usedRs) ((none, d) :: usedSlots) _ restRs restDs tbl advQs badR hrestR fun hb => ?_
              obtain ⟨hDs, hndS, hsc, hsh, hslots, hent, hsigC⟩ := hinv hb
              have hndS' : ((addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 none signed).map Prod.fst).Nodup :=
                addCtrTrace_nodup (boundSeedY_length Y_pub) (pkRootY_length p Y_pub) hr_len hctx
                  0 rTr.1 none signed hndS (by simp; omega) (fun c' _ _ => signedHedgedInv_not_mem hrej hsh hctx hr_len hnotR c')
              refine ⟨by simpa [List.append_assoc] using hDs, hndS', ?_, ?_, ?_, ?_, ?_⟩
              · intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, hc, _⟩
                · exact signedCtrInv_cons_cache' hsc ctx msg none kv hs
                · exact Or.inr ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], hu⟩
                · cases hc
              · intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, hc, _⟩
                · exact signedHedgedInv_cons hsh r kv hs
                · exact Or.inr ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, List.mem_cons_self .., hu⟩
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
              refine runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k (some parts))
                (entry :: entries) ((ctx, msg, some parts) :: cache) (r :: usedRs) ((some entry, d) :: usedSlots)
                _ restRs restDs tbl advQs badR hrestR fun hb => ?_
              obtain ⟨hDs, hndS, hsc, hsh, hslots, hent, hsigC⟩ := hinv hb
              have hndS' : ((addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg 0 rTr.1 (some d) signed).map Prod.fst).Nodup :=
                addCtrTrace_nodup (boundSeedY_length Y_pub) (pkRootY_length p Y_pub) hr_len hctx
                  0 rTr.1 (some d) signed hndS (by simp; omega) (fun c' _ _ => signedHedgedInv_not_mem hrej hsh hctx hr_len hnotR c')
              refine ⟨by simpa [List.append_assoc] using hDs, hndS', ?_, ?_, ?_, ?_, ?_⟩
              · intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, _, rfl⟩
                · exact signedCtrInv_cons_cache' hsc ctx msg (some parts) kv hs
                · exact Or.inr ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], hu⟩
                · exact Or.inr ⟨ctx, msg, r, be (0 + rTr.1.length) 4, hctx, hr_len, be_length _ 4, by simp [lookupCache], rfl⟩
              · intro kv hkv
                rw [addCtrTrace_mem_iff] at hkv
                rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, _, rfl⟩
                · exact signedHedgedInv_cons hsh r kv hs
                · exact Or.inr ⟨ctx, msg, r, be (0 + i) 4, hctx, hr_len, be_length _ 4, List.mem_cons_self .., hu⟩
                · exact Or.inr ⟨ctx, msg, r, be (0 + rTr.1.length) 4, hctx, hr_len, be_length _ 4, List.mem_cons_self .., rfl⟩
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
      exact runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (k none) entries cache usedRs usedSlots signed remRs remDs tbl advQs badR hremR hinv

private theorem idealHedgedInner_inv {p : Params} (hv : p.Valid) {seed : Bytes} (hseed : seed.length = 16)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32))
    (hRs : ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
      ∀ v ∈ rTr.1, zeroOK p v.toList = false) :
    prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
      (CtrIdealOutcomeInv p seed Y_pub Y_exp wctr rejWots Ds Q) = 1 := by
  have hst := runAdvIdealHedged_inv seed Y_pub Y_exp wctr hrej hmax Ds (A (seed ++ pkRootY p Y_pub))
    [] [] [] [] rejWots Rs Ds [] [] false hRs
    (fun _ => ⟨by simp, hrej.1, fun kv hkv => Or.inl hkv, fun kv hkv => Or.inl hkv, by simp, by simp, fun kv hkv => Or.inl hkv⟩)
  simp only [List.length_nil, Nat.zero_add] at hst
  have hge : prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (A (seed ++ pkRootY p Y_pub))
        [] [] [] [] rejWots Rs Ds [] [] false)
      (CtrIdealStateInv p Y_pub Y_exp wctr rejWots Ds Q) ≤
    prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
      (CtrIdealOutcomeInv p seed Y_pub Y_exp wctr rejWots Ds Q) := by
    unfold idealHedgedInner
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

/-! ### Four event bounds on `idealHedgedInner` -/

private theorem prob_hasHedgedHit_le (seed' root ctx msg : Bytes) (usedRs : List Bytes)
    (tbl : List (Bytes × Vector UInt8 32)) :
    prob unifSecret (fun r => hasHedgedHit seed' root ctx msg r usedRs tbl = true) ≤
      ofFrac (tbl.length + usedRs.length) (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hor : prob unifSecret (fun r => hasHedgedHit seed' root ctx msg r usedRs tbl = true) ≤
      prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) +
      prob unifSecret (fun r => usedRs.any (· == r) = true) := by
    have hiff : ∀ r, hasHedgedHit seed' root ctx msg r usedRs tbl = true ↔
        (hasMsgHitInTbl seed' root ctx msg r tbl = true ∨ usedRs.any (· == r) = true) := fun r => by
      simp [hasHedgedHit]
    rw [prob_congr _ hiff]
    exact prob_or_le ..
  have h1 : prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) ≤
      ofFrac tbl.length (2 ^ 128) (Nat.two_pow_pos 128) := by
    have hsub : prob unifSecret (fun r => hasMsgHitInTbl seed' root ctx msg r tbl = true) ≤
        prob unifSecret (fun r => ∃ kv ∈ tbl, r = slice kv.1 28 16) := by
      refine prob_mono unifSecret fun r hhit => ?_
      unfold hasMsgHitInTbl at hhit
      rw [List.any_eq_true] at hhit
      obtain ⟨kv, hkv, hpred⟩ := hhit
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      exact ⟨kv, hkv, hpred.2.symm⟩
    refine le_trans hsub ?_
    have hub := prob_exists_list_le unifSecret tbl (fun kv r => r = slice kv.1 28 16)
      (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun kv _ => prob_unifSecret_eq_le (slice kv.1 28 16))
    refine le_trans hub ?_
    change ofFrac tbl.length 1 _ * ofFrac 1 (2 ^ 128) _ ≤ ofFrac tbl.length (2 ^ 128) _
    rw [mul_ofFrac, le_iff]; simp
  have h2 : prob unifSecret (fun r => usedRs.any (· == r) = true) ≤
      ofFrac usedRs.length (2 ^ 128) (Nat.two_pow_pos 128) := by
    have hsub : prob unifSecret (fun r => usedRs.any (· == r) = true) ≤
        prob unifSecret (fun r => ∃ r' ∈ usedRs, r = r') := by
      refine prob_mono unifSecret fun r hany => ?_
      rw [List.any_eq_true] at hany
      obtain ⟨r', hr', heq⟩ := hany
      simp only [beq_iff_eq] at heq
      exact ⟨r', hr', heq.symm⟩
    refine le_trans hsub ?_
    have hub := prob_exists_list_le unifSecret usedRs (fun r' r => r = r')
      (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun r' _ => prob_unifSecret_eq_le r')
    refine le_trans hub ?_
    change ofFrac usedRs.length 1 _ * ofFrac 1 (2 ^ 128) _ ≤ ofFrac usedRs.length (2 ^ 128) _
    rw [mul_ofFrac, le_iff]; simp
  refine le_trans hor (le_trans (add_le_add h1 h2) ?_)
  rw [add_ofFrac_same]; exact le_refl _

private theorem ofFrac_128_eq_129 (n : Nat) :
    ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) = ofFrac (2 * n) (2 ^ 129) (Nat.two_pow_pos 129) := by
  rw [NNQ.eq_iff]
  have hpow : 2 ^ 129 = 2 * 2 ^ 128 := by rw [Nat.pow_succ']
  rw [hpow, ← Nat.mul_assoc, Nat.mul_comm n 2]

private theorem hedgedBadR_step_arith (Q q u t : Nat) :
    2 * (t + Q) + 2 * u + (2 * q * (t + Q) + 2 * q * (u + 1) + q * (q - 1)) =
      2 * (q + 1) * (t + Q) + 2 * (q + 1) * u + (q + 1) * q := by
  have hq : 2 * q + q * (q - 1) = (q + 1) * q := by
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      have h1 : (q' + 1) * q' = q' * q' + q' := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (q' + 1 + 1) * (q' + 1) = (q' + 1) * q' + (q' + 1) + (q' + 1) := by
        rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      omega
  have hA : 2 * (q + 1) * (t + Q) = 2 * (t + Q) + 2 * q * (t + Q) := by
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_comm]
  have hB : 2 * q * (u + 1) = 2 * q * u + 2 * q := by
    rw [Nat.mul_succ]
  have hC : 2 * (q + 1) * u = 2 * u + 2 * q * u := by
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_comm]
  omega

private theorem runAdvIdealHedged_badR_le {p : Params} {seed : Bytes}
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32)) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (cache : List (Bytes × Bytes × Option SigParts)) (usedRs : List Bytes)
      (usedSlots : List (Option SignedEntry × Vector UInt8 32))
      (signed : List (Bytes × Vector UInt8 32))
      (remRs : List (List (Vector UInt8 32) × Bool)) (remDs : List (Vector UInt8 32))
      (tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      prob (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds A entries cache usedRs usedSlots signed remRs remDs tbl advQs false)
        (fun st => st.badR = true) ≤
      ofFrac (2 * q * (tbl.length + Q) + 2 * q * usedRs.length + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129)
  | _, _, .output .., _, _, _, _, _, _, _, _, _ => by
    simp only [runAdvIdealHedged, prob_pure]
    rw [ite_eq_right (by decide)]; exact zero_le _
  | Q + 1, q, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs => by
    rw [runAdvIdealHedged]
    split
    · refine le_trans (runAdvIdealHedged_badR_le Y_pub Y_exp wctr Ds (k _) entries cache usedRs usedSlots signed remRs remDs tbl (u :: advQs)) ?_
      rw [le_iff]; refine Nat.mul_le_mul_right _ ?_
      have h1 : 2 * q * (tbl.length + Q) ≤ 2 * q * (tbl.length + (Q + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · refine prob_bind_le unifDigestVec _ _ _ fun v => ?_
      refine le_trans (runAdvIdealHedged_badR_le Y_pub Y_exp wctr Ds (k v) entries cache usedRs usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs)) ?_
      simp only [List.length_cons]
      have heq : tbl.length + 1 + Q = tbl.length + (Q + 1) := by omega
      rw [heq]; exact le_refl _
  | Q, q + 1, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs => by
    let seed' := boundSeedY Y_pub
    let root := pkRootY p Y_pub
    let Bnext := ofFrac (2 * q * (tbl.length + Q) + 2 * q * (usedRs.length + 1) + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129)
    have hmon_next : ofFrac (2 * q * (tbl.length + Q) + 2 * q * usedRs.length + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) ≤
        ofFrac (2 * (q + 1) * (tbl.length + Q) + 2 * (q + 1) * usedRs.length + (q + 1) * q) (2 ^ 129) (Nat.two_pow_pos 129) := by
      rw [le_iff]; refine Nat.mul_le_mul_right _ ?_
      have h1 : 2 * q * (tbl.length + Q) ≤ 2 * (q + 1) * (tbl.length + Q) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * q * usedRs.length ≤ 2 * (q + 1) * usedRs.length :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : q * (q - 1) ≤ (q + 1) * q := by
        calc q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (by omega)
          _ ≤ (q + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    unfold runAdvIdealHedged
    by_cases hctx : ctx.length ≤ 255
    · simp only [hctx, ↓reduceIte, Nat.add_sub_cancel]
      cases remRs with
      | nil =>
        exact le_trans (runAdvIdealHedged_badR_le Y_pub Y_exp wctr Ds (k none) entries cache usedRs usedSlots signed [] remDs tbl advQs) hmon_next
      | cons rTr restRs =>
        cases remDs with
        | nil =>
          exact le_trans (runAdvIdealHedged_badR_le Y_pub Y_exp wctr Ds (k none) entries cache usedRs usedSlots signed (rTr :: restRs) [] tbl advQs) hmon_next
        | cons d restDs =>
          rw [prob_bind]
          have hpt : ∀ r : Bytes,
              prob (if hasHedgedHit seed' root ctx msg r usedRs tbl = true then
                  runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none) entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true
                else
                  let acc := if rTr.2 then some d else none
                  let signed' := addCtrTrace seed' root r ctx msg 0 rTr.1 acc signed
                  match acc with
                  | some d' =>
                    let ctr := be rTr.1.length 4
                    let parts := signY p Y_pub Y_exp wctr r ctr d'.toList
                    let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d'⟩
                    runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k (some parts))
                      (entry :: entries) ((ctx, msg, some parts) :: cache) (r :: usedRs)
                      ((some entry, d) :: usedSlots) signed' restRs restDs tbl advQs false
                  | none =>
                    runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k none)
                      entries ((ctx, msg, none) :: cache) (r :: usedRs)
                      ((none, d) :: usedSlots) signed' restRs restDs tbl advQs false)
                (fun st => st.badR = true) ≤
              @ite NNQ (hasHedgedHit seed' root ctx msg r usedRs tbl = true) (Classical.propDecidable _) 1 0 + Bnext := fun r => by
            cases hhit : hasHedgedHit seed' root ctx msg r usedRs tbl with
            | true =>
              simp only [↓reduceIte]
              have := add_le_add (le_refl (1 : NNQ)) (zero_le Bnext)
              rw [add_zero] at this
              exact le_trans (prob_le_one _ _) this
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h0B : Bnext ≤ 0 + Bnext := by rw [zero_add]; exact le_refl Bnext
              cases hr2 : rTr.2 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hrec := runAdvIdealHedged_badR_le (p := p) (seed := seed) Y_pub Y_exp wctr Ds
                  (k none) entries ((ctx, msg, none) :: cache) (r :: usedRs) ((none, d) :: usedSlots)
                  (addCtrTrace seed' root r ctx msg 0 rTr.1 none signed) restRs restDs tbl advQs
                simp only [List.length_cons] at hrec
                exact le_trans hrec h0B
              | true =>
                simp only [↓reduceIte]
                let ctr := be rTr.1.length 4
                let parts := signY p Y_pub Y_exp wctr r ctr d.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, d⟩
                have hrec := runAdvIdealHedged_badR_le (p := p) (seed := seed) Y_pub Y_exp wctr Ds
                  (k (some parts)) (entry :: entries) ((ctx, msg, some parts) :: cache) (r :: usedRs)
                  ((some entry, d) :: usedSlots)
                  (addCtrTrace seed' root r ctx msg 0 rTr.1 (some d) signed) restRs restDs tbl advQs
                simp only [List.length_cons] at hrec
                exact le_trans hrec h0B
          have hhit_le : prob unifSecret (fun r => hasHedgedHit seed' root ctx msg r usedRs tbl = true) ≤
              ofFrac (2 * (tbl.length + Q) + 2 * usedRs.length) (2 ^ 129) (Nat.two_pow_pos 129) := by
            refine le_trans (prob_hasHedgedHit_le seed' root ctx msg usedRs tbl) ?_
            rw [ofFrac_128_eq_129, le_iff]
            exact Nat.mul_le_mul_right _ (by omega)
          calc expect unifSecret _
              ≤ expect unifSecret (fun r =>
                  @ite NNQ (hasHedgedHit seed' root ctx msg r usedRs tbl = true) (Classical.propDecidable _) 1 0 + Bnext) :=
                expect_le unifSecret hpt
            _ = prob unifSecret (fun r => hasHedgedHit seed' root ctx msg r usedRs tbl = true) + Bnext := by
                rw [expect_add, expect_const]; rfl
            _ ≤ ofFrac (2 * (tbl.length + Q) + 2 * usedRs.length) (2 ^ 129) (Nat.two_pow_pos 129) + Bnext :=
                add_le_add hhit_le (le_refl Bnext)
            _ = ofFrac (2 * (tbl.length + Q) + 2 * usedRs.length +
                  (2 * q * (tbl.length + Q) + 2 * q * (usedRs.length + 1) + q * (q - 1))) (2 ^ 129) (Nat.two_pow_pos 129) :=
                add_ofFrac_same
            _ = ofFrac (2 * (q + 1) * (tbl.length + Q) + 2 * (q + 1) * usedRs.length + (q + 1) * q)
                  (2 ^ 129) (Nat.two_pow_pos 129) := by
                rw [hedgedBadR_step_arith]
    · simp only [hctx, ↓reduceIte, Nat.add_sub_cancel]
      exact le_trans (runAdvIdealHedged_badR_le Y_pub Y_exp wctr Ds (k none) entries cache usedRs usedSlots signed remRs remDs tbl advQs) hmon_next

private theorem prob_idealHedged_badR_le {p : Params} (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR ≤
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) := by
  unfold idealHedgedInner EvCtrBadR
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
  have h := runAdvIdealHedged_badR_le (p := p) (seed := seed) Y_pub Y_exp wctr Ds
    (A (seed ++ pkRootY p Y_pub)) [] [] [] [] rejWots Rs Ds [] []
  simp only [List.length_nil, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at h
  exact h

private theorem runAdvIdealHedged_fresh_event_le (p : Params) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (Ds : List (Vector UInt8 32))
    (E : Bytes → Vector UInt8 32 → Prop) (B : NNQ)
    (hE : ∀ u, prob unifDigestVec (fun v => E u v) ≤ B)
    (cont : CtrGameState → Dist CtrIdealOutcome) (ev : CtrIdealOutcome → Prop) (kB : NNQ)
    (hcont : ∀ st, (∀ kv ∈ st.tbl, ¬ E kv.1 kv.2) → prob (cont st) ev ≤ kB) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache usedRs usedSlots signed remRs remDs tbl advQs badR,
      (∀ kv ∈ tbl, ¬ E kv.1 kv.2) →
      prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds A entries cache usedRs usedSlots signed remRs remDs tbl advQs badR) cont) ev ≤
        ofNat Q * B + kB
  | Q, _, .output .., entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hnone => by
    simp only [runAdvIdealHedged, prob_bind, expect_pure]
    have h0 := add_le_add (zero_le (ofNat Q * B)) (le_refl kB)
    rw [zero_add] at h0
    exact le_trans (hcont _ hnone) h0
  | Q + 1, _, .hashQuery u k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hnone => by
    rw [runAdvIdealHedged]
    split
    · refine le_trans (runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
          (k _) entries cache usedRs usedSlots signed remRs remDs tbl (u :: advQs) badR hnone) ?_
      exact add_le_add (mul_le_mul_right B (ofNat_le (Nat.le_succ Q))) (le_refl kB)
    · rw [prob_bind]
      have hstep : ∀ v : Vector UInt8 32,
          prob (.bind (runAdvIdealHedged p seed Y_pub Y_exp wctr Ds (k v) entries cache usedRs usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR) cont) ev ≤
          @ite NNQ (E u v) (Classical.propDecidable _) 1 0 + (ofNat Q * B + kB) := fun v => by
        by_cases he : E u v
        · rw [ite_eq_left he]
          have h1 := add_le_add (le_refl (1 : NNQ)) (zero_le (ofNat Q * B + kB))
          rw [add_zero] at h1
          exact le_trans (prob_le_one _ _) h1
        · rw [ite_eq_right he, zero_add]
          exact runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
            (k v) entries cache usedRs usedSlots signed remRs remDs ((u, v) :: tbl) (u :: advQs) badR (fun kv hkv => by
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
  | Q, q + 1, .signQuery ctx msg k, entries, cache, usedRs, usedSlots, signed, remRs, remDs, tbl, advQs, badR, hnone => by
    unfold runAdvIdealHedged
    split
    · cases remRs with
      | nil =>
        exact runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
          (k none) entries cache usedRs usedSlots signed [] remDs tbl advQs badR hnone
      | cons rTr restRs =>
        cases remDs with
        | nil =>
          exact runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
            (k none) entries cache usedRs usedSlots signed (rTr :: restRs) [] tbl advQs badR hnone
        | cons d restDs =>
          rw [prob_bind, expect_bind, ← expect_const unifSecret (ofNat Q * B + kB)]
          refine expect_le unifSecret fun r => ?_
          rw [← prob_bind]
          split
          · exact runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
              (k none) entries cache (r :: usedRs) usedSlots signed restRs restDs tbl advQs true hnone
          · cases hr2 : rTr.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              exact runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
                (k _) _ _ _ _ _ restRs restDs tbl advQs badR hnone
    · exact runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds E B hE cont ev kB hcont
        (k none) entries cache usedRs usedSlots signed remRs remDs tbl advQs badR hnone

private theorem prob_idealHedged_targetCol_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp Y_hid : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
      (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) ≤
    ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
  let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
  let B := ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)
  have h := runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds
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
    (A (seed ++ pkRootY p Y_pub)) [] [] [] [] rejWots Rs Ds [] [] false (by simp)
  refine le_trans h ?_
  have hmul : ∀ n : Nat, ofNat n * B = ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) := fun n => by
    change ofFrac n 1 (by decide) * ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) = _
    rw [mul_ofFrac, eq_iff]; simp
  rw [hmul Q, hmul p.hashCalls, add_ofFrac_same]
  exact le_refl _

private theorem prob_idealHedged_forsHit_le {p : Params} (hv : p.Valid) (seed : Bytes)
    (Y_pub Y_exp : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) {Q q : Nat} (A : Bytes → Adv Q q)
    (Rs : List (List (Vector UInt8 32) × Bool)) (Ds : List (Vector UInt8 32)) :
    prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) ≤
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
  let opened := trOpened (Ds.map (digestToPair p))
  let B := fixedTranscriptProb p opened
  have hE : ∀ _ : Bytes, prob unifDigestVec (fun v => digestHit p opened v.toList = true) ≤ B :=
    fun _ => (prob_unifDigestVec_digestHit hv opened) ▸ le_refl B
  have h := runAdvIdealHedged_fresh_event_le p seed Y_pub Y_exp wctr Ds
    (fun _ v => digestHit p opened v.toList = true) B hE
    (fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
        (detIdeal p seed Y_pub Y_exp wctr Ds st.signed) st.ctx st.msg st.sig st.tbl) fun vr => .pure ⟨st, vr⟩)
    (EvCtrForsHit p Ds) B
    (fun st hnone => by
      rw [prob_bind_pure]
      exact finishVerify_fresh_pre_le p seed (pkRootY p Y_pub) _ st.ctx st.msg st.sig
        (fun _ v => digestHit p opened v.toList = true) B hE st.tbl hnone)
    (A (seed ++ pkRootY p Y_pub)) [] [] [] [] rejWots Rs Ds [] [] false (by simp)
  refine le_trans h ?_
  rw [ofNat_add, right_distrib]
  change ofNat Q * B + B ≤ ofNat Q * B + 1 * B
  rw [one_mul]; exact le_refl _

private theorem expect_idealHedged_badSec_le {p : Params} (hv : p.Valid) {seed : Bytes}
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
        prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
          (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) ≤
      ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
  dsimp only
  let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
  let dHid : Dist (Bytes × (Adrs → Vector UInt8 32)) :=
    .bind unifSecret fun skSeed => .bind (sampleMap hidList) fun Y_hid => .pure (skSeed, Y_hid)
  have hpack : expect unifSecret (fun skSeed =>
        expect (sampleMap hidList) fun Y_hid =>
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) =
      expect dHid (fun p0 =>
        prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
          (EvCtrBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds)) := rfl
  rw [hpack]
  have hswap : expect dHid (fun p0 =>
        prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
          (EvCtrBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds)) =
      expect (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (fun o =>
        prob dHid (fun p0 => EvCtrBadSec p seed p0.1 Y_pub (mergeSec p Y_pub Ds Y_exp p0.2) wctr Ds o)) := by
    unfold prob; exact expect_swap dHid (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) _
  rw [hswap]
  refine expect_le_of_prob_one (idealHedgedInner_inv hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs)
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

/-! ## Section 4: Main hedged SUF-CMA theorems -/

/-- **Hedged SUF-CMA bound for a fixed public table and rejected WOTS+C table**: draws a fresh
randomiser `R` at every signing query (no cache for repeated `(ctx, msg)`). -/
theorem rom_suf_cma_security_real_hedged_with_rej {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    (hpub : ValidPubTable p Y_pub wctr) {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRealHedgedWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) ≤
      ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  have hstep1 : prob (sufCmaGameRealHedgedWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) =
      expect (sampleRejTraces p maxCtr q) fun Rs =>
      expect (unifValidDigests p q) fun Ds =>
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) := by
    unfold sufCmaGameRealHedgedWithRej
    rw [prob_bind]
    have hinner : ∀ skSeed : Bytes,
        prob (.bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (A (seed ++ pkRootY p Y_pub))
              [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        expect (sampleRejTraces p maxCtr q) fun Rs =>
        expect (unifValidDigests p q) fun Ds =>
          prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) := fun skSeed => by
      rw [prob_bind]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      rw [prob_bind]
      have heq := runAdvRealHedged_eq_trace (skSeed := skSeed) (Y_sec := Y_sec) hv hseed hrej hmax
        (A (seed ++ pkRootY p Y_pub)) q (Nat.le_refl q) [] [] rejWots [] []
        (fun st => prob (.bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
          fun vr => .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true))
        (fun kv hkv => Or.inl hkv)
      rw [heq]
      refine expect_congr _ fun Rs => expect_congr _ fun Ds => ?_
      unfold traceHedgedInner
      exact (prob_bind ..).symm
    rw [expect_congr unifSecret hinner]
    have hs1 : ∀ skSeed : Bytes,
        (expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
         expect (sampleRejTraces p maxCtr q) fun Rs =>
         expect (unifValidDigests p q) fun Ds =>
           prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) =
        (expect (sampleRejTraces p maxCtr q) fun Rs =>
         expect (unifValidDigests p q) fun Ds =>
         expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
           prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) := fun skSeed => by
      rw [expect_swap]
      refine expect_congr (sampleRejTraces p maxCtr q) fun Rs => expect_swap ..
    rw [expect_congr unifSecret hs1, expect_swap]
    refine expect_congr (sampleRejTraces p maxCtr q) fun Rs => expect_swap ..
  rw [hstep1]
  have hinner_RsDs : ∀ Rs Ds,
      (∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false) →
      (∀ d ∈ Ds, zeroOK p d.toList = true) →
      expect unifSecret (fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) ≤
      ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
    intro Rs Ds hRs hDs_zero
    let expList := (secDomainAdrs p).filter (isExposedSec p Y_pub Ds)
    let hidList := (secDomainAdrs p).filter fun a => !isExposedSec p Y_pub Ds a
    have hsplit : expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) =
        expect (sampleMap expList) (fun Y_exp =>
          expect unifSecret fun skSeed =>
          expect (sampleMap hidList) fun Y_hid =>
            prob (traceHedgedInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true)) := by
      have h1 : expect unifSecret (fun skSeed =>
            expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
              prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) =
          expect unifSecret (fun skSeed =>
            expect (sampleMap expList) fun Y_exp =>
            expect (sampleMap hidList) fun Y_hid =>
              prob (traceHedgedInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true)) :=
        expect_congr unifSecret fun skSeed =>
          sampleMap_split (isExposedSec p Y_pub Ds) (secDomainAdrs p) _
      rw [h1, expect_swap]
    rw [hsplit]
    rw [← expect_const (sampleMap expList)
      (ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
       ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
       ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))))]
    refine expect_le (sampleMap expList) fun Y_exp => ?_
    have hpt_le : ∀ skSeed Y_hid,
        prob (traceHedgedInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true) ≤
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) := by
      intro skSeed Y_hid
      let Y_sec := mergeSec p Y_pub Ds Y_exp Y_hid
      have hc := runAdvTraceHedged_coupled (skSeed := skSeed) (Y_exp := Y_exp) (Y_hid := Y_hid)
        hv hseed hpub maxCtr (A (seed ++ pkRootY p Y_pub)) [] [] [] [] rejWots Rs Ds [] []
        (fun _ h => h) (fun kv hkv => validRejWots_not_hidden hv hseed hpub hrej hkv) (by simp)
      have hinv := idealHedgedInner_inv hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs
      have hmono : prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (fun o => (o.vr.ok = true ∧ isFreshForgery o.st.entries o.st.ctx o.st.msg o.st.sig = true) ∨
              EvCtrBadR o ∨ EvCtrBadSec p seed skSeed Y_pub Y_sec wctr Ds o) ≤
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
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
            prob (traceHedgedInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true)) ≤
        prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds)) +
        expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) +
        prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds) := by
      calc expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (traceHedgedInner p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr rejWots maxCtr A Rs Ds) (· = true))
          ≤ expect unifSecret (fun skSeed => expect (sampleMap hidList) fun Y_hid =>
              prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) EvCtrBadR +
              prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
                (EvCtrBadSec p seed skSeed Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid) wctr Ds) +
              prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
                (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid)) +
              prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds) (EvCtrForsHit p Ds)) :=
            expect_le unifSecret fun skSeed => expect_le (sampleMap hidList) fun Y_hid => hpt_le skSeed Y_hid
        _ = _ := by simp only [expect_add, expect_const]
    have hB1 := prob_idealHedged_badR_le (p := p) seed Y_pub Y_exp wctr rejWots A Rs Ds
    have hB2 := expect_idealHedged_badSec_le hv hseed Y_pub Y_exp wctr hrej hmax A Rs Ds hRs
    have hB3 : expect unifSecret (fun _ => expect (sampleMap hidList) fun Y_hid =>
          prob (idealHedgedInner p seed Y_pub Y_exp wctr rejWots A Rs Ds)
            (EvCtrTargetCol p Y_pub (mergeSec p Y_pub Ds Y_exp Y_hid))) ≤
        ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
      rw [← expect_const unifSecret (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      refine expect_le unifSecret fun _ => ?_
      rw [← expect_const (sampleMap hidList) (ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128))]
      exact expect_le (sampleMap hidList) fun Y_hid => prob_idealHedged_targetCol_le hv seed Y_pub Y_exp Y_hid wctr rejWots A Rs Ds
    have hB4 := prob_idealHedged_forsHit_le hv seed Y_pub Y_exp wctr rejWots A Rs Ds
    refine le_trans hsum_le (le_trans (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4) ?_)
    have hrearr :
        ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
          ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
          ofFrac (Q + p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) =
        ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
          ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) := by
      have hnum : Q + p.hashCalls + (Q + p.hashCalls) = 2 * Q + 2 * p.hashCalls := by omega
      rw [add_assoc, add_ofFrac_same, hnum, add_comm]
    rw [hrearr]; exact le_refl _
  have houter :
      (expect (sampleRejTraces p maxCtr q) fun Rs =>
       expect (unifValidDigests p q) fun Ds =>
       expect unifSecret fun skSeed =>
       expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
         prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true)) ≤
      expect (sampleRejTraces p maxCtr q) fun _ =>
      expect (unifValidDigests p q) fun Ds =>
        ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
        ofNat (Q + 1) * fixedTranscriptProb p (trOpened (Ds.map (digestToPair p))) := by
    rw [expect_sampleRejTraces_support hv maxCtr q _
      (fun Rs => if ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
          ∀ v ∈ rTr.1, zeroOK p v.toList = false then
        expect (unifValidDigests p q) fun Ds => expect unifSecret fun skSeed =>
        expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) else 0)
      (fun Rs _ hRs => (ite_eq_left hRs).symm)]
    refine expect_le (sampleRejTraces p maxCtr q) fun Rs => ?_
    by_cases hRs : ∀ rTr ∈ Rs, rTr.1.length ≤ maxCtr ∧ (rTr.2 = true → rTr.1.length < maxCtr) ∧
        ∀ v ∈ rTr.1, zeroOK p v.toList = false
    · rw [ite_eq_left hRs]
      rw [expect_unifValidDigests_support hv q _
        (fun Ds => if ∀ d ∈ Ds, zeroOK p d.toList = true then
          expect unifSecret fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (traceHedgedInner p seed skSeed Y_pub Y_sec wctr rejWots maxCtr A Rs Ds) (· = true) else 0)
        (fun Ds _ hz => (ite_eq_left hz).symm)]
      refine expect_le (unifValidDigests p q) fun Ds => ?_
      by_cases hz : ∀ d ∈ Ds, zeroOK p d.toList = true
      · rw [ite_eq_left hz]; exact hinner_RsDs Rs Ds hRs hz
      · rw [ite_eq_right hz]; exact zero_le _
    · rw [ite_eq_right hRs]; exact zero_le _
  refine le_trans houter ?_
  rw [expect_const, expect_add, expect_const, expect_mul_left, expect_unifValidDigests_fixedProb hv q]
  exact le_refl _

/-- **Uniform-oracle hedged SUF-CMA bound (general valid `p`)**: draws a fresh randomiser `R` at
every signing query (no cache for repeated `(ctx, msg)`). -/
theorem rom_suf_cma_security_uniform_pub_hedged {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  let B := ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  unfold sufCmaGameUniformPubHedged
  rw [prob_bind]
  refine expect_le_of_prob_one (prob_samplePubWithWotsCtr_valid hv hmaxW)
    (fun _ => prob_le_one _ _) (fun opt hopt => ?_)
  cases opt with
  | none =>
    rw [prob_pure, ite_eq_right (by decide)]
    exact zero_le B
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    exact rom_suf_cma_security_real_hedged_with_rej hv hseed hopt.1 hopt.2 hmaxM Q q A

private theorem ofFrac_scale_pow2' {n k a b : Nat} (h : a + k = b) :
    ofFrac n (2 ^ a) (Nat.two_pow_pos a) = ofFrac (2 ^ k * n) (2 ^ b) (Nat.two_pow_pos b) := by
  rw [NNQ.eq_iff, ← h, Nat.pow_add, Nat.mul_comm (2 ^ a) (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm n (2 ^ k)]

private theorem split_hedged_badR (Q q : Nat) :
    ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) =
      ofFrac (q * Q) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) := by
  rw [← add_ofFrac_same, ofFrac_128_eq_129 (q * Q), Nat.mul_assoc]

/-- **`B_SLH_DSA_128` hedged SUF-CMA bound (`q ≤ 2^34`, fresh `R` at every signing query, no cache)**:
`Pr[win] ≤ (9·Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^129`. -/
theorem B_SLH_DSA_128_suf_cma_uniform_pub_hedged_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (9 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * Q) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  refine le_trans (rom_suf_cma_security_uniform_pub_hedged hv hseed hmaxW hmaxM Q q A) ?_
  have hcap : epsBin q B_SLH_DSA_128.h B_SLH_DSA_128.a B_SLH_DSA_128.k B_SLH_DSA_128.z ≤
      ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) := B_SLH_DSA_128_fors_cap hq
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_left _ hcap)) ?_
  have hc : B_SLH_DSA_128.hashCalls = 430 := by decide
  rw [hc]
  have hleft : ofFrac (2 * Q + 2 * 430) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (8 * Q + 3440) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [ofFrac_scale_pow2' (k := 2) (b := 130) (by decide)]
    have hnum : 2 ^ 2 * (2 * Q + 2 * 430) = 8 * Q + 3440 := by omega
    rw [hnum]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  rw [hleft, hmul, split_hedged_badR]
  have hrearr : ∀ a b c d : NNQ, a + (b + c) + d = (a + d) + b + c := fun a b c d => by
    simp only [add_assoc]
    congr 1
    rw [add_comm b (c + d), add_assoc c d b, add_comm d b, ← add_assoc, add_comm c b, add_comm (b + c) d]
  rw [hrearr, add_ofFrac_same]
  have hnum : 8 * Q + 3440 + (Q + 1) = 9 * Q + 3441 := by omega
  rw [hnum]; exact le_refl _

/-- Touchard upper-bound form of `rom_suf_cma_security_uniform_pub_hedged`. -/
theorem rom_suf_cma_security_uniform_pub_hedged_touchard {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16) {maxWotsCtr maxMsgCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofNat (Q + 1) * epsTouchard q p.h p.a p.k p.z :=
  le_trans (rom_suf_cma_security_uniform_pub_hedged hv hseed hmaxW hmaxM Q q A)
    (add_le_add (le_refl _) (mul_le_mul_left _ (fors_binomial_le_touchard q p.h p.a p.k p.z)))

/-! ## Section 5: Full-outcome hedged game and non-vacuity (same message signed twice) -/

/-- Full-outcome version of `sufCmaGameRealHedgedWithRej`, returning `(skSeed, Y_sec, st, vr)`. -/
def sufCmaGameRealHedgedWithRejFull (p : Params) (seed : Bytes) (Y_pub : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (rejWots : List (Bytes × Vector UInt8 32))
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) :
    Dist (Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome) :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (A pk) [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (skSeed, Y_sec, st, vr)

/-- Full-outcome version of `sufCmaGameUniformPubHedged`. -/
def sufCmaGameUniformPubHedgedFull (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    Dist (Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome)) :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure none
    | some (Y_pub, wctr, rejWots) =>
      .bind (sufCmaGameRealHedgedWithRejFull p seed Y_pub wctr rejWots maxMsgCtr Q q A) fun r =>
      .pure (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2))

/-- `sufCmaGameUniformPubHedged` is the exact win-bit projection of `sufCmaGameUniformPubHedgedFull`. -/
theorem sufCmaGameUniformPubHedged_eq_full (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) =
      prob (sufCmaGameUniformPubHedgedFull p seed maxWotsCtr maxMsgCtr Q q A)
        (fun
          | none => False
          | some (_, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true) := by
  unfold sufCmaGameUniformPubHedged sufCmaGameUniformPubHedgedFull
  rw [prob_bind, prob_bind]
  refine expect_congr (samplePubWithWotsCtr p maxWotsCtr) fun opt => ?_
  cases opt with
  | none =>
    simp only [prob_pure]
    rw [ite_eq_right (by decide), ite_eq_right (fun h : False => h)]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    unfold sufCmaGameRealHedgedWithRej sufCmaGameRealHedgedWithRejFull
    simp only [prob_bind]
    refine expect_congr unifSecret fun skSeed =>
      expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec =>
      expect_congr _ fun st =>
      expect_congr _ fun vr => ?_
    simp only [prob_pure, expect_pure]
    by_cases h : vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true
    · have h' : (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) = true := by
        simp [h.1, h.2]
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ ((vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig) = true) := by
        rw [Bool.and_eq_true]; exact h
      rw [ite_eq_right h', ite_eq_right h]

/-- Adversary that requests two hedged signatures on the same `(ctx, msg)` and outputs the second. -/
def signTwiceAdv (ctx msg : Bytes) : Adv 0 2 :=
  .signQuery ctx msg fun _ =>
  .signQuery ctx msg fun res =>
    .output ctx msg (match res with | some s => s.bytes | none => [])

private theorem prob_add_not_eq_one {α : Type} (d : Dist α) (P : α → Prop) :
    prob d P + prob d (fun a => ¬ P a) = 1 := by
  unfold prob
  rw [← expect_add]
  refine (expect_congr d fun a => ?_).trans (expect_const d 1)
  by_cases h : P a
  · rw [ite_eq_left h, ite_eq_right (fun hn : ¬ P a => hn h), add_zero]
  · rw [ite_eq_right h, ite_eq_left h, zero_add]

private theorem sigParts_bytes_take16 {s : SigParts} (hr : s.r.length = 16) :
    s.bytes.take 16 = s.r := by
  unfold SigParts.bytes
  rw [List.append_assoc, List.append_assoc, List.take_left' hr]

private def SignTwiceDistinct (ctx msg : Bytes) (st : CtrGameState) : Prop :=
  ∃ e2 e1, st.entries = [e2, e1] ∧
    e1.record.ctx = ctx ∧ e1.record.msg = msg ∧
    e2.record.ctx = ctx ∧ e2.record.msg = msg ∧
    e1.record.r ≠ e2.record.r ∧ e1.parts.bytes ≠ e2.parts.bytes

private theorem signY_r (p : Params) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes) (r ctr dg : Bytes) :
    (signY p Y_pub Y_sec wctr r ctr dg).r = r := rfl

private theorem prob_pure_not_signTwiceDistinct {ctx msg r1 r2 : Bytes}
    (hr1 : r1.length = 16) (hr2 : r2.length = 16) (hneq : r2 ≠ r1)
    (e1 e2 : SignedEntry) (he1c : e1.record.ctx = ctx) (he1m : e1.record.msg = msg)
    (he1r : e1.record.r = r1) (he1pr : e1.parts.r = r1)
    (he2c : e2.record.ctx = ctx) (he2m : e2.record.msg = msg)
    (he2r : e2.record.r = r2) (he2pr : e2.parts.r = r2)
    (sig : Bytes) (signed : List (Bytes × Vector UInt8 32)) :
    prob (Dist.pure ⟨ctx, msg, sig, [e2, e1], [], [], [], signed, [], [], false⟩)
      (fun st => ¬ SignTwiceDistinct ctx msg st) = 0 := by
  rw [prob_pure]
  have hgood : SignTwiceDistinct ctx msg ⟨ctx, msg, sig, [e2, e1], [], [], [], signed, [], [], false⟩ := by
    refine ⟨e2, e1, rfl, he1c, he1m, he2c, he2m, ?_, ?_⟩
    · rw [he1r, he2r]; exact Ne.symm hneq
    · intro hbeq
      have ht1 : e1.parts.bytes.take 16 = r1 := by
        have := sigParts_bytes_take16 (s := e1.parts) (he1pr.symm ▸ hr1)
        rwa [he1pr] at this
      have ht2 : e2.parts.bytes.take 16 = r2 := by
        have := sigParts_bytes_take16 (s := e2.parts) (he2pr.symm ▸ hr2)
        rwa [he2pr] at this
      have htake := congrArg (List.take 16) hbeq
      rw [ht1, ht2] at htake
      exact hneq htake.symm
  exact ite_eq_right (fun hn => hn hgood)

private theorem prob_signTwice_step2_not_distinct_le {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    {ctx msg r1 : Bytes} (hctx : ctx.length ≤ 255) (hr1 : r1.length = 16)
    (entry1 : SignedEntry) (he1c : entry1.record.ctx = ctx) (he1m : entry1.record.msg = msg)
    (he1r : entry1.record.r = r1) (he1pr : entry1.parts.r = r1)
    (signed1 : List (Bytes × Vector UInt8 32))
    (hinv1 : SignedHedgedInv p Y_pub rejWots [r1] signed1) :
    prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
        ((.signQuery ctx msg fun res => .output ctx msg (match res with | some s => s.bytes | none => [])) : Adv 0 1)
        [entry1] signed1 [] [])
      (fun st => ¬ SignTwiceDistinct ctx msg st) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
      prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) := by
  rw [runAdvRealHedged]; dsimp only; rw [ite_eq_left hctx, prob_bind]
  have hstep2 : ∀ r2 : Bytes, r2.length = 16 →
      prob (.bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r2 ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr signed1) fun res =>
        match res.1 with
        | some (ctr, v) =>
          let parts := signY p Y_pub Y_sec wctr r2 ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, r2, ctr⟩, parts, v⟩
          runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr ((.output ctx msg parts.bytes) : Adv 0 0)
            [entry, entry1] res.2 [] []
        | none =>
          runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr ((.output ctx msg []) : Adv 0 0)
            [entry1] res.2 [] []) (fun st => ¬ SignTwiceDistinct ctx msg st) ≤
      @ite NNQ (r2 = r1) (Classical.propDecidable _) 1 0 +
        prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) := fun r2 hr2 => by
    by_cases hreq : r2 = r1
    · rw [ite_eq_left hreq]
      exact le_trans (prob_le_one _ _) (le_add_right 1 _)
    · rw [ite_eq_right hreq, zero_add]
      have hnotR : ([r1].any (· == r2)) = false := by
        simp [beq_false_of_ne (Ne.symm hreq)]
      have hfresh2 : ∀ c < maxCtr,
          totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed1) []
            (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r2 ctx msg (be c 4)) = none :=
        fun c _ => signedHedgedInv_lookup_none hseed hrej hinv1 hctx hr2
          (by simp [hasHedgedHit, hasMsgHitInTbl, hnotR]) c
      rw [prob_bind]
      change expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r2 ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr signed1) _ ≤ _
      rw [searchMsgCtr_eq_rej_valid hv (pkRootY_length p Y_pub) hr2 hctx hmax [] signed1 hfresh2]
      change expect (sampleRejTrace p maxCtr) _ ≤
        expect (sampleRejTrace p maxCtr) (fun rTr => @ite NNQ (rTr.2 = false) (Classical.propDecidable _) 1 0)
      refine expect_le (sampleRejTrace p maxCtr) fun rTr2 => ?_
      cases hr2b : rTr2.2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_trans (expect_le (unifValidDigest p) fun _ => prob_le_one _ _) (by rw [expect_const]; exact le_refl 1)
      | true =>
        simp only [↓reduceIte, Bool.true_eq_false, Option.map_some]
        have hz : expect (unifValidDigest p) (fun d2 =>
            prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              ((.output ctx msg (signY p Y_pub Y_sec wctr r2 (be rTr2.1.length 4) d2.toList).bytes) : Adv 0 0)
              [⟨⟨ctx, msg, r2, be rTr2.1.length 4⟩, signY p Y_pub Y_sec wctr r2 (be rTr2.1.length 4) d2.toList, d2⟩, entry1]
              (addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r2 ctx msg 0 rTr2.1 (some d2) signed1) [] [])
              (fun st => ¬ SignTwiceDistinct ctx msg st)) = 0 := by
          refine (expect_congr (unifValidDigest p) fun d2 => ?_).trans (expect_zero _)
          exact prob_pure_not_signTwiceDistinct hr1 hr2 hreq entry1 _ he1c he1m he1r he1pr
            rfl rfl rfl (signY_r ..) _ _
        rw [hz]; exact le_refl 0
  calc expect unifSecret _
      ≤ expect unifSecret (fun r2 =>
          @ite NNQ (r2 = r1) (Classical.propDecidable _) 1 0 +
            prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false)) := by
        unfold unifSecret; simp only [expect_bind, expect_pure]
        exact expect_le _ fun N2 => hstep2 (be N2.val 16) (be_length N2.val 16)
    _ = prob unifSecret (fun r2 => r2 = r1) + prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) := by
        rw [expect_add, expect_const]; rfl
    _ ≤ ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) + prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) :=
        add_le_add (prob_unifSecret_eq_le r1) (le_refl _)

private theorem prob_signTwice_not_distinct_le {p : Params} (hv : p.Valid) {seed skSeed : Bytes}
    (hseed : seed.length = 16) {Y_pub Y_sec : Adrs → Vector UInt8 32}
    {wctr : Nat → Nat → Bytes → Bytes} {rejWots : List (Bytes × Vector UInt8 32)}
    (hrej : ValidRejWots p Y_pub wctr rejWots) {maxCtr : Nat} (hmax : maxCtr ≤ 2 ^ 32)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (signTwiceAdv ctx msg) [] rejWots [] [])
      (fun st => ¬ SignTwiceDistinct ctx msg st) ≤
      prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) +
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
      prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) := by
  let B := prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) +
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
      prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false)
  unfold signTwiceAdv
  rw [runAdvRealHedged]; dsimp only; rw [ite_eq_left hctx, prob_bind]
  unfold unifSecret; simp only [expect_bind, expect_pure]
  change _ ≤ B
  rw [← expect_const (.unif (2 ^ 128) (Nat.two_pow_pos 128)) B]
  refine expect_le _ fun N1 => ?_
  let r1 := be N1.val 16
  have hr1 : r1.length = 16 := be_length N1.val 16
  have hinv0 : SignedHedgedInv p Y_pub rejWots [] rejWots := fun kv hkv => Or.inl hkv
  have hfresh1 : ∀ c < maxCtr,
      totalLookup (detReal p seed skSeed Y_pub Y_sec wctr rejWots) []
        (msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r1 ctx msg (be c 4)) = none :=
    fun c _ => signedHedgedInv_lookup_none hseed hrej hinv0 hctx hr1 (by simp [hasHedgedHit, hasMsgHitInTbl]) c
  rw [prob_bind]
  change expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r1 ctx msg
      (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr rejWots) _ ≤ B
  rw [searchMsgCtr_eq_rej_valid hv (pkRootY_length p Y_pub) hr1 hctx hmax [] rejWots hfresh1]
  have hstep1 : ∀ rTr1 : List (Vector UInt8 32) × Bool,
      expect (unifValidDigest p) (fun d1 =>
        let acc1 := if rTr1.2 then some d1 else none
        let signed1 := addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r1 ctx msg 0 rTr1.1 acc1 rejWots
        prob (match acc1.map (fun v => (be rTr1.1.length 4, v)) with
          | some (ctr, v) =>
            let parts := signY p Y_pub Y_sec wctr r1 ctr v.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r1, ctr⟩, parts, v⟩
            runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              ((.signQuery ctx msg fun res => .output ctx msg (match res with | some s => s.bytes | none => [])) : Adv 0 1)
              [entry] signed1 [] []
          | none =>
            runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              ((.signQuery ctx msg fun res => .output ctx msg (match res with | some s => s.bytes | none => [])) : Adv 0 1)
              [] signed1 [] [])
          (fun st => ¬ SignTwiceDistinct ctx msg st)) ≤
      @ite NNQ (rTr1.2 = false) (Classical.propDecidable _) 1 0 +
        (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
         prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false)) := fun rTr1 => by
    cases hr1b : rTr1.2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
      have h1 : (1 : NNQ) ≤ 1 + (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
          prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false)) :=
        le_add_right 1 _
      rw [← expect_const (unifValidDigest p) (1 + _)]
      exact expect_le (unifValidDigest p) fun _ => le_trans (prob_le_one _ _) h1
    | true =>
      simp only [↓reduceIte, Option.map_some, Bool.true_eq_false, zero_add]
      rw [← expect_const (unifValidDigest p)
        (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) + prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false))]
      refine expect_le (unifValidDigest p) fun d1 => ?_
      have hinv1 : SignedHedgedInv p Y_pub rejWots [r1]
          (addCtrTrace (boundSeedY Y_pub) (pkRootY p Y_pub) r1 ctx msg 0 rTr1.1 (some d1) rejWots) := fun kv hkv => by
        rw [addCtrTrace_mem_iff] at hkv
        rcases hkv with hs | ⟨i, _, _, hu⟩ | ⟨_, _, rfl⟩
        · exact Or.inl hs
        · exact Or.inr ⟨ctx, msg, r1, be (0 + i) 4, hctx, hr1, be_length _ 4, List.mem_cons_self .., hu⟩
        · exact Or.inr ⟨ctx, msg, r1, be (0 + rTr1.1.length) 4, hctx, hr1, be_length _ 4, List.mem_cons_self .., rfl⟩
      exact prob_signTwice_step2_not_distinct_le hv hseed hrej hmax hctx hr1
        ⟨⟨ctx, msg, r1, be rTr1.1.length 4⟩, signY p Y_pub Y_sec wctr r1 (be rTr1.1.length 4) d1.toList, d1⟩
        rfl rfl rfl (signY_r ..) _ hinv1
  calc expect (sampleRejTrace p maxCtr) _
      ≤ expect (sampleRejTrace p maxCtr) (fun rTr1 =>
          @ite NNQ (rTr1.2 = false) (Classical.propDecidable _) 1 0 +
            (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
             prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false))) :=
        expect_le (sampleRejTrace p maxCtr) hstep1
    _ = prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false) +
          (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
           prob (sampleRejTrace p maxCtr) (fun rTr => rTr.2 = false)) := by
        rw [expect_add, expect_const]; rfl
    _ = B := by rw [← add_assoc]

/-- Non-vacuity and absence of caching for `B_SLH_DSA_128` at `maxWotsCtr = maxMsgCtr = 2^32`:
requesting two hedged signatures on the same `(ctx, msg)` (`ctx.length ≤ 255`) yields two
signatures with distinct randomisers and distinct byte strings with probability at least
`1 − 1 / 2^127`. -/
theorem B_SLH_DSA_128_hedged_sign_twice_distinct_ge {seed : Bytes} (hseed : seed.length = 16)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 2
          (fun _ => signTwiceAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, st, _) =>
            ∃ e2 e1, st.entries = [e2, e1] ∧
              e1.record.ctx = ctx ∧ e1.record.msg = msg ∧
              e2.record.ctx = ctx ∧ e2.record.msg = msg ∧
              e1.record.r ≠ e2.record.r ∧ e1.parts.bytes ≠ e2.parts.bytes) +
      ofFrac 1 (2 ^ 127) (Nat.two_pow_pos 127) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  let P : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome) → Prop := fun
    | none => False
    | some (_, _, _, _, st, _) =>
      ∃ e2 e1, st.entries = [e2, e1] ∧
        e1.record.ctx = ctx ∧ e1.record.msg = msg ∧
        e2.record.ctx = ctx ∧ e2.record.msg = msg ∧
        e1.record.r ≠ e2.record.r ∧ e1.parts.bytes ≠ e2.parts.bytes
  have hcomp := prob_add_not_eq_one
    (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 2 (fun _ => signTwiceAdv ctx msg)) P
  suffices hnot : prob (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 2
      (fun _ => signTwiceAdv ctx msg)) (fun x => ¬ P x) ≤ ofFrac 1 (2 ^ 127) (Nat.two_pow_pos 127) by
    rw [← hcomp]
    exact add_le_add (le_refl _) hnot
  let Binner := prob (sampleRejTrace B_SLH_DSA_128 (2 ^ 32)) (fun rTr => rTr.2 = false) +
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
      prob (sampleRejTrace B_SLH_DSA_128 (2 ^ 32)) (fun rTr => rTr.2 = false)
  let V : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → Prop := fun
    | none => True
    | some (Y_pub, wctr, rejWots) => ValidPubTable B_SLH_DSA_128 Y_pub wctr ∧ ValidRejWots B_SLH_DSA_128 Y_pub wctr rejWots
  have hval : prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) V = 1 :=
    prob_samplePubWithWotsCtr_valid hv (Nat.le_refl (2 ^ 32))
  have hn0 : prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (fun opt => ¬ V opt) = 0 :=
    prob_not_eq_zero hval
  have hpub_split : prob (sufCmaGameUniformPubHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 2
      (fun _ => signTwiceAdv ctx msg)) (fun x => ¬ P x) ≤
      prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (·.isNone = true) + Binner := by
    unfold sufCmaGameUniformPubHedgedFull
    rw [prob_bind]
    have hpt : ∀ opt,
        prob (match opt with
          | none => .pure none
          | some (Y_pub, wctr, rejWots) =>
            .bind (sufCmaGameRealHedgedWithRejFull B_SLH_DSA_128 seed Y_pub wctr rejWots (2 ^ 32) 0 2
              (fun _ => signTwiceAdv ctx msg)) fun r =>
            .pure (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2))) (fun x => ¬ P x) ≤
        @ite NNQ (opt.isNone = true) (Classical.propDecidable _) 1 0 + Binner +
          @ite NNQ (¬ V opt) (Classical.propDecidable _) 1 0 := fun opt => by
      cases opt with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte, prob_pure]
        have h1 : (1 : NNQ) ≤ 1 + Binner + @ite NNQ (¬ V none) (Classical.propDecidable _) 1 0 :=
          le_trans (le_add_right 1 Binner) (le_add_right _ _)
        exact le_trans (by rw [ite_eq_left (fun h : False => h)]; exact le_refl 1) h1
      | some triple =>
        rcases triple with ⟨Y_pub, wctr, rejWots⟩
        by_cases hvopt : V (some (Y_pub, wctr, rejWots))
        · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [ite_eq_right (fun hn : ¬ V (some (Y_pub, wctr, rejWots)) => hn hvopt), add_zero]
          rw [prob_bind_pure]
          unfold sufCmaGameRealHedgedWithRejFull
          refine prob_bind_le unifSecret _ _ Binner fun skSeed =>
            prob_bind_le (sampleMap (secDomainAdrs B_SLH_DSA_128)) _ _ Binner fun Y_sec => ?_
          rw [prob_bind]
          have hfin : ∀ st : CtrGameState,
              prob (.bind (finishVerify B_SLH_DSA_128 seed (pkRootY B_SLH_DSA_128 Y_pub)
                (detReal B_SLH_DSA_128 seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (skSeed, Y_sec, st, vr))
                (fun r => ¬ P (some (Y_pub, wctr, r.1, r.2.1, r.2.2.1, r.2.2.2))) =
              @ite NNQ (¬ (∃ e2 e1, st.entries = [e2, e1] ∧
                e1.record.ctx = ctx ∧ e1.record.msg = msg ∧
                e2.record.ctx = ctx ∧ e2.record.msg = msg ∧
                e1.record.r ≠ e2.record.r ∧ e1.parts.bytes ≠ e2.parts.bytes))
                (Classical.propDecidable _) 1 0 := fun st => by
            rw [prob_bind_pure]; unfold prob
            by_cases hst : ¬ (∃ e2 e1, st.entries = [e2, e1] ∧
                e1.record.ctx = ctx ∧ e1.record.msg = msg ∧
                e2.record.ctx = ctx ∧ e2.record.msg = msg ∧
                e1.record.r ≠ e2.record.r ∧ e1.parts.bytes ≠ e2.parts.bytes)
            · rw [ite_eq_left hst]
              exact (expect_congr _ fun _ => ite_eq_left hst).trans (expect_const _ 1)
            · rw [ite_eq_right hst]
              exact (expect_congr _ fun _ => ite_eq_right hst).trans (expect_zero _)
          rw [expect_congr _ hfin]
          exact prob_signTwice_not_distinct_le hv hseed hvopt.2 (Nat.le_refl _) hctx
        · rw [ite_eq_left hvopt]
          have h1 : (1 : NNQ) ≤ @ite NNQ ((some (Y_pub, wctr, rejWots)).isNone = true) (Classical.propDecidable _) 1 0 + Binner + 1 := by
            have := add_le_add (zero_le (@ite NNQ ((some (Y_pub, wctr, rejWots)).isNone = true) (Classical.propDecidable _) 1 0 + Binner)) (le_refl (1 : NNQ))
            rwa [zero_add] at this
          exact le_trans (prob_le_one _ _) h1
    calc expect (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) _
        ≤ expect (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (fun opt =>
            @ite NNQ (opt.isNone = true) (Classical.propDecidable _) 1 0 + Binner +
              @ite NNQ (¬ V opt) (Classical.propDecidable _) 1 0) := expect_le _ hpt
      _ = prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (·.isNone = true) + Binner +
            prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (fun opt => ¬ V opt) := by
          simp only [expect_add, expect_const]; rfl
      _ = prob (samplePubWithWotsCtr B_SLH_DSA_128 (2 ^ 32)) (·.isNone = true) + Binner := by
          rw [hn0, add_zero]
  refine le_trans hpub_split ?_
  have hw := B_SLH_DSA_128_wots_search_fail_le
  have hm := B_SLH_DSA_128_msg_ctr_one_fail_le
  have hBinner : Binner ≤
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) +
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) :=
    add_le_add (add_le_add hm (le_refl _)) hm
  refine le_trans (add_le_add hw hBinner) ?_
  have hmono : ∀ a b : Nat, b ≤ a →
      ofFrac 1 (2 ^ a) (Nat.two_pow_pos a) ≤ ofFrac 1 (2 ^ b) (Nat.two_pow_pos b) := fun a b hba => by
    rw [le_iff]; simp only [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) hba
  have h1 : ofFrac 1 (2 ^ 16348) (Nat.two_pow_pos 16348) ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
    hmono 16348 130 (by decide)
  have h2 : ofFrac 1 (2 ^ 8192) (Nat.two_pow_pos 8192) ≤ ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) :=
    hmono 8192 130 (by decide)
  have h3 : ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) = ofFrac 4 (2 ^ 130) (Nat.two_pow_pos 130) :=
    ofFrac_scale_pow2' (k := 2) (b := 130) (by decide)
  have h4 : ofFrac 1 (2 ^ 127) (Nat.two_pow_pos 127) = ofFrac 8 (2 ^ 130) (Nat.two_pow_pos 130) :=
    ofFrac_scale_pow2' (k := 3) (b := 130) (by decide)
  refine le_trans (add_le_add h1 (add_le_add (add_le_add h2 (le_refl _)) h2)) ?_
  rw [h3, h4, add_ofFrac_same, add_ofFrac_same, add_ofFrac_same, le_iff]
  exact Nat.mul_le_mul_right _ (by decide)

end Security
end BSlhDsa128
