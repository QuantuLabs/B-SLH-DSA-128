import BSlhDsa128.Theorems.WotsForgery
import BSlhDsa128.Theorems.Digest

/-! # Deterministic SUF-CMA forgery extraction

For every hash interpretation (`BSlhDsa128.HashModel`), every valid parameter set (`d = 1` or `d = 2`, mixed
quaternary/binary arity, folded tree tops, counter-last message digest), every key and valid signing
transcript, if `BSlhDsa128.verify` accepts `(ctx*, msg*, sig*)` and `(ctx*, msg*, sig*)` is not equal to any
signed `(e.ctx, e.msg, sig_e)` in the transcript (strong unforgeability), then one of four concrete
events holds:

- `TargetCollision`: a same-address `Trunc16` collision (`x ≠ y`, `trunc(seed ∥ a ∥ x) = trunc(seed ∥ a ∥ y)`)
  at an address `a` in `Adrs.InDomain p` (types 0, 1, 2, 3, or 5), where `seed ∥ a ∥ x` appears in the
  verification transcript `verifyT.log` and `y` is the unique honest payload at `a` determined by the key.
- `WotsPreimage`: an honest WOTS+C chain value strictly below the signer's published position (for a signed
  WOTS key) or strictly below `w − 1` (for an unused WOTS key), queried in `verifyT.log`.
- `ForsPreimage`: an honest FORS secret value for a leaf `(idx*, i, x)` never opened by the transcript,
  queried in `verifyT.log`.
- `ForsSubsetHit`: the forgery's Type-6 message digest input differs from every signed Type-6 input in
  the transcript, its `z` zero-bits test passes, and every FORS index it selects at `idx*` was already
  opened at that same hypertree leaf `idx*` in the transcript.

With the counter-last message digest layout (`msgInput_inj`) and deterministic WOTS+C counters, there is
no extra message-digest event beyond `ForsSubsetHit`. -/

namespace BSlhDsa128
namespace Security

/-! ## Helper lemmas on bits, bytes, slices, and lists -/

private theorem ofBits_lt : ∀ {bs : List Nat}, (∀ b ∈ bs, b < 2) → ofBits bs < 2 ^ bs.length
  | [], _ => by simp [ofBits]
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    have hr := ofBits_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hb01 : b = 0 ∨ b = 1 := by omega
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    rcases hb01 with rfl | rfl <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] <;> omega

private theorem ofBits_inj : ∀ {xs ys : List Nat}, xs.length = ys.length →
    (∀ b ∈ xs, b < 2) → (∀ b ∈ ys, b < 2) → ofBits xs = ofBits ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _, [], hl, _, _, _ => absurd hl (by simp)
  | x :: xs, y :: ys, hl, hx, hy, h => by
    have hl' : xs.length = ys.length := by simpa using hl
    have hx0 := hx x (List.mem_cons_self ..)
    have hy0 := hy y (List.mem_cons_self ..)
    have hxs := ofBits_lt (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    have hys := ofBits_lt (fun b hb => hy b (List.mem_cons_of_mem _ hb))
    rw [hl'] at hxs
    simp only [ofBits, hl'] at h
    have hxy : x = y := by
      have hx01 : x = 0 ∨ x = 1 := by omega
      have hy01 : y = 0 ∨ y = 1 := by omega
      rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
      · rfl
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] at h; omega
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] at h; omega
      · rfl
    subst hxy
    have hrest : ofBits xs = ofBits ys := by omega
    rw [ofBits_inj hl' (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      (fun b hb => hy b (List.mem_cons_of_mem _ hb)) hrest]

private theorem bit_lt_two (d : Bytes) (i : Nat) : bit d i < 2 :=
  Nat.mod_lt _ (by decide)

private theorem toNat_inj : ∀ {xs ys : Bytes}, xs.length = ys.length → toNat xs = toNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)
  | x :: xs, y :: ys, hl, h => by
    have hl' : xs.length = ys.length := by simpa using hl
    have hxs := toNat_lt xs
    have hys := toNat_lt ys
    simp only [toNat, hl'] at h
    have hxy : x.toNat = y.toNat := by
      have hpos : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
      have h1 : (x.toNat * 256 ^ ys.length + toNat xs) / 256 ^ ys.length = x.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (hl' ▸ hxs), Nat.zero_add]
      have h2 : (y.toNat * 256 ^ ys.length + toNat ys) / 256 ^ ys.length = y.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hys, Nat.zero_add]
      rw [← h1, h, h2]
    have hbyte : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxy)
    subst hbyte
    have hrest : toNat xs = toNat ys := by omega
    rw [toNat_inj hl' hrest]

private theorem bitsAt_zero_128_eq_toNat_take16 {c : Bytes} (hc : c.length = 32) :
    bitsAt c 0 128 = toNat (c.take 16) := by
  have hsplit : c = c.take 16 ++ c.drop 16 := (List.take_append_drop 16 c).symm
  have hdlen : (c.drop 16).length = 16 := by simp [hc]
  have htlen : (c.take 16).length = 16 := by simp [hc]
  have hpow : (256 : Nat) ^ 16 = 2 ^ 128 := by decide
  have h1 : toNat c = toNat (c.take 16) * 2 ^ 128 + toNat (c.drop 16) := by
    conv => lhs; rw [hsplit]
    rw [toNat_append, hdlen, hpow]
  have hlt_drop : toNat (c.drop 16) < 2 ^ 128 := by
    have := toNat_lt (c.drop 16)
    rw [hdlen, hpow] at this
    exact this
  have hlt_take : toNat (c.take 16) < 2 ^ 128 := by
    have := toNat_lt (c.take 16)
    rw [htlen, hpow] at this
    exact this
  unfold bitsAt
  rw [hc]
  have hsub : 8 * 32 - 0 - 128 = 128 := by decide
  rw [hsub, h1, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128),
    Nat.div_eq_of_lt hlt_drop, Nat.zero_add, Nat.mod_eq_of_lt hlt_take]

/-- Equal accepted WOTS+C digits on 32-byte digests force equal first 16 bytes (`Trunc16`), because
valid parameters satisfy `128 ≤ l·lgw ≤ 256`. -/
theorem rawDigits_eq_implies_take16_eq {p : Params} (hv : p.Valid) {c1 c2 : Bytes}
    (h1 : c1.length = 32) (h2 : c2.length = 32) (hraw : rawDigits p c1 = rawDigits p c2) :
    c1.take 16 = c2.take 16 := by
  have hbit : ∀ j < 128, bit c1 j = bit c2 j := by
    intro j hj
    have hlgw_pos : 0 < p.lgw := by have := hv.lgw_pos; omega
    have hj_lt : j < p.l * p.lgw := by have := hv.l_lgw_ge; omega
    let i := j / p.lgw
    let r := j % p.lgw
    have hi : i < p.l := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj_lt)
    have hr : r < p.lgw := Nat.mod_lt j hlgw_pos
    have hdiv : i * p.lgw + r = j := by
      have := Nat.div_add_mod j p.lgw
      rw [Nat.mul_comm] at this
      exact this
    have hith : (rawDigits p c1)[i]? = (rawDigits p c2)[i]? := congrArg (·[i]?) hraw
    simp only [rawDigits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq] at hith
    have hbound : i * p.lgw + p.lgw ≤ 256 := by
      have hmul : (i + 1) * p.lgw ≤ p.l * p.lgw := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have := hv.l_lgw_le
      omega
    rw [bitsAt_eq_ofBits c1 p.lgw (i * p.lgw) (by omega),
      bitsAt_eq_ofBits c2 p.lgw (i * p.lgw) (by omega)] at hith
    have hlist : (List.range' (i * p.lgw) p.lgw).map (bit c1) =
        (List.range' (i * p.lgw) p.lgw).map (bit c2) :=
      ofBits_inj (by simp) (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact bit_lt_two _ _)
        (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact bit_lt_two _ _) hith
    have hget := congrArg (·[r]?) hlist
    simp only [List.getElem?_map, List.getElem?_range' hr, Nat.one_mul, Option.map_some,
      Option.some.injEq, hdiv] at hget
    exact hget
  have hbits128 : bitsAt c1 0 128 = bitsAt c2 0 128 := by
    rw [bitsAt_eq_ofBits c1 128 0 (by omega), bitsAt_eq_ofBits c2 128 0 (by omega)]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range'_1] at hj
    exact hbit j (by omega)
  rw [bitsAt_zero_128_eq_toNat_take16 h1, bitsAt_zero_128_eq_toNat_take16 h2] at hbits128
  exact toNat_inj (by simp [h1, h2]) hbits128

private theorem eq_of_slice16 : ∀ (n : Nat) {xs ys : Bytes}, xs.length = 16 * n → ys.length = 16 * n →
    (∀ t < n, slice xs (16 * t) 16 = slice ys (16 * t) 16) → xs = ys
  | 0, xs, ys, hx, hy, _ => by
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at hx hy
    rw [hx, hy]
  | n + 1, xs, ys, hx, hy, h => by
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Nat.mul_zero, slice, List.drop_zero] at h0
    have hdrop : xs.drop 16 = ys.drop 16 := by
      refine eq_of_slice16 n (by simp only [List.length_drop, hx]; omega)
        (by simp only [List.length_drop, hy]; omega) fun t ht => ?_
      have ht' := h (t + 1) (Nat.succ_lt_succ ht)
      simp only [slice, List.drop_drop, show 16 + 16 * t = 16 * (t + 1) by omega] at ht' ⊢
      exact ht'
    rw [← List.take_append_drop 16 xs, ← List.take_append_drop 16 ys, h0, hdrop]

private theorem mem_zip_exists_idx {α β} : ∀ {xs : List α} {ys : List β} {a : α} {b : β},
    (a, b) ∈ xs.zip ys → ∃ k, k < xs.length ∧ k < ys.length ∧ xs[k]? = some a ∧ ys[k]? = some b
  | [], _, _, _, h => by simp at h
  | _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem
    · exact ⟨0, by simp, by simp, rfl, rfl⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := mem_zip_exists_idx hmem
      exact ⟨k + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, h3, h4⟩

private theorem getElem?_mem {α} {xs : List α} {k : Nat} {a : α} (h : xs[k]? = some a) : a ∈ xs := by
  obtain ⟨hk, he⟩ := List.getElem_of_getElem? h
  rw [← he]
  exact List.getElem_mem hk

/-! ## Honest key-determined inputs, signing transcripts, and forgery events -/

variable [HashModel]

/-- The unique honest message `P_j` signed by WOTS key `(j, g)`:
- at layer `0`: `P_0 = forsMsg p seed skSeed g` (the folded FORS tops of instance `g`);
- at layer `j + 1`: `P_{j+1} = treeTop p seed skSeed j g h_j q_j` (the folded top of tree `g` of layer `j`). -/
def honestP (p : Params) (seed skSeed : Bytes) : Nat → Nat → Bytes
  | 0, g => forsMsg p seed skSeed g
  | j + 1, g => treeTop p seed skSeed j g (p.heights.getD j 0) (p.quats.getD j 0)

/-- The honest children payload concatenated at node `m` of level `k + 1` in a tree with schedule `bs`
and leaves `leaf`. -/
def honestChildren (seed : Bytes) (adrs : Nat → Nat → Adrs) (leaf : Nat → Traced Bytes)
    (bs : List Nat) (k m : Nat) : Bytes :=
  let b := bs.getD k 1
  ((List.range (2 ^ b)).map fun c =>
    (treeNode seed adrs leaf (bs.take k).reverse (m * 2 ^ b + c)).val).flatten

/-- The honest payload for key-determined roles using the derived seed. Returns `none` for the
message digest (type 6) and for parameter binding (type 9), which uses `bindInput` with the raw seed. -/
def honestPayload (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes) : Adrs → Option Bytes
  | .wotsHash j g i pos =>
    some (chain seed j g i (wotsSecret seed skSeed j g i) 0 pos).val
  | .wotsPk j g =>
    some ((List.range p.l).map fun i =>
      (chain seed j g i (wotsSecret seed skSeed j g i) 0 (p.w - 1)).val).flatten
  | .tree j tr lv m =>
    let hj := p.heights.getD j 0
    let qj := p.quats.getD j 0
    some (honestChildren seed (treeAdrs j tr) (wotsLeaf p seed skSeed j tr hj) (sched hj qj) (lv - 1) m)
  | .forsTree g lv m =>
    if lv = 0 then
      some (forsSecret seed skSeed g m)
    else
      some (honestChildren seed (forsAdrs g) (forsLeaf seed skSeed g) (sched p.a p.fq) (lv - 1) m)
  | .wotsDigest j g =>
    let P := honestP p seed skSeed j g
    some (P ++ wctr j g P)
  | .msgDigest => none
  | .wotsPrf _ _ _ => some skSeed
  | .forsPrf _ _ => some skSeed
  | .params => none

/-- One signing record in a transcript: context, message, randomizer `R`, and message counter `ctr`. -/
structure SignRecord where
  ctx : Bytes
  msg : Bytes
  r : Bytes
  ctr : Bytes
  deriving Repr, DecidableEq

/-- The message digest of signing record `e` (under `PK.seed′ = boundSeed p seed`). -/
def SignRecord.digest (p : Params) (seed skSeed : Bytes) (e : SignRecord) : Bytes :=
  (hash (msgInput (boundSeed p seed) (pkRoot p seed skSeed) e.r e.ctx e.msg e.ctr)).val

/-- The hypertree leaf index `idx` of signing record `e`. -/
def SignRecord.leaf (p : Params) (seed skSeed : Bytes) (e : SignRecord) : Nat :=
  leafIndex p (e.digest p seed skSeed)

/-- The model signer's signature for record `e`. -/
def SignRecord.sig (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes)
    (e : SignRecord) : SigParts :=
  sign p seed skSeed e.r e.ctr wctr e.ctx e.msg

/-- WOTS key `(j, g)` was used by signing record `e`. -/
def WotsKeyUsedBy (p : Params) (seed skSeed : Bytes) (e : SignRecord) (j g : Nat) : Prop :=
  e.leaf p seed skSeed / 2 ^ (p.heights.take j).sum = g

/-- WOTS key `(j, g)` was used by at least one signing record in transcript `qs`. -/
def WotsKeyUsed (p : Params) (seed skSeed : Bytes) (qs : List SignRecord) (j g : Nat) : Prop :=
  ∃ e ∈ qs, WotsKeyUsedBy p seed skSeed e j g

/-- FORS leaf `x` of tree `i` at hypertree leaf `idx` was opened by some record in transcript `qs`. -/
def ForsOpened (p : Params) (seed skSeed : Bytes) (qs : List SignRecord) (idx i x : Nat) : Prop :=
  ∃ e ∈ qs, e.leaf p seed skSeed = idx ∧ forsIndex p (e.digest p seed skSeed) i = x

/-- A signing transcript `qs` is valid when every record has valid field lengths, meets the `z` zero-bits
condition, and `wctr` produced valid 4-byte WOTS+C counters for every WOTS key used by `qs`. -/
def TranscriptValid (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes)
    (qs : List SignRecord) : Prop :=
  let seed' := boundSeed p seed
  ∀ e ∈ qs,
    e.ctx.length ≤ 255 ∧ e.r.length = 16 ∧ e.ctr.length = 4 ∧
    zeroOK p (e.digest p seed skSeed) = true ∧
    ∀ j < p.d,
      let g := e.leaf p seed skSeed / 2 ^ (p.heights.take j).sum
      let P := honestP p seed' skSeed j g
      (wctr j g P).length = 4 ∧
      (digits p (hash (wotsDigestInput seed' j g P (wctr j g P))).val).isSome

/-- Event (a): a same-address `Trunc16` collision against the unique honest payload at an address
`a ∈ Adrs.InDomain p` under `PK.seed′ = boundSeed p seed`, witnessed by an input in `log`. -/
def TargetCollision (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes)
    (log : List Bytes) : Prop :=
  let seed' := boundSeed p seed
  ∃ (a : Adrs) (x y : Bytes),
    a.InDomain p ∧
    honestPayload p seed' skSeed wctr a = some y ∧
    x ≠ y ∧
    tweakInput seed' a x ∈ log ∧
    Collision (tweakInput seed' a x) (tweakInput seed' a y)

/-- Event (b): an honest WOTS+C chain value strictly below the signer's published position on that chain
(or strictly below `w − 1` for a WOTS key the signer never used), witnessed in `log`. -/
def WotsPreimage (p : Params) (seed skSeed : Bytes) (wctr : Nat → Nat → Bytes → Bytes)
    (qs : List SignRecord) (log : List Bytes) : Prop :=
  let seed' := boundSeed p seed
  ∃ (j g t c : Nat),
    j < p.d ∧
    g < 2 ^ (p.h - (p.heights.take j).sum) ∧
    t < p.l ∧
    c < p.w - 1 ∧
    (∀ cs, WotsKeyUsed p seed skSeed qs j g →
      digits p (hash (wotsDigestInput seed' j g (honestP p seed' skSeed j g)
        (wctr j g (honestP p seed' skSeed j g)))).val = some cs →
      ∀ q, cs[t]? = some q → c < q) ∧
    tweakInput seed' (.wotsHash j g t c)
      (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val ∈ log

/-- Event (c): an honest FORS secret value for a leaf `(idx, i, x)` that the signer never opened in `qs`,
witnessed in `log`. -/
def ForsPreimage (p : Params) (seed skSeed : Bytes) (qs : List SignRecord) (log : List Bytes) : Prop :=
  let seed' := boundSeed p seed
  ∃ (idx i x : Nat),
    idx < 2 ^ p.h ∧
    i < p.k ∧
    x < 2 ^ p.a ∧
    ¬ ForsOpened p seed skSeed qs idx i x ∧
    tweakInput seed' (.forsTree idx 0 (i * 2 ^ p.a + x))
      (forsSecret seed' skSeed idx (i * 2 ^ p.a + x)) ∈ log

/-- Event (d): the forgery's Type-6 message digest input (under `PK.seed′ = boundSeed p seed`) differs
from every signed Type-6 input in `qs`, meets the `z` zero-bits test, and every FORS index it selects
at `idx*` was already opened at that same hypertree leaf `idx*` in `qs`. -/
def ForsSubsetHit (p : Params) (seed skSeed : Bytes) (qs : List SignRecord)
    (ctx msg sig : Bytes) : Prop :=
  let seed' := boundSeed p seed
  let root := pkRoot p seed skSeed
  let s := parse p sig
  let input := msgInput seed' root s.r ctx msg s.ctr
  let dg := (hash input).val
  (∀ e ∈ qs, input ≠ msgInput seed' root e.r e.ctx e.msg e.ctr) ∧
  zeroOK p dg = true ∧
  ∀ i < p.k, ForsOpened p seed skSeed qs (leafIndex p dg) i (forsIndex p dg i)

theorem TargetCollision.mono {p : Params} {seed skSeed : Bytes} {wctr : Nat → Nat → Bytes → Bytes}
    {l1 l2 : List Bytes} (hsub : ∀ x ∈ l1, x ∈ l2)
    (h : TargetCollision p seed skSeed wctr l1) :
    TargetCollision p seed skSeed wctr l2 := by
  obtain ⟨a, x, y, hd, hp, hne, hmem, hcol⟩ := h
  exact ⟨a, x, y, hd, hp, hne, hsub _ hmem, hcol⟩

theorem WotsPreimage.mono {p : Params} {seed skSeed : Bytes} {wctr : Nat → Nat → Bytes → Bytes}
    {qs : List SignRecord} {l1 l2 : List Bytes} (hsub : ∀ x ∈ l1, x ∈ l2)
    (h : WotsPreimage p seed skSeed wctr qs l1) :
    WotsPreimage p seed skSeed wctr qs l2 := by
  obtain ⟨j, g, t, c, h1, h2, h3, h4, h5, hmem⟩ := h
  exact ⟨j, g, t, c, h1, h2, h3, h4, h5, hsub _ hmem⟩

theorem ForsPreimage.mono {p : Params} {seed skSeed : Bytes} {qs : List SignRecord}
    {l1 l2 : List Bytes} (hsub : ∀ x ∈ l1, x ∈ l2)
    (h : ForsPreimage p seed skSeed qs l1) :
    ForsPreimage p seed skSeed qs l2 := by
  obtain ⟨idx, i, x, h1, h2, h3, h4, hmem⟩ := h
  exact ⟨idx, i, x, h1, h2, h3, h4, hsub _ hmem⟩

/-! ## Honest climb, chain, and WOTS extraction lemmas -/

private theorem chain_log_getElem? (seed : Bytes) (j g i : Nat) :
    ∀ (x : Bytes) (start s r : Nat), r < s →
      (chain seed j g i x start s).log[r]? =
        some (tweakInput seed (.wotsHash j g i (start + r)) (chain seed j g i x start r).val)
  | _, _, 0, _, hr => absurd hr (by omega)
  | x, start, _ + 1, 0, _ => by
    simp [chain]
  | x, start, s + 1, r + 1, hr => by
    simp only [chain, Traced.log_bind, th_log, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, Traced.val_bind, th_val]
    rw [chain_log_getElem? seed j g i _ (start + 1) s r (by omega),
      show start + 1 + r = start + (r + 1) by omega]

private theorem wotsSigValues_slice (seed skSeed : Bytes) (j g : Nat) :
    ∀ (cs : List Nat) (i t c : Nat), cs[t]? = some c →
      slice (wotsSigValues seed skSeed j g cs i) (16 * t) 16 =
        (chain seed j g (i + t) (wotsSecret seed skSeed j g (i + t)) 0 c).val
  | [], _, _, _, h => by simp at h
  | c' :: cs, i, 0, c, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have hl := chain_val_length seed j g i (wotsSecret seed skSeed j g i) 0 c' (wotsSecret_length ..)
    simp only [wotsSigValues, Nat.mul_zero, Nat.add_zero, slice, List.drop_zero]
    exact List.take_left' hl
  | c' :: cs, i, t + 1, c, h => by
    simp only [List.getElem?_cons_succ] at h
    have hl := chain_val_length seed j g i (wotsSecret seed skSeed j g i) 0 c' (wotsSecret_length ..)
    have hdrop : (wotsSigValues seed skSeed j g (c' :: cs) i).drop 16 =
        wotsSigValues seed skSeed j g cs (i + 1) := by
      simp only [wotsSigValues]
      exact List.drop_left' hl
    rw [show 16 * (t + 1) = 16 + 16 * t by omega, slice, ← List.drop_drop, hdrop]
    have ih := wotsSigValues_slice seed skSeed j g cs (i + 1) t c h
    rw [show i + 1 + t = i + (t + 1) by omega] at ih
    exact ih

private theorem climb_authPath_log_getElem?_gen (seed : Bytes) (adrs : Nat → Nat → Adrs)
    {leaf : Nat → Traced Bytes} (hleaf : ∀ m, (leaf m).val.length = 16) (pos : Nat) :
    ∀ (bs pre : List Nat) (k : Nat), k < bs.length →
      (climb seed adrs bs pre.length (pos / 2 ^ pre.sum)
          (treeNode seed adrs leaf pre.reverse (pos / 2 ^ pre.sum)).val
          (authPath seed adrs leaf bs pre pos)).log[k]? =
        some (tweakInput seed
          (adrs (pre.length + k + 1) (pos / 2 ^ (pre ++ bs.take (k + 1)).sum))
          (honestChildren seed adrs leaf (pre ++ bs) (pre.length + k)
            (pos / 2 ^ (pre ++ bs.take (k + 1)).sum)))
  | [], _, _, hk => absurd hk (by simp)
  | b :: bs, pre, 0, _ => by
    have hs := siblings_length seed adrs hleaf pre.reverse b (pos / 2 ^ pre.sum / 2 ^ b) _
      (Nat.mod_lt (pos / 2 ^ pre.sum) (Nat.two_pow_pos b))
    simp only [authPath, climb, Traced.log_bind, th_log, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.take_succ_cons, List.take_zero, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Option.some.injEq]
    rw [List.take_left' hs, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    unfold honestChildren
    have hget : (pre ++ b :: bs).getD pre.length 1 = b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have htake : (pre ++ b :: bs).take pre.length = pre := List.take_left' rfl
    rw [hget, htake]
    generalize hq : pos / 2 ^ pre.sum = q
    have hnode : (treeNode seed adrs leaf pre.reverse q).val =
        (treeNode seed adrs leaf pre.reverse (q / 2 ^ b * 2 ^ b + q % 2 ^ b)).val := by
      rw [Nat.div_add_mod']
    rw [hnode, siblings, withNode_flatten
      (f := fun c => (treeNode seed adrs leaf pre.reverse (q / 2 ^ b * 2 ^ b + c)).val)
      (fun c => treeNode_length seed adrs hleaf pre.reverse _) (Nat.mod_lt _ (Nat.two_pow_pos b))]
  | b :: bs, pre, k + 1, hk => by
    have hs := siblings_length seed adrs hleaf pre.reverse b (pos / 2 ^ pre.sum / 2 ^ b) _
      (Nat.mod_lt (pos / 2 ^ pre.sum) (Nat.two_pow_pos b))
    simp only [authPath, climb, Traced.log_bind, th_log, List.cons_append, List.nil_append,
      List.getElem?_cons_succ]
    rw [List.take_left' hs, List.drop_left' hs]
    have key := th_withNode_siblings seed adrs hleaf b pre.reverse (pos / 2 ^ pre.sum)
    rw [List.length_reverse] at key
    rw [key]
    have ih := climb_authPath_log_getElem?_gen seed adrs hleaf pos bs (pre ++ [b]) k
      (Nat.lt_of_succ_lt_succ hk)
    have hlen : (pre ++ [b]).length = pre.length + 1 := by simp
    have hsum : pos / 2 ^ (pre ++ [b]).sum = pos / 2 ^ pre.sum / 2 ^ b := by
      rw [List.sum_append, List.sum_singleton, Nat.pow_add, Nat.div_div_eq_div_mul]
    have hrev : (pre ++ [b]).reverse = b :: pre.reverse := by simp
    have happ1 : pre ++ [b] ++ bs.take (k + 1) = pre ++ (b :: bs).take (k + 2) := by
      simp [List.append_assoc]
    have happ2 : pre ++ [b] ++ bs = pre ++ b :: bs := by simp [List.append_assoc]
    rw [hlen, hsum, hrev, happ1, happ2, show pre.length + 1 + k = pre.length + (k + 1) by omega] at ih
    exact ih

/-- At step `k < bs.length` of an honest climb, the hash input is at address
`adrs (k + 1) (pos / 2 ^ (bs.take (k + 1)).sum)` with payload `honestChildren`. -/
theorem climb_authPath_log_getElem? (seed : Bytes) (adrs : Nat → Nat → Adrs)
    {leaf : Nat → Traced Bytes} (hleaf : ∀ m, (leaf m).val.length = 16) (bs : List Nat) (pos k : Nat)
    (hk : k < bs.length) :
    (climb seed adrs bs 0 pos (leaf pos).val (authPath seed adrs leaf bs [] pos)).log[k]? =
      some (tweakInput seed (adrs (k + 1) (pos / 2 ^ (bs.take (k + 1)).sum))
        (honestChildren seed adrs leaf bs k (pos / 2 ^ (bs.take (k + 1)).sum))) := by
  simpa [treeNode] using climb_authPath_log_getElem?_gen seed adrs hleaf pos bs [] k hk

private theorem honestChildren_append (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (leaf : Nat → Traced Bytes) (bs extra : List Nat) (k m : Nat) (hk : k < bs.length) :
    honestChildren seed adrs leaf (bs ++ extra) k m = honestChildren seed adrs leaf bs k m := by
  unfold honestChildren
  have hget : (bs ++ extra).getD k 1 = bs.getD k 1 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have htake : (bs ++ extra).take k = bs.take k := List.take_append_of_le_length (Nat.le_of_lt hk)
  rw [hget, htake]

/-- Extracting a `TargetCollision` from a `CollidesIn` on a hypertree `climb` (for `sched H Q` or
`sched (H - 1) Q` below a folded top). -/
private theorem tree_climb_collision {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) {j tr hj qj pos : Nat}
    (hj_lt : j < p.d) (hhj : p.heights.getD j 0 = hj) (hqj : p.quats.getD j 0 = qj)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum))
    (hq : 2 * qj ≤ hj) (hpos : pos < 2 ^ hj)
    {H : Nat} (hH : H = hj ∨ (H = hj - 1 ∧ 2 * qj + 1 ≤ hj))
    {node path : Bytes}
    (hcol : CollidesIn
      (climb (boundSeed p seed) (treeAdrs j tr) (sched H qj) 0 pos node path).log
      (climb (boundSeed p seed) (treeAdrs j tr) (sched H qj) 0 pos
        (wotsLeaf p (boundSeed p seed) skSeed j tr hj pos).val
        (authPath (boundSeed p seed) (treeAdrs j tr) (wotsLeaf p (boundSeed p seed) skSeed j tr hj) (sched H qj) [] pos)).log) :
    TargetCollision p seed skSeed wctr (climb (boundSeed p seed) (treeAdrs j tr) (sched H qj) 0 pos node path).log := by
  let seed' := boundSeed p seed
  have _ := hv
  have hHq : 2 * qj ≤ H := by rcases hH with rfl | ⟨rfl, h⟩ <;> omega
  obtain ⟨u, v, hzip, hc⟩ := hcol
  obtain ⟨k, hk1, -, hu, hv_eq⟩ := mem_zip_exists_idx hzip
  rw [climb_log_length] at hk1
  have hk_len : k < H - qj := by rwa [sched_length H qj hHq] at hk1
  obtain ⟨x, hx⟩ := climb_log_getElem? seed' (treeAdrs j tr) (sched H qj) 0 pos node path k hk1
  have hy := climb_authPath_log_getElem? seed' (treeAdrs j tr) (leaf := wotsLeaf p seed' skSeed j tr hj)
    (fun m => wotsPublic_length p seed' skSeed j _) (sched H qj) pos k hk1
  rw [hx, Option.some.injEq] at hu
  rw [hy, Option.some.injEq] at hv_eq
  have hu_mem : u ∈ (climb seed' (treeAdrs j tr) (sched H qj) 0 pos node path).log := getElem?_mem (hu ▸ hx)
  subst hu hv_eq
  have hsum : ((sched H qj).take (k + 1)).sum = shift qj (k + 1) := by
    rw [sched_take_sum H qj (k + 1) hHq, Nat.min_eq_left (by omega)]
  have hdom : (Adrs.tree j tr (k + 1) (pos / 2 ^ shift qj (k + 1))).InDomain p := by
    have ht_le : k + 1 ≤ hj - qj := by rcases hH with rfl | ⟨rfl, _⟩ <;> omega
    have hd := Adrs.tree_node_inDomain (t := k + 1) hj_lt htr (by omega)
      (by rw [hhj, hqj]; exact ht_le) (by rw [hhj, hqj]; exact hq) (by rw [hhj]; exact hpos)
    rw [hqj] at hd
    exact hd
  have hhon : honestPayload p seed' skSeed wctr (.tree j tr (k + 1) (pos / 2 ^ shift qj (k + 1))) =
      some (honestChildren seed' (treeAdrs j tr) (wotsLeaf p seed' skSeed j tr hj) (sched H qj) k
        (pos / 2 ^ shift qj (k + 1))) := by
    simp only [honestPayload, hhj, hqj, Nat.add_sub_cancel, Option.some.injEq]
    rcases hH with rfl | ⟨rfl, hq1⟩
    · rfl
    · rw [sched_top hj qj hq1, honestChildren_append _ _ _ _ _ _ _ hk1]
  rw [Nat.zero_add] at hc hu_mem
  have hne : x ≠ honestChildren seed' (treeAdrs j tr) (wotsLeaf p seed' skSeed j tr hj) (sched H qj) k
      (pos / 2 ^ ((sched H qj).take (k + 1)).sum) := by
    intro heq
    apply hc.1
    rw [heq]
  rw [hsum] at hc hu_mem hne
  exact ⟨.tree j tr (k + 1) (pos / 2 ^ shift qj (k + 1)), x, _, hdom, hhon, hne, hu_mem, hc⟩

/-- Extracting a `TargetCollision` from a `CollidesIn` on a FORS tree `climb`. -/
private theorem fors_climb_collision {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) {g0 i xidx : Nat}
    (hg0 : g0 < 2 ^ p.h) (hi : i < p.k) (hxidx : xidx < 2 ^ p.a)
    {node path : Bytes}
    (hcol : CollidesIn
      (climb (boundSeed p seed) (forsAdrs g0) (sched (p.a - 1) p.fq) 0 (i * 2 ^ p.a + xidx) node path).log
      (climb (boundSeed p seed) (forsAdrs g0) (sched (p.a - 1) p.fq) 0 (i * 2 ^ p.a + xidx)
        (forsLeaf (boundSeed p seed) skSeed g0 (i * 2 ^ p.a + xidx)).val
        (authPath (boundSeed p seed) (forsAdrs g0) (forsLeaf (boundSeed p seed) skSeed g0) (sched (p.a - 1) p.fq) []
          (i * 2 ^ p.a + xidx))).log) :
    TargetCollision p seed skSeed wctr
      (climb (boundSeed p seed) (forsAdrs g0) (sched (p.a - 1) p.fq) 0 (i * 2 ^ p.a + xidx) node path).log := by
  let seed' := boundSeed p seed
  have hfq := hv.fq_lt
  have hfq' : 2 * p.fq ≤ p.a - 1 := by omega
  obtain ⟨u, v, hzip, hc⟩ := hcol
  obtain ⟨k, hk1, -, hu, hv_eq⟩ := mem_zip_exists_idx hzip
  rw [climb_log_length] at hk1
  have hk_len : k < p.a - 1 - p.fq := by rwa [sched_length (p.a - 1) p.fq hfq'] at hk1
  obtain ⟨x, hx⟩ := climb_log_getElem? seed' (forsAdrs g0) (sched (p.a - 1) p.fq) 0
    (i * 2 ^ p.a + xidx) node path k hk1
  have hy := climb_authPath_log_getElem? seed' (forsAdrs g0)
    (forsLeaf_length seed' skSeed g0) (sched (p.a - 1) p.fq) (i * 2 ^ p.a + xidx) k hk1
  rw [hx, Option.some.injEq] at hu
  rw [hy, Option.some.injEq] at hv_eq
  have hu_mem : u ∈ (climb seed' (forsAdrs g0) (sched (p.a - 1) p.fq) 0
      (i * 2 ^ p.a + xidx) node path).log := getElem?_mem (hu ▸ hx)
  subst hu hv_eq
  have hsum : ((sched (p.a - 1) p.fq).take (k + 1)).sum = shift p.fq (k + 1) := by
    rw [sched_take_sum (p.a - 1) p.fq (k + 1) hfq', Nat.min_eq_left (by omega)]
  have hdom : (Adrs.forsTree g0 (k + 1) ((i * 2 ^ p.a + xidx) / 2 ^ shift p.fq (k + 1))).InDomain p :=
    Adrs.fors_node_inDomain hv hg0 (by omega) hi hxidx
  have hhon : honestPayload p seed' skSeed wctr
      (.forsTree g0 (k + 1) ((i * 2 ^ p.a + xidx) / 2 ^ shift p.fq (k + 1))) =
      some (honestChildren seed' (forsAdrs g0) (forsLeaf seed' skSeed g0) (sched (p.a - 1) p.fq) k
        ((i * 2 ^ p.a + xidx) / 2 ^ shift p.fq (k + 1))) := by
    simp only [honestPayload, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq]
    rw [sched_top p.a p.fq hfq, honestChildren_append _ _ _ _ _ _ _ hk1]
  rw [Nat.zero_add] at hc hu_mem
  have hne : x ≠ honestChildren seed' (forsAdrs g0) (forsLeaf seed' skSeed g0) (sched (p.a - 1) p.fq) k
      ((i * 2 ^ p.a + xidx) / 2 ^ ((sched (p.a - 1) p.fq).take (k + 1)).sum) := by
    intro heq
    apply hc.1
    rw [heq]
  rw [hsum] at hc hu_mem hne
  exact ⟨.forsTree g0 (k + 1) ((i * 2 ^ p.a + xidx) / 2 ^ shift p.fq (k + 1)), x, _, hdom, hhon,
    hne, hu_mem, hc⟩

/-- Strengthening `chain_binding` to a `TargetCollision` at `.wotsHash j g t (c + r)` in `wotsPkFromSig.log`. -/
private theorem wots_chain_collision {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) {j g t c : Nat} {P ctr vals : Bytes} {cs : List Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) (ht : t < p.l)
    (hcs : digits p (hash (wotsDigestInput (boundSeed p seed) j g P ctr)).val = some cs)
    (hct : cs[t]? = some c)
    (hne : slice vals (16 * t) 16 ≠ (chain (boundSeed p seed) j g t (wotsSecret (boundSeed p seed) skSeed j g t) 0 c).val)
    (hend : (chain (boundSeed p seed) j g t (slice vals (16 * t) 16) c (p.w - 1 - c)).val =
      (chain (boundSeed p seed) j g t (chain (boundSeed p seed) j g t (wotsSecret (boundSeed p seed) skSeed j g t) 0 c).val c (p.w - 1 - c)).val) :
    TargetCollision p seed skSeed wctr (wotsPkFromSig p (boundSeed p seed) j g P ctr vals).log := by
  let seed' := boundSeed p seed
  have _ := hv
  have hcw : c ≤ p.w - 1 := by
    have := digits_lt hcs c (List.mem_of_getElem? hct)
    omega
  have hlog : (wotsPkFromSig p seed' j g P ctr vals).log =
      [wotsDigestInput seed' j g P ctr] ++ ((chainEnds p seed' j g cs vals 0).log ++
        [tweakInput seed' (.wotsPk j g) (chainEnds p seed' j g cs vals 0).val.flatten]) := by
    simp only [wotsPkFromSig, Traced.log_bind, seed', hcs, Traced.log_pure, th_log, hash_log, List.append_nil]
  obtain ⟨u, v, hzip, hc⟩ := chain_binding seed' j g t _ _ c (p.w - 1 - c) hne hend
  obtain ⟨r, hr, -, hu, hv_eq⟩ := mem_zip_exists_idx hzip
  rw [chain_log_length] at hr
  have hu' := chain_log_getElem? seed' j g t (slice vals (16 * t) 16) c (p.w - 1 - c) r hr
  have hv' := chain_log_getElem? seed' j g t
    (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val c (p.w - 1 - c) r hr
  rw [hu', Option.some.injEq] at hu
  rw [hv', Option.some.injEq] at hv_eq
  have hval_hon : (chain seed' j g t (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val c r).val =
      (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 (c + r)).val := by
    have hsplit := congrArg Traced.val (chain_add seed' j g t (wotsSecret seed' skSeed j g t) 0 c r)
    simpa [Traced.val_bind] using hsplit.symm
  rw [hval_hon] at hv_eq
  have hu_mem : u ∈ (wotsPkFromSig p seed' j g P ctr vals).log := by
    rw [hlog]
    refine List.mem_append_right _ (List.mem_append_left _
      (chainEnds_log_mem p seed' j g cs vals 0 t c hct u ?_))
    rw [Nat.zero_add]
    exact getElem?_mem (hu ▸ hu')
  subst hu hv_eq
  have hpos_lt : c + r < p.w - 1 := by omega
  have hne_val : (chain seed' j g t (slice vals (16 * t) 16) c r).val ≠
      (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 (c + r)).val := by
    intro heq
    exact hc.1 (by rw [heq])
  exact ⟨.wotsHash j g t (c + r), _, _, ⟨hj, hg, ht, hpos_lt⟩, rfl, hne_val, hu_mem, hc⟩

/-- Complete extraction for a single WOTS+C verification step at layer `j`, key `g`:
either a `TargetCollision` (type 0, 1, or 5), or a `WotsPreimage` (signed or unused key), or the key was
signed in `qs` and the forgery's `(P, ctr, chains)` is identical to the honest signer's. -/
theorem wots_layer_extract {p : Params} (hp : p.valid = true) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord)
    {j g : Nat} (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum))
    {P ctr vals : Bytes} (hctr : ctr.length = 4) (hvals : vals.length = 16 * p.l)
    (hused_valid : WotsKeyUsed p seed skSeed qs j g →
      let seed' := boundSeed p seed
      let P0 := honestP p seed' skSeed j g
      (wctr j g P0).length = 4 ∧
      (digits p (hash (wotsDigestInput seed' j g P0 (wctr j g P0))).val).isSome)
    (hw : (wotsPkFromSig p (boundSeed p seed) j g P ctr vals).val =
      some (wotsPublic p (boundSeed p seed) skSeed j g).val) :
    TargetCollision p seed skSeed wctr (wotsPkFromSig p (boundSeed p seed) j g P ctr vals).log ∨
    WotsPreimage p seed skSeed wctr qs (wotsPkFromSig p (boundSeed p seed) j g P ctr vals).log ∨
    (WotsKeyUsed p seed skSeed qs j g ∧
      P = honestP p (boundSeed p seed) skSeed j g ∧
      ctr = wctr j g (honestP p (boundSeed p seed) skSeed j g) ∧
      vals = wotsSigValues (boundSeed p seed) skSeed j g
        ((digits p (hash (wotsDigestInput (boundSeed p seed) j g (honestP p (boundSeed p seed) skSeed j g)
          (wctr j g (honestP p (boundSeed p seed) skSeed j g)))).val).getD []) 0) := by
  let seed' := boundSeed p seed
  have hv := (Params.valid_iff p).mp hp
  cases hcs : digits p (hash (wotsDigestInput seed' j g P ctr)).val with
  | none =>
    simp [wotsPkFromSig, hcs, seed'] at hw
  | some cs =>
    have hcs_len := digits_length hcs
    have hcs_lt := digits_lt hcs
    let E := (List.range p.l).map fun i => (chain seed' j g i (wotsSecret seed' skSeed j g i) 0 (p.w - 1)).val
    have hlog : (wotsPkFromSig p seed' j g P ctr vals).log =
        [wotsDigestInput seed' j g P ctr] ++ ((chainEnds p seed' j g cs vals 0).log ++
          [tweakInput seed' (.wotsPk j g) (chainEnds p seed' j g cs vals 0).val.flatten]) := by
      simp only [wotsPkFromSig, Traced.log_bind, hcs, Traced.log_pure, th_log, hash_log, List.append_nil]
    have hw_eq : trunc (tweakInput seed' (.wotsPk j g) (chainEnds p seed' j g cs vals 0).val.flatten) =
        trunc (tweakInput seed' (.wotsPk j g) E.flatten) := by
      simp only [wotsPkFromSig, Traced.val_bind, hcs, Traced.val_pure, th_val,
        wotsPublic, Traced.forList_val, Option.some.injEq, seed'] at hw
      exact hw
    by_cases hflat : (chainEnds p seed' j g cs vals 0).val.flatten = E.flatten
    · have hends : (chainEnds p seed' j g cs vals 0).val = E := by
        refine flatten_inj_16
          (chainEnds_length16 p seed' j g cs vals 0 (by rw [hcs_len, hvals]; exact Nat.le_refl _))
          ?_ hflat
        simp only [E, List.mem_map, List.mem_range]
        rintro e ⟨i, -, rfl⟩
        exact chain_val_length seed' j g i _ 0 _ (wotsSecret_length ..)
      have hchain_end : ∀ t c, cs[t]? = some c →
          (chain seed' j g t (slice vals (16 * t) 16) c (p.w - 1 - c)).val =
          (chain seed' j g t (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val c (p.w - 1 - c)).val := by
        intro t c hct
        have htl : t < p.l := by
          obtain ⟨ht, -⟩ := List.getElem_of_getElem? hct
          omega
        have hcw : c ≤ p.w - 1 := by
          have := hcs_lt c (List.mem_of_getElem? hct)
          omega
        have hf := chainEnds_getElem? p seed' j g cs vals 0 t c hct
        rw [hends, Nat.zero_add] at hf
        have hE : E[t]? = some (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 (p.w - 1)).val := by
          simp only [E, List.getElem?_map, List.getElem?_range htl, Option.map_some]
        rw [hE, Option.some.injEq] at hf
        have hsplit := congrArg Traced.val (chain_add seed' j g t (wotsSecret seed' skSeed j g t) 0 c (p.w - 1 - c))
        rw [Traced.val_bind, Nat.zero_add, Nat.add_sub_of_le hcw] at hsplit
        rw [← hf, hsplit]
      have hfirst_mem : ∀ t c, cs[t]? = some c → c < p.w - 1 →
          slice vals (16 * t) 16 = (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val →
          tweakInput seed' (.wotsHash j g t c)
            (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val ∈
              (wotsPkFromSig p seed' j g P ctr vals).log := by
        intro t c hct hclt hval
        rw [hlog]
        refine List.mem_append_right _ (List.mem_append_left _
          (chainEnds_log_mem p seed' j g cs vals 0 t c hct _ ?_))
        rw [Nat.zero_add]
        have hget := chain_log_getElem? seed' j g t (slice vals (16 * t) 16) c (p.w - 1 - c) 0 (by omega)
        simp only [Nat.add_zero, chain, Traced.val_pure] at hget
        have hm := getElem?_mem hget
        rw [← hval]
        exact hm
      by_cases hused : WotsKeyUsed p seed skSeed qs j g
      · obtain ⟨hctr0_len, hdig0⟩ := hused_valid hused
        obtain ⟨cs0, hcs0⟩ := Option.isSome_iff_exists.mp hdig0
        have hcs0_len := digits_length hcs0
        have hcs0_lt := digits_lt hcs0
        by_cases hbelow : ∃ (t c q : Nat), cs[t]? = some c ∧ cs0[t]? = some q ∧ c < q
        · obtain ⟨t, c, q, hct, hqt, hcq⟩ := hbelow
          have htl : t < p.l := by obtain ⟨ht, -⟩ := List.getElem_of_getElem? hct; omega
          have hclt : c < p.w - 1 := by
            have := hcs0_lt q (List.mem_of_getElem? hqt)
            omega
          by_cases hval : slice vals (16 * t) 16 =
              (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val
          · refine Or.inr (Or.inl ⟨j, g, t, c, hj, hg, htl, hclt, ?_, hfirst_mem t c hct hclt hval⟩)
            intro cs' _ hcs' q' hq'
            rw [hcs0, Option.some.injEq] at hcs'
            subst hcs'
            rw [hqt, Option.some.injEq] at hq'
            omega
          · exact Or.inl (wots_chain_collision hv seed skSeed wctr hj hg htl hcs hct hval
              (hchain_end t c hct))
        · have hdom : Dominated cs0 cs := by
            refine ⟨by rw [hcs0_len, hcs_len], fun i hx hy => Nat.le_of_not_lt fun hlt => ?_⟩
            exact hbelow ⟨i, cs[i], cs0[i], List.getElem?_eq_getElem hy, List.getElem?_eq_getElem hx, hlt⟩
          have hcs_eq : cs = cs0 := (digits_dominance hcs0 hcs hdom).symm
          by_cases hchains : vals = wotsSigValues seed' skSeed j g cs0 0
          · let P0 := honestP p seed' skSeed j g
            let ctr0 := wctr j g P0
            by_cases hPctr : P = P0 ∧ ctr = ctr0
            · exact Or.inr (Or.inr ⟨hused, hPctr.1, hPctr.2, by rw [hcs0, Option.getD_some]; exact hchains⟩)
            · refine Or.inl ?_
              have hne_pl : P ++ ctr ≠ P0 ++ ctr0 := by
                intro heq
                obtain ⟨hP, hC⟩ := List.append_inj' heq (hctr.trans hctr0_len.symm)
                exact hPctr ⟨hP, hC⟩
              have hraw_eq : rawDigits p (hash (wotsDigestInput seed' j g P ctr)).val =
                  rawDigits p (hash (wotsDigestInput seed' j g P0 ctr0)).val := by
                have hcs' : digits p (hash (wotsDigestInput seed' j g P ctr)).val =
                    digits p (hash (wotsDigestInput seed' j g P0 ctr0)).val := by
                  rw [hcs, hcs0, hcs_eq]
                simp only [digits] at hcs hcs0 hcs'
                split at hcs
                · split at hcs0
                  · simp only [Option.some.injEq] at hcs hcs0
                    rw [hcs, hcs_eq, ← hcs0]
                  · simp at hcs0
                · simp at hcs
              have htake : trunc (wotsDigestInput seed' j g P ctr) =
                  trunc (wotsDigestInput seed' j g P0 ctr0) := by
                unfold trunc
                exact rawDigits_eq_implies_take16_eq hv (by simp) (by simp) hraw_eq
              have hmem : tweakInput seed' (.wotsDigest j g) (P ++ ctr) ∈
                  (wotsPkFromSig p seed' j g P ctr vals).log := by
                rw [hlog]
                simp [wotsDigestInput]
              exact ⟨.wotsDigest j g, P ++ ctr, P0 ++ ctr0, ⟨hj, hg⟩, rfl, hne_pl, hmem,
                ⟨fun e => hne_pl (tweakInput_inj e), htake⟩⟩
          · have hdiff : ∃ t < p.l, slice vals (16 * t) 16 ≠
                slice (wotsSigValues seed' skSeed j g cs0 0) (16 * t) 16 :=
              Classical.byContradiction fun hall => hchains <|
                eq_of_slice16 p.l hvals (by rw [wotsSigValues_length, hcs0_len]) fun t ht =>
                  Classical.byContradiction fun hne' => hall ⟨t, ht, hne'⟩
            obtain ⟨t, ht, hne_sl⟩ := hdiff
            let c := cs[t]'(by omega)
            have hct : cs[t]? = some c := List.getElem?_eq_getElem (by omega)
            have hct0 : cs0[t]? = some c := hcs_eq ▸ hct
            have hsl := wotsSigValues_slice seed' skSeed j g cs0 0 t c hct0
            rw [Nat.zero_add] at hsl
            rw [hsl] at hne_sl
            exact Or.inl (wots_chain_collision hv seed skSeed wctr hj hg ht hcs hct hne_sl
              (hchain_end t _ hct))
      · have hex : ∃ t c, cs[t]? = some c ∧ c < p.w - 1 :=
          Classical.byContradiction fun hall => by
            have hge : ∀ c ∈ cs, p.w - 1 ≤ c := by
              intro c hc
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
              exact Nat.le_of_not_lt fun hlt => hall ⟨t, cs[t], List.getElem?_eq_getElem ht, hlt⟩
            have hst := digits_steps hcs
            rw [steps_eq_zero p cs hge] at hst
            exact Nat.ne_of_lt hv.T_pos hst
        obtain ⟨t, c, hct, hclt⟩ := hex
        have htl : t < p.l := by obtain ⟨ht, -⟩ := List.getElem_of_getElem? hct; omega
        by_cases hval : slice vals (16 * t) 16 =
            (chain seed' j g t (wotsSecret seed' skSeed j g t) 0 c).val
        · exact Or.inr (Or.inl ⟨j, g, t, c, hj, hg, htl, hclt, fun _ hu => absurd hu hused,
            hfirst_mem t c hct hclt hval⟩)
        · exact Or.inl (wots_chain_collision hv seed skSeed wctr hj hg htl hcs hct hval
            (hchain_end t c hct))
    · refine Or.inl ⟨.wotsPk j g, (chainEnds p seed' j g cs vals 0).val.flatten, E.flatten,
        ⟨hj, hg⟩, rfl, hflat, ?_, ⟨fun e => hflat (tweakInput_inj e), hw_eq⟩⟩
      rw [hlog]
      simp [seed']

/-! ## FORS extraction -/

private theorem forsTops_extract_aux {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) (g0 : Nat) (dg : Bytes) (hg0 : g0 < 2 ^ p.h) :
    ∀ (n i : Nat) (fs : List ForsPart),
      i + n ≤ p.k →
      fs.length = n →
      (∀ f ∈ fs, f.path.length = pathLen (sched p.a p.fq)) →
      (forsTops p (boundSeed p seed) g0 dg i fs).val =
        (forsTops p (boundSeed p seed) g0 dg i (signFors p (boundSeed p seed) skSeed g0 dg i n)).val →
      TargetCollision p seed skSeed wctr (forsTops p (boundSeed p seed) g0 dg i fs).log ∨
      fs = signFors p (boundSeed p seed) skSeed g0 dg i n
  | 0, _, [], _, _, _, _ => Or.inr rfl
  | 0, _, _ :: _, _, hl, _, _ => absurd hl (by simp)
  | _ + 1, _, [], _, hl, _, _ => absurd hl (by simp)
  | n + 1, i, f :: fs, hin, hl, hwf, heq => by
    let seed' := boundSeed p seed
    have hfq := hv.fq_lt
    have hi : i < p.k := by omega
    let xidx := forsIndex p dg i
    let start := i * 2 ^ p.a + xidx
    let fHon : ForsPart := ⟨forsSecret seed' skSeed g0 start,
      authPath seed' (forsAdrs g0) (forsLeaf seed' skSeed g0) (sched p.a p.fq) [] start⟩
    have hlog_eq : (forsTops p seed' g0 dg i (f :: fs)).log =
        [tweakInput seed' (forsAdrs g0 0 start) f.sk] ++
        (climbTop seed' (forsAdrs g0) (sched (p.a - 1) p.fq) start
          (th seed' (forsAdrs g0 0 start) f.sk).val f.path).log ++
        (forsTops p seed' g0 dg (i + 1) fs).log := by
      simp [forsTops, start, xidx]
    simp only [signFors, forsTops, Traced.val_bind, Traced.val_pure, List.cons.injEq] at heq
    obtain ⟨htop, hrest⟩ := heq
    by_cases hf : f = fHon
    · subst hf
      rcases forsTops_extract_aux hv seed skSeed wctr g0 dg hg0 n (i + 1) fs (by omega)
          (by simpa using hl) (fun g hg => hwf g (List.mem_cons_of_mem _ hg)) hrest with hcol | heq_fs
      · exact Or.inl (hcol.mono fun x hx => by rw [hlog_eq]; exact List.mem_append_right _ hx)
      · exact Or.inr (by simp [signFors, fHon, start, xidx, heq_fs, seed'])
    · by_cases hpair : ((th seed' (forsAdrs g0 0 start) f.sk).val, f.path) =
          ((th seed' (forsAdrs g0 0 start) fHon.sk).val, fHon.path)
      · obtain ⟨hleaf, hpath⟩ := Prod.mk.inj hpair
        have hsk_ne : f.sk ≠ forsSecret seed' skSeed g0 start := fun e =>
          hf (ForsPart.eq_of e hpath)
        refine Or.inl ⟨.forsTree g0 0 start, f.sk, forsSecret seed' skSeed g0 start, ?_, ?_, hsk_ne,
          ?_, ⟨fun e => hsk_ne (tweakInput_inj e), hleaf⟩⟩
        · have h0 := Adrs.fors_node_inDomain hv hg0 (Nat.zero_le _) hi (forsIndex_lt p dg i)
          simpa [shift, start, xidx] using h0
        · simp [honestPayload, seed']
        · rw [hlog_eq]; simp [forsAdrs, seed']
      · have hwf_f := hwf f (List.mem_cons_self ..)
        have hwf_h : fHon.path.length = pathLen (sched p.a p.fq) :=
          authPath_length seed' (forsAdrs g0) (forsLeaf_length seed' skSeed g0) (sched p.a p.fq) [] start
        have hbind := climbTop_binding_pair seed' (forsAdrs g0) (sched (p.a - 1) p.fq) start
          (th seed' (forsAdrs g0 0 start) f.sk).val (th seed' (forsAdrs g0 0 start) fHon.sk).val
          f.path fHon.path (th_length ..) (th_length ..)
          (by rw [hwf_f, fors_pathLen hfq]) (by rw [hwf_h, fors_pathLen hfq]) hpair htop
        rw [climbTop_log, climbTop_log] at hbind
        have hhon_log : (climb seed' (forsAdrs g0) (sched (p.a - 1) p.fq) 0 start
            (th seed' (forsAdrs g0 0 start) fHon.sk).val fHon.path).log =
          (climb seed' (forsAdrs g0) (sched (p.a - 1) p.fq) 0 start
            (forsLeaf seed' skSeed g0 start).val
            (authPath seed' (forsAdrs g0) (forsLeaf seed' skSeed g0) (sched (p.a - 1) p.fq) [] start)).log := by
          have ha := authPath_length seed' (forsAdrs g0) (forsLeaf_length seed' skSeed g0)
            (sched (p.a - 1) p.fq) [] start
          show (climb seed' (forsAdrs g0) (sched (p.a - 1) p.fq) 0 start
            (forsLeaf seed' skSeed g0 start).val
            (authPath seed' (forsAdrs g0) (forsLeaf seed' skSeed g0) (sched p.a p.fq) [] start)).log = _
          rw [sched_top p.a p.fq hfq, authPath_append,
            climb_append_path _ _ _ _ _ _ _ _ (by rw [ha]; exact Nat.le_refl _)]
        rw [hhon_log] at hbind
        have htc := fors_climb_collision hv seed skSeed wctr hg0 hi (forsIndex_lt p dg i) hbind
        exact Or.inl (htc.mono fun x hx => by
          rw [hlog_eq]
          exact List.mem_append_left _ (List.mem_append_right _ (by simpa [climbTop_log] using hx)))

private theorem forsTops_sk_mem_log (p : Params) (seed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (i t : Nat) (fs : List ForsPart) (f : ForsPart), fs[t]? = some f →
      tweakInput seed (forsAdrs g0 0 ((i + t) * 2 ^ p.a + forsIndex p dg (i + t))) f.sk ∈
        (forsTops p seed g0 dg i fs).log
  | _, _, [], _, h => by simp at h
  | i, 0, f' :: fs, f, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [forsTops]
  | i, t + 1, f' :: fs, f, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [forsTops, Traced.log_bind, Traced.log_pure, th_log, List.append_nil]
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    have ih := forsTops_sk_mem_log p seed g0 dg (i + 1) t fs f h
    rw [show i + 1 + t = i + (t + 1) by omega] at ih
    exact ih

private theorem signFors_getElem? (p : Params) (seed skSeed : Bytes) (g0 : Nat) (dg : Bytes) :
    ∀ (n i t : Nat), t < n →
      (signFors p seed skSeed g0 dg i n)[t]? =
        some ⟨forsSecret seed skSeed g0 ((i + t) * 2 ^ p.a + forsIndex p dg (i + t)),
          authPath seed (forsAdrs g0) (forsLeaf seed skSeed g0) (sched p.a p.fq) []
            ((i + t) * 2 ^ p.a + forsIndex p dg (i + t))⟩
  | 0, _, _, ht => absurd ht (by omega)
  | _ + 1, i, 0, _ => by simp [signFors]
  | n + 1, i, t + 1, ht => by
    simp only [signFors, List.getElem?_cons_succ]
    rw [signFors_getElem? p seed skSeed g0 dg n (i + 1) t (by omega),
      show i + 1 + t = i + (t + 1) by omega]

/-- Complete FORS extraction given that `forsTops` reconstructs `forsMsg p (boundSeed p seed) skSeed idx`:
either a Type-3 `TargetCollision`, or an unopened `ForsPreimage`, or `s.fors = signFors ...` and every
FORS index of `dg` at `idx` was already opened in `qs`. -/
theorem fors_extract {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord)
    (idx : Nat) (dg : Bytes) (fs : List ForsPart) (hidx : idx < 2 ^ p.h)
    (hlen : fs.length = p.k) (hwf : ∀ f ∈ fs, f.path.length = pathLen (sched p.a p.fq))
    (hP0 : (forsTops p (boundSeed p seed) idx dg 0 fs).val.flatten =
      forsMsg p (boundSeed p seed) skSeed idx) :
    TargetCollision p seed skSeed wctr (forsTops p (boundSeed p seed) idx dg 0 fs).log ∨
    ForsPreimage p seed skSeed qs (forsTops p (boundSeed p seed) idx dg 0 fs).log ∨
    (fs = signFors p (boundSeed p seed) skSeed idx dg 0 p.k ∧
      ∀ i < p.k, ForsOpened p seed skSeed qs idx i (forsIndex p dg i)) := by
  let seed' := boundSeed p seed
  have hval_eq : (forsTops p seed' idx dg 0 fs).val =
      (forsTops p seed' idx dg 0 (signFors p seed' skSeed idx dg 0 p.k)).val := by
    have hsign := forsMsg_sign hv seed' skSeed idx dg
    refine flatten_inj_len (by decide : 0 < 32)
      (forsTops_val p hv.fq_lt seed' idx dg 0 fs hwf).2
      (forsTops_val p hv.fq_lt seed' idx dg 0 _ (fun f hf => (signFors_wf p seed' skSeed idx dg p.k 0 f hf).2)).2
      (hP0.trans hsign.symm)
  rcases forsTops_extract_aux hv seed skSeed wctr idx dg hidx p.k 0 fs (by omega) hlen hwf hval_eq
    with hcol | hfs_eq
  · exact Or.inl hcol
  · by_cases hall : ∀ i < p.k, ForsOpened p seed skSeed qs idx i (forsIndex p dg i)
    · exact Or.inr (Or.inr ⟨hfs_eq, hall⟩)
    · refine Or.inr (Or.inl ?_)
      have hex : ∃ i < p.k, ¬ ForsOpened p seed skSeed qs idx i (forsIndex p dg i) :=
        Classical.byContradiction fun hnone =>
          hall fun i hi => Classical.byContradiction fun hnot => hnone ⟨i, hi, hnot⟩
      obtain ⟨i, hi, hnot⟩ := hex
      have hget : fs[i]? = some ⟨forsSecret seed' skSeed idx (i * 2 ^ p.a + forsIndex p dg i),
          authPath seed' (forsAdrs idx) (forsLeaf seed' skSeed idx) (sched p.a p.fq) []
            (i * 2 ^ p.a + forsIndex p dg i)⟩ := by
        rw [hfs_eq]
        simpa using signFors_getElem? p seed' skSeed idx dg p.k 0 i hi
      have hmem := forsTops_sk_mem_log p seed' idx dg 0 i fs _ hget
      rw [Nat.zero_add] at hmem
      exact ⟨idx, i, forsIndex p dg i, hidx, hi, forsIndex_lt p dg i, hnot, hmem⟩

/-! ## Hypertree extraction (`d = 1` and `d = 2`) -/

private theorem top_climb_extract {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) {j hj qj pos : Nat}
    (hj_lt : j < p.d) (hhj : p.heights.getD j 0 = hj) (hqj : p.quats.getD j 0 = qj)
    (hq : 2 * qj ≤ hj) (hpos : pos < 2 ^ hj)
    {pk path : Bytes} (hpk : pk.length = 16) (hpath : path.length = pathLen (sched hj qj))
    (hroot : (climb (boundSeed p seed) (treeAdrs j 0) (sched hj qj) 0 pos pk path).val =
      treeRoot p (boundSeed p seed) skSeed j 0 hj qj) :
    TargetCollision p seed skSeed wctr
      (climb (boundSeed p seed) (treeAdrs j 0) (sched hj qj) 0 pos pk path).log ∨
    (pk = (wotsPublic p (boundSeed p seed) skSeed j pos).val ∧
      path = authPath (boundSeed p seed) (treeAdrs j 0)
        (wotsLeaf p (boundSeed p seed) skSeed j 0 hj) (sched hj qj) [] pos) := by
  let seed' := boundSeed p seed
  let hleaf := wotsLeaf p seed' skSeed j 0 hj
  let hpath_hon := authPath seed' (treeAdrs j 0) hleaf (sched hj qj) [] pos
  by_cases hpair : (pk, path) = ((hleaf pos).val, hpath_hon)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    exact Or.inr ⟨by simpa [hleaf, wotsLeaf] using h1, h2⟩
  · have htr_lt : 0 < 2 ^ (p.h - (p.heights.take (j + 1)).sum) := Nat.two_pow_pos _
    have hhon_climb : (climb seed' (treeAdrs j 0) (sched hj qj) 0 pos (hleaf pos).val hpath_hon).val =
        treeRoot p seed' skSeed j 0 hj qj := by
      rw [climb_authPath seed' _ (leaf := hleaf) (fun _ => wotsPublic_length p seed' skSeed j _),
        treeRoot, sched_sum hj qj hq, Nat.div_eq_of_lt hpos]
    have hbind := climb_binding_pair seed' (treeAdrs j 0) (sched hj qj) 0 pos pk (hleaf pos).val
      path hpath_hon hpk (wotsPublic_length p seed' skSeed j _) hpath
      (authPath_length seed' _ (fun _ => wotsPublic_length p seed' skSeed j _) _ _ _) hpair
      (hroot.trans hhon_climb.symm)
    exact Or.inl (tree_climb_collision hv seed skSeed wctr hj_lt hhj hqj htr_lt hq hpos
      (Or.inl rfl) hbind)

private theorem lower_climbTop_extract {p : Params} (hv : p.Valid) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) {j tr hj qj pos : Nat}
    (hj_lt : j < p.d) (hhj : p.heights.getD j 0 = hj) (hqj : p.quats.getD j 0 = qj)
    (htr : tr < 2 ^ (p.h - (p.heights.take (j + 1)).sum))
    (hq1 : 2 * qj + 1 ≤ hj) (hpos : pos < 2 ^ hj)
    {pk path : Bytes} (hpk : pk.length = 16) (hpath : path.length = pathLen (sched hj qj))
    (htop : (climbTop (boundSeed p seed) (treeAdrs j tr) (sched (hj - 1) qj) pos pk path).val =
      treeTop p (boundSeed p seed) skSeed j tr hj qj) :
    TargetCollision p seed skSeed wctr
      (climbTop (boundSeed p seed) (treeAdrs j tr) (sched (hj - 1) qj) pos pk path).log ∨
    (pk = (wotsPublic p (boundSeed p seed) skSeed j (tr * 2 ^ hj + pos)).val ∧
      path = authPath (boundSeed p seed) (treeAdrs j tr)
        (wotsLeaf p (boundSeed p seed) skSeed j tr hj) (sched hj qj) [] pos) := by
  let seed' := boundSeed p seed
  let hleaf := wotsLeaf p seed' skSeed j tr hj
  let hpath_hon := authPath seed' (treeAdrs j tr) hleaf (sched hj qj) [] pos
  by_cases hpair : (pk, path) = ((hleaf pos).val, hpath_hon)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    exact Or.inr ⟨h1, h2⟩
  · have hhon_top : (climbTop seed' (treeAdrs j tr) (sched (hj - 1) qj) pos
        (hleaf pos).val hpath_hon).val = treeTop p seed' skSeed j tr hj qj := by
      have h1 := climbTop_sign (p := p) seed' skSeed j (tr * 2 ^ hj + pos) hj qj hq1
      have hdiv : (tr * 2 ^ hj + pos) / 2 ^ hj = tr := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos hj), Nat.div_eq_of_lt hpos, Nat.zero_add]
      have hmod : (tr * 2 ^ hj + pos) % 2 ^ hj = pos := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpos]
      rw [hdiv, hmod] at h1
      exact h1
    have hbind := layerTop_binding seed' j tr hj qj pos hq1 pk (hleaf pos).val path hpath_hon
      hpk (wotsPublic_length p seed' skSeed j _) hpath
      (authPath_length seed' _ (fun _ => wotsPublic_length p seed' skSeed j _) _ _ _) hpair
      (htop.trans hhon_top.symm)
    rw [climbTop_log, climbTop_log] at hbind
    have hhon_log : (climb seed' (treeAdrs j tr) (sched (hj - 1) qj) 0 pos
        (hleaf pos).val hpath_hon).log =
      (climb seed' (treeAdrs j tr) (sched (hj - 1) qj) 0 pos
        (hleaf pos).val (authPath seed' (treeAdrs j tr) hleaf (sched (hj - 1) qj) [] pos)).log := by
      have ha := authPath_length seed' (treeAdrs j tr) (leaf := hleaf)
        (fun _ => wotsPublic_length p seed' skSeed j _) (sched (hj - 1) qj) [] pos
      show (climb seed' (treeAdrs j tr) (sched (hj - 1) qj) 0 pos (hleaf pos).val
        (authPath seed' (treeAdrs j tr) hleaf (sched hj qj) [] pos)).log = _
      rw [sched_top hj qj hq1, authPath_append,
        climb_append_path _ _ _ _ _ _ _ _ (by rw [ha]; exact Nat.le_refl _)]
    rw [hhon_log] at hbind
    have htc := tree_climb_collision hv seed skSeed wctr hj_lt hhj hqj htr (by omega) hpos
      (Or.inr ⟨rfl, hq1⟩) hbind
    exact Or.inl (by simpa [climbTop_log] using htc)

private theorem wotsPkFromSig_val_length {p : Params} {seed : Bytes} {j g : Nat}
    {P ctr vals pk : Bytes} (h : (wotsPkFromSig p seed j g P ctr vals).val = some pk) :
    pk.length = 16 := by
  unfold wotsPkFromSig at h
  simp only [Traced.val_bind] at h
  split at h
  · simp at h
  · simp only [Traced.val_bind, Traced.val_pure, Option.some.injEq] at h
    rw [← h]
    exact th_length ..

/-- Complete hypertree extraction across `d = 1` and `d = 2`: from `(layers ... P0).val = some root`,
either a `TargetCollision`, or a `WotsPreimage`, or `P0 = forsMsg p (boundSeed p seed) skSeed idx`
and `Ls` is identical to `signLayers p (boundSeed p seed) skSeed wctr idx 0 0 p.trees (forsMsg ...)`. -/
theorem layers_extract {p : Params} (hp : p.valid = true) (seed skSeed : Bytes)
    (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord)
    (htr : TranscriptValid p seed skSeed wctr qs)
    {idx : Nat} (hidx : idx < 2 ^ p.h) {Ls : List LayerPart} {P0 : Bytes}
    (hLlen : Ls.length = p.trees.length)
    (hLwf : ∀ L ∈ Ls.zip p.trees, L.1.ctr.length = 4 ∧ L.1.chains.length = 16 * p.l ∧
      L.1.path.length = pathLen (sched L.2.1 L.2.2))
    (hlay : (layers p (boundSeed p seed) idx 0 0 p.trees Ls P0).val =
      some (pkRoot p seed skSeed)) :
    TargetCollision p seed skSeed wctr (layers p (boundSeed p seed) idx 0 0 p.trees Ls P0).log ∨
    WotsPreimage p seed skSeed wctr qs (layers p (boundSeed p seed) idx 0 0 p.trees Ls P0).log ∨
    (P0 = forsMsg p (boundSeed p seed) skSeed idx ∧
      Ls = signLayers p (boundSeed p seed) skSeed wctr idx 0 0 p.trees
        (forsMsg p (boundSeed p seed) skSeed idx)) := by
  let seed' := boundSeed p seed
  have hv := (Params.valid_iff p).mp hp
  have hused_valid : ∀ j g, j < p.d → WotsKeyUsed p seed skSeed qs j g →
      let P := honestP p seed' skSeed j g
      (wctr j g P).length = 4 ∧
      (digits p (hash (wotsDigestInput seed' j g P (wctr j g P))).val).isSome := by
    intro j g hj ⟨e, he, heg⟩
    have h := (htr e he).2.2.2.2 j hj
    dsimp only [WotsKeyUsedBy] at heg
    rw [heg] at h
    exact h
  have hd_cases : p.d = 1 ∨ p.d = 2 := by have := hv.d_pos; have := hv.d_le; omega
  rcases hd_cases with hd1 | hd2
  · -- Case d = 1
    cases hh : p.heights with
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
            rw [htrees] at hok hLlen hLwf hlay ⊢
            simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
            cases Ls with
            | nil => simp at hLlen
            | cons L0 Ls' =>
              cases Ls' with
              | cons _ _ => simp at hLlen
              | nil =>
                have hph : p.h = h0 := by simp [Params.h, hh]
                have hidx0 : idx < 2 ^ h0 := hph ▸ hidx
                have hroot_eq : pkRoot p seed skSeed = treeRoot p seed' skSeed 0 0 h0 q0 := by
                  simp [pkRoot, htrees, hd1, seed']
                have ⟨hL0c, hL0ch, hL0p⟩ := hLwf (L0, (h0, q0)) (by simp)
                simp only [layers, Nat.pow_zero, Nat.div_one, Traced.val_bind] at hlay
                cases hr0 : (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).val with
                | none => simp [hr0, seed'] at hlay
                | some pk0 =>
                  change (match (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).val with
                    | none => pure none
                    | some pk => do
                      let root ← climb seed' (treeAdrs 0 (idx / 2 ^ h0)) (sched h0 q0) 0
                        (idx % 2 ^ h0) pk L0.path
                      pure (some root)).val = some (pkRoot p seed skSeed) at hlay
                  rw [hr0] at hlay
                  simp only [Traced.val_bind, Traced.val_pure, Option.some.injEq] at hlay
                  rw [Nat.div_eq_of_lt hidx0, Nat.mod_eq_of_lt hidx0, hroot_eq] at hlay
                  have hlog_lay : (layers p seed' idx 0 0 [(h0, q0)] [L0] P0).log =
                      (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).log ++
                      (climb seed' (treeAdrs 0 0) (sched h0 q0) 0 idx pk0 L0.path).log := by
                    simp only [layers, Nat.pow_zero, Nat.div_one, Traced.log_bind, hr0,
                      Traced.log_pure, List.append_nil, Nat.div_eq_of_lt hidx0, Nat.mod_eq_of_lt hidx0]
                  have hclimb := top_climb_extract hv seed skSeed wctr (j := 0)
                    (by omega) (by simp [hh]) (by simp [hq_eq]) hok.2 hidx0
                    (wotsPkFromSig_val_length hr0) hL0p hlay
                  rcases hclimb with hcol | ⟨rfl, hpath0⟩
                  · exact Or.inl (hcol.mono fun x hx => by rw [hlog_lay]; exact List.mem_append_right _ hx)
                  · have hw0 := wots_layer_extract hp seed skSeed wctr qs (j := 0) (g := idx)
                      (by omega) (by simpa using hidx) hL0c hL0ch (hused_valid 0 idx (by omega)) hr0
                    rcases hw0 with hcol | hpre | ⟨_, hP0, hctr0, hch0⟩
                    · exact Or.inl (hcol.mono fun x hx => by rw [hlog_lay]; exact List.mem_append_left _ hx)
                    · exact Or.inr (Or.inl (hpre.mono fun x hx => by rw [hlog_lay]; exact List.mem_append_left _ hx))
                    · refine Or.inr (Or.inr ⟨hP0, ?_⟩)
                      simp only [signLayers, Nat.pow_zero, Nat.div_one, Nat.div_eq_of_lt hidx0,
                        Nat.mod_eq_of_lt hidx0, List.cons.injEq, and_true]
                      cases L0
                      simp only [LayerPart.mk.injEq] at hctr0 hch0 hpath0 ⊢
                      exact ⟨hctr0, hch0, hpath0⟩
  · -- Case d = 2
    cases hh : p.heights with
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
                rw [htrees] at hok hLlen hLwf hlay ⊢
                obtain ⟨hq0_top, hok1⟩ := treesOK_cons hok
                simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok1
                cases Ls with
                | nil => simp at hLlen
                | cons L0 Ls1 =>
                  cases Ls1 with
                  | nil => simp at hLlen
                  | cons L1 Ls2 =>
                    cases Ls2 with
                    | cons _ _ => simp at hLlen
                    | nil =>
                      have hph : p.h = h0 + h1 := by simp [Params.h, hh]
                      have hidx_sum : idx < 2 ^ (h0 + h1) := hph ▸ hidx
                      let g1 := idx / 2 ^ h0
                      have hg1_lt : g1 < 2 ^ h1 := by
                        apply Nat.div_lt_of_lt_mul
                        rw [← Nat.pow_add]
                        exact hidx_sum
                      have hleaf0_lt : idx % 2 ^ h0 < 2 ^ h0 := Nat.mod_lt idx (Nat.two_pow_pos h0)
                      have hroot_eq : pkRoot p seed skSeed = treeRoot p seed' skSeed 1 0 h1 q1 := by
                        simp [pkRoot, htrees, hd2, seed']
                      have ⟨hL0c, hL0ch, hL0p⟩ := hLwf (L0, (h0, q0)) (by simp)
                      have ⟨hL1c, hL1ch, hL1p⟩ := hLwf (L1, (h1, q1)) (by simp)
                      simp only [layers, Nat.pow_zero, Nat.div_one, Nat.zero_add, Traced.val_bind] at hlay
                      cases hr0 : (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).val with
                      | none => simp [hr0, seed'] at hlay
                      | some pk0 =>
                        change (match (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).val with
                          | none => pure none
                          | some pk => do
                            let next ← climbTop seed' (treeAdrs 0 (idx / 2 ^ h0)) (sched (h0 - 1) q0)
                              (idx % 2 ^ h0) pk L0.path
                            layers p seed' idx 1 h0 [(h1, q1)] [L1] next).val =
                          some (pkRoot p seed skSeed) at hlay
                        rw [hr0] at hlay
                        simp only [Traced.val_bind] at hlay
                        let P1 := (climbTop seed' (treeAdrs 0 g1) (sched (h0 - 1) q0)
                          (idx % 2 ^ h0) pk0 L0.path).val
                        cases hr1 : (wotsPkFromSig p seed' 1 g1 P1 L1.ctr L1.chains).val with
                        | none =>
                          change (match (wotsPkFromSig p seed' 1 g1 P1 L1.ctr L1.chains).val with
                            | none => pure none
                            | some pk => do
                              let root ← climb seed' (treeAdrs 1 (g1 / 2 ^ h1)) (sched h1 q1) 0
                                (g1 % 2 ^ h1) pk L1.path
                              pure (some root)).val = _ at hlay
                          simp [hr1] at hlay
                        | some pk1 =>
                          have hlay1 : (climb seed' (treeAdrs 1 0) (sched h1 q1) 0 g1 pk1 L1.path).val =
                              treeRoot p seed' skSeed 1 0 h1 q1 := by
                            change (match (wotsPkFromSig p seed' 1 g1 P1 L1.ctr L1.chains).val with
                              | none => pure none
                              | some pk => do
                                let root ← climb seed' (treeAdrs 1 (g1 / 2 ^ h1)) (sched h1 q1) 0
                                  (g1 % 2 ^ h1) pk L1.path
                                pure (some root)).val = some (pkRoot p seed skSeed) at hlay
                            rw [hr1] at hlay
                            simp only [Traced.val_bind, Traced.val_pure, Option.some.injEq,
                              Nat.div_eq_of_lt hg1_lt, Nat.mod_eq_of_lt hg1_lt, hroot_eq] at hlay
                            exact hlay
                          have hlog_lay : (layers p seed' idx 0 0 [(h0, q0), (h1, q1)] [L0, L1] P0).log =
                              (wotsPkFromSig p seed' 0 idx P0 L0.ctr L0.chains).log ++
                              (climbTop seed' (treeAdrs 0 g1) (sched (h0 - 1) q0) (idx % 2 ^ h0) pk0 L0.path).log ++
                              (wotsPkFromSig p seed' 1 g1 P1 L1.ctr L1.chains).log ++
                              (climb seed' (treeAdrs 1 0) (sched h1 q1) 0 g1 pk1 L1.path).log := by
                            simp only [layers, Nat.pow_zero, Nat.div_one, Nat.zero_add,
                              Traced.log_bind, hr0, hr1, Traced.log_pure, List.append_nil,
                              Nat.div_eq_of_lt hg1_lt, Nat.mod_eq_of_lt hg1_lt, List.append_assoc, g1, P1]
                          -- Step 1: top layer (layer 1) climb
                          have hclimb1 := top_climb_extract hv seed skSeed wctr (j := 1)
                            (by omega) (by simp [hh]) (by simp [hq_eq]) hok1.2 hg1_lt
                            (wotsPkFromSig_val_length hr1) hL1p hlay1
                          rcases hclimb1 with hcol | ⟨rfl, hpath1⟩
                          · exact Or.inl (hcol.mono fun x hx => by
                              rw [hlog_lay]; exact List.mem_append_right _ hx)
                          -- Step 2: top layer (layer 1) WOTS
                          · have hg1_dom : g1 < 2 ^ (p.h - (p.heights.take 1).sum) := by
                              have : p.h - (p.heights.take 1).sum = h1 := by simp [hph, hh]
                              rw [this]; exact hg1_lt
                            have hw1 := wots_layer_extract hp seed skSeed wctr qs (j := 1) (g := g1)
                              (by omega) hg1_dom hL1c hL1ch (hused_valid 1 g1 (by omega)) hr1
                            rcases hw1 with hcol | hpre | ⟨_, hP1, hctr1, hch1⟩
                            · exact Or.inl (hcol.mono fun x hx => by
                                rw [hlog_lay]
                                exact List.mem_append_left _ (List.mem_append_right _ hx))
                            · exact Or.inr (Or.inl (hpre.mono fun x hx => by
                                rw [hlog_lay]
                                exact List.mem_append_left _ (List.mem_append_right _ hx)))
                            -- Step 3: bottom layer (layer 0) folded top climb
                            · have hhonP1 : honestP p seed' skSeed 1 g1 =
                                  treeTop p seed' skSeed 0 g1 h0 q0 := by
                                simp [honestP, hh, hq_eq]
                              rw [hhonP1] at hP1 hctr1 hch1
                              have hclimb0 := lower_climbTop_extract hv seed skSeed wctr (j := 0)
                                (tr := g1) (by omega) (by simp [hh]) (by simp [hq_eq])
                                (by have : p.h - (p.heights.take 1).sum = h1 := by simp [hph, hh]
                                    rw [this]; exact hg1_lt)
                                hq0_top hleaf0_lt (wotsPkFromSig_val_length hr0) hL0p hP1
                              rcases hclimb0 with hcol | ⟨hpk0_eq, hpath0⟩
                              · exact Or.inl (hcol.mono fun x hx => by
                                  rw [hlog_lay]
                                  exact List.mem_append_left _ (List.mem_append_left _
                                    (List.mem_append_right _ hx)))
                              -- Step 4: bottom layer (layer 0) WOTS
                              · have hidx_eq : g1 * 2 ^ h0 + idx % 2 ^ h0 = idx := by
                                  dsimp only [g1]
                                  rw [Nat.mul_comm, Nat.div_add_mod]
                                rw [hidx_eq] at hpk0_eq
                                rw [hpk0_eq] at hr0
                                have hw0 := wots_layer_extract hp seed skSeed wctr qs (j := 0) (g := idx)
                                  (by omega) (by simpa using hidx) hL0c hL0ch
                                  (hused_valid 0 idx (by omega)) hr0
                                rcases hw0 with hcol | hpre | ⟨_, hP0, hctr0, hch0⟩
                                · exact Or.inl (hcol.mono fun x hx => by
                                    rw [hlog_lay]
                                    exact List.mem_append_left _ (List.mem_append_left _
                                      (List.mem_append_left _ hx)))
                                · exact Or.inr (Or.inl (hpre.mono fun x hx => by
                                    rw [hlog_lay]
                                    exact List.mem_append_left _ (List.mem_append_left _
                                      (List.mem_append_left _ hx))))
                                · refine Or.inr (Or.inr ⟨hP0, ?_⟩)
                                  have hdiv1 : idx / 2 ^ h0 / 2 ^ h1 = 0 := Nat.div_eq_of_lt hg1_lt
                                  have hmod1 : idx / 2 ^ h0 % 2 ^ h1 = g1 := Nat.mod_eq_of_lt hg1_lt
                                  simp only [signLayers, Nat.pow_zero, Nat.div_one, Nat.zero_add,
                                    hdiv1, hmod1, List.cons.injEq, and_true]
                                  cases L0; cases L1
                                  simp only [LayerPart.mk.injEq] at hctr0 hch0 hpath0 hctr1 hch1 hpath1 ⊢
                                  exact ⟨⟨hctr0, hch0, hpath0⟩, ⟨hctr1, hch1, hpath1⟩⟩

/-! ## Main Theorem: Deterministic SUF-CMA Forgery Extraction -/

/-- **Deterministic SUF-CMA Forgery Extraction**: for every hash function (`HashModel`), every
valid parameter set (`d = 1` or `d = 2`, mixed arity, folded tops, counter-last message digest,
parameter-bound seed `PK.seed′ = boundSeed p seed`), every 16-byte `PK.seed`, `SK.seed`,
deterministic WOTS+C counter function `wctr`, and valid signing transcript `qs`, if `verify` accepts
`(ctx*, msg*, sig*)` under `PK.seed ∥ PK.root` and `(ctx*, msg*, sig*)` is distinct from every
signed `(e.ctx, e.msg, (e.sig ...).bytes)` in `qs`, then one of the four explicit events holds:
1. `TargetCollision`: same-address `Trunc16` collision against an honest key-determined input;
2. `WotsPreimage`: honest WOTS+C chain value strictly below the published position (or `w − 1`);
3. `ForsPreimage`: honest FORS secret value of an unopened leaf;
4. `ForsSubsetHit`: FORS subset + zero-bits hit on a fresh Type-6 message digest input (different from
   every signed Type-6 input in `qs`). -/
theorem suf_cma_extraction {p : Params} (hp : p.valid = true) {seed skSeed : Bytes}
    (hseed : seed.length = 16) (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord)
    (htr : TranscriptValid p seed skSeed wctr qs)
    {ctx msg sig : Bytes}
    (hver : verify p (seed ++ pkRoot p seed skSeed) ctx msg sig = true)
    (hfresh : ∀ e ∈ qs, (ctx, msg, sig) ≠ (e.ctx, e.msg, (e.sig p seed skSeed wctr).bytes)) :
    let log := (verifyT p (seed ++ pkRoot p seed skSeed) ctx msg sig).log
    TargetCollision p seed skSeed wctr log ∨
    WotsPreimage p seed skSeed wctr qs log ∨
    ForsPreimage p seed skSeed qs log ∨
    ForsSubsetHit p seed skSeed qs ctx msg sig := by
  have hv := (Params.valid_iff p).mp hp
  have hroot_len : (pkRoot p seed skSeed).length = 16 := treeRoot_length ..
  have hpk_len : (seed ++ pkRoot p seed skSeed).length = 32 := by rw [List.length_append, hseed, hroot_len]
  have hseed'_len : (boundSeed p seed).length = 16 := boundSeed_length p seed
  unfold verify verifyT at hver
  split at hver
  · rename_i hcond
    obtain ⟨-, -, hctx, hsig_len⟩ := hcond
    have hwf := parse_wellFormed p sig hsig_len
    obtain ⟨hsr, hsctr, hsf_len, hsf_wf, hsL_len, hsL_wf⟩ := hwf
    have htake_pk : (seed ++ pkRoot p seed skSeed).take 16 = seed := List.take_left' hseed
    have hdrop_pk : (seed ++ pkRoot p seed skSeed).drop 16 = pkRoot p seed skSeed := List.drop_left' hseed
    rw [htake_pk, hdrop_pk] at hver
    simp only [Traced.val_bind, boundSeedT_val] at hver
    split at hver
    · rename_i hzero
      simp only [Traced.val_bind, Traced.val_pure, decide_eq_true_eq] at hver
      let s := parse p sig
      let seed' := boundSeed p seed
      let root := pkRoot p seed skSeed
      let dg := (hash (msgInput seed' root s.r ctx msg s.ctr)).val
      let idx := leafIndex p dg
      let P0 := (forsTops p seed' idx dg 0 s.fors).val.flatten
      have hlog_ver : (verifyT p (seed ++ root) ctx msg sig).log =
          [bindInput p seed] ++
          [msgInput seed' root s.r ctx msg s.ctr] ++
          (forsTops p seed' idx dg 0 s.fors).log ++
          (layers p seed' idx 0 0 p.trees s.layers P0).log := by
        unfold verifyT
        rw [ite_eq_left ⟨hp, hpk_len, hctx, hsig_len⟩, htake_pk, hdrop_pk]
        simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log, hzero, ↓reduceIte,
          Traced.log_pure, List.append_nil, List.append_assoc, s, seed', root, dg, idx, P0]
      have hidx_lt : idx < 2 ^ p.h := leafIndex_lt p dg
      -- Extract through the hypertree layers
      rcases layers_extract hp seed skSeed wctr qs htr hidx_lt hsL_len hsL_wf hver
        with hcol | hpre | ⟨hP0_eq, hlayers_eq⟩
      · exact Or.inl (hcol.mono fun x hx => by rw [hlog_ver]; exact List.mem_append_right _ hx)
      · exact Or.inr (Or.inl (hpre.mono fun x hx => by rw [hlog_ver]; exact List.mem_append_right _ hx))
      -- Extract through FORS
      · rcases fors_extract hv seed skSeed wctr qs idx dg s.fors hidx_lt hsf_len
            (fun f hf => (hsf_wf f hf).2) hP0_eq
          with hcol | hfpre | ⟨hfors_eq, hopened⟩
        · exact Or.inl (hcol.mono fun x hx => by
            rw [hlog_ver]; exact List.mem_append_left _ (List.mem_append_right _ hx))
        · exact Or.inr (Or.inr (Or.inl (hfpre.mono fun x hx => by
            rw [hlog_ver]; exact List.mem_append_left _ (List.mem_append_right _ hx))))
        -- Show Type-6 message digest input is strictly fresh (no Event (e))
        · refine Or.inr (Or.inr (Or.inr ⟨?_, hzero, hopened⟩))
          intro e he hmsg_eq
          obtain ⟨he_ctx, he_r, he_ctr, -, -⟩ := htr e he
          obtain ⟨-, -, hr_eq, hctx_eq, hmsg_eq', hctr_eq⟩ :=
            msgInput_inj hseed'_len hseed'_len hroot_len hroot_len hsr he_r hctx he_ctx hsctr he_ctr hmsg_eq
          have hs_eq : s = e.sig p seed skSeed wctr := by
            have hdg_eq : dg = e.digest p seed skSeed := by
              dsimp only [dg, SignRecord.digest]
              rw [hmsg_eq]
            have hidx_eq : idx = e.leaf p seed skSeed := by
              dsimp only [idx, SignRecord.leaf]
              rw [hdg_eq]
            dsimp only [s] at hr_eq hctr_eq hfors_eq hlayers_eq ⊢
            cases hs_mk : parse p sig with
            | mk r' ctr' fors' layers' =>
              rw [hs_mk] at hr_eq hctr_eq hfors_eq hlayers_eq
              simp only [SignRecord.sig, sign, SigParts.mk.injEq]
              exact ⟨hr_eq, hctr_eq, hfors_eq.trans (by rw [hidx_eq, hdg_eq]; rfl),
                hlayers_eq.trans (by rw [hidx_eq]; rfl)⟩
          have hsig_eq : sig = (e.sig p seed skSeed wctr).bytes := by
            rw [← parse_bytes p sig hsig_len]
            exact congrArg SigParts.bytes hs_eq
          exact hfresh e he (by rw [hctx_eq, hmsg_eq', hsig_eq])
    · simp at hver
  · simp at hver

/-- EUF-CMA corollary: if `(ctx*, msg*)` was never signed in `qs`, then the exact same four events cover
every accepting verification. -/
theorem euf_cma_extraction {p : Params} (hp : p.valid = true) {seed skSeed : Bytes}
    (hseed : seed.length = 16) (wctr : Nat → Nat → Bytes → Bytes) (qs : List SignRecord)
    (htr : TranscriptValid p seed skSeed wctr qs)
    {ctx msg sig : Bytes}
    (hver : verify p (seed ++ pkRoot p seed skSeed) ctx msg sig = true)
    (hfresh : ∀ e ∈ qs, (ctx, msg) ≠ (e.ctx, e.msg)) :
    let log := (verifyT p (seed ++ pkRoot p seed skSeed) ctx msg sig).log
    TargetCollision p seed skSeed wctr log ∨
    WotsPreimage p seed skSeed wctr qs log ∨
    ForsPreimage p seed skSeed qs log ∨
    ForsSubsetHit p seed skSeed qs ctx msg sig :=
  suf_cma_extraction hp hseed wctr qs htr hver fun e he h =>
    hfresh e he (by cases h; rfl)

/-! ## Domain soundness of `verifyT.log` -/

private theorem climb_log_inDomain {p : Params} (seed : Bytes) (adrs : Nat → Nat → Adrs)
    (bs : List Nat) (pos : Nat)
    (hadrs : ∀ k m, k < bs.length → m = pos / 2 ^ (bs.take (k + 1)).sum →
      (adrs (k + 1) m).InDomain p ∧ adrs (k + 1) m ≠ .params)
    (node path : Bytes) :
    ∀ x ∈ (climb seed adrs bs 0 pos node path).log,
      ∃ a payload, a.InDomain p ∧ a ≠ .params ∧ x = tweakInput seed a payload := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < bs.length := by rwa [climb_log_length] at hk
  obtain ⟨payload, hp⟩ := climb_log_getElem? seed adrs bs 0 pos node path k hk'
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hp
  obtain ⟨hdom, hne⟩ := hadrs k _ hk' rfl
  exact ⟨adrs (k + 1) (pos / 2 ^ (bs.take (k + 1)).sum), payload, hdom, hne, by simpa using hp⟩

private theorem chain_log_inDomain {p : Params} (seed : Bytes) {j g i : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) (hi : i < p.l)
    (x : Bytes) (start s : Nat) (hs : start + s ≤ p.w - 1) :
    ∀ u ∈ (chain seed j g i x start s).log,
      ∃ a payload, a.InDomain p ∧ a ≠ .params ∧ u = tweakInput seed a payload := by
  intro u hu
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
  have hr' : r < s := by rwa [chain_log_length] at hr
  have hget := chain_log_getElem? seed j g i x start s r hr'
  rw [List.getElem?_eq_getElem hr, Option.some.injEq] at hget
  exact ⟨.wotsHash j g i (start + r), _, ⟨hj, hg, hi, by omega⟩, (fun h => by cases h), hget⟩

private theorem chainEnds_log_inDomain {p : Params} (seed : Bytes) {j g : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) :
    ∀ (cs : List Nat) (vals : Bytes) (i : Nat),
      i + cs.length ≤ p.l → (∀ c ∈ cs, c < p.w) →
      ∀ u ∈ (chainEnds p seed j g cs vals i).log,
        ∃ a payload, a.InDomain p ∧ a ≠ .params ∧ u = tweakInput seed a payload
  | [], _, _, _, _, _, hu => by simp [chainEnds] at hu
  | c :: cs, vals, i, hlen, hlt, u, hu => by
    simp only [chainEnds, Traced.log_bind, Traced.log_pure, List.append_nil, List.mem_append] at hu
    rcases hu with hu1 | hu2
    · have hc := hlt c (List.mem_cons_self ..)
      exact chain_log_inDomain seed hj hg (by simp at hlen; omega) _ c (p.w - 1 - c) (by omega) u hu1
    · exact chainEnds_log_inDomain seed hj hg cs (vals.drop 16) (i + 1) (by simp at hlen; omega)
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) u hu2

private theorem wotsPkFromSig_log_inDomain {p : Params} (seed : Bytes) {j g : Nat}
    (hj : j < p.d) (hg : g < 2 ^ (p.h - (p.heights.take j).sum)) (P ctr vals : Bytes) :
    ∀ u ∈ (wotsPkFromSig p seed j g P ctr vals).log,
      ∃ a payload, a.InDomain p ∧ a ≠ .params ∧ u = tweakInput seed a payload := by
  intro u hu
  unfold wotsPkFromSig at hu
  simp only [Traced.log_bind, hash_log] at hu
  cases hcs : digits p (hash (wotsDigestInput seed j g P ctr)).val with
  | none =>
    simp only [hcs, Traced.log_pure, List.append_nil, List.mem_singleton] at hu
    exact ⟨.wotsDigest j g, P ++ ctr, ⟨hj, hg⟩, (fun h => by cases h), hu⟩
  | some cs =>
    simp only [hcs, Traced.log_bind, Traced.log_pure, th_log, List.append_nil, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with rfl | hu1 | rfl
    · exact ⟨.wotsDigest j g, P ++ ctr, ⟨hj, hg⟩, (fun h => by cases h), rfl⟩
    · exact chainEnds_log_inDomain seed hj hg cs vals 0 (by rw [digits_length hcs]; omega)
        (digits_lt hcs) u hu1
    · exact ⟨.wotsPk j g, _, ⟨hj, hg⟩, (fun h => by cases h), rfl⟩

private theorem forsTops_log_inDomain {p : Params} (hv : p.Valid) (seed : Bytes)
    {g0 : Nat} (hg0 : g0 < 2 ^ p.h) (dg : Bytes) :
    ∀ (i : Nat) (fs : List ForsPart), i + fs.length ≤ p.k →
      ∀ u ∈ (forsTops p seed g0 dg i fs).log,
        ∃ a payload, a.InDomain p ∧ a ≠ .params ∧ u = tweakInput seed a payload
  | _, [], _, _, hu => by simp [forsTops] at hu
  | i, f :: fs, hlen, u, hu => by
    have hfq := hv.fq_lt
    have hi : i < p.k := by simp at hlen; omega
    simp only [forsTops, Traced.log_bind, Traced.log_pure, th_log, climbTop_log,
      List.append_nil, List.mem_append, List.mem_singleton] at hu
    rcases hu with rfl | hu1 | hu2
    · have h0 := Adrs.fors_node_inDomain hv hg0 (Nat.zero_le _) hi (forsIndex_lt p dg i)
      exact ⟨.forsTree g0 0 (i * 2 ^ p.a + forsIndex p dg i), f.sk,
        by simpa [shift] using h0, (fun h => by cases h), rfl⟩
    · refine climb_log_inDomain seed (forsAdrs g0) (sched (p.a - 1) p.fq) (i * 2 ^ p.a + forsIndex p dg i) ?_ _ _ u hu1
      intro k m hk rfl
      have hfq' : 2 * p.fq ≤ p.a - 1 := by omega
      have hk' : k < p.a - 1 - p.fq := by rwa [sched_length (p.a - 1) p.fq hfq'] at hk
      rw [sched_take_sum (p.a - 1) p.fq (k + 1) hfq', Nat.min_eq_left (by omega)]
      exact ⟨Adrs.fors_node_inDomain hv hg0 (by omega) hi (forsIndex_lt p dg i), fun h => by cases h⟩
    · exact forsTops_log_inDomain hv seed hg0 dg (i + 1) fs (by simp at hlen; omega) u hu2

private theorem layers_log_inDomain {p : Params} (hv : p.Valid) (seed : Bytes)
    {idx : Nat} (hidx : idx < 2 ^ p.h) (Ls : List LayerPart) (P0 : Bytes)
    (hLlen : Ls.length = p.trees.length) :
    ∀ u ∈ (layers p seed idx 0 0 p.trees Ls P0).log,
      ∃ a payload, a.InDomain p ∧ a ≠ .params ∧ u = tweakInput seed a payload := by
  intro u hlay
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
            rw [htrees] at hok hLlen hlay
            simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
            cases Ls with
            | nil => simp at hLlen
            | cons L0 Ls' =>
              cases Ls' with
              | cons _ _ => simp at hLlen
              | nil =>
                simp only [layers, Nat.pow_zero, Nat.div_one, Traced.log_bind, List.mem_append] at hlay
                rcases hlay with hw0 | hrest
                · exact wotsPkFromSig_log_inDomain seed (by omega) (by simpa using hidx) _ _ _ u hw0
                · cases hr0 : (wotsPkFromSig p seed 0 idx P0 L0.ctr L0.chains).val with
                  | none => simp [hr0] at hrest
                  | some pk0 =>
                    simp only [hr0, Traced.log_bind, Traced.log_pure, List.append_nil] at hrest
                    have hph : p.h = h0 := by simp [Params.h, hh]
                    have hidx0 : idx < 2 ^ h0 := hph ▸ hidx
                    rw [Nat.div_eq_of_lt hidx0, Nat.mod_eq_of_lt hidx0] at hrest
                    refine climb_log_inDomain seed (treeAdrs 0 0) (sched h0 q0) idx ?_ pk0 L0.path u hrest
                    intro k m hk rfl
                    have hk' : k < h0 - q0 := by rwa [sched_length h0 q0 hok.2] at hk
                    rw [sched_take_sum h0 q0 (k + 1) hok.2, Nat.min_eq_left (by omega)]
                    refine ⟨?_, fun h => by cases h⟩
                    simpa [treeAdrs, hh, hq_eq] using
                      Adrs.tree_node_inDomain (p := p) (j := 0) (tr := 0) (t := k + 1) (pos := idx)
                        (by omega) (Nat.two_pow_pos _) (by omega)
                        (by simp [hh, hq_eq]; omega) (by simp [hh, hq_eq]; exact hok.2)
                        (by simp [hh]; exact hidx0)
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
                rw [htrees] at hok hLlen hlay
                obtain ⟨hq0_top, hok1⟩ := treesOK_cons hok
                simp only [treesOK, Bool.and_eq_true, decide_eq_true_eq] at hok1
                cases Ls with
                | nil => simp at hLlen
                | cons L0 Ls1 =>
                  cases Ls1 with
                  | nil => simp at hLlen
                  | cons L1 Ls2 =>
                    cases Ls2 with
                    | cons _ _ => simp at hLlen
                    | nil =>
                      have hph : p.h = h0 + h1 := by simp [Params.h, hh]
                      have hidx_sum : idx < 2 ^ (h0 + h1) := hph ▸ hidx
                      let g1 := idx / 2 ^ h0
                      have hg1_lt : g1 < 2 ^ h1 := by
                        apply Nat.div_lt_of_lt_mul
                        rw [← Nat.pow_add]
                        exact hidx_sum
                      have hg1_dom : g1 < 2 ^ (p.h - (p.heights.take 1).sum) := by
                        have : p.h - (p.heights.take 1).sum = h1 := by simp [hph, hh]
                        rw [this]; exact hg1_lt
                      simp only [layers, Nat.pow_zero, Nat.div_one, Nat.zero_add,
                        Traced.log_bind, List.mem_append] at hlay
                      rcases hlay with hw0 | hrest
                      · exact wotsPkFromSig_log_inDomain seed (by omega) (by simpa using hidx) _ _ _ u hw0
                      · cases hr0 : (wotsPkFromSig p seed 0 idx P0 L0.ctr L0.chains).val with
                        | none => simp [hr0] at hrest
                        | some pk0 =>
                          simp only [hr0, Traced.log_bind, climbTop_log, List.mem_append] at hrest
                          rcases hrest with hc0 | hw1 | hrest1
                          · refine climb_log_inDomain seed (treeAdrs 0 g1) (sched (h0 - 1) q0)
                              (idx % 2 ^ h0) ?_ pk0 L0.path u hc0
                            intro k m hk rfl
                            have hq0' : 2 * q0 ≤ h0 - 1 := by omega
                            have hk' : k < h0 - 1 - q0 := by rwa [sched_length (h0 - 1) q0 hq0'] at hk
                            rw [sched_take_sum (h0 - 1) q0 (k + 1) hq0', Nat.min_eq_left (by omega)]
                            refine ⟨?_, fun h => by cases h⟩
                            simpa [treeAdrs, hh, hq_eq, g1] using
                              Adrs.tree_node_inDomain (p := p) (j := 0) (tr := g1) (t := k + 1)
                                (pos := idx % 2 ^ h0) (by omega) hg1_dom (by omega)
                                (by simp [hh, hq_eq]; omega) (by simp [hh, hq_eq]; omega)
                                (by simp [hh]; exact Nat.mod_lt idx (Nat.two_pow_pos h0))
                          · exact wotsPkFromSig_log_inDomain seed (by omega) hg1_dom _ _ _ u hw1
                          · cases hr1 : (wotsPkFromSig p seed 1 (idx / 2 ^ h0)
                                (climbTop seed (treeAdrs 0 (idx / 2 ^ h0)) (sched (h0 - 1) q0)
                                  (idx % 2 ^ h0) pk0 L0.path).val L1.ctr L1.chains).val with
                            | none => simp [hr1] at hrest1
                            | some pk1 =>
                              simp only [hr1, Traced.log_bind, Traced.log_pure, List.append_nil] at hrest1
                              have hdiv1 : idx / 2 ^ h0 / 2 ^ h1 = 0 := Nat.div_eq_of_lt hg1_lt
                              have hmod1 : idx / 2 ^ h0 % 2 ^ h1 = g1 := Nat.mod_eq_of_lt hg1_lt
                              rw [hdiv1, hmod1] at hrest1
                              refine climb_log_inDomain seed (treeAdrs 1 0) (sched h1 q1) g1 ?_ pk1 L1.path u hrest1
                              intro k m hk rfl
                              have hk' : k < h1 - q1 := by rwa [sched_length h1 q1 hok1.2] at hk
                              rw [sched_take_sum h1 q1 (k + 1) hok1.2, Nat.min_eq_left (by omega)]
                              refine ⟨?_, fun h => by cases h⟩
                              simpa [treeAdrs, hh, hq_eq] using
                                Adrs.tree_node_inDomain (p := p) (j := 1) (tr := 0) (t := k + 1)
                                  (pos := g1) (by omega) (Nat.two_pow_pos _) (by omega)
                                  (by simp [hh, hq_eq]; omega) (by simp [hh, hq_eq]; exact hok1.2)
                                  (by simp [hh]; exact hg1_lt)

/-- Every hash input in `(verifyT p pk ctx msg sig).log` is either the step-0 seed-derivation input
`bindInput p (pk.take 16)` (type 9) or `tweakInput (boundSeed p (pk.take 16)) a payload` with
`a.InDomain p` and `a ≠ .params`. -/
theorem verifyT_log_inDomain {p : Params} {pk ctx msg sig : Bytes} :
    ∀ u ∈ (verifyT p pk ctx msg sig).log,
      u = bindInput p (pk.take 16) ∨
      ∃ a payload, a.InDomain p ∧ a ≠ .params ∧
        u = tweakInput (boundSeed p (pk.take 16)) a payload := by
  intro u hu
  unfold verifyT at hu
  split at hu
  · rename_i hcond
    have hv := (Params.valid_iff p).mp hcond.1
    have hwf := parse_wellFormed p sig hcond.2.2.2
    simp only [Traced.log_bind, boundSeedT_val, boundSeedT_log, hash_log,
      List.mem_append, List.mem_singleton] at hu
    rcases hu with rfl | hrest
    · exact Or.inl rfl
    · split at hrest
      · simp only [Traced.log_bind, Traced.log_pure, List.append_nil, List.mem_append] at hrest
        rcases hrest with rfl | hfors | hlay
        · exact Or.inr ⟨.msgDigest, _, trivial, (fun h => by cases h), rfl⟩
        · exact Or.inr (forsTops_log_inDomain hv _ (leafIndex_lt p _) _ 0 _ (by rw [hwf.2.2.1]; omega) u hfors)
        · exact Or.inr (layers_log_inDomain hv _ (leafIndex_lt p _) _ _ hwf.2.2.2.2.1 u hlay)
      · simp only [Traced.log_pure, List.not_mem_nil, or_false] at hrest
        exact Or.inr ⟨.msgDigest, _, trivial, (fun h => by cases h), hrest⟩
  · simp at hu

end Security
end BSlhDsa128
