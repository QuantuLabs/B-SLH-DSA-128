import BSlhDsa128.Security.Hedged
import BSlhDsa128.Theorems.Binding
import BSlhDsa128.Sha256

/-! # SPEC HMAC-SHA-256 randomiser security (deterministic and hedged modes)

Models the randomiser `R` exactly as `docs/SPEC.md` "Randomiser" specifies:

    R = Trunc16(HMAC-SHA-256(SK.prf, rand (16) ∥ outer (4) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ M))

with `SK.prf ← unifSecret` uniform and independent of `(SK.seed, Y_pub, Y_sec)`, and BOTH hash
calls of HMAC-SHA-256 (inner `H(hmacBlock 0x36 SK.prf ∥ m)` and outer
`H(hmacBlock 0x5c SK.prf ∥ inner)`) going to the game's single random oracle shared with key
generation, the adversary, the message-counter search, and verification:

- **Deterministic mode** (`sufCmaGameUniformPubHmacDet`): `rand = PK.seed`, no artificial cache
  (repeated `(ctx, msg)` queries automatically produce the same `R` and counter via the oracle).
  More generally, `sufCmaGameUniformPubHmacFixed` covers any fixed 16-byte `randFixed` (including
  a stuck-constant RNG).
- **Hedged mode** (`sufCmaGameUniformPubHmacHedged`): draws fresh `rand ← unifSecret` on every
  signing query with `ctx.length ≤ 255`.

Main results:
- `specRandomiser_vector_check`: kernel `decide +kernel` check that `specRandomiser` with
  `BSlhDsa128.Sha256.hash` reproduces the exact 16-byte `R` (`5c41cdff...0d579bec`) of
  `vectors/vectors.jsonl`.
- `rom_suf_cma_security_uniform_pub_hmac_det` / `B_SLH_DSA_128_suf_cma_uniform_pub_hmac_det_tight`:
  for `B_SLH_DSA_128` (`q ≤ 2^34`, `maxWotsCtr, maxMsgCtr ≤ 2^32`):
  `Pr[win] ≤ (17·Q + 3441) / 2^130 + q·(q − 1) / 2^257`.
- `rom_suf_cma_security_uniform_pub_hmac_hedged` / `B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_tight`:
  for `B_SLH_DSA_128` (`q ≤ 2^34`, `maxWotsCtr, maxMsgCtr ≤ 2^32`):
  `Pr[win] ≤ (13·Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^128 + q·(q − 1) / 2^257`. -/

namespace BSlhDsa128
namespace Security

open NNQ Dist BSlhDsa128.Sets

/-! ## Section 1: SPEC HMAC-SHA-256 randomiser definitions, vector check, and domain separation -/

/-- Inner hash input of HMAC-SHA-256 (FIPS 198-1): `(SK.prf ∥ 0^48) ⊕ 0x36^64 ∥ msg`. -/
def hmacInnerInput (key msg : Bytes) : Bytes :=
  hmacBlock 0x36 key ++ msg

/-- Outer hash input of HMAC-SHA-256 (FIPS 198-1): `(SK.prf ∥ 0^48) ⊕ 0x5c^64 ∥ inner`. -/
def hmacOuterInput (key inner : Bytes) : Bytes :=
  hmacBlock 0x5c key ++ inner

/-- SPEC "Randomiser" input message: `rand (16) ∥ outer (4) ∥ 0x00 ∥ len(ctx) (1) ∥ ctx ∥ msg`. -/
def randomiserMsg (rand : Bytes) (outer : Nat) (ctx msg : Bytes) : Bytes :=
  rand ++ be outer 4 ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg

/-- HMAC-SHA-256 over any `[HashModel]` (two oracle calls: inner then outer). -/
def hmacSha256 [HashModel] (key msg : Bytes) : Vector UInt8 32 :=
  HashModel.sha256 (hmacOuterInput key (HashModel.sha256 (hmacInnerInput key msg)).toList)

/-- SPEC randomiser `Trunc16(HMAC-SHA-256(SK.prf, rand ∥ outer ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ msg))`. -/
def specRandomiser [HashModel] (skPrf rand : Bytes) (outer : Nat) (ctx msg : Bytes) : Bytes :=
  (hmacSha256 skPrf (randomiserMsg rand outer ctx msg)).toList.take 16

/-- Kernel check: `specRandomiser` with `BSlhDsa128.Sha256.hash` on the SPEC test-vector inputs
(`SK.prf = 02..02`, `rand = PK.seed = 03..03`, `outer = 0`, `ctx = "fv-test"`, `M = 00 01 .. 1f`)
gives the exact 16-byte randomiser `5c41cdffe786afa34d73aa9f0d579bec` of `vectors/vectors.jsonl`. -/
theorem specRandomiser_vector_check :
    @specRandomiser ⟨Sha256.hash⟩ (List.replicate 16 0x02) (List.replicate 16 0x03) 0
      [0x66, 0x76, 0x2d, 0x74, 0x65, 0x73, 0x74]
      ((List.range 32).map UInt8.ofNat) =
      [0x5c, 0x41, 0xcd, 0xff, 0xe7, 0x86, 0xaf, 0xa3, 0x4d, 0x73, 0xaa, 0x9f, 0x0d, 0x57, 0x9b, 0xec] := by
  decide +kernel

/-- Whether hash input `u` starts with the 64-byte inner or outer HMAC key block for `skPrf`. -/
def isHmacKeyed (skPrf u : Bytes) : Prop :=
  u.take 64 = hmacBlock 0x36 skPrf ∨ u.take 64 = hmacBlock 0x5c skPrf

theorem hmacBlock_length (pad : UInt8) {key : Bytes} (hk : key.length = 16) :
    (hmacBlock pad key).length = 64 := by
  simp [hmacBlock, hk]

private theorem hmacBlock_take16 (pad : UInt8) {key : Bytes} (hk : key.length = 16) :
    (hmacBlock pad key).take 16 = key.map (· ^^^ pad) := by
  unfold hmacBlock
  rw [List.map_append, List.take_left' (by simp [hk])]

private theorem hmacBlock_get16 (pad : UInt8) {key : Bytes} (hk : key.length = 16) :
    (hmacBlock pad key)[16]? = some pad := by
  unfold hmacBlock
  rw [List.map_append, List.getElem?_append_right (by simp [hk])]
  simp [hk]

theorem hmacInnerInput_ne_hmacOuterInput {k1 k2 : Bytes} (hk1 : k1.length = 16)
    (hk2 : k2.length = 16) (m1 m2 : Bytes) :
    hmacInnerInput k1 m1 ≠ hmacOuterInput k2 m2 := by
  intro heq
  have h16 := congrArg (fun xs : Bytes => xs[16]?) heq
  unfold hmacInnerInput hmacOuterInput at h16
  rw [List.getElem?_append_left (by rw [hmacBlock_length 0x36 hk1]; decide),
    List.getElem?_append_left (by rw [hmacBlock_length 0x5c hk2]; decide),
    hmacBlock_get16 0x36 hk1, hmacBlock_get16 0x5c hk2] at h16
  cases h16

theorem isHmacKeyed_inner {skPrf : Bytes} (hk : skPrf.length = 16) (m : Bytes) :
    isHmacKeyed skPrf (hmacInnerInput skPrf m) :=
  Or.inl (by unfold hmacInnerInput; rw [List.take_left' (hmacBlock_length 0x36 hk)])

theorem isHmacKeyed_outer {skPrf : Bytes} (hk : skPrf.length = 16) (inner : Bytes) :
    isHmacKeyed skPrf (hmacOuterInput skPrf inner) :=
  Or.inr (by unfold hmacOuterInput; rw [List.take_left' (hmacBlock_length 0x5c hk)])

theorem tweakInput_not_isHmacKeyed {seed skPrf : Bytes} (hs : seed.length = 16)
    (hk : skPrf.length = 16) (a : Adrs) (payload : Bytes) :
    ¬ isHmacKeyed skPrf (tweakInput seed a payload) := by
  rintro (h | h)
  · have hsplit := (List.take_append_drop 64 (tweakInput seed a payload)).symm
    rw [h] at hsplit
    exact tweakInput_ne_hmac seed hs a payload 0x36 (Or.inl rfl) skPrf hk _ hsplit
  · have hsplit := (List.take_append_drop 64 (tweakInput seed a payload)).symm
    rw [h] at hsplit
    exact tweakInput_ne_hmac seed hs a payload 0x5c (Or.inr rfl) skPrf hk _ hsplit

private theorem list_append_eq_split {α : Type} {a b c d : List α}
    (hlen : a.length = c.length) (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have ha : a = c := by
    have ht := congrArg (List.take a.length) h
    rw [List.take_left' rfl, hlen, List.take_left' rfl] at ht
    exact ht
  subst ha
  exact ⟨rfl, List.append_cancel_left h⟩

theorem randomiserMsg_inj {r1 r2 ctx1 ctx2 msg1 msg2 : Bytes} {o1 o2 : Nat}
    (hr1 : r1.length = 16) (hr2 : r2.length = 16)
    (hc1 : ctx1.length ≤ 255) (hc2 : ctx2.length ≤ 255)
    (h : randomiserMsg r1 o1 ctx1 msg1 = randomiserMsg r2 o2 ctx2 msg2) :
    r1 = r2 ∧ be o1 4 = be o2 4 ∧ ctx1 = ctx2 ∧ msg1 = msg2 := by
  unfold randomiserMsg at h
  simp only [List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := list_append_eq_split (hr1.trans hr2.symm) h
  obtain ⟨ho, h2⟩ := list_append_eq_split ((be_length o1 4).trans (be_length o2 4).symm) h1
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
  obtain ⟨-, hclen, h3⟩ := h2
  have hcl : ctx1.length = ctx2.length := by
    have ht := congrArg UInt8.toNat hclen
    have hmod : ctx1.length % 256 = ctx2.length % 256 := by simpa using ht
    omega
  obtain ⟨rfl, rfl⟩ := list_append_eq_split hcl h3
  exact ⟨rfl, ho, rfl, rfl⟩

theorem hmacInnerInput_inj {k m1 m2 : Bytes} (h : hmacInnerInput k m1 = hmacInnerInput k m2) :
    m1 = m2 :=
  List.append_cancel_left h

theorem hmacOuterInput_inj {k v1 v2 : Bytes} (h : hmacOuterInput k v1 = hmacOuterInput k v2) :
    v1 = v2 :=
  List.append_cancel_left h

private theorem xor_involutive_byte (pad x : UInt8) : (x ^^^ pad) ^^^ pad = x := by
  apply UInt8.eq_of_toBitVec_eq
  simp [BitVec.xor_assoc]

private theorem map_xor_inv (pad : UInt8) (xs : Bytes) :
    (xs.map (· ^^^ pad)).map (· ^^^ pad) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [xor_involutive_byte, ih]

/-- For any fixed hash input `u`, the probability that a uniform 16-byte `SK.prf` makes `u`
start with either HMAC key block (`0x36` or `0x5c`) is at most `1 / 2^128` (since byte 16
separates the two pads). -/
theorem prob_unifSecret_isHmacKeyed_le (u : Bytes) :
    prob unifSecret (fun skPrf => isHmacKeyed skPrf u) ≤
      ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128) := by
  have hlen : ∀ (P : Bytes → Prop), prob unifSecret P = prob unifSecret (fun s => s.length = 16 ∧ P s) := fun P => by
    unfold unifSecret; rw [prob_bind_pure, prob_bind_pure]
    exact prob_congr _ fun N => ⟨fun h => ⟨be_length N.val 16, h⟩, fun h => h.2⟩
  rw [hlen]
  cases hu16 : u[16]? with
  | none =>
    have h0 : prob unifSecret (fun s => s.length = 16 ∧ isHmacKeyed s u) = 0 := by
      refine prob_eq_zero unifSecret fun s ⟨hs, hkey⟩ => ?_
      have hget : (u.take 64)[16]? = none := by rw [List.getElem?_take_of_lt (by decide), hu16]
      rcases hkey with h | h
      · rw [h, hmacBlock_get16 0x36 hs] at hget; cases hget
      · rw [h, hmacBlock_get16 0x5c hs] at hget; cases hget
    rw [h0]; exact zero_le _
  | some b =>
    by_cases hb36 : b = 0x36
    · subst hb36
      refine le_trans (prob_mono unifSecret fun s ⟨hs, hkey⟩ => ?_)
        (prob_unifSecret_eq_le ((u.take 16).map (· ^^^ 0x36)))
      rcases hkey with h | h
      · have ht16 := congrArg (List.take 16) h
        rw [List.take_take, Nat.min_eq_left (by decide), hmacBlock_take16 0x36 hs] at ht16
        have hinv := congrArg (List.map (· ^^^ 0x36)) ht16
        rw [map_xor_inv] at hinv
        exact hinv.symm
      · have hget := congrArg (fun xs : Bytes => xs[16]?) h
        rw [List.getElem?_take_of_lt (by decide), hu16, hmacBlock_get16 0x5c hs] at hget
        cases hget
    · by_cases hb5c : b = 0x5c
      · subst hb5c
        refine le_trans (prob_mono unifSecret fun s ⟨hs, hkey⟩ => ?_)
          (prob_unifSecret_eq_le ((u.take 16).map (· ^^^ 0x5c)))
        rcases hkey with h | h
        · have hget := congrArg (fun xs : Bytes => xs[16]?) h
          rw [List.getElem?_take_of_lt (by decide), hu16, hmacBlock_get16 0x36 hs] at hget
          cases hget
        · have ht16 := congrArg (List.take 16) h
          rw [List.take_take, Nat.min_eq_left (by decide), hmacBlock_take16 0x5c hs] at ht16
          have hinv := congrArg (List.map (· ^^^ 0x5c)) ht16
          rw [map_xor_inv] at hinv
          exact hinv.symm
      · have h0 : prob unifSecret (fun s => s.length = 16 ∧ isHmacKeyed s u) = 0 := by
          refine prob_eq_zero unifSecret fun s ⟨hs, hkey⟩ => ?_
          rcases hkey with h | h
          · have hget := congrArg (fun xs : Bytes => xs[16]?) h
            rw [List.getElem?_take_of_lt (by decide), hu16, hmacBlock_get16 0x36 hs] at hget
            exact hb36 (Option.some.inj hget)
          · have hget := congrArg (fun xs : Bytes => xs[16]?) h
            rw [List.getElem?_take_of_lt (by decide), hu16, hmacBlock_get16 0x5c hs] at hget
            exact hb5c (Option.some.inj hget)
        rw [h0]; exact zero_le _

private theorem toNat_inj_hmac : ∀ {xs ys : Bytes}, xs.length = ys.length → toNat xs = toNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)
  | a :: xs, b :: ys, hl, hteq => by
    have hl' : xs.length = ys.length := by simpa using hl
    simp only [toNat, hl'] at hteq
    have hxs : toNat xs < 256 ^ ys.length := hl' ▸ toNat_lt xs
    have hys := toNat_lt ys
    have hpos : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have hxy : a.toNat = b.toNat := by
      have ha : (a.toNat * 256 ^ ys.length + toNat xs) / 256 ^ ys.length = a.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hxs, Nat.zero_add]
      have hb : (b.toNat * 256 ^ ys.length + toNat ys) / 256 ^ ys.length = b.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hys, Nat.zero_add]
      rw [← ha, hteq, hb]
    have hbyte : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxy)
    rw [hxy] at hteq
    rw [hbyte, toNat_inj_hmac hl' (by omega)]

private theorem vec32_eq_of_toList_eq_hmac {a b : Vector UInt8 32} (h : a.toList = b.toList) : a = b := by
  cases a with | mk xa ha =>
  cases b with | mk xb hb =>
  have heq : xa = xb := Array.toList_inj.mp h
  subst heq; rfl

/-- A uniform 32-byte digest hits any fixed 32-byte target with probability at most `1 / 2^256`. -/
theorem prob_unifDigestVec_eq_le (v0 : Vector UInt8 32) :
    prob unifDigestVec (fun v => v = v0) ≤ ofFrac 1 (2 ^ 256) (Nat.two_pow_pos 256) := by
  let N0 := toNat v0.toList
  have hpow : (256 : Nat) ^ 32 = 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  unfold unifDigestVec
  rw [prob_unif_map_eq (Nat.two_pow_pos 256) (fun i => beVec32 i.val) (fun v => v = v0)
    (fun i => i == N0) (fun i => by
      have hilt : i.val < 256 ^ 32 := Nat.lt_of_lt_of_eq i.isLt hpow.symm
      constructor
      · intro heq
        have ht := congrArg (fun v : Vector UInt8 32 => toNat v.toList) heq
        rw [beVec32_toList, toNat_be, Nat.mod_eq_of_lt hilt] at ht
        simp [ht, N0]
      · intro hbeq
        simp only [beq_iff_eq] at hbeq
        apply vec32_eq_of_toList_eq_hmac
        rw [beVec32_toList]
        apply toNat_inj_hmac (by rw [be_length]; simp)
        rw [toNat_be, Nat.mod_eq_of_lt hilt]
        exact hbeq)]
  have hsum : ∀ m : Nat, natSum m (fun i => if (i == N0) then 1 else 0) ≤ 1 := by
    intro m
    induction m with
    | zero => simp [natSum]
    | succ m ih =>
      rw [natSum]
      by_cases h : m = N0
      · have htrue : (m == N0) = true := beq_iff_eq.mpr h
        have hz : ∀ j ≤ m, natSum j (fun i => if (i == N0) then 1 else 0) = 0 := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj; rw [natSum, ihj (by omega)]
            have hne : (j == N0) = false := beq_false_of_ne (by omega)
            rw [hne]; rfl
        rw [hz m (Nat.le_refl m), htrue]; decide
      · have hne : (m == N0) = false := beq_false_of_ne h
        rw [hne]
        change natSum m (fun i => if (i == N0) then 1 else 0) + 0 ≤ 1
        rw [Nat.add_zero]
        exact ih
  rw [le_iff]; exact Nat.mul_le_mul_right _ (hsum (2 ^ 256))

private theorem sumFin_add_split (a b : Nat) (f : Nat → NNQ) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumFin, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, sumFin, sumFin, ih, add_assoc]

private theorem sumFin_mul_div (b : Nat) (hb : 0 < b) (g : Nat → NNQ) :
    ∀ a : Nat, sumFin (a * b) (fun i => g (i / b)) = ofNat b * sumFin a g
  | 0 => by simp [sumFin, mul_zero]
  | a + 1 => by
    rw [Nat.add_mul, Nat.one_mul, sumFin_add_split, sumFin_mul_div b hb g a, sumFin, left_distrib]
    congr 1
    have hconst : sumFin b (fun j => g ((a * b + j) / b)) = sumFin b (fun _ => g a) := by
      refine sumFin_congr fun j hj => ?_
      have hdiv : (a * b + j) / b = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hj, Nat.zero_add]
      rw [hdiv]
    rw [hconst, sumFin_const]

private theorem be_take16_div (N : Nat) (hN : N < 2 ^ 256) :
    (be N 32).take 16 = be (N / 2 ^ 128) 16 := by
  have hpow32 : (256 : Nat) ^ 32 = 2 ^ 256 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  have hpow16 : (256 : Nat) ^ 16 = 2 ^ 128 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  have hsplit : be N 32 = (be N 32).take 16 ++ (be N 32).drop 16 := (List.take_append_drop 16 _).symm
  have hlen32 : (be N 32).length = 32 := be_length N 32
  have hdlen : ((be N 32).drop 16).length = 16 := by simp [hlen32]
  have htlen : ((be N 32).take 16).length = 16 := by simp [hlen32]
  have htoN : toNat (be N 32) = N := by rw [toNat_be, hpow32, Nat.mod_eq_of_lt hN]
  have hdiv : N / 2 ^ 128 = toNat ((be N 32).take 16) := by
    have h1 : N = toNat ((be N 32).take 16) * 2 ^ 128 + toNat ((be N 32).drop 16) := by
      calc N = toNat (be N 32) := htoN.symm
        _ = toNat ((be N 32).take 16 ++ (be N 32).drop 16) := by rw [← hsplit]
        _ = toNat ((be N 32).take 16) * 256 ^ ((be N 32).drop 16).length + toNat ((be N 32).drop 16) := toNat_append ..
        _ = toNat ((be N 32).take 16) * 2 ^ 128 + toNat ((be N 32).drop 16) := by rw [hdlen, hpow16]
    have hdlt : toNat ((be N 32).drop 16) < 2 ^ 128 := by
      have := toNat_lt ((be N 32).drop 16); rwa [hdlen, hpow16] at this
    calc N / 2 ^ 128
        = (toNat ((be N 32).take 16) * 2 ^ 128 + toNat ((be N 32).drop 16)) / 2 ^ 128 :=
          congrArg (· / 2 ^ 128) h1
      _ = toNat ((be N 32).take 16) := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128),
            Nat.div_eq_of_lt hdlt, Nat.zero_add]
  have hqlt : N / 2 ^ 128 < 2 ^ 128 := by
    rw [hdiv]
    have := toNat_lt ((be N 32).take 16); rwa [htlen, hpow16] at this
  apply toNat_inj_hmac (by rw [htlen, be_length])
  rw [← hdiv, toNat_be, hpow16, Nat.mod_eq_of_lt hqlt]

private theorem ofNat_mul_ofFrac_pow_add {a b : Nat} (h : a + a = b) :
    ofNat (2 ^ a) * ofFrac 1 (2 ^ b) (Nat.two_pow_pos b) = ofFrac 1 (2 ^ a) (Nat.two_pow_pos a) := by
  subst h
  unfold ofNat
  rw [mul_ofFrac, NNQ.eq_iff, Nat.mul_one, Nat.one_mul, Nat.one_mul, Nat.pow_add]

/-- Exact marginal uniformity: taking the first 16 bytes of a uniform 32-byte digest (`unifDigestVec`)
has the exact same distribution as `unifSecret`. -/
theorem expect_unifDigestVec_take16 (f : Bytes → NNQ) :
    expect unifDigestVec (fun v => f (v.toList.take 16)) = expect unifSecret f := by
  unfold unifDigestVec unifSecret
  simp only [expect]
  have hpow : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
  have hL : sumFin (2 ^ 256) (fun i => if hi : i < 2 ^ 256 then f ((beVec32 i).toList.take 16) else 0) =
      sumFin (2 ^ 128 * 2 ^ 128) (fun i => f (be (i / 2 ^ 128) 16)) := by
    rw [hpow]
    refine sumFin_congr fun i hi => ?_
    have hi' : i < 2 ^ 256 := hpow ▸ hi
    simp only [dite_eq_left hi', beVec32_toList, be_take16_div i hi']
  have hR : sumFin (2 ^ 128) (fun i => if hi : i < 2 ^ 128 then f (be i 16) else 0) =
      sumFin (2 ^ 128) (fun i => f (be i 16)) :=
    sumFin_congr fun i hi => by simp only [dite_eq_left hi]
  rw [hL, hR, sumFin_mul_div (2 ^ 128) (Nat.two_pow_pos 128) (fun i => f (be i 16)) (2 ^ 128)]
  unfold divNat
  rw [mul_comm (ofNat (2 ^ 128)), mul_assoc]
  exact congrArg (sumFin (2 ^ 128) (fun i => f (be i 16)) * ·)
    (ofNat_mul_ofFrac_pow_add (a := 128) (b := 256) (by decide))

private theorem ofFrac_le_ofFrac {a b d : Nat} (hd : 0 < d) (h : a ≤ b) :
    ofFrac a d hd ≤ ofFrac b d hd := by
  rw [le_iff]; exact Nat.mul_le_mul_right d h

/-! ## Section 2: Oracle query helper, monotonicity, `searchMsgCtr`, and `finishVerify` congruence -/

/-- Query the game's single random oracle `(detFn signed, tbl)` at `u`, sampling a fresh uniform
32-byte digest and recording `(u, v)` in `signed` on a miss. -/
def queryOracleSigned (detFn : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (signed tbl : List (Bytes × Vector UInt8 32)) (u : Bytes) :
    Dist (Vector UInt8 32 × List (Bytes × Vector UInt8 32)) :=
  match totalLookup (detFn signed) tbl u with
  | some v => .pure (v, signed)
  | none => .bind unifDigestVec fun v => .pure (v, (u, v) :: signed)

/-- Compute the SPEC randomiser `R = Trunc16(HMAC-SHA-256(skPrf, rand ∥ 0 ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ msg))`
with both inner and outer hash calls routed through the game's single random oracle. -/
def evalHmacRandomiser (detFn : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32))
    (skPrf rand ctx msg : Bytes) (signed tbl : List (Bytes × Vector UInt8 32)) :
    Dist (Bytes × List (Bytes × Vector UInt8 32)) :=
  let uIn := hmacInnerInput skPrf (randomiserMsg rand 0 ctx msg)
  .bind (queryOracleSigned detFn signed tbl uIn) fun resIn =>
  let uOut := hmacOuterInput skPrf resIn.1.toList
  .bind (queryOracleSigned detFn resIn.2 tbl uOut) fun resOut =>
  .pure (resOut.1.toList.take 16, resOut.2)

/-- Two `signed` tables agree on every non-HMAC-keyed input. -/
def SignedHmacRel (skPrf : Bytes) (signedH signedI : List (Bytes × Vector UInt8 32)) : Prop :=
  ∀ u, ¬ isHmacKeyed skPrf u → lookupAssoc signedH u = lookupAssoc signedI u

private theorem signedHmacRel_cons_hmac {skPrf u : Bytes} {v : Vector UInt8 32}
    {signedH signedI : List (Bytes × Vector UInt8 32)}
    (hrel : SignedHmacRel skPrf signedH signedI) (hhmac : isHmacKeyed skPrf u) :
    SignedHmacRel skPrf ((u, v) :: signedH) signedI := fun u' hnot => by
  have hne : u ≠ u' := fun h => hnot (h ▸ hhmac)
  rw [lookupAssoc_cons_ne hne v signedH]
  exact hrel u' hnot

private theorem signedHmacRel_cons_both {skPrf u : Bytes} {v : Vector UInt8 32}
    {signedH signedI : List (Bytes × Vector UInt8 32)}
    (hrel : SignedHmacRel skPrf signedH signedI) :
    SignedHmacRel skPrf ((u, v) :: signedH) ((u, v) :: signedI) := fun u' hnot => by
  by_cases h : u = u'
  · subst h; rw [lookupAssoc_cons_eq, lookupAssoc_cons_eq]
  · rw [lookupAssoc_cons_ne h, lookupAssoc_cons_ne h]; exact hrel u' hnot

private theorem totalLookup_detReal_congr {p : Params} {seed skSeed skPrf : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signedH signedI tbl : List (Bytes × Vector UInt8 32)}
    (hrel : SignedHmacRel skPrf signedH signedI) {u : Bytes} (hnot : ¬ isHmacKeyed skPrf u) :
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u =
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u := by
  simp only [totalLookup, detReal, hrel u hnot]

private theorem totalLookup_cons_signed_of_none {p : Params} {seed skSeed : Bytes}
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signed tbl : List (Bytes × Vector UInt8 32)} {u' : Bytes} (v' : Vector UInt8 32)
    (hnone : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u' = none) :
    ∀ u v, totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u = some v →
      totalLookup (detReal p seed skSeed Y_pub Y_sec wctr ((u', v') :: signed)) tbl u = some v := by
  intro u v hsome
  have hne : u' ≠ u := fun h => by subst h; rw [hnone] at hsome; cases hsome
  simpa [totalLookup, detReal, lookupAssoc_cons_ne hne] using hsome

private theorem totalLookup_cons_tbl_of_none {det : Bytes → Option (Vector UInt8 32)}
    {tbl : List (Bytes × Vector UInt8 32)} {u' : Bytes} (v' : Vector UInt8 32)
    (hnone : totalLookup det tbl u' = none) :
    ∀ u v, totalLookup det tbl u = some v →
      totalLookup det ((u', v') :: tbl) u = some v := by
  intro u v hsome
  have hne : u' ≠ u := fun h => by subst h; rw [hnone] at hsome; cases hsome
  simpa [totalLookup, lookupAssoc_cons_ne hne] using hsome

/-- Oracle extension relation between two `(signed, tbl)` states. -/
def OracleExtends (p : Params) (seed skSeed : Bytes) (Y_pub Y_sec : Adrs → Vector UInt8 32)
    (wctr : Nat → Nat → Bytes → Bytes)
    (signed1 tbl1 signed2 tbl2 : List (Bytes × Vector UInt8 32)) : Prop :=
  ∀ u v, totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed1) tbl1 u = some v →
    totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed2) tbl2 u = some v

/-- Postcondition establishing that the bounded counter search from `c` for `rem` steps on
`(r, ctx, msg)` is completely settled in `(det, tbl)` with outcome `optRes`. -/
def MsgCtrSettledFrom (p : Params) (seed' root r ctx msg : Bytes)
    (det : Bytes → Option (Vector UInt8 32)) (tbl : List (Bytes × Vector UInt8 32))
    (c rem : Nat) (optRes : Option (Bytes × Vector UInt8 32)) : Prop :=
  match optRes with
  | some (ctr, v) =>
    ∃ k < rem, ctr = be (c + k) 4 ∧
      totalLookup det tbl (msgInput seed' root r ctx msg (be (c + k) 4)) = some v ∧
      zeroOK p v.toList = true ∧
      ∀ i < k, ∃ vi, totalLookup det tbl (msgInput seed' root r ctx msg (be (c + i) 4)) = some vi ∧
        zeroOK p vi.toList = false
  | none =>
    ∀ i < rem, ∃ vi, totalLookup det tbl (msgInput seed' root r ctx msg (be (c + i) 4)) = some vi ∧
      zeroOK p vi.toList = false

private theorem msgCtrSettledFrom_mono {p : Params} {seed' root r ctx msg : Bytes}
    {det1 det2 : Bytes → Option (Vector UInt8 32)} {tbl1 tbl2 : List (Bytes × Vector UInt8 32)}
    (hext : ∀ u v, totalLookup det1 tbl1 u = some v → totalLookup det2 tbl2 u = some v)
    {c rem : Nat} {optRes : Option (Bytes × Vector UInt8 32)}
    (h : MsgCtrSettledFrom p seed' root r ctx msg det1 tbl1 c rem optRes) :
    MsgCtrSettledFrom p seed' root r ctx msg det2 tbl2 c rem optRes := by
  cases optRes with
  | none =>
    intro i hi
    obtain ⟨vi, hlu, hz⟩ := h i hi
    exact ⟨vi, hext _ _ hlu, hz⟩
  | some cv =>
    obtain ⟨k, hk, hctr, hlu, hz, hprev⟩ := h
    exact ⟨k, hk, hctr, hext _ _ hlu, hz, fun i hi =>
      let ⟨vi, hli, hzi⟩ := hprev i hi
      ⟨vi, hext _ _ hli, hzi⟩⟩

private theorem msgCtrSettledFrom_step_false {p : Params} {seed' root r ctx msg : Bytes}
    {det : Bytes → Option (Vector UInt8 32)} {tbl : List (Bytes × Vector UInt8 32)}
    {c rem : Nat} {v : Vector UInt8 32} {optRes : Option (Bytes × Vector UInt8 32)}
    (hl0 : totalLookup det tbl (msgInput seed' root r ctx msg (be c 4)) = some v)
    (hz0 : zeroOK p v.toList = false)
    (hrest : MsgCtrSettledFrom p seed' root r ctx msg det tbl (c + 1) rem optRes) :
    MsgCtrSettledFrom p seed' root r ctx msg det tbl c (rem + 1) optRes := by
  cases optRes with
  | none =>
    intro i hi
    cases i with
    | zero => exact ⟨v, by simpa using hl0, hz0⟩
    | succ i =>
      obtain ⟨vi, hli, hzi⟩ := hrest i (by omega)
      exact ⟨vi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hli, hzi⟩
  | some cv =>
    obtain ⟨k, hk, hctr, hlu, hz, hprev⟩ := hrest
    refine ⟨k + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hctr,
      by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hlu, hz, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨v, by simpa using hl0, hz0⟩
    | succ i =>
      obtain ⟨vi, hli, hzi⟩ := hprev i (by omega)
      exact ⟨vi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hli, hzi⟩

/-- Once settled in `(det, tbl)`, `searchMsgCtr` is deterministic (`.pure`) with zero new draws. -/
private theorem searchMsgCtr_of_settled {p : Params} {seed' root r ctx msg : Bytes}
    {detFn : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32)}
    {tbl signed : List (Bytes × Vector UInt8 32)} :
    ∀ {rem c : Nat} {optRes : Option (Bytes × Vector UInt8 32)},
      MsgCtrSettledFrom p seed' root r ctx msg (detFn signed) tbl c rem optRes →
      searchMsgCtr p seed' root r ctx msg detFn tbl c rem signed = .pure (optRes, signed)
  | 0, _, none, _ => by simp [searchMsgCtr]
  | 0, _, some _, ⟨_, hk, _⟩ => absurd hk (by omega)
  | rem + 1, c, none, h => by
    unfold searchMsgCtr; dsimp only
    obtain ⟨v0, hl0, hz0⟩ := h 0 (Nat.zero_lt_succ rem)
    simp only [Nat.add_zero] at hl0
    rw [hl0]; dsimp only; rw [hz0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact searchMsgCtr_of_settled (fun i hi => by
      obtain ⟨vi, hli, hzi⟩ := h (i + 1) (by omega)
      exact ⟨vi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hli, hzi⟩)
  | rem + 1, c, some (ctr, v), ⟨k, hk, hctr, hlu, hz, hprev⟩ => by
    unfold searchMsgCtr; dsimp only
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hctr hlu
      rw [hlu]; dsimp only; rw [hz, hctr]
      simp only [↓reduceIte]
    | succ k' =>
      obtain ⟨v0, hl0, hz0⟩ := hprev 0 (Nat.zero_lt_succ k')
      simp only [Nat.add_zero] at hl0
      rw [hl0]; dsimp only; rw [hz0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact searchMsgCtr_of_settled ⟨k', by omega,
        by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hctr,
        by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlu, hz, fun i hi => by
          obtain ⟨vi, hli, hzi⟩ := hprev (i + 1) (by omega)
          exact ⟨vi, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hli, hzi⟩⟩

private theorem searchMsgCtr_of_settled_expect {p : Params} {seed' root r ctx msg : Bytes}
    {detFn : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32)}
    {tbl signed : List (Bytes × Vector UInt8 32)} {c rem : Nat}
    {optRes : Option (Bytes × Vector UInt8 32)}
    (h : MsgCtrSettledFrom p seed' root r ctx msg (detFn signed) tbl c rem optRes)
    (F : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ) :
    expect (searchMsgCtr p seed' root r ctx msg detFn tbl c rem signed) F = F (optRes, signed) := by
  rw [searchMsgCtr_of_settled h, expect_pure]

/-- Coupling `searchMsgCtr` across two `signed` tables related by `SignedHmacRel`. -/
private theorem searchMsgCtr_coupled_hmac {p : Params} {seed skSeed skPrf : Bytes}
    (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {r ctx msg : Bytes} {tbl : List (Bytes × Vector UInt8 32)} :
    ∀ (rem c : Nat) (signedH signedI : List (Bytes × Vector UInt8 32)),
      SignedHmacRel skPrf signedH signedI →
      ∀ (f g : Option (Bytes × Vector UInt8 32) × List (Bytes × Vector UInt8 32) → NNQ),
        (∀ optRes signedH' signedI',
          SignedHmacRel skPrf signedH' signedI' →
          OracleExtends p seed skSeed Y_pub Y_sec wctr signedH tbl signedH' tbl →
          (∀ kv ∈ signedH', kv ∈ signedH ∨ ¬ isHmacKeyed skPrf kv.1) →
          MsgCtrSettledFrom p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr signedH') tbl c rem optRes →
          f (optRes, signedH') ≤ g (optRes, signedI')) →
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl c rem signedH) f ≤
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl c rem signedI) g
  | 0, _, signedH, signedI, hrel, f, g, hfg => by
    simp only [searchMsgCtr, expect_pure]
    exact hfg none signedH signedI hrel (fun _ _ h => h) (fun _ h => Or.inl h) (fun _ hi => absurd hi (by omega))
  | rem + 1, c, signedH, signedI, hrel, f, g, hfg => by
    rw [searchMsgCtr, searchMsgCtr]
    let u := msgInput (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg (be c 4)
    have hnot : ¬ isHmacKeyed skPrf u :=
      tweakInput_not_isHmacKeyed (boundSeedY_length Y_pub) hskPrf .msgDigest _
    have hlu_eq : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u =
        totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u :=
      totalLookup_detReal_congr hrel hnot
    dsimp only
    change expect (match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u with | _ => _) f ≤
      expect (match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u with | _ => _) g
    rw [hlu_eq]
    cases hlu : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u with
    | some v =>
      have hluH : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u = some v :=
        hlu_eq.trans hlu
      dsimp only
      cases hz : zeroOK p v.toList with
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl, expect_pure, expect_pure]
        exact hfg (some (be c 4, v)) signedH signedI hrel (fun _ _ h => h) (fun _ h => Or.inl h)
          ⟨0, Nat.zero_lt_succ rem, by simp, by simpa using hluH, hz, fun _ hi => absurd hi (by omega)⟩
      | false =>
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact searchMsgCtr_coupled_hmac hskPrf rem (c + 1) signedH signedI hrel f g
          fun optRes sH' sI' hrel' hext' hmem' hset' =>
            hfg optRes sH' sI' hrel' hext' hmem'
              (msgCtrSettledFrom_step_false (hext' u v hluH) hz hset')
    | none =>
      have hluH : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u = none :=
        hlu_eq.trans hlu
      dsimp only
      rw [expect_bind, expect_bind]
      refine expect_le unifDigestVec fun v => ?_
      have hext1 : OracleExtends p seed skSeed Y_pub Y_sec wctr signedH tbl ((u, v) :: signedH) tbl :=
        totalLookup_cons_signed_of_none v hluH
      have hluH1 : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr ((u, v) :: signedH)) tbl u = some v := by
        have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr u = none := by
          unfold totalLookup detReal at hluH
          cases hh : lookupHonest p seed skSeed Y_pub Y_sec wctr u with
          | none => rfl | some _ => rw [hh] at hluH; cases hluH
        simp [totalLookup, detReal, hhon, lookupAssoc_cons_eq]
      have hrel1 : SignedHmacRel skPrf ((u, v) :: signedH) ((u, v) :: signedI) :=
        signedHmacRel_cons_both hrel
      cases hz : zeroOK p v.toList with
      | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl, expect_pure, expect_pure]
        refine hfg (some (be c 4, v)) ((u, v) :: signedH) ((u, v) :: signedI) hrel1 hext1 ?_
          ⟨0, Nat.zero_lt_succ rem, by simp, by simpa using hluH1, hz, fun _ hi => absurd hi (by omega)⟩
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hr
        · exact Or.inr hnot
        · exact Or.inl hr
      | false =>
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        exact searchMsgCtr_coupled_hmac hskPrf rem (c + 1) ((u, v) :: signedH) ((u, v) :: signedI) hrel1 f g
          fun optRes sH' sI' hrel' hext' hmem' hset' =>
            hfg optRes sH' sI' hrel' (fun u0 v0 h0 => hext' u0 v0 (hext1 u0 v0 h0))
              (fun kv hkv => by
                rcases hmem' kv hkv with h1 | h2
                · rcases List.mem_cons.mp h1 with rfl | hr
                  · exact Or.inr hnot
                  · exact Or.inl hr
                · exact Or.inr h2)
              (msgCtrSettledFrom_step_false (hext' u v hluH1) hz hset')

private theorem verifyT_eq_of_signedHmacRel {p : Params} {seed skSeed skPrf root ctx msg sig : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signedH signedI tbl : List (Bytes × Vector UInt8 32)}
    (hrel : SignedHmacRel skPrf signedH signedI) :
    @verifyT (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl) p (seed ++ root) ctx msg sig =
    @verifyT (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl) p (seed ++ root) ctx msg sig := by
  refine (verifyT_deterministicTrace p (seed ++ root) ctx msg sig).eq_of_agree fun u hu => ?_
  have hnot : ¬ isHmacKeyed skPrf u := by
    have hpk16 : ((seed ++ root).take 16).length = 16 := by rw [List.take_left' hseed, hseed]
    rcases @verifyT_log_mem (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl) p (seed ++ root) ctx msg sig u hu with
      rfl | ⟨a, payload, -, rfl⟩
    · exact tweakInput_not_isHmacKeyed hpk16 hskPrf .params p.enc
    · exact tweakInput_not_isHmacKeyed
        (@boundSeed_length (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl) p ((seed ++ root).take 16))
        hskPrf a payload
  change (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u).getD defaultVec32 =
    (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u).getD defaultVec32
  rw [totalLookup_detReal_congr hrel hnot]

private theorem evalVerify_congr_hmac {p : Params} {seed skSeed skPrf root ctx msg sig : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signedH signedI : List (Bytes × Vector UInt8 32)}
    (hrel : SignedHmacRel skPrf signedH signedI) :
    ∀ (fuel : Nat) (tbl : List (Bytes × Vector UInt8 32)),
      evalVerify p (seed ++ root) ctx msg sig (detReal p seed skSeed Y_pub Y_sec wctr signedH) fuel tbl =
      evalVerify p (seed ++ root) ctx msg sig (detReal p seed skSeed Y_pub Y_sec wctr signedI) fuel tbl
  | 0, tbl => by
    simp only [evalVerify, verifyT_eq_of_signedHmacRel hseed hskPrf hrel]
  | fuel + 1, tbl => by
    simp only [evalVerify, verifyT_eq_of_signedHmacRel hseed hskPrf hrel]
    have hfind :
        (@verifyT (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl) p (seed ++ root) ctx msg sig).log.find?
          (fun u => (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u).isNone) =
        (@verifyT (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl) p (seed ++ root) ctx msg sig).log.find?
          (fun u => (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u).isNone) := by
      have hcongr : ∀ (xs : List Bytes) (P Q : Bytes → Bool), (∀ x ∈ xs, P x = Q x) → xs.find? P = xs.find? Q := by
        intro xs P Q h
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.find?_cons, h x (List.mem_cons_self ..)]
          cases Q x with
          | false => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          | true => rfl
      refine hcongr _ _ _ fun u hu => ?_
      have hnot : ¬ isHmacKeyed skPrf u := by
        have hpk16 : ((seed ++ root).take 16).length = 16 := by rw [List.take_left' hseed, hseed]
        rcases @verifyT_log_mem (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl) p (seed ++ root) ctx msg sig u hu with
          rfl | ⟨a, payload, -, rfl⟩
        · exact tweakInput_not_isHmacKeyed hpk16 hskPrf .params p.enc
        · exact tweakInput_not_isHmacKeyed
            (@boundSeed_length (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl) p ((seed ++ root).take 16))
            hskPrf a payload
      rw [totalLookup_detReal_congr hrel hnot]
    rw [hfind]
    cases (@verifyT (tmpHashModel (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl) p (seed ++ root) ctx msg sig).log.find?
        (fun u => (totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u).isNone) with
    | none => rfl
    | some u =>
      dsimp only
      exact congrArg (Dist.bind unifDigestVec) (funext fun v =>
        evalVerify_congr_hmac hseed hskPrf hrel fuel ((u, v) :: tbl))

/-- `finishVerify` produces the exact same distribution across two `signed` tables related by
`SignedHmacRel`, since every verification query is a `tweakInput` (`¬ isHmacKeyed`). -/
private theorem finishVerify_congr_hmac {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {signedH signedI tbl : List (Bytes × Vector UInt8 32)}
    (hrel : SignedHmacRel skPrf signedH signedI) (ctx msg sig : Bytes) :
    finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedH) ctx msg sig tbl =
    finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl := by
  unfold finishVerify
  dsimp only
  split
  · have hnotBind : ¬ isHmacKeyed skPrf (bindInput p seed) :=
      tweakInput_not_isHmacKeyed hseed hskPrf .params p.enc
    rw [totalLookup_detReal_congr hrel hnotBind]
    have hs'_len : (((totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl (bindInput p seed)).getD defaultVec32).toList.take 16).length = 16 := by
      simp
    have hnotMsg : ¬ isHmacKeyed skPrf (msgInput
        (((totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl (bindInput p seed)).getD defaultVec32).toList.take 16)
        (pkRootY p Y_pub) (parse p sig).r ctx msg (parse p sig).ctr) :=
      tweakInput_not_isHmacKeyed hs'_len hskPrf .msgDigest _
    rw [totalLookup_detReal_congr hrel hnotMsg]
    cases totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl _ with
    | some _ => rw [evalVerify_congr_hmac hseed hskPrf hrel]
    | none =>
      refine congrArg (Dist.bind unifDigestVec) (funext fun v0 => ?_)
      rw [evalVerify_congr_hmac hseed hskPrf hrel]
  · rfl

/-! ## Section 3: Real HMAC-SHA-256 randomiser games (deterministic and hedged modes) -/

/-- Execution of an adversary against the HMAC-SHA-256 randomiser with fixed 16-byte `randFixed`
(`randFixed = PK.seed` is SPEC deterministic signing). Both HMAC hash calls go to the shared random
oracle; there is no artificial cache for repeated `(ctx, msg)`. -/
def runAdvRealHmacFixed (p : Params) (seed skSeed skPrf randFixed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, signed, tbl, advQs =>
    .pure ⟨ctx, msg, sig, entries, [], [], [], signed, tbl, advQs, false⟩
  | _, _, .hashQuery u k, entries, signed, tbl, advQs =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k v) entries signed tbl (u :: advQs)
    | none =>
      .bind unifDigestVec fun v =>
      runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k v) entries signed ((u, v) :: tbl) (u :: advQs)
  | _, _, .signQuery ctx msg k, entries, signed, tbl, advQs =>
    if ctx.length ≤ 255 then
      .bind (evalHmacRandomiser (detReal p seed skSeed Y_pub Y_sec wctr) skPrf randFixed ctx msg signed tbl) fun rRes =>
      let r := rRes.1
      let signed1 := rRes.2
      .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed1) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs
    else
      runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k none) entries signed tbl advQs

/-- Fixed-public-table SUF-CMA game with SPEC HMAC-SHA-256 randomiser and fixed 16-byte `randFixed`. -/
def sufCmaGameRealHmacFixedWithRej (p : Params) (seed randFixed : Bytes)
    (Y_pub : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) (maxCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skPrf =>
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (A pk) [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- Uniform-oracle SUF-CMA game with SPEC HMAC-SHA-256 randomiser and fixed 16-byte `randFixed`
(models deterministic signing when `randFixed = seed`, and a stuck-constant RNG for any constant `randFixed`). -/
def sufCmaGameUniformPubHmacFixed (p : Params) (seed randFixed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure false
    | some (Y_pub, wctr, rejWots) =>
      sufCmaGameRealHmacFixedWithRej p seed randFixed Y_pub wctr rejWots maxMsgCtr Q q A

/-- Uniform-oracle SUF-CMA game with SPEC deterministic HMAC-SHA-256 randomiser (`rand = PK.seed`). -/
def sufCmaGameUniformPubHmacDet (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  sufCmaGameUniformPubHmacFixed p seed seed maxWotsCtr maxMsgCtr Q q A

/-- Execution of an adversary against the SPEC hedged HMAC-SHA-256 randomiser: every signing query
with `ctx.length ≤ 255` draws fresh `rand ← unifSecret`, computes `R` with both HMAC-SHA-256 hash
calls going to the shared random oracle, and runs `searchMsgCtr`. -/
def runAdvRealHmacHedged (p : Params) (seed skSeed skPrf : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat}, Adv Q q →
      List SignedEntry → List (Bytes × Vector UInt8 32) →
      List (Bytes × Vector UInt8 32) → List Bytes → Dist CtrGameState
  | _, _, .output ctx msg sig, entries, signed, tbl, advQs =>
    .pure ⟨ctx, msg, sig, entries, [], [], [], signed, tbl, advQs, false⟩
  | _, _, .hashQuery u k, entries, signed, tbl, advQs =>
    match totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signed) tbl u with
    | some v =>
      runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v) entries signed tbl (u :: advQs)
    | none =>
      .bind unifDigestVec fun v =>
      runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v) entries signed ((u, v) :: tbl) (u :: advQs)
  | _, _, .signQuery ctx msg k, entries, signed, tbl, advQs =>
    if ctx.length ≤ 255 then
      .bind unifSecret fun rand =>
      .bind (evalHmacRandomiser (detReal p seed skSeed Y_pub Y_sec wctr) skPrf rand ctx msg signed tbl) fun rRes =>
      let r := rRes.1
      let signed1 := rRes.2
      .bind (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signed1) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs
    else
      runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none) entries signed tbl advQs

/-- Fixed-public-table SUF-CMA game with SPEC hedged HMAC-SHA-256 randomiser. -/
def sufCmaGameRealHmacHedgedWithRej (p : Params) (seed : Bytes)
    (Y_pub : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes)
    (rejWots : List (Bytes × Vector UInt8 32)) (maxCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  let pk := seed ++ pkRootY p Y_pub
  .bind unifSecret fun skPrf =>
  .bind unifSecret fun skSeed =>
  .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
  .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (A pk) [] rejWots [] []) fun st =>
  .bind (finishVerify p seed (pkRootY p Y_pub)
      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
  .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)

/-- Uniform-oracle SUF-CMA game with SPEC hedged HMAC-SHA-256 randomiser. -/
def sufCmaGameUniformPubHmacHedged (p : Params) (seed : Bytes)
    (maxWotsCtr maxMsgCtr Q q : Nat) (A : Bytes → Adv Q q) : Dist Bool :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure false
    | some (Y_pub, wctr, rejWots) =>
      sufCmaGameRealHmacHedgedWithRej p seed Y_pub wctr rejWots maxMsgCtr Q q A

/-! ## Section 4: Deterministic HMAC-SHA-256 coupling and security bounds -/

/-- Event that the adversary directly queried an HMAC-keyed hash input for `skPrf`. -/
def EvAdvHitsHmac (skPrf : Bytes) (st : CtrGameState) : Prop :=
  ∃ u ∈ st.advQs, isHmacKeyed skPrf u

/-- Two entry lists produce the exact same freshness predicate on every `(ctx, msg, sig)`. -/
def EntriesSameFresh (e1 e2 : List SignedEntry) : Prop :=
  ∀ ctx msg sig, isFreshForgery e1 ctx msg sig = isFreshForgery e2 ctx msg sig

private theorem entriesSameFresh_refl (e : List SignedEntry) : EntriesSameFresh e e :=
  fun _ _ _ => rfl

private theorem entriesSameFresh_cons_both {e1 e2 : List SignedEntry} (h : EntriesSameFresh e1 e2)
    (entry : SignedEntry) : EntriesSameFresh (entry :: e1) (entry :: e2) := fun ctx msg sig => by
  have heq := h ctx msg sig
  unfold isFreshForgery at heq ⊢
  rw [List.all_cons, List.all_cons, heq]

private theorem entriesSameFresh_cons_dup {e1 e2 : List SignedEntry} (h : EntriesSameFresh e1 e2)
    {entry : SignedEntry}
    (hdup : ∃ e0 ∈ e1, e0.record.ctx = entry.record.ctx ∧ e0.record.msg = entry.record.msg ∧
      e0.parts.bytes = entry.parts.bytes) :
    EntriesSameFresh (entry :: e1) e2 := fun ctx msg sig => by
  rw [← h ctx msg sig]
  unfold isFreshForgery
  rw [List.all_cons]
  cases hpred : !(ctx == entry.record.ctx && msg == entry.record.msg && sig == entry.parts.bytes) with
  | true => simp
  | false =>
    simp only [Bool.false_and]
    symm
    rw [Bool.eq_false_iff]
    intro hall
    rw [List.all_eq_true] at hall
    obtain ⟨e0, he0, hc, hm, hb⟩ := hdup
    have h0 := hall e0 he0
    rw [hc, hm, hb] at h0
    rw [h0] at hpred
    cases hpred

private theorem runAdvRealMsgCtr_advQs_mono (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    (u0 : Bytes) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache signed tbl advQs,
      u0 ∈ advQs →
      prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed tbl advQs)
        (fun st => u0 ∈ st.advQs) = 1
  | _, _, .output .., _, _, _, _, _, hm => by simp [runAdvRealMsgCtr, prob_pure, ite_eq_left hm]
  | _, _, .hashQuery u k, entries, cache, signed, tbl, advQs, hm => by
    rw [runAdvRealMsgCtr]
    split
    · exact runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k _) _ _ _ _ _
        (List.mem_cons_of_mem u hm)
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k v) _ _ _ _ _
          (List.mem_cons_of_mem u hm)
  | _, _, .signQuery ctx msg k, entries, cache, signed, tbl, advQs, hm => by
    unfold runAdvRealMsgCtr
    split
    · cases lookupCache cache ctx msg with
      | some res => exact runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k res) _ _ _ _ _ hm
      | none =>
        rw [prob_bind, ← expect_const unifSecret 1]
        refine expect_congr unifSecret fun r => ?_
        rw [prob_bind, ← expect_const _ 1]
        refine expect_congr _ fun res => ?_
        cases res.1 <;>
          exact runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k _) _ _ _ _ _ hm
    · exact runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k none) _ _ _ _ _ hm

private theorem runAdvRealMsgCtr_advQs_len_le (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) entries cache signed tbl advQs,
      prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A entries cache signed tbl advQs)
        (fun st => st.advQs.length ≤ advQs.length + Q) = 1
  | Q, _, .output .., _, _, _, _, advQs => by
    simp [runAdvRealMsgCtr, prob_pure]
  | Q + 1, _, .hashQuery u k, entries, cache, signed, tbl, advQs => by
    have hlen : (u :: advQs).length + Q = advQs.length + (Q + 1) := by simp; omega
    rw [runAdvRealMsgCtr]
    split
    · rw [← hlen]; exact runAdvRealMsgCtr_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k _) ..
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      rw [← hlen]; exact runAdvRealMsgCtr_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k v) ..
  | _, _, .signQuery ctx msg k, entries, cache, signed, tbl, advQs => by
    unfold runAdvRealMsgCtr
    split
    · cases lookupCache cache ctx msg with
      | some res => exact runAdvRealMsgCtr_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k res) ..
      | none =>
        rw [prob_bind, ← expect_const unifSecret 1]
        refine expect_congr unifSecret fun r => ?_
        rw [prob_bind, ← expect_const _ 1]
        refine expect_congr _ fun res => ?_
        cases res.1 <;>
          exact runAdvRealMsgCtr_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k _) ..
    · exact runAdvRealMsgCtr_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k none) ..

/-- Invariant of the deterministic HMAC-SHA-256 coupling between `runAdvRealHmacFixed` and
`runAdvRealMsgCtr`. -/
private structure HmacDetInv (p : Params) (seed skSeed skPrf randFixed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    (entriesH entriesI : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
    (usedIn : List (Vector UInt8 32))
    (signedH signedI tbl : List (Bytes × Vector UInt8 32)) : Prop where
  rel : SignedHmacRel skPrf signedH signedI
  fresh : EntriesSameFresh entriesH entriesI
  noKeyTbl : ∀ kv ∈ tbl, ¬ isHmacKeyed skPrf kv.1
  signedKeys : ∀ kv ∈ signedH,
    ¬ isHmacKeyed skPrf kv.1 ∨
    (∃ ctx' msg', ctx'.length ≤ 255 ∧ (lookupCache cache ctx' msg').isSome = true ∧
      kv.1 = hmacInnerInput skPrf (randomiserMsg randFixed 0 ctx' msg')) ∨
    (∃ v' ∈ usedIn, kv.1 = hmacOuterInput skPrf v'.toList)
  cacheSettled : ∀ ctx' msg' resOpt, lookupCache cache ctx' msg' = some resOpt →
    ∃ vIn vOut optCV,
      totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl
        (hmacInnerInput skPrf (randomiserMsg randFixed 0 ctx' msg')) = some vIn ∧
      totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl
        (hmacOuterInput skPrf vIn.toList) = some vOut ∧
      MsgCtrSettledFrom p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx' msg'
        (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl 0 maxCtr optCV ∧
      match optCV with
      | none => resOpt = none
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
        resOpt = some parts ∧
        ∃ e0 ∈ entriesH, e0.record.ctx = ctx' ∧ e0.record.msg = msg' ∧ e0.parts.bytes = parts.bytes

private theorem hmac_col_step_arith (q u : Nat) :
    2 * u + (2 * q * (u + 1) + q * (q - 1)) = 2 * (q + 1) * u + (q + 1) * q := by
  have hq : 2 * q + q * (q - 1) = (q + 1) * q := by
    cases q with
    | zero => simp
    | succ q' =>
      simp only [Nat.add_sub_cancel]
      have h1 : (q' + 1) * q' = q' * q' + q' := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (q' + 1 + 1) * (q' + 1) = (q' + 1) * q' + (q' + 1) + (q' + 1) := by
        rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      omega
  have hB : 2 * q * (u + 1) = 2 * q * u + 2 * q := by rw [Nat.mul_succ]
  have hC : 2 * (q + 1) * u = 2 * u + 2 * q * u := by rw [Nat.mul_succ, Nat.add_mul, Nat.add_comm]
  omega

private theorem hmac_col_mono_arith (q u : Nat) :
    2 * q * u + q * (q - 1) ≤ 2 * (q + 1) * u + (q + 1) * q := by
  have h1 : 2 * q * u ≤ 2 * (q + 1) * u := Nat.mul_le_mul_right u (by omega)
  have h2 : q * (q - 1) ≤ (q + 1) * q :=
    Nat.le_trans (Nat.mul_le_mul_left q (by omega)) (Nat.mul_le_mul_right q (by omega))
  omega

private theorem ofNat_mul_ofFrac_one (a d : Nat) (hd : 0 < d) :
    ofNat a * ofFrac 1 d hd = ofFrac a d hd := by
  unfold ofNat
  rw [mul_ofFrac, NNQ.eq_iff, Nat.mul_one, Nat.one_mul]

private theorem ofFrac_pow_succ_eq_hmac (n : Nat) {a b : Nat} (h : a + 1 = b) :
    ofFrac n (2 ^ a) (Nat.two_pow_pos a) =
    ofFrac (2 * n) (2 ^ b) (Nat.two_pow_pos b) := by
  subst h
  rw [NNQ.eq_iff, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm n 2]

private theorem ofFrac_256_eq_257 (n : Nat) :
    ofFrac n (2 ^ 256) (Nat.two_pow_pos 256) = ofFrac (2 * n) (2 ^ 257) (Nat.two_pow_pos 257) :=
  ofFrac_pow_succ_eq_hmac n (a := 256) (b := 257) (by decide)

private theorem ofFrac_128_eq_129_hmac (n : Nat) :
    ofFrac n (2 ^ 128) (Nat.two_pow_pos 128) = ofFrac (2 * n) (2 ^ 129) (Nat.two_pow_pos 129) :=
  ofFrac_pow_succ_eq_hmac n (a := 128) (b := 129) (by decide)

private theorem prob_unifDigestVec_mem_le (xs : List (Vector UInt8 32)) :
    prob unifDigestVec (fun v => v ∈ xs) ≤
      ofFrac (2 * xs.length) (2 ^ 257) (Nat.two_pow_pos 257) := by
  have hub := prob_exists_list_le unifDigestVec xs (fun x v => v = x)
    (ofFrac 1 (2 ^ 256) (Nat.two_pow_pos 256)) (fun x _ => prob_unifDigestVec_eq_le x)
  have hsub : prob unifDigestVec (fun v => v ∈ xs) ≤ prob unifDigestVec (fun v => ∃ x ∈ xs, v = x) :=
    prob_mono unifDigestVec fun v hv => ⟨v, hv, rfl⟩
  refine le_trans hsub (le_trans hub ?_)
  rw [ofNat_mul_ofFrac_one, ofFrac_256_eq_257]
  exact le_refl _

private theorem prob_unifSecret_mem_le (xs : List Bytes) :
    prob unifSecret (fun r => r ∈ xs) ≤
      ofFrac (2 * xs.length) (2 ^ 129) (Nat.two_pow_pos 129) := by
  have hub := prob_exists_list_le unifSecret xs (fun x r => r = x)
    (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun x _ => prob_unifSecret_eq_le x)
  have hsub : prob unifSecret (fun r => r ∈ xs) ≤ prob unifSecret (fun r => ∃ x ∈ xs, r = x) :=
    prob_mono unifSecret fun r hr => ⟨r, hr, rfl⟩
  refine le_trans hsub (le_trans hub ?_)
  rw [ofNat_mul_ofFrac_one, ofFrac_128_eq_129_hmac]
  exact le_refl _

private theorem lookupHonest_not_hmac {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {u : Bytes} (hhmac : isHmacKeyed skPrf u) :
    lookupHonest p seed skSeed Y_pub Y_sec wctr u = none := by
  rw [lookupHonest_eq_none_iff]
  intro a _ heq
  rw [heq] at hhmac
  cases a with
  | params =>
    exact tweakInput_not_isHmacKeyed hseed hskPrf .params p.enc hhmac
  | wotsHash _ _ _ _ | wotsPk _ _ | tree _ _ _ _ | forsTree _ _ _ | wotsDigest _ _
  | msgDigest | wotsPrf _ _ _ | forsPrf _ _ =>
    exact tweakInput_not_isHmacKeyed (boundSeedY_length Y_pub) hskPrf _ _ hhmac

private theorem expect_evalHmacRandomiser_hit
    {detFn : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32)}
    {skPrf rand ctx msg : Bytes} {signed tbl : List (Bytes × Vector UInt8 32)}
    {vIn vOut : Vector UInt8 32}
    (hIn : totalLookup (detFn signed) tbl (hmacInnerInput skPrf (randomiserMsg rand 0 ctx msg)) = some vIn)
    (hOut : totalLookup (detFn signed) tbl (hmacOuterInput skPrf vIn.toList) = some vOut)
    (F : Bytes × List (Bytes × Vector UInt8 32) → NNQ) :
    expect (evalHmacRandomiser detFn skPrf rand ctx msg signed tbl) F =
      F (vOut.toList.take 16, signed) := by
  unfold evalHmacRandomiser queryOracleSigned
  dsimp only
  rw [hIn, expect_bind, expect_pure]
  dsimp only
  rw [hOut, expect_bind, expect_pure, expect_pure]

private theorem expect_evalHmacRandomiser_fresh
    {detFn : List (Bytes × Vector UInt8 32) → Bytes → Option (Vector UInt8 32)}
    {skPrf rand ctx msg : Bytes} {signed tbl : List (Bytes × Vector UInt8 32)}
    (hIn : totalLookup (detFn signed) tbl (hmacInnerInput skPrf (randomiserMsg rand 0 ctx msg)) = none)
    (F : Bytes × List (Bytes × Vector UInt8 32) → NNQ) :
    let uIn := hmacInnerInput skPrf (randomiserMsg rand 0 ctx msg)
    expect (evalHmacRandomiser detFn skPrf rand ctx msg signed tbl) F =
      expect unifDigestVec fun vIn =>
      let signed1 := (uIn, vIn) :: signed
      let uOut := hmacOuterInput skPrf vIn.toList
      expect (queryOracleSigned detFn signed1 tbl uOut) fun resOut =>
      F (resOut.1.toList.take 16, resOut.2) := by
  unfold evalHmacRandomiser queryOracleSigned
  dsimp only
  rw [hIn]
  simp only [expect_bind, expect_pure]

/-- Win probability helper for `runAdvRealHmacFixed` followed by `finishVerify`. -/
private noncomputable def winProbHmacFixed (p : Params) (seed skSeed skPrf randFixed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    {Q q : Nat} (A : Adv Q q) (entriesH : List SignedEntry)
    (signedH tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) : NNQ :=
  prob (.bind (runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr A
          entriesH signedH tbl advQs) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
    (· = true)

/-- Win-or-key-hit probability helper for `runAdvRealMsgCtr` followed by `finishVerify`. -/
private noncomputable def idealProbDet (p : Params) (seed skSeed skPrf : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    {Q q : Nat} (A : Adv Q q) (entriesI : List SignedEntry)
    (cache : List (Bytes × Bytes × Option SigParts))
    (signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) : NNQ :=
  prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr A
          entriesI cache signedI tbl advQs) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (st, vr))
    (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
      EvAdvHitsHmac skPrf o.1)

private theorem winProbHmacFixed_le_one (p : Params) (seed skSeed skPrf randFixed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    {Q q : Nat} (A : Adv Q q) entriesH signedH tbl advQs :
    winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr A entriesH signedH tbl advQs ≤ 1 :=
  prob_le_one _ _

/-- Single fresh-query step lemma for `runAdvRealHmacFixed_coupled` (keeps `whnf` compact). -/
private theorem hmacFixed_fresh_step {p : Params} {seed skSeed skPrf randFixed : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16) (hrand : randFixed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} {maxCtr : Nat}
    {Q q : Nat} (ctx msg : Bytes) (hctx : ctx.length ≤ 255)
    (k : Option SigParts → Adv Q q)
    (entriesH entriesI : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
    (usedIn : List (Vector UInt8 32)) (signedH signedI tbl : List (Bytes × Vector UInt8 32))
    (advQs : List Bytes)
    (hinv : HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
      entriesH entriesI cache usedIn signedH signedI tbl)
    (hlc : lookupCache cache ctx msg = none)
    (hih : ∀ (res : Option SigParts) eH' eI' c' u' sH' sI',
      HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr eH' eI' c' u' sH' sI' tbl →
      winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k res) eH' sH' tbl advQs ≤
      idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k res) eI' c' sI' tbl advQs +
        ofFrac (2 * q * u'.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :
    winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
      (.signQuery ctx msg k) entriesH signedH tbl advQs ≤
    idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
      (.signQuery ctx msg k) entriesI cache signedI tbl advQs +
      ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) := by
  let uIn := hmacInnerInput skPrf (randomiserMsg randFixed 0 ctx msg)
  have hIn_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl uIn = none := by
    have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uIn = none :=
      lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_inner hskPrf (randomiserMsg randFixed 0 ctx msg))
    have htbl : lookupAssoc tbl uIn = none :=
      lookupAssoc_eq_none_iff.mpr fun kv hkv heq =>
        hinv.noKeyTbl kv hkv (heq ▸ isHmacKeyed_inner hskPrf _)
    have hsig : lookupAssoc signedH uIn = none := by
      rw [lookupAssoc_eq_none_iff]
      intro kv hkv heq
      rcases hinv.signedKeys kv hkv with hnot | ⟨ctx', msg', hc', hsome, hin'⟩ | ⟨v', _, hout'⟩
      · exact hnot (heq ▸ isHmacKeyed_inner hskPrf _)
      · have hm := hmacInnerInput_inj (hin'.symm.trans heq)
        obtain ⟨-, -, rfl, rfl⟩ := randomiserMsg_inj hrand hrand hc' hctx hm
        rw [hlc] at hsome; cases hsome
      · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ (heq.symm.trans hout')
    simp [totalLookup, detReal, hhon, hsig, htbl]
  let Bnext := ofFrac (2 * q * (usedIn.length + 1) + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  let RHS := idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
    (.signQuery ctx msg k) entriesI cache signedI tbl advQs
  have hRHS_eq : RHS =
      expect unifSecret fun r =>
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
        (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entriesI) ((ctx, msg, some parts) :: cache) res.2 tbl advQs
      | none =>
        idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
          entriesI ((ctx, msg, none) :: cache) res.2 tbl advQs := by
    unfold RHS idealProbDet
    rw [runAdvRealMsgCtr]; dsimp only; rw [ite_eq_left hctx, hlc]; dsimp only
    simp only [prob_bind, expect_bind]
    refine expect_congr unifSecret fun r => expect_congr _ fun res => ?_
    cases res.1 <;> rfl
  have hLHS_eq : winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
        (.signQuery ctx msg k) entriesH signedH tbl advQs =
      expect unifDigestVec fun vIn =>
      expect (queryOracleSigned (detReal p seed skSeed Y_pub Y_sec wctr) ((uIn, vIn) :: signedH) tbl
          (hmacOuterInput skPrf vIn.toList)) fun resOut =>
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (resOut.1.toList.take 16) ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr resOut.2) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr (resOut.1.toList.take 16) ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, resOut.1.toList.take 16, ctr⟩, parts, v⟩
        winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entriesH) res.2 tbl advQs
      | none =>
        winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k none)
          entriesH res.2 tbl advQs := by
    unfold winProbHmacFixed
    rw [runAdvRealHmacFixed]; dsimp only; rw [ite_eq_left hctx, prob_bind, expect_bind]
    rw [expect_evalHmacRandomiser_fresh hIn_none]
    refine expect_congr unifDigestVec fun vIn => expect_congr _ fun resOut => ?_
    rw [expect_bind]
    refine expect_congr _ fun res => ?_
    cases res.1 <;> rfl
  rw [hLHS_eq]
  have hstep : ∀ vIn : Vector UInt8 32,
      expect (queryOracleSigned (detReal p seed skSeed Y_pub Y_sec wctr) ((uIn, vIn) :: signedH) tbl
          (hmacOuterInput skPrf vIn.toList)) (fun resOut =>
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (resOut.1.toList.take 16) ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr resOut.2) fun res =>
        match res.1 with
        | some (ctr, v) =>
          let parts := signY p Y_pub Y_sec wctr (resOut.1.toList.take 16) ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, resOut.1.toList.take 16, ctr⟩, parts, v⟩
          winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k (some parts))
            (entry :: entriesH) res.2 tbl advQs
        | none =>
          winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k none)
            entriesH res.2 tbl advQs) ≤
      @ite NNQ (vIn ∈ usedIn) (Classical.propDecidable _) 1 0 + (RHS + Bnext) := fun vIn => by
    by_cases hmem : vIn ∈ usedIn
    · rw [ite_eq_left hmem]
      have h1 : (1 : NNQ) ≤ 1 + (RHS + Bnext) := le_add_right 1 _
      rw [← expect_const _ (1 + (RHS + Bnext))]
      refine expect_le _ fun resOut => ?_
      rw [← expect_const _ (1 + (RHS + Bnext))]
      refine expect_le _ fun res => ?_
      cases res.1 <;> exact le_trans (winProbHmacFixed_le_one ..) h1
    · rw [ite_eq_right hmem, zero_add]
      let signedH1 := (uIn, vIn) :: signedH
      let uOut := hmacOuterInput skPrf vIn.toList
      have hOut_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH1) tbl uOut = none := by
        have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uOut = none :=
          lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_outer hskPrf vIn.toList)
        have htbl : lookupAssoc tbl uOut = none :=
          lookupAssoc_eq_none_iff.mpr fun kv hkv heq =>
            hinv.noKeyTbl kv hkv (heq ▸ isHmacKeyed_outer hskPrf _)
        have hsig : lookupAssoc signedH1 uOut = none := by
          rw [lookupAssoc_eq_none_iff]
          intro kv hkv heq
          rcases List.mem_cons.mp hkv with rfl | hr
          · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ heq
          · rcases hinv.signedKeys kv hr with hnot | ⟨_, _, _, _, hin'⟩ | ⟨v', hv', hout'⟩
            · exact hnot (heq ▸ isHmacKeyed_outer hskPrf _)
            · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ (hin'.symm.trans heq)
            · have hveq := hmacOuterInput_inj (hout'.symm.trans heq)
              exact hmem (vec32_eq_of_toList_eq_hmac hveq ▸ hv')
        simp [totalLookup, detReal, hhon, hsig, htbl]
      unfold queryOracleSigned; dsimp only; rw [hOut_none, expect_bind]
      have hV : ∀ vOut : Vector UInt8 32,
          expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
              (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr ((uOut, vOut) :: signedH1)) (fun res =>
            match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
              winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k (some parts))
                (entry :: entriesH) res.2 tbl advQs
            | none =>
              winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k none)
                entriesH res.2 tbl advQs) ≤
          expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
              (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) (fun res =>
            (match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
              idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                (entry :: entriesI) ((ctx, msg, some parts) :: cache) res.2 tbl advQs
            | none =>
              idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                entriesI ((ctx, msg, none) :: cache) res.2 tbl advQs) + Bnext) := fun vOut => by
        let signedH2 := (uOut, vOut) :: signedH1
        have hext1 : OracleExtends p seed skSeed Y_pub Y_sec wctr signedH tbl signedH1 tbl :=
          totalLookup_cons_signed_of_none vIn hIn_none
        have hext2 : OracleExtends p seed skSeed Y_pub Y_sec wctr signedH1 tbl signedH2 tbl :=
          totalLookup_cons_signed_of_none vOut hOut_none
        have hext12 : OracleExtends p seed skSeed Y_pub Y_sec wctr signedH tbl signedH2 tbl :=
          fun u0 v0 h0 => hext2 u0 v0 (hext1 u0 v0 h0)
        have hIn2 : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH2) tbl uIn = some vIn := by
          have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uIn = none :=
            lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_inner hskPrf (randomiserMsg randFixed 0 ctx msg))
          exact hext2 uIn vIn (by simp [totalLookup, detReal, hhon, signedH1, lookupAssoc_cons_eq])
        have hOut2 : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH2) tbl uOut = some vOut := by
          have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uOut = none :=
            lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_outer hskPrf vIn.toList)
          simp [totalLookup, detReal, hhon, signedH2, lookupAssoc_cons_eq]
        have hrel2 : SignedHmacRel skPrf signedH2 signedI :=
          signedHmacRel_cons_hmac (signedHmacRel_cons_hmac hinv.rel (isHmacKeyed_inner hskPrf _))
            (isHmacKeyed_outer hskPrf _)
        refine searchMsgCtr_coupled_hmac hskPrf maxCtr 0 signedH2 signedI hrel2 _ _
          fun optRes sH' sI' hrel' hext' hmem' hset' => ?_
        have hextAll : OracleExtends p seed skSeed Y_pub Y_sec wctr signedH tbl sH' tbl :=
          fun u0 v0 h0 => hext' u0 v0 (hext12 u0 v0 h0)
        have hsKeys : ∀ (resOpt : Option SigParts), ∀ kv ∈ sH',
            ¬ isHmacKeyed skPrf kv.1 ∨
            (∃ ctx' msg', ctx'.length ≤ 255 ∧ (lookupCache ((ctx, msg, resOpt) :: cache) ctx' msg').isSome = true ∧
              kv.1 = hmacInnerInput skPrf (randomiserMsg randFixed 0 ctx' msg')) ∨
            (∃ v' ∈ vIn :: usedIn, kv.1 = hmacOuterInput skPrf v'.toList) := by
          intro resOpt kv hkv
          rcases hmem' kv hkv with h2 | hnot
          · rcases List.mem_cons.mp h2 with rfl | h1
            · exact Or.inr (Or.inr ⟨vIn, List.mem_cons_self .., rfl⟩)
            · rcases List.mem_cons.mp h1 with rfl | h0
              · exact Or.inr (Or.inl ⟨ctx, msg, hctx, by simp [lookupCache], rfl⟩)
              · rcases hinv.signedKeys kv h0 with hn | ⟨c', m', hc', hlu', hu'⟩ | ⟨v', hv', hu'⟩
                · exact Or.inl hn
                · refine Or.inr (Or.inl ⟨c', m', hc', ?_, hu'⟩)
                  unfold lookupCache at hlu' ⊢
                  simp only [List.find?_cons]
                  cases (ctx == c' && msg == m') <;> simp [hlu']
                · exact Or.inr (Or.inr ⟨v', List.mem_cons_of_mem _ hv', hu'⟩)
          · exact Or.inl hnot
        cases optRes with
        | none =>
          dsimp only
          have hinv' : HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
              entriesH entriesI ((ctx, msg, none) :: cache) (vIn :: usedIn) sH' sI' tbl :=
            ⟨hrel', hinv.fresh, hinv.noKeyTbl, hsKeys none, fun ctx' msg' resOpt' hlc' => by
              unfold lookupCache at hlc'
              simp only [List.find?_cons] at hlc'
              cases hcm : (ctx == ctx' && msg == msg') with
              | true =>
                simp only [hcm, Option.some.injEq] at hlc'
                simp only [Bool.and_eq_true, beq_iff_eq] at hcm
                obtain ⟨rfl, rfl⟩ := hcm; subst hlc'
                exact ⟨vIn, vOut, none, hext' _ _ hIn2, hext' _ _ hOut2, hset', rfl⟩
              | false =>
                simp only [hcm] at hlc'
                obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hinv.cacheSettled ctx' msg' resOpt' hlc'
                exact ⟨a, b, c, hextAll _ _ h1, hextAll _ _ h2, msgCtrSettledFrom_mono hextAll h3, h4⟩⟩
          exact hih none entriesH entriesI ((ctx, msg, none) :: cache) (vIn :: usedIn) sH' sI' hinv'
        | some cv =>
          rcases cv with ⟨ctr, v⟩
          dsimp only
          let r := vOut.toList.take 16
          let parts := signY p Y_pub Y_sec wctr r ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
          have hinv' : HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
              (entry :: entriesH) (entry :: entriesI) ((ctx, msg, some parts) :: cache)
              (vIn :: usedIn) sH' sI' tbl :=
            ⟨hrel', entriesSameFresh_cons_both hinv.fresh entry, hinv.noKeyTbl, hsKeys (some parts),
              fun ctx' msg' resOpt' hlc' => by
                unfold lookupCache at hlc'
                simp only [List.find?_cons] at hlc'
                cases hcm : (ctx == ctx' && msg == msg') with
                | true =>
                  simp only [hcm, Option.some.injEq] at hlc'
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcm
                  obtain ⟨rfl, rfl⟩ := hcm; subst hlc'
                  exact ⟨vIn, vOut, some (ctr, v), hext' _ _ hIn2, hext' _ _ hOut2, hset',
                    rfl, entry, List.mem_cons_self .., rfl, rfl, rfl⟩
                | false =>
                  simp only [hcm] at hlc'
                  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hinv.cacheSettled ctx' msg' resOpt' hlc'
                  refine ⟨a, b, c, hextAll _ _ h1, hextAll _ _ h2, msgCtrSettledFrom_mono hextAll h3, ?_⟩
                  cases c with
                  | none => exact h4
                  | some cv' =>
                    obtain ⟨hr, e', he', h4c, h4m, h4b⟩ := h4
                    exact ⟨hr, e', List.mem_cons_of_mem _ he', h4c, h4m, h4b⟩⟩
          exact hih (some parts) (entry :: entriesH) (entry :: entriesI) ((ctx, msg, some parts) :: cache)
            (vIn :: usedIn) sH' sI' hinv'
      let body (r : Bytes) : NNQ :=
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) (fun res =>
          (match res.1 with
          | some (ctr, v) =>
            let parts := signY p Y_pub Y_sec wctr r ctr v.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
            idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
              (entry :: entriesI) ((ctx, msg, some parts) :: cache) res.2 tbl advQs
          | none =>
            idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
              entriesI ((ctx, msg, none) :: cache) res.2 tbl advQs) + Bnext)
      calc expect unifDigestVec (fun vOut => expect (.pure (vOut, (uOut, vOut) :: signedH1)) _)
          = expect unifDigestVec (fun vOut =>
              expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                  (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr ((uOut, vOut) :: signedH1)) _) :=
            expect_congr unifDigestVec fun _ => expect_pure ..
        _ ≤ expect unifDigestVec (fun vOut => body (vOut.toList.take 16)) :=
            expect_le unifDigestVec hV
        _ = expect unifSecret body :=
            expect_unifDigestVec_take16 body
        _ = RHS + Bnext := by
            rw [hRHS_eq]
            dsimp only [body]
            rw [expect_congr unifSecret (fun _ => by rw [expect_add, expect_const]),
              expect_add, expect_const]
  calc expect unifDigestVec _
      ≤ expect unifDigestVec (fun vIn =>
          @ite NNQ (vIn ∈ usedIn) (Classical.propDecidable _) 1 0 + (RHS + Bnext)) :=
        expect_le unifDigestVec hstep
    _ = prob unifDigestVec (fun vIn => vIn ∈ usedIn) + (RHS + Bnext) := by
        rw [expect_add, expect_const]; rfl
    _ ≤ ofFrac (2 * usedIn.length) (2 ^ 257) (Nat.two_pow_pos 257) + (RHS + Bnext) :=
        add_le_add (prob_unifDigestVec_mem_le usedIn) (le_refl _)
    _ = RHS + (ofFrac (2 * usedIn.length) (2 ^ 257) (Nat.two_pow_pos 257) + Bnext) := by
        rw [← add_assoc, add_comm _ RHS, add_assoc]
    _ = RHS + ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) := by
        congr 1
        dsimp only [Bnext]
        rw [add_ofFrac_same, hmac_col_step_arith]

/-- Core coupling for deterministic HMAC-SHA-256 mode (`randFixed` any 16 bytes, `randFixed = seed`
for SPEC deterministic signing). -/
private theorem runAdvRealHmacFixed_coupled {p : Params} {seed skSeed skPrf randFixed : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16) (hrand : randFixed.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q)
      (entriesH entriesI : List SignedEntry) (cache : List (Bytes × Bytes × Option SigParts))
      (usedIn : List (Vector UInt8 32))
      (signedH signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
        entriesH entriesI cache usedIn signedH signedI tbl →
      winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr A entriesH signedH tbl advQs ≤
      idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A entriesI cache signedI tbl advQs +
        ofFrac (2 * q * usedIn.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  | _, _, .output ctx msg sig, entriesH, entriesI, cache, usedIn, signedH, signedI, tbl, advQs, hinv => by
    unfold winProbHmacFixed idealProbDet
    simp only [runAdvRealHmacFixed, runAdvRealMsgCtr, prob_bind, expect_pure]
    rw [finishVerify_congr_hmac hseed hskPrf hinv.rel ctx msg sig, hinv.fresh ctx msg sig]
    change prob (finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl) _ ≤
      prob (finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl) _ + _
    refine le_trans (prob_mono _ fun vr h => Or.inl ((Bool.and_eq_true ..).mp h)) (le_add_right _ _)
  | _, _, .hashQuery u k, entriesH, entriesI, cache, usedIn, signedH, signedI, tbl, advQs, hinv => by
    by_cases hhmac : isHmacKeyed skPrf u
    · have hR1 : idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (.hashQuery u k)
          entriesI cache signedI tbl advQs = 1 := by
        unfold idealProbDet
        have hadv1 : prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
            entriesI cache signedI tbl advQs) (fun st => u ∈ st.advQs) = 1 := by
          rw [runAdvRealMsgCtr]
          split
          · exact runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u (k _) _ _ _ _ _
              (List.mem_cons_self ..)
          · rw [prob_bind, ← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvRealMsgCtr_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u (k v) _ _ _ _ _
                (List.mem_cons_self ..)
        have hge : prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
            entriesI cache signedI tbl advQs) (fun st => u ∈ st.advQs) ≤
            prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
                entriesI cache signedI tbl advQs) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
            (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
              EvAdvHitsHmac skPrf o.1) := by
          rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hm : u ∈ st.advQs
          · rw [ite_eq_left hm]
            have h1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (st, vr))
              (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
                EvAdvHitsHmac skPrf o.1) = 1 := by
              rw [prob_bind_pure]; unfold prob
              exact (expect_congr _ fun _ => ite_eq_left (Or.inr ⟨u, hm, hhmac⟩)).trans (expect_const _ 1)
            unfold prob at h1; rw [h1]; exact le_refl 1
          · rw [ite_eq_right hm]; exact zero_le _
        rw [hadv1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      rw [hR1]; exact le_trans (winProbHmacFixed_le_one ..) (le_add_right 1 _)
    · have hlu_eq := totalLookup_detReal_congr (p := p) (seed := seed) (skSeed := skSeed)
        (Y_pub := Y_pub) (Y_sec := Y_sec) (wctr := wctr) (tbl := tbl) hinv.rel hhmac
      unfold winProbHmacFixed idealProbDet
      rw [runAdvRealHmacFixed, runAdvRealMsgCtr, hlu_eq]
      cases hlu : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u with
      | some v =>
        exact runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr (k v) entriesH entriesI cache usedIn
          signedH signedI tbl (u :: advQs) hinv
      | none =>
        have hluH : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl u = none :=
          hlu_eq.trans hlu
        simp only [prob_bind, expect_bind]
        have hpt : ∀ v : Vector UInt8 32,
            winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr (k v)
              entriesH signedH ((u, v) :: tbl) (u :: advQs) ≤
            idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
              entriesI cache signedI ((u, v) :: tbl) (u :: advQs) +
            ofFrac (2 * _ * usedIn.length + _ * (_ - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun v => by
          have hext := totalLookup_cons_tbl_of_none v hluH
          refine runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr (k v) entriesH entriesI cache usedIn
            signedH signedI ((u, v) :: tbl) (u :: advQs)
            ⟨hinv.rel, hinv.fresh, fun kv hkv => by
                rcases List.mem_cons.mp hkv with rfl | hr
                · exact hhmac
                · exact hinv.noKeyTbl kv hr,
              hinv.signedKeys, fun ctx' msg' resOpt hlc => by
                obtain ⟨vIn, vOut, optCV, hIn, hOut, hSet, hM⟩ := hinv.cacheSettled ctx' msg' resOpt hlc
                exact ⟨vIn, vOut, optCV, hext _ _ hIn, hext _ _ hOut, msgCtrSettledFrom_mono hext hSet, hM⟩⟩
        calc expect unifDigestVec _
            ≤ expect unifDigestVec (fun v =>
                idealProbDet p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
                  entriesI cache signedI ((u, v) :: tbl) (u :: advQs) +
                ofFrac (2 * _ * usedIn.length + _ * (_ - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :=
              expect_le unifDigestVec fun v => hpt v
          _ = _ := by rw [expect_add, expect_const]; rfl
  | Q, q + 1, .signQuery ctx msg k, entriesH, entriesI, cache, usedIn, signedH, signedI, tbl, advQs, hinv => by
    have hmon : ofFrac (2 * q * usedIn.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) ≤
        ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) :=
      ofFrac_le_ofFrac (Nat.two_pow_pos 257) (hmac_col_mono_arith q usedIn.length)
    rw [Nat.add_sub_cancel]
    by_cases hctx : ctx.length ≤ 255
    · cases hlc : lookupCache cache ctx msg with
      | some resOpt =>
        obtain ⟨vIn, vOut, optCV, hIn, hOut, hSet, hM⟩ := hinv.cacheSettled ctx msg resOpt hlc
        unfold winProbHmacFixed idealProbDet
        rw [runAdvRealHmacFixed, runAdvRealMsgCtr]; dsimp only
        rw [ite_eq_left hctx, ite_eq_left hctx, hlc]; dsimp only
        rw [prob_bind, expect_bind, expect_evalHmacRandomiser_hit hIn hOut]
        dsimp only
        rw [expect_bind, searchMsgCtr_of_settled_expect hSet]
        cases optCV with
        | none =>
          dsimp only at hM ⊢; subst hM
          exact le_trans
            (runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr (k none) entriesH entriesI cache usedIn
              signedH signedI tbl advQs hinv)
            (add_le_add (le_refl _) hmon)
        | some cv =>
          rcases cv with ⟨ctr, v⟩
          dsimp only at hM ⊢
          obtain ⟨rfl, e0, he0, he0c, he0m, he0b⟩ := hM
          let r := vOut.toList.take 16
          let parts := signY p Y_pub Y_sec wctr r ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
          have hinv' : HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
              (entry :: entriesH) entriesI cache usedIn signedH signedI tbl :=
            ⟨hinv.rel, entriesSameFresh_cons_dup hinv.fresh ⟨e0, he0, he0c, he0m, he0b⟩,
              hinv.noKeyTbl, hinv.signedKeys, fun ctx' msg' resOpt' hlc' => by
                obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hinv.cacheSettled ctx' msg' resOpt' hlc'
                refine ⟨a, b, c, h1, h2, h3, ?_⟩
                cases c with
                | none => exact h4
                | some cv' =>
                  obtain ⟨hr, e', he', h4c, h4m, h4b⟩ := h4
                  exact ⟨hr, e', List.mem_cons_of_mem _ he', h4c, h4m, h4b⟩⟩
          exact le_trans
            (runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr (k (some parts))
              (entry :: entriesH) entriesI cache usedIn signedH signedI tbl advQs hinv')
            (add_le_add (le_refl _) hmon)
      | none =>
        exact hmacFixed_fresh_step hseed hskPrf hrand ctx msg hctx k
          entriesH entriesI cache usedIn signedH signedI tbl advQs hinv hlc
          (fun res eH' eI' c' u' sH' sI' hinv' =>
            runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr (k res) eH' eI' c' u' sH' sI' tbl advQs hinv')
    · unfold winProbHmacFixed idealProbDet
      rw [runAdvRealHmacFixed, runAdvRealMsgCtr]; dsimp only
      rw [ite_eq_right hctx, ite_eq_right hctx]
      exact le_trans
        (runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr (k none) entriesH entriesI cache usedIn
          signedH signedI tbl advQs hinv)
        (add_le_add (le_refl _) hmon)

/-- Black-box reduction from the fixed-`rand` HMAC-SHA-256 randomiser game to the ideal-`R`
deterministic game `sufCmaGameRealMsgCtrWithRej`, with extra loss `Q / 2^128 + q·(q − 1) / 2^257`. -/
theorem sufCmaGameRealHmacFixedWithRej_le {p : Params} {seed randFixed : Bytes}
    (hseed : seed.length = 16) (hrand : randFixed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRealHmacFixedWithRej p seed randFixed Y_pub wctr rejWots maxCtr Q q A) (· = true) ≤
      prob (sufCmaGameRealMsgCtrWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  unfold sufCmaGameRealHmacFixedWithRej sufCmaGameRealMsgCtrWithRej
  have hL_swap :
      prob (.bind unifSecret fun skPrf =>
        .bind unifSecret fun skSeed =>
        .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
        .bind (runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
      expect unifSecret fun skPrf =>
        winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] := by
    have h1 : prob (.bind unifSecret fun skPrf =>
        .bind unifSecret fun skSeed =>
        .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
        .bind (runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
      expect unifSecret fun skPrf =>
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] := by
      simp only [prob_bind]; rfl
    rw [h1, expect_swap]
    exact expect_congr unifSecret fun skSeed => expect_swap ..
  rw [hL_swap]
  have hinner : ∀ skSeed Y_sec,
      expect unifSecret (fun skPrf =>
        winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) ≤
      prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun skSeed Y_sec => by
    let idealD := Dist.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (st, vr)
    have hpt : ∀ skPrf : Bytes, skPrf.length = 16 →
        winProbHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] ≤
        prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
        prob idealD (fun o => EvAdvHitsHmac skPrf o.1) +
        ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun skPrf hskPrf => by
      have hinv0 : HmacDetInv p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
          [] [] [] [] rejWots rejWots [] :=
        ⟨fun _ _ => rfl, entriesSameFresh_refl [], by simp,
          fun kv hkv => Or.inl (by
            obtain ⟨⟨j, g, c, -, -, -, -, hu⟩, -⟩ := hrej.2 kv hkv
            rw [hu]; exact tweakInput_not_isHmacKeyed (boundSeedY_length Y_pub) hskPrf (.wotsDigest j g) _),
          by simp [lookupCache]⟩
      have hc := runAdvRealHmacFixed_coupled hseed hskPrf hrand maxCtr
        (A (seed ++ pkRootY p Y_pub)) [] [] [] [] rejWots rejWots [] [] hinv0
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hc
      exact le_trans hc (add_le_add (prob_or_le idealD _ _) (le_refl _))
    have hwin_eq : prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) =
        prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
              (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
      simp only [idealD, prob_bind, prob_pure]
      refine expect_congr _ fun st => expect_congr _ fun vr => ?_
      by_cases h : vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true
      · rw [ite_eq_left h, ite_eq_left (by simp [h.1, h.2])]
      · rw [ite_eq_right h, ite_eq_right (by rw [Bool.and_eq_true]; exact h)]
    have hkey_le : expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) ≤
        ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) := by
      have hsw : expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) =
          expect idealD (fun o => prob unifSecret (fun skPrf => EvAdvHitsHmac skPrf o.1)) := by
        unfold prob; exact expect_swap unifSecret idealD _
      rw [hsw]
      have hlen1 : prob idealD (fun o => o.1.advQs.length ≤ Q) = 1 := by
        have h1 := runAdvRealMsgCtr_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []
        simp only [List.length_nil, Nat.zero_add] at h1
        have hge : prob (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
              (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []) (fun st => st.advQs.length ≤ Q) ≤
            prob idealD (fun o => o.1.advQs.length ≤ Q) := by
          unfold idealD; rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hq : st.advQs.length ≤ Q
          · rw [ite_eq_left hq]
            have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (st, vr)) (fun o => o.1.advQs.length ≤ Q) = 1 := by
              rw [prob_bind_pure]; unfold prob
              exact (expect_congr _ fun _ => ite_eq_left hq).trans (expect_const _ 1)
            unfold prob at hfin1; rw [hfin1]; exact le_refl 1
          · rw [ite_eq_right hq]; exact zero_le _
        rw [h1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      refine expect_le_of_prob_one hlen1 (fun _ => prob_le_one _ _) fun o ho => ?_
      have hub := prob_exists_list_le unifSecret o.1.advQs (fun u skPrf => isHmacKeyed skPrf u)
        (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun u _ => prob_unifSecret_isHmacKeyed_le u)
      refine le_trans hub ?_
      rw [ofNat_mul_ofFrac_one]
      exact ofFrac_le_ofFrac (Nat.two_pow_pos 128) ho
    calc expect unifSecret _
        ≤ expect unifSecret (fun skPrf =>
            prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
            prob idealD (fun o => EvAdvHitsHmac skPrf o.1) +
            ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) := by
          unfold unifSecret; simp only [expect_bind, expect_pure]
          exact expect_le _ fun N => hpt (be N.val 16) (be_length N.val 16)
      _ = prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
            expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) +
            ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
          simp only [expect_add, expect_const]
      _ ≤ _ := by
          rw [hwin_eq]
          exact add_le_add (add_le_add (le_refl _) hkey_le) (le_refl _)
  calc expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec => _)
      ≤ expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
                (A (seed ++ pkRootY p Y_pub)) [] [] rejWots [] []) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) +
          ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
          ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :=
        expect_le unifSecret fun skSeed => expect_le (sampleMap (secDomainAdrs p)) fun Y_sec => hinner skSeed Y_sec
    _ = _ := by simp only [expect_add, expect_const, prob_bind]

/-- **General uniform-oracle SUF-CMA bound with SPEC HMAC-SHA-256 randomiser and any fixed 16-byte
`randFixed`** (covers deterministic signing at `randFixed = seed`, and a stuck-constant RNG for any
fixed 16-byte value). -/
theorem rom_suf_cma_security_uniform_pub_hmac_fixed {p : Params} (hv : p.Valid)
    {seed randFixed : Bytes} (hseed : seed.length = 16) (hrand : randFixed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHmacFixed p seed randFixed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  let B := ofFrac (4 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  unfold sufCmaGameUniformPubHmacFixed
  rw [prob_bind]
  refine expect_le_of_prob_one (prob_samplePubWithWotsCtr_valid hv hmaxW)
    (fun _ => prob_le_one _ _) fun opt hopt => ?_
  cases opt with
  | none =>
    rw [prob_pure, ite_eq_right (by decide)]; exact zero_le B
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    have h1 := sufCmaGameRealHmacFixedWithRej_le hseed hrand hopt.2 maxMsgCtr Q q A
    have h2 := rom_suf_cma_security_real_msg_ctr_with_rej hv hseed hopt.1 hopt.2 hmaxM Q q A
    refine le_trans h1 (le_trans (add_le_add (add_le_add h2 (le_refl _)) (le_refl _)) ?_)
    have hrearr : ∀ a b c d : NNQ, a + b + c + d = (a + c) + d + b := fun a b c d => by
      simp only [add_assoc]
      congr 1
      rw [add_comm b (c + d), add_assoc c d b]
    rw [hrearr, add_ofFrac_same]
    have hnum : 3 * Q + 2 * p.hashCalls + Q = 4 * Q + 2 * p.hashCalls := by omega
    rw [hnum]; exact le_refl _

/-- **General uniform-oracle SUF-CMA bound with SPEC deterministic HMAC-SHA-256 randomiser**
(`rand = PK.seed`, both HMAC hash calls routed through the random oracle, `SK.prf` uniform). -/
theorem rom_suf_cma_security_uniform_pub_hmac_det {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHmacDet p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (4 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z :=
  rom_suf_cma_security_uniform_pub_hmac_fixed hv hseed hseed hmaxW hmaxM Q q A

private theorem ofFrac_scale_pow2_hmac {n k a b : Nat} (h : a + k = b) :
    ofFrac n (2 ^ a) (Nat.two_pow_pos a) = ofFrac (2 ^ k * n) (2 ^ b) (Nat.two_pow_pos b) := by
  rw [NNQ.eq_iff, ← h, Nat.pow_add, Nat.mul_comm (2 ^ a) (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm n (2 ^ k)]

/-- **`B_SLH_DSA_128` deterministic HMAC-SHA-256 randomiser bound** (`q ≤ 2^34`, `maxWotsCtr, maxMsgCtr ≤ 2^32`):
`Pr[win] ≤ (17·Q + 3441) / 2^130 + q·(q − 1) / 2^257`. -/
theorem B_SLH_DSA_128_suf_cma_uniform_pub_hmac_det_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHmacDet B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (17 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  refine le_trans (rom_suf_cma_security_uniform_pub_hmac_det hv hseed hmaxW hmaxM Q q A) ?_
  have hcap := B_SLH_DSA_128_fors_cap hq
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_left _ hcap)) ?_
  have hc : B_SLH_DSA_128.hashCalls = 430 := by decide
  rw [hc]
  have hleft : ofFrac (4 * Q + 2 * 430) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (16 * Q + 3440) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [ofFrac_scale_pow2_hmac (k := 2) (b := 130) (by decide)]
    have hnum : 2 ^ 2 * (4 * Q + 2 * 430) = 16 * Q + 3440 := by omega
    rw [hnum]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  rw [hleft, hmul]
  have hrearr : ∀ a b c : NNQ, a + b + c = (a + c) + b := fun a b c => by
    rw [add_assoc, add_comm b c, ← add_assoc]
  rw [hrearr, add_ofFrac_same]
  have hnum : 16 * Q + 3440 + (Q + 1) = 17 * Q + 3441 := by omega
  rw [hnum]; exact le_refl _

/-! ## Section 5: Hedged HMAC-SHA-256 coupling and security bounds -/

private theorem runAdvRealHedged_advQs_mono (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    (u0 : Bytes) :
    ∀ {Q q : Nat} (A : Adv Q q) entries signed tbl advQs,
      u0 ∈ advQs →
      prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr A entries signed tbl advQs)
        (fun st => u0 ∈ st.advQs) = 1
  | _, _, .output .., _, _, _, _, hm => by simp [runAdvRealHedged, prob_pure, ite_eq_left hm]
  | _, _, .hashQuery u k, entries, signed, tbl, advQs, hm => by
    rw [runAdvRealHedged]
    split
    · exact runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k _) _ _ _ _
        (List.mem_cons_of_mem u hm)
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      exact expect_congr unifDigestVec fun v =>
        runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k v) _ _ _ _
          (List.mem_cons_of_mem u hm)
  | _, _, .signQuery ctx msg k, entries, signed, tbl, advQs, hm => by
    unfold runAdvRealHedged
    split
    · rw [prob_bind, ← expect_const unifSecret 1]
      refine expect_congr unifSecret fun r => ?_
      rw [prob_bind, ← expect_const _ 1]
      refine expect_congr _ fun res => ?_
      cases res.1 <;>
        exact runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k _) _ _ _ _ hm
    · exact runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u0 (k none) _ _ _ _ hm

private theorem runAdvRealHedged_advQs_len_le (p : Params) (seed skSeed : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) entries signed tbl advQs,
      prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr A entries signed tbl advQs)
        (fun st => st.advQs.length ≤ advQs.length + Q) = 1
  | Q, _, .output .., _, _, _, advQs => by
    simp [runAdvRealHedged, prob_pure]
  | Q + 1, _, .hashQuery u k, entries, signed, tbl, advQs => by
    have hlen : (u :: advQs).length + Q = advQs.length + (Q + 1) := by simp; omega
    rw [runAdvRealHedged]
    split
    · rw [← hlen]; exact runAdvRealHedged_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k _) ..
    · rw [prob_bind, ← expect_const unifDigestVec 1]
      refine expect_congr unifDigestVec fun v => ?_
      rw [← hlen]; exact runAdvRealHedged_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k v) ..
  | _, _, .signQuery ctx msg k, entries, signed, tbl, advQs => by
    unfold runAdvRealHedged
    split
    · rw [prob_bind, ← expect_const unifSecret 1]
      refine expect_congr unifSecret fun r => ?_
      rw [prob_bind, ← expect_const _ 1]
      refine expect_congr _ fun res => ?_
      cases res.1 <;>
        exact runAdvRealHedged_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k _) ..
    · exact runAdvRealHedged_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr (k none) ..

/-- Invariant of the hedged HMAC-SHA-256 coupling between `runAdvRealHmacHedged` and
`runAdvRealHedged`. -/
private structure HmacHedgedInv (skPrf : Bytes) (usedRands : List Bytes)
    (usedIn : List (Vector UInt8 32))
    (signedH signedI tbl : List (Bytes × Vector UInt8 32)) : Prop where
  rel : SignedHmacRel skPrf signedH signedI
  noKeyTbl : ∀ kv ∈ tbl, ¬ isHmacKeyed skPrf kv.1
  signedKeys : ∀ kv ∈ signedH,
    ¬ isHmacKeyed skPrf kv.1 ∨
    (∃ rand' ctx' msg', rand' ∈ usedRands ∧ rand'.length = 16 ∧ ctx'.length ≤ 255 ∧
      kv.1 = hmacInnerInput skPrf (randomiserMsg rand' 0 ctx' msg')) ∨
    (∃ v' ∈ usedIn, kv.1 = hmacOuterInput skPrf v'.toList)

/-- Win probability helper for `runAdvRealHmacHedged` followed by `finishVerify`. -/
private noncomputable def winProbHmacHedged (p : Params) (seed skSeed skPrf : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
    (signedH tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) : NNQ :=
  prob (.bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A
          entries signedH tbl advQs) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig))
    (· = true)

/-- Win-or-key-hit probability helper for `runAdvRealHedged` followed by `finishVerify`. -/
private noncomputable def idealProbHedged (p : Params) (seed skSeed skPrf : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
    (signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes) : NNQ :=
  prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr A
          entries signedI tbl advQs) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (st, vr))
    (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
      EvAdvHitsHmac skPrf o.1)

private theorem winProbHmacHedged_le_one (p : Params) (seed skSeed skPrf : Bytes)
    (Y_pub Y_sec : Adrs → Vector UInt8 32) (wctr : Nat → Nat → Bytes → Bytes) (maxCtr : Nat)
    {Q q : Nat} (A : Adv Q q) entries signedH tbl advQs :
    winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A entries signedH tbl advQs ≤ 1 :=
  prob_le_one _ _

/-- Single signing-query step lemma for `runAdvRealHmacHedged_coupled` (keeps `whnf` compact). -/
private theorem hmacHedged_sign_step {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} {maxCtr : Nat}
    {Q q : Nat} (ctx msg : Bytes) (hctx : ctx.length ≤ 255)
    (k : Option SigParts → Adv Q q) (entries : List SignedEntry)
    (usedRands : List Bytes) (usedIn : List (Vector UInt8 32))
    (signedH signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes)
    (hinv : HmacHedgedInv skPrf usedRands usedIn signedH signedI tbl)
    (hih : ∀ (res : Option SigParts) e' uR' uI' sH' sI',
      HmacHedgedInv skPrf uR' uI' sH' sI' tbl →
      winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k res) e' sH' tbl advQs ≤
      idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k res) e' sI' tbl advQs +
        ofFrac (2 * q * uR'.length + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
        ofFrac (2 * q * uI'.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :
    winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
      (.signQuery ctx msg k) entries signedH tbl advQs ≤
    idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
      (.signQuery ctx msg k) entries signedI tbl advQs +
      ofFrac (2 * (q + 1) * usedRands.length + (q + 1) * q) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) := by
  let BnextR := ofFrac (2 * q * (usedRands.length + 1) + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129)
  let BnextI := ofFrac (2 * q * (usedIn.length + 1) + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  let BcolI := ofFrac (2 * usedIn.length) (2 ^ 257) (Nat.two_pow_pos 257)
  let RHS := idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
    (.signQuery ctx msg k) entries signedI tbl advQs
  have hRHS_eq : RHS =
      expect unifSecret fun r =>
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
        (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr r ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
        idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs := by
    unfold RHS idealProbHedged
    rw [runAdvRealHedged]; dsimp only; rw [ite_eq_left hctx]
    simp only [prob_bind, expect_bind]
    refine expect_congr unifSecret fun r => expect_congr _ fun res => ?_
    cases res.1 <;> rfl
  have hLHS_eq : winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
        (.signQuery ctx msg k) entries signedH tbl advQs =
      expect unifSecret fun rand =>
      expect (evalHmacRandomiser (detReal p seed skSeed Y_pub Y_sec wctr) skPrf rand ctx msg signedH tbl) fun rRes =>
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) rRes.1 ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr rRes.2) fun res =>
      match res.1 with
      | some (ctr, v) =>
        let parts := signY p Y_pub Y_sec wctr rRes.1 ctr v.toList
        let entry : SignedEntry := ⟨⟨ctx, msg, rRes.1, ctr⟩, parts, v⟩
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
          (entry :: entries) res.2 tbl advQs
      | none =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
          entries res.2 tbl advQs := by
    unfold winProbHmacHedged
    rw [runAdvRealHmacHedged]; dsimp only; rw [ite_eq_left hctx]
    simp only [prob_bind, expect_bind]
    refine expect_congr unifSecret fun rand => expect_congr _ fun rRes => expect_congr _ fun res => ?_
    cases res.1 <;> rfl
  rw [hLHS_eq]
  have hrandStep : ∀ rand : Bytes, rand.length = 16 →
      expect (evalHmacRandomiser (detReal p seed skSeed Y_pub Y_sec wctr) skPrf rand ctx msg signedH tbl) (fun rRes =>
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) rRes.1 ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr rRes.2) fun res =>
        match res.1 with
        | some (ctr, v) =>
          let parts := signY p Y_pub Y_sec wctr rRes.1 ctr v.toList
          let entry : SignedEntry := ⟨⟨ctx, msg, rRes.1, ctr⟩, parts, v⟩
          winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
            (entry :: entries) res.2 tbl advQs
        | none =>
          winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
            entries res.2 tbl advQs) ≤
      @ite NNQ (rand ∈ usedRands) (Classical.propDecidable _) 1 0 + (RHS + BnextR + (BcolI + BnextI)) := fun rand hrand_len => by
    by_cases hrMem : rand ∈ usedRands
    · rw [ite_eq_left hrMem]
      have h1 : (1 : NNQ) ≤ 1 + (RHS + BnextR + (BcolI + BnextI)) := le_add_right 1 _
      rw [← expect_const _ (1 + (RHS + BnextR + (BcolI + BnextI)))]
      refine expect_le _ fun _ => ?_
      rw [← expect_const _ (1 + (RHS + BnextR + (BcolI + BnextI)))]
      refine expect_le _ fun res => ?_
      cases res.1 <;> exact le_trans (winProbHmacHedged_le_one ..) h1
    · rw [ite_eq_right hrMem, zero_add]
      let uIn := hmacInnerInput skPrf (randomiserMsg rand 0 ctx msg)
      have hIn_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH) tbl uIn = none := by
        have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uIn = none :=
          lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_inner hskPrf (randomiserMsg rand 0 ctx msg))
        have htbl : lookupAssoc tbl uIn = none :=
          lookupAssoc_eq_none_iff.mpr fun kv hkv heq =>
            hinv.noKeyTbl kv hkv (heq ▸ isHmacKeyed_inner hskPrf _)
        have hsig : lookupAssoc signedH uIn = none := by
          rw [lookupAssoc_eq_none_iff]
          intro kv hkv heq
          rcases hinv.signedKeys kv hkv with hnot | ⟨rand', ctx', msg', hr', hr'_len, hc', hin'⟩ | ⟨_, _, hout'⟩
          · exact hnot (heq ▸ isHmacKeyed_inner hskPrf _)
          · have hm := hmacInnerInput_inj (hin'.symm.trans heq)
            obtain ⟨rfl, -, -, -⟩ := randomiserMsg_inj hr'_len hrand_len hc' hctx hm
            exact hrMem hr'
          · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ (heq.symm.trans hout')
        simp [totalLookup, detReal, hhon, hsig, htbl]
      rw [expect_evalHmacRandomiser_fresh hIn_none]
      dsimp only
      have hInStep : ∀ vIn : Vector UInt8 32,
          expect (queryOracleSigned (detReal p seed skSeed Y_pub Y_sec wctr) ((uIn, vIn) :: signedH) tbl
              (hmacOuterInput skPrf vIn.toList)) (fun resOut =>
            expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (resOut.1.toList.take 16) ctx msg
                (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr resOut.2) fun res =>
            match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr (resOut.1.toList.take 16) ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, resOut.1.toList.take 16, ctr⟩, parts, v⟩
              winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                (entry :: entries) res.2 tbl advQs
            | none =>
              winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                entries res.2 tbl advQs) ≤
          @ite NNQ (vIn ∈ usedIn) (Classical.propDecidable _) 1 0 + (RHS + BnextR + BnextI) := fun vIn => by
        by_cases hmem : vIn ∈ usedIn
        · rw [ite_eq_left hmem]
          have h1 : (1 : NNQ) ≤ 1 + (RHS + BnextR + BnextI) := le_add_right 1 _
          rw [← expect_const _ (1 + (RHS + BnextR + BnextI))]
          refine expect_le _ fun _ => ?_
          rw [← expect_const _ (1 + (RHS + BnextR + BnextI))]
          refine expect_le _ fun res => ?_
          cases res.1 <;> exact le_trans (winProbHmacHedged_le_one ..) h1
        · rw [ite_eq_right hmem, zero_add]
          let signedH1 := (uIn, vIn) :: signedH
          let uOut := hmacOuterInput skPrf vIn.toList
          have hOut_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedH1) tbl uOut = none := by
            have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uOut = none :=
              lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_outer hskPrf vIn.toList)
            have htbl : lookupAssoc tbl uOut = none :=
              lookupAssoc_eq_none_iff.mpr fun kv hkv heq =>
                hinv.noKeyTbl kv hkv (heq ▸ isHmacKeyed_outer hskPrf _)
            have hsig : lookupAssoc signedH1 uOut = none := by
              rw [lookupAssoc_eq_none_iff]
              intro kv hkv heq
              rcases List.mem_cons.mp hkv with rfl | hr
              · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ heq
              · rcases hinv.signedKeys kv hr with hnot | ⟨_, _, _, _, _, _, hin'⟩ | ⟨v', hv', hout'⟩
                · exact hnot (heq ▸ isHmacKeyed_outer hskPrf _)
                · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ (hin'.symm.trans heq)
                · have hveq := hmacOuterInput_inj (hout'.symm.trans heq)
                  exact hmem (vec32_eq_of_toList_eq_hmac hveq ▸ hv')
            simp [totalLookup, detReal, hhon, hsig, htbl]
          unfold queryOracleSigned; dsimp only; rw [hOut_none, expect_bind]
          have hV : ∀ vOut : Vector UInt8 32,
              expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                  (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr ((uOut, vOut) :: signedH1)) (fun res =>
                match res.1 with
                | some (ctr, v) =>
                  let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
                  winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) res.2 tbl advQs
                | none =>
                  winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                    entries res.2 tbl advQs) ≤
              expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                  (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) (fun res =>
                (match res.1 with
                | some (ctr, v) =>
                  let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
                  idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                    (entry :: entries) res.2 tbl advQs
                | none =>
                  idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                    entries res.2 tbl advQs) + (BnextR + BnextI)) := fun vOut => by
            let signedH2 := (uOut, vOut) :: signedH1
            have hrel2 : SignedHmacRel skPrf signedH2 signedI :=
              signedHmacRel_cons_hmac (signedHmacRel_cons_hmac hinv.rel (isHmacKeyed_inner hskPrf _))
                (isHmacKeyed_outer hskPrf _)
            refine searchMsgCtr_coupled_hmac hskPrf maxCtr 0 signedH2 signedI hrel2 _ _
              fun optRes sH' sI' hrel' _ hmem' _ => ?_
            have hinv' : HmacHedgedInv skPrf (rand :: usedRands) (vIn :: usedIn) sH' sI' tbl :=
              ⟨hrel', hinv.noKeyTbl, fun kv hkv => by
                rcases hmem' kv hkv with h2 | hnot
                · rcases List.mem_cons.mp h2 with rfl | h1
                  · exact Or.inr (Or.inr ⟨vIn, List.mem_cons_self .., rfl⟩)
                  · rcases List.mem_cons.mp h1 with rfl | h0
                    · exact Or.inr (Or.inl ⟨rand, ctx, msg, List.mem_cons_self .., hrand_len, hctx, rfl⟩)
                    · rcases hinv.signedKeys kv h0 with hn | ⟨r', c', m', hr', hrl', hc', hu'⟩ | ⟨v', hv', hu'⟩
                      · exact Or.inl hn
                      · exact Or.inr (Or.inl ⟨r', c', m', List.mem_cons_of_mem _ hr', hrl', hc', hu'⟩)
                      · exact Or.inr (Or.inr ⟨v', List.mem_cons_of_mem _ hv', hu'⟩)
                · exact Or.inl hnot⟩
            cases optRes with
            | none =>
              dsimp only; rw [← add_assoc]
              exact hih none entries (rand :: usedRands) (vIn :: usedIn) sH' sI' hinv'
            | some cv =>
              rcases cv with ⟨ctr, v⟩
              dsimp only; rw [← add_assoc]
              let parts := signY p Y_pub Y_sec wctr (vOut.toList.take 16) ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, vOut.toList.take 16, ctr⟩, parts, v⟩
              exact hih (some parts) (entry :: entries) (rand :: usedRands) (vIn :: usedIn) sH' sI' hinv'
          let body (r : Bytes) : NNQ :=
            expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr signedI) (fun res =>
              (match res.1 with
              | some (ctr, v) =>
                let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k (some parts))
                  (entry :: entries) res.2 tbl advQs
              | none =>
                idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k none)
                  entries res.2 tbl advQs) + (BnextR + BnextI))
          calc expect unifDigestVec (fun vOut => expect (.pure (vOut, (uOut, vOut) :: signedH1)) _)
              = expect unifDigestVec (fun vOut =>
                  expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (vOut.toList.take 16) ctx msg
                      (detReal p seed skSeed Y_pub Y_sec wctr) tbl 0 maxCtr ((uOut, vOut) :: signedH1)) _) :=
                expect_congr unifDigestVec fun _ => expect_pure ..
            _ ≤ expect unifDigestVec (fun vOut => body (vOut.toList.take 16)) :=
                expect_le unifDigestVec hV
            _ = expect unifSecret body :=
                expect_unifDigestVec_take16 body
            _ = RHS + BnextR + BnextI := by
                rw [hRHS_eq]
                dsimp only [body]
                rw [expect_congr unifSecret (fun _ => by rw [expect_add, expect_const]),
                  expect_add, expect_const, ← add_assoc]
      calc expect unifDigestVec _
          ≤ expect unifDigestVec (fun vIn =>
              @ite NNQ (vIn ∈ usedIn) (Classical.propDecidable _) 1 0 + (RHS + BnextR + BnextI)) :=
            expect_le unifDigestVec hInStep
        _ = prob unifDigestVec (fun vIn => vIn ∈ usedIn) + (RHS + BnextR + BnextI) := by
            rw [expect_add, expect_const]; rfl
        _ ≤ BcolI + (RHS + BnextR + BnextI) :=
            add_le_add (prob_unifDigestVec_mem_le usedIn) (le_refl _)
        _ = RHS + BnextR + (BcolI + BnextI) := by
            rw [← add_assoc, add_comm BcolI (RHS + BnextR), add_assoc]
  calc expect unifSecret _
      ≤ expect unifSecret (fun rand =>
          @ite NNQ (rand ∈ usedRands) (Classical.propDecidable _) 1 0 + (RHS + BnextR + (BcolI + BnextI))) := by
        unfold unifSecret; simp only [expect_bind, expect_pure]
        exact expect_le _ fun N => hrandStep (be N.val 16) (be_length N.val 16)
    _ = prob unifSecret (fun rand => rand ∈ usedRands) + (RHS + BnextR + (BcolI + BnextI)) := by
        rw [expect_add, expect_const]; rfl
    _ ≤ ofFrac (2 * usedRands.length) (2 ^ 129) (Nat.two_pow_pos 129) + (RHS + BnextR + (BcolI + BnextI)) :=
        add_le_add (prob_unifSecret_mem_le usedRands) (le_refl _)
    _ = RHS + (ofFrac (2 * usedRands.length) (2 ^ 129) (Nat.two_pow_pos 129) + BnextR) + (BcolI + BnextI) := by
        have hre : ∀ a b c d : NNQ, a + (b + c + d) = b + (a + c) + d := fun a b c d => by
          simp only [add_assoc]
          rw [add_comm a (b + (c + d)), add_assoc b (c + d) a, add_comm (c + d) a, ← add_assoc a c d]
        exact hre ..
    _ = RHS +
          ofFrac (2 * (q + 1) * usedRands.length + (q + 1) * q) (2 ^ 129) (Nat.two_pow_pos 129) +
          ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) := by
        dsimp only [BnextR, BcolI, BnextI]
        rw [add_ofFrac_same, hmac_col_step_arith, add_ofFrac_same, hmac_col_step_arith]

/-- Core coupling for hedged HMAC-SHA-256 mode. -/
private theorem runAdvRealHmacHedged_coupled {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes} (maxCtr : Nat) :
    ∀ {Q q : Nat} (A : Adv Q q) (entries : List SignedEntry)
      (usedRands : List Bytes) (usedIn : List (Vector UInt8 32))
      (signedH signedI tbl : List (Bytes × Vector UInt8 32)) (advQs : List Bytes),
      HmacHedgedInv skPrf usedRands usedIn signedH signedI tbl →
      winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A entries signedH tbl advQs ≤
      idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr A entries signedI tbl advQs +
        ofFrac (2 * q * usedRands.length + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
        ofFrac (2 * q * usedIn.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)
  | _, _, .output ctx msg sig, entries, _, _, signedH, signedI, tbl, advQs, hinv => by
    unfold winProbHmacHedged idealProbHedged
    simp only [runAdvRealHmacHedged, runAdvRealHedged, prob_bind, expect_pure]
    rw [finishVerify_congr_hmac hseed hskPrf hinv.rel ctx msg sig]
    change prob (finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl) _ ≤
      prob (finishVerify p seed (pkRootY p Y_pub) (detReal p seed skSeed Y_pub Y_sec wctr signedI) ctx msg sig tbl) _ + _ + _
    exact le_trans (le_trans (prob_mono _ fun vr h => Or.inl ((Bool.and_eq_true ..).mp h)) (le_add_right _ _))
      (le_add_right _ _)
  | _, _, .hashQuery u k, entries, usedRands, usedIn, signedH, signedI, tbl, advQs, hinv => by
    by_cases hhmac : isHmacKeyed skPrf u
    · have hR1 : idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (.hashQuery u k)
          entries signedI tbl advQs = 1 := by
        unfold idealProbHedged
        have hadv1 : prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
            entries signedI tbl advQs) (fun st => u ∈ st.advQs) = 1 := by
          rw [runAdvRealHedged]
          split
          · exact runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u (k _) _ _ _ _
              (List.mem_cons_self ..)
          · rw [prob_bind, ← expect_const unifDigestVec 1]
            exact expect_congr unifDigestVec fun v =>
              runAdvRealHedged_advQs_mono p seed skSeed Y_pub Y_sec wctr maxCtr u (k v) _ _ _ _
                (List.mem_cons_self ..)
        have hge : prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
            entries signedI tbl advQs) (fun st => u ∈ st.advQs) ≤
            prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr (.hashQuery u k)
                entries signedI tbl advQs) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
            (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
              EvAdvHitsHmac skPrf o.1) := by
          rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hm : u ∈ st.advQs
          · rw [ite_eq_left hm]
            have h1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (st, vr))
              (fun o => (o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) ∨
                EvAdvHitsHmac skPrf o.1) = 1 := by
              rw [prob_bind_pure]; unfold prob
              exact (expect_congr _ fun _ => ite_eq_left (Or.inr ⟨u, hm, hhmac⟩)).trans (expect_const _ 1)
            unfold prob at h1; rw [h1]; exact le_refl 1
          · rw [ite_eq_right hm]; exact zero_le _
        rw [hadv1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      rw [hR1]; exact le_trans (le_trans (winProbHmacHedged_le_one ..) (le_add_right 1 _)) (le_add_right _ _)
    · have hlu_eq := totalLookup_detReal_congr (p := p) (seed := seed) (skSeed := skSeed)
        (Y_pub := Y_pub) (Y_sec := Y_sec) (wctr := wctr) (tbl := tbl) hinv.rel hhmac
      unfold winProbHmacHedged idealProbHedged
      rw [runAdvRealHmacHedged, runAdvRealHedged, hlu_eq]
      cases totalLookup (detReal p seed skSeed Y_pub Y_sec wctr signedI) tbl u with
      | some v =>
        exact runAdvRealHmacHedged_coupled hseed hskPrf maxCtr (k v) entries usedRands usedIn
          signedH signedI tbl (u :: advQs) hinv
      | none =>
        simp only [prob_bind, expect_bind]
        have hpt : ∀ v : Vector UInt8 32,
            winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
              entries signedH ((u, v) :: tbl) (u :: advQs) ≤
            idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
              entries signedI ((u, v) :: tbl) (u :: advQs) +
            ofFrac (2 * _ * usedRands.length + _ * (_ - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
            ofFrac (2 * _ * usedIn.length + _ * (_ - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun v =>
          runAdvRealHmacHedged_coupled hseed hskPrf maxCtr (k v) entries usedRands usedIn
            signedH signedI ((u, v) :: tbl) (u :: advQs)
            ⟨hinv.rel, fun kv hkv => by
                rcases List.mem_cons.mp hkv with rfl | hr
                · exact hhmac
                · exact hinv.noKeyTbl kv hr,
              hinv.signedKeys⟩
        calc expect unifDigestVec _
            ≤ expect unifDigestVec (fun v =>
                idealProbHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr (k v)
                  entries signedI ((u, v) :: tbl) (u :: advQs) +
                ofFrac (2 * _ * usedRands.length + _ * (_ - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
                ofFrac (2 * _ * usedIn.length + _ * (_ - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :=
              expect_le unifDigestVec fun v => hpt v
          _ = _ := by rw [expect_add, expect_add, expect_const, expect_const]; rfl
  | Q, q + 1, .signQuery ctx msg k, entries, usedRands, usedIn, signedH, signedI, tbl, advQs, hinv => by
    have hmonR : ofFrac (2 * q * usedRands.length + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) ≤
        ofFrac (2 * (q + 1) * usedRands.length + (q + 1) * q) (2 ^ 129) (Nat.two_pow_pos 129) :=
      ofFrac_le_ofFrac (Nat.two_pow_pos 129) (hmac_col_mono_arith q usedRands.length)
    have hmonI : ofFrac (2 * q * usedIn.length + q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) ≤
        ofFrac (2 * (q + 1) * usedIn.length + (q + 1) * q) (2 ^ 257) (Nat.two_pow_pos 257) :=
      ofFrac_le_ofFrac (Nat.two_pow_pos 257) (hmac_col_mono_arith q usedIn.length)
    rw [Nat.add_sub_cancel]
    by_cases hctx : ctx.length ≤ 255
    · exact hmacHedged_sign_step hseed hskPrf ctx msg hctx k entries usedRands usedIn
        signedH signedI tbl advQs hinv
        (fun res e' uR' uI' sH' sI' hinv' =>
          runAdvRealHmacHedged_coupled hseed hskPrf maxCtr (k res) e' uR' uI' sH' sI' tbl advQs hinv')
    · unfold winProbHmacHedged idealProbHedged
      rw [runAdvRealHmacHedged, runAdvRealHedged]; dsimp only
      rw [ite_eq_right hctx, ite_eq_right hctx]
      exact le_trans
        (runAdvRealHmacHedged_coupled hseed hskPrf maxCtr (k none) entries usedRands usedIn
          signedH signedI tbl advQs hinv)
        (add_le_add (add_le_add (le_refl _) hmonR) hmonI)

/-- Black-box reduction from the hedged HMAC-SHA-256 randomiser game to the ideal-`R` hedged game
`sufCmaGameRealHedgedWithRej`, with extra loss `Q / 2^128 + q·(q − 1) / 2^129 + q·(q − 1) / 2^257`. -/
theorem sufCmaGameRealHmacHedgedWithRej_le {p : Params} {seed : Bytes} (hseed : seed.length = 16)
    {Y_pub : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    (maxCtr Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameRealHmacHedgedWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) ≤
      prob (sufCmaGameRealHedgedWithRej p seed Y_pub wctr rejWots maxCtr Q q A) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  unfold sufCmaGameRealHmacHedgedWithRej sufCmaGameRealHedgedWithRej
  have hL_swap :
      prob (.bind unifSecret fun skPrf =>
        .bind unifSecret fun skSeed =>
        .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
        .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
      expect unifSecret fun skPrf =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] := by
    have h1 : prob (.bind unifSecret fun skPrf =>
        .bind unifSecret fun skSeed =>
        .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
        .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) =
      expect unifSecret fun skPrf =>
      expect unifSecret fun skSeed =>
      expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] := by
      simp only [prob_bind]; rfl
    rw [h1, expect_swap]
    exact expect_congr unifSecret fun skSeed => expect_swap ..
  rw [hL_swap]
  have hinner : ∀ skSeed Y_sec,
      expect unifSecret (fun skPrf =>
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) ≤
      prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
            (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) +
      ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun skSeed Y_sec => by
    let idealD := Dist.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (st, vr)
    have hpt : ∀ skPrf : Bytes, skPrf.length = 16 →
        winProbHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] [] ≤
        prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
        prob idealD (fun o => EvAdvHitsHmac skPrf o.1) +
        ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
        ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := fun skPrf hskPrf => by
      have hinv0 : HmacHedgedInv skPrf [] [] rejWots rejWots [] :=
        ⟨fun _ _ => rfl, by simp, fun kv hkv => Or.inl (by
          obtain ⟨⟨j, g, c, -, -, -, -, hu⟩, -⟩ := hrej.2 kv hkv
          rw [hu]; exact tweakInput_not_isHmacKeyed (boundSeedY_length Y_pub) hskPrf (.wotsDigest j g) _)⟩
      have hc := runAdvRealHmacHedged_coupled (p := p) (skSeed := skSeed) (Y_pub := Y_pub)
        (Y_sec := Y_sec) (wctr := wctr) hseed hskPrf maxCtr
        (A (seed ++ pkRootY p Y_pub)) [] [] [] rejWots rejWots [] [] hinv0
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hc
      exact le_trans hc (add_le_add (add_le_add (prob_or_le idealD _ _) (le_refl _)) (le_refl _))
    have hwin_eq : prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) =
        prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) := by
      simp only [idealD, prob_bind, prob_pure]
      refine expect_congr _ fun st => expect_congr _ fun vr => ?_
      by_cases h : vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = true
      · rw [ite_eq_left h, ite_eq_left (by simp [h.1, h.2])]
      · rw [ite_eq_right h, ite_eq_right (by rw [Bool.and_eq_true]; exact h)]
    have hkey_le : expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) ≤
        ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) := by
      have hsw : expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) =
          expect idealD (fun o => prob unifSecret (fun skPrf => EvAdvHitsHmac skPrf o.1)) := by
        unfold prob; exact expect_swap unifSecret idealD _
      rw [hsw]
      have hlen1 : prob idealD (fun o => o.1.advQs.length ≤ Q) = 1 := by
        have h1 := runAdvRealHedged_advQs_len_le p seed skSeed Y_pub Y_sec wctr maxCtr
          (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []
        simp only [List.length_nil, Nat.zero_add] at h1
        have hge : prob (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
              (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) (fun st => st.advQs.length ≤ Q) ≤
            prob idealD (fun o => o.1.advQs.length ≤ Q) := by
          unfold idealD; rw [prob_bind]; unfold prob
          refine expect_le _ fun st => ?_
          by_cases hq : st.advQs.length ≤ Q
          · rw [ite_eq_left hq]
            have hfin1 : prob (.bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl)
                fun vr => .pure (st, vr)) (fun o => o.1.advQs.length ≤ Q) = 1 := by
              rw [prob_bind_pure]; unfold prob
              exact (expect_congr _ fun _ => ite_eq_left hq).trans (expect_const _ 1)
            unfold prob at hfin1; rw [hfin1]; exact le_refl 1
          · rw [ite_eq_right hq]; exact zero_le _
        rw [h1] at hge
        exact nnq_le_antisymm (prob_le_one _ _) hge
      refine expect_le_of_prob_one hlen1 (fun _ => prob_le_one _ _) fun o ho => ?_
      have hub := prob_exists_list_le unifSecret o.1.advQs (fun u skPrf => isHmacKeyed skPrf u)
        (ofFrac 1 (2 ^ 128) (Nat.two_pow_pos 128)) (fun u _ => prob_unifSecret_isHmacKeyed_le u)
      refine le_trans hub ?_
      rw [ofNat_mul_ofFrac_one]
      exact ofFrac_le_ofFrac (Nat.two_pow_pos 128) ho
    calc expect unifSecret _
        ≤ expect unifSecret (fun skPrf =>
            prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
            prob idealD (fun o => EvAdvHitsHmac skPrf o.1) +
            ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
            ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) := by
          unfold unifSecret; simp only [expect_bind, expect_pure]
          exact expect_le _ fun N => hpt (be N.val 16) (be_length N.val 16)
      _ = prob idealD (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = true) +
            expect unifSecret (fun skPrf => prob idealD (fun o => EvAdvHitsHmac skPrf o.1)) +
            ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
            ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
          simp only [expect_add, expect_const]
      _ ≤ _ := by
          rw [hwin_eq]
          exact add_le_add (add_le_add (add_le_add (le_refl _) hkey_le) (le_refl _)) (le_refl _)
  calc expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec => _)
      ≤ expect unifSecret (fun skSeed => expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
          prob (.bind (runAdvRealHedged p seed skSeed Y_pub Y_sec wctr maxCtr
                (A (seed ++ pkRootY p Y_pub)) [] rejWots [] []) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (vr.ok && isFreshForgery st.entries st.ctx st.msg st.sig)) (· = true) +
          ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) +
          ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
          ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257)) :=
        expect_le unifSecret fun skSeed => expect_le (sampleMap (secDomainAdrs p)) fun Y_sec => hinner skSeed Y_sec
    _ = _ := by simp only [expect_add, expect_const, prob_bind]

/-- **General uniform-oracle SUF-CMA bound with SPEC hedged HMAC-SHA-256 randomiser**
(fresh `rand ← unifSecret` per signing query, both HMAC hash calls routed through the random oracle,
`SK.prf` uniform). -/
theorem rom_suf_cma_security_uniform_pub_hmac_hedged {p : Params} (hv : p.Valid)
    {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (Q q : Nat) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHmacHedged p seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * Q + q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z := by
  let B := ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * Q + q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) +
      ofNat (Q + 1) * epsBin q p.h p.a p.k p.z
  unfold sufCmaGameUniformPubHmacHedged
  rw [prob_bind]
  refine expect_le_of_prob_one (prob_samplePubWithWotsCtr_valid hv hmaxW)
    (fun _ => prob_le_one _ _) fun opt hopt => ?_
  cases opt with
  | none =>
    rw [prob_pure, ite_eq_right (by decide)]; exact zero_le B
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    have h1 := sufCmaGameRealHmacHedgedWithRej_le hseed hopt.2 maxMsgCtr Q q A
    have h2 := rom_suf_cma_security_real_hedged_with_rej hv hseed hopt.1 hopt.2 hmaxM Q q A
    refine le_trans h1 (le_trans (add_le_add (add_le_add (add_le_add h2 (le_refl _)) (le_refl _)) (le_refl _)) ?_)
    have hcomb1 : ofFrac (2 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) +
        ofFrac Q (2 ^ 128) (Nat.two_pow_pos 128) =
        ofFrac (3 * Q + 2 * p.hashCalls) (2 ^ 128) (Nat.two_pow_pos 128) := by
      rw [add_ofFrac_same]; congr 1; omega
    have hcomb2 : ofFrac (2 * q * Q + q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) +
        ofFrac (q * (q - 1)) (2 ^ 129) (Nat.two_pow_pos 129) =
        ofFrac (q * Q + q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) := by
      rw [add_ofFrac_same, ofFrac_128_eq_129_hmac]
      have hnum : 2 * q * Q + q * (q - 1) + q * (q - 1) = 2 * (q * Q + q * (q - 1)) := by
        have h1 : 2 * q * Q = 2 * (q * Q) := Nat.mul_assoc 2 q Q
        have h2 : q * (q - 1) + q * (q - 1) = 2 * (q * (q - 1)) := by omega
        rw [Nat.mul_add, ← h1, ← h2]; omega
      rw [hnum]
    have hrearr : ∀ a b c d e f : NNQ, a + b + c + d + e + f = (a + d) + (b + e) + f + c :=
      fun a b c d e f => by
        simp only [add_assoc]
        congr 1
        rw [add_comm c (d + (e + f)), add_assoc d (e + f) c,
          ← add_assoc b d ((e + f) + c), add_comm b d, add_assoc d b ((e + f) + c),
          add_assoc e f c]
    rw [hrearr, hcomb1, hcomb2]; exact le_refl _

/-- **`B_SLH_DSA_128` hedged HMAC-SHA-256 randomiser bound** (`q ≤ 2^34`, `maxWotsCtr, maxMsgCtr ≤ 2^32`):
`Pr[win] ≤ (13·Q + 3441) / 2^130 + q·Q / 2^128 + q·(q − 1) / 2^128 + q·(q − 1) / 2^257`. -/
theorem B_SLH_DSA_128_suf_cma_uniform_pub_hmac_hedged_tight {seed : Bytes} (hseed : seed.length = 16)
    {maxWotsCtr maxMsgCtr Q q : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (hmaxM : maxMsgCtr ≤ 2 ^ 32)
    (hq : q ≤ 2 ^ 34) (A : Bytes → Adv Q q) :
    prob (sufCmaGameUniformPubHmacHedged B_SLH_DSA_128 seed maxWotsCtr maxMsgCtr Q q A) (· = true) ≤
      ofFrac (13 * Q + 3441) (2 ^ 130) (Nat.two_pow_pos 130) +
      ofFrac (q * Q) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 257) (Nat.two_pow_pos 257) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  refine le_trans (rom_suf_cma_security_uniform_pub_hmac_hedged hv hseed hmaxW hmaxM Q q A) ?_
  have hcap := B_SLH_DSA_128_fors_cap hq
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_left _ hcap)) ?_
  have hc : B_SLH_DSA_128.hashCalls = 430 := by decide
  rw [hc]
  have hleft : ofFrac (3 * Q + 2 * 430) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (12 * Q + 3440) (2 ^ 130) (Nat.two_pow_pos 130) := by
    rw [ofFrac_scale_pow2_hmac (k := 2) (b := 130) (by decide)]
    have hnum : 2 ^ 2 * (3 * Q + 2 * 430) = 12 * Q + 3440 := by omega
    rw [hnum]
  have hmul : ofNat (Q + 1) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) =
      ofFrac (Q + 1) (2 ^ 130) (Nat.two_pow_pos 130) := by
    change ofFrac (Q + 1) 1 (by decide) * ofFrac 1 (2 ^ 130) (Nat.two_pow_pos 130) = _
    rw [mul_ofFrac, NNQ.eq_iff]; simp
  have hsplit : ofFrac (q * Q + q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) =
      ofFrac (q * Q) (2 ^ 128) (Nat.two_pow_pos 128) +
      ofFrac (q * (q - 1)) (2 ^ 128) (Nat.two_pow_pos 128) :=
    add_ofFrac_same.symm
  rw [hleft, hmul, hsplit]
  have hrearr : ∀ a b c d e : NNQ, a + (b + c) + d + e = (a + e) + b + c + d := fun a b c d e => by
    simp only [add_assoc]
    congr 1
    rw [add_comm d e, ← add_assoc c e d, add_comm c e, add_assoc e c d,
      ← add_assoc b e (c + d), add_comm b e, add_assoc e b (c + d)]
  rw [hrearr, add_ofFrac_same]
  have hnum : 12 * Q + 3440 + (Q + 1) = 13 * Q + 3441 := by omega
  rw [hnum]; exact le_refl _

/-! ## Section 6: Exact 1-query equivalence and non-vacuity for both HMAC modes -/

/-- Full-outcome version of `sufCmaGameUniformPubHmacDet`. -/
def sufCmaGameUniformPubHmacDetFull (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    Dist (Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome)) :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure none
    | some (Y_pub, wctr, rejWots) =>
      let pk := seed ++ pkRootY p Y_pub
      .bind unifSecret fun skPrf =>
      .bind unifSecret fun skSeed =>
      .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
      .bind (runAdvRealHmacFixed p seed skSeed skPrf seed Y_pub Y_sec wctr maxMsgCtr (A pk) [] rejWots [] []) fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (some (Y_pub, wctr, skPrf, skSeed, Y_sec, st, vr))

/-- Full-outcome version of `sufCmaGameUniformPubHmacHedged`. -/
def sufCmaGameUniformPubHmacHedgedFull (p : Params) (seed : Bytes) (maxWotsCtr maxMsgCtr Q q : Nat)
    (A : Bytes → Adv Q q) :
    Dist (Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) ×
      Bytes × Bytes × (Adrs → Vector UInt8 32) × CtrGameState × VerifyOutcome)) :=
  .bind (samplePubWithWotsCtr p maxWotsCtr) fun
    | none => .pure none
    | some (Y_pub, wctr, rejWots) =>
      let pk := seed ++ pkRootY p Y_pub
      .bind unifSecret fun skPrf =>
      .bind unifSecret fun skSeed =>
      .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
      .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxMsgCtr (A pk) [] rejWots [] []) fun st =>
      .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
      .pure (some (Y_pub, wctr, skPrf, skSeed, Y_sec, st, vr))

private theorem replayAdv_hmacFixed_eq_ideal {p : Params} {seed skSeed skPrf randFixed : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    (maxCtr : Nat) {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (.bind (runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
          (replayAdv ctx msg) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (st, vr))
      (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false) =
    prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
          (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (st, vr))
      (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false) := by
  let uIn := hmacInnerInput skPrf (randomiserMsg randFixed 0 ctx msg)
  have hnotRej : ∀ kv ∈ rejWots, ¬ isHmacKeyed skPrf kv.1 := fun kv hkv => by
    obtain ⟨⟨j, g, c, -, -, -, -, hu⟩, -⟩ := hrej.2 kv hkv
    rw [hu]; exact tweakInput_not_isHmacKeyed (boundSeedY_length Y_pub) hskPrf (.wotsDigest j g) _
  have hIn_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr rejWots) [] uIn = none := by
    have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uIn = none :=
      lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_inner hskPrf (randomiserMsg randFixed 0 ctx msg))
    have hsig : lookupAssoc rejWots uIn = none :=
      lookupAssoc_eq_none_iff.mpr fun kv hkv heq => hnotRej kv hkv (heq ▸ isHmacKeyed_inner hskPrf _)
    unfold totalLookup detReal; rw [hhon, hsig]; rfl
  unfold replayAdv
  rw [runAdvRealHmacFixed, runAdvRealMsgCtr]
  dsimp only
  rw [ite_eq_left hctx, ite_eq_left hctx, show lookupCache [] ctx msg = none from rfl]
  dsimp only
  rw [prob_bind, expect_bind, expect_evalHmacRandomiser_fresh hIn_none, prob_bind, expect_bind]
  have hstep : ∀ vIn : Vector UInt8 32,
      expect (queryOracleSigned (detReal p seed skSeed Y_pub Y_sec wctr) ((uIn, vIn) :: rejWots) []
          (hmacOuterInput skPrf vIn.toList)) (fun resOut =>
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (resOut.1.toList.take 16) ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr resOut.2) fun res =>
          prob (.bind (match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr (resOut.1.toList.take 16) ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, resOut.1.toList.take 16, ctr⟩, parts, v⟩
              runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
                (.output ctx msg parts.bytes : Adv 0 0) [entry] res.2 [] []
            | none =>
              runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
                (.output [] [] [] : Adv 0 0) [] res.2 [] []) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (st, vr))
            (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) =
      expect unifSecret (fun r =>
        expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
            (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr rejWots) fun res =>
          prob (.bind (match res.1 with
            | some (ctr, v) =>
              let parts := signY p Y_pub Y_sec wctr r ctr v.toList
              let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
              runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
                (.output ctx msg parts.bytes : Adv 0 0) [entry] [(ctx, msg, some parts)] res.2 [] []
            | none =>
              runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
                (.output [] [] [] : Adv 0 0) [] [(ctx, msg, none)] res.2 [] []) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (st, vr))
            (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) := fun vIn => by
    let uOut := hmacOuterInput skPrf vIn.toList
    have hOut_none : totalLookup (detReal p seed skSeed Y_pub Y_sec wctr ((uIn, vIn) :: rejWots)) [] uOut = none := by
      have hhon : lookupHonest p seed skSeed Y_pub Y_sec wctr uOut = none :=
        lookupHonest_not_hmac hseed hskPrf (isHmacKeyed_outer hskPrf vIn.toList)
      have hsig : lookupAssoc ((uIn, vIn) :: rejWots) uOut = none := by
        rw [lookupAssoc_eq_none_iff]
        intro kv hkv heq
        rcases List.mem_cons.mp hkv with rfl | hr
        · exact hmacInnerInput_ne_hmacOuterInput hskPrf hskPrf _ _ heq
        · exact hnotRej kv hr (heq ▸ isHmacKeyed_outer hskPrf _)
      unfold totalLookup detReal; rw [hhon, hsig]; rfl
    unfold queryOracleSigned; dsimp only; rw [hOut_none, expect_bind]
    let idealBody (r : Bytes) : NNQ :=
      expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
          (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr rejWots) (fun res =>
        prob (.bind (match res.1 with
          | some (ctr, v) =>
            let parts := signY p Y_pub Y_sec wctr r ctr v.toList
            let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
            runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
              (.output ctx msg parts.bytes : Adv 0 0) [entry] [(ctx, msg, some parts)] res.2 [] []
          | none =>
            runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
              (.output [] [] [] : Adv 0 0) [] [(ctx, msg, none)] res.2 [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (st, vr))
          (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false))
    have hEqV : ∀ vOut : Vector UInt8 32,
        expect (.pure (vOut, (uOut, vOut) :: (uIn, vIn) :: rejWots)) (fun resOut =>
          expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) (resOut.1.toList.take 16) ctx msg
              (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr resOut.2) fun res =>
            prob (.bind (match res.1 with
              | some (ctr, v) =>
                let parts := signY p Y_pub Y_sec wctr (resOut.1.toList.take 16) ctr v.toList
                let entry : SignedEntry := ⟨⟨ctx, msg, resOut.1.toList.take 16, ctr⟩, parts, v⟩
                runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
                  (.output ctx msg parts.bytes : Adv 0 0) [entry] res.2 [] []
              | none =>
                runAdvRealHmacFixed p seed skSeed skPrf randFixed Y_pub Y_sec wctr maxCtr
                  (.output [] [] [] : Adv 0 0) [] res.2 [] []) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
              (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) =
        idealBody (vOut.toList.take 16) := fun vOut => by
      rw [expect_pure]; dsimp only [idealBody]
      have hrel : SignedHmacRel skPrf ((uOut, vOut) :: (uIn, vIn) :: rejWots) rejWots :=
        signedHmacRel_cons_hmac (signedHmacRel_cons_hmac (fun _ _ => rfl) (isHmacKeyed_inner hskPrf _))
          (isHmacKeyed_outer hskPrf _)
      have hsym : SignedHmacRel skPrf rejWots ((uOut, vOut) :: (uIn, vIn) :: rejWots) :=
        fun u hn => (hrel u hn).symm
      refine nnq_le_antisymm ?_ ?_
      · refine searchMsgCtr_coupled_hmac hskPrf maxCtr 0 _ rejWots hrel _ _ fun optRes sH' sI' hrel' _ _ _ => ?_
        cases optRes <;> simp only [runAdvRealHmacFixed, runAdvRealMsgCtr, prob_bind, expect_pure,
          finishVerify_congr_hmac hseed hskPrf hrel'] <;> exact le_refl _
      · refine searchMsgCtr_coupled_hmac hskPrf maxCtr 0 rejWots _ hsym _ _ fun optRes sI' sH' hrel' _ _ _ => ?_
        cases optRes <;> simp only [runAdvRealHmacFixed, runAdvRealMsgCtr, prob_bind, expect_pure,
          finishVerify_congr_hmac hseed hskPrf hrel'] <;> exact le_refl _
    rw [expect_congr unifDigestVec hEqV, expect_unifDigestVec_take16 idealBody]
  calc expect unifDigestVec _
      = expect unifDigestVec (fun _ =>
          expect unifSecret (fun r =>
            expect (searchMsgCtr p (boundSeedY Y_pub) (pkRootY p Y_pub) r ctx msg
                (detReal p seed skSeed Y_pub Y_sec wctr) [] 0 maxCtr rejWots) fun res =>
              prob (.bind (match res.1 with
                | some (ctr, v) =>
                  let parts := signY p Y_pub Y_sec wctr r ctr v.toList
                  let entry : SignedEntry := ⟨⟨ctx, msg, r, ctr⟩, parts, v⟩
                  runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
                    (.output ctx msg parts.bytes : Adv 0 0) [entry] [(ctx, msg, some parts)] res.2 [] []
                | none =>
                  runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
                    (.output [] [] [] : Adv 0 0) [] [(ctx, msg, none)] res.2 [] []) fun st =>
                .bind (finishVerify p seed (pkRootY p Y_pub)
                  (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                .pure (st, vr))
                (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false))) :=
        expect_congr unifDigestVec fun vIn => by
          dsimp only
          refine (expect_congr _ fun resOut => ?_).trans (hstep vIn)
          rw [expect_bind]
          exact expect_congr _ fun res => (prob_bind ..).symm
    _ = _ := by
        rw [expect_const]
        exact expect_congr unifSecret fun r => by
          symm; rw [expect_bind]
          exact expect_congr _ fun res => (prob_bind ..).symm

private theorem replayAdv_hmacHedged_eq_ideal {p : Params} {seed skSeed skPrf : Bytes}
    (hseed : seed.length = 16) (hskPrf : skPrf.length = 16)
    {Y_pub Y_sec : Adrs → Vector UInt8 32} {wctr : Nat → Nat → Bytes → Bytes}
    {rejWots : List (Bytes × Vector UInt8 32)} (hrej : ValidRejWots p Y_pub wctr rejWots)
    (maxCtr : Nat) {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (.bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
          (replayAdv ctx msg) [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (st, vr))
      (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false) =
    prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxCtr
          (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
        .bind (finishVerify p seed (pkRootY p Y_pub)
          (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
        .pure (st, vr))
      (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false) := by
  have hstepR :
      prob (.bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxCtr
            (replayAdv ctx msg) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (st, vr))
        (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false) =
      expect unifSecret (fun rand =>
        prob (.bind (runAdvRealHmacFixed p seed skSeed skPrf rand Y_pub Y_sec wctr maxCtr
              (replayAdv ctx msg) [] rejWots [] []) fun st =>
            .bind (finishVerify p seed (pkRootY p Y_pub)
              (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
            .pure (st, vr))
          (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) := by
    unfold replayAdv
    rw [runAdvRealHmacHedged]; dsimp only; rw [ite_eq_left hctx, prob_bind, expect_bind]
    refine expect_congr unifSecret fun rand => ?_
    rw [runAdvRealHmacFixed]; dsimp only; rw [ite_eq_left hctx, prob_bind, expect_bind]
    refine expect_congr _ fun rRes => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr _ fun res => ?_
    cases res.1 <;> simp only [runAdvRealHmacHedged, runAdvRealHmacFixed]
  rw [hstepR]
  exact (expect_congr unifSecret fun rand =>
    replayAdv_hmacFixed_eq_ideal (skSeed := skSeed) (Y_sec := Y_sec) (randFixed := rand)
      hseed hskPrf hrej maxCtr hctx).trans (expect_const unifSecret _)

private theorem expect_samplePub_eq_of_valid {p : Params} (hv : p.Valid) {maxWotsCtr : Nat}
    (hmaxW : maxWotsCtr ≤ 2 ^ 32)
    {f g : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → NNQ}
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (heq : ∀ opt, (match opt with
      | none => True
      | some (Y_pub, wctr, rejWots) => ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots) →
      f opt = g opt) :
    expect (samplePubWithWotsCtr p maxWotsCtr) f = expect (samplePubWithWotsCtr p maxWotsCtr) g := by
  let P : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → Prop :=
    fun | none => True | some (Y_pub, wctr, rejWots) => ValidPubTable p Y_pub wctr ∧ ValidRejWots p Y_pub wctr rejWots
  have hval : prob (samplePubWithWotsCtr p maxWotsCtr) P = 1 := prob_samplePubWithWotsCtr_valid hv hmaxW
  have hle : ∀ (u v : Option ((Adrs → Vector UInt8 32) × (Nat → Nat → Bytes → Bytes) × List (Bytes × Vector UInt8 32)) → NNQ),
      (∀ x, u x ≤ 1) →
      (∀ opt, P opt → u opt = v opt) →
      expect (samplePubWithWotsCtr p maxWotsCtr) u ≤ expect (samplePubWithWotsCtr p maxWotsCtr) v := by
    intro u v hu huv
    have hn0 : prob (samplePubWithWotsCtr p maxWotsCtr) (fun x => ¬ P x) = 0 := prob_not_eq_zero hval
    have h1 : expect (samplePubWithWotsCtr p maxWotsCtr) u ≤
        expect (samplePubWithWotsCtr p maxWotsCtr) (fun x => v x +
          @ite NNQ (¬ P x) (Classical.propDecidable _) 1 0) :=
      expect_le _ fun x => by
        by_cases hx : P x
        · rw [huv x hx, ite_eq_right (fun hn => hn hx), add_zero]; exact le_refl _
        · rw [ite_eq_left hx]
          have := add_le_add (zero_le (v x)) (hu x); rwa [zero_add] at this
    rw [expect_add] at h1
    change expect _ u ≤ expect _ v + prob (samplePubWithWotsCtr p maxWotsCtr) (fun x => ¬ P x) at h1
    rwa [hn0, add_zero] at h1
  exact nnq_le_antisymm (hle f g hf heq) (hle g f hg fun x hx => (heq x hx).symm)

/-- Exact 1-query replay equivalence between deterministic HMAC-SHA-256 mode and
`sufCmaGameUniformPubFull` for any valid parameter set `p`. -/
theorem replayAdv_hmacDet_verifies_eq {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (maxMsgCtr : Nat)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (sufCmaGameUniformPubHmacDetFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) =
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) := by
  unfold sufCmaGameUniformPubHmacDetFull sufCmaGameUniformPubFull
  rw [prob_bind, prob_bind]
  refine expect_samplePub_eq_of_valid hv hmaxW (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) fun opt hopt => ?_
  cases opt with
  | none =>
    rw [prob_pure, prob_pure, ite_eq_right (fun h => h)]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    dsimp only
    unfold sufCmaGameRealMsgCtrWithRejFull
    rw [prob_bind, prob_bind]
    dsimp only
    rw [expect_bind]
    have hpt : ∀ skPrf : Bytes, skPrf.length = 16 →
        prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealHmacFixed p seed skSeed skPrf seed Y_pub Y_sec wctr maxMsgCtr
            (replayAdv ctx msg) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (some (Y_pub, wctr, skPrf, skSeed, Y_sec, st, vr)))
          (fun | none => False | some (_, _, _, _, _, st, vr) => vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) =
        expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
              (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
              (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) := by
      intro skPrf hskPrf
      rw [prob_bind]
      refine expect_congr unifSecret fun skSeed => ?_
      rw [prob_bind]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      have h := replayAdv_hmacFixed_eq_ideal (skSeed := skSeed) (Y_sec := Y_sec) (randFixed := seed)
        hseed hskPrf hopt.2 maxMsgCtr (msg := msg) hctx
      rw [← h, prob_bind, prob_bind]
      refine expect_congr _ fun st => ?_
      rw [prob_bind, prob_bind]
      refine expect_congr _ fun vr => ?_
      rw [prob_pure, prob_pure]
    have hL : expect unifSecret (fun skPrf =>
        prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealHmacFixed p seed skSeed skPrf seed Y_pub Y_sec wctr maxMsgCtr
            (replayAdv ctx msg) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (some (Y_pub, wctr, skPrf, skSeed, Y_sec, st, vr)))
          (fun | none => False | some (_, _, _, _, _, st, vr) => vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false)) =
        expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
              (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
              (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) := by
      calc expect unifSecret _
          = expect unifSecret (fun _ =>
              expect unifSecret (fun skSeed =>
                expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
                  prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
                    (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
                    .bind (finishVerify p seed (pkRootY p Y_pub)
                      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (st, vr))
                    (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false))) := by
            unfold unifSecret; simp only [expect_bind, expect_pure]
            exact expect_congr _ fun N => hpt (be N.val 16) (be_length N.val 16)
        _ = _ := expect_const unifSecret _
    rw [hL]
    refine expect_congr unifSecret fun skSeed => ?_
    rw [expect_bind]
    refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    rw [expect_bind, prob_bind]
    refine expect_congr _ fun st => ?_
    rw [expect_bind, prob_bind]
    refine expect_congr _ fun vr => ?_
    rw [expect_pure, prob_pure, prob_pure]

/-- Exact 1-query replay equivalence between hedged HMAC-SHA-256 mode and
`sufCmaGameUniformPubFull` for any valid parameter set `p`. -/
theorem replayAdv_hmacHedged_verifies_eq {p : Params} (hv : p.Valid) {seed : Bytes}
    (hseed : seed.length = 16) {maxWotsCtr : Nat} (hmaxW : maxWotsCtr ≤ 2 ^ 32) (maxMsgCtr : Nat)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    prob (sufCmaGameUniformPubHmacHedgedFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) =
    prob (sufCmaGameUniformPubFull p seed maxWotsCtr maxMsgCtr 0 1 (fun _ => replayAdv ctx msg))
      (fun
        | none => False
        | some (_, _, _, _, st, vr) =>
          vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) := by
  unfold sufCmaGameUniformPubHmacHedgedFull sufCmaGameUniformPubFull
  rw [prob_bind, prob_bind]
  refine expect_samplePub_eq_of_valid hv hmaxW (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) fun opt hopt => ?_
  cases opt with
  | none =>
    rw [prob_pure, prob_pure, ite_eq_right (fun h => h)]
  | some triple =>
    rcases triple with ⟨Y_pub, wctr, rejWots⟩
    dsimp only
    unfold sufCmaGameRealMsgCtrWithRejFull
    rw [prob_bind, prob_bind]
    dsimp only
    rw [expect_bind]
    have hpt : ∀ skPrf : Bytes, skPrf.length = 16 →
        prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxMsgCtr
            (replayAdv ctx msg) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (some (Y_pub, wctr, skPrf, skSeed, Y_sec, st, vr)))
          (fun | none => False | some (_, _, _, _, _, st, vr) => vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) =
        expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
              (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
              (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) := by
      intro skPrf hskPrf
      rw [prob_bind]
      refine expect_congr unifSecret fun skSeed => ?_
      rw [prob_bind]
      refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
      have h := replayAdv_hmacHedged_eq_ideal (skSeed := skSeed) (Y_sec := Y_sec)
        hseed hskPrf hopt.2 maxMsgCtr (msg := msg) hctx
      rw [← h, prob_bind, prob_bind]
      refine expect_congr _ fun st => ?_
      rw [prob_bind, prob_bind]
      refine expect_congr _ fun vr => ?_
      rw [prob_pure, prob_pure]
    have hL : expect unifSecret (fun skPrf =>
        prob (.bind unifSecret fun skSeed =>
          .bind (sampleMap (secDomainAdrs p)) fun Y_sec =>
          .bind (runAdvRealHmacHedged p seed skSeed skPrf Y_pub Y_sec wctr maxMsgCtr
            (replayAdv ctx msg) [] rejWots [] []) fun st =>
          .bind (finishVerify p seed (pkRootY p Y_pub)
            (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
          .pure (some (Y_pub, wctr, skPrf, skSeed, Y_sec, st, vr)))
          (fun | none => False | some (_, _, _, _, _, st, vr) => vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false)) =
        expect unifSecret (fun skSeed =>
          expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
            prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
              (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
              .bind (finishVerify p seed (pkRootY p Y_pub)
                (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
              .pure (st, vr))
              (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false)) := by
      calc expect unifSecret _
          = expect unifSecret (fun _ =>
              expect unifSecret (fun skSeed =>
                expect (sampleMap (secDomainAdrs p)) fun Y_sec =>
                  prob (.bind (runAdvRealMsgCtr p seed skSeed Y_pub Y_sec wctr maxMsgCtr
                    (replayAdv ctx msg) [] [] rejWots [] []) fun st =>
                    .bind (finishVerify p seed (pkRootY p Y_pub)
                      (detReal p seed skSeed Y_pub Y_sec wctr st.signed) st.ctx st.msg st.sig st.tbl) fun vr =>
                    .pure (st, vr))
                    (fun o => o.2.ok = true ∧ isFreshForgery o.1.entries o.1.ctx o.1.msg o.1.sig = false))) := by
            unfold unifSecret; simp only [expect_bind, expect_pure]
            exact expect_congr _ fun N => hpt (be N.val 16) (be_length N.val 16)
        _ = _ := expect_const unifSecret _
    rw [hL]
    refine expect_congr unifSecret fun skSeed => ?_
    rw [expect_bind]
    refine expect_congr (sampleMap (secDomainAdrs p)) fun Y_sec => ?_
    rw [expect_bind, prob_bind]
    refine expect_congr _ fun st => ?_
    rw [expect_bind, prob_bind]
    refine expect_congr _ fun vr => ?_
    rw [expect_pure, prob_pure, prob_pure]

/-- Overwhelming replay acceptance (non-vacuity) in `sufCmaGameUniformPubHmacDetFull` for
`B_SLH_DSA_128` at `maxWotsCtr = maxMsgCtr = 2^32` (`Pr[replay verifies] ≥ 1 − 1 / 2^8191`). -/
theorem B_SLH_DSA_128_hmacDet_replay_verifies_ge {seed : Bytes} (hseed : seed.length = 16)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHmacDetFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  rw [replayAdv_hmacDet_verifies_eq hv hseed (Nat.le_refl (2 ^ 32)) (2 ^ 32) hctx]
  exact B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge hseed hctx

/-- Overwhelming replay acceptance (non-vacuity) in `sufCmaGameUniformPubHmacHedgedFull` for
`B_SLH_DSA_128` at `maxWotsCtr = maxMsgCtr = 2^32` (`Pr[replay verifies] ≥ 1 − 1 / 2^8191`). -/
theorem B_SLH_DSA_128_hmacHedged_replay_verifies_ge {seed : Bytes} (hseed : seed.length = 16)
    {ctx msg : Bytes} (hctx : ctx.length ≤ 255) :
    (1 : NNQ) ≤
      prob (sufCmaGameUniformPubHmacHedgedFull B_SLH_DSA_128 seed (2 ^ 32) (2 ^ 32) 0 1 (fun _ => replayAdv ctx msg))
        (fun
          | none => False
          | some (_, _, _, _, _, st, vr) =>
            vr.ok = true ∧ isFreshForgery st.entries st.ctx st.msg st.sig = false) +
      ofFrac 1 (2 ^ 8191) (Nat.two_pow_pos 8191) := by
  have hv : B_SLH_DSA_128.Valid := (Params.valid_iff B_SLH_DSA_128).mp (by decide)
  rw [replayAdv_hmacHedged_verifies_eq hv hseed (Nat.le_refl (2 ^ 32)) (2 ^ 32) hctx]
  exact B_SLH_DSA_128_replayAdv_uniformPub_verifies_ge hseed hctx

end Security
end BSlhDsa128
