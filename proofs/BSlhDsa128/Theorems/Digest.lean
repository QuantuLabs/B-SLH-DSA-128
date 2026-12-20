import BSlhDsa128.Theorems.Adrs

/-! # Digest inputs

The hash inputs are parsed unambiguously. Inputs of two roles differ in their type byte. The WOTS+C digest
input `PK.seed′ ∥ ADRS(5) ∥ P_j ∥ counter` determines its key, the signed value and the counter, whatever the
length of the signed value (the counter is the last 4 bytes). The message digest input
`PK.seed′ ∥ ADRS(6) ∥ R ∥ PK.root ∥ 0x00 ∥ len(ctx) ∥ ctx ∥ M ∥ ctr` determines every field: the length byte
fixes where `ctx` ends and the counter is the last 4 bytes. -/

namespace BSlhDsa128

/-- A hash input determines its seed (of a given length), its encoded address and its payload. -/
theorem tweakInput_inj' {seed seed' payload payload' : Bytes} {a b : Adrs} (hs : seed.length = seed'.length)
    (h : tweakInput seed a payload = tweakInput seed' b payload') :
    seed = seed' ∧ a.encode = b.encode ∧ payload = payload' := by
  unfold tweakInput at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h hs
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by rw [Adrs.encode_length, Adrs.encode_length])
  exact ⟨h1, h3, h4⟩

/-- Hash inputs of two different roles differ (their type bytes differ), for seeds of one length. -/
theorem tweakInput_ne_of_type_ne {seed seed' payload payload' : Bytes} {a b : Adrs} (hs : seed.length = seed'.length)
    (ht : a.type ≠ b.type) : tweakInput seed a payload ≠ tweakInput seed' b payload' :=
  fun h => Adrs.encode_ne_of_type_ne ht (tweakInput_inj' hs h).2.1

/-- No tweak input of types 0–8 (any address other than `.params`) can equal the parameter-binding
seed-derivation input `PK.seed ∥ ADRS(9) ∥ ENC`, for any parameters and any seeds of equal length. -/
theorem tweakInput_ne_bindInput {p : Params} {seed seed0 payload : Bytes} {a : Adrs}
    (hs : seed.length = seed0.length) (ha : a ≠ .params) :
    tweakInput seed a payload ≠ bindInput p seed0 :=
  tweakInput_ne_of_type_ne hs (fun h => ha ((Adrs.type_eq_nine_iff a).mp h))

/-- The seed-derivation input determines `PK.seed` (of a given length) and `ENC`. -/
theorem bindInput_inj {p1 p2 : Params} {seed1 seed2 : Bytes} (hs : seed1.length = seed2.length)
    (h : bindInput p1 seed1 = bindInput p2 seed2) : seed1 = seed2 ∧ p1.enc = p2.enc := by
  obtain ⟨h1, -, h2⟩ := tweakInput_inj' hs h
  exact ⟨h1, h2⟩

/-- The WOTS+C digest input determines the key (for valid parameters and keys in the domain), the signed
value `P_j` and the 4-byte counter. -/
theorem wotsDigestInput_inj {p : Params} (hv : p.valid = true) {seed : Bytes} {j g j' g' : Nat}
    {P P' c c' : Bytes} (hd : (Adrs.wotsDigest j g).InDomain p) (hd' : (Adrs.wotsDigest j' g').InDomain p)
    (hc : c.length = 4) (hc' : c'.length = 4)
    (h : wotsDigestInput seed j g P c = wotsDigestInput seed j' g' P' c') :
    j = j' ∧ g = g' ∧ P = P' ∧ c = c' := by
  obtain ⟨-, ha, hpl⟩ := tweakInput_inj' rfl h
  have e := Adrs.encode_injective_on_domain hv hd hd' ha
  simp only [Adrs.wotsDigest.injEq] at e
  obtain ⟨hP, hC⟩ := List.append_inj' hpl (hc.trans hc'.symm)
  exact ⟨e.1, e.2, hP, hC⟩

private theorem ofNat_inj {x y : Nat} (hx : x < 256) (hy : y < 256) (h : UInt8.ofNat x = UInt8.ofNat y) :
    x = y := by
  have := congrArg UInt8.toNat h
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at this
  omega

/-- The message digest input determines `PK.seed′`, `R`, `PK.root`, the context, the message and the counter,
for 16-byte `PK.seed′`, `R` and `PK.root`, contexts of at most 255 bytes and 4-byte counters. -/
theorem msgInput_inj {seed root r ctx msg ctr seed' root' r' ctx' msg' ctr' : Bytes}
    (hs : seed.length = 16) (hs' : seed'.length = 16) (hroot : root.length = 16) (hroot' : root'.length = 16)
    (hr : r.length = 16) (hr' : r'.length = 16) (hx : ctx.length ≤ 255) (hx' : ctx'.length ≤ 255)
    (hc : ctr.length = 4) (hc' : ctr'.length = 4)
    (h : msgInput seed root r ctx msg ctr = msgInput seed' root' r' ctx' msg' ctr') :
    seed = seed' ∧ root = root' ∧ r = r' ∧ ctx = ctx' ∧ msg = msg' ∧ ctr = ctr' := by
  unfold msgInput at h
  obtain ⟨hseed, -, hpl⟩ := tweakInput_inj' (hs.trans hs'.symm) h
  obtain ⟨hpl, hctr⟩ := List.append_inj' hpl (hc.trans hc'.symm)
  simp only [List.append_assoc] at hpl
  obtain ⟨hr1, hpl⟩ := List.append_inj hpl (hr.trans hr'.symm)
  obtain ⟨hroot1, hpl⟩ := List.append_inj hpl (hroot.trans hroot'.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hpl
  obtain ⟨hlen, hpl⟩ := hpl
  have hl : ctx.length = ctx'.length := ofNat_inj (by omega) (by omega) hlen
  obtain ⟨hctx, hmsg⟩ := List.append_inj hpl hl
  exact ⟨hseed, hroot1, hr1, hctx, hmsg, hctr⟩

end BSlhDsa128
