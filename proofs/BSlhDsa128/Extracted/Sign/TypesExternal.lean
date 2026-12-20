import Aeneas

/-! # External types for the extracted signer (`sign/src`)

Models the two external wrapper types referenced by the Aeneas-translated subset of `sign/src`:

- `getrandom.error.Error`: error value returned when the operating-system random source fails
  (`getrandom 0.2.17`, a `NonZeroU32` code wrapper).
- `zeroize.Zeroizing Z`: transparent functional wrapper around `Z`. Memory erasure on drop is
  outside Aeneas's pure functional semantics and remains trusted. -/

open Aeneas Aeneas.Std

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace b_slh_dsa_128_sign

/-- Model of `getrandom::Error`. -/
structure getrandom.error.Error where
  code : Std.U32

/-- Functional model of `zeroize::Zeroizing<Z>` (memory erasure on drop is trusted). -/
structure zeroize.Zeroizing (Z : Type _) where
  val : Z

end b_slh_dsa_128_sign
