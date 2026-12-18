import Fv.Spec.Params

/-! # Named parameter sets

`FV_128_4K` and `FV_128_8K` of SPEC "Draft parameter sets", and the candidate sets of `verify/src/sets.rs`. -/

namespace Fv.Sets

def FV_128_4K : Params := { heights := [15, 15], bx := 1, k := 6, a := 19, bf := 1, z := 16, lgw := 4, l := 32, T := 128 }
def FV_128_8K : Params := { heights := [16, 16], bx := 2, k := 6, a := 18, bf := 2, z := 18, lgw := 2, l := 64, T := 56 }
def Q28_B : Params := { heights := [16, 17], bx := 1, k := 5, a := 20, bf := 1, z := 24, lgw := 3, l := 43, T := 76 }
def Q28_C : Params := { heights := [15, 16], bx := 1, k := 5, a := 21, bf := 1, z := 22, lgw := 3, l := 43, T := 84 }
def Q24_A : Params := { heights := [14, 16], bx := 1, k := 6, a := 17, bf := 1, z := 22, lgw := 3, l := 43, T := 76 }
def Q24_B : Params := { heights := [21], bx := 1, k := 7, a := 19, bf := 1, z := 20, lgw := 2, l := 64, T := 51 }
def Q24_C : Params := { heights := [21], bx := 1, k := 6, a := 21, bf := 1, z := 24, lgw := 2, l := 64, T := 51 }

end Fv.Sets
