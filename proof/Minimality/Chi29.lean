module

public import Minimality.Type29Leaves
public import Minimality.GenQuad

@[expose] public section

/-!
# Type 29: the 4-point volumes (chirotope) in normal-form coordinates

`chi(ijkl) = Split.det3 (x j - x i) (x k - x i) (x l - x i)` for the 35 four-subsets `i < j < k < l` of the seven
vertices of a type-29 normal form.  For each subset:
* `chi_ijkl_eq`: `chi = N.D * P`, `P` a polynomial in the eight parameters (`N.D = det3 E1 E2 E3`);
* `chi_ijkl_sign`: `0 < N.D * chi` (or `< 0`), i.e. the sign of `P`, from the `NF29` fields.
Extra named hypotheses (cell facts, not NF29 fields), only where the census needs them:
`hb0 : 0 < b0` (0134, 0136), `ha2 : a2 < 0` (1235), `hq : h0 * del2 < h2 * del0` (0245, 0246).
Two entries vary on the dominant cell and have identities only (`chi_1236_eq`, `chi_0256_eq`); `chi_1456 = 0`.
`chi_pos_of_D_pos`, `chi_neg_of_D_pos`: with `0 < N.D` the sign statements are those of `chi` itself.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality

namespace Minimality.NF29

variable {x : Fin 7 → ℝ³}

theorem split_det3_eq (a b c : ℝ³) : Split.det3 a b c = det3 a b c := by
  simp only [Split.det3, det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

macro "chi_eq_tac " N:term:max : tactic =>
  `(tactic| (rw [split_det3_eq]; nf29_simp $N; simp only [det3c, NF29.D]; ring))

end Minimality.NF29
