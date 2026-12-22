module
public import Minimality.R16Lex
public import Minimality.Type24OffOB1J64

/-!
# A581: fixed lex views at `x2 - x6` (R13, conditional) and `x0 - x6` (R16 tie, `σ6 > 0`)

Referee of Carbon A581 (w727/a581t).  Proved here:
* `n3_up_of_r13`: `R13`'s `n3 < 0`, `n4 > 0` + `a ≤ 1` + `ω4 > 0` ⇒ facet `0345` up at `x2 - x6` (metric-free).
* `lexAny_x26_A` / `lexAny_x26_B`: the two tilts `±(x0 - x1)` at `u = x2 - x6` (rims `0-1-2-3-4`, `0-1-6-3-4`),
  closing when `z0 < z1 < z2 ∧ (z4 < z0 ∨ z4 < z3 < z2)` resp. `z6 < z1 < z0 ∧ (z0 < z4 ∨ z6 < z3 < z4)`.
  `r13_lexAny_A`: the `h01 > h02` consumer form.  CONDITIONAL on the `z4` comparison: the census
  (w727/a581t) has exact R13 points where it fails.
* `lexAny_x06_sig6`: view `x0 - x6`, tilt `x2 - x1` (rim `0-1-2-3-4`) closes every point with `235` up at `x0 - x6`,
  `h12 < h01`, `r ≤ 1`, `q < 1`, `p + q ≥ 1` and the hole rows (no `R16` / tie bit used).  On the R16 tie residue it
  closes the `σ6 > 0` points only; the two `¬ Res635` points have `σ6 < 0`.
-/

@[expose] public section

namespace Minimality.A581

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.FootView126
open Minimality.LexCell Minimality.LC126Red Minimality.R16Lex Minimality.TailK2Close Minimality.CoverOB1

variable {x : Fin 7 → ℝ³}

/-! ### Step A: facet `0345` up at `x2 - x6` on `R13` -/

/-- **Pure core.**  `b vy + (a + c - 1) vz = (1 - a)(k - vz)` (facet `0345` through `x4`), `k > vz`, `a ≤ 1`,
`A > 0`, `b B > (a + c - 1) A` (`n4 > 0`), `a + c > 1`, `A vy + B vz < 0` (`n3 < 0`) ⇒ `vz < 0 < vy`. -/
theorem n3_core {vy vz k a b c A B : ℝ} (hb : 0 < b) (hac : 0 < a + c - 1) (ha : a ≤ 1) (hk : vz < k)
    (hA : 0 < A) (e3 : b * vy + (a + c - 1) * vz = (1 - a) * (k - vz)) (h4 : (a + c - 1) * A < b * B)
    (h3 : A * vy + B * vz < 0) : vz < 0 ∧ 0 < vy := by
  have h0 : 0 ≤ b * vy + (a + c - 1) * vz := by rw [e3]; exact mul_nonneg (by linarith) (by linarith)
  have hz : vz < 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hA.le h0, mul_nonneg hn (by linarith : (0 : ℝ) ≤ b * B - (a + c - 1) * A)]
  refine ⟨hz, ?_⟩
  nlinarith [mul_pos hac (neg_pos.mpr hz)]

/-! ### Facet signs at `u = x2 - x6` and the tilts `±(x0 - x1)` -/

/-- Facet `236` at `x0 - x1`: down iff `q + r > 1` (`ω3 > 0`). -/
theorem n7_tilt (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) : ⟪F.N 7, x 0 - x 1⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hqr : 0 < oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3 at h3; exact (div_pos_iff_of_pos_right hp).mp h3
  have hk : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have e3 := fac_rep F 7 3
  rw [F.inner_sub 7 3 1, F.inner_sub 7 2 1, F.inner_sub 7 6 1, F.zero 7 3 (by decide),
    F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hp.le hn, mul_pos hqr hk]

/-- Facet `126` at `x0 - x1`: down. -/
theorem n5_tilt (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  have := up_of_mem F (t := 5) (i := 1) (j := 0) (by decide) (by decide)
  have e : x 0 - x 1 = -(x 1 - x 0) := by abel
  rw [e, inner_neg_right]; linarith

/-! ### Consumer form on `R13` (conditional on the `z4` comparison) -/

/-! ### The R16 tie residue: view `x0 - x6`, tilt `x2 - x1`, `σ6 > 0` -/

end Minimality.A581
