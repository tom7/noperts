module

public import Minimality.X1ExtremeNoRim

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.Link0NoPeak

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.X1ExtremeNoRim

/-- Core algebra for [THEOREM-OB1-LINK0-NO-PEAK-1] (Carbon A455):
under `0 < ⟪w, w⟫` (for `w = b • e1 + c • e2`), `g01 ≤ 0`, `g02 ≤ 0`, `a ≤ 0`, `0 < b`, `0 < c`,
we cannot have both `⟪e1, a • e0 + w⟫ ≤ 0` and `⟪e2, a • e0 + w⟫ ≤ 0`. -/
theorem link0_nopeak_core {e0 e1 e2 : ℝ³} {a b c : ℝ}
    (hw : e1 ≠ 0 → 0 < ⟪b • e1 + c • e2, b • e1 + c • e2⟫) (he1 : e1 ≠ 0)
    (h01 : ⟪e0, e1⟫ ≤ 0) (h02 : ⟪e0, e2⟫ ≤ 0)
    (ha : a ≤ 0) (hb : 0 < b) (hc : 0 < c) :
    0 < ⟪e1, a • e0 + b • e1 + c • e2⟫ ∨ 0 < ⟪e2, a • e0 + b • e1 + c • e2⟫ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hww := hw he1
  have e_comb : b * ⟪e1, a • e0 + b • e1 + c • e2⟫ + c * ⟪e2, a • e0 + b • e1 + c • e2⟫ =
      a * (b * ⟪e0, e1⟫ + c * ⟪e0, e2⟫) + ⟪b • e1 + c • e2, b • e1 + c • e2⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e1 e0, real_inner_comm e2 e0, real_inner_comm e2 e1]
    ring
  have hnonneg : 0 ≤ a * (b * ⟪e0, e1⟫ + c * ⟪e0, e2⟫) :=
    mul_nonneg_of_nonpos_of_nonpos ha (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.le h01)
      (mul_nonpos_of_nonneg_of_nonpos hc.le h02))
  have hle : b * ⟪e1, a • e0 + b • e1 + c • e2⟫ + c * ⟪e2, a • e0 + b • e1 + c • e2⟫ ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.le h1) (mul_nonpos_of_nonneg_of_nonpos hc.le h2)
  linarith

/-- [THEOREM-OB1-LINK0-NO-PEAK-1] (Carbon A455):
at any view `v : ℝ³` with facets `0` (`012`) and `1` (`016`) facing down (`< 0`) and facet `5` (`126`)
weakly up (`0 ≤ ⟪F.N 5, v⟫`), under the two OB1 entries `⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0` and
`⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0` (neither `⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0` nor strictness on `F.N 5` is needed),
`x 1` is strictly below `x 2` or `x 6`: `⟪x 1, v⟫ < ⟪x 2, v⟫ ∨ ⟪x 1, v⟫ < ⟪x 6, v⟫`. -/
theorem link0_nopeak_view {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : ℝ³)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h0 : ⟪F.N 0, v⟫ < 0)
    (h1 : ⟪F.N 1, v⟫ < 0)
    (h5 : 0 ≤ ⟪F.N 5, v⟫) :
    ⟪x 1, v⟫ < ⟪x 2, v⟫ ∨ ⟪x 1, v⟫ < ⟪x 6, v⟫ := by
  obtain ⟨a, b, c, hv, hN5, hN1, hN0⟩ := x1_basis_decomp F v
  have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have n12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have n06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  have ha : a ≤ 0 := by
    by_contra hgt; push Not at hgt
    have : a * ⟪F.N 5, x 0 - x 1⟫ < 0 := mul_neg_of_pos_of_neg hgt n50
    linarith
  have hb : 0 < b := by
    by_contra hle; push Not at hle
    have : 0 ≤ b * ⟪F.N 1, x 2 - x 1⟫ := mul_nonneg_of_nonpos_of_nonpos hle n12.le
    linarith
  have hc : 0 < c := by
    by_contra hle; push Not at hle
    have : 0 ≤ c * ⟪F.N 0, x 6 - x 1⟫ := mul_nonneg_of_nonpos_of_nonpos hle n06.le
    linarith
  have hw_ne : b • (x 2 - x 1) + c • (x 6 - x 1) ≠ 0 := by
    intro hw0
    have h1w : ⟪F.N 1, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = 0 := by rw [hw0, inner_zero_right]
    have n16 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero]
    simp only [inner_add_right, real_inner_smul_right, n16, mul_zero, add_zero] at h1w
    have hb0 : b = 0 := (mul_eq_zero.1 h1w).resolve_right n12.ne
    linarith
  have hww : 0 < ⟪b • (x 2 - x 1) + c • (x 6 - x 1), b • (x 2 - x 1) + c • (x 6 - x 1)⟫ :=
    real_inner_self_pos.2 hw_ne
  have he1 : x 2 - x 1 ≠ 0 := fun h => by rw [h, inner_zero_right] at n12; exact n12.false
  have key := link0_nopeak_core (fun _ => hww) he1 h01 h02 ha hb hc
  rw [← hv] at key
  rcases key with k | k
  · left; rw [inner_sub_left] at k; linarith
  · right; rw [inner_sub_left] at k; linarith


end Minimality.Link0NoPeak
