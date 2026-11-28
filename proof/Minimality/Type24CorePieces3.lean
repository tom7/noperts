module

public import Minimality.Type24CorePieces2

/-!
# Type24CorePieces3: Complete `P1-Z` depth-order analysis on `cellA2` (Task GM)

On `P1-Z` (`0 < omega4 x`, `t0_nB x < t0_nC x`, `G_ac < G_ab`, `G_bc ≤ 0`), at `E1 = x 6 - x 2`
the three facet forms of `wall_cellA2_t7_32_62` are strictly positive (`1, 3, 4`), and the fixed
depths satisfy `z_0 < z_1 = 0 < z_6` (so `6 → 1 → 0` is strictly decreasing).

* **GM1 (6 unimodal `RobUni` classes `R1..R6`, `not_wallE_A2t7_of_P1Z_full`):**
  For the 5-rim `cellA2.r = ![0, 5, 3, 6, 1]`, `(z_0, z_5, z_3, z_6, z_1)` has a strict `rForm`
  certificate at `E1` if and only if `(z_0, z_5, z_3, z_6)` lies in one of **6** strict order classes:
  - `R1` (`i0 = 0, L = 3`, min `0`, max `6`): `z_0 < z_5 ∧ z_5 < z_3 ∧ z_3 < z_6` (from GL).
  - `R2` (`i0 = 0, L = 2`, min `0`, max `3`): `z_0 < z_5 ∧ z_5 < z_3 ∧ z_6 < z_3`.
  - `R3` (`i0 = 0, L = 1`, min `0`, max `5`): `z_0 < z_5 ∧ z_3 < z_5 ∧ z_6 < z_3`.
  - `R4` (`i0 = 1, L = 2`, min `5`, max `6`): `z_5 < z_0 ∧ z_5 < z_3 ∧ z_3 < z_6`.
  - `R5` (`i0 = 2, L = 1`, min `3`, max `6`): `z_5 < z_0 ∧ z_3 < z_5 ∧ z_3 < z_6`.
  - `R6` (`i0 = 1, L = 1`, min `5`, max `3`): `z_5 < z_0 ∧ z_6 < z_3` (the 3-step tail
    `3 → 6 → 1 → 0 → 5` is strictly decreasing, so `i0 = 1, L = 1` is unimodal!).
  We prove one lemma per class (`not_wallE_A2t7_of_P1Z_R1` .. `R6`), and combine them into
  `not_wallE_A2t7_of_P1Z_full` and `not_coreWallE_of_P1Z_full` under the unified condition
  `P1Z_Unimodal x := z_5 ≠ z_0 ∧ z_5 ≠ z_3 ∧ z_3 ≠ z_6 ∧ ¬(z_0 < z_5 ∧ z_3 < z_5 ∧ z_3 < z_6)`
  (i.e. adjacent-edge-distinct and avoiding only the single 2-valley crown `CrownC1`).

* **GM2 (Unique strict non-unimodal residue class `CrownC1`):**
  The **only** strict order class at `E1 = x 6 - x 2` that fails `rForm` for every `(i0, L)` is
  `CrownC1`: `z_0 < z_5 ∧ z_3 < z_5 ∧ z_3 < z_6` (2-valley crown `0 < 5 > 3 < 6 > 1 > 0`).
  We prove `not_rForm_at_E1_of_crownC1` cleanly via the telescoping sum (`L ≥ 5`) and `decide`
  (`L < 5`), and give explicit rational `example`s in `ℝ³` for `CrownC1` and `R6` inside
  `P1-Z ∩ OB1`, plus satisfiability of all 6 unimodal classes `R1..R6`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-- Unified edge-distinct, crown-free condition on `(z_0, z_5, z_3, z_6)` at `E1 = x 6 - x 2`
for `cellA2` (`[0, 5, 3, 6, 1]`): excludes only adjacent ties and the single crown `CrownC1`. -/
def P1Z_Unimodal (x : Fin 7 → ℝ³) : Prop :=
  let E1 := x 6 - x 2
  let z0 := ⟪x 0 - x 1, E1⟫
  let z5 := ⟪x 5 - x 1, E1⟫
  let z3 := ⟪x 3 - x 1, E1⟫
  let z6 := ⟪x 6 - x 1, E1⟫
  z5 ≠ z0 ∧ z5 ≠ z3 ∧ z3 ≠ z6 ∧ ¬ (z0 < z5 ∧ z3 < z5 ∧ z3 < z6)

/-! ## Shared `P1-Z` facet-germ helper for `wall_cellA2_t7_32_62` at `E1 = x 6 - x 2` -/

private lemma germ_fac_A2t7_at_E1 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x) :
    GermAtE1 (wall_cellA2_t7_32_62 F).fac (wall_cellA2_t7_32_62 F).E0
      (wall_cellA2_t7_32_62 F).E1 := by
  have T := type24OfFac F
  set E1 := x 6 - x 2
  have h1 : 0 < ⟪F.N 1, E1⟫ := by
    rw [← F.hN 1 (x 6) (x 2), F.zero 1 6 (by decide)]
    have hf2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    linarith
  have h3 : 0 < ⟪F.N 3, E1⟫ := by
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hmul : t0_Delta_bc x * ⟪F.N 3, E1⟫ = (t0_nC x - t0_nB x) * (-F.f 3 (x 1)) := by
      rw [← F.hN 3 (x 6) (x 2)]
      unfold t0_Delta_bc t0_nB t0_nC
      linear_combination (oblX6 x 4 + oblX2 x 4) * e5 - (oblX6 x 5 + oblX2 x 5) * e4
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hpos : 0 < t0_Delta_bc x * ⟪F.N 3, E1⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hDbc.le
  have h4 : 0 < ⟪F.N 4, E1⟫ := by
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have heq4 := T.eq4
    have hmul : oblX2 x 4 * ⟪F.N 4, E1⟫ = (oblX2 x 4 * (1 + omega4 x)) * (-F.f 4 (x 1)) := by
      rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
      linear_combination e4 - F.f 4 (x 1) * heq4
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have h1w : 0 < 1 + omega4 x := by linarith
    have hpos : 0 < oblX2 x 4 * ⟪F.N 4, E1⟫ := by
      rw [hmul]; exact mul_pos (mul_pos hb4 h1w) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos hb4.le
  intro i; fin_cases i
  · exact Or.inl h1
  · exact Or.inl h3
  · exact Or.inl h4

private lemma z0_neg_at_E1 (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫) :
    ⟪x 0 - x 1, x 6 - x 2⟫ < 0 := by
  rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]
  linarith

private lemma z6_pos_at_E1 (F : S0xFac 9 s0x_S24 x) (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) :
    0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
  rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq]
  have hne : x 6 - x 1 ≠ 0 := by
    intro h
    have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
      rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
    exact det3_e026_ne F hdet
  have hsq : 0 < ‖x 6 - x 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1)]

/-! ## GM1: The six `RobUni` order classes `R1..R6` on `A2.t7_32_62` -/

/-- **Class R1 (`i0 = 0, L = 3`):** `z_0 < z_5 < z_3 < z_6` at `E1 = x 6 - x 2`. -/
theorem not_wallE_A2t7_of_P1Z_R1 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz05 : ⟪x 0 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫)
    (hz53 : ⟪x 5 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫)
    (hz36 : ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 6 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F :=
  not_wallE_A2t7_of_P1Z F hω4 hnBC hacab hbc hz05 hz53 hz36

/-- **Class R2 (`i0 = 0, L = 2`):** `z_0 < z_5 < z_3` and `z_6 < z_3` at `E1 = x 6 - x 2`. -/
theorem not_wallE_A2t7_of_P1Z_R2 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz05 : ⟪x 0 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫)
    (hz53 : ⟪x 5 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫)
    (hz63 : ⟪x 6 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_at_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_at_E1 F hbc
  refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _
    (germ_fac_A2t7_at_E1 F hω4 hnBC) (Or.inl ⟨0, 2, fun j => ?_⟩)
  fin_cases j <;> dsimp only <;>
    (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · left; change 0 < ⟪x 5 - x 0, E1⟫
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 3 - x 5, E1⟫
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 3 - x 6, E1⟫
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
  · left; change 0 < ⟪x 1 - x 0, E1⟫
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **Class R3 (`i0 = 0, L = 1`):** `z_3 < z_5` and `z_6 < z_3` at `E1 = x 6 - x 2`
(together with `z_0 < 0 < z_6`, `z_0 < z_5` is automatic). -/
theorem not_wallE_A2t7_of_P1Z_R3 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz35 : ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫)
    (hz63 : ⟪x 6 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_at_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_at_E1 F hbc
  refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _
    (germ_fac_A2t7_at_E1 F hω4 hnBC) (Or.inl ⟨0, 1, fun j => ?_⟩)
  fin_cases j <;> dsimp only <;>
    (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · left; change 0 < ⟪x 5 - x 0, E1⟫
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 5 - x 3, E1⟫
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 3 - x 6, E1⟫
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
  · left; change 0 < ⟪x 1 - x 0, E1⟫
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **Class R4 (`i0 = 1, L = 2`):** `z_5 < z_0`, `z_5 < z_3`, and `z_3 < z_6` at `E1 = x 6 - x 2`. -/
theorem not_wallE_A2t7_of_P1Z_R4 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz50 : ⟪x 5 - x 1, x 6 - x 2⟫ < ⟪x 0 - x 1, x 6 - x 2⟫)
    (hz53 : ⟪x 5 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫)
    (hz36 : ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 6 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_at_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_at_E1 F hbc
  refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _
    (germ_fac_A2t7_at_E1 F hω4 hnBC) (Or.inl ⟨1, 2, fun j => ?_⟩)
  fin_cases j <;> dsimp only <;>
    (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · left; change 0 < ⟪x 0 - x 5, E1⟫
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 3 - x 5, E1⟫
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 3, E1⟫
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
  · left; change 0 < ⟪x 1 - x 0, E1⟫
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **Class R5 (`i0 = 2, L = 1`):** `z_5 < z_0` and `z_3 < z_5` at `E1 = x 6 - x 2`
(together with `z_0 < 0 < z_6`, `z_3 < z_6` is automatic). -/
theorem not_wallE_A2t7_of_P1Z_R5 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz50 : ⟪x 5 - x 1, x 6 - x 2⟫ < ⟪x 0 - x 1, x 6 - x 2⟫)
    (hz35 : ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_at_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_at_E1 F hbc
  refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _
    (germ_fac_A2t7_at_E1 F hω4 hnBC) (Or.inl ⟨2, 1, fun j => ?_⟩)
  fin_cases j <;> dsimp only <;>
    (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · left; change 0 < ⟪x 0 - x 5, E1⟫
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 5 - x 3, E1⟫
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 3, E1⟫
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
  · left; change 0 < ⟪x 1 - x 0, E1⟫
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **Class R6 (`i0 = 1, L = 1`):** `z_5 < z_0` and `z_6 < z_3` at `E1 = x 6 - x 2`
(together with `z_0 < 0 < z_6`, `3 → 6 → 1 → 0 → 5` is strictly decreasing). -/
theorem not_wallE_A2t7_of_P1Z_R6 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz50 : ⟪x 5 - x 1, x 6 - x 2⟫ < ⟪x 0 - x 1, x 6 - x 2⟫)
    (hz63 : ⟪x 6 - x 1, x 6 - x 2⟫ < ⟪x 3 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_at_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_at_E1 F hbc
  refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _
    (germ_fac_A2t7_at_E1 F hω4 hnBC) (Or.inl ⟨1, 1, fun j => ?_⟩)
  fin_cases j <;> dsimp only <;>
    (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · left; change 0 < ⟪x 0 - x 5, E1⟫
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 3 - x 5, E1⟫
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 3 - x 6, E1⟫
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
  · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
  · left; change 0 < ⟪x 1 - x 0, E1⟫
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **Unified `P1-Z` theorem (`R1 ∨ R2 ∨ R3 ∨ R4 ∨ R5 ∨ R6`):** on `0 < omega4 x`,
`t0_nB x < t0_nC x`, `G_ac < G_ab`, `G_bc ≤ 0`, and `P1Z_Unimodal x`,
`WallE_cellA2_t7_32_62 x F` fails. -/
theorem not_wallE_A2t7_of_P1Z_full (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (huni : P1Z_Unimodal x) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  obtain ⟨hne50, hne53, hne36, hnoC1⟩ := huni
  rcases lt_or_gt_of_ne hne50 with h50 | h05
  · rcases lt_or_gt_of_ne hne36 with h36 | h63
    · rcases lt_or_gt_of_ne hne53 with h53 | h35
      · exact not_wallE_A2t7_of_P1Z_R4 F hω4 hnBC hacab hbc h50 h53 h36
      · exact not_wallE_A2t7_of_P1Z_R5 F hω4 hnBC hacab hbc h50 h35
    · exact not_wallE_A2t7_of_P1Z_R6 F hω4 hnBC hacab hbc h50 h63
  · rcases lt_or_gt_of_ne hne53 with h53 | h35
    · rcases lt_or_gt_of_ne hne36 with h36 | h63
      · exact not_wallE_A2t7_of_P1Z_R1 F hω4 hnBC hacab hbc h05 h53 h36
      · exact not_wallE_A2t7_of_P1Z_R2 F hω4 hnBC hacab hbc h05 h53 h63
    · rcases lt_or_gt_of_ne hne36 with h36 | h63
      · exact absurd ⟨h05, h35, h36⟩ hnoC1
      · exact not_wallE_A2t7_of_P1Z_R3 F hω4 hnBC hacab hbc h35 h63

/-- Corollary: `P1-Z` with `P1Z_Unimodal x` rules out `CoreWallE x F`. -/
theorem not_coreWallE_of_P1Z_full (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (huni : P1Z_Unimodal x) :
    ¬ CoreWallE x F :=
  fun hCore => not_wallE_A2t7_of_P1Z_full F hω4 hnBC hacab hbc huni hCore.1.1

/-! ## GM2: The unique strict non-unimodal residue class (`CrownC1`) -/

/-- No `(i0, L)` gives all 5 `rForm` values positive at `E1 = x 6 - x 2` in Crown C1
(`z0 < z5 ∧ z3 < z5 ∧ z3 < z6`, with `z0 < 0 < z6`). -/
theorem not_rForm_at_E1_of_crownC1 (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (F : S0xFac 9 s0x_S24 x) (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hz05 : ⟪x 0 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫)
    (hz35 : ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫)
    (hz36 : ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 6 - x 1, x 6 - x 2⟫) :
    ∀ (i0 : ZMod 5) (L : ℕ),
      ¬ (∀ j : ZMod 5, 0 < ⟪rForm (fun i => x (cellA2.r i)) i0 L j, x 6 - x 2⟫) := by
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_at_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_at_E1 F hbc
  intro i0 L hpos
  rcases le_or_gt 5 L with hL | hL
  · -- For L ≥ 5, all 5 `rForm` values take the forward orientation and sum to 0.
    have fwd : ∀ j : ZMod cellA2.k, 0 < ⟪x (cellA2.r (j + 1)) - x (cellA2.r j), E1⟫ := by
      intro j
      have hj := hpos j
      simp only [rForm] at hj
      split_ifs at hj with hc
      · exact hj
      · exact absurd (lt_of_lt_of_le (ZMod.val_lt _) hL) hc
    have f0 := fwd 0; have f1 := fwd 1; have f2 := fwd 2; have f3 := fwd 3; have f4 := fwd 4
    simp only [inner_sub_left] at f0 f1 f2 f3 f4
    rw [show (0 : ZMod cellA2.k) + 1 = 1 from rfl] at f0
    rw [show (1 : ZMod cellA2.k) + 1 = 2 from rfl] at f1
    rw [show (2 : ZMod cellA2.k) + 1 = 3 from rfl] at f2
    rw [show (3 : ZMod cellA2.k) + 1 = 4 from rfl] at f3
    rw [show (4 : ZMod cellA2.k) + 1 = 0 from rfl] at f4
    linarith [f0, f1, f2, f3, f4]
  · -- For L < 5, signs force 0 ∈ <L, 1 ∉ <L, 2 ∈ <L, 3 ∉ <L, impossible on ZMod 5.
    have hlt0 : ((0 : ZMod 5) - i0).val < L := by
      by_contra h
      have hj := hpos 0
      simp only [rForm] at hj
      split_ifs at hj with hc
      · exact h hc
      · change 0 < ⟪x 0 - x 5, E1⟫ at hj
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left] at hj
        linarith
    have hge1 : L ≤ ((1 : ZMod 5) - i0).val := by
      by_contra h
      have hc : ((1 : ZMod 5) - i0).val < L := Nat.lt_of_not_le h
      have hj := hpos 1
      simp only [rForm] at hj
      split_ifs at hj with hc'
      · change 0 < ⟪x 3 - x 5, E1⟫ at hj
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left] at hj
        linarith
      · exact hc' hc
    have hlt2 : ((2 : ZMod 5) - i0).val < L := by
      by_contra h
      have hj := hpos 2
      simp only [rForm] at hj
      split_ifs at hj with hc
      · exact h hc
      · change 0 < ⟪x 3 - x 6, E1⟫ at hj
        rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left] at hj
        linarith
    have hge3 : L ≤ ((3 : ZMod 5) - i0).val := by
      by_contra h
      have hc : ((3 : ZMod 5) - i0).val < L := Nat.lt_of_not_le h
      have hj := hpos 3
      simp only [rForm] at hj
      split_ifs at hj with hc'
      · change 0 < ⟪x 1 - x 6, E1⟫ at hj
        rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left] at hj
        linarith
      · exact hc' hc
    have hcomb : ((0 : ZMod 5) - i0).val < ((1 : ZMod 5) - i0).val ∧
        ((0 : ZMod 5) - i0).val < ((3 : ZMod 5) - i0).val ∧
        ((2 : ZMod 5) - i0).val < ((3 : ZMod 5) - i0).val ∧
        ((2 : ZMod 5) - i0).val < ((1 : ZMod 5) - i0).val :=
      ⟨lt_of_lt_of_le hlt0 hge1, lt_of_lt_of_le hlt0 hge3,
       lt_of_lt_of_le hlt2 hge3, lt_of_lt_of_le hlt2 hge1⟩
    have hbad : ∀ k : ZMod 5, ¬ (((0 : ZMod 5) - k).val < ((1 : ZMod 5) - k).val ∧
        ((0 : ZMod 5) - k).val < ((3 : ZMod 5) - k).val ∧
        ((2 : ZMod 5) - k).val < ((3 : ZMod 5) - k).val ∧
        ((2 : ZMod 5) - k).val < ((1 : ZMod 5) - k).val) := by decide
    exact hbad i0 hcomb

/-! ## Explicit rational witnesses for `CrownC1`, `R6`, and `R1..R6` -/

/-- Rational witness for Crown C1 (`z_0 < z_5 ∧ z_3 < z_5 ∧ z_3 < z_6`) inside `P1-Z ∩ OB1`. -/
example : ∃ (e0 e2 e6 : Fin 3 → ℝ) (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ),
    let nB := (1 - a5) * c4 - (1 - a4) * c5
    let nC := -(1 - a5) * b4 + (1 - a4) * b5
    let x3 := fun k => a3 * e0 k + b3 * e2 k + c3 * e6 k
    let x5 := fun k => a5 * e0 k + b5 * e2 k + c5 * e6 k
    let E1 := fun k => e6 k - e2 k
    let dot := fun u v : Fin 3 → ℝ => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    nB < nC ∧ dot e0 e6 < dot e0 e2 ∧ dot e0 e2 ≤ 0 ∧ dot e2 e6 ≤ 0 ∧
    dot e0 E1 < dot x5 E1 ∧ dot x3 E1 < dot x5 E1 ∧ dot x3 E1 < dot e6 E1 := by
  refine ⟨![1, 0, 0], ![-1/10, 2, -1], ![-1/5, 0, 1],
    1/2, 1, 1/2,  1/4, 1, 1/2,  3/4, 1/4, 1, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Rational witness for Class R6 (`z_5 < z_0 ∧ z_6 < z_3`, i.e. `i0 = 1, L = 1`) inside
`P1-Z ∩ OB1` (showing this class actually occurs and closes via `R6`). -/
example : ∃ (e0 e2 e6 : Fin 3 → ℝ) (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ),
    let nB := (1 - a5) * c4 - (1 - a4) * c5
    let nC := -(1 - a5) * b4 + (1 - a4) * b5
    let x3 := fun k => a3 * e0 k + b3 * e2 k + c3 * e6 k
    let x5 := fun k => a5 * e0 k + b5 * e2 k + c5 * e6 k
    let E1 := fun k => e6 k - e2 k
    let dot := fun u v : Fin 3 → ℝ => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    nB < nC ∧ dot e0 e6 < dot e0 e2 ∧ dot e0 e2 ≤ 0 ∧ dot e2 e6 ≤ 0 ∧
    dot x5 E1 < dot e0 E1 ∧ dot e6 E1 < dot x3 E1 := by
  refine ⟨![1, 0, 0], ![-1/10, 2, -1], ![-1/5, 0, 1],
    1/2, 1/4, 2,  1/4, 1, 1/2,  3/4, 1/2, 1, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Satisfiability of all six unimodal classes `R1..R6` (on abstract `z0 < 0 < z6`). -/
example :
    (∃ z0 z5 z3 z6 : ℝ, z0 < 0 ∧ 0 < z6 ∧ z0 < z5 ∧ z5 < z3 ∧ z3 < z6) ∧
    (∃ z0 z5 z3 z6 : ℝ, z0 < 0 ∧ 0 < z6 ∧ z0 < z5 ∧ z5 < z3 ∧ z6 < z3) ∧
    (∃ z0 z5 z3 z6 : ℝ, z0 < 0 ∧ 0 < z6 ∧ z0 < z5 ∧ z3 < z5 ∧ z6 < z3) ∧
    (∃ z0 z5 z3 z6 : ℝ, z0 < 0 ∧ 0 < z6 ∧ z5 < z0 ∧ z5 < z3 ∧ z3 < z6) ∧
    (∃ z0 z5 z3 z6 : ℝ, z0 < 0 ∧ 0 < z6 ∧ z5 < z0 ∧ z3 < z5 ∧ z3 < z6) ∧
    (∃ z0 z5 z3 z6 : ℝ, z0 < 0 ∧ 0 < z6 ∧ z5 < z0 ∧ z6 < z3) :=
  ⟨⟨-1, 0, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨-1, 0, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨-1, 4, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨-1, -2, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨-1, -2, -3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨-1, -2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end Minimality.T24.Cell
