module

public import Minimality.Type24CorePieces6

/-!
# Type24CorePieces7: `P.t5_21_61`, `Cp.t7_32_36` (`E1`), `C.t1_01_61`, and interior crossing (Task GQ)

* **GQ1 (`P.t5_21_61` on `[E0, E1] = [x 2 - x 1, x 6 - x 1]`):**
  - At `E0 = x 2 - x 1`, facet `(2, false)` is `< 0`; at `E1 = x 6 - x 1`, facet `(4, false)` is
    `< 0`. Thus `P.t5_21_61` never certifies via `Germ-E0` or `Germ-E1`, and instead certifies
    in the interior window `l ∈ (1 / (omega5 x + 1), omega4 x / (omega4 x + 1)) ⊂ (0, 1)`
    (nonempty on `CbarIn x` by `omega_prod_gt_one`).
  - `not_wallE_P_t5_of_window` / `not_coreWallE''_of_P_t5`: under `0 < omega4 x`,
    `0 < omega5 x`, `1 < omega4 x * omega5 x`, `0 ≤ t0_nB x`, `0 ≤ t0_nC x` (with
    `0 < t0_nB x ∨ 0 < t0_nC x`), and any `l ∈ (1 / (omega5 x + 1), omega4 x / (omega4 x + 1))`
    where `0 < ⟪F.N 6, w(l)⟫`, `0 < ⟪F.N 8, w(l)⟫`, and `rForm` holds on `rP = ![0, 4, 6, 2, 5]`
    at `w(l)`, `WallE_cellP_t5_21_61 x F` fails (hence `¬ CoreWallE'' x F`).
  - `not_wallE_P_t5_of_half`: specialization to `l = 1/2` when `1 < omega4 x` and
    `1 < omega5 x`, plus `rForm5_of_no_crown` classifying all strict 5-rim depth orders.

* **GQ2 (`Cp.t7_32_36` at `E1 = x 3 - x 6` and `C.t1_01_61`):**
  - `cp_t7_E1_signs`: exact sign characterization of `wall_cellCp_t7_32_36` facets at
    `E1 = x 3 - x 6` (showing `⟪F.N 4, x 3 - x 6⟫ < 0` always, so `GermAtE1` is vacuous).
  - `not_wallE_C_t1_of_window` / `not_coreWallE''_of_C_t1`: interior window
    `l ∈ (1 / (omega5 x + 1), omega3 x / (omega3 x + 1))` on `[x 0 - x 1, x 6 - x 1]`
    for `WallE_cellC_t1_01_61 x F`.

* **GQ3 (Interior crossing / Statement F):**
  - `segLet_of_interior_rise` and `segLet_of_interior_fall`: generic interior-crossing germ
    lemmas on `[E0, E1]` using `segLet_of_germ_E0` on `[w(l), E1]` or `[w(l), E0]`, plus
    `not_wallE_A2t7_of_interior_crossing` (`i0 = 4, L = 2`, `z_1 < z_0 < z_5 = z_3 > z_6 > z_1`).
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

/-! ## Shared 5-rim unimodal classification (`rForm` on `ZMod 5`) -/

/-- Adjacent-distinct, crown-free condition on a 5-rim `(z_0, z_1, z_2, z_3, z_4)`
(excludes adjacent ties and the 5 two-valley crowns). -/
def Rim5OK (z0 z1 z2 z3 z4 : ℝ) : Prop :=
  z1 ≠ z0 ∧ z2 ≠ z1 ∧ z3 ≠ z2 ∧ z4 ≠ z3 ∧ z0 ≠ z4 ∧
    ¬ (z0 < z1 ∧ z2 < z1 ∧ z2 < z3 ∧ z0 < z4) ∧
    ¬ (z1 < z2 ∧ z3 < z2 ∧ z3 < z4 ∧ z1 < z0) ∧
    ¬ (z2 < z3 ∧ z4 < z3 ∧ z4 < z0 ∧ z2 < z1) ∧
    ¬ (z3 < z4 ∧ z0 < z4 ∧ z0 < z1 ∧ z3 < z2) ∧
    ¬ (z4 < z0 ∧ z1 < z0 ∧ z1 < z2 ∧ z4 < z3)

/-! ## GQ1: `WallE_cellP_t5_21_61` interior window -/

private lemma pt5_fac234_pos (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hω5 : 0 < omega5 x) (hnB : 0 ≤ t0_nB x) (hnC : 0 ≤ t0_nC x)
    (hnBC : 0 < t0_nB x ∨ 0 < t0_nC x) {l : ℝ}
    (hl_lo : 1 / (omega5 x + 1) < l) (hl_hi : l < omega4 x / (omega4 x + 1)) :
    0 < ⟪-F.N 2, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ∧
    0 < ⟪F.N 3, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ ∧
    0 < ⟪-F.N 4, (1 - l) • (x 2 - x 1) + l • (x 6 - x 1)⟫ := by
  have T := type24OfFac F
  set E0 := x 2 - x 1
  set E1 := x 6 - x 1
  have hl0 : 0 < l := lt_trans (div_pos one_pos (by linarith)) hl_lo
  have hl1 : l < 1 := lt_trans hl_hi ((div_lt_one (by linarith)).mpr (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · -- facet 2 (`025`): `((omega5 + 1) * l - 1) * (-F.f 2 (x 1)) > 0`
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e5 := fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e5
    have heq5 := T.eq5
    have h61 : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) =
        (oblX6 x 5 * omega5 x) * F.f 2 (x 1) := by
      linear_combination -e5 + F.f 2 (x 1) * heq5
    have hE1 : ⟪-F.N 2, E1⟫ = omega5 x * (-F.f 2 (x 1)) := by
      apply mul_left_cancel₀ hc5.ne'
      dsimp only [E1]; rw [inner_neg_left, ← F.hN 2 (x 6) (x 1)]
      linear_combination -h61
    have hE0 : ⟪-F.N 2, E0⟫ = F.f 2 (x 1) := by
      dsimp only [E0]; rw [inner_neg_left, ← F.hN 2 (x 2) (x 1), F.zero 2 2 (by decide), zero_sub, neg_neg]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0, hE1]
    have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have hlin : (1 - l) * F.f 2 (x 1) + l * (omega5 x * (-F.f 2 (x 1))) =
        ((omega5 x + 1) * l - 1) * (-F.f 2 (x 1)) := by ring
    rw [hlin]
    have h1 : 1 < (omega5 x + 1) * l := (div_lt_iff₀' (by linarith)).mp hl_lo
    exact mul_pos (sub_pos.mpr h1) (neg_pos.mpr hf1)
  · -- facet 3 (`0345`)
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hE0 : t0_Delta_bc x * ⟪F.N 3, E0⟫ = t0_nB x * (-F.f 3 (x 1)) := by
      dsimp only [E0]; rw [← F.hN 3 (x 2) (x 1)]
      unfold t0_Delta_bc t0_nB
      linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
    have hE1 : t0_Delta_bc x * ⟪F.N 3, E1⟫ = t0_nC x * (-F.f 3 (x 1)) := by
      dsimp only [E1]; rw [← F.hN 3 (x 6) (x 1)]
      unfold t0_Delta_bc t0_nC
      linear_combination oblX2 x 4 * e5 - oblX2 x 5 * e4
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hmul : t0_Delta_bc x * ⟪F.N 3, (1 - l) • E0 + l • E1⟫ =
        ((1 - l) * t0_nB x + l * t0_nC x) * (-F.f 3 (x 1)) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination (1 - l) * hE0 + l * hE1
    have hcomb : 0 < (1 - l) * t0_nB x + l * t0_nC x := by
      rcases hnBC with hB | hC
      · have : 0 < (1 - l) * t0_nB x := mul_pos (sub_pos.mpr hl1) hB
        have : 0 ≤ l * t0_nC x := mul_nonneg hl0.le hnC
        linarith
      · have : 0 ≤ (1 - l) * t0_nB x := mul_nonneg (sub_pos.mpr hl1).le hnB
        have : 0 < l * t0_nC x := mul_pos hl0 hC
        linarith
    exact pos_of_mul_pos_right (by rw [hmul]; exact mul_pos hcomb (neg_pos.mpr hf1)) hDbc.le
  · -- facet 4 (`046`): `(omega4 - (omega4 + 1) * l) * (-F.f 4 (x 1)) > 0`
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have heq4 := T.eq4
    have hE0 : oblX2 x 4 * ⟪-F.N 4, E0⟫ = (oblX2 x 4 * omega4 x) * (-F.f 4 (x 1)) := by
      dsimp only [E0]; rw [inner_neg_left, ← F.hN 4 (x 2) (x 1)]
      linear_combination e4 - F.f 4 (x 1) * heq4
    have hE0' : ⟪-F.N 4, E0⟫ = omega4 x * (-F.f 4 (x 1)) := by
      apply mul_left_cancel₀ hb4.ne'; linear_combination hE0
    have hE1 : ⟪-F.N 4, E1⟫ = F.f 4 (x 1) := by
      dsimp only [E1]; rw [inner_neg_left, ← F.hN 4 (x 6) (x 1), F.zero 4 6 (by decide), zero_sub, neg_neg]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hE0', hE1]
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have hlin : (1 - l) * (omega4 x * (-F.f 4 (x 1))) + l * F.f 4 (x 1) =
        (omega4 x - (omega4 x + 1) * l) * (-F.f 4 (x 1)) := by ring
    rw [hlin]
    have h1 : (omega4 x + 1) * l < omega4 x := (lt_div_iff₀' (by linarith)).mp hl_hi
    exact mul_pos (sub_pos.mpr h1) (neg_pos.mpr hf1)

/-! ## GQ2: `Cp.t7_32_36` at `E1 = x 3 - x 6` and `C.t1_01_61` -/

private lemma cp_rForm_of_depthOK' {X : ZMod 4 → ℝ³} {w : ℝ³}
    (hdep : CpDepthOK ⟪X 0, w⟫ ⟪X 1, w⟫ ⟪X 2, w⟫ ⟪X 3, w⟫) :
    ∃ (i0 : ZMod 4) (L : ℕ), ∀ j : ZMod 4, 0 < ⟪rForm X i0 L j, w⟫ := by
  rcases hdep with ⟨h10, h21, h32, h03, hcr1, hcr2⟩
  set z0 := ⟪X 0, w⟫; set z1 := ⟪X 1, w⟫; set z2 := ⟪X 2, w⟫; set z3 := ⟪X 3, w⟫
  rcases lt_or_gt_of_ne h10 with h10_lt | h01_lt <;>
  rcases lt_or_gt_of_ne h21 with h21_lt | h12_lt <;>
  rcases lt_or_gt_of_ne h32 with h32_lt | h23_lt <;>
  rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
  · exfalso; linarith
  · refine ⟨3, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨2, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨2, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨1, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · exact False.elim (hcr2 ⟨h10_lt, h12_lt, h32_lt, h30_lt⟩)
  · refine ⟨1, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨1, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 1, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨3, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
  · exact False.elim (hcr1 ⟨h01_lt, h21_lt, h23_lt, h03_lt⟩)
  · refine ⟨2, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 2, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨3, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 3, fun j => ?_⟩; fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
      | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
      | (change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · exfalso; linarith

/-! ## GQ3: Interior crossing / Statement F (`segLet_of_interior_rise` / `_fall`) -/

/-! ## Explicit rational satisfiability examples -/

/-- Satisfiability of `P.t5_21_61` midpoint window (`1 < omega4 x`, `1 < omega5 x`, `0 < t0_nB x`,
`0 < t0_nC x`, `Rim5OK` at `l = 1/2`). -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      1 < omega4 x ∧ 1 < omega5 x ∧ 0 < t0_nB x ∧ 0 < t0_nC x ∧
      Rim5OK ⟪x 0, (1/2 : ℝ) • (x 2 - x 1) + (1/2 : ℝ) • (x 6 - x 1)⟫
             ⟪x 4, (1/2 : ℝ) • (x 2 - x 1) + (1/2 : ℝ) • (x 6 - x 1)⟫
             ⟪x 6, (1/2 : ℝ) • (x 2 - x 1) + (1/2 : ℝ) • (x 6 - x 1)⟫
             ⟪x 2, (1/2 : ℝ) • (x 2 - x 1) + (1/2 : ℝ) • (x 6 - x 1)⟫
             ⟪x 5, (1/2 : ℝ) • (x 2 - x 1) + (1/2 : ℝ) • (x 6 - x 1)⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 2, 0]
  let e6 : ℝ³ := !₂[0, 0, 4]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    (3/4 : ℝ) • e0 + (1/10 : ℝ) • e2 + (1/2 : ℝ) • e6,
    (3/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (1/10 : ℝ) • e6, e6]
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hx4 : x 4 - x 1 = (3/4 : ℝ) • e0 + (1/10 : ℝ) • e2 + (1/2 : ℝ) • e6 := by simp [x]
  have hx5 : x 5 - x 1 = (3/4 : ℝ) • e0 + (1/2 : ℝ) • e2 + (1/10 : ℝ) • e6 := by simp [x]
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 8 := by
    rw [hx0, hx2, hx6]; norm_num [det3_expand, e0, e2, e6]
  have hlin : ∀ v : Fin 7, ∀ a b c : ℝ, x v - x 1 = a • e0 + b • e2 + c • e6 →
      oblX0 x v = a ∧ oblX2 x v = b ∧ oblX6 x v = c := by
    intro v a b c hu
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [oblX0, oblX2, oblX6, det24, vol3, hx0, hx2, hx6, hu, e0, e2, e6]
    all_goals ring
  have h4 := hlin 4 (3/4) (1/10) (1/2) hx4
  have h5 := hlin 5 (3/4) (1/2) (1/10) hx5
  refine ⟨x, by rw [hdet]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · unfold omega4; rw [h4.1, h4.2.1, h4.2.2]; norm_num
  · unfold omega5; rw [h5.1, h5.2.1, h5.2.2]; norm_num
  · unfold t0_nB; rw [h4.1, h4.2.2, h5.1, h5.2.2]; norm_num
  · unfold t0_nC; rw [h4.1, h4.2.1, h5.1, h5.2.1]; norm_num
  · have hw : (1/2 : ℝ) • (x 2 - x 1) + (1/2 : ℝ) • (x 6 - x 1) = !₂[0, 1, 2] := by
      rw [hx2, hx6]; ext i; fin_cases i <;> (norm_num [e2, e6])
    rw [hw]
    have hz0 : ⟪x 0, !₂[0, 1, 2]⟫ = 0 := by
      simp [x, Fin.sum_univ_three, e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hz4 : ⟪x 4, !₂[0, 1, 2]⟫ = 21/5 := by
      simp [x, Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]; norm_num
    have hz6 : ⟪x 6, !₂[0, 1, 2]⟫ = 8 := by
      norm_num [x, Fin.sum_univ_three, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hz2 : ⟪x 2, !₂[0, 1, 2]⟫ = 2 := by
      simp [x, Fin.sum_univ_three, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hz5 : ⟪x 5, !₂[0, 1, 2]⟫ = 9/5 := by
      simp [x, Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]; norm_num
    rw [hz0, hz4, hz6, hz2, hz5]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

end Minimality.T24.Cell
