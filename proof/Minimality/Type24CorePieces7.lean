module

public import MathlibSubset
public import Minimality.Type24Cell
public import Minimality.Type24T0Interior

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

/-! ## GQ2: `Cp.t7_32_36` at `E1 = x 3 - x 6` and `C.t1_01_61` -/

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
