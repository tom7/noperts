module

public import Minimality.Type24CorePieces8

/-!
# Type 24 Core Pieces 9 (Task GS)

Census-driven fixes and core extension:
- `CoreWallE4` / `coreWallE4_of_allWallE2S` / `openOB1_of_coreCover4`:
  extends `CoreWallE3` with the four `cell0236` walls
  `WallE_cell0236_t2_50_52`, `WallE_cell0236_t4_40_46`,
  `WallE_cell0236_t6_52_53`, and `WallE_cell0236_t8_43_46` (both sides).
- `phi4_E0_pos`: under `CbarIn x` and `oblX2 x 3 ≤ 1`, `0 < ⟪F.N 4, x 3 - x 2⟫`.
- Joint satisfiability examples for `phi4_E0_pos` and the restated
  `not_wallE_A2t7_of_interior_crossing` (`i0 = 4, L = 2`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## Extension `CoreWallE4` -/

/-- Extended 33-wall core on `(x, F)`: `CoreWallE1_3` plus the four `cell0236` walls
`WallE_cell0236_t2_50_52`, `WallE_cell0236_t4_40_46`, `WallE_cell0236_t6_52_53`, and
`WallE_cell0236_t8_43_46`. -/
def CoreWallE1_4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1_3 x F ∧
  WallE_cell0236_t2_50_52 x F ∧
  WallE_cell0236_t4_40_46 x F ∧
  WallE_cell0236_t6_52_53 x F ∧
  WallE_cell0236_t8_43_46 x F

/-- Extended 66-item core on `(x, F)` and its `π_24` twin. -/
def CoreWallE4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1_4 x F ∧ CoreWallE1_4 (x ∘ Sym.pi24) (Sym.sym24 F)

private lemma wallE_0236t2_50_52_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cell0236_t2_50_52 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_0236t4_40_46_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cell0236_t4_40_46 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_0236t6_52_53_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cell0236_t6_52_53 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_0236t8_43_46_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cell0236_t8_43_46 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Projection from the 1,023-wall `AllWallE2S` to `CoreWallE4`. -/
theorem coreWallE4_of_allWallE2S {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : CoreWallE4 x F :=
  let h12 := (allWallE2S_iff x F).1 h
  let hc := coreWallE3_of_allWallE2S h
  ⟨⟨hc.1, wallE_0236t2_50_52_of_allWallE h12.1.1, wallE_0236t4_40_46_of_allWallE h12.1.1,
      wallE_0236t6_52_53_of_allWallE h12.1.1, wallE_0236t8_43_46_of_allWallE h12.1.1⟩,
   ⟨hc.2, wallE_0236t2_50_52_of_allWallE h12.2.1, wallE_0236t4_40_46_of_allWallE h12.2.1,
      wallE_0236t6_52_53_of_allWallE h12.2.1, wallE_0236t8_43_46_of_allWallE h12.2.1⟩⟩

/-- Extended `[OPEN]` core cover using `CoreWallE4`. -/
def CoreCover4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → ¬ CoreWallE4 x F

theorem cellCoverEmptyAll2T_of_coreCover4 (h : CoreCover4) : CellCoverEmptyAll2T :=
  fun x F hC hO h2S => h x F hC hO (coreWallE4_of_allWallE2S h2S)

theorem openOB1_of_coreCover4 (h : CoreCover4) : OpenOB1 :=
  openOB1_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover4 h)

/-! ## `phi4_E0_pos` -/

/-- Under `CbarIn x` and `oblX2 x 3 ≤ 1`, `⟪F.N 4, x 3 - x 2⟫` is a positive multiple
of `oblX0 x 3 + oblX6 x 3 - omega4 x * (oblX2 x 3 - 1)`, hence strictly positive. -/
theorem phi4_E0_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hb3 : oblX2 x 3 ≤ 1) :
    0 < ⟪F.N 4, x 3 - x 2⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e4 := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have h4eq := eq4 F
  have hf21 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
    have hmul : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1)) =
        oblX2 x 4 * (omega4 x * F.f 4 (x 1)) := by
      linear_combination -e4 + F.f 4 (x 1) * h4eq
    exact mul_left_cancel₀ hb4.ne' hmul
  have e3 := fac_eval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3
  have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hpos_coeff : 0 < oblX0 x 3 + oblX6 x 3 - omega4 x * (oblX2 x 3 - 1) := by
    nlinarith [hC.2.1, hb3]
  have hmul : ⟪F.N 4, x 3 - x 2⟫ =
      (oblX0 x 3 + oblX6 x 3 - omega4 x * (oblX2 x 3 - 1)) * (-F.f 4 (x 1)) := by
    rw [← F.hN 4 (x 3) (x 2)]
    linear_combination e3 + (oblX2 x 3 - 1) * hf21
  rw [hmul]
  exact mul_pos hpos_coeff (neg_pos.mpr hf1)

/-! ## Joint satisfiability examples -/

/-- Joint satisfiability of all geometric hypotheses of `phi4_E0_pos` (`CbarIn x`, `oblX2 x 3 ≤ 1`,
`0 < oblX0 x 3`, `0 < oblX6 x 3`). -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧ oblX2 x 3 ≤ 1 ∧ 0 < oblX0 x 3 ∧ 0 < oblX6 x 3 := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + e2 + e6,
    e0 + (1/2 : ℝ) • e2 + e6,
    e0 + e2 + (1/2 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hsub3 : x 3 - x 1 = (1/2 : ℝ) • e0 + e2 + e6 := by
    simp [x]
  have hsub4 : x 4 - x 1 = e0 + (1/2 : ℝ) • e2 + e6 := by
    simp [x]
  have hsub5 : x 5 - x 1 = e0 + e2 + (1/2 : ℝ) • e6 := by
    simp [x]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have h3a : oblX0 x 3 = 1/2 := by
    simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 1 := by
    simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 1 := by
    simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1 := by
    simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/2 := by
    simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by
    simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by
    simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1 := by
    simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/2 := by
    simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]
  · simp [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]; norm_num
  · rw [h3b]
  · rw [h3a]; norm_num
  · rw [h3c]; norm_num

/-- Joint satisfiability of all depth/crossing hypotheses of the restated
`not_wallE_A2t7_of_interior_crossing` at `l = 1/2`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      let w0 := (1/2 : ℝ) • (x 3 - x 2) + (1/2 : ℝ) • (x 6 - x 2)
      0 < ⟪x 0 - x 1, w0⟫ ∧
      ⟪x 0 - x 1, w0⟫ < ⟪x 5 - x 1, w0⟫ ∧
      0 < ⟪x 6 - x 1, w0⟫ ∧
      ⟪x 3 - x 1, w0⟫ = ⟪x 5 - x 1, w0⟫ ∧
      ⟪x 6 - x 1, w0⟫ < ⟪x 3 - x 1, w0⟫ ∧
      0 < ⟪x 5 - x 3, x 6 - x 2⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (2 : ℝ) • e0 + (2 : ℝ) • e2 + e6,
    e0 + e2 + e6,
    e0 + (1/2 : ℝ) • e2 + (2 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  dsimp only
  have hw : (1/2 : ℝ) • (x 3 - x 2) + (1/2 : ℝ) • (x 6 - x 2) = !₂[1, 0, 1] := by
    ext i; fin_cases i <;> simp [x, e0, e2, e6] <;> norm_num
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x, e0, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end Minimality.T24.Cell
