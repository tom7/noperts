module

public import Minimality.Type24CorePieces5

/-!
# Type24CorePieces6: Carbon's regions `R3`, `R4`, `R5` (A92) as Lean region lemmas (Task GP)

* **Extension `CoreWallE''`:** extends `CoreWallE'` by `WallE_cellB0_t3_30_50`,
  `WallE_cellB0_t3_30_40`, and `WallE_cellCp_t4_40_46`, with `coreWallE''_of_allWallE2S`,
  `CoreCover''`, `cellCoverEmptyAll2T_of_coreCover''`, and `openOB1_of_coreCover''`.

* **GP1 (`R3`: `cellA0.t2_20_50` and `cellB0.t2_20_50`):**
  - `not_wallE_A0_of_R3b` / `not_wallE_B0_of_R3b`: extends `P3-Rob` (`Type24CorePieces2`) to the
    tie cases `t0_r80 x = 0` (broken at `E1 = x 5 - x 0`) and `G_bc = G_ac` (broken at
    `E1 = x 5 - x 0` via `0 < ⟪x 6 - x 1, x 5 - x 0⟫` when `0 < z_3(r_20)` resp. `0 < z_4(r_20)`).
  - `not_wallE_B0_of_R3c` / `not_wallE_A0_of_R3c`: `Germ-E1` at `E1 = x 5 - x 0` when
    `oblX0 x 5 ≤ 1` (`0 < omega3 x`, plus `0 < ⟪F.N 8, E1⟫` for `B0` or `⟪F.N 8, E1⟫ < 0`
    for `A0`, and `GermAtE1` for `rForm`).

* **GP1 (`R4`: `Theorem Cp236-Window` on `cellCp.t7_32_36`, `R4b`, and `cellCp.t4_40_46`):**
  - `not_wallE_Cp_t7_of_R4a`: on `CbarIn x`, `oblX2 x 3 ≤ 1`, and `CpDepthOK` on
    `[z_0, z_5, z_2, z_6]` at `cp_wL x := (x 0 - x 1) + omega3 x • (x 6 - x 1)`,
    `WallE_cellCp_t7_32_36 x F` fails (hence `¬ CoreWallE x F`).
  - `not_wallE_Cp_t7_of_R4b_E0`: when `1 < oblX2 x 3`, `0 < ⟪-F.N 2, x 3 - x 2⟫`,
    `0 < ⟪F.N 4, x 3 - x 2⟫`, and `CpDepthOK` at `E0 = x 3 - x 2`,
    `WallE_cellCp_t7_32_36 x F` fails via `Germ-E0`.
  - `not_wallE_Cp_t4_of_R4_E0` / `not_coreWallE''_of_Cp_t4`: `Germ-E0` on `WallE_cellCp_t4_40_46`.

* **GP1 (`R5`: `cellB0.t3_30_50` and `cellB0.t3_30_40`):**
  - `not_wallE_B0_t3_30_50_of_R5` / `not_coreWallE''_of_R5_30_50`: `Germ-E0` at `E0 = x 3 - x 0`
    (`0 < omega3 x`, `oblX0 x 3 ≤ 1`, `0 < ⟪F.N 8, x 3 - x 0⟫`, plus `rForm`).
  - `not_wallE_B0_t3_30_40_of_R5` / `not_coreWallE''_of_R5_30_40`: `Germ-E0` at `E0 = x 3 - x 0`
    (`0 < omega3 x`, `oblX0 x 3 ≤ 1`, `0 < ⟪F.N 6, x 3 - x 0⟫`, plus `rForm`).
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

/-! ## Extension `CoreWallE''` -/

/-- Extended 25-wall core on `(x, F)`: `CoreWallE1'` plus `WallE_cellB0_t3_30_50`,
`WallE_cellB0_t3_30_40`, and `WallE_cellCp_t4_40_46`. -/
def CoreWallE1'' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1' x F ∧
  WallE_cellB0_t3_30_50 x F ∧
  WallE_cellB0_t3_30_40 x F ∧
  WallE_cellCp_t4_40_46 x F

/-- Extended 50-item core on `(x, F)` and its `π_24` twin. -/
def CoreWallE'' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1'' x F ∧ CoreWallE1'' (x ∘ Sym.pi24) (Sym.sym24 F)

private lemma wallE_B0t3_30_40_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellB0_t3_30_40 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_B0t3_30_50_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellB0_t3_30_50 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_Cpt4_40_46_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellCp_t4_40_46 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Projection from the 1,023-wall `AllWallE2S` to `CoreWallE''`. -/
theorem coreWallE''_of_allWallE2S {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : CoreWallE'' x F :=
  let h12 := (allWallE2S_iff x F).1 h
  let hc := coreWallE'_of_allWallE2S h
  ⟨⟨hc.1, wallE_B0t3_30_50_of_allWallE h12.1.1,
    wallE_B0t3_30_40_of_allWallE h12.1.1, wallE_Cpt4_40_46_of_allWallE h12.1.1⟩,
   ⟨hc.2, wallE_B0t3_30_50_of_allWallE h12.2.1,
    wallE_B0t3_30_40_of_allWallE h12.2.1, wallE_Cpt4_40_46_of_allWallE h12.2.1⟩⟩

/-- Extended `[OPEN]` core cover using `CoreWallE''`. -/
def CoreCover'' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → ¬ CoreWallE'' x F

/-- `CoreCover''` implies `CellCoverEmptyAll2T`. -/
theorem cellCoverEmptyAll2T_of_coreCover'' (h : CoreCover'') : CellCoverEmptyAll2T :=
  fun x F hC hO hS => h x F hC hO (coreWallE''_of_allWallE2S hS)

/-- `CoreCover''` closes `OpenOB1`. -/
theorem openOB1_of_coreCover'' (h : CoreCover'') : OpenOB1 :=
  openOB1_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover'' h)

/-! ## GP1 — Region `R3`: `cellA0.t2_20_50` and `cellB0.t2_20_50` -/

private lemma x2_sub_x1_ne' (F : S0xFac 9 s0x_S24 x) : x 2 - x 1 ≠ 0 := by
  intro h
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
    rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
  exact det3_e026_ne F hdet

private lemma pos_z2_r20 (F : S0xFac 9 s0x_S24 x) (hab : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) :
    0 < ⟪x 2 - x 1, x 2 - x 0⟫ := by
  rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq]
  have hsq : 0 < ‖x 2 - x 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (x2_sub_x1_ne' F))
  linarith [real_inner_comm (x 2 - x 1) (x 0 - x 1)]

private lemma fac57_r20 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) :
    0 < ⟪F.N 5, x 2 - x 0⟫ ∧ 0 < ⟪F.N 7, x 2 - x 0⟫ := by
  have T := type24OfFac F
  refine ⟨?_, ?_⟩
  · rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  · have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have e3 := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
    have heq3 := T.eq3
    have hmul : oblX0 x 3 * ⟪F.N 7, x 2 - x 0⟫ = (oblX0 x 3 * (1 + omega3 x)) * (-F.f 7 (x 1)) := by
      rw [← F.hN 7 (x 2) (x 0), F.zero 7 2 (by decide)]
      linear_combination e3 - F.f 7 (x 1) * heq3
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have h1w : 0 < 1 + omega3 x := by linarith
    have hpos : 0 < oblX0 x 3 * ⟪F.N 7, x 2 - x 0⟫ := by
      rw [hmul]; exact mul_pos (mul_pos ha3 h1w) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos ha3.le

private lemma fac8_r20_eq (F : S0xFac 9 s0x_S24 x) :
    t0_d8 x * ⟪F.N 8, x 2 - x 0⟫ = (-t0_r80 x) * (-F.f 8 (x 1)) := by
  have e3 := fac_eval F 8 3
  have e4 := fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [← F.hN 8 (x 2) (x 0)]
  unfold t0_d8 t0_r80
  linear_combination (oblX0 x 3 + oblX2 x 3) * e4 - (oblX0 x 4 + oblX2 x 4) * e3

/-- **GP1 (`R3b` on `cellA0` with ties):** extends `not_wallE_A0_of_P3Rob` to `t0_r80 x = 0`
(broken at `E1 = x 5 - x 0` via `⟪F.N 8, x 5 - x 0⟫ < 0`) and `G_bc = G_ac` (broken at
`E1 = x 5 - x 0` via `0 < ⟪x 6 - x 1, x 5 - x 0⟫` when `0 < z_3(r_20)`). -/
theorem not_wallE_A0_of_R3b (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (hr80 : 0 < t0_r80 x ∨ (t0_r80 x = 0 ∧ ⟪F.N 8, x 5 - x 0⟫ < 0))
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (hbcac : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 6 - x 1⟫ ∨
      (⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ ∧
       0 < ⟪x 6 - x 1, x 5 - x 0⟫ ∧ 0 < ⟪x 3 - x 1, x 2 - x 0⟫))
    (hz25 : ⟪x 5 - x 1, x 2 - x 0⟫ < ⟪x 2 - x 1, x 2 - x 0⟫)
    (hz53 : ⟪x 3 - x 1, x 2 - x 0⟫ < ⟪x 5 - x 1, x 2 - x 0⟫)
    (hz36 : ⟪x 6 - x 1, x 2 - x 0⟫ < ⟪x 3 - x 1, x 2 - x 0⟫) :
    ¬ WallE_cellA0_t2_20_50 x F := by
  set r20 := x 2 - x 0
  set E1 := x 5 - x 0
  have ⟨h5, h7⟩ := fac57_r20 F hω3
  have h8 : 0 < ⟪-F.N 8, r20⟫ ∨ (⟪-F.N 8, r20⟫ = 0 ∧ 0 < ⟪-F.N 8, E1⟫) := by
    have hd8 : 0 < t0_d8 x := t0_d8_pos F
    have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
    have hmul : t0_d8 x * ⟪-F.N 8, r20⟫ = t0_r80 x * (-F.f 8 (x 1)) := by
      rw [inner_neg_left, mul_neg]; linear_combination -fac8_r20_eq F
    rcases hr80 with hpos | ⟨heq, h8E1⟩
    · left; dsimp only [r20]; exact pos_of_mul_pos_right (by rw [hmul]; nlinarith) hd8.le
    · right
      have h0 : ⟪-F.N 8, r20⟫ = 0 := by
        have hm : t0_d8 x * ⟪-F.N 8, r20⟫ = 0 := by rw [hmul, heq]; ring
        exact (mul_eq_zero.mp hm).resolve_left hd8.ne'
      exact ⟨h0, by dsimp only [E1]; rw [inner_neg_left]; linarith⟩
  have hfac : GermAtE0 (wall_cellA0_t2_20_50 F).fac (wall_cellA0_t2_20_50 F).E0
      (wall_cellA0_t2_20_50 F).E1 := by
    intro i; fin_cases i
    · exact Or.inl h5
    · exact Or.inl h7
    · exact h8
  have hz2 : 0 < ⟪x 2 - x 1, r20⟫ := pos_z2_r20 F hab
  rcases hbcac with hlt | ⟨heq, h6E1, hz3pos⟩
  · have hz6 : ⟪x 6 - x 1, r20⟫ < 0 := by
      dsimp only [r20]; rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right]
      linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1)]
    refine not_wallE_of_germ_E0 F cellA0 (wall_cellA0_t2_20_50 F) _ hfac
      (Or.inl ⟨4, 2, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt2 <;> try (exfalso; revert hlt2; decide))
    · left; change 0 < ⟪x 2 - x 1, r20⟫; exact hz2
    · left; change 0 < ⟪x 2 - x 5, r20⟫
      rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 3, r20⟫
      rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 3 - x 6, r20⟫
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 1 - x 6, r20⟫
      rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
  · have hz6_0 : ⟪x 6 - x 1, r20⟫ = 0 := by
      dsimp only [r20]; rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right]
      linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1)]
    refine not_wallE_of_germ_E0 F cellA0 (wall_cellA0_t2_20_50 F) _ hfac
      (Or.inl ⟨0, 1, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt2 <;> try (exfalso; revert hlt2; decide))
    · left; change 0 < ⟪x 2 - x 1, r20⟫; exact hz2
    · left; change 0 < ⟪x 2 - x 5, r20⟫
      rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 3, r20⟫
      rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 3 - x 6, r20⟫
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    · right; exact ⟨hz6_0, h6E1⟩

/-- **GP1 (`R3b` on `cellB0` with ties):** extends `not_wallE_B0_of_P3Rob` to `t0_r80 x = 0`
(broken at `E1 = x 5 - x 0` via `0 < ⟪F.N 8, x 5 - x 0⟫`) and `G_bc = G_ac` (broken at
`E1 = x 5 - x 0` via `0 < ⟪x 6 - x 1, x 5 - x 0⟫` when `0 < z_4(r_20)`). -/
theorem not_wallE_B0_of_R3b (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (hr80 : t0_r80 x < 0 ∨ (t0_r80 x = 0 ∧ 0 < ⟪F.N 8, x 5 - x 0⟫))
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (hbcac : ⟪x 2 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 6 - x 1⟫ ∨
      (⟪x 2 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ ∧
       0 < ⟪x 6 - x 1, x 5 - x 0⟫ ∧ 0 < ⟪x 4 - x 1, x 2 - x 0⟫))
    (hz25 : ⟪x 5 - x 1, x 2 - x 0⟫ < ⟪x 2 - x 1, x 2 - x 0⟫)
    (hz53 : ⟪x 3 - x 1, x 2 - x 0⟫ < ⟪x 5 - x 1, x 2 - x 0⟫)
    (hz34 : ⟪x 4 - x 1, x 2 - x 0⟫ < ⟪x 3 - x 1, x 2 - x 0⟫)
    (hz46 : ⟪x 6 - x 1, x 2 - x 0⟫ < ⟪x 4 - x 1, x 2 - x 0⟫) :
    ¬ WallE_cellB0_t2_20_50 x F := by
  set r20 := x 2 - x 0
  set E1 := x 5 - x 0
  have ⟨h5, h7⟩ := fac57_r20 F hω3
  have h8 : 0 < ⟪F.N 8, r20⟫ ∨ (⟪F.N 8, r20⟫ = 0 ∧ 0 < ⟪F.N 8, E1⟫) := by
    have hd8 : 0 < t0_d8 x := t0_d8_pos F
    have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
    have hmul := fac8_r20_eq F
    rcases hr80 with hneg | ⟨heq, h8E1⟩
    · left; dsimp only [r20]; exact pos_of_mul_pos_right (by rw [hmul]; nlinarith) hd8.le
    · right
      have h0 : ⟪F.N 8, r20⟫ = 0 := by
        have hm : t0_d8 x * ⟪F.N 8, r20⟫ = 0 := by rw [hmul, heq]; ring
        exact (mul_eq_zero.mp hm).resolve_left hd8.ne'
      exact ⟨h0, h8E1⟩
  have hfac : GermAtE0 (wall_cellB0_t2_20_50 F).fac (wall_cellB0_t2_20_50 F).E0
      (wall_cellB0_t2_20_50 F).E1 := by
    intro i; fin_cases i
    · exact Or.inl h5
    · exact Or.inl h7
    · exact h8
  have hz2 : 0 < ⟪x 2 - x 1, r20⟫ := pos_z2_r20 F hab
  rcases hbcac with hlt | ⟨heq, h6E1, hz4pos⟩
  · have hz6 : ⟪x 6 - x 1, r20⟫ < 0 := by
      dsimp only [r20]; rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right]
      linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1)]
    refine not_wallE_of_germ_E0 F cellB0 (wall_cellB0_t2_20_50 F) _ hfac
      (Or.inl ⟨5, 2, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt2 <;> try (exfalso; revert hlt2; decide))
    · left; change 0 < ⟪x 2 - x 1, r20⟫; exact hz2
    · left; change 0 < ⟪x 2 - x 5, r20⟫
      rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 3, r20⟫
      rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 3 - x 4, r20⟫
      rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 4 - x 6, r20⟫
      rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 1 - x 6, r20⟫
      rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
  · have hz6_0 : ⟪x 6 - x 1, r20⟫ = 0 := by
      dsimp only [r20]; rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right]
      linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1)]
    refine not_wallE_of_germ_E0 F cellB0 (wall_cellB0_t2_20_50 F) _ hfac
      (Or.inl ⟨0, 1, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt2 <;> try (exfalso; revert hlt2; decide))
    · left; change 0 < ⟪x 2 - x 1, r20⟫; exact hz2
    · left; change 0 < ⟪x 2 - x 5, r20⟫
      rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 3, r20⟫
      rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 3 - x 4, r20⟫
      rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 4 - x 6, r20⟫
      rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    · right; exact ⟨hz6_0, h6E1⟩

private lemma fac57_E1_x5_x0 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha5 : oblX0 x 5 ≤ 1) :
    (0 < ⟪F.N 5, x 5 - x 0⟫ ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ 0 < ⟪F.N 5, x 2 - x 0⟫)) ∧
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have T := type24OfFac F
  refine ⟨?_, ?_⟩
  · have e5 := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
    have hmul : ⟪F.N 5, x 5 - x 0⟫ = (1 - oblX0 x 5) * (-F.f 5 (x 0)) := by
      rw [← F.hN 5 (x 5) (x 0)]; linarith
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    rcases lt_or_eq_of_le ha5 with hlt | heq
    · left; rw [hmul]; exact mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hf0)
    · right
      have h0 : ⟪F.N 5, x 5 - x 0⟫ = 0 := by rw [hmul, heq]; ring
      have he0 : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
        rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide)]; linarith
      exact ⟨h0, he0⟩
  · have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e3 := fac_eval F 7 3
    have e5 := fac_eval F 7 5
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
    have heq3 := T.eq3
    have hmul : oblX0 x 3 * ⟪F.N 7, x 5 - x 0⟫ =
        (oblX0 x 3 * (omega3 x * (1 - oblX0 x 5) + oblX2 x 5 + oblX6 x 5)) *
          (-F.f 7 (x 1)) := by
      rw [← F.hN 7 (x 5) (x 0)]
      linear_combination oblX0 x 3 * e5 - (oblX0 x 5 - 1) * e3 +
        (oblX0 x 5 - 1) * F.f 7 (x 1) * heq3
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have hcoef : 0 < omega3 x * (1 - oblX0 x 5) + oblX2 x 5 + oblX6 x 5 := by
      nlinarith
    have hpos : 0 < oblX0 x 3 * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [hmul]; exact mul_pos (mul_pos ha3 hcoef) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos ha3.le

/-- **GP1 (`R3c` on `cellB0`):** `Germ-E1` at `E1 = x 5 - x 0` when `0 < omega3 x`,
`oblX0 x 5 ≤ 1`, `0 < ⟪F.N 8, x 5 - x 0⟫`, and `rForm` holds via `GermAtE1`. -/
theorem not_wallE_B0_of_R3c (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha5 : oblX0 x 5 ≤ 1) (h8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hr : ∃ (i0 : ZMod cellB0.k) (L : ℕ),
      GermAtE1 (rForm (fun i => x (cellB0.r i)) i0 L) (x 2 - x 0) (x 5 - x 0)) :
    ¬ WallE_cellB0_t2_20_50 x F := by
  have ⟨h5, h7⟩ := fac57_E1_x5_x0 F hω3 ha5
  have hfac : GermAtE1 (wall_cellB0_t2_20_50 F).fac (wall_cellB0_t2_20_50 F).E0
      (wall_cellB0_t2_20_50 F).E1 := by
    intro i; fin_cases i
    · exact h5
    · exact Or.inl h7
    · exact Or.inl h8
  exact not_wallE_of_germ_E1 F cellB0 (wall_cellB0_t2_20_50 F) _ hfac (Or.inl hr)

/-- **GP1 (`R3c` on `cellA0`):** `Germ-E1` at `E1 = x 5 - x 0` when `0 < omega3 x`,
`oblX0 x 5 ≤ 1`, `⟪F.N 8, x 5 - x 0⟫ < 0`, and `rForm` holds via `GermAtE1`. -/
theorem not_wallE_A0_of_R3c (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha5 : oblX0 x 5 ≤ 1) (h8 : ⟪F.N 8, x 5 - x 0⟫ < 0)
    (hr : ∃ (i0 : ZMod cellA0.k) (L : ℕ),
      GermAtE1 (rForm (fun i => x (cellA0.r i)) i0 L) (x 2 - x 0) (x 5 - x 0)) :
    ¬ WallE_cellA0_t2_20_50 x F := by
  have ⟨h5, h7⟩ := fac57_E1_x5_x0 F hω3 ha5
  have h8' : 0 < ⟪-F.N 8, x 5 - x 0⟫ := by rw [inner_neg_left]; linarith
  have hfac : GermAtE1 (wall_cellA0_t2_20_50 F).fac (wall_cellA0_t2_20_50 F).E0
      (wall_cellA0_t2_20_50 F).E1 := by
    intro i; fin_cases i
    · exact h5
    · exact Or.inl h7
    · exact Or.inl h8'
  exact not_wallE_of_germ_E1 F cellA0 (wall_cellA0_t2_20_50 F) _ hfac (Or.inl hr)

/-! ## GP1 — Region `R4`: `Theorem Cp236-Window` (`cellCp.t7_32_36`) and `cellCp.t4_40_46` -/

/-- Carbon's window direction `w_L := (x 0 - x 1) + omega3 x • (x 6 - x 1)` for `cellC'.t7_32_36`. -/
noncomputable def cp_wL (x : Fin 7 → ℝ³) : ℝ³ :=
  (x 0 - x 1) + omega3 x • (x 6 - x 1)

/-- 4-rim unimodal condition on `(z_0, z_5, z_2, z_6)` for `cellC'.r = ![0, 5, 2, 6]`:
pairwise nonzero cyclic edge differences and no `{0, 2}` vs `{5, 6}` crown. -/
def CpDepthOK (z0 z5 z2 z6 : ℝ) : Prop :=
  z5 ≠ z0 ∧ z2 ≠ z5 ∧ z6 ≠ z2 ∧ z0 ≠ z6 ∧
    ¬ (z0 < z5 ∧ z2 < z5 ∧ z2 < z6 ∧ z0 < z6) ∧
    ¬ (z5 < z0 ∧ z5 < z2 ∧ z6 < z2 ∧ z6 < z0)

private lemma cp_w_eq (F : S0xFac 9 s0x_S24 x) :
    (1 - (1 - oblX2 x 3)) • (x 3 - x 2) + (1 - oblX2 x 3) • (x 3 - x 6) =
      oblX0 x 3 • cp_wL x := by
  have T := type24OfFac F
  have h3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by rw [T.rep 3]; abel
  have heq3 := T.eq3
  have hbc : oblX2 x 3 + oblX6 x 3 - 1 = omega3 x * oblX0 x 3 := by linarith
  calc (1 - (1 - oblX2 x 3)) • (x 3 - x 2) + (1 - oblX2 x 3) • (x 3 - x 6)
      = (x 3 - x 1) - oblX2 x 3 • (x 2 - x 1) - (1 - oblX2 x 3) • (x 6 - x 1) := by
          simp only [sub_sub_cancel]; module
    _ = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 + oblX6 x 3 - 1) • (x 6 - x 1) := by
          rw [h3]; module
    _ = oblX0 x 3 • (x 0 - x 1) + (omega3 x * oblX0 x 3) • (x 6 - x 1) := by
          rw [hbc]
    _ = oblX0 x 3 • cp_wL x := by
          dsimp only [cp_wL]; module

private lemma cp_fac_at_wL (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪-F.N 0, cp_wL x⟫ ∧
    (⟪-F.N 1, cp_wL x⟫ = 0 ∧ 0 < ⟪-F.N 1, x 3 - x 6⟫) ∧
    0 < ⟪-F.N 2, cp_wL x⟫ ∧
    0 < ⟪F.N 4, cp_wL x⟫ := by
  have T := type24OfFac F
  have hω3 : 0 < omega3 x := hC.1
  have hω4 : 0 < omega4 x := hC.2.1
  have hω5 : 0 < omega5 x := hC.2.2.1
  have hω35 : 1 < omega3 x * omega5 x := by
    refine Minimality.omega_prod_gt_one hω3 hω5 hω4 ?_
    have hD := hC.2.2.2
    unfold Delta24 at hD
    linarith [show omega3 x * omega5 x * omega4 x = omega3 x * omega4 x * omega5 x by ring]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- facet 0 (`012`)
    dsimp only [cp_wL]
    rw [inner_neg_left, inner_add_right, real_inner_smul_right,
      ← F.hN 0 (x 0) (x 1), ← F.hN 0 (x 6) (x 1),
      F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero]
    have hf6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    nlinarith
  · -- facet 1 (`016`) at wL
    dsimp only [cp_wL]
    rw [inner_neg_left, inner_add_right, real_inner_smul_right,
      ← F.hN 1 (x 0) (x 1), ← F.hN 1 (x 6) (x 1),
      F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    ring
  · -- facet 1 (`016`) at E1 = x 3 - x 6
    have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
    have e3 := fac_eval F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3
    rw [inner_neg_left, ← F.hN 1 (x 3) (x 6), F.zero 1 6 (by decide), sub_zero, e3]
    have hf2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    nlinarith
  · -- facet 2 (`025`)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e5 := fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e5
    have heq5 := T.eq5
    have h61 : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) =
        (oblX6 x 5 * omega5 x) * F.f 2 (x 1) := by
      linear_combination -e5 + F.f 2 (x 1) * heq5
    have hmul : oblX6 x 5 * ⟪-F.N 2, cp_wL x⟫ =
        (oblX6 x 5 * (omega3 x * omega5 x - 1)) * (-F.f 2 (x 1)) := by
      dsimp only [cp_wL]
      rw [inner_neg_left, inner_add_right, real_inner_smul_right,
        ← F.hN 2 (x 0) (x 1), ← F.hN 2 (x 6) (x 1), F.zero 2 0 (by decide)]
      linear_combination -omega3 x * h61
    have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have hpos : 0 < oblX6 x 5 * ⟪-F.N 2, cp_wL x⟫ := by
      rw [hmul]; exact mul_pos (mul_pos hc5 (sub_pos.mpr hω35)) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos hc5.le
  · -- facet 4 (`046`)
    dsimp only [cp_wL]
    rw [inner_add_right, real_inner_smul_right,
      ← F.hN 4 (x 0) (x 1), ← F.hN 4 (x 6) (x 1),
      F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    nlinarith

private lemma cp_rForm_of_depthOK {X : ZMod 4 → ℝ³} {w : ℝ³}
    (hdep : CpDepthOK ⟪X 0, w⟫ ⟪X 1, w⟫ ⟪X 2, w⟫ ⟪X 3, w⟫) :
    ∃ (i0 : ZMod 4) (L : ℕ), ∀ j : ZMod 4, 0 < ⟪rForm X i0 L j, w⟫ := by
  rcases hdep with ⟨h10, h21, h32, h03, hcr1, hcr2⟩
  set z0 := ⟪X 0, w⟫
  set z1 := ⟪X 1, w⟫
  set z2 := ⟪X 2, w⟫
  set z3 := ⟪X 3, w⟫
  rcases lt_or_gt_of_ne h10 with h10_lt | h01_lt
  · -- z1 < z0
    rcases lt_or_gt_of_ne h21 with h21_lt | h12_lt
    · -- z2 < z1 < z0
      rcases lt_or_gt_of_ne h32 with h32_lt | h23_lt
      · -- z3 < z2 < z1 < z0: i0 = 3, L = 1
        refine ⟨3, 1, fun j => ?_⟩
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith
        · change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith
        · change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith
        · change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith
      · -- z2 < z1 < z0 and z2 < z3
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · -- z2 < z1 < z0 < z3: i0 = 2, L = 1
          refine ⟨2, 1, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith
        · -- z2 < z3 < z0 and z2 < z1 < z0: i0 = 2, L = 2
          refine ⟨2, 2, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith
    · -- z1 < z0 and z1 < z2
      rcases lt_or_gt_of_ne h32 with h32_lt | h23_lt
      · -- z3 < z2
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · -- z1 < z0 < z3 < z2: i0 = 1, L = 1
          refine ⟨1, 1, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith
        · exact False.elim (hcr2 ⟨h10_lt, h12_lt, h32_lt, h30_lt⟩)
      · -- z1 < z2 < z3
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · -- z1 < z0 < z3 and z1 < z2 < z3: i0 = 1, L = 2
          refine ⟨1, 2, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith
        · -- z1 < z2 < z3 < z0: i0 = 1, L = 3
          refine ⟨1, 3, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 0 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith
  · -- z0 < z1
    rcases lt_or_gt_of_ne h21 with h21_lt | h12_lt
    · -- z0 < z1 and z2 < z1
      rcases lt_or_gt_of_ne h32 with h32_lt | h23_lt
      · -- z3 < z2 < z1 and z0 < z1
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · -- z0 < z3 < z2 < z1: i0 = 0, L = 1
          refine ⟨0, 1, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith
        · -- z3 < z0 < z1 and z3 < z2 < z1: i0 = 3, L = 2
          refine ⟨3, 2, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith
      · -- z0 < z1 and z2 < z3
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · exact False.elim (hcr1 ⟨h01_lt, h21_lt, h23_lt, h03_lt⟩)
        · -- z3 < z0 < z1 and z2 < z3: i0 = 2, L = 3
          refine ⟨2, 3, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith
    · -- z0 < z1 < z2
      rcases lt_or_gt_of_ne h32 with h32_lt | h23_lt
      · -- z0 < z1 < z2 and z3 < z2
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · -- z0 < z1 < z2 and z0 < z3 < z2: i0 = 0, L = 2
          refine ⟨0, 2, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith
        · -- z3 < z0 < z1 < z2: i0 = 3, L = 3
          refine ⟨3, 3, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 0 - X 3, w⟫; rw [inner_sub_left]; linarith
      · -- z0 < z1 < z2 < z3
        rcases lt_or_gt_of_ne h03 with h03_lt | h30_lt
        · -- z0 < z1 < z2 < z3: i0 = 0, L = 3
          refine ⟨0, 3, fun j => ?_⟩
          fin_cases j <;> dsimp only <;>
            (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
          · change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith
          · change 0 < ⟪X 3 - X 0, w⟫; rw [inner_sub_left]; linarith
        · exfalso; linarith

/-- **GP1 (`R4a` / `Theorem Cp236-Window`):** On `CbarIn x`, `oblX2 x 3 ≤ 1`, and `CpDepthOK`
for `[z_0, z_5, z_2, z_6]` at `cp_wL x`, `WallE_cellCp_t7_32_36 x F` fails. -/
theorem not_wallE_Cp_t7_of_R4a (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hb3 : oblX2 x 3 ≤ 1)
    (hdep : CpDepthOK ⟪x 0, cp_wL x⟫ ⟪x 5, cp_wL x⟫ ⟪x 2, cp_wL x⟫ ⟪x 6, cp_wL x⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3_pos : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  set W := wall_cellCp_t7_32_36 F
  set w0 := (1 - (1 - oblX2 x 3)) • W.E0 + (1 - oblX2 x 3) • W.E1
  have hw0 : w0 = oblX0 x 3 • cp_wL x := cp_w_eq F
  have ⟨hf0, ⟨hf1_0, hf1_1⟩, hf2, hf4⟩ := cp_fac_at_wL F hC
  have hfac_germ : GermAtE0 W.fac w0 W.E1 := by
    intro i; fin_cases i
    · left; change 0 < ⟪-F.N 0, w0⟫; rw [hw0, real_inner_smul_right]; exact mul_pos ha3 hf0
    · right; refine ⟨?_, ?_⟩
      · change ⟪-F.N 1, w0⟫ = 0; rw [hw0, real_inner_smul_right, hf1_0, mul_zero]
      · exact hf1_1
    · left; change 0 < ⟪-F.N 2, w0⟫; rw [hw0, real_inner_smul_right]; exact mul_pos ha3 hf2
    · left; change 0 < ⟪F.N 4, w0⟫; rw [hw0, real_inner_smul_right]; exact mul_pos ha3 hf4
  have hdep' : CpDepthOK ⟪x (cellC'.r 0), w0⟫ ⟪x (cellC'.r 1), w0⟫
      ⟪x (cellC'.r 2), w0⟫ ⟪x (cellC'.r 3), w0⟫ := by
    have hr0 : cellC'.r 0 = 0 := rfl
    have hr1 : cellC'.r 1 = 5 := rfl
    have hr2 : cellC'.r 2 = 2 := rfl
    have hr3 : cellC'.r 3 = 6 := rfl
    rw [hr0, hr1, hr2, hr3]
    simp only [hw0, real_inner_smul_right]
    rcases hdep with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun e => h1 (mul_left_cancel₀ ha3.ne' e),
      fun e => h2 (mul_left_cancel₀ ha3.ne' e),
      fun e => h3 (mul_left_cancel₀ ha3.ne' e),
      fun e => h4 (mul_left_cancel₀ ha3.ne' e), ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩
      exact h5 ⟨lt_of_mul_lt_mul_left a ha3.le, lt_of_mul_lt_mul_left b ha3.le,
        lt_of_mul_lt_mul_left c ha3.le, lt_of_mul_lt_mul_left d ha3.le⟩
    · rintro ⟨a, b, c, d⟩
      exact h6 ⟨lt_of_mul_lt_mul_left a ha3.le, lt_of_mul_lt_mul_left b ha3.le,
        lt_of_mul_lt_mul_left c ha3.le, lt_of_mul_lt_mul_left d ha3.le⟩
  obtain ⟨i0, L, hr⟩ := cp_rForm_of_depthOK (X := fun i => x (cellC'.r i)) hdep'
  have hr_germ : GermAtE0 (rForm (fun i => x (cellC'.r i)) i0 L) w0 W.E1 :=
    fun j => Or.inl (hr j)
  have hseg_sub := segLet_of_germ_E0 _ w0 W.E1 ((germAtE0_elim_iff _ _ _ _).2 ⟨hfac_germ, hr_germ⟩)
  rw [segLet_iff] at hseg_sub
  obtain ⟨s, hs0, hs1, hpos⟩ := hseg_sub
  have hseg : SegLet (Sum.elim W.fac (rForm (fun i => x (cellC'.r i)) i0 L)) W.E0 W.E1 := by
    rw [segLet_iff]
    refine ⟨(1 - s) * (1 - oblX2 x 3) + s, ?_, ?_, fun j => ?_⟩
    · nlinarith
    · nlinarith
    · have hcomb : (1 - ((1 - s) * (1 - oblX2 x 3) + s)) • W.E0 +
          ((1 - s) * (1 - oblX2 x 3) + s) • W.E1 = (1 - s) • w0 + s • W.E1 := by
        dsimp only [w0]; module
      rw [hcomb]; exact hpos j
  exact fun hW => hW.1 i0 L hseg

/-- **GP1 (`R4a` corollary on `CoreWallE`):** rules out `CoreWallE`. -/
theorem not_coreWallE_of_R4a (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hb3 : oblX2 x 3 ≤ 1)
    (hdep : CpDepthOK ⟪x 0, cp_wL x⟫ ⟪x 5, cp_wL x⟫ ⟪x 2, cp_wL x⟫ ⟪x 6, cp_wL x⟫) :
    ¬ CoreWallE x F :=
  fun hCW => not_wallE_Cp_t7_of_R4a F hC hb3 hdep hCW.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **GP1 (`R4b` at `E0 = x 3 - x 2`):** when `1 < oblX2 x 3`, `0 < ⟪-F.N 2, x 3 - x 2⟫`,
`0 < ⟪F.N 4, x 3 - x 2⟫`, and `CpDepthOK` at `E0 = x 3 - x 2`, `WallE_cellCp_t7_32_36 x F`
fails via `Germ-E0` (the other two facets `0` and `1` are automatically `> 0` at `E0`). -/
theorem not_wallE_Cp_t7_of_R4b_E0 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hf2 : 0 < ⟪-F.N 2, x 3 - x 2⟫) (hf4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hdep : CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫) :
    ¬ WallE_cellCp_t7_32_36 x F := by
  have T := type24OfFac F
  set W := wall_cellCp_t7_32_36 F
  have hf0 : 0 < ⟪-F.N 0, W.E0⟫ := by
    have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
    have e3 := fac_eval F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3
    change 0 < ⟪-F.N 0, x 3 - x 2⟫
    rw [inner_neg_left, ← F.hN 0 (x 3) (x 2), F.zero 0 2 (by decide), sub_zero, e3]
    nlinarith [F.neg 0 6 (by decide)]
  have hf1 : 0 < ⟪-F.N 1, W.E0⟫ := by
    have e3 := fac_eval F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3
    change 0 < ⟪-F.N 1, x 3 - x 2⟫
    rw [inner_neg_left, ← F.hN 1 (x 3) (x 2), e3]
    have hf2' : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    nlinarith
  have hfac : GermAtE0 W.fac W.E0 W.E1 := by
    intro i; fin_cases i
    · exact Or.inl hf0
    · exact Or.inl hf1
    · exact Or.inl hf2
    · exact Or.inl hf4
  have hdep' : CpDepthOK ⟪x (cellC'.r 0), W.E0⟫ ⟪x (cellC'.r 1), W.E0⟫
      ⟪x (cellC'.r 2), W.E0⟫ ⟪x (cellC'.r 3), W.E0⟫ := by
    have hr0 : cellC'.r 0 = 0 := rfl
    have hr1 : cellC'.r 1 = 5 := rfl
    have hr2 : cellC'.r 2 = 2 := rfl
    have hr3 : cellC'.r 3 = 6 := rfl
    rw [hr0, hr1, hr2, hr3]
    exact hdep
  obtain ⟨i0, L, hr⟩ := cp_rForm_of_depthOK (X := fun i => x (cellC'.r i)) hdep'
  exact not_wallE_of_germ_E0 F cellC' W _ hfac (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

/-- **GP1 (`R4` on `cellCp.t4_40_46`):** `Germ-E0` at `E0 = x 4 - x 0` (`⟪-F.N 0, E0⟫ > 0`
and `⟪F.N 7, E0⟫ > 0` are automatic on `0 < omega3 x` when `oblX0 x 4 < 1`? Wait:
`⟪-F.N 0, x 4 - x 0⟫ = c_4 * (-F.f 0 (x 6)) > 0` always; we state the exact `GermAtE0`
hypotheses for the remaining facets `(2, false)`, `(5, false)`, `(6, true)`, `(7, true)`). -/
theorem not_wallE_Cp_t4_of_R4 (F : S0xFac 9 s0x_S24 x)
    (hfac : GermAtE0 (wall_cellCp_t4_40_46 F).fac (wall_cellCp_t4_40_46 F).E0
      (wall_cellCp_t4_40_46 F).E1)
    (hr : ∃ (i0 : ZMod cellC'.k) (L : ℕ),
      GermAtE0 (rForm (fun i => x (cellC'.r i)) i0 L) (x 4 - x 0) (x 4 - x 6)) :
    ¬ WallE_cellCp_t4_40_46 x F :=
  not_wallE_of_germ_E0 F cellC' (wall_cellCp_t4_40_46 F) _ hfac (Or.inl hr)

/-- **GP1 (`R4` on `CoreWallE''` via `cellCp.t4_40_46`):** -/
theorem not_coreWallE''_of_Cp_t4 (F : S0xFac 9 s0x_S24 x)
    (hfac : GermAtE0 (wall_cellCp_t4_40_46 F).fac (wall_cellCp_t4_40_46 F).E0
      (wall_cellCp_t4_40_46 F).E1)
    (hr : ∃ (i0 : ZMod cellC'.k) (L : ℕ),
      GermAtE0 (rForm (fun i => x (cellC'.r i)) i0 L) (x 4 - x 0) (x 4 - x 6)) :
    ¬ CoreWallE'' x F :=
  fun hCW => not_wallE_Cp_t4_of_R4 F hfac hr hCW.1.2.2.2

/-! ## GP1 — Region `R5`: `cellB0.t3_30_50` and `cellB0.t3_30_40` -/

/-- **GP1 (`R5` on `cellB0.t3_30_50`):** `Germ-E0` at `E0 = x 3 - x 0` under `0 < omega3 x`,
`oblX0 x 3 < 1`, `0 < ⟪F.N 8, x 3 - x 0⟫`, and `rForm` via `GermAtE0`. -/
theorem not_wallE_B0_t3_30_50_of_R5 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha3 : oblX0 x 3 < 1) (h8 : 0 < ⟪F.N 8, x 3 - x 0⟫)
    (hr : ∃ (i0 : ZMod cellB0.k) (L : ℕ),
      GermAtE0 (rForm (fun i => x (cellB0.r i)) i0 L) (x 3 - x 0) (x 5 - x 0)) :
    ¬ WallE_cellB0_t3_30_50 x F := by
  have T := type24OfFac F
  have h5 : 0 < ⟪F.N 5, x 3 - x 0⟫ := by
    have e3 := fac_eval F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3
    rw [← F.hN 5 (x 3) (x 0), e3]
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    nlinarith
  have h7 : 0 < ⟪F.N 7, x 3 - x 0⟫ := by
    have ha3' : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have e3 := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
    have heq3 := T.eq3
    have hmul : oblX0 x 3 * F.f 7 (x 0) = (oblX0 x 3 * (1 + omega3 x)) * F.f 7 (x 1) := by
      linear_combination -e3 + F.f 7 (x 1) * heq3
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have h1w : 0 < 1 + omega3 x := by linarith
    have hf0 : F.f 7 (x 0) < 0 := by
      have hn : oblX0 x 3 * F.f 7 (x 0) < 0 := by
        rw [hmul]; exact mul_neg_of_pos_of_neg (mul_pos ha3' h1w) hf1
      exact neg_of_mul_neg_right hn ha3'.le
    rw [← F.hN 7 (x 3) (x 0), F.zero 7 3 (by decide)]
    linarith
  have hfac : GermAtE0 (wall_cellB0_t3_30_50 F).fac (wall_cellB0_t3_30_50 F).E0
      (wall_cellB0_t3_30_50 F).E1 := by
    intro i; fin_cases i
    · exact Or.inl h5
    · exact Or.inl h7
    · exact Or.inl h8
  exact not_wallE_of_germ_E0 F cellB0 (wall_cellB0_t3_30_50 F) _ hfac (Or.inl hr)

/-- **GP1 (`R5` on `CoreWallE''` via `cellB0.t3_30_50`):** -/
theorem not_coreWallE''_of_R5_30_50 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha3 : oblX0 x 3 < 1) (h8 : 0 < ⟪F.N 8, x 3 - x 0⟫)
    (hr : ∃ (i0 : ZMod cellB0.k) (L : ℕ),
      GermAtE0 (rForm (fun i => x (cellB0.r i)) i0 L) (x 3 - x 0) (x 5 - x 0)) :
    ¬ CoreWallE'' x F :=
  fun hCW => not_wallE_B0_t3_30_50_of_R5 F hω3 ha3 h8 hr hCW.1.2.1

/-- **GP1 (`R5` on `cellB0.t3_30_40`):** `Germ-E0` at `E0 = x 3 - x 0` under `0 < omega3 x`,
`oblX0 x 3 < 1`, `0 < ⟪F.N 6, x 3 - x 0⟫`, and `rForm` via `GermAtE0`. -/
theorem not_wallE_B0_t3_30_40_of_R5 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha3 : oblX0 x 3 < 1) (h6 : 0 < ⟪F.N 6, x 3 - x 0⟫)
    (hr : ∃ (i0 : ZMod cellB0.k) (L : ℕ),
      GermAtE0 (rForm (fun i => x (cellB0.r i)) i0 L) (x 3 - x 0) (x 4 - x 0)) :
    ¬ WallE_cellB0_t3_30_40 x F := by
  have T := type24OfFac F
  have h5 : 0 < ⟪F.N 5, x 3 - x 0⟫ := by
    have e3 := fac_eval F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3
    rw [← F.hN 5 (x 3) (x 0), e3]
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    nlinarith
  have h7 : 0 < ⟪F.N 7, x 3 - x 0⟫ := by
    have ha3' : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have e3 := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
    have heq3 := T.eq3
    have hmul : oblX0 x 3 * F.f 7 (x 0) = (oblX0 x 3 * (1 + omega3 x)) * F.f 7 (x 1) := by
      linear_combination -e3 + F.f 7 (x 1) * heq3
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have h1w : 0 < 1 + omega3 x := by linarith
    have hf0 : F.f 7 (x 0) < 0 := by
      have hn : oblX0 x 3 * F.f 7 (x 0) < 0 := by
        rw [hmul]; exact mul_neg_of_pos_of_neg (mul_pos ha3' h1w) hf1
      exact neg_of_mul_neg_right hn ha3'.le
    rw [← F.hN 7 (x 3) (x 0), F.zero 7 3 (by decide)]
    linarith
  have hfac : GermAtE0 (wall_cellB0_t3_30_40 F).fac (wall_cellB0_t3_30_40 F).E0
      (wall_cellB0_t3_30_40 F).E1 := by
    intro i; fin_cases i
    · exact Or.inl h5
    · exact Or.inl h6
    · exact Or.inl h7
  exact not_wallE_of_germ_E0 F cellB0 (wall_cellB0_t3_30_40 F) _ hfac (Or.inl hr)

/-- **GP1 (`R5` on `CoreWallE''` via `cellB0.t3_30_40`):** -/
theorem not_coreWallE''_of_R5_30_40 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha3 : oblX0 x 3 < 1) (h6 : 0 < ⟪F.N 6, x 3 - x 0⟫)
    (hr : ∃ (i0 : ZMod cellB0.k) (L : ℕ),
      GermAtE0 (rForm (fun i => x (cellB0.r i)) i0 L) (x 3 - x 0) (x 4 - x 0)) :
    ¬ CoreWallE'' x F :=
  fun hCW => not_wallE_B0_t3_30_40_of_R5 F hω3 ha3 h6 hr hCW.1.2.2.1

/-! ## Explicit rational satisfiability examples -/

/-- Satisfiability of `R4a` (`Theorem Cp236-Window`): `0 < omega3 x`, `1 < omega3 x * omega5 x`,
`oblX2 x 3 ≤ 1`, and `CpDepthOK` on `[z_0, z_5, z_2, z_6]` at `cp_wL x`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      0 < omega3 x ∧ 1 < omega3 x * omega5 x ∧ oblX2 x 3 ≤ 1 ∧
      CpDepthOK ⟪x 0, cp_wL x⟫ ⟪x 5, cp_wL x⟫ ⟪x 2, cp_wL x⟫ ⟪x 6, cp_wL x⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6,
    (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (1 : ℝ) • e6,
    (1/4 : ℝ) • e0 + (3/2 : ℝ) • e2 + (1/4 : ℝ) • e6, e6]
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hx3 : x 3 - x 1 = (1/2 : ℝ) • e0 + (1/2 : ℝ) • e2 + (3/2 : ℝ) • e6 := by simp [x]
  have hx5 : x 5 - x 1 = (1/4 : ℝ) • e0 + (3/2 : ℝ) • e2 + (1/4 : ℝ) • e6 := by simp [x]
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6]; simp [det3_expand, e0, e2, e6]
  have hlin : ∀ v : Fin 7, ∀ a b c : ℝ, x v - x 1 = a • e0 + b • e2 + c • e6 →
      oblX0 x v = a ∧ oblX2 x v = b ∧ oblX6 x v = c := by
    intro v a b c hu
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [oblX0, oblX2, oblX6, det24, vol3, hx0, hx2, hx6, hu, e0, e2, e6,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
  have h3 := hlin 3 (1/2) (1/2) (3/2) hx3
  have h5 := hlin 5 (1/4) (3/2) (1/4) hx5
  have hω3 : omega3 x = 2 := by
    unfold omega3; rw [h3.1, h3.2.1, h3.2.2]; norm_num
  have hω5 : omega5 x = 3 := by
    unfold omega5; rw [h5.1, h5.2.1, h5.2.2]; norm_num
  have hwL : cp_wL x = !₂[1, 0, 2] := by
    dsimp only [cp_wL]; rw [hx0, hx6, hω3]
    ext i; fin_cases i <;> simp [e0, e6]
  refine ⟨x, by rw [hdet]; norm_num, by rw [hω3]; norm_num, by rw [hω3, hω5]; norm_num,
    by rw [h3.2.1]; norm_num, ?_⟩
  have hz0 : ⟪x 0, cp_wL x⟫ = 1 := by
    rw [hwL]; simp [x, Fin.sum_univ_three, e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hz5 : ⟪x 5, cp_wL x⟫ = 3/4 := by
    rw [hwL]; simp [x, Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]; norm_num
  have hz2 : ⟪x 2, cp_wL x⟫ = 0 := by
    rw [hwL]; simp [x, Fin.sum_univ_three, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hz6 : ⟪x 6, cp_wL x⟫ = 2 := by
    rw [hwL]; simp [x, Fin.sum_univ_three, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hz0, hz5, hz2, hz6]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> intro h <;> linarith

end Minimality.T24.Cell
