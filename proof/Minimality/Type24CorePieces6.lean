module

public import Minimality.Type24CorePieces2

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

private lemma wallE_B0t3_30_40_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellB0_t3_30_40 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_B0t3_30_50_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellB0_t3_30_50 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_Cpt4_40_46_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellCp_t4_40_46 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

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

/-! ## GP1 — Region `R5`: `cellB0.t3_30_50` and `cellB0.t3_30_40` -/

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
