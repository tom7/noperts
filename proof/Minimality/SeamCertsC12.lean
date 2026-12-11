module

public import Minimality.SeamCerts3

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace Minimality.Seam321

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311
  Minimality.Seam316

/-! ### Part 0: the row C12346 in the H-basis -/

section vec3
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

include hv1 hv2 hv3 h13 in
theorem vec_G12 :
    fDl p q r d e f ^ 2 * ⟪E1, E2⟫ = -((d + f - 1) * e) * ⟪v1, v1⟫
      + (e * fL1 p r d f - (d + f - 1) * fL2 p q d e) * ⟪v1, v2⟫
      + fL1 p r d f * fL2 p q d e * ⟪v2, v2⟫
      + (-((p + r) * (q - 1))) * ⟪v3, v3⟫
      + ((p + r) * fL2 p q d e - (q - 1) * fL1 p r d f) * ⟪v2, v3⟫ := by
  have t1 : fDl p q r d e f • E1 = (-(d + f - 1)) • v1 + fL1 p r d f • v2 + (p + r) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL1; module
  have t2 : fDl p q r d e f • E2 = e • v1 + fL2 p q d e • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL2; module
  have k : ⟪fDl p q r d e f • E1, fDl p q r d e f • E2⟫
      = fDl p q r d e f * fDl p q r d e f * ⟪E1, E2⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have c := inner_comb v1 v2 v3 (-(d + f - 1)) (fL1 p r d f) (p + r) e (fL2 p q d e) (-(q - 1))
  rw [← t1, ← t2, k] at c
  linear_combination c + ((-(d + f - 1)) * (-(q - 1)) + (p + r) * e) * h13
end vec3

/-- The row `Δ² C12346 = -F1 Δ² G02 + (F1 - F0) Δ² G12` in the `H`-basis. -/
noncomputable def zC12 (D : P1Data) (F0 F1 : ℝ) : ZRow where
  z11 := -(F1 * D.e ^ 2 + (F1 - F0) * D.e * sdf D)
  z22 := -F1 * D.L0 * D.L2 + (F1 - F0) * sL1 D * D.L2
  z33 := -(F1 * D.q1 ^ 2 + (F1 - F0) * spr D * D.q1)
  z12 := -F1 * (D.L0 + D.L2) * D.e + (F1 - F0) * (D.e * sL1 D - sdf D * D.L2)
  z23 := F1 * (D.L0 + D.L2) * D.q1 + (F1 - F0) * (spr D * D.L2 - D.q1 * sL1 D)

theorem rowC12 {x : Fin 7 → ℝ³} {p q r d e f s t α β F0 F1 : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (h : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫) :
    0 ≤ (zC12 (ofFrame p q r d e f s t β α) F0 F1).z11 * ⟪x 3 - x 2, x 3 - x 2⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z22 * ⟪x 0 - x 6, x 0 - x 6⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z33 * ⟪x 5 - x 0, x 5 - x 0⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z12 * ⟪x 3 - x 2, x 0 - x 6⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z23 * ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have vOB := vec_OB _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  have vG := vec_G12 _ _ _ _ _ _ _ _ _ _ _ _ S.hv1 S.hv2 S.hv3 S.h13
  rw [← fL0_eq p q r d e f] at vOB
  have key : fDl p q r d e f ^ 2 * (-F1 * ⟪x 0 - x 1, x 6 - x 1⟫
      + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫) =
      (zC12 (ofFrame p q r d e f s t β α) F0 F1).z11 * ⟪x 3 - x 2, x 3 - x 2⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z22 * ⟪x 0 - x 6, x 0 - x 6⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z33 * ⟪x 5 - x 0, x 5 - x 0⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z12 * ⟪x 3 - x 2, x 0 - x 6⟫
      + (zC12 (ofFrame p q r d e f s t β α) F0 F1).z23 * ⟪x 0 - x 6, x 5 - x 0⟫ := by
    simp only [zC12, ofFrame, P1Data.L0, sdf, sL1, spr]
    rw [← fL0_eq p q r d e f]
    linear_combination (-F1) * vOB + (F1 - F0) * vG
  rw [← key]
  exact mul_nonneg (sq_nonneg _) h

/-! ### Part 1: pattern `{h5, ha5, h21, OB02, C12346, H33}` at view 34, fact `z2 < z0` -/

noncomputable def y6phi (D : P1Data) (Z : ZRow) : ℝ :=
  D.α ^ 2 * Z.z11 + D.α * D.β * Z.z12 + D.β ^ 2 * Z.z22
noncomputable def y6kO (D : P1Data) : ℝ := sa1 D * x5kap D
noncomputable def y6kC (D : P1Data) (Z : ZRow) : ℝ := -(y6phi D Z) / (D.β * sKf D)
noncomputable def y6AO (D : P1Data) : ℝ := -(D.L0 * D.L2) - sL1 D * y6kO D
noncomputable def y6AC (D : P1Data) (Z : ZRow) : ℝ := Z.z22 - sL1 D * y6kC D Z
noncomputable def y6det (D : P1Data) (Z : ZRow) : ℝ :=
  -(D.e ^ 2) * y6AC D Z - Z.z11 * y6AO D
noncomputable def y6O (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T11 * y6AC D Z - Z.z11 * (x5W D).T22) / y6det D Z
noncomputable def y6C (D : P1Data) (Z : ZRow) : ℝ :=
  (-(D.e ^ 2) * (x5W D).T22 - y6AO D * (x5W D).T11) / y6det D Z
noncomputable def y6m21 (D : P1Data) (Z : ZRow) : ℝ := y6kO D * y6O D Z + y6kC D Z * y6C D Z
noncomputable def y6mha (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T23 - Z.z23 * y6C D Z + spr D * y6m21 D Z - (D.L0 + D.L2) * D.q1 * y6O D Z) / D.c3
noncomputable def y6mH (D : P1Data) (Z : ZRow) : ℝ :=
  (x5W D).T33 - Z.z33 * y6C D Z - (D.d0 - D.dl) * y6mha D Z + D.q1 ^ 2 * y6O D Z

/-- Sign literals of the pattern `{h5, ha5, h21, OB02, Z, H33}`. -/
def Y6Lits (D : P1Data) (Z : ZRow) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKf D ∧ y6det D Z ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ y6O D Z ∧ 0 ≤ y6C D Z ∧
    0 ≤ y6mha D Z ∧ 0 ≤ y6m21 D Z ∧ 0 < y6mH D Z

theorem y6_slots (D : P1Data) (Z : ZRow) (hα : D.α ≠ 0) (hβ : D.β ≠ 0) (hKf : sKf D ≠ 0)
    (hdet : y6det D Z ≠ 0) (hc3 : D.c3 ≠ 0) :
    (x5W D).T11 = Z.z11 * y6C D Z + (-(D.e ^ 2)) * y6O D Z ∧
    (x5W D).T22 = Z.z22 * y6C D Z + (-sL1 D) * y6m21 D Z + (-(D.L0 * D.L2)) * y6O D Z ∧
    (x5W D).T33 = Z.z33 * y6C D Z + (D.d0 - D.dl) * y6mha D Z + (-(D.q1 ^ 2)) * y6O D Z
      + y6mH D Z ∧
    (x5W D).T12 = Z.z12 * y6C D Z + sdf D * y6m21 D Z + (-((D.L0 + D.L2) * D.e)) * y6O D Z ∧
    (x5W D).T23 = Z.z23 * y6C D Z + D.c3 * y6mha D Z + (-spr D) * y6m21 D Z
      + ((D.L0 + D.L2) * D.q1) * y6O D Z := by
  have E1 : y6det D Z * y6O D Z = (x5W D).T11 * y6AC D Z - Z.z11 * (x5W D).T22 := by
    unfold y6O; field_simp
  have E2 : y6det D Z * y6C D Z = -(D.e ^ 2) * (x5W D).T22 - y6AO D * (x5W D).T11 := by
    unfold y6C; field_simp
  have G1 : -(D.e ^ 2) * y6O D Z + Z.z11 * y6C D Z = (x5W D).T11 := by
    apply mul_left_cancel₀ hdet
    unfold y6det at E1 E2 ⊢
    linear_combination (-(D.e ^ 2)) * E1 + Z.z11 * E2
  have G2 : y6AO D * y6O D Z + y6AC D Z * y6C D Z = (x5W D).T22 := by
    apply mul_left_cancel₀ hdet
    unfold y6det at E1 E2 ⊢
    linear_combination y6AO D * E1 + y6AC D Z * E2
  have F5 : x5kap D * (D.β * sKf D) = sKe D := by unfold x5kap; field_simp
  have F5O : y6kO D * (D.β * sKf D) = sa1 D * sKe D := by
    unfold y6kO; linear_combination sa1 D * F5
  have F5C : y6kC D Z * (D.β * sKf D) = -(y6phi D Z) := by
    unfold y6kC; field_simp
  have F23 : D.c3 * y6mha D Z = (x5W D).T23 - Z.z23 * y6C D Z + spr D * y6m21 D Z
      - (D.L0 + D.L2) * D.q1 * y6O D Z := by
    unfold y6mha; field_simp
  have s11 : (x5W D).T11 = Z.z11 * y6C D Z + (-(D.e ^ 2)) * y6O D Z := by
    linear_combination (-1) * G1
  have s22 : (x5W D).T22 = Z.z22 * y6C D Z + (-sL1 D) * y6m21 D Z + (-(D.L0 * D.L2)) * y6O D Z := by
    unfold y6m21; unfold y6AO y6AC at G2
    linear_combination (-1) * G2
  have s33 : (x5W D).T33 = Z.z33 * y6C D Z + (D.d0 - D.dl) * y6mha D Z + (-(D.q1 ^ 2)) * y6O D Z
      + y6mH D Z := by
    unfold y6mH; ring
  have s23 : (x5W D).T23 = Z.z23 * y6C D Z + D.c3 * y6mha D Z + (-spr D) * y6m21 D Z
      + ((D.L0 + D.L2) * D.q1) * y6O D Z := by
    linear_combination (-1) * F23
  refine ⟨s11, s22, s33, ?_, s23⟩
  have hTW : D.α ^ 2 * (x5W D).T11 + D.α * D.β * (x5W D).T12 + D.β ^ 2 * (x5W D).T22 = 0 := by
    simp only [x5W, P1Data.T11, P1Data.T12, P1Data.T22]; ring
  apply mul_left_cancel₀ (mul_ne_zero hα hβ)
  have s22' := s22
  unfold y6m21 at s22' ⊢
  simp only [sa1, sKe, sKf, y6phi, P1Data.L0] at F5O F5C s11 s22' ⊢
  linear_combination hTW - D.α ^ 2 * s11 - D.β ^ 2 * s22' - y6O D Z * F5O - y6C D Z * F5C

theorem y6_pos (D : P1Data) (Z : ZRow) (hα : 0 < D.α) (hβ : 0 < D.β) (hL : Y6Lits D Z)
    (H11 H22 H33 H12 H23 : ℝ)
    (rZ : 0 ≤ Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r21 : 0 ≤ sdf D * H12 - sL1 D * H22 - spr D * H23)
    (rOB : 0 ≤ -(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
    (rH : 0 < H33) :
    0 < TfS (x5W D) H11 H22 H33 H12 H23 := by
  obtain ⟨hdl, hdd, hKf, hdet, hc3, hO, hC, hha, h21, hH⟩ := hL
  obtain ⟨s1, s2, s3, s4, s5⟩ := y6_slots D Z hα.ne' hβ.ne' hKf.ne' hdet hc3
  have key : TfS (x5W D) H11 H22 H33 H12 H23 =
      y6C D Z * (Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23)
      + y6mha D Z * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + y6m21 D Z * (sdf D * H12 - sL1 D * H22 - spr D * H23)
      + y6O D Z * (-(D.e ^ 2 * H11 + D.q1 ^ 2 * H33 + (D.L0 + D.L2) * D.e * H12
          + D.L0 * D.L2 * H22 - (D.L0 + D.L2) * D.q1 * H23))
      + y6mH D Z * H33 := by
    unfold TfS
    linear_combination H11 * s1 + H22 * s2 + H33 * s3 + H12 * s4 + H23 * s5
  rw [key]
  linarith [mul_nonneg hC rZ, mul_nonneg hha rha, mul_nonneg h21 r21, mul_nonneg hO rOB,
    mul_pos hH rH]

theorem seam34_y6_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ} (Z : ZRow)
    (S : SeamFacts x p q r d e f s t α β) (hα : 0 < α) (hβ : 0 < β)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (rZ : 0 ≤ Z.z11 * ⟪x 3 - x 2, x 3 - x 2⟫ + Z.z22 * ⟪x 0 - x 6, x 0 - x 6⟫
      + Z.z33 * ⟪x 5 - x 0, x 5 - x 0⟫ + Z.z12 * ⟪x 3 - x 2, x 0 - x 6⟫
      + Z.z23 * ⟪x 0 - x 6, x 5 - x 0⟫)
    (hH : 0 < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hL : Y6Lits (ofFrame p q r d e f s t β α) Z) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  have hΔ : 0 < fDl p q r d e f := hL.1
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have key := y6_pos (ofFrame p q r d e f s t β α) Z hα hβ hL
    ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
    ⟪x 0 - x 6, x 5 - x 0⟫ rZ
    (by simp only [ofFrame]; linarith)
    (by
      have := row21 S hΔ h21
      simp only [ofFrame, sdf, sL1, spr, P1Data.L0, fL0_eq]; linarith)
    (by simp only [ofFrame, P1Data.L0, fL0_eq]; linarith)
    hH
  have hz' := z_eq_Tf S
  have hsplit : ⟪x 0 - x 2, x 4 - x 3⟫ = ⟪x 6 - x 2, x 4 - x 3⟫ + ⟪x 0 - x 6, x 4 - x 3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have h : 0 < fDl p q r d e f * ⟪x 0 - x 2, x 4 - x 3⟫ := by
    have e1 : fDl p q r d e f * ⟪x 0 - x 2, x 4 - x 3⟫ =
        TfS (x5W (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
          ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
          ⟪x 0 - x 6, x 5 - x 0⟫ := by
      rw [hsplit, mul_add, hz', v0_eq S]
      simp only [TfS, x5W, P1Data.Tf, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12,
        P1Data.T23, ofFrame, fDl]
      ring
    rw [e1]; exact key
  have : 0 < ⟪x 0 - x 2, x 4 - x 3⟫ := by
    by_contra hc; push Not at hc
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ.le hc))
  rw [inner_sub_left] at this; linarith

/-- Positivity literals of the C12346 certificates (all simple facts of the frame data). -/
def C12Pos (D : P1Data) (F0 F1 : ℝ) : Prop :=
  0 < F0 ∧ F0 ≤ F1 ∧ 0 < D.e ∧ 0 < sdf D ∧ 0 < D.q1 ∧ 0 < spr D ∧ 0 < D.t ∧ 0 < D.dl ∧
    D.dl < D.d0

theorem phi_zC12 (D : P1Data) (F0 F1 : ℝ) :
    y6phi D (zC12 D F0 F1) = -(F1 * sa1 D + (F1 - F0) * sKf D) * sKe D := by
  simp only [y6phi, zC12, sa1, sKe, sKf, P1Data.L0]; ring

theorem y6_m21_nonneg (D : P1Data) (F0 F1 : ℝ) (hP : C12Pos D F0 F1) (hβ : 0 < D.β)
    (hKf : 0 < sKf D) (hKe : 0 < sKe D) (ha1 : 0 < sa1 D)
    (hO : 0 ≤ y6O D (zC12 D F0 F1)) (hC : 0 ≤ y6C D (zC12 D F0 F1)) :
    0 ≤ y6m21 D (zC12 D F0 F1) := by
  obtain ⟨hF0, hF, -⟩ := hP
  have hF1 : 0 < F1 := lt_of_lt_of_le hF0 hF
  have hk : 0 < x5kap D := div_pos hKe (mul_pos hβ hKf)
  have hkO : 0 ≤ y6kO D := (mul_pos ha1 hk).le
  have hkC : 0 ≤ y6kC D (zC12 D F0 F1) := by
    unfold y6kC; rw [phi_zC12]
    apply div_nonneg _ (mul_pos hβ hKf).le
    have : 0 ≤ (F1 * sa1 D + (F1 - F0) * sKf D) * sKe D :=
      mul_nonneg (add_nonneg (mul_nonneg hF1.le ha1.le)
        (mul_nonneg (sub_nonneg.2 hF) hKf.le)) hKe.le
    linarith
  unfold y6m21
  exact add_nonneg (mul_nonneg hkO hO) (mul_nonneg hkC hC)

set_option maxHeartbeats 1600000 in
/-- **T6** (view 34, fact `z2 < z0`, case A'): pattern `{h5, ha5, h21, OB02, C12346, H33}`.
The row `C12346` enters as the hypothesis `hC12`
(`0 ≤ -F1 G02 + (F1 - F0) G12`, frame Gram entries). -/
theorem seam34_z2_lt_z0_C12 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t F0 F1 : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hC12 : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      C12Pos (D53 x s t β α) F0 F1 ∧ 0 < sKf (D53 x s t β α) ∧ 0 < sKe (D53 x s t β α) ∧
        0 < sa1 (D53 x s t β α) ∧ y6det (D53 x s t β α) (zC12 (D53 x s t β α) F0 F1) ≠ 0 ∧
        (D53 x s t β α).c3 ≠ 0 ∧ 0 ≤ y6O (D53 x s t β α) (zC12 (D53 x s t β α) F0 F1) ∧
        0 ≤ y6C (D53 x s t β α) (zC12 (D53 x s t β α) F0 F1) ∧
        0 ≤ y6mha (D53 x s t β α) (zC12 (D53 x s t β α) F0 F1) ∧
        0 < y6mH (D53 x s t β α) (zC12 (D53 x s t β α) F0 F1)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  obtain ⟨hP, hKf, hKe, ha1, hdet, hc3, hOO, hCC, hha, hHH⟩ := lits α β hq
  have hx := EdgeViewLink.inj_of_fac24 F
  have n50 : x 5 - x 0 ≠ 0 :=
    sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  have hH := real_inner_self_pos.2 n50
  have hP' := hP
  obtain ⟨hF0, hFF, he, hsdf, hq1, hspr, ht, hdl, hdd⟩ := hP'
  refine seam34_y6_aux _ S hα hβ ha5 h21 (rowC12 S hC12) hH ?_
  exact ⟨hdl, hdd, hKf, hdet, hc3, hOO, hCC, hha,
    y6_m21_nonneg _ F0 F1 hP hβ hKf hKe ha1 hOO hCC, hHH⟩

/-! ### Part 2: case B is empty under C12346 -/

noncomputable def b7mB (D : P1Data) (Z : ZRow) : ℝ := -Z.z11 / ((D.s - 1) * D.β ^ 2)
noncomputable def b7mha (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t * b7mB D Z - Z.z33) / (D.d0 - D.dl)
noncomputable def b7M22 (D : P1Data) (Z : ZRow) : ℝ :=
  Z.z22 + b7mB D Z * ((D.s - 1) * D.α ^ 2)
noncomputable def b7M23 (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t - D.s + 1) * D.α * b7mB D Z - D.c3 * b7mha D Z - Z.z23
noncomputable def b7H23s (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t * b7M22 D Z - (D.s - 1) * D.α * b7M23 D Z) / ((D.s - 1) * D.α)
/-- Branch 2b multipliers (`mu_21 = 0`). -/
noncomputable def b7m43b (D : P1Data) (Z : ZRow) : ℝ := b7M22 D Z / ((D.s - 1) * D.α)
noncomputable def b7m56b (D : P1Data) (Z : ZRow) : ℝ := -b7H23s D Z
noncomputable def b7m60b (D : P1Data) (Z : ZRow) : ℝ :=
  -(Z.z12 - 2 * b7mB D Z * ((D.s - 1) * D.α * D.β) + b7m43b D Z * ((D.s - 1) * D.β))
/-- Branch 2a multipliers (`mu_56 = 0`). -/
noncomputable def b7DP (D : P1Data) : ℝ := (D.s - 1) * D.α * spr D + D.t * sL1 D
noncomputable def b7m21a (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t * b7M22 D Z - (D.s - 1) * D.α * b7M23 D Z) / b7DP D
noncomputable def b7m43a (D : P1Data) (Z : ZRow) : ℝ :=
  (spr D * b7M22 D Z + sL1 D * b7M23 D Z) / b7DP D
noncomputable def b7m60a (D : P1Data) (Z : ZRow) : ℝ :=
  -(Z.z12 - 2 * b7mB D Z * ((D.s - 1) * D.α * D.β) + b7m43a D Z * ((D.s - 1) * D.β)
    + b7m21a D Z * sdf D)

theorem caseB_core (D : P1Data) (Z : ZRow) (H11 H22 H33 H12 H23 mB mha m43 m60 m21 m56 : ℝ)
    (e11 : Z.z11 + mB * ((D.s - 1) * D.β ^ 2) = 0)
    (e22 : Z.z22 + mB * ((D.s - 1) * D.α ^ 2) - m43 * ((D.s - 1) * D.α) - m21 * sL1 D = 0)
    (e33 : Z.z33 - mB * D.t + mha * (D.d0 - D.dl) = 0)
    (e12 : Z.z12 - 2 * mB * ((D.s - 1) * D.α * D.β) + m43 * ((D.s - 1) * D.β) + m60
      + m21 * sdf D = 0)
    (e23 : Z.z23 - mB * ((D.t - D.s + 1) * D.α) + mha * D.c3 + m43 * D.t + m56
      - m21 * spr D = 0)
    (rZ : 0 ≤ Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23)
    (rB : 0 ≤ (D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
      + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
    (rha : 0 ≤ D.c3 * H23 + (D.d0 - D.dl) * H33)
    (r43 : 0 ≤ (D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
    (r60 : 0 < H12) (r21 : 0 ≤ sdf D * H12 - sL1 D * H22 - spr D * H23) (r56 : 0 ≤ H23)
    (hB : 0 ≤ mB) (hha : 0 ≤ mha) (h43 : 0 ≤ m43) (h60 : 0 < m60) (h21 : 0 ≤ m21)
    (h56 : 0 ≤ m56) : False := by
  have hsum : (Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23)
      + mB * ((D.s - 1) * D.β ^ 2 * H11 - 2 * (D.s - 1) * D.α * D.β * H12
        + (D.s - 1) * D.α ^ 2 * H22 - (D.t - D.s + 1) * D.α * H23 - D.t * H33)
      + mha * (D.c3 * H23 + (D.d0 - D.dl) * H33)
      + m43 * ((D.s - 1) * D.β * H12 - (D.s - 1) * D.α * H22 + D.t * H23)
      + m60 * H12 + m21 * (sdf D * H12 - sL1 D * H22 - spr D * H23) + m56 * H23 = 0 := by
    linear_combination H11 * e11 + H22 * e22 + H33 * e33 + H12 * e12 + H23 * e23
  nlinarith [mul_nonneg hB rB, mul_nonneg hha rha, mul_nonneg h43 r43, mul_pos h60 r60,
    mul_nonneg h21 r21, mul_nonneg h56 r56]

theorem b7_atoms (D : P1Data) (Z : ZRow) (hs : D.s - 1 ≠ 0) (hα : D.α ≠ 0) (hβ : D.β ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) :
    b7mB D Z * ((D.s - 1) * D.β ^ 2) = -Z.z11 ∧
    b7mha D Z * (D.d0 - D.dl) = D.t * b7mB D Z - Z.z33 ∧
    b7H23s D Z * ((D.s - 1) * D.α) = D.t * b7M22 D Z - (D.s - 1) * D.α * b7M23 D Z ∧
    b7m43b D Z * ((D.s - 1) * D.α) = b7M22 D Z := by
  have hg : (D.s - 1) * D.α ≠ 0 := mul_ne_zero hs hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold b7mB; field_simp
  · unfold b7mha; field_simp
  · unfold b7H23s; field_simp
  · unfold b7m43b; field_simp

theorem b7_slots_b (D : P1Data) (Z : ZRow) (hs : D.s - 1 ≠ 0) (hα : D.α ≠ 0) (hβ : D.β ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) :
    Z.z11 + b7mB D Z * ((D.s - 1) * D.β ^ 2) = 0 ∧
    Z.z22 + b7mB D Z * ((D.s - 1) * D.α ^ 2) - b7m43b D Z * ((D.s - 1) * D.α)
      - 0 * sL1 D = 0 ∧
    Z.z33 - b7mB D Z * D.t + b7mha D Z * (D.d0 - D.dl) = 0 ∧
    Z.z12 - 2 * b7mB D Z * ((D.s - 1) * D.α * D.β) + b7m43b D Z * ((D.s - 1) * D.β)
      + b7m60b D Z + 0 * sdf D = 0 ∧
    Z.z23 - b7mB D Z * ((D.t - D.s + 1) * D.α) + b7mha D Z * D.c3 + b7m43b D Z * D.t
      + b7m56b D Z - 0 * spr D = 0 := by
  obtain ⟨A1, A2, A3, A4⟩ := b7_atoms D Z hs hα hβ hd
  have hg : (D.s - 1) * D.α ≠ 0 := mul_ne_zero hs hα
  refine ⟨by linear_combination A1, ?_, by linear_combination A2, ?_, ?_⟩
  · unfold b7M22 at A4; linear_combination -A4
  · unfold b7m60b; ring
  · apply mul_left_cancel₀ hg
    unfold b7m56b
    have hM23 : b7M23 D Z = (D.t - D.s + 1) * D.α * b7mB D Z - D.c3 * b7mha D Z - Z.z23 := rfl
    linear_combination ((D.s - 1) * D.α) * hM23 + D.t * A4 - A3

theorem b7_slots_a (D : P1Data) (Z : ZRow) (hs : D.s - 1 ≠ 0) (hα : D.α ≠ 0) (hβ : D.β ≠ 0)
    (hd : D.d0 - D.dl ≠ 0) (hDP : b7DP D ≠ 0) :
    Z.z11 + b7mB D Z * ((D.s - 1) * D.β ^ 2) = 0 ∧
    Z.z22 + b7mB D Z * ((D.s - 1) * D.α ^ 2) - b7m43a D Z * ((D.s - 1) * D.α)
      - b7m21a D Z * sL1 D = 0 ∧
    Z.z33 - b7mB D Z * D.t + b7mha D Z * (D.d0 - D.dl) = 0 ∧
    Z.z12 - 2 * b7mB D Z * ((D.s - 1) * D.α * D.β) + b7m43a D Z * ((D.s - 1) * D.β)
      + b7m60a D Z + b7m21a D Z * sdf D = 0 ∧
    Z.z23 - b7mB D Z * ((D.t - D.s + 1) * D.α) + b7mha D Z * D.c3 + b7m43a D Z * D.t
      + 0 - b7m21a D Z * spr D = 0 := by
  obtain ⟨A1, A2, A3, -⟩ := b7_atoms D Z hs hα hβ hd
  have hg : (D.s - 1) * D.α ≠ 0 := mul_ne_zero hs hα
  have B21 : b7m21a D Z * b7DP D = D.t * b7M22 D Z - (D.s - 1) * D.α * b7M23 D Z := by
    unfold b7m21a; field_simp
  have B43 : b7m43a D Z * b7DP D = spr D * b7M22 D Z + sL1 D * b7M23 D Z := by
    unfold b7m43a; field_simp
  refine ⟨by linear_combination A1, ?_, by linear_combination A2, ?_, ?_⟩
  · apply mul_left_cancel₀ hDP
    have hM22 : b7M22 D Z = Z.z22 + b7mB D Z * ((D.s - 1) * D.α ^ 2) := rfl
    have hDP' : b7DP D = (D.s - 1) * D.α * spr D + D.t * sL1 D := rfl
    linear_combination (-b7DP D) * hM22 - ((D.s - 1) * D.α) * B43 - sL1 D * B21
      + b7M22 D Z * hDP'
  · unfold b7m60a; ring
  · apply mul_left_cancel₀ hDP
    have hM23 : b7M23 D Z = (D.t - D.s + 1) * D.α * b7mB D Z - D.c3 * b7mha D Z - Z.z23 := rfl
    have hDP' : b7DP D = (D.s - 1) * D.α * spr D + D.t * sL1 D := rfl
    linear_combination b7DP D * hM23 + D.t * B43 - spr D * B21 - b7M23 D Z * hDP'

/-! ### Seam level: case B -/

theorem rowBB {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫) :
    0 ≤ (s - 1) * β ^ 2 * ⟪x 3 - x 2, x 3 - x 2⟫
      - 2 * (s - 1) * α * β * ⟪x 3 - x 2, x 0 - x 6⟫
      + (s - 1) * α ^ 2 * ⟪x 0 - x 6, x 0 - x 6⟫ - (t - s + 1) * α * ⟪x 0 - x 6, x 5 - x 0⟫
      - t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have eB := seam_inner3 S.h13 S.u54 S.u34
  have hB' : 0 ≤ ⟪x 5 - x 4, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  nlinarith [eB, hB']

theorem b7_nonneg_C12 (D : P1Data) (F0 F1 : ℝ) (hP : C12Pos D F0 F1) (hs : 1 < D.s)
    (hβ : 0 < D.β) :
    0 < b7mB D (zC12 D F0 F1) ∧ 0 < b7mha D (zC12 D F0 F1) := by
  obtain ⟨hF0, hF, he, hsdf, hq1, hspr, ht, hdl, hdd⟩ := hP
  have hF1 : 0 < F1 := lt_of_lt_of_le hF0 hF
  have hFd : 0 ≤ F1 - F0 := sub_nonneg.2 hF
  have hs' : 0 < D.s - 1 := sub_pos.2 hs
  have h11 : 0 < F1 * D.e ^ 2 + (F1 - F0) * D.e * sdf D :=
    add_pos_of_pos_of_nonneg (mul_pos hF1 (pow_pos he 2)) (mul_nonneg (mul_nonneg hFd he.le) hsdf.le)
  have h33 : 0 < F1 * D.q1 ^ 2 + (F1 - F0) * spr D * D.q1 :=
    add_pos_of_pos_of_nonneg (mul_pos hF1 (pow_pos hq1 2)) (mul_nonneg (mul_nonneg hFd hspr.le) hq1.le)
  have hB : 0 < b7mB D (zC12 D F0 F1) := by
    unfold b7mB
    apply div_pos _ (mul_pos hs' (pow_pos hβ 2))
    simp only [zC12]; linarith
  refine ⟨hB, ?_⟩
  unfold b7mha
  apply div_pos _ (sub_pos.2 hdd)
  have hz : (zC12 D F0 F1).z33 = -(F1 * D.q1 ^ 2 + (F1 - F0) * spr D * D.q1) := rfl
  rw [hz]
  linarith [mul_pos ht hB]

/-- The sign literals of the case-B certificates (both branches, selected by `H23_s`). -/
def B7Lits (D : P1Data) (F0 F1 : ℝ) : Prop :=
  C12Pos D F0 F1 ∧
  (0 < b7H23s D (zC12 D F0 F1) →
    0 < b7DP D ∧ 0 ≤ b7m43a D (zC12 D F0 F1) ∧ 0 < b7m60a D (zC12 D F0 F1)) ∧
  (b7H23s D (zC12 D F0 F1) ≤ 0 →
    0 ≤ b7m43b D (zC12 D F0 F1) ∧ 0 < b7m60b D (zC12 D F0 F1))

theorem seamB_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β F0 F1 : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hs1 : 1 < s) (hα : 0 < α) (hβ : 0 < β)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (hC12 : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫)
    (hL : B7Lits (ofFrame p q r d e f s t β α) F0 F1) : False := by
  obtain ⟨hP, hA, hBr⟩ := hL
  have hP' := hP
  obtain ⟨hF0, hFF, he, hsdf, hq1, hspr, ht, hdl, hdd⟩ := hP'
  have hΔ : 0 < fDl p q r d e f := hdl
  obtain ⟨hmB, hmha⟩ := b7_nonneg_C12 _ F0 F1 hP hs1 hβ
  have hs' : (ofFrame p q r d e f s t β α).s - 1 ≠ 0 := (sub_pos.2 hs1).ne'
  have hd0 : (ofFrame p q r d e f s t β α).d0 - (ofFrame p q r d e f s t β α).dl ≠ 0 :=
    (sub_pos.2 hdd).ne'
  obtain ⟨rha, -⟩ := rows_common S hΔ ha5
  have rZ := rowC12 S hC12 (F0 := F0) (F1 := F1)
  have rB := rowBB S hB
  have r43 := row43 S h43
  have r21 := row21 S hΔ h21
  have r60 := row60 h60
  have r56 := row56 ha56
  have rha' : 0 ≤ (ofFrame p q r d e f s t β α).c3 * ⟪x 0 - x 6, x 5 - x 0⟫
      + ((ofFrame p q r d e f s t β α).d0 - (ofFrame p q r d e f s t β α).dl) *
        ⟪x 5 - x 0, x 5 - x 0⟫ := by simp only [ofFrame]; linarith
  have r21' : 0 ≤ sdf (ofFrame p q r d e f s t β α) * ⟪x 3 - x 2, x 0 - x 6⟫
      - sL1 (ofFrame p q r d e f s t β α) * ⟪x 0 - x 6, x 0 - x 6⟫
      - spr (ofFrame p q r d e f s t β α) * ⟪x 0 - x 6, x 5 - x 0⟫ := by
    simp only [ofFrame, sdf, sL1, spr, P1Data.L0, fL0_eq]; linarith
  by_cases hH : 0 < b7H23s (ofFrame p q r d e f s t β α) (zC12 (ofFrame p q r d e f s t β α) F0 F1)
  · obtain ⟨hDP, h43a, h60a⟩ := hA hH
    obtain ⟨e11, e22, e33, e12, e23⟩ := b7_slots_a (ofFrame p q r d e f s t β α)
      (zC12 (ofFrame p q r d e f s t β α) F0 F1) hs' hα.ne' hβ.ne' hd0 hDP.ne'
    have hDP' : b7DP (ofFrame p q r d e f s t β α) *
        b7m21a (ofFrame p q r d e f s t β α) (zC12 (ofFrame p q r d e f s t β α) F0 F1) =
        b7H23s (ofFrame p q r d e f s t β α) (zC12 (ofFrame p q r d e f s t β α) F0 F1) *
          ((ofFrame p q r d e f s t β α).s - 1) * (ofFrame p q r d e f s t β α).α := by
      have A3 := (b7_atoms (ofFrame p q r d e f s t β α)
        (zC12 (ofFrame p q r d e f s t β α) F0 F1) hs' hα.ne' hβ.ne' hd0).2.2.1
      unfold b7m21a; field_simp
      linear_combination -A3
    have h21a : 0 ≤ b7m21a (ofFrame p q r d e f s t β α)
        (zC12 (ofFrame p q r d e f s t β α) F0 F1) := by
      have : 0 < b7DP (ofFrame p q r d e f s t β α) *
          b7m21a (ofFrame p q r d e f s t β α) (zC12 (ofFrame p q r d e f s t β α) F0 F1) := by
        rw [hDP']
        have : (0:ℝ) < (ofFrame p q r d e f s t β α).s - 1 := sub_pos.2 hs1
        exact mul_pos (mul_pos hH this) hα
      by_contra hc; push Not at hc
      exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hDP.le hc.le))
    exact caseB_core _ _ _ _ _ _ _ _ _ _ _ _ _ e11 e22 e33 e12 e23 rZ rB rha' r43 r60 r21' r56
      hmB.le hmha.le h43a h60a h21a le_rfl
  · push Not at hH
    obtain ⟨h43b, h60b⟩ := hBr hH
    obtain ⟨e11, e22, e33, e12, e23⟩ := b7_slots_b (ofFrame p q r d e f s t β α)
      (zC12 (ofFrame p q r d e f s t β α) F0 F1) hs' hα.ne' hβ.ne' hd0
    exact caseB_core _ _ _ _ _ _ _ _ _ _ _ _ _ e11 e22 e33 e12 e23 rZ rB rha' r43 r60 r21' r56
      hmB.le hmha.le h43b h60b le_rfl (by unfold b7m56b; linarith)

set_option maxHeartbeats 1600000 in
/-- **Case B is empty under C12346** (view 34, `z4 ≤ z5`): the Farkas identity
`0 = Δ² C12346 + mu_B B + mu_ha5 Δ ha5 + mu_43 h43 + mu_60 h60 + (mu_21 Δ h21 | mu_56 ha56)`,
branch 2a (`H23_s > 0`, uses `h21`) or 2b (`H23_s ≤ 0`, uses `ha56`). -/
theorem seamB_false_C12 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t F0 F1 : ℝ} (hs1 : 1 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h4006 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫)
    (hC12 : 0 ≤ -F1 * ⟪x 0 - x 1, x 6 - x 1⟫ + (F1 - F0) * ⟪x 2 - x 1, x 6 - x 1⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      B7Lits (D53 x s t β α) F0 F1) : False := by
  obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
  have hα := seam_alpha_pos F hβ hq h60 h4006
  have S := seam_facts F hO hx3 h5 hq
  exact seamB_aux S hs1 hα hβ hB ha5 h43 h21 ha56 h60 hC12 (lits α β hq)

/-! ### Satisfiability at exact shapes (frame coordinates `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example : -- T6 s208seamR6P9001_000428
    let p : ℝ := 2022656533576886831079 / 1858990410290000000000
    let q : ℝ := 2364770792627473192949 / 1858990410290000000000
    let r : ℝ := 26166647976208339565301 / 4647476025725000000000
    let a : ℝ := 126913 / 200000
    let b : ℝ := 20803 / 200000
    let c : ℝ := 1466947 / 500000
    let d : ℝ := 275041 / 250000
    let e : ℝ := 121089 / 500000
    let f : ℝ := 518277 / 1000000
    let s : ℝ := 53627 / 50000
    let t : ℝ := 2672474000000 / 557697123087
    let β : ℝ := 9294952051450000 / 24312857873262183
    let α : ℝ := 6332683961600000 / 8104285957754061
    let F0 : ℝ := 477566497699767 / 390625000000000
    let F1 : ℝ := 52333726406931402498283964313 / 9294952051450000000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; C12Pos D F0 F1 ∧ 0 < sKf D ∧ 0 < sKe D ∧ 0 < sa1 D ∧ y6det D (zC12 D F0 F1) ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ y6O D (zC12 D F0 F1) ∧ 0 ≤ y6C D (zC12 D F0 F1) ∧ 0 ≤ y6mha D (zC12 D F0 F1) ∧ 0 < y6mH D (zC12 D F0 F1)) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num


example : -- B7 s208seamR6M7312_001476
    let p : ℝ := 5100572446646185094051 / 5479779304820000000000
    let q : ℝ := 71720809935888931644603 / 54797793048200000000000
    let r : ℝ := 154525136291819402034249 / 27398896524100000000000
    let a : ℝ := 59407 / 100000
    let b : ℝ := 112871 / 1000000
    let c : ℝ := 1403693 / 500000
    let d : ℝ := 271573 / 250000
    let e : ℝ := 257061 / 1000000
    let f : ℝ := 264031 / 500000
    let s : ℝ := 229173 / 200000
    let t : ℝ := 1257163500000 / 273988965241
    let β : ℝ := 54797793048200000 / 149932373131175693
    let α : ℝ := 111867772691600000 / 149932373131175693
    let F0 : ℝ := 64092682677630117 / 50000000000000000
    let F1 : ℝ := 77196163458054346454457309449 / 13699448262050000000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; B7Lits D F0 F1) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num


example : -- B7 s208seamR6P9001_000046
    let p : ℝ := 13911956464070256246323 / 12529610315800000000000
    let q : ℝ := 1343971476449889754693 / 1027017239000000000000
    let r : ℝ := 339978700929545294727087 / 62648051579000000000000
    let a : ℝ := 119497 / 200000
    let b : ℝ := 112547 / 1000000
    let c : ℝ := 2786493 / 1000000
    let d : ℝ := 1140119 / 1000000
    let e : ℝ := 74237 / 250000
    let f : ℝ := 583463 / 1000000
    let s : ℝ := 1113121 / 1000000
    let t : ℝ := 249652500000 / 62648051579
    let β : ℝ := 1027017239000000 / 2816194456092919
    let α : ℝ := 138706973521500000 / 171787861821668059
    let F0 : ℝ := 308795290146451203 / 200000000000000000
    let F1 : ℝ := 10844706789159785383678435019 / 1957751611843750000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; B7Lits D F0 F1) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num


end Minimality.Seam321
