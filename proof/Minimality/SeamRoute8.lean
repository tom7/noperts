module

public import Minimality.SeamCaseB7

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam353

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341

/-! ### Part 0: 3x3 Cramer and the generic five-row certificate -/

/-- `3 x 3` determinant, rows `(a11 a12 a13)`, `(a21 a22 a23)`, `(a31 a32 a33)`. -/
def f3d3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) : ℝ :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31)
    + a13 * (a21 * a32 - a22 * a31)

theorem cr353 (a11 a12 a13 a21 a22 a23 a31 a32 a33 b1 b2 b3 : ℝ)
    (hD : f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33 ≠ 0) :
    a11 * (f3d3 b1 a12 a13 b2 a22 a23 b3 a32 a33 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      + a12 * (f3d3 a11 b1 a13 a21 b2 a23 a31 b3 a33 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      + a13 * (f3d3 a11 a12 b1 a21 a22 b2 a31 a32 b3 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      = b1 ∧
    a21 * (f3d3 b1 a12 a13 b2 a22 a23 b3 a32 a33 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      + a22 * (f3d3 a11 b1 a13 a21 b2 a23 a31 b3 a33 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      + a23 * (f3d3 a11 a12 b1 a21 a22 b2 a31 a32 b3 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      = b2 ∧
    a31 * (f3d3 b1 a12 a13 b2 a22 a23 b3 a32 a33 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      + a32 * (f3d3 a11 b1 a13 a21 b2 a23 a31 b3 a33 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      + a33 * (f3d3 a11 a12 b1 a21 a22 b2 a31 a32 b3 / f3d3 a11 a12 a13 a21 a22 a23 a31 a32 a33)
      = b3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; unfold f3d3; ring)

/-- The row `z11 H11 + z22 H22 + z33 H33 + z12 H12 + z23 H23`. -/
def zdot (Z : ZRow) (H11 H22 H33 H12 H23 : ℝ) : ℝ :=
  Z.z11 * H11 + Z.z22 * H22 + Z.z33 * H33 + Z.z12 * H12 + Z.z23 * H23

/-- `ha5` row (scaled by `Delta`, sign flipped): `c3 H23 + (d0 - dl) H33`. -/
noncomputable def f3Rha (D : P1Data) : ZRow := ⟨0, 0, D.d0 - D.dl, 0, D.c3⟩

/-- `OB01` row: `- Delta^2 <x0 - x1, x2 - x1>` in the `H`-basis. -/
noncomputable def f3R01 (D : P1Data) : ZRow :=
  ⟨D.e * sdf D, -(D.L0 * sL1 D), D.q1 * spr D, D.L0 * sdf D - D.e * sL1 D,
    D.q1 * sL1 D - D.L0 * spr D⟩

/-- `OB02` row: `- Delta^2 <x0 - x1, x6 - x1>` in the `H`-basis. -/
noncomputable def f3R02 (D : P1Data) : ZRow :=
  ⟨-(D.e ^ 2), -(D.L0 * D.L2), -(D.q1 ^ 2), -((D.L0 + D.L2) * D.e), (D.L0 + D.L2) * D.q1⟩

/-- Case-A' row `z2 < z4` at view 34: `<x4 - x2, x4 - x3>` in the `H`-basis
(`A = (1 - s) beta`, `B = (s - 1) alpha`, `C = -t`). -/
noncomputable def f3Zq (D : P1Data) : ZRow :=
  ⟨((1 - D.s) * D.β) ^ 2 + (1 - D.s) * D.β, ((D.s - 1) * D.α) ^ 2, D.t ^ 2,
    2 * ((1 - D.s) * D.β) * ((D.s - 1) * D.α) + (D.s - 1) * D.α,
    2 * ((D.s - 1) * D.α) * (-D.t)⟩

/-- `h43` row: `- <x0 - x6, x4 - x3>` in the `H`-basis. -/
noncomputable def f3Z43 (D : P1Data) : ZRow :=
  ⟨0, -((D.s - 1) * D.α), 0, (D.s - 1) * D.β, D.t⟩

noncomputable def f3det (D : P1Data) (Z : ZRow) : ℝ :=
  f3d3 (f3R01 D).z11 (f3R02 D).z11 Z.z11 (f3R01 D).z22 (f3R02 D).z22 Z.z22
    (f3R01 D).z12 (f3R02 D).z12 Z.z12

noncomputable def f3n1 (D : P1Data) (Z : ZRow) : ℝ :=
  f3d3 (x5W D).T11 (f3R02 D).z11 Z.z11 (x5W D).T22 (f3R02 D).z22 Z.z22
    (x5W D).T12 (f3R02 D).z12 Z.z12 / f3det D Z

noncomputable def f3n2 (D : P1Data) (Z : ZRow) : ℝ :=
  f3d3 (f3R01 D).z11 (x5W D).T11 Z.z11 (f3R01 D).z22 (x5W D).T22 Z.z22
    (f3R01 D).z12 (x5W D).T12 Z.z12 / f3det D Z

noncomputable def f3mz (D : P1Data) (Z : ZRow) : ℝ :=
  f3d3 (f3R01 D).z11 (f3R02 D).z11 (x5W D).T11 (f3R01 D).z22 (f3R02 D).z22 (x5W D).T22
    (f3R01 D).z12 (f3R02 D).z12 (x5W D).T12 / f3det D Z

noncomputable def f3ma (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T23 - (f3R01 D).z23 * f3n1 D Z - (f3R02 D).z23 * f3n2 D Z - Z.z23 * f3mz D Z) / D.c3

noncomputable def f3c (D : P1Data) (Z : ZRow) : ℝ :=
  (x5W D).T33 - (D.d0 - D.dl) * f3ma D Z - (f3R01 D).z33 * f3n1 D Z
    - (f3R02 D).z33 * f3n2 D Z - Z.z33 * f3mz D Z

/-- Sign literals of `F3a = {h5, ha5, OB01, OB02, z2 < z4}` + `c |x0 - x5|^2`. -/
def F3aLits (D : P1Data) : Prop :=
  0 < D.dl ∧ f3det D (f3Zq D) ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ f3n1 D (f3Zq D) ∧ 0 ≤ f3n2 D (f3Zq D) ∧
    0 ≤ f3ma D (f3Zq D) ∧ 0 < f3mz D (f3Zq D) ∧ 0 ≤ f3c D (f3Zq D)

/-- Sign literals of `F1 = {h5, ha5, h43, OB01, OB02}` + `c |x0 - x5|^2`. -/
def F1Lits (D : P1Data) : Prop :=
  0 < D.dl ∧ f3det D (f3Z43 D) ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ f3n1 D (f3Z43 D) ∧ 0 ≤ f3n2 D (f3Z43 D) ∧
    0 ≤ f3ma D (f3Z43 D) ∧ 0 ≤ f3mz D (f3Z43 D) ∧ 0 < f3c D (f3Z43 D)

/-- The five slot equations: `Delta T = ma Rha + n1 R01 + n2 R02 + mz Z + c H33`. -/
theorem f3_ident (D : P1Data) (Z : ZRow) (hdet : f3det D Z ≠ 0) (hc3 : D.c3 ≠ 0)
    (H11 H22 H33 H12 H23 : ℝ) :
    TfS (x5W D) H11 H22 H33 H12 H23 =
      f3ma D Z * zdot (f3Rha D) H11 H22 H33 H12 H23
      + f3n1 D Z * zdot (f3R01 D) H11 H22 H33 H12 H23
      + f3n2 D Z * zdot (f3R02 D) H11 H22 H33 H12 H23
      + f3mz D Z * zdot Z H11 H22 H33 H12 H23 + f3c D Z * H33 := by
  obtain ⟨s11, s22, s12⟩ := cr353 (f3R01 D).z11 (f3R02 D).z11 Z.z11 (f3R01 D).z22
    (f3R02 D).z22 Z.z22 (f3R01 D).z12 (f3R02 D).z12 Z.z12 (x5W D).T11 (x5W D).T22
    (x5W D).T12 hdet
  have e11 : (f3R01 D).z11 * f3n1 D Z + (f3R02 D).z11 * f3n2 D Z + Z.z11 * f3mz D Z
      = (x5W D).T11 := s11
  have e22 : (f3R01 D).z22 * f3n1 D Z + (f3R02 D).z22 * f3n2 D Z + Z.z22 * f3mz D Z
      = (x5W D).T22 := s22
  have e12 : (f3R01 D).z12 * f3n1 D Z + (f3R02 D).z12 * f3n2 D Z + Z.z12 * f3mz D Z
      = (x5W D).T12 := s12
  have e23 : D.c3 * f3ma D Z + (f3R01 D).z23 * f3n1 D Z + (f3R02 D).z23 * f3n2 D Z
      + Z.z23 * f3mz D Z = (x5W D).T23 := by
    unfold f3ma; field_simp; ring
  have e33 : (D.d0 - D.dl) * f3ma D Z + (f3R01 D).z33 * f3n1 D Z + (f3R02 D).z33 * f3n2 D Z
      + Z.z33 * f3mz D Z + f3c D Z = (x5W D).T33 := by
    unfold f3c; ring
  unfold TfS zdot f3Rha
  linear_combination (-H11) * e11 - H22 * e22 - H12 * e12 - H23 * e23 - H33 * e33

theorem f353_pos (D : P1Data) (Z : ZRow) (hdet : f3det D Z ≠ 0) (hc3 : D.c3 ≠ 0)
    (H11 H22 H33 H12 H23 : ℝ)
    (rha : 0 ≤ zdot (f3Rha D) H11 H22 H33 H12 H23)
    (r01 : 0 ≤ zdot (f3R01 D) H11 H22 H33 H12 H23)
    (r02 : 0 ≤ zdot (f3R02 D) H11 H22 H33 H12 H23)
    (hma : 0 ≤ f3ma D Z) (hn1 : 0 ≤ f3n1 D Z) (hn2 : 0 ≤ f3n2 D Z)
    (hs : 0 < f3mz D Z * zdot Z H11 H22 H33 H12 H23 + f3c D Z * H33) :
    0 < TfS (x5W D) H11 H22 H33 H12 H23 := by
  rw [f3_ident D Z hdet hc3]
  have := mul_nonneg hma rha
  have := mul_nonneg hn1 r01
  have := mul_nonneg hn2 r02
  linarith

/-! ### Part 1: vector layer -/

section vec3
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

include hv1 hv2 hv3 h13 in
theorem vec_G01 :
    fDl p q r d e f ^ 2 * ⟪E0, E1⟫ = -(e * (d + f - 1)) * ⟪v1, v1⟫
      + (e * fL1 p r d f - (d + f - 1) * fL0 q r e f) * ⟪v1, v2⟫
      + fL0 q r e f * fL1 p r d f * ⟪v2, v2⟫
      + (-((p + r) * (q - 1))) * ⟪v3, v3⟫
      + ((p + r) * fL0 q r e f - (q - 1) * fL1 p r d f) * ⟪v2, v3⟫ := by
  have t0 : fDl p q r d e f • E0 = e • v1 + fL0 q r e f • v2 + (-(q - 1)) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL0; module
  have t1 : fDl p q r d e f • E1 = (-(d + f - 1)) • v1 + fL1 p r d f • v2 + (p + r) • v3 := by
    subst hv1 hv2 hv3; unfold fDl fL1; module
  have k : ⟪fDl p q r d e f • E0, fDl p q r d e f • E1⟫
      = fDl p q r d e f * fDl p q r d e f * ⟪E0, E1⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have c := inner_comb v1 v2 v3 e (fL0 q r e f) (-(q - 1)) (-(d + f - 1)) (fL1 p r d f) (p + r)
  rw [← t0, ← t1, k] at c
  linear_combination c + (e * (p + r) + (-(q - 1)) * (-(d + f - 1))) * h13
end vec3

/-- The three common rows `ha5`, `OB01`, `OB02` in the `H`-basis. -/
theorem f3_rows {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (hΔ : 0 < fDl p q r d e f)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (g01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) :
    0 ≤ zdot (f3Rha (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
        ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
        ⟪x 0 - x 6, x 5 - x 0⟫ ∧
    0 ≤ zdot (f3R01 (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
        ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
        ⟪x 0 - x 6, x 5 - x 0⟫ ∧
    0 ≤ zdot (f3R02 (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
        ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
        ⟪x 0 - x 6, x 5 - x 0⟫ := by
  obtain ⟨rha, rOB⟩ := rows_common S hΔ ha5
  have vG := vec_G01 _ _ _ _ _ _ p q r d e f S.hv1 S.hv2 S.hv3 S.h13
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (fDl p q r d e f)) g01
  refine ⟨?_, ?_, ?_⟩
  · simp only [zdot, f3Rha, ofFrame]; linarith
  · simp only [zdot, f3R01, sdf, sL1, spr, ofFrame, P1Data.L0, fL0_eq]
    nlinarith [vG, hn]
  · simp only [zdot, f3R02, ofFrame, P1Data.L0, fL0_eq]; linarith

/-- The `z2 < z4` row in the `H`-basis. -/
theorem f3_zq {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) :
    ⟪x 4 - x 2, x 4 - x 3⟫ = zdot (f3Zq (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
        ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
        ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have e1 : x 4 - x 2 = ((1 - s) * β + 1) • (x 3 - x 2) + ((s - 1) * α) • (x 0 - x 6)
      + (-t) • (x 5 - x 0) := by
    rw [show x 4 - x 2 = (x 4 - x 3) + (x 3 - x 2) by abel, S.u34]; module
  have c := inner_comb (x 3 - x 2) (x 0 - x 6) (x 5 - x 0) ((1 - s) * β + 1) ((s - 1) * α) (-t)
    ((1 - s) * β) ((s - 1) * α) (-t)
  rw [← e1, ← S.u34] at c
  simp only [zdot, f3Zq, ofFrame]
  linear_combination c + (((1 - s) * β + 1) * (-t) + (-t) * ((1 - s) * β)) * S.h13

/-- `Delta <x0 - x2, x4 - x3> = Tf` in the `H`-basis. -/
theorem f3_target {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) :
    fDl p q r d e f * ⟪x 0 - x 2, x 4 - x 3⟫ =
      TfS (x5W (ofFrame p q r d e f s t β α)) ⟪x 3 - x 2, x 3 - x 2⟫
        ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
        ⟪x 0 - x 6, x 5 - x 0⟫ := by
  have hsplit : ⟪x 0 - x 2, x 4 - x 3⟫ = ⟪x 6 - x 2, x 4 - x 3⟫ + ⟪x 0 - x 6, x 4 - x 3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [hsplit, mul_add, z_eq_Tf S, v0_eq S]
  simp only [TfS, x5W, P1Data.Tf, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12,
    P1Data.T23, ofFrame, fDl]
  ring

theorem f353_aux {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (D : P1Data)
    (hD : D = ofFrame p q r d e f s t β α) (Z : ZRow)
    (hΔ : 0 < D.dl) (hdet : f3det D Z ≠ 0) (hc3 : D.c3 ≠ 0)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (g01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (hma : 0 ≤ f3ma D Z) (hn1 : 0 ≤ f3n1 D Z) (hn2 : 0 ≤ f3n2 D Z)
    (hs : 0 < f3mz D Z *
        zdot Z ⟪x 3 - x 2, x 3 - x 2⟫ ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫
          ⟪x 3 - x 2, x 0 - x 6⟫ ⟪x 0 - x 6, x 5 - x 0⟫
        + f3c D Z * ⟪x 5 - x 0, x 5 - x 0⟫) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  subst hD
  have hΔ' : 0 < fDl p q r d e f := hΔ
  obtain ⟨rha, r01, r02⟩ := f3_rows S hΔ' ha5 g01
  have key := f353_pos _ Z hdet hc3 _ _ _ _ _ rha r01 r02 hma hn1 hn2 hs
  rw [← f3_target S] at key
  have : 0 < ⟪x 0 - x 2, x 4 - x 3⟫ := by
    by_contra hcon; push Not at hcon
    exact absurd key (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hΔ'.le hcon))
  rw [inner_sub_left] at this; linarith

theorem f3a_main {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (D : P1Data)
    (hD : D = ofFrame p q r d e f s t β α) (L : F3aLits D)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (g01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (hH : 0 < ⟪x 5 - x 0, x 5 - x 0⟫) (hz : 0 < ⟪x 4 - x 2, x 4 - x 3⟫) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨hdl, hdet, hc3, hn1, hn2, hma, hmz, hc⟩ := L
  have rz := hz
  have e := f3_zq S
  rw [← hD] at e
  rw [e] at rz
  exact f353_aux S D hD _ hdl hdet hc3 ha5 g01 hma hn1 hn2
    (add_pos_of_pos_of_nonneg (mul_pos hmz rz) (mul_nonneg hc hH.le))

theorem f1_main {x : Fin 7 → ℝ³} {p q r d e f s t α β : ℝ}
    (S : SeamFacts x p q r d e f s t α β) (D : P1Data)
    (hD : D = ofFrame p q r d e f s t β α) (L : F1Lits D)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (g01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (hH : 0 < ⟪x 5 - x 0, x 5 - x 0⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨hdl, hdet, hc3, hn1, hn2, hma, hmz, hc⟩ := L
  have r43 := row43 S h43
  have rz : 0 ≤ zdot (f3Z43 D) ⟪x 3 - x 2, x 3 - x 2⟫
      ⟪x 0 - x 6, x 0 - x 6⟫ ⟪x 5 - x 0, x 5 - x 0⟫ ⟪x 3 - x 2, x 0 - x 6⟫
      ⟪x 0 - x 6, x 5 - x 0⟫ := by
    subst hD; simp only [zdot, f3Z43, ofFrame]; linarith
  exact f353_aux S D hD _ hdl hdet hc3 ha5 g01 hma hn1 hn2
    (add_pos_of_nonneg_of_pos (mul_nonneg hmz rz) (mul_pos hc hH))

theorem inner_pos_x50 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have n50 : x 5 - x 0 ≠ 0 :=
    sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  exact real_inner_self_pos.2 n50

/-- **F3a** (view 34, fact `z2 < z0`, case A'): pattern `{h5, ha5, OB01, OB02, z2 < z4}` plus
`c |x0 - x5|^2`; no `h21`, no `h60`, no `h43`. -/
theorem seam34_z2_lt_z0_F3a {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (hC : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → F3aLits (D53 x s t β α)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, -, hq⟩ := seam_decomp F hb hg
  have S := seam_facts F hO hx3 h5 hq
  have rz : 0 < ⟪x 4 - x 2, x 4 - x 3⟫ := by rw [inner_sub_left]; linarith
  exact f3a_main S _ rfl (lits α β hq) ha5 hO.1 (inner_pos_x50 F) rz

/-- **F1** (view 34, fact `z2 < z0`, any case): pattern `{h5, ha5, h43, OB01, OB02}` plus
`c |x0 - x5|^2`; no `h21`, no case row. -/
theorem seam34_z2_lt_z0_F1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → F1Lits (D53 x s t β α)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, -, hq⟩ := seam_decomp F hb hg
  have S := seam_facts F hO hx3 h5 hq
  exact f1_main S _ rfl (lits α β hq) ha5 hO.1 (inner_pos_x50 F) h43


/-! ### Part 2: the seam route with the F3a / F1 alternatives for `z2 < z0` -/

structure SeamLitsA8 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  z26 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → H21Lits (D53 x s t β α)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      PcLits (D53 x s t β α) (p1T (D53 x s t β α)))
  z20 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).Lits ∧ (D53 x s t β α).dl ≤ (D53 x s t β α).m43) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        H21Lits (D53 x s t β α) ∧ (D53 x s t β α).dl ≤ h21m43 (D53 x s t β α)) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      (∀ β α : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (s - 1) * β < 1) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧ C12Hyp (frameY x 1 0 2 6) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        C12Lits (D53 x s t β α) (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
          (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → F3aLits (D53 x s t β α)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → F1Lits (D53 x s t β α))

/-! ### Point reflection (copies of the private lemmas of `SeamRoute5`) -/

private theorem frameY_neg_eq' {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY (fun i => -x i) 1 0 2 6 = frameY x 1 0 2 6 := by
  have hE' : frameE (fun i => -x i) 1 0 2 6 = -frameE x 1 0 2 6 := by
    ext i c; simp [frameE]; ring
  have hinv : (-frameE x 1 0 2 6)⁻¹ = -(frameE x 1 0 2 6)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE))
  ext i j
  dsimp [frameY]
  have hx_eq : -(x i).ofLp - -(x 1).ofLp = -((x i).ofLp - (x 1).ofLp) := by abel
  rw [hE', hinv, hx_eq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]

private theorem Delta_neg (x : Fin 7 → ℝ³) : Delta (fun i => -x i) = -Delta x := by
  simp [Delta, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring

private theorem Delta_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Delta x ≠ 0 := by
  have T := type24OfFac F
  have h : Delta x = det24 x := by
    simp [Delta, det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact T.det_ne

private theorem i1 (a b c : ℝ³) : ⟪-a, -b - -c⟫ = ⟪a, b - c⟫ := by
  simp only [inner_sub_right, inner_neg_left, inner_neg_right]; ring

private theorem i2 (a b c d : ℝ³) : ⟪-a - -b, -c - -d⟫ = ⟪a - b, c - d⟫ := by
  simp only [inner_sub_right, inner_sub_left, inner_neg_left, inner_neg_right]; ring

private theorem q45_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (h : Minimality.T24.Q45.Q45HalfHyp (facNeg F) s t) : Minimality.T24.Q45.Q45HalfHyp F s t := by
  have hd1 : det3 (-x 5 - -x 6) (-x 2 - -x 6) (-x 4 - -x 6) =
      -det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hd2 : det3 (-x 0 - -x 1) (-x 2 - -x 1) (-x 6 - -x 1) =
      -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  have hi : ∀ u v : ℝ³, ⟪-F.N 5, -u - -v⟫ = ⟪F.N 5, u - v⟫ := fun u v => i1 _ _ _
  unfold Minimality.T24.Q45.Q45HalfHyp at h ⊢
  dsimp [facNeg] at h
  rw [hd1, hd2] at h
  simp only [hi, neg_mul_neg, neg_eq_zero] at h
  exact h

theorem seam_core8 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hO : Minimality.H24K.SAT.OB1 x) (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA8 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6 x F s t ∨ SeamLitsB7 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  have fA53 := fA53_of F hx3 hs
  have fB53 := fB53_of F hx3 hs
  have fE53 := fE53_of F hx3
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · rcases LB hB with L | L
    · exact caseB_route F hO hnf ht hx3 hb hg h5 h60 ha5 h43 h40' hd hs1 hD hS hQ hB L
    · exact caseB_route7 F hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hD hS hQ hB L
  · push Not at hB
    by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
    · have L := LC hB hC
      obtain ⟨ht1, pc1, pc2⟩ := case_derived F hs1 ht hx3 hb hg hnf hD hd
        (fun α β hq => (L.p2a α β hq).2.1)
      have pc0 := pc0_of F hx3 hs ht1 hD hK1
      have z64 := seam53_z6_lt_z4_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2a
      have z63 := seam53_z6_lt_z3_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 L.h21 h40' hC L.p2b
      have z16 := seam53_z1_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC L.p3
      have z26 := seam53_z2_lt_z6_Cp F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hC hd L.p4
      refine isRupert_seam53 F (fA53 ht1) (fB53 ht1) (fE53 ht1) L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
    · push Not at hC
      have L := LA hB hC
      have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
      have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
      have z26 : ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
        rcases L.z26 with h | ⟨h21, h⟩ | h
        · exact seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z6_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z6_c F hO hs1 hx3 hb hg h5 h60 ha5 ha56 hB.le h
      by_contra hnotR
      have z20 : ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
        rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩ | ⟨h21, hCH, h⟩ | h | h
        · exact seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd h
        · exact seam34_z2_lt_z0_h21 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 h21 hd h
        · exact seam34_z2_lt_z0_Bc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hB.le h
        · exact seam34_z2_lt_z0_Cc F hO hs1 hx3 hb hg h5 h60 ha5 h21 h40' hC.le hc h
        · exact Minimality.Seam321.seam34_z2_lt_z0_C12 F hO hx3 hb hg h5 h60 ha5 h21 h40'
            (c12_of_rows F hs ht hx3 hCH hD hnotR) h
        · exact seam34_z2_lt_z0_F3a F hO hx3 hb hg h5 ha5 hC h
        · exact seam34_z2_lt_z0_F1 F hO hx3 hb hg h5 ha5 h43 h
      refine hnotR (isRupert_seam34 F (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
        (fF34_of F hs1 ht hx3 hS) (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1)
        (pa2_of F hx3 hs1 ht hD hK1) (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD)
        (pb2_of F hx3 hs1 hD hK1) ?_ ?_ ?_ ?_ ?_ ?_)
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith
      · rw [inner_sub_left]; linarith


theorem seam_route8 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA8 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6 x F s t ∨ SeamLitsB7 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  rcases lt_or_gt_of_ne (Delta_ne F) with hneg | hpos
  swap
  · exact seam_core8 x F s t hO hnf ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hd hs1 hpos hS hQ
      LA LB LC
  refine isRupert_neg _ ?_
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
  rw [himg]
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := frameY_neg_eq' (frameE_det_ne F)
  have e53 : ∀ β α : ℝ, D53 x' s t β α = D53 x s t β α := by
    intro β α; unfold D53; rw [hY]
  have hq_of : ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) →
      x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) := by
    intro α β hq
    simp only [x'] at hq
    linear_combination (norm := module) -hq
  have tr : ∀ P : ℝ → ℝ → P1Data → Prop,
      (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P α β (D53 x s t β α)) →
      ∀ α β : ℝ, x' 4 - x' 0 = α • (x' 6 - x' 0) + β • (x' 3 - x' 2) → P α β (D53 x' s t β α) := by
    intro P h α β hq
    rw [e53]; exact h α β (hq_of α β hq)
  have h21tr : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → ⟪x' 2, x' 0 - x' 6⟫ ≤ ⟪x' 1, x' 0 - x' 6⟫ := by
    intro h; simp only [x', i1]; exact h
  have hFn : ¬ Minimality.T24.Z0.FacetCellF (facNeg F) := by
    rintro ⟨k, u, hu, hn⟩
    apply hnf
    refine ⟨k, -u, ?_, ?_⟩
    · simpa [facNeg, inner_neg_left, inner_neg_right] using hu
    · intro s' hs'
      simpa [facNeg, inner_neg_left, inner_neg_right] using hn s' hs'
  have hRs : f3RsX x' = f3RsX x := by simp only [f3RsX, yF, hY]
  have a64 : F3Alt64 x s t → F3Alt64 x' s t := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hY]; exact h1, by rw [hY]; exact h2, ?_⟩
    rw [hRs, hY]
    exact tr (fun α β D => F3Lits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0) (f3RsX x)
      (zC12 D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))) h3
  have a63 : F3Alt63 x s t → F3Alt63 x' s t := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hY]; exact h1, by rw [hY]; exact h2, ?_⟩
    rw [hRs, hY]
    exact tr (fun α β D => F3Lits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t))
      (f3RsX x) (zC12 D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
        (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1))) h3
  refine seam_core8 x' (facNeg F) s t ?_ hFn ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a, b, c⟩ := hO
    refine ⟨?_, ?_, ?_⟩ <;> simp only [x', i2] <;> assumption
  · simp only [x']; linear_combination (norm := module) -hx3
  · unfold b3; rw [hY]; exact hb
  · unfold gdet; rw [hY]; exact hg
  · simp only [x', i1, i2] at h5 ⊢; exact h5
  · simp only [x', i1, i2] at h60 ⊢; exact h60
  · simp only [x', i1, i2] at ha5 ⊢; exact ha5
  · simp only [x', i1, i2] at ha56 ⊢; exact ha56
  · simp only [x', i1, i2] at h43 ⊢; exact h43
  · simp only [x', i1, i2] at h40' ⊢; exact h40'
  · rw [hY]; exact hd
  · exact hs1
  · rw [show x' = fun i => -x i from rfl, Delta_neg]; linarith
  · rw [hY]; exact hS
  · intro h; exact hQ (q45_neg F s t h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LA h1' h2'
    refine ⟨?_, ?_⟩
    · rcases L.z26 with h | ⟨h21, h⟩ | h
      · exact Or.inl (tr (fun _ _ D => D.Lits) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D) h⟩)
      · exact Or.inr (Or.inr (tr (fun _ _ D => PcLits D (p1T D)) h))
    · rcases L.z20 with h | ⟨h21, h⟩ | ⟨h21, h⟩ | ⟨h21, hc, h⟩ | ⟨h21, hCH, h⟩ | h | h
      · exact Or.inl (tr (fun _ _ D => D.Lits ∧ D.dl ≤ D.m43) h)
      · exact Or.inr (Or.inl ⟨h21tr h21, tr (fun _ _ D => H21Lits D ∧ D.dl ≤ h21m43 D) h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h21tr h21, tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) h⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h21tr h21, fun β α hq => hc β α (hq_of α β hq), ?_⟩)))
        exact tr (fun α β D => X5Lits D
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h21tr h21, by rw [hY]; exact hCH, ?_⟩))))
        rw [hY]
        exact tr (fun _ _ D => C12Lits D (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
          (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1)) h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (tr (fun _ _ D => F3aLits D) h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (tr (fun _ _ D => F1Lits D) h))))))
  · intro h
    have h' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h; exact h
    rcases LB h' with L | L
    · left
      refine ⟨?_, tr (fun _ _ D => D.dl < D.d0) L.hdl,
        tr (fun _ _ D => StarLits D (p2T D D.dl 0 0)) L.s23,
        tr (fun _ _ D => StarLits D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
          (D.dl * (-t)))) L.s24,
        tr (fun _ _ D => StarLits D (p2T D D.e D.L2 (-D.q1))) L.s16, ?_, ?_⟩
      · have := L.fF53
        simp only [facNeg, x', i1]; exact this
      · rcases L.s64 with h | h
        · exact Or.inl (tr (fun α β D => StarLits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) h)
        · exact Or.inr (a64 h)
      · rcases L.s63 with h | h
        · exact Or.inl (tr (fun α β D => StarLits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α))
            (D.dl * t))) h)
        · exact Or.inr (a63 h)
    · right
      refine ⟨?_, tr (fun _ _ D => D.dl < D.d0) L.hdl, tr (fun _ _ D => D.L2 ≤ 0) L.hL2,
        tr (fun _ _ D => 0 < stNn D (p2T D D.dl 0 0)) L.n23,
        tr (fun _ _ D => 0 < stNn D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
          (D.dl * (-t)))) L.n24,
        tr (fun _ _ D => 0 ≤ sth0 D (p2T D (D.dl * (1 + (1 - s) * D.β)) (D.dl * ((s - 1) * D.α))
          (D.dl * (-t)))) L.g24,
        tr (fun _ _ D => 0 < stNn D (p2T D D.e D.L2 (-D.q1))) L.n16,
        tr (fun _ _ D => 0 ≤ sth0 D (p2T D D.e D.L2 (-D.q1))) L.g16, ?_, ?_⟩
      · have := L.fF53
        simp only [facNeg, x', i1]; exact this
      · rcases L.s64 with h | h
        · exact Or.inl (tr (fun α β D => 0 < stNn D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) h)
        · exact Or.inr (a64 h)
      · rcases L.s63 with h | h
        · exact Or.inl (tr (fun α β D => 0 < stNn D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α))
            (D.dl * t))) h)
        · exact Or.inr (a63 h)
  · intro h1 h2
    have h1' : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h1; exact h1
    have h2' : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ := by
      simp only [x', i1, i2] at h2; exact h2
    have L := LC h1' h2'
    refine ⟨?_, h21tr L.h21, ?_, ?_, ?_, ?_⟩
    · have := L.fF53
      simp only [facNeg, x', i1]; exact this
    · exact tr (fun α β D => CpLits D (p2T D β (1 - α) 0)) L.p2a
    · exact tr (fun α β D => CpLits D (p2T D (s * β) (1 - s * α) t)) L.p2b
    · exact tr (fun _ _ D => C4Lits D (p2T D D.e D.L2 (-D.q1))) L.p3
    · exact tr (fun _ _ D => C4Lits D (p2T D D.c6 (D.d5 - D.d0) (-D.d0))) L.p4


/-- Satisfiability: shape s208seamR6P103_009051. -/
example :
    let p : ℝ := 39530034134316988528773 / 38691502669550000000000
    let q : ℝ := 426650817382855289966941 / 386915026695500000000000
    let r : ℝ := 2517523152993795610874167 / 773830053391000000000000
    let a : ℝ := 46059 / 50000
    let b : ℝ := 30403 / 500000
    let c : ℝ := 2609961 / 1000000
    let d : ℝ := 1030059 / 1000000
    let e : ℝ := 62203 / 200000
    let f : ℝ := 38039 / 200000
    let s : ℝ := 1002417 / 1000000
    let t : ℝ := 2591947000000 / 773830053391
    let β : ℝ := 773830053391000000 / 1306969400630046047
    let α : ℝ := 893616010844000000 / 1306969400630046047
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α
     F3aLits D) := by
  intro p q r a b c d e f s t β α
  simp only [F3aLits, F1Lits, f3det, f3n1, f3n2, f3mz, f3ma, f3c, f3d3, f3R01, f3R02, f3Zq, f3Z43,
    f3Rha, x5W, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.L0,
    ofFrame, fDl, fL0, fL1, fL2, sdf, sL1, spr, sa1, sKe, sKf, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

/-- Satisfiability: shape s208seamR6C105_000002. -/
example :
    let p : ℝ := 1306117336080167273267 / 1467036214993750000000
    let q : ℝ := 25749835594013563687349 / 7335181074968750000000
    let r : ℝ := 64568480328415119339389 / 14670362149937500000000
    let a : ℝ := 85357 / 100000
    let b : ℝ := 981579 / 500000
    let c : ℝ := 4284419 / 1000000
    let d : ℝ := 257343 / 250000
    let e : ℝ := 1097309 / 1000000
    let f : ℝ := 5909 / 500000
    let s : ℝ := 63969 / 62500
    let t : ℝ := 321113000000 / 234725794399
    let β : ℝ := 14670362149937500 / 18760236841909631
    let α : ℝ := 15808234841562500 / 18760236841909631
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α
     F1Lits D) := by
  intro p q r a b c d e f s t β α
  simp only [F3aLits, F1Lits, f3det, f3n1, f3n2, f3mz, f3ma, f3c, f3d3, f3R01, f3R02, f3Zq, f3Z43,
    f3Rha, x5W, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.L0,
    ofFrame, fDl, fL0, fL1, fL2, sdf, sL1, spr, sa1, sKe, sKf, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

/-- Satisfiability: shape s208seamR6P103_009051. -/
example :
    let p : ℝ := 39530034134316988528773 / 38691502669550000000000
    let q : ℝ := 426650817382855289966941 / 386915026695500000000000
    let r : ℝ := 2517523152993795610874167 / 773830053391000000000000
    let a : ℝ := 46059 / 50000
    let b : ℝ := 30403 / 500000
    let c : ℝ := 2609961 / 1000000
    let d : ℝ := 1030059 / 1000000
    let e : ℝ := 62203 / 200000
    let f : ℝ := 38039 / 200000
    let s : ℝ := 1002417 / 1000000
    let t : ℝ := 2591947000000 / 773830053391
    let β : ℝ := 773830053391000000 / 1306969400630046047
    let α : ℝ := 893616010844000000 / 1306969400630046047
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α
     f3mz D (f3Zq D) = D.dl * f / (sa1 D + f) ∧
     f3n1 D (f3Zq D) = sKe D * (s - 1) * ((d + e - 1) * sa1 D + f * sKe D) /
       (e * (d - 1) * D.dl * (sa1 D + f)) ∧
     f3n2 D (f3Zq D) = sKf D * (s - 1) * ((d + e - 1) * sa1 D + f * sKe D) /
       (e * (d - 1) * D.dl * (sa1 D + f))) := by
  intro p q r a b c d e f s t β α
  simp only [F3aLits, F1Lits, f3det, f3n1, f3n2, f3mz, f3ma, f3c, f3d3, f3R01, f3R02, f3Zq, f3Z43,
    f3Rha, x5W, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.L0,
    ofFrame, fDl, fL0, fL1, fL2, sdf, sL1, spr, sa1, sKe, sKf, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num


end Minimality.Seam353
