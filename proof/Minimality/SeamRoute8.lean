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
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.Seam341

/-! ### Part 0: 3x3 Cramer and the generic five-row certificate -/

/-- `3 x 3` determinant, rows `(a11 a12 a13)`, `(a21 a22 a23)`, `(a31 a32 a33)`. -/
def f3d3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) : ℝ :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31)
    + a13 * (a21 * a32 - a22 * a31)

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

/-! ### Part 1: vector layer -/

section vec3
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

end vec3

/-! ### Part 2: the seam route with the F3a / F1 alternatives for `z2 < z0` -/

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
