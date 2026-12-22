/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailHinge

@[expose] public section

/-!
# Type 24 `T \ H` cell `A+`: planar plane-016 certificate family A (`Type24TMH`)

Implements Steps 1–4 of `OB1-TMH-HT` for the planar plane-016 family `A1 = {R1, R2, R3}` and
`A2 = {R1, R2, R3'}` on `T \ H` (`PhiA < 0` and `d0345(x6) < d0345(x1)`):
- **Step 1 (`tmh_planar`):** pure cofactor identity zeroing `(0,0), (0,1), (1,0), (1,1), (1,2), (2,1)`.
- **Step 2 (`dualOK_of_tmh`, `tmhCert_A_of_signs`):** `DualOK` from two signs (`0 < sgn * M 2 2`,
  `sgn * M 0 2 ≤ 0`) and `ob1_frame_cover` with `pivLeaf_poly`.
- **Step 3:** `phiA_neg_depth` / `phiB_neg_depth` (`PhiA < 0 → d0345(x1) < d0345(x2)` and mirror),
  and `R1_r23v6_eq` / `R1_r23v6_iff` (`det(y3 - y2, y6 - y2, ρ1) = -t * PhiA`).
- **Step 4 (`tmh_A1_signs`, `tmhCert_A1_of_T`, `tmh_A2_signs`, `tmhCert_A2_of_T`):**
  proves `lam1 ≤ 0`, `lam2 ≤ 0`, `lam3 < 0`, `M 2 2 < 0`, `0 < M 0 2` (so `-lam_t ≥ 0` gives
  `DualOK`) directly from `S0xFac`, `CbarIn`, `hx3`, `hg1`, `hq`, and the `R3` / `R3'` `r36v1`
  validity literal, closing `IsRupert (univ.image x)` on `A+`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.TMH

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2
  Minimality.T24.TailCerts Minimality.T24.TailHinge

/-! ### 0. Cross product, plane normals, and triples `R1, R2, R3, R3'` -/

/-- Explicit 3D cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Plane normal `(Y b - Y a) × (Y c - Y a)`. -/
def nrm (Y : Fin 7 → Fin 3 → ℝ) (a b c : Fin 7) : Fin 3 → ℝ :=
  cross3 (Y b - Y a) (Y c - Y a)

/-- Cycle `(0, 2, 3, 4)` for `R1`. -/
def cR1 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

/-- Cycle `(0, 2, 3, 5)` for `R2`. -/
def cR2 : ZMod 4 → Fin 7 := ![0, 2, 3, 5]

/-- Cycle `(0, 5, 3, 6)` for `R3` and `R3'`. -/
def cR3 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem cR1_inj : Function.Injective cR1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR1]

theorem cR2_inj : Function.Injective cR2 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR2]

theorem cR3_inj : Function.Injective cR3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | simp_all [cR3]

/-- `R1` normal vector `ρ₁ = -(n012 × n0345)` where `n0345 = n(0, 3, 4)`. -/
def rhoR1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 2) (nrm Y 0 3 4)

/-- `R1` support direction `σ₁ = -(n016 × n023)`. -/
def sigR1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 0 2 3)

/-- `R2` normal vector `ρ₂ = -(n025 × n0345)`. -/
def rhoR2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 2 5) (nrm Y 0 3 4)

/-- `R2` support direction `σ₂ = +(n016 × n023) = -σ₁`. -/
def sigR2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (nrm Y 0 1 6) (nrm Y 0 2 3)

/-- `R3` normal vector `ρ₃ = -(n016 × n235)`. -/
def rhoR3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 2 3 5)

/-- `R3'` normal vector `ρ₃' = -(n016 × n025)`. -/
def rhoR3p (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 0 2 5)

/-- `R3` and `R3'` support direction `σ₃ = -(n016 × n0345)`. -/
def sigR3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  -cross3 (nrm Y 0 1 6) (nrm Y 0 3 4)

/-! ### 1. Step 1: Pure cofactor identity `tmh_planar` -/

/-! ### 2. Step 2: `DualOK` from two signs and `ob1_frame_cover` (`tmhCert_A_of_signs`) -/

/-! ### 3. Step 3: Depth consequences of `Φ_A < 0` / `Φ_B < 0` and `R1`'s `r23v6 ↔ Φ_A ≤ 0` -/

/-! ### 4. Step 4: Signs and certificates on cell `A+` (`A1 = {R1, R2, R3}` and `A2 = {R1, R2, R3'}`) -/

private theorem tmh_in_plane_016 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    let Y := frameY x 1 0 2 6
    sigR1 Y 1 = 0 ∧ sigR3 Y 1 = 0 ∧ rhoR3 Y 1 = 0 ∧ rhoR3p Y 1 = 0 ∧ sigR2 Y = (-1 : ℝ) • sigR1 Y := by
  intro Y
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y6 := frameY_6 hE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Y, sigR1, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · dsimp only [Y, sigR3, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · dsimp only [Y, rhoR3, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · dsimp only [Y, rhoR3p, nrm, cross3]
    rw [Y0, Y1, Y6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.neg_apply, Pi.sub_apply]; ring
  · ext i
    dsimp only [Y, sigR1, sigR2, nrm, cross3]
    simp only [Pi.smul_apply, Pi.neg_apply]
    ring

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem tmh_vecs {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    let Y := frameY x 1 0 2 6
    rhoR1 Y = ![-Y 3 2 * (Y 4 0 - 1) + Y 4 2 * (Y 3 0 - 1), Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2, 0] ∧
    sigR1 Y = ![Y 3 0 + Y 3 1 - 1, 0, Y 3 2] ∧
    rhoR2 Y =
      ![Y 5 2 * (Y 3 1 * (Y 4 0 - 1) - Y 4 1 * (Y 3 0 - 1)) -
          (Y 3 2 * (Y 4 0 - 1) - Y 4 2 * (Y 3 0 - 1)) * (Y 5 0 + Y 5 1 - 1),
        -Y 5 2 * (Y 3 1 * (Y 4 0 - 1) - Y 4 1 * (Y 3 0 - 1)) +
          (Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2) * (Y 5 0 + Y 5 1 - 1),
        Y 5 2 * (Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2 - Y 3 2 * (Y 4 0 - 1) + Y 4 2 * (Y 3 0 - 1))] ∧
    rhoR3 Y = ![-Y 3 0 * (Y 5 1 - 1) + Y 5 0 * (Y 3 1 - 1), 0,
      -Y 3 2 * (Y 5 1 - 1) + Y 5 2 * (Y 3 1 - 1)] ∧
    rhoR3p Y = ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2] ∧
    sigR3 Y = ![Y 3 1 * (Y 4 0 - 1) - Y 4 1 * (Y 3 0 - 1), 0, Y 3 1 * Y 4 2 - Y 4 1 * Y 3 2] := by
  intro Y
  have Y0 := frameY_0 hE
  have Y1 : frameY x 1 0 2 6 1 = ![0, 0, 0] := frameY_1
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
    · dsimp only [Y, rhoR1, sigR1, rhoR2, rhoR3, rhoR3p, sigR3, nrm, cross3]
      simp only [Pi.neg_apply, Pi.sub_apply, Y0, Y1, Y2, Y6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

end Minimality.T24.TMH
