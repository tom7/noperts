module

public import Minimality.Type24Kenobi
public import Minimality.M4Type24
public import Minimality.Type24HiddenCone

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC

namespace Minimality.Cell2LC

variable {x : Fin 7 → ℝ³}

/-- `u' = g22 + h02 = <x6 - x1, x6 - x0>`. -/
noncomputable def Uu (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 6 - x 0⟫
/-- `v' = g00 + h02 = <x0 - x1, x0 - x6>`. -/
noncomputable def Vv (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 6⟫
/-- The view `V_016 = (u', 0, v')` in the frame at vertex 1. -/
noncomputable def WvC (x : Fin 7 → ℝ³) : ℝ³ := capView x (Uu x) 0 (Vv x)

theorem uv_sum (x : Fin 7 → ℝ³) : Uu x + Vv x = ⟪x 0 - x 6, x 0 - x 6⟫ := by
  unfold Uu Vv
  simp only [inner_sub_left, inner_sub_right]
  rw [real_inner_comm (x 6) (x 0)]
  ring

theorem footVec_eq_smul (x : Fin 7 → ℝ³) (hu : 0 < Uu x) (hv : 0 < Vv x) :
    footVec (x 0) (x 6) (x 1) = (Uu x + Vv x)⁻¹ • WvC x := by
  have hs : Uu x + Vv x ≠ 0 := by linarith
  have h1 : footLam (x 0) (x 6) (x 1) = Vv x / (Uu x + Vv x) := by
    unfold footLam; rw [uv_sum]; rfl
  unfold footVec
  rw [h1, WvC, capView]
  have h2 : 1 - Vv x / (Uu x + Vv x) = Uu x / (Uu x + Vv x) := by field_simp; ring
  rw [h2]
  simp only [div_eq_inv_mul]
  module

theorem hrep (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hv := T.rep v
  rw [sub_eq_iff_eq_add, hv]; abel

theorem det3_smul3 (A B C : ℝ³) (k : ℝ) : det3 A B (k • C) = k * det3 A B C := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

/-- Depth difference at the view, scaled: `<x s, m> - <x t, m> = k <x s - x t, W>`. -/
theorem depth_smul (k : ℝ) (W y z : ℝ³) : ⟪y, k • W⟫ - ⟪z, k • W⟫ = k * ⟪y - z, W⟫ := by
  rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right]; ring

