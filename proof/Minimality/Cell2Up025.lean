module
public import Minimality.Cell2E36

@[expose] public section

/-!
# Robust unimodality of a cycle of five from three comparisons
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36
open Minimality.ChainAssembly

namespace Minimality.C2Up025

variable {x : Fin 7 → ℝ³}

/-! ## RobUni on two 5-cycle patterns -/

theorem zmod5_add_tab :
    ((0 : ZMod 5) + 1 = 1) ∧ ((0 : ZMod 5) + 2 = 2) ∧ ((0 : ZMod 5) + 3 = 3) ∧ ((0 : ZMod 5) + 4 = 4) ∧
    ((1 : ZMod 5) + 1 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((1 : ZMod 5) + 3 = 4) ∧ ((1 : ZMod 5) + 4 = 0) ∧
    ((2 : ZMod 5) + 1 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧ ((2 : ZMod 5) + 3 = 0) ∧ ((2 : ZMod 5) + 4 = 1) ∧
    ((3 : ZMod 5) + 1 = 4) ∧ ((3 : ZMod 5) + 2 = 0) ∧ ((3 : ZMod 5) + 3 = 1) ∧ ((3 : ZMod 5) + 4 = 2) ∧
    ((4 : ZMod 5) + 1 = 0) ∧ ((4 : ZMod 5) + 2 = 1) ∧ ((4 : ZMod 5) + 3 = 2) ∧ ((4 : ZMod 5) + 4 = 3) := by
  decide

/-- `RobUni` of a 5-cycle with `z1 < z2 < z3` and `z0 < z4`. -/
theorem robUni5_path {z : ZMod 5 → ℝ} (h12 : z 1 < z 2) (h23 : z 2 < z 3) (h04 : z 0 < z 4) :
    RobUni z := by
  obtain ⟨a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23, a24, a31, a32, a33, a34,
    a41, a42, a43, a44⟩ := zmod5_add_tab
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
    a24, a31, a32, a33, a34, a41, a42, a43, a44] at h1 h2 h3 h4 <;>
  linarith only [h23, h4, h12, h1, h04, h2, h3]

end Minimality.C2Up025
