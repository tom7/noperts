module

public import Minimality.Sym24Transport
public import Minimality.M4Type24

/-!
# Type 24: the coordinates of the mirror image under `(2 6)(4 5)`

`oblX0`, `oblX2`, `oblX6`, `omega3`, `omega4`, `omega5` of `x ∘ pi24`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.Sym

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell Minimality.T24.M4

/-! ### Frame Coordinate Transport under `x ∘ pi24` -/

@[simp] theorem pi24_0 : pi24 0 = 0 := by decide
@[simp] theorem pi24_1 : pi24 1 = 1 := by decide
@[simp] theorem pi24_2 : pi24 2 = 6 := by decide
@[simp] theorem pi24_3 : pi24 3 = 3 := by decide
@[simp] theorem pi24_4 : pi24 4 = 5 := by decide
@[simp] theorem pi24_5 : pi24 5 = 4 := by decide
@[simp] theorem pi24_6 : pi24 6 = 2 := by decide

@[simp] theorem sig24_6 : sig24 6 = 8 := by decide

private theorem det24_comp_pi24 (x : Fin 7 → ℝ³) :
    det24 (x ∘ pi24) = -det24 x := by
  simp only [det24, Function.comp_apply, pi24_0, pi24_1, pi24_2, pi24_6, vol3]
  ring

theorem oblX0_comp_pi24 (x : Fin 7 → ℝ³) (v : Fin 7) :
    oblX0 (x ∘ pi24) v = oblX0 x (pi24 v) := by
  simp only [oblX0, det24_comp_pi24, Function.comp_apply, pi24_1, pi24_2, pi24_6]
  have h : vol3 (x (pi24 v) - x 1) (x 6 - x 1) (x 2 - x 1) =
      -vol3 (x (pi24 v) - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [vol3]; ring
  rw [h, neg_div_neg_eq]

theorem oblX2_comp_pi24 (x : Fin 7 → ℝ³) (v : Fin 7) :
    oblX2 (x ∘ pi24) v = oblX6 x (pi24 v) := by
  simp only [oblX2, oblX6, det24_comp_pi24, Function.comp_apply, pi24_0, pi24_1, pi24_6]
  have h : vol3 (x 0 - x 1) (x (pi24 v) - x 1) (x 2 - x 1) =
      -vol3 (x 0 - x 1) (x 2 - x 1) (x (pi24 v) - x 1) := by
    simp only [vol3]; ring
  rw [h, neg_div_neg_eq]

theorem oblX6_comp_pi24 (x : Fin 7 → ℝ³) (v : Fin 7) :
    oblX6 (x ∘ pi24) v = oblX2 x (pi24 v) := by
  simp only [oblX6, oblX2, det24_comp_pi24, Function.comp_apply, pi24_0, pi24_1, pi24_2]
  have h : vol3 (x 0 - x 1) (x 6 - x 1) (x (pi24 v) - x 1) =
      -vol3 (x 0 - x 1) (x (pi24 v) - x 1) (x 6 - x 1) := by
    simp only [vol3]; ring
  rw [h, neg_div_neg_eq]

theorem omega3_comp_pi24 (x : Fin 7 → ℝ³) :
    omega3 (x ∘ pi24) = omega3 x := by
  simp only [omega3, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3]
  ring

theorem omega4_comp_pi24 (x : Fin 7 → ℝ³) :
    omega4 (x ∘ pi24) = omega5 x := by
  simp only [omega4, omega5, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_4]

private theorem omega5_comp_pi24 (x : Fin 7 → ℝ³) :
    omega5 (x ∘ pi24) = omega4 x := by
  simp only [omega5, omega4, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_5]

theorem Delta24_comp_pi24 (x : Fin 7 → ℝ³) :
    Delta24 (x ∘ pi24) = Delta24 x := by
  simp only [Delta24, omega3_comp_pi24, omega4_comp_pi24, omega5_comp_pi24]
  ring

theorem cbarIn_comp_pi24 (x : Fin 7 → ℝ³) :
    CbarIn (x ∘ pi24) ↔ CbarIn x := by
  simp only [CbarIn, omega3_comp_pi24, omega4_comp_pi24, omega5_comp_pi24, Delta24_comp_pi24]
  tauto

end Minimality.T24.Sym
