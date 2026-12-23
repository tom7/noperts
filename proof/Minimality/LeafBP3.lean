module

public import Minimality.LeafB
public import Minimality.A46b
public import Minimality.A590
public import Minimality.A11
public import Minimality.Wire60

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafBP3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.O38Pencil Minimality.A100
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

/-! ### the view `T = l A - B + y C` -/

theorem coordf (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = Yf x v 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x v 1 * (F.f t (x 2) - F.f t (x 1)) + Yf x v 2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [← F.inner_sub, A88.a88_xi_eq F v]
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

theorem p3_gm00 (x : Fin 7 → ℝ³) : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
theorem p3_gm01 (x : Fin 7 → ℝ³) : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
theorem p3_gm02 (x : Fin 7 → ℝ³) : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
theorem p3_gm11 (x : Fin 7 → ℝ³) : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
theorem p3_gm12 (x : Fin 7 → ℝ³) : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
theorem p3_gm22 (x : Fin 7 → ℝ³) : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]

private theorem p3_e3 (F : S0xFac 9 s0x_S24 x) : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
  have y := TailK1aClose.yf_obl F 3
  have h := (M4.type24OfFac F).eq3
  rw [y.1, y.2.1, y.2.2]; linarith

theorem p3_fac7 (F : S0xFac 9 s0x_S24 x) : F.f 7 (x 0) = F.f 7 (x 1) * (1 + omega3 x) := by
  obtain ⟨hp0, -, -⟩ := A100g.yf3_pos (F := F)
  have e3 := p3_e3 F
  have h := coordf F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h
  have : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1) * (1 + omega3 x)) = 0 := by
    linear_combination (-1 : ℝ) * h + (-F.f 7 (x 1)) * e3
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hp0.ne'
  · linarith

end Minimality.LeafBP3
