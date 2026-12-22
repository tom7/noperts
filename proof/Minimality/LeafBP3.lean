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
  Minimality.T24.ViewGen Minimality.O38Pencil Minimality.A94 Minimality.A100
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

/-! ### the view `T = l A - B + y C` -/

/-- `T l y = l (x0 - x1) - (x2 - x1) + y (x6 - x1)`. -/
noncomputable def P3Tv (x : Fin 7 → ℝ³) (l y : ℝ) : ℝ³ := l • (x 0 - x 1) - (x 2 - x 1) + y • (x 6 - x 1)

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

theorem z0T (x : Fin 7 → ℝ³) (l y : ℝ) :
    ⟪x 0 - x 1, P3Tv x l y⟫ = l * Gm x 0 0 + y * Gm x 0 2 - Gm x 0 1 := by
  unfold P3Tv; rw [p3_gm00, p3_gm01, p3_gm02]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring

theorem p3_e3 (F : S0xFac 9 s0x_S24 x) : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
  have y := TailK1aClose.yf_obl F 3
  have h := (M4.type24OfFac F).eq3
  rw [y.1, y.2.1, y.2.2]; linarith

theorem yf5_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  rw [(TailK1aClose.yf_obl F 5).2.2]; exact (M4.type24OfFac F).X6_pos (v := 5) (by decide)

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

theorem fac3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hP : LeafB.PW x F s t) :
    F.f 3 (x 2) - F.f 3 (x 1) < 0 ∧ 0 < F.f 3 (x 6) - F.f 3 (x 1) := by
  obtain ⟨hp0, hq0, hr0⟩ := A100g.yf3_pos (F := F)
  have hp1 : Yf x 3 0 < 1 := by rw [(TailK1aClose.yf_obl F 3).1]; exact hP.p1
  have hf5 := yf5_pos F
  have hW : 0 < (1 - Yf x 4 0) * Yf x 5 2 - (1 - Yf x 5 0) * Yf x 4 2 := by
    have h := hP.W
    unfold LeafB.WW at h
    rwa [← (TailK1aClose.yf_obl F 4).1, ← (TailK1aClose.yf_obl F 4).2.2,
      ← (TailK1aClose.yf_obl F 5).1, ← (TailK1aClose.yf_obl F 5).2.2] at h
  have f2_0 := F.zero 2 0 (by decide); have f2_2 := F.zero 2 2 (by decide)
  have f2_5 := F.zero 2 5 (by decide); have f2_1 := F.neg 2 1 (by decide)
  have f2_4 := F.neg 2 4 (by decide)
  have f3_0 := F.zero 3 0 (by decide); have f3_3 := F.zero 3 3 (by decide)
  have f3_4 := F.zero 3 4 (by decide); have f3_5 := F.zero 3 5 (by decide)
  have f3_1 := F.neg 3 1 (by decide); have f3_2 := F.neg 3 2 (by decide)
  have hκ0 : 0 < -F.f 3 (x 1) := neg_pos.2 f3_1
  have hbq : F.f 3 (x 2) - F.f 3 (x 1) < -F.f 3 (x 1) := by linarith
  have E4 := coordf F 3 4
  have E5 := coordf F 3 5
  have E3 := coordf F 3 3
  rw [f3_4, f3_0] at E4; rw [f3_5, f3_0] at E5; rw [f3_3, f3_0] at E3
  have c4 := coordf F 2 4
  have c5 := coordf F 2 5
  rw [f2_0, f2_2] at c4 c5; rw [f2_5] at c5
  have hZ : 0 < Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1) - Yf x 4 2 * (1 - Yf x 5 0 - Yf x 5 1) := by
    have hid : F.f 2 (x 1) * (Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1) -
        Yf x 4 2 * (1 - Yf x 5 0 - Yf x 5 1)) = Yf x 5 2 * F.f 2 (x 4) := by
      linear_combination (-Yf x 5 2) * c4 + Yf x 4 2 * c5
    by_contra hh; push Not at hh
    have h1 := mul_neg_of_pos_of_neg hf5 f2_4
    have h2 := mul_nonneg_of_nonpos_of_nonpos f2_1.le hh
    linarith
  have hDb : (Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) * (F.f 3 (x 2) - F.f 3 (x 1)) =
      -((-F.f 3 (x 1)) * ((1 - Yf x 4 0) * Yf x 5 2 - (1 - Yf x 5 0) * Yf x 4 2)) := by
    linear_combination (Yf x 5 2) * E4 - (Yf x 4 2) * E5
  have hDpos : 0 < Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2 := by
    by_contra hh; push Not at hh
    have h1 := mul_nonneg_of_nonpos_of_nonpos hh (sub_nonpos.2 hbq.le)
    have h2 := mul_pos hκ0 hW
    nlinarith
  have hbn : F.f 3 (x 2) - F.f 3 (x 1) < 0 := by
    by_contra hh; push Not at hh
    have h1 := mul_nonneg hDpos.le hh
    have h2 := mul_pos hκ0 hW
    linarith
  refine ⟨hbn, ?_⟩
  have h3 : Yf x 3 2 * (F.f 3 (x 6) - F.f 3 (x 1)) =
      (1 - Yf x 3 0) * (-F.f 3 (x 1)) - Yf x 3 1 * (F.f 3 (x 2) - F.f 3 (x 1)) := by
    linear_combination (-1 : ℝ) * E3
  by_contra hh; push Not at hh
  have h1 := mul_nonpos_of_nonneg_of_nonpos hr0.le hh
  have h2 := mul_pos hq0 (neg_pos.2 hbn)
  have h4 := mul_pos hκ0 (sub_pos.2 hp1)
  nlinarith

end Minimality.LeafBP3
