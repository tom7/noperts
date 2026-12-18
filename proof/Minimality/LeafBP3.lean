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

def rmP3 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem rmP3_inj : Function.Injective rmP3 := by decide
theorem rmP3_cyc : S0xCycUD s0x_S24 rmP3 ({1, 3, 4, 8} : Finset (Fin 9)) {0, 2, 5, 6, 7} := by decide +kernel
theorem rmP3_ok : cnfRU 5 [[(1,0)], [(2,1)], [(3,2)], [(4,0), (0,4)], [(4,1), (1,4)], [(4,2), (2,4)], [(4,3), (3,4)]] = true := by decide +kernel

/-- Strict view `b`: facets `1,3,4,8` up, `0,2,5,6,7` down, depths `z6 < z1 < z0`, `z3 < z6`: `LexAny`. -/
theorem p3_lexAny (F : S0xFac 9 s0x_S24 x) (b : ℝ³)
    (u1 : 0 < ⟪F.N 1, b⟫) (u3 : 0 < ⟪F.N 3, b⟫) (u4 : 0 < ⟪F.N 4, b⟫) (u8 : 0 < ⟪F.N 8, b⟫)
    (d0 : ⟪F.N 0, b⟫ < 0) (d2 : ⟪F.N 2, b⟫ < 0) (d5 : ⟪F.N 5, b⟫ < 0) (d6 : ⟪F.N 6, b⟫ < 0)
    (d7 : ⟪F.N 7, b⟫ < 0)
    (z10 : ⟪x 1, b⟫ < ⟪x 0, b⟫) (z61 : ⟪x 6, b⟫ < ⟪x 1, b⟫) (z36 : ⟪x 3, b⟫ < ⟪x 6, b⟫) :
    Gen.LexAny F := by
  obtain ⟨e, he, hxe⟩ := generic_e F
  have htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b 0 e v w ∨ Zl100 x b 0 e w v := by
    intro v w hvw
    have h := lexpos3_dich (a := ⟪x w, b⟫ - ⟪x v, b⟫) (b := ⟪x w, (0 : ℝ³)⟫ - ⟪x v, (0 : ℝ³)⟫)
      (c := ⟪x w, e⟫ - ⟪x v, e⟫) (by rw [← inner_sub_left]; exact hxe v w hvw)
    rcases h with h | h
    · left; exact h
    · right; unfold Zl100 zt LexLt3; simpa using h
  have zl : ∀ v w : Fin 7, ⟪x v, b⟫ < ⟪x w, b⟫ → Zl100 x b 0 e v w := fun v w h =>
    Q2a.lex _ (Or.inl (sub_pos.2 h) : Q2a (⟪x w, b⟫ - ⟪x v, b⟫) _)
  have lp : ∀ t, 0 < ⟪F.N t, b⟫ → LP F b 0 e t := fun t h => Q2a.lex _ (Or.inl h)
  have ln : ∀ t, ⟪F.N t, b⟫ < 0 → LN F b 0 e t := fun t h =>
    Q2a.lex _ (Or.inl (neg_pos.2 h) : Q2a (-⟪F.N t, b⟫) (-⟪F.N t, (0 : ℝ³)⟫))
  refine lexAny_core (k := 5) F b 0 e rmP3 (by norm_num) rmP3_inj _ _ rmP3_cyc ?_ ?_
    [[(1,0)], [(2,1)], [(3,2)], [(4,0), (0,4)], [(4,1), (1,4)], [(4,2), (2,4)], [(4,3), (3,4)]]
    ?_ rmP3_ok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [lp _ u1, lp _ u3, lp _ u4, lp _ u8]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [ln _ d0, ln _ d2, ln _ d5, ln _ d6, ln _ d7]
  · simp only [CnfP, AllP, AnyP]
    exact ⟨zl 1 0 z10, zl 6 1 z61, zl 3 6 z36, htri 5 0 (by decide), htri 5 1 (by decide),
      htri 5 6 (by decide), htri 5 3 (by decide)⟩


/-! ### the view `T = l A - B + y C` -/

/-- `T l y = l (x0 - x1) - (x2 - x1) + y (x6 - x1)`. -/
noncomputable def P3Tv (x : Fin 7 → ℝ³) (l y : ℝ) : ℝ³ := l • (x 0 - x 1) - (x 2 - x 1) + y • (x 6 - x 1)

theorem facetT (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (l y : ℝ) :
    ⟪F.N t, P3Tv x l y⟫ = l * (F.f t (x 0) - F.f t (x 1)) - (F.f t (x 2) - F.f t (x 1)) +
      y * (F.f t (x 6) - F.f t (x 1)) := by
  unfold P3Tv
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub,
    F.inner_sub, F.inner_sub]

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

theorem z2T (x : Fin 7 → ℝ³) (l y : ℝ) :
    ⟪x 2 - x 1, P3Tv x l y⟫ = l * Gm x 0 1 + y * Gm x 1 2 - Gm x 1 1 := by
  unfold P3Tv; rw [p3_gm11, p3_gm01, p3_gm12, real_inner_comm (x 2 - x 1) (x 0 - x 1)]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring

theorem z6T (x : Fin 7 → ℝ³) (l y : ℝ) :
    ⟪x 6 - x 1, P3Tv x l y⟫ = l * Gm x 0 2 + y * Gm x 2 2 - Gm x 1 2 := by
  unfold P3Tv; rw [p3_gm22, p3_gm02, p3_gm12, real_inner_comm (x 6 - x 1) (x 0 - x 1),
    real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring

theorem zvT (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (l y : ℝ) :
    ⟪x v - x 1, P3Tv x l y⟫ = Yf x v 0 * ⟪x 0 - x 1, P3Tv x l y⟫ + Yf x v 1 * ⟪x 2 - x 1, P3Tv x l y⟫ +
      Yf x v 2 * ⟪x 6 - x 1, P3Tv x l y⟫ := by
  rw [A88.a88_xi_eq F v]
  simp only [inner_add_left, real_inner_smul_left]

theorem p3_depth_sub (v : Fin 7) (b : ℝ³) : ⟪x v, b⟫ - ⟪x 1, b⟫ = ⟪x v - x 1, b⟫ := by rw [inner_sub_left]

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

theorem p3_fac6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hP : LeafB.PW x F s t) (l y : ℝ)
    (hl1 : l < 1) (hyp : y * Yf x 3 0 ≤ l * Yf x 3 2) :
    ⟪F.N 6, P3Tv x l y⟫ < 0 := by
  have hCR := hP.cr
  obtain ⟨hp0, hq0, hr0⟩ := A100g.yf3_pos (F := F)
  have hpq := (A11.pq_pr_gt hCR hP.q1 hP.r1).1
  have f6_2 := F.zero 6 2 (by decide); have f6_3 := F.zero 6 3 (by decide)
  have f6_5 := F.zero 6 5 (by decide); have f6_1 := F.neg 6 1 (by decide)
  have j6 : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by rw [← F.inner_sub]; exact hP.j6
  have h := coordf F 6 3
  rw [f6_3, f6_2] at h
  rw [facetT, f6_2]
  have hkey : Yf x 3 0 * (l * (F.f 6 (x 0) - F.f 6 (x 1)) - (0 - F.f 6 (x 1)) +
      y * (F.f 6 (x 6) - F.f 6 (x 1))) =
      F.f 6 (x 1) * (Yf x 3 0 - l * (1 - Yf x 3 1)) +
        (F.f 6 (x 6) - F.f 6 (x 1)) * (y * Yf x 3 0 - l * Yf x 3 2) := by
    linear_combination (-l) * h
  have h1 : 0 < Yf x 3 0 - l * (1 - Yf x 3 1) := by
    have hq1 := hP.q1
    have : l * (1 - Yf x 3 1) ≤ 1 * (1 - Yf x 3 1) := mul_le_mul_of_nonneg_right hl1.le (by linarith)
    linarith
  have hs : Yf x 3 0 * (l * (F.f 6 (x 0) - F.f 6 (x 1)) - (0 - F.f 6 (x 1)) +
      y * (F.f 6 (x 6) - F.f 6 (x 1))) < 0 := by
    rw [hkey]
    have a1 := mul_neg_of_neg_of_pos f6_1 h1
    have a2 := mul_nonpos_of_nonneg_of_nonpos j6 (sub_nonpos.2 hyp)
    linarith
  by_contra hh; push Not at hh
  have := mul_nonneg hp0.le hh
  linarith

/-- all the facet and depth conditions of the view `P3Tv x l y` except facet 8, as real inequalities. -/
theorem p3_view (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hP : LeafB.PW x F s t) (l y : ℝ)
    (hl0 : 0 < l) (hl1 : l < 1) (hy0 : 0 < y) (hly : 0 < l + y - 1)
    (hz0 : 0 < l * Gm x 0 0 + y * Gm x 0 2 - Gm x 0 1)
    (hz6 : l * Gm x 0 2 + y * Gm x 2 2 - Gm x 1 2 < 0)
    (hz36 : Yf x 3 0 * (l * Gm x 0 0 + y * Gm x 0 2 - Gm x 0 1) +
      Yf x 3 1 * (l * Gm x 0 1 + y * Gm x 1 2 - Gm x 1 1) +
      (Yf x 3 2 - 1) * (l * Gm x 0 2 + y * Gm x 2 2 - Gm x 1 2) < 0)
    (hyp : y * Yf x 3 0 ≤ l * Yf x 3 2) (hy7 : y < 1 + l * omega3 x)
    (h8 : 0 < ⟪F.N 8, P3Tv x l y⟫) : False := by
  have hCR := hP.cr
  have hr := hP.r1
  have f1_0 := F.zero 1 0 (by decide); have f1_1 := F.zero 1 1 (by decide)
  have f1_6 := F.zero 1 6 (by decide); have f1_2 := F.neg 1 2 (by decide)
  have f0_0 := F.zero 0 0 (by decide); have f0_1 := F.zero 0 1 (by decide)
  have f0_2 := F.zero 0 2 (by decide); have f0_6 := F.neg 0 6 (by decide)
  have f5_1 := F.zero 5 1 (by decide); have f5_2 := F.zero 5 2 (by decide)
  have f5_6 := F.zero 5 6 (by decide); have f5_0 := F.neg 5 0 (by decide)
  have f2_0 := F.zero 2 0 (by decide); have f2_2 := F.zero 2 2 (by decide)
  have f2_1 := F.neg 2 1 (by decide)
  have f2_6 := A100g.m_pos hCR hr
  have f7_2 := F.zero 7 2 (by decide); have f7_6 := F.zero 7 6 (by decide)
  have f7_1 := F.neg 7 1 (by decide)
  have f4_0 := F.zero 4 0 (by decide); have f4_6 := F.zero 4 6 (by decide)
  have f4_1 := F.neg 4 1 (by decide); have f4_2 := F.neg 4 2 (by decide)
  have f3_0 := F.zero 3 0 (by decide)
  have d0 : ⟪F.N 0, P3Tv x l y⟫ < 0 := by
    rw [facetT, f0_0, f0_1, f0_2]
    have := mul_pos hy0 (neg_pos.2 f0_6); linarith
  have u1 : 0 < ⟪F.N 1, P3Tv x l y⟫ := by
    rw [facetT, f1_0, f1_1, f1_6]; linarith
  have d5 : ⟪F.N 5, P3Tv x l y⟫ < 0 := by
    rw [facetT, f5_1, f5_2, f5_6]
    have := mul_pos hl0 (neg_pos.2 f5_0); linarith
  have d2 : ⟪F.N 2, P3Tv x l y⟫ < 0 := by
    rw [facetT, f2_0, f2_2]
    have h1 := mul_pos (sub_pos.2 hl1) (neg_pos.2 f2_1)
    have h2 := mul_nonneg hy0.le (sub_pos.2 f2_6).le
    linarith
  have d7 : ⟪F.N 7, P3Tv x l y⟫ < 0 := by
    rw [facetT, f7_2, f7_6, p3_fac7 F]
    have := mul_pos (neg_pos.2 f7_1) (sub_pos.2 hy7)
    linarith
  have d6 := p3_fac6 F hP l y hl1 hyp
  have u4 : 0 < ⟪F.N 4, P3Tv x l y⟫ := by
    rw [facetT, f4_0, f4_6]
    have := mul_pos (neg_pos.2 f4_1) hly
    linarith
  have u3 : 0 < ⟪F.N 3, P3Tv x l y⟫ := by
    obtain ⟨hbn, hcc⟩ := fac3 F hP
    rw [facetT, f3_0]
    have := mul_pos hl0 (neg_pos.2 (F.neg 3 1 (by decide)))
    have := mul_pos hy0 hcc
    linarith
  have z10 : ⟪x 1, P3Tv x l y⟫ < ⟪x 0, P3Tv x l y⟫ := by
    have := p3_depth_sub (x := x) 0 (P3Tv x l y); rw [z0T] at this; linarith
  have z61 : ⟪x 6, P3Tv x l y⟫ < ⟪x 1, P3Tv x l y⟫ := by
    have := p3_depth_sub (x := x) 6 (P3Tv x l y); rw [z6T] at this; linarith
  have z36 : ⟪x 3, P3Tv x l y⟫ < ⟪x 6, P3Tv x l y⟫ := by
    have h3 := p3_depth_sub (x := x) 3 (P3Tv x l y)
    have h6 := p3_depth_sub (x := x) 6 (P3Tv x l y)
    rw [zvT F 3, z0T, z2T, z6T] at h3; rw [z6T] at h6
    linarith
  exact hCR.2.1.1.2.2.2.1 (p3_lexAny F (P3Tv x l y) u1 u3 u4 h8 d0 d2 d5 d6 d7 z10 z61 z36)


theorem aff_ev (f : ℝ → ℝ) (hf : Continuous f) (h0 : 0 < f 0) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < f ε :=
  ((hf.tendsto 0).eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

/-- the pure-real limit facts at `l = 1`, `y = Y0 = (j - k)/Y`. -/
theorem limit_real (g X Y G01 G02 G12 p q r w : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (h01 : G01 ≤ 0) (h02 : G02 ≤ 0) (h12 : G12 ≤ 0) (hj : G02 < G12)
    (hp : 0 < p) (hq0 : 0 < q) (hq : q ≤ 1) (hr : r ≤ 1) (e3 : p * w = q + r - 1)
    (r1 : 0 ≤ -g + w * X + (w - 1) * (-G01)) (r2 : 0 ≤ -g + w * Y + (w - 1) * (-G02))
    (c1 : w * (-G02) < g) :
    0 < (G12 - G02) / Y ∧ (G12 - G02) / Y < w ∧ 0 < g + (G12 - G02) / Y * G02 - G01 ∧
    p * (g + (G12 - G02) / Y * G02 - G01) + q * (G01 + (G12 - G02) / Y * G12 - X) < 0 ∧
    p * ((G12 - G02) / Y) < r := by
  have hy0 : 0 < (G12 - G02) / Y := div_pos (by linarith) hY
  have hyw : (G12 - G02) / Y < w := by
    rw [div_lt_iff₀ hY]; nlinarith
  set y0 := (G12 - G02) / Y with hy0d
  have hG02 : G02 < 0 := by linarith
  refine ⟨hy0, hyw, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_pos.2 hyw).le (neg_nonneg.2 h02)]
  · have a1 : 0 ≤ y0 * (-G12) := mul_nonneg hy0.le (neg_nonneg.2 h12)
    have a2 : 0 < p * y0 * (-G02) := mul_pos (mul_pos hp hy0) (neg_pos.2 hG02)
    have a3 : 0 ≤ (1 - r) * (X - G01) := mul_nonneg (by linarith) (by linarith)
    have a4 : 0 ≤ q * (y0 * (-G12)) := mul_nonneg hq0.le a1
    nlinarith
  · nlinarith

theorem part3_proof : LeafB.Part3_JK := by
  intro x F s t hP hj
  by_contra hJ
  have hCR := hP.cr
  have hq := hP.q1
  have hr := hP.r1
  have hO := hCR.1
  obtain ⟨hg, hX, hY, h01, h02, h12, -⟩ := A590.gram_facts F hO
  obtain ⟨hp0, hq0, hr0⟩ := A100g.yf3_pos (F := F)
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have e3 := p3_e3 F
  have HR := Wire60.holeRows_of_qr hCR hq hr
  have c1 := A46.cap_first hCR hq hr e3
  obtain ⟨-, hR2⟩ := A46b.gram_strict F hCR hq hr
  obtain ⟨hL1, hLw, hL0, hL3, hL5⟩ := limit_real (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2)
    (Gm x 1 2) (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) (omega3 x) hX hY h01 h02 h12 hj hp0 hq0 hq hr e3
    HR.1 HR.2.2.1 c1
  set Y0 := (Gm x 1 2 - Gm x 0 2) / Gm x 2 2 with hY0
  have hY0m : Y0 * Gm x 2 2 = Gm x 1 2 - Gm x 0 2 := by rw [hY0]; field_simp
  -- facet 8
  have f8_3 := F.zero 8 3 (by decide); have f8_4 := F.zero 8 4 (by decide)
  have f8_6 := F.zero 8 6 (by decide); have f8_1 := F.neg 8 1 (by decide)
  have hκ8 : 0 < -F.f 8 (x 1) := neg_pos.2 f8_1
  have hB8 : F.f 8 (x 2) - F.f 8 (x 1) ≤ 0 := by
    have : A59.J8 F = ⟪F.N 8, x 2 - x 1⟫ / -F.f 8 (x 1) := rfl
    rw [this, F.inner_sub] at hJ
    push Not at hJ
    have := (div_nonpos_iff.1 hJ)
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have E8 := coordf F 8 3
  rw [f8_3, f8_6] at E8
  -- limit value of the facet-8 form
  have hT8_0 : 0 < (F.f 8 (x 0) - F.f 8 (x 1)) - (F.f 8 (x 2) - F.f 8 (x 1)) + Y0 * (-F.f 8 (x 1)) := by
    have key : Yf x 3 0 * ((F.f 8 (x 0) - F.f 8 (x 1)) - (F.f 8 (x 2) - F.f 8 (x 1)) + Y0 * (-F.f 8 (x 1))) =
        (1 - Yf x 3 2) * (-F.f 8 (x 1)) - (Yf x 3 0 + Yf x 3 1) * (F.f 8 (x 2) - F.f 8 (x 1)) +
          Yf x 3 0 * Y0 * (-F.f 8 (x 1)) := by
      linear_combination (-1 : ℝ) * E8
    have a1 : 0 ≤ (1 - Yf x 3 2) * (-F.f 8 (x 1)) := mul_nonneg (by linarith) hκ8.le
    have a2 : 0 ≤ -(Yf x 3 0 + Yf x 3 1) * (F.f 8 (x 2) - F.f 8 (x 1)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hB8
    have a3 : 0 < Yf x 3 0 * Y0 * (-F.f 8 (x 1)) := mul_pos (mul_pos hp0 hL1) hκ8
    by_contra hh; push Not at hh
    have := mul_nonpos_of_nonneg_of_nonpos hp0.le hh
    nlinarith
  -- the eps-family
  let yy : ℝ → ℝ := fun ε => Y0 - ε * (1 + (-Gm x 0 2) / Gm x 2 2)
  have hz : ∀ ε : ℝ, (1 - ε) * Gm x 0 2 + yy ε * Gm x 2 2 - Gm x 1 2 = -ε * Gm x 2 2 := by
    intro ε
    have : yy ε * Gm x 2 2 = Y0 * Gm x 2 2 - ε * (Gm x 2 2 + (-Gm x 0 2)) := by
      simp only [yy]; field_simp
    linear_combination this + hY0m
  have e1 := aff_ev (fun ε : ℝ => 1 - ε) (by fun_prop) (by simp)
  have e2 := aff_ev (fun ε : ℝ => yy ε) (by simp only [yy]; fun_prop) (by simpa [yy] using hL1)
  have e3' := aff_ev (fun ε : ℝ => (1 - ε) + yy ε - 1) (by simp only [yy]; fun_prop)
    (by simp only [yy]; norm_num; linarith)
  have e4 := aff_ev (fun ε : ℝ => (1 - ε) * Gm x 0 0 + yy ε * Gm x 0 2 - Gm x 0 1)
    (by simp only [yy]; fun_prop) (by simp only [yy]; norm_num; linarith)
  have e5 := aff_ev (fun ε : ℝ => -(Yf x 3 0 * ((1 - ε) * Gm x 0 0 + yy ε * Gm x 0 2 - Gm x 0 1) +
        Yf x 3 1 * ((1 - ε) * Gm x 0 1 + yy ε * Gm x 1 2 - Gm x 1 1) +
        (Yf x 3 2 - 1) * ((1 - ε) * Gm x 0 2 + yy ε * Gm x 2 2 - Gm x 1 2)))
    (by simp only [yy]; fun_prop) (by
      have h6 : (1 - 0) * Gm x 0 2 + Y0 * Gm x 2 2 - Gm x 1 2 = 0 := by linear_combination hY0m
      simp only [yy]; norm_num at h6 ⊢
      rw [h6]; linarith)
  have e6 := aff_ev (fun ε : ℝ => (1 - ε) * Yf x 3 2 - yy ε * Yf x 3 0)
    (by simp only [yy]; fun_prop) (by simp only [yy]; norm_num; linarith)
  have e7 := aff_ev (fun ε : ℝ => 1 + (1 - ε) * omega3 x - yy ε)
    (by simp only [yy]; fun_prop) (by simp only [yy]; norm_num; linarith)
  have e8 := aff_ev (fun ε : ℝ => (1 - ε) * (F.f 8 (x 0) - F.f 8 (x 1)) - (F.f 8 (x 2) - F.f 8 (x 1)) +
        yy ε * (-F.f 8 (x 1))) (by simp only [yy]; fun_prop) (by simp only [yy]; norm_num; linarith)
  have hev := e1.and (e2.and (e3'.and (e4.and (e5.and (e6.and (e7.and e8))))))
  obtain ⟨ε, ⟨hl0, hy0, hly, hz0, hz36', hyp', hy7', h8'⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  refine p3_view F hP (1 - ε) (yy ε) hl0 (by linarith) hy0 hly hz0 ?_ ?_ ?_ ?_ ?_
  · rw [hz]; nlinarith
  · have h6 := hz ε
    have : (Yf x 3 2 - 1) * ((1 - ε) * Gm x 0 2 + yy ε * Gm x 2 2 - Gm x 1 2) =
      (Yf x 3 2 - 1) * (-ε * Gm x 2 2) := by rw [h6]
    linarith
  · linarith
  · linarith
  · rw [facetT, F.zero 8 6 (by decide)]; linarith

end Minimality.LeafBP3
