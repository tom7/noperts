module

public import Minimality.ChainTails3

/-!
# ChainTails4 — Narrowing `ChainTailG12_12a`, `ChainTailG12_12b`, and `ChainTailG11b_rem` (`HT236`)

Applies `G12a` (`g9_016_up`), `G4` (`G4_ob1_016_or_012_up`), `G6 / MO1` (`G6_mo1_geom`),
`G9a` (`g9a_126_up_at_V5`, `g9a_126_up_at_V4`), and `G0c` (`G0c_lc025_or_fail`, `G0c_lc046_or_fail`)
to strictly narrow `ChainTailG12_12a`, `ChainTailG12_12b`, and `ChainTailG11b_rem` into
`ChainTailG12_12a_rem`, `ChainTailG12_12b_rem`, and `ChainTailG11b_rem2`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails2 Minimality.ChainTails3

namespace Minimality.ChainTails4

private theorem yf_p52 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    rw [h0, h1, h2]; exact hC.2.2.1
  rcases div_pos_iff.mp ho5 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
    linarith only [h2, h, hpos]

/-! ### 0. `G6 / MO1` (`c1_025`, `c2_025`) and `0-2-6` triangle closer -/

/-- `H_5(x6) ≤ 1` indicator `c1 = w0 + w1 - o5 * w2` in `G6_mo1_geom`. -/
@[expose] public noncomputable def c1_025 (x : Fin 7 → ℝ³) : ℝ :=
  w0G (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
  w1G (Gm x 0 0) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
  o5_of x * w2G (Gm x 0 0) (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)

/-- `H_4(x2) ≤ 1` indicator `c2 = w0 + w2 - o4 * w1` in `G6_mo1_geom`. -/
@[expose] public noncomputable def c2_025 (x : Fin 7 → ℝ³) : ℝ :=
  w0G (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
  w2G (Gm x 0 0) (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
  ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) *
    w1G (Gm x 0 0) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)

/-- Triangle `0-2-6` closer at `V025 x`: if `016, 126` are strictly UP and `046, 236` are strictly
DOWN at `V025 x` with `¬ LC025Tie x F`, `CoreRestDomain` yields `False`. -/
public theorem v025_026_contra {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf4 : ⟪F.N 4, V025 x⟫ < 0) (hf7 : ⟪F.N 7, V025 x⟫ < 0)
    (hntie : ¬ LC025Tie x F) : False := by
  rcases G0c_lc025_or_fail hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      hCR.2.1.1.2.1 hf1 hf5 with hL | hLex | hFail | hTie
  · exact hCR.2.2.1 hL
  · exact hCR.2.1.1.2.2.2.1 hLex
  · rcases hFail with h | h | h | h | h | h | h | h | h
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
    · linarith [h.2.1]
  · exact hntie hTie

/-! ### 1. Narrowing `ChainTailG12_12a` (`HT236` (1)) -/

/-! ### 2. Narrowing `ChainTailG12_12b` (`HT236` (2)) -/

/-! ### 3. Narrowing `ChainTailG11b_rem` (`HT236` (3)) -/

/-! ### 4. `A325` `G13_DUAL`, `BoxL3_F7_neg`, and `HT237` leaf reductions (`ChainTailG10DU_leaf`, `ChainTailG13_leaf`) -/

private theorem yf_p32' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

private theorem yf_p42' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

private theorem hid_c1_alg (g00 g11 g22 u01 u02 u12 d e f : ℝ) :
    (g00 * g11 - u01 ^ 2) * (f * (w0G g11 g22 u01 u02 u12 + w1G g00 g22 u01 u02 u12) -
      (d + e - 1) * w2G g00 g11 u01 u02 u12) =
    f * ((g11 + u01) + (g00 + u01)) * detG3 g00 g11 g22 u01 u02 u12 -
    ((g00 * g11 - u01 ^ 2) * (d + e - 1) - f * ((g11 + u01) * u02 + (g00 + u01) * u12)) *
      w2G g00 g11 u01 u02 u12 := by
  dsimp only [w0G, w1G, w2G, detG3]; ring

/-- **`[A325 G13_DUAL]`:** On `OB1 x` and `CbarIn x`, `S5_num x ≤ 0` (`mu ≥ o5`) unconditionally
forces `H3_num x < 0`, `H4_num x < 0`, and `0 < c1_025 x` (`H_5(x6) < 1`). -/
public theorem g13_dual {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hs5 : S5_num x ≤ 0) :
    H3_num x < 0 ∧ H4_num x < 0 ∧ 0 < c1_025 x := by
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hf := yf_p52 F hC
  have hr := yf_p32' F
  have hc := yf_p42' F
  have hk1 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hk3 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
  have hk4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h2_eq : ∀ v : Fin 7, F.f 2 (x v) - F.f 2 (x 1) =
      Yf x 5 2 * ⟪F.N 2, x v - x 1⟫ / Yf x 5 2 := fun v => by
    rw [F.inner_sub]; field_simp [hf.ne']
  have ev25 : F.f 2 (x 5) - F.f 2 (x 1) =
      Yf x 5 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 5 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
    have hsub : x 5 - x 1 =
        Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h5
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have h26 : Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) =
      (1 - Yf x 5 0 - Yf x 5 1) * (-F.f 2 (x 1)) := by linear_combination -ev25
  have ev23 : F.f 2 (x 3) - F.f 2 (x 1) =
      Yf x 3 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 3 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 3 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
    have hsub : x 3 - x 1 =
        Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev23
  have hn2_3 : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 - 1) -
      Yf x 3 2 * (Yf x 5 0 + Yf x 5 1 - 1)) = Yf x 5 2 * F.f 2 (x 3) := by
    linear_combination -(Yf x 5 2 * ev23 + Yf x 3 2 * h26)
  have h3_neg : Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 - 1) -
      Yf x 3 2 * (Yf x 5 0 + Yf x 5 1 - 1) < 0 := by
    nlinarith only [mul_neg_of_pos_of_neg hf hk3, hn2_3, hf, hk3, hk1]
  have ev24 : F.f 2 (x 4) - F.f 2 (x 1) =
      Yf x 4 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 4 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 4 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev24
  have hn2_4 : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) -
      Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) = Yf x 5 2 * F.f 2 (x 4) := by
    linear_combination -(Yf x 5 2 * ev24 + Yf x 4 2 * h26)
  have h4_neg : Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) -
      Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) < 0 := by
    nlinarith only [mul_neg_of_pos_of_neg hf hk4, hn2_4, hf, hk4, hk1]
  have hM22_eq : M22_012 x = Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by
    rw [M22_012_eq]; ring
  have hid3 : Yf x 5 2 * H3_num x =
      M22_012 x * (Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 - 1) -
        Yf x 3 2 * (Yf x 5 0 + Yf x 5 1 - 1)) + Yf x 3 2 * S5_num x := by
    dsimp only [H3_num, S5_num]; rw [hM22_eq]; ring
  have hid4 : Yf x 5 2 * H4_num x =
      M22_012 x * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) -
        Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) + Yf x 4 2 * S5_num x := by
    dsimp only [H4_num, S5_num]; rw [hM22_eq]; ring
  have hM22' : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hH3 : H3_num x < 0 := by nlinarith only [mul_neg_of_pos_of_neg hM22' h3_neg, mul_nonpos_of_nonneg_of_nonpos hr.le hs5, hid3, hM22', h3_neg, hr, hs5, hf]
  have hH4 : H4_num x < 0 := by nlinarith only [mul_neg_of_pos_of_neg hM22' h4_neg, mul_nonpos_of_nonneg_of_nonpos hc.le hs5, hid4, hM22', h4_neg, hc, hs5, hf]
  -- 0 < c1_025 x via n1_iff_alg identity
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hdet : 0 < detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
      (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    have hG : Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 = Gm x := by
      ext a b'; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
    have hdet_pos : 0 < (Gm x).det := by
      rw [← hG, Matrix.det_mul, Matrix.det_transpose]; exact mul_self_pos.mpr hE
    have hs10 : Gm x 1 0 = Gm x 0 1 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
    have hs20 : Gm x 2 0 = Gm x 0 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
    have hs21 : Gm x 2 1 = Gm x 1 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
    have hdet_eq : detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
        (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) = (Gm x).det := by
      rw [Matrix.det_fin_three, hs10, hs20, hs21]; dsimp only [detG3]; ring
    rw [hdet_eq]; exact hdet_pos
  have hD01 : 0 < (Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1)) := by linarith
  have hw2 : 0 < w2G (Gm x 0 0) (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [w2G]
    have hM : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
    have hA' : 0 < Gm x 1 1 + (-Gm x 0 1) := by linarith
    have hB' : 0 < Gm x 0 0 + (-Gm x 0 1) := by linarith
    linarith [mul_nonneg hA'.le hu02, mul_nonneg hB'.le hu12]
  have ho5_mul : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp [hf.ne']
  have hid_c1 : (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) * (Yf x 5 2 * c1_025 x) =
      Yf x 5 2 * ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) *
        detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
      S5_num x * w2G (Gm x 0 0) (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [c1_025, S5_num]
    rw [mul_sub (Yf x 5 2), ← mul_assoc (Yf x 5 2), ho5_mul]
    exact hid_c1_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
      (Yf x 5 0) (Yf x 5 1) (Yf x 5 2)
  have hc1_pos : 0 < c1_025 x := by
    have h1 : 0 < Yf x 5 2 * ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) *
        detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) :=
      mul_pos (mul_pos hf hD01) hdet
    have h2 : S5_num x * w2G (Gm x 0 0) (Gm x 1 1) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs5 hw2.le
    have hM : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by linarith
    have hprod : 0 < (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) * (Yf x 5 2 * c1_025 x) := by linarith
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hprod hM.le) hf.le
  exact ⟨hH3, hH4, hc1_pos⟩

end Minimality.ChainTails4
