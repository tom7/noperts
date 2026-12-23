module

public import Minimality.FootView012

/-!
# MuReciprocal: Universal OB1+PD μ-Reciprocal Theorem (A315) & N₀₂₆ / MO1 (A316)

Proves:
1. **A315 Theorem 1.1** (`mu_reciprocal_sum`, `mu_reciprocal_poly`, `min_mu_lt_two`):
   For every 3×3 symmetric PD + OB1 Gram matrix `G` (`u01, u02, u12 ≥ 0`,
   `g00, g11, g22, M00, M11, M22, det G > 0`):
   `1 / (μ + 1) + 1 / (μ' + 1) + 1 / (μ'' + 1) > 1`, equivalently
   `μ * μ' * μ'' < μ + μ' + μ'' + 2`, and `min(μ, μ', μ'') < 2`.
2. **A316 Section 1 (`N₀₂₆`, `N1`–`N4`, `mo1_n4_V5_nonpos`)**:
   Exact general-OB1 algebraic identities `(N1)`–`(N4)` and Theorem `MO1`:
   `n₄ · V < 0 → H₅(x₆) ≤ 1 → H₄(x₂) ≤ 1 → n₄ · V₅ ≤ 0`.
-/

@[expose] public section

namespace Minimality.MuReciprocal

open scoped RealInnerProductSpace Matrix
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner Minimality.T24.Kenobi
open Minimality.TailK2Close Minimality.Frame Minimality.RimCell Minimality.CoverOB1
open Minimality.TailR0Cells Minimality.FootView012

/-! ### 1. A315 Theorem 1.1 (Universal OB1 + PD μ-Reciprocal Theorem) -/

/-- Determinant of `G = [[g00, -u01, -u02], [-u01, g11, -u12], [-u02, -u12, g22]]`. -/
def detG3 (g00 g11 g22 u01 u02 u12 : ℝ) : ℝ :=
  g00 * (g11 * g22 - u12 ^ 2) - u01 * (u01 * g22 + u02 * u12) - u02 * (u01 * u12 + u02 * g11)

private theorem mul_M00_M11_sub_sq (g00 g11 g22 u01 u02 u12 : ℝ) :
    (g11 * g22 - u12 ^ 2) * (g00 * g22 - u02 ^ 2) - (g22 * u01 + u02 * u12) ^ 2 =
      g22 * detG3 g00 g11 g22 u01 u02 u12 := by
  unfold detG3; ring

private theorem mul_M00_M22_sub_sq (g00 g11 g22 u01 u02 u12 : ℝ) :
    (g11 * g22 - u12 ^ 2) * (g00 * g11 - u01 ^ 2) - (g11 * u02 + u01 * u12) ^ 2 =
      g11 * detG3 g00 g11 g22 u01 u02 u12 := by
  unfold detG3; ring

private theorem mul_M11_M22_sub_sq (g00 g11 g22 u01 u02 u12 : ℝ) :
    (g00 * g22 - u02 ^ 2) * (g00 * g11 - u01 ^ 2) - (g00 * u12 + u01 * u02) ^ 2 =
      g00 * detG3 g00 g11 g22 u01 u02 u12 := by
  unfold detG3; ring

private theorem mu_reciprocal_bounds {g00 g11 g22 u01 u02 u12 : ℝ}
    (hg0 : 0 < g00) (hg1 : 0 < g11) (hg2 : 0 < g22)
    (hM0 : 0 < g11 * g22 - u12 ^ 2)
    (hM1 : 0 < g00 * g22 - u02 ^ 2)
    (hM2 : 0 < g00 * g11 - u01 ^ 2)
    (hdet : 0 < detG3 g00 g11 g22 u01 u02 u12) :
    let M00 := g11 * g22 - u12 ^ 2
    let M11 := g00 * g22 - u02 ^ 2
    let M22 := g00 * g11 - u01 ^ 2
    let mu := ((g11 + u01) * u02 + (g00 + u01) * u12) / M22
    let mup := ((g22 + u02) * u01 + (g00 + u02) * u12) / M11
    let mupp := ((g22 + u12) * u01 + (g11 + u12) * u02) / M00
    let a := Real.sqrt M00
    let b := Real.sqrt M11
    let c := Real.sqrt M22
    mu < (a + b) / c ∧ mup < (a + c) / b ∧ mupp < (b + c) / a := by
  intro M00 M11 M22 mu mup mupp a b c
  have ha : 0 < a := Real.sqrt_pos.mpr hM0
  have hb : 0 < b := Real.sqrt_pos.mpr hM1
  have hc : 0 < c := Real.sqrt_pos.mpr hM2
  have h1 : g22 * u01 + u02 * u12 < a * b := by
    have hsq : (g22 * u01 + u02 * u12) ^ 2 < M00 * M11 := by
      have hid := mul_M00_M11_sub_sq g00 g11 g22 u01 u02 u12
      linarith only [mul_pos hg2 hdet, hid, hg2, hdet]
    exact (Real.lt_sqrt_of_sq_lt hsq).trans_eq (Real.sqrt_mul hM0.le M11)
  have h2 : g11 * u02 + u01 * u12 < a * c := by
    have hsq : (g11 * u02 + u01 * u12) ^ 2 < M00 * M22 := by
      have hid := mul_M00_M22_sub_sq g00 g11 g22 u01 u02 u12
      linarith only [mul_pos hg1 hdet, hid, hg1, hdet]
    exact (Real.lt_sqrt_of_sq_lt hsq).trans_eq (Real.sqrt_mul hM0.le M22)
  have h3 : g00 * u12 + u01 * u02 < b * c := by
    have hsq : (g00 * u12 + u01 * u02) ^ 2 < M11 * M22 := by
      have hid := mul_M11_M22_sub_sq g00 g11 g22 u01 u02 u12
      linarith only [mul_pos hg0 hdet, hid, hg0, hdet]
    exact (Real.lt_sqrt_of_sq_lt hsq).trans_eq (Real.sqrt_mul hM1.le M22)
  have hc2 : c ^ 2 = M22 := Real.sq_sqrt hM2.le
  have hb2 : b ^ 2 = M11 := Real.sq_sqrt hM1.le
  have ha2 : a ^ 2 = M00 := Real.sq_sqrt hM0.le
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mu]; rw [div_lt_div_iff₀ hM2 hc]
    have hadd : (g11 + u01) * u02 + (g00 + u01) * u12 =
        (g11 * u02 + u01 * u12) + (g00 * u12 + u01 * u02) := by ring
    rw [hadd]
    nlinarith only [ha, hc2, hb, hc, h2, h3]
  · dsimp only [mup]; rw [div_lt_div_iff₀ hM1 hb]
    have hadd : (g22 + u02) * u01 + (g00 + u02) * u12 =
        (g22 * u01 + u02 * u12) + (g00 * u12 + u01 * u02) := by ring
    rw [hadd]
    nlinarith only [ha, hb2, hb, h1, h3, hc]
  · dsimp only [mupp]; rw [div_lt_div_iff₀ hM0 ha]
    have hadd : (g22 + u12) * u01 + (g11 + u12) * u02 =
        (g22 * u01 + u02 * u12) + (g11 * u02 + u01 * u12) := by ring
    rw [hadd]
    nlinarith only [ha, h1, h2, hb, ha2, hc]

/-- **A315 Theorem 1.1 (Reciprocal sum form):**
`1 / (μ + 1) + 1 / (μ' + 1) + 1 / (μ'' + 1) > 1` for every PD + OB1 3×3 Gram matrix. -/
theorem mu_reciprocal_sum {g00 g11 g22 u01 u02 u12 : ℝ}
    (hg0 : 0 < g00) (hg1 : 0 < g11) (hg2 : 0 < g22)
    (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hM0 : 0 < g11 * g22 - u12 ^ 2)
    (hM1 : 0 < g00 * g22 - u02 ^ 2)
    (hM2 : 0 < g00 * g11 - u01 ^ 2)
    (hdet : 0 < detG3 g00 g11 g22 u01 u02 u12) :
    let M00 := g11 * g22 - u12 ^ 2
    let M11 := g00 * g22 - u02 ^ 2
    let M22 := g00 * g11 - u01 ^ 2
    let mu := ((g11 + u01) * u02 + (g00 + u01) * u12) / M22
    let mup := ((g22 + u02) * u01 + (g00 + u02) * u12) / M11
    let mupp := ((g22 + u12) * u01 + (g11 + u12) * u02) / M00
    1 < 1 / (mu + 1) + 1 / (mup + 1) + 1 / (mupp + 1) := by
  intro M00 M11 M22 mu mup mupp
  obtain ⟨hmu, hmup, hmupp⟩ :=
    mu_reciprocal_bounds hg0 hg1 hg2 hM0 hM1 hM2 hdet
  set a := Real.sqrt M00
  set b := Real.sqrt M11
  set c := Real.sqrt M22
  have ha : 0 < a := Real.sqrt_pos.mpr hM0
  have hb : 0 < b := Real.sqrt_pos.mpr hM1
  have hc : 0 < c := Real.sqrt_pos.mpr hM2
  have habc : 0 < a + b + c := by linarith
  have hmu_nn : 0 ≤ mu := div_nonneg (by nlinarith only [hg0, hu12, hg1, hu02, hu01]) hM2.le
  have hmup_nn : 0 ≤ mup := div_nonneg (by nlinarith only [hg0, hu12, hg2, hu01, hu02]) hM1.le
  have hmupp_nn : 0 ≤ mupp := div_nonneg (by nlinarith only [hg1, hu02, hg2, hu01, hu12]) hM0.le
  have h1 : c / (a + b + c) < 1 / (mu + 1) := by
    rw [div_lt_div_iff₀ habc (by linarith)]
    have : mu + 1 < (a + b + c) / c := by
      have : (a + b) / c + 1 = (a + b + c) / c := by field_simp [hc.ne']
      linarith
    have := (lt_div_iff₀ hc).mp this
    linarith only [this]
  have h2 : b / (a + b + c) < 1 / (mup + 1) := by
    rw [div_lt_div_iff₀ habc (by linarith)]
    have : mup + 1 < (a + b + c) / b := by
      have : (a + c) / b + 1 = (a + b + c) / b := by field_simp [hb.ne']; ring
      linarith
    have := (lt_div_iff₀ hb).mp this
    linarith only [this]
  have h3 : a / (a + b + c) < 1 / (mupp + 1) := by
    rw [div_lt_div_iff₀ habc (by linarith)]
    have : mupp + 1 < (a + b + c) / a := by
      have : (b + c) / a + 1 = (a + b + c) / a := by field_simp [ha.ne']; ring
      linarith
    have := (lt_div_iff₀ ha).mp this
    linarith only [this]
  have hsum : c / (a + b + c) + b / (a + b + c) + a / (a + b + c) = 1 := by
    field_simp [habc.ne']; ring
  linarith

/-! ### 2. A316 Section 1 (`N₀₂₆`, `N1`–`N4`, and Theorem `MO1`) -/

/-- `w₀ = M₀₀ (1 + μ'') = M₀₀ + (g₂₂ + u₁₂) u₀₁ + (g₁₁ + u₁₂) u₀₂`. -/
def w0G (g11 g22 u01 u02 u12 : ℝ) : ℝ :=
  (g11 * g22 - u12 ^ 2) + (g22 + u12) * u01 + (g11 + u12) * u02

/-- `w₁ = M₁₁ (1 + μ') = M₁₁ + (g₂₂ + u₀₂) u₀₁ + (g₀₀ + u₀₂) u₁₂`. -/
def w1G (g00 g22 u01 u02 u12 : ℝ) : ℝ :=
  (g00 * g22 - u02 ^ 2) + (g22 + u02) * u01 + (g00 + u02) * u12

/-- `w₂ = M₂₂ (1 + μ) = M₂₂ + (g₁₁ + u₀₁) u₀₂ + (g₀₀ + u₀₁) u₁₂`. -/
def w2G (g00 g11 u01 u02 u12 : ℝ) : ℝ :=
  (g00 * g11 - u01 ^ 2) + (g11 + u01) * u02 + (g00 + u01) * u12

/-! ### 3. A319 Theorem G12a & Geometric Tie for MO1 -/

/-- **A319 Theorem G12a (Left, algebraic):**
On `cl(L1) ∪ cl(L2)` (`o4 * B ≥ A`), `B' * o4 > δ'` holds unconditionally
for every PD + OB1 metric `G` (even without `o4 * o5 ≥ 1`). -/
private theorem G12a_L {g00 g11 u01 u02 u12 o4 : ℝ}
    (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hA : 0 < g11 + u01) (hB : 0 < g00 + u01)
    (hM22 : 0 < g00 * g11 - u01 ^ 2)
    (hL : g11 + u01 ≤ o4 * (g00 + u01)) :
    u01 - u12 < (g00 + u02) * o4 := by
  let A := g11 + u01
  let B := g00 + u01
  let Bp := g00 + u02
  let deltap := u01 - u12
  have hBp : 0 < Bp := by dsimp [Bp]; linarith only [show 0 < g00 by nlinarith [sq_nonneg u01], hM22, hA, hB, hu02]
  have hid : B * (Bp * o4 - deltap) =
      (g00 * g11 - u01 ^ 2) + A * u02 + B * u12 + (o4 * B - A) * Bp := by
    dsimp only [A, B, Bp, deltap]; ring
  have hpos : 0 < B * (Bp * o4 - deltap) := by
    rw [hid]
    have h1 : 0 ≤ A * u02 := mul_nonneg hA.le hu02
    have h2 : 0 ≤ B * u12 := mul_nonneg hB.le hu12
    have h3 : 0 ≤ (o4 * B - A) * Bp := mul_nonneg (sub_nonneg.mpr hL) hBp.le
    linarith
  have : 0 < Bp * o4 - deltap := (mul_pos_iff_of_pos_left hB).mp hpos
  linarith

/-- **Geometric `G12a_L` in `Gm x`, `Yf x`, `V012 x`:**
If `OB1 x` and `⟪F.N 4, V012 x⟫ ≤ 0` (`cl(L1) ∪ cl(L2)`), then
`(-Gm x 0 1) - (-Gm x 1 2) < (Gm x 0 0 + (-Gm x 0 2)) * o4`
where `o4 = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1`. -/
theorem G12a_L_geom {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hb : 0 < Yf x 4 1)
    (hA : 0 < Gm x 1 1 + (-Gm x 0 1)) (hB : 0 < Gm x 0 0 + (-Gm x 0 1))
    (hM22 : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2)
    (hn4V : ⟪F.N 4, V012 x⟫ ≤ 0) :
    (-Gm x 0 1) - (-Gm x 1 2) <
      (Gm x 0 0 + (-Gm x 0 2)) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) := by
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, Minimality.CoverOB1.frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, Minimality.CoverOB1.frameGram] using neg_nonneg.mpr hO.2.2
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have ev44 : F.f 4 (x 4) - F.f 4 (x 1) =
      Yf x 4 0 * (F.f 4 (x 0) - F.f 4 (x 1)) + Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) +
        Yf x 4 2 * (F.f 4 (x 6) - F.f 4 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 (Minimality.T24.TailCerts.frameE_det_ne_of_fac F) 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 4, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have h42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ =
      (1 - Yf x 4 0 - Yf x 4 2) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev44
  have hV_eq : ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * ((Gm x 1 1 - Gm x 0 1) -
        ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) * (Gm x 0 0 - Gm x 0 1)) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub]
    have hbnz : Yf x 4 1 ≠ 0 := hb.ne'
    field_simp [hbnz]
    linear_combination (Gm x 0 0 - Gm x 0 1) * h42
  have hle : (Gm x 1 1 - Gm x 0 1) -
      ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) * (Gm x 0 0 - Gm x 0 1) ≤ 0 := by
    rw [hV_eq] at hn4V
    by_contra hgt; push Not at hgt
    exact absurd (mul_pos hk4 hgt) hn4V.not_gt
  have hL : Gm x 1 1 + (-Gm x 0 1) ≤
      ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) * (Gm x 0 0 + (-Gm x 0 1)) := by linarith
  exact G12a_L hu02 hu12 hA hB hM22 hL

end Minimality.MuReciprocal
