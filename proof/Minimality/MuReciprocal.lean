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

theorem mul_M00_M11_sub_sq (g00 g11 g22 u01 u02 u12 : ℝ) :
    (g11 * g22 - u12 ^ 2) * (g00 * g22 - u02 ^ 2) - (g22 * u01 + u02 * u12) ^ 2 =
      g22 * detG3 g00 g11 g22 u01 u02 u12 := by
  unfold detG3; ring

theorem mul_M00_M22_sub_sq (g00 g11 g22 u01 u02 u12 : ℝ) :
    (g11 * g22 - u12 ^ 2) * (g00 * g11 - u01 ^ 2) - (g11 * u02 + u01 * u12) ^ 2 =
      g11 * detG3 g00 g11 g22 u01 u02 u12 := by
  unfold detG3; ring

theorem mul_M11_M22_sub_sq (g00 g11 g22 u01 u02 u12 : ℝ) :
    (g00 * g22 - u02 ^ 2) * (g00 * g11 - u01 ^ 2) - (g00 * u12 + u01 * u02) ^ 2 =
      g00 * detG3 g00 g11 g22 u01 u02 u12 := by
  unfold detG3; ring

private theorem sum_lt_sqrt_mul {x y s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : s ^ 2 < x * y) : s < Real.sqrt x * Real.sqrt y := by
  have hxy : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx y
  rw [← hxy]
  exact Real.lt_sqrt_of_sq_lt hsq

theorem mu_reciprocal_bounds {g00 g11 g22 u01 u02 u12 : ℝ}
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
      nlinarith [mul_pos hg2 hdet]
    exact (Real.lt_sqrt_of_sq_lt hsq).trans_eq (Real.sqrt_mul hM0.le M11)
  have h2 : g11 * u02 + u01 * u12 < a * c := by
    have hsq : (g11 * u02 + u01 * u12) ^ 2 < M00 * M22 := by
      have hid := mul_M00_M22_sub_sq g00 g11 g22 u01 u02 u12
      nlinarith [mul_pos hg1 hdet]
    exact (Real.lt_sqrt_of_sq_lt hsq).trans_eq (Real.sqrt_mul hM0.le M22)
  have h3 : g00 * u12 + u01 * u02 < b * c := by
    have hsq : (g00 * u12 + u01 * u02) ^ 2 < M11 * M22 := by
      have hid := mul_M11_M22_sub_sq g00 g11 g22 u01 u02 u12
      nlinarith [mul_pos hg0 hdet]
    exact (Real.lt_sqrt_of_sq_lt hsq).trans_eq (Real.sqrt_mul hM1.le M22)
  have hc2 : c ^ 2 = M22 := Real.sq_sqrt hM2.le
  have hb2 : b ^ 2 = M11 := Real.sq_sqrt hM1.le
  have ha2 : a ^ 2 = M00 := Real.sq_sqrt hM0.le
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mu]; rw [div_lt_div_iff₀ hM2 hc]
    have hadd : (g11 + u01) * u02 + (g00 + u01) * u12 =
        (g11 * u02 + u01 * u12) + (g00 * u12 + u01 * u02) := by ring
    rw [hadd]
    nlinarith
  · dsimp only [mup]; rw [div_lt_div_iff₀ hM1 hb]
    have hadd : (g22 + u02) * u01 + (g00 + u02) * u12 =
        (g22 * u01 + u02 * u12) + (g00 * u12 + u01 * u02) := by ring
    rw [hadd]
    nlinarith
  · dsimp only [mupp]; rw [div_lt_div_iff₀ hM0 ha]
    have hadd : (g22 + u12) * u01 + (g11 + u12) * u02 =
        (g22 * u01 + u02 * u12) + (g11 * u02 + u01 * u12) := by ring
    rw [hadd]
    nlinarith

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
    mu_reciprocal_bounds hg0 hg1 hg2 hu01 hu02 hu12 hM0 hM1 hM2 hdet
  set a := Real.sqrt M00
  set b := Real.sqrt M11
  set c := Real.sqrt M22
  have ha : 0 < a := Real.sqrt_pos.mpr hM0
  have hb : 0 < b := Real.sqrt_pos.mpr hM1
  have hc : 0 < c := Real.sqrt_pos.mpr hM2
  have habc : 0 < a + b + c := by linarith
  have hmu_nn : 0 ≤ mu := div_nonneg (by nlinarith) hM2.le
  have hmup_nn : 0 ≤ mup := div_nonneg (by nlinarith) hM1.le
  have hmupp_nn : 0 ≤ mupp := div_nonneg (by nlinarith) hM0.le
  have h1 : c / (a + b + c) < 1 / (mu + 1) := by
    rw [div_lt_div_iff₀ habc (by linarith)]
    have : mu + 1 < (a + b + c) / c := by
      have : (a + b) / c + 1 = (a + b + c) / c := by field_simp [hc.ne']
      linarith
    have := (lt_div_iff₀ hc).mp this
    nlinarith
  have h2 : b / (a + b + c) < 1 / (mup + 1) := by
    rw [div_lt_div_iff₀ habc (by linarith)]
    have : mup + 1 < (a + b + c) / b := by
      have : (a + c) / b + 1 = (a + b + c) / b := by field_simp [hb.ne']; ring
      linarith
    have := (lt_div_iff₀ hb).mp this
    nlinarith
  have h3 : a / (a + b + c) < 1 / (mupp + 1) := by
    rw [div_lt_div_iff₀ habc (by linarith)]
    have : mupp + 1 < (a + b + c) / a := by
      have : (b + c) / a + 1 = (a + b + c) / a := by field_simp [ha.ne']; ring
      linarith
    have := (lt_div_iff₀ ha).mp this
    nlinarith
  have hsum : c / (a + b + c) + b / (a + b + c) + a / (a + b + c) = 1 := by
    field_simp [habc.ne']; ring
  linarith

/-- **A315 Theorem 1.1 (Polynomial form, zero division):**
`μ * μ' * μ'' < μ + μ' + μ'' + 2`. -/
theorem mu_reciprocal_poly {g00 g11 g22 u01 u02 u12 : ℝ}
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
    mu * mup * mupp < mu + mup + mupp + 2 := by
  intro M00 M11 M22 mu mup mupp
  have hsum := mu_reciprocal_sum hg0 hg1 hg2 hu01 hu02 hu12 hM0 hM1 hM2 hdet
  dsimp only at hsum
  have hmu_nn : 0 ≤ mu := div_nonneg (by nlinarith) hM2.le
  have hmup_nn : 0 ≤ mup := div_nonneg (by nlinarith) hM1.le
  have hmupp_nn : 0 ≤ mupp := div_nonneg (by nlinarith) hM0.le
  have hp1 : 0 < mu + 1 := by linarith
  have hp2 : 0 < mup + 1 := by linarith
  have hp3 : 0 < mupp + 1 := by linarith
  have hmul : (mu + 1) * (mup + 1) * (mupp + 1) <
      (1 / (mu + 1) + 1 / (mup + 1) + 1 / (mupp + 1)) * ((mu + 1) * (mup + 1) * (mupp + 1)) :=
    lt_mul_of_one_lt_left (mul_pos (mul_pos hp1 hp2) hp3) hsum
  have hid : (1 / (mu + 1) + 1 / (mup + 1) + 1 / (mupp + 1)) *
      ((mu + 1) * (mup + 1) * (mupp + 1)) =
      (mup + 1) * (mupp + 1) + (mu + 1) * (mupp + 1) + (mu + 1) * (mup + 1) := by
    field_simp [hp1.ne', hp2.ne', hp3.ne']
  rw [hid] at hmul
  linarith

/-- **A315 Corollary:** `min(μ, μ', μ'') < 2` for every PD + OB1 3×3 Gram matrix. -/
theorem min_mu_lt_two {g00 g11 g22 u01 u02 u12 : ℝ}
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
    mu < 2 ∨ mup < 2 ∨ mupp < 2 := by
  intro M00 M11 M22 mu mup mupp
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have hpoly := mu_reciprocal_poly hg0 hg1 hg2 hu01 hu02 hu12 hM0 hM1 hM2 hdet
  dsimp only at hpoly
  have hbig : mu + mup + mupp + 2 ≤ mu * mup * mupp := by
    have ha : 0 ≤ (mu - 2) * (mup - 2) := mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ mu * mup - 4 := by nlinarith
    nlinarith
  linarith

/-! ### 2. A316 Section 1 (`N₀₂₆`, `N1`–`N4`, and Theorem `MO1`) -/

/-- `w₀ = M₀₀ (1 + μ'') = M₀₀ + (g₂₂ + u₁₂) u₀₁ + (g₁₁ + u₁₂) u₀₂`. -/
def w0G (g00 g11 g22 u01 u02 u12 : ℝ) : ℝ :=
  (g11 * g22 - u12 ^ 2) + (g22 + u12) * u01 + (g11 + u12) * u02

/-- `w₁ = M₁₁ (1 + μ') = M₁₁ + (g₂₂ + u₀₂) u₀₁ + (g₀₀ + u₀₂) u₁₂`. -/
def w1G (g00 g11 g22 u01 u02 u12 : ℝ) : ℝ :=
  (g00 * g22 - u02 ^ 2) + (g22 + u02) * u01 + (g00 + u02) * u12

/-- `w₂ = M₂₂ (1 + μ) = M₂₂ + (g₁₁ + u₀₁) u₀₂ + (g₀₀ + u₀₁) u₁₂`. -/
def w2G (g00 g11 g22 u01 u02 u12 : ℝ) : ℝ :=
  (g00 * g11 - u01 ^ 2) + (g11 + u01) * u02 + (g00 + u01) * u12

/-- **A316 (N1):** `M₂₂ * (o₅ - μ) * (1 + μ) ≤ D₀₁ * det(G) / M₂₂ ↔ 0 ≤ w₀ + w₁ - o₅ * w₂`. -/
theorem n1_iff_alg {g00 g11 g22 u01 u02 u12 o5 : ℝ}
    (hM2 : 0 < g00 * g11 - u01 ^ 2) :
    let M22 := g00 * g11 - u01 ^ 2
    let A := g11 + u01
    let B := g00 + u01
    let D01 := A + B
    let mu := (A * u02 + B * u12) / M22
    let w0 := w0G g00 g11 g22 u01 u02 u12
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let w2 := w2G g00 g11 g22 u01 u02 u12
    M22 * (o5 - mu) * (1 + mu) ≤ D01 * detG3 g00 g11 g22 u01 u02 u12 / M22 ↔
      0 ≤ w0 + w1 - o5 * w2 := by
  intro M22 A B D01 mu w0 w1 w2
  have hmu : M22 * mu = A * u02 + B * u12 := by
    dsimp only [M22, mu]; field_simp [hM2.ne']
  have hmul_eq : M22 * (o5 - mu) * (1 + mu) * M22 =
      (M22 * o5 - M22 * mu) * (M22 + M22 * mu) := by ring
  have hid : D01 * detG3 g00 g11 g22 u01 u02 u12 -
      M22 * (o5 - mu) * (1 + mu) * M22 =
      M22 * (w0 + w1 - o5 * w2) := by
    rw [hmul_eq, hmu]
    dsimp only [M22, A, B, D01, w0, w1, w2, w0G, w1G, w2G, detG3]
    ring
  constructor
  · intro h
    have hmul : M22 * (o5 - mu) * (1 + mu) * M22 ≤ D01 * detG3 g00 g11 g22 u01 u02 u12 :=
      (le_div_iff₀ hM2).mp h
    nlinarith
  · intro h
    rw [le_div_iff₀ hM2]
    nlinarith

/-- **A316 (N2):** exact mirror of `n1_iff_alg` for `H₄(x₂) ≤ 1 ↔ 0 ≤ w₀ + w₂ - o₄ * w₁`. -/
theorem n2_iff_alg {g00 g11 g22 u01 u02 u12 o4 : ℝ}
    (hM1 : 0 < g00 * g22 - u02 ^ 2) :
    let M11 := g00 * g22 - u02 ^ 2
    let Ap := g22 + u02
    let Bp := g00 + u02
    let D02 := Ap + Bp
    let mup := (Ap * u01 + Bp * u12) / M11
    let w0 := w0G g00 g11 g22 u01 u02 u12
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let w2 := w2G g00 g11 g22 u01 u02 u12
    M11 * (o4 - mup) * (1 + mup) ≤ D02 * detG3 g00 g11 g22 u01 u02 u12 / M11 ↔
      0 ≤ w0 + w2 - o4 * w1 := by
  intro M11 Ap Bp D02 mup w0 w1 w2
  have hmup : M11 * mup = Ap * u01 + Bp * u12 := by
    dsimp only [M11, mup]; field_simp [hM1.ne']
  have hmul_eq : M11 * (o4 - mup) * (1 + mup) * M11 =
      (M11 * o4 - M11 * mup) * (M11 + M11 * mup) := by ring
  have hid : D02 * detG3 g00 g11 g22 u01 u02 u12 -
      M11 * (o4 - mup) * (1 + mup) * M11 =
      M11 * (w0 + w2 - o4 * w1) := by
    rw [hmul_eq, hmup]
    dsimp only [M11, Ap, Bp, D02, w0, w1, w2, w0G, w1G, w2G, detG3]
    ring
  constructor
  · intro h
    have hmul : M11 * (o4 - mup) * (1 + mup) * M11 ≤ D02 * detG3 g00 g11 g22 u01 u02 u12 :=
      (le_div_iff₀ hM1).mp h
    nlinarith
  · intro h
    rw [le_div_iff₀ hM1]
    nlinarith

/-- **A316 (N3):** `(w₂ / f) * V₅ = (w₀ + w₁ - o₅ * w₂) * V - D₀₁ * N₀₂₆` (polynomial vector form). -/
theorem n3_vec_eq (g00 g11 g22 u01 u02 u12 o5 : ℝ) :
    let A := g11 + u01
    let B := g00 + u01
    let D01 := A + B
    let delta := u02 - u12
    let w0 := w0G g00 g11 g22 u01 u02 u12
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let w2 := w2G g00 g11 g22 u01 u02 u12
    (w2 * (-(A * o5 + delta)) = (w0 + w1 - o5 * w2) * A - D01 * w0) ∧
    (w2 * (-(B * o5 - delta)) = (w0 + w1 - o5 * w2) * B - D01 * w1) ∧
    (w2 * (-(A + B)) = (w0 + w1 - o5 * w2) * 0 - D01 * w2) := by
  dsimp only [w0G, w1G, w2G]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **A316 (N4):** `(w₂ / f) * (n₄ · V₅) = (w₀ + w₁ - o₅ * w₂) * (n₄ · V) - D₀₁ * b * (w₀ + w₂ - o₄ * w₁)`.
Here `n₄` in `Yf`-coordinates is `(a, b, c) - (1, 0, 0)`? More directly, `n₄ = (0, b, 0)`?
Actually in `Yf`-frame, `n₄` vanishes at `x₀=(0,0,0)` and `x₆=(0,0,1)`... wait: `x₀=(1,0,0)`, `x₂=(0,1,0)`, `x₆=(0,0,1)`,
`x₄=(a,b,c)`, `x₁=(0,0,0)` — `n₄` is orthogonal to `x₀-x₁=(1,0,0)?` No, `n₄` is facet `046`: `x₀, x₄, x₆`!
Let's verify `(N4)` directly using `V₅` and `n₄` in `Fin 3 → ℝ`: `n₄ · V = n₄₀ A + n₄₁ B` and `n₄ · x₀ = 0, n₄ · x₆ = 0, n₄ · x₄ = 0`,
so `n₄ · (1,0,0) = n₄ · (0,0,1)` and `a n₄₀ + b n₄₁ + c n₄₂ = n₄₀`, i.e. `n₄ = (b, o₄ * b - ...)`!
Specifically, for ANY `(u₀, u₁, u₂)` with `u₀ = u₂` and `a u₀ + b u₁ + c u₂ = u₀` (scaled by `1/b`: `u₀ = u₂ = b`, `u₁ = 1 - a - c = b * o₄`, wait: `(a + c - 1) u₀ + b u₁ = 0`, so `u₁ = o₄ * u₀` when `o₄ = (1 - a - c) / b`):
Wait: `n₄ · (x₀ - x₁) = n₄₀`, `n₄ · (x₂ - x₁) = n₄₁`, `n₄ · (x₆ - x₁) = n₄₂`:
since `n₄(x₀) = n₄(x₆) = 0`, `n₄₀ = n₄₂`; and `n₄(x₄) = 0` gives `(a + c - 1) n₄₀ + b n₄₁ = 0`,
so `b * n₄₁ = (1 - a - c) * n₄₀`! With `o₄ = (1 - a - c) / b`, `n₄₁ = o₄ * n₄₀`!
Wait: in `S0xFac`, `n₄(x₁) < 0` so `n₄₀ = -n₄(x₁) > 0`. Thus `n₄ · N₀₂₆ = n₄₀ * (w₀ + o₄ * w₁ + w₂)`?
Wait: `x₀ = (1,0,0), x₂ = (0,1,0), x₆ = (0,0,1)`? No: `x₀ - x₁ = (1,0,0)` so `n₄ · (x₀ - x₁) = F.f 4 (x 0) - F.f 4 (x 1) = -F.f 4 (x 1) > 0`,
and `n₄ · (x₂ - x₁) = F.f 4 (x 2) - F.f 4 (x 1) = n₄₁`. For `n₄ · N₀₂₆`:
`n₄ · N₀₂₆ = n₄₀ w₀ + n₄₁ w₁ + n₄₂ w₂` — wait: why does A316 say `n₄ · N₀₂₆ = b * (w₀ + w₂ - o₄ * w₁)`?!
Because `n₄` in Euclidean coords has `x₄ - x₀ = (a - 1, b, c)`, `x₆ - x₀ = (-1, 0, 1)`, so
`n₄ = (x₄ - x₀) × (x₆ - x₀)` (up to positive scalar `> 0`) `= (b, -(a - 1 + c), b) = b * (1, -o₄, 1)` where `o₄ = (a + c - 1)/b`!
And `n₄ · V = b * (A - o₄ B)`! Let's prove `n4_N026_eq` and `mo1_n4_V5_nonpos` directly from `n₄ = (b, -b * o₄, b)`! -/
theorem n4_dot_n3_eq (g00 g11 g22 u01 u02 u12 o4 o5 b : ℝ) :
    let A := g11 + u01
    let B := g00 + u01
    let D01 := A + B
    let delta := u02 - u12
    let w0 := w0G g00 g11 g22 u01 u02 u12
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let w2 := w2G g00 g11 g22 u01 u02 u12
    let n4V := b * A - (b * o4) * B
    let n4V5norm := b * (-(A * o5 + delta)) - (b * o4) * (-(B * o5 - delta)) + b * (-(A + B))
    w2 * n4V5norm = (w0 + w1 - o5 * w2) * n4V - D01 * b * (w0 + w2 - o4 * w1) := by
  dsimp only [w0G, w1G, w2G]; ring

/-- **A316 Theorem MO1 (General-OB1 R-I Killer):**
If `w₂ > 0`, `f > 0`, `b > 0`, `D₀₁ > 0`, `n₄ · V < 0`, `0 ≤ w₀ + w₁ - o₅ * w₂` (`H₅(x₆) ≤ 1`),
and `0 ≤ w₀ + w₂ - o₄ * w₁` (`H₄(x₂) ≤ 1`), then `n₄ · V₅ ≤ 0` (and `< 0` unless both `= 0`). -/
theorem mo1_n4_V5_nonpos {w2 D01 b n4V n4V5 c1 c2 : ℝ}
    (hw2 : 0 < w2) (hD01 : 0 < D01) (hb : 0 < b)
    (hn4V : n4V < 0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hid : w2 * n4V5 = c1 * n4V - D01 * b * c2) :
    n4V5 ≤ 0 ∧ ((c1 ≠ 0 ∨ c2 ≠ 0) → n4V5 < 0) := by
  have h1 : c1 * n4V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc1 hn4V.le
  have h2 : 0 ≤ D01 * b * c2 := mul_nonneg (mul_pos hD01 hb).le hc2
  have hprod : w2 * n4V5 ≤ 0 := by linarith
  refine ⟨by
    by_contra hpos
    push Not at hpos
    have : 0 < w2 * n4V5 := mul_pos hw2 hpos
    linarith, ?_⟩
  · rintro (h | h)
    · have hc1pos : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm h)
      have : c1 * n4V < 0 := mul_neg_of_pos_of_neg hc1pos hn4V
      have : w2 * n4V5 < 0 := by linarith
      exact ((mul_neg_iff.mp this).resolve_right (fun ⟨hh, _⟩ => by linarith)).2
    · have hc2pos : 0 < c2 := lt_of_le_of_ne hc2 (Ne.symm h)
      have : 0 < D01 * b * c2 := mul_pos (mul_pos hD01 hb) hc2pos
      have : w2 * n4V5 < 0 := by linarith
      exact ((mul_neg_iff.mp this).resolve_right (fun ⟨hh, _⟩ => by linarith)).2

/-! ### 3. A319 Theorem G12a & Geometric Tie for MO1 -/

/-- **A319 Theorem G12a (Left, algebraic):**
On `cl(L1) ∪ cl(L2)` (`o4 * B ≥ A`), `B' * o4 > δ'` holds unconditionally
for every PD + OB1 metric `G` (even without `o4 * o5 ≥ 1`). -/
theorem G12a_L {g00 g11 u01 u02 u12 o4 : ℝ}
    (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hA : 0 < g11 + u01) (hB : 0 < g00 + u01)
    (hM22 : 0 < g00 * g11 - u01 ^ 2)
    (hL : g11 + u01 ≤ o4 * (g00 + u01)) :
    u01 - u12 < (g00 + u02) * o4 := by
  let A := g11 + u01
  let B := g00 + u01
  let Bp := g00 + u02
  let deltap := u01 - u12
  have hBp : 0 < Bp := by dsimp [Bp]; linarith [show 0 < g00 by nlinarith [sq_nonneg u01]]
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

/-- **A319 Theorem G12a (Right, pi24 mirror):**
On `cl(R1) ∪ cl(R2)` (`o5 * B' ≥ A'`), `B * o5 > δ` holds unconditionally. -/
theorem G12a_R {g00 g22 u01 u02 u12 o5 : ℝ}
    (hu01 : 0 ≤ u01) (hu12 : 0 ≤ u12)
    (hAp : 0 < g22 + u02) (hBp : 0 < g00 + u02)
    (hM11 : 0 < g00 * g22 - u02 ^ 2)
    (hR : g22 + u02 ≤ o5 * (g00 + u02)) :
    u02 - u12 < (g00 + u01) * o5 :=
  G12a_L hu01 hu12 hAp hBp hM11 hR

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

/-- **Geometric `MO1` (`G6`) in `Gm x`, `Yf x`, and `V5` (`LC025_02`):**
Links `n4_dot_n3_eq` + `mo1_n4_V5_nonpos` directly to `F.N 4` and the `Yf`-coordinate vector
`V5 := emb E ![-f*(A*o5+δ), -f*(B*o5-δ), -f*(A+B)]`. -/
theorem G6_mo1_geom {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {o4 o5 c1 c2 : ℝ} (hb : 0 < Yf x 4 1) (hf : 0 < Yf x 5 2)
    (hD01 : 0 < (Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1)))
    (hw2 : 0 < w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2))
    (ho4 : o4 = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1)
    (hc1_eq : c1 = w0G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
      w1G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
      o5 * w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2))
    (hc2_eq : c2 = w0G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
      w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
      o4 * w1G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2))
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hn4V : ⟪F.N 4, V012 x⟫ < 0) :
    let A := Gm x 1 1 + (-Gm x 0 1)
    let B := Gm x 0 0 + (-Gm x 0 1)
    let delta := (-Gm x 0 2) - (-Gm x 1 2)
    let V5 := emb (frameE x 1 0 2 6)
      ![-(Yf x 5 2 * (A * o5 + delta)), -(Yf x 5 2 * (B * o5 - delta)), -(Yf x 5 2 * (A + B))]
    ⟪F.N 4, V5⟫ ≤ 0 := by
  intro A B delta V5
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
  have hbnz : Yf x 4 1 ≠ 0 := hb.ne'
  have h42' : ⟪F.N 4, x 2 - x 1⟫ = -o4 * (-F.f 4 (x 1)) := by
    rw [ho4]; field_simp [hbnz]; linear_combination h42
  have hV_eq : ⟪F.N 4, V012 x⟫ = ((-F.f 4 (x 1)) / Yf x 4 1) * (Yf x 4 1 * A - Yf x 4 1 * o4 * B) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub, h42']
    dsimp only [A, B]; field_simp [hbnz]; ring
  have hV5_eq : ⟪F.N 4, V5⟫ = (Yf x 5 2 * ((-F.f 4 (x 1)) / Yf x 4 1)) *
      (Yf x 4 1 * (-(A * o5 + delta)) - (Yf x 4 1 * o4) * (-(B * o5 - delta)) + Yf x 4 1 * (-(A + B))) := by
    dsimp only [V5]
    rw [emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub, h42']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hbnz]; ring
  have hn4V_alg : Yf x 4 1 * A - Yf x 4 1 * o4 * B < 0 := by
    rw [hV_eq] at hn4V
    exact (mul_neg_iff.mp hn4V).resolve_right (fun ⟨h, _⟩ => by
      have : 0 < (-F.f 4 (x 1)) / Yf x 4 1 := div_pos hk4 hb
      linarith) |>.2
  have hid := n4_dot_n3_eq (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
    o4 o5 (Yf x 4 1)
  dsimp only at hid
  rw [← hc1_eq, ← hc2_eq] at hid
  have hmo1 := (mo1_n4_V5_nonpos hw2 hD01 hb hn4V_alg hc1 hc2 hid).1
  rw [hV5_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hf (div_pos hk4 hb)).le hmo1

end Minimality.MuReciprocal
