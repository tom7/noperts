module

public import MathlibSubset

/-!
# The altitudes of the three faces at an obtuse corner

Let `A`, `B`, `C` be three independent edges at a corner, no two of them with an acute angle: `⟪A, B⟫ = -u01`,
`⟪A, C⟫ = -u02`, `⟪B, C⟫ = -u12` with `u01, u02, u12 ≥ 0`.  In the plane of `A` and `B` let `V` be the normal of the line
through their ends, with `⟪A, V⟫ = ⟪B, V⟫ = |A × B|²`.  Then `⟪C, V⟫ = -μ |A × B|²` with `μ ≥ 0`: seen along `V`, the end
of `C` lies `μ` times as far on the other side of the corner.  `μ'` and `μ''` are the same for the planes of `A, C` and `B, C`.

`mu_reciprocal_sum`: `1 / (μ + 1) + 1 / (μ' + 1) + 1 / (μ'' + 1) > 1`.  The reason: `1 / (μ + 1)` is more than the share of the
triangle `A, B` in the total area of the three triangles at the corner (`mu_reciprocal_bounds`).
-/

@[expose] public section

namespace Minimality.MuReciprocal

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

/-- `1 / (μ + 1) + 1 / (μ' + 1) + 1 / (μ'' + 1) > 1` at a corner where no two edges have an acute angle. -/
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

end Minimality.MuReciprocal
