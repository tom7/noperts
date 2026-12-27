module

public import MathlibSubset

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.JKCore

/-- Determinant estimate: `G0 Δ = Δ² (M0-μ)² + L det G`, hence `G0 ≥ Δ (M0-μ)²`
for `Δ, det G > 0`.  `R0` is as in `hR0`, `X = 1 - i`, `g = l - i`. -/
theorem gram_identity {l i j k Y E B Δ μ R0 z G0 det : ℝ}
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hμ : μ * Δ = j + l * k)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i)) :
    G0 * Δ = Δ ^ 2 * ((E - B) - μ) ^ 2 + (1 + l) * det := by
  subst hG0 hR0 hz hdet
  have hμ' : μ * Δ = j + l * k := hμ
  have : Δ ^ 2 * ((E - B) - μ) ^ 2 = (Δ * (E - B) - (j + l * k)) ^ 2 := by
    have : Δ * ((E - B) - μ) = Δ * (E - B) - (j + l * k) := by linear_combination -hμ'
    rw [← this]; ring
  rw [this]; subst hΔ
  ring

private theorem eq25 {M0 D δ L : ℝ} (hL : 1 ≤ L) (hδ1 : δ ≤ 1) (hM : M0 = D - 1 + L * δ)
    (hD : 0 ≤ D) : M0 + 1 ≤ L * (D + 1) := by
  subst hM; nlinarith only [hL, hD, hδ1,mul_nonneg (sub_nonneg.2 hL) hD, mul_nonneg (sub_nonneg.2 hδ1) (by linarith : (0:ℝ) ≤ L)]

/-- `(1+l)((1+l)E - l δ M0) < (l²+2l) A1 + B1`, with `A1 = M0(D+1)/(M0+1)`, `B1 = E(E+lB)/M0`. -/
private theorem ineq24 {l E B M0 δ D A1 B1 : ℝ} (hl : 0 < l) (hB : 0 < B) (hB1 : B ≤ 1)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ) (hMl : l < M0)
    (hA1 : A1 = M0 * (D + 1) / (M0 + 1)) (hB1' : B1 = E * (E + l * B) / M0) :
    (1 + l) * ((1 + l) * E - l * δ * M0) < (l ^ 2 + 2 * l) * A1 + B1 := by
  have hM0p : 0 < M0 := by linarith
  have hE : M0 ≤ E := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hW : 0 < M0 + 1 := by linarith
  have key : (l ^ 2 + 2 * l) * A1 + B1 - (1 + l) * ((1 + l) * E - l * δ * M0)
      = l * δ * M0 * ((1 + l) - l * (l + 2) / (M0 + 1))
        + B * ((1 + l) * E / M0 - l * (l + 2) / (M0 + 1)) := by
    rw [hA1, hB1']; subst hδ hD hM0
    field_simp
    ring
  have c1 : l * (l + 2) / (M0 + 1) < 1 + l := by
    rw [div_lt_iff₀ hW]; nlinarith only [hl, hW, hMl]
  have c2 : l * (l + 2) / (M0 + 1) < (1 + l) * E / M0 := by
    have : l * (l + 2) / (M0 + 1) < 1 + l := c1
    have h3 : 1 + l ≤ (1 + l) * E / M0 := by
      rw [le_div_iff₀ hM0p]; nlinarith only [hl, hE, hM0p]
    linarith
  have t1 : 0 ≤ l * δ * M0 * ((1 + l) - l * (l + 2) / (M0 + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have t2 : 0 < B * ((1 + l) * E / M0 - l * (l + 2) / (M0 + 1)) :=
    mul_pos hB (by linarith)
  linarith


/-- Square-free discriminant condition: from the one-variable quadratic bound (with `V > 0`),
`T ≥ 0` and `T² ≥ 4 c0 Q G0 J z R0` for `T = W - c0 Q G0 - J z R0`. -/
theorem sq_disc {c0 Q G0 J z R0 V W : ℝ} (hc : 0 < c0) (hQ : 0 < Q) (hG : 0 < G0)
    (hJ : 0 < J) (hz : 0 < z) (hR : 0 < R0) (hV : 0 < V)
    (h : (c0 * G0 + R0 * V) * (J * z + Q * V) ≤ W * V) :
    0 ≤ W - c0 * Q * G0 - J * z * R0 ∧
      4 * (c0 * Q * G0) * (J * z * R0) ≤ (W - c0 * Q * G0 - J * z * R0) ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = W - c0 * Q * G0 - J * z * R0 := ⟨_, rfl⟩
  rw [← hT]
  have h1 : c0 * G0 * J * z + R0 * Q * V ^ 2 ≤ T * V := by
    have : T * V - (c0 * G0 * J * z + R0 * Q * V ^ 2) = W * V - (c0 * G0 + R0 * V) * (J * z + Q * V) := by
      rw [hT]; ring
    linarith
  have hx : 0 < c0 * G0 * J * z := by positivity
  have hy : 0 < R0 * Q * V ^ 2 := by positivity
  have hT0 : 0 ≤ T := by
    by_contra hn; push Not at hn
    linarith only [mul_neg_of_neg_of_pos hn hV, h1, hx, hy]
  refine ⟨hT0, ?_⟩
  have h2 : (c0 * G0 * J * z + R0 * Q * V ^ 2) ^ 2 ≤ (T * V) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 4 * (c0 * G0 * J * z) * (R0 * Q * V ^ 2) ≤ (c0 * G0 * J * z + R0 * Q * V ^ 2) ^ 2 := by
    nlinarith only [sq_nonneg (c0 * G0 * J * z - R0 * Q * V ^ 2)]
  have hV2 : 0 < V ^ 2 := by positivity
  have e1 : 4 * (c0 * Q * G0) * (J * z * R0) * V ^ 2 = 4 * (c0 * G0 * J * z) * (R0 * Q * V ^ 2) := by ring
  have e2 : (T * V) ^ 2 = T ^ 2 * V ^ 2 := by ring
  have : 4 * (c0 * Q * G0) * (J * z * R0) * V ^ 2 ≤ T ^ 2 * V ^ 2 := by linarith
  exact le_of_mul_le_mul_right this hV2

/-- `1+μ + (1+a0)(μ-a0)/M0 ≤ (1+μ)(M0-a0)/(M0-μ)`. -/
private theorem key28 {a0 μ M0 : ℝ} (ha0 : 0 ≤ a0) (haμ : a0 ≤ μ) (hμM : μ < M0) :
    1 + μ + (1 + a0) * (μ - a0) / M0 ≤ (1 + μ) * (M0 - a0) / (M0 - μ) := by
  have hM0 : 0 < M0 := by linarith
  have hMμ : 0 < M0 - μ := by linarith
  have e : (1 + μ) * (M0 - a0) / (M0 - μ) - (1 + μ + (1 + a0) * (μ - a0) / M0)
      = (μ - a0) * ((μ - a0) * M0 + (1 + a0) * μ) / (M0 * (M0 - μ)) := by
    field_simp; ring
  have : 0 ≤ (μ - a0) * ((μ - a0) * M0 + (1 + a0) * μ) / (M0 * (M0 - μ)) := by
    apply div_nonneg
    · apply mul_nonneg (by linarith)
      have : 0 ≤ μ := by linarith
      linarith only [mul_nonneg (sub_nonneg.2 haμ) hM0.le, mul_nonneg (by linarith only [ha0] : (0:ℝ) ≤ 1 + a0) this]
    · positivity
  linarith

/-- The second square: `B1 β1² ≥ J B1 (1+μ + (1+a0)(μ-a0)/M0)`, where
`J B1 β1² = J (1+μ) E z / (M0-μ)`, `z = S - a0`, `S = E + l B ≥ M0`, `B1 = E S / M0`. -/
theorem t2_bound {a0 μ M0 E S J B1 z : ℝ} (ha0 : 0 ≤ a0) (haμ : a0 ≤ μ) (hμM : μ < M0)
    (hE : 0 < E) (hS : M0 ≤ S) (hz : z = S - a0) (hB1 : B1 = E * S / M0) (hJ : J = 1 + a0) :
    J * (B1 * (1 + μ + (1 + a0) * (μ - a0) / M0)) ≤ J * (1 + μ) * E * z / (M0 - μ) := by
  have hM0 : 0 < M0 := by linarith
  have hMμ : 0 < M0 - μ := by linarith
  have hB1p : 0 ≤ B1 := by rw [hB1]; apply div_nonneg _ hM0.le; exact mul_nonneg hE.le (by linarith only [hS, hM0])
  have hJp : 0 ≤ J := by rw [hJ]; linarith
  have h1 : B1 * (M0 - a0) ≤ E * z := by
    rw [hB1, div_mul_eq_mul_div, div_le_iff₀ hM0, hz]
    linarith only [mul_nonneg (mul_nonneg hE.le ha0) (sub_nonneg.2 hS)]
  have h2 := key28 ha0 haμ hμM
  calc J * (B1 * (1 + μ + (1 + a0) * (μ - a0) / M0))
      ≤ J * (B1 * ((1 + μ) * (M0 - a0) / (M0 - μ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB1p) hJp
    _ = J * (1 + μ) * (B1 * (M0 - a0)) / (M0 - μ) := by ring
    _ ≤ J * (1 + μ) * (E * z) / (M0 - μ) := by
        apply div_le_div_of_nonneg_right _ hMμ.le
        exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hJp (by linarith))
    _ = J * (1 + μ) * E * z / (M0 - μ) := by ring

/-- The sum of the two squares and twice the cross term bound dominates
`(l²+2l) A1 + B1 + L j (M0+δ)`; `a0 = k - j`, `j + a0 ≤ μ`. -/
private theorem core27 {l a0 j μ M0 δ A1 B1 Q J : ℝ} (hl : 0 < l) (ha0 : 0 ≤ a0) (hj : 0 ≤ j)
    (hjμ : j + a0 ≤ μ) (hQ : Q = l - a0) (hJ : J = 1 + a0) (hQ0 : 0 < Q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : l * (1 + μ) + (1 + l) * δ ≤ M0) (hμM : μ < M0)
    (hA : 0 < A1) (hAB : A1 ≤ B1) (hMB : M0 ≤ B1) (h25 : M0 ≤ (1 + l) * A1) :
    (l ^ 2 + 2 * l) * A1 + B1 + (1 + l) * j * (M0 + δ)
      ≤ l * Q * A1 * ((1 + μ) * (M0 - μ) / M0)
        + J * (B1 * (1 + μ + (1 + a0) * (μ - a0) / M0)) + 2 * Q * A1 * (1 + μ) := by
  have hμ0 : 0 ≤ μ := by linarith
  have hM0 : 0 < M0 := by
    have : 0 < l * (1 + μ) := mul_pos hl (by linarith)
    linarith only [this, hM, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + l) hδ0]
  obtain ⟨m, hm⟩ : ∃ m, m = M0⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmM : M0 * m = 1 := by rw [hm]; field_simp
  have e1 : (1 + μ) * (M0 - μ) / M0 = (1 + μ) * (1 - μ * m) := by
    rw [hm]; field_simp
  have e2 : (1 + a0) * (μ - a0) / M0 = (1 + a0) * (μ - a0) * m := by
    rw [hm]; field_simp
  rw [e1, e2]
  have hQA : 0 ≤ Q * A1 := mul_nonneg hQ0.le hA.le
  have hB1p : 0 < B1 := lt_of_lt_of_le hA hAB
  have hJp : 0 < J := by rw [hJ]; linarith
  -- kappa
  have hκ : (1 + l) + (1 + l) * δ * m ≤ l + 2 - l * (1 + μ) * m := by
    have := mul_le_mul_of_nonneg_right hM hm0.le
    linarith
  -- identity
  have hid : l * Q * A1 * ((1 + μ) * (1 - μ * m))
        + J * (B1 * (1 + μ + (1 + a0) * (μ - a0) * m)) + 2 * Q * A1 * (1 + μ)
      = (l * Q + 2 * Q) * A1 + J * B1
        + a0 * (Q * A1 * (l + 2 - l * (1 + μ) * m) + J * B1)
        + (μ - a0) * (Q * A1 * (l + 2 - l * (1 + μ) * m) + J * B1 + J * (1 + a0) * B1 * m) := by
    ring
  rw [hid]
  -- part 1
  have hp1a : a0 * (Q * A1 * ((1 + l))) ≤ a0 * (Q * A1 * (l + 2 - l * (1 + μ) * m)) := by
    apply mul_le_mul_of_nonneg_left _ ha0
    apply mul_le_mul_of_nonneg_left _ hQA
    linarith only [hκ, mul_nonneg (by linarith only [hl] : (0:ℝ) ≤ 1 + l) (mul_nonneg hδ0 hm0.le)]
  have hp1 : (l ^ 2 + 2 * l) * A1 + B1 ≤ (l * Q + 2 * Q) * A1 + J * B1 + a0 * (Q * A1 * (1 + l) + J * B1) := by
    subst hQ hJ
    linarith [mul_nonneg (mul_nonneg ha0 (by linarith only [ha0] : (0:ℝ) ≤ 2 + a0)) (sub_nonneg.2 hAB),
      mul_nonneg (mul_nonneg (mul_nonneg ha0 hl.le) hQ0.le) hA.le]
  -- part 2
  have hq2 : Q * (M0 + δ) ≤ Q * A1 * (l + 2 - l * (1 + μ) * m) := by
    have s1 : Q * A1 * ((1 + l) + (1 + l) * δ * m) ≤ Q * A1 * (l + 2 - l * (1 + μ) * m) :=
      mul_le_mul_of_nonneg_left hκ hQA
    have s2 : M0 * (1 + δ * m) ≤ (1 + l) * A1 * (1 + δ * m) :=
      mul_le_mul_of_nonneg_right h25 (by positivity)
    have s3 : Q * (M0 * (1 + δ * m)) ≤ Q * ((1 + l) * A1 * (1 + δ * m)) :=
      mul_le_mul_of_nonneg_left s2 hQ0.le
    have s4 : Q * (M0 * (1 + δ * m)) = Q * (M0 + δ) := by
      have : M0 * (1 + δ * m) = M0 + δ * (M0 * m) := by ring
      rw [this, hmM]; ring
    linarith
  have hj2 : J * (M0 + δ) ≤ J * B1 + J * (1 + a0) * B1 * m := by
    have s2 : M0 * (1 + (1 + a0) * m) ≤ B1 * (1 + (1 + a0) * m) :=
      mul_le_mul_of_nonneg_right hMB (by positivity)
    have s3 : J * (M0 * (1 + (1 + a0) * m)) ≤ J * (B1 * (1 + (1 + a0) * m)) :=
      mul_le_mul_of_nonneg_left s2 hJp.le
    have s4 : M0 * (1 + (1 + a0) * m) = M0 + (1 + a0) * (M0 * m) := by ring
    rw [s4, hmM] at s3
    linarith [mul_nonneg hJp.le (by linarith only [ha0, hδ1] : (0:ℝ) ≤ 1 + a0 - δ)]
  have hbr : (1 + l) * (M0 + δ) ≤ Q * A1 * (l + 2 - l * (1 + μ) * m) + J * B1 + J * (1 + a0) * B1 * m := by
    have : (1 + l) * (M0 + δ) = Q * (M0 + δ) + J * (M0 + δ) := by rw [hQ, hJ]; ring
    linarith
  have hν : j ≤ μ - a0 := by linarith
  have hpos : 0 ≤ (1 + l) * (M0 + δ) := by positivity
  have hp2 : (1 + l) * j * (M0 + δ) ≤ (μ - a0) * (Q * A1 * (l + 2 - l * (1 + μ) * m) + J * B1 + J * (1 + a0) * B1 * m) := by
    have : (1 + l) * j * (M0 + δ) = j * ((1 + l) * (M0 + δ)) := by ring
    rw [this]
    calc j * ((1 + l) * (M0 + δ)) ≤ (μ - a0) * ((1 + l) * (M0 + δ)) :=
          mul_le_mul_of_nonneg_right hν hpos
      _ ≤ _ := mul_le_mul_of_nonneg_left hbr (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- The case `j ≤ k`: the discriminant test in polynomial form.
Variables are the scaled ones (`X + i = 1`): `L = 1 + l`, `a0 = k - j ≥ 0`, `Q = l - a0`,
`J = 1 + a0`, `δ = 1 - B`, `M0 = E - B`, `D = E - l δ`, `M1 = (M0 - μ)/(1 + μ)`.
Premises: `h21`, `c0 ≥ D + 1`, `Δ ≥ l D/(M0+1)`, `h22`, `h23`. -/
private theorem jk_core {l i j k Y E B Δ μ R0 z G0 det c0 δ M0 D Q J : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hk : k < l)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ)
    (hQ : Q = l - (k - j)) (hJ : J = 1 + (k - j))
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔpos : 0 < Δ) (hμ : μ * Δ = j + l * k)
    (hμM : μ < M0)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdetpos : 0 < det)
    (h21 : (1 + l) + (k - j) + l * μ < D)
    (hc0 : D + 1 ≤ c0) (hΔ2 : l * D / (M0 + 1) ≤ Δ) (h22 : E * D ≤ R0)
    (h23 : c0 * z - R0 ≤ (1 + l) * E - l * δ * M0 + j * (M0 + δ)) :
    0 < c0 ∧ 0 < Q ∧ 0 < G0 ∧ 0 < J ∧ 0 < z ∧ 0 < R0 ∧
    ((1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D - c0 * Q * G0 - J * z * R0 < 0 ∨
      ((1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D - c0 * Q * G0 - J * z * R0) ^ 2
        < 4 * c0 * Q * G0 * J * z * R0) := by
  -- basic signs
  have ha0 : 0 ≤ k - j := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hΔl : Δ ≤ l := by rw [hΔ]; nlinarith only [mul_nonneg hi hl.le, hi]
  have hμ0 : 0 ≤ μ := by
    by_contra hn; push Not at hn
    linarith only [mul_neg_of_neg_of_pos hn hΔpos, mul_nonneg hk0 hl.le, hμ, hj]
  have hkμ : k ≤ μ := by
    by_contra hn; push Not at hn
    linarith only [mul_lt_mul_of_pos_right hn hΔpos, mul_le_mul_of_nonneg_left hΔl hk0, hμ, hj]
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hMD : M0 = D - 1 + (1 + l) * δ := by rw [hM0, hD, hδ]; ring
  have hM : l * (1 + μ) + (1 + l) * δ ≤ M0 := by linarith only [h21, hMD, ha0]
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  have hJ0 : 0 < J := by rw [hJ]; linarith
  have hDp : 0 < D := by linarith only [h21, ha0, mul_nonneg hl.le hμ0, hl]
  have hED : E = D + l * δ := by rw [hD]; ring
  have hEp : (1 + l) < E := by linarith only [h21, hED, ha0, mul_nonneg hl.le hμ0, mul_nonneg hl.le hδ0]
  have hE0 : 0 < E := by linarith
  have hMl : l < M0 := by linarith only [h21, hMD, ha0, mul_nonneg hl.le hμ0, mul_nonneg (by linarith only [hl] : (0:ℝ) ≤ 1 + l) hδ0]
  have hM0p : 0 < M0 := by linarith
  have hMμ : 0 < M0 - μ := by linarith
  have hS : M0 ≤ E + l * B := by linarith only [hM0, hB0, mul_pos hl hB0]
  have hzS : z = (E + l * B) - (k - j) := by rw [hz]; ring
  have hzp : 0 < z := by linarith only [hzS, hEp, hk, hjk, hj, mul_pos hl hB0]
  have h1μ : 0 < 1 + μ := by linarith
  have hM1D : 0 < (M0 - μ) / (1 + μ) * D := by positivity
  -- Gram determinant bound
  have hGid := gram_identity (l := l) (i := i) (j := j) (k := k) (Y := Y) (E := E) (B := B)
    (Δ := Δ) (μ := μ) (R0 := R0) (z := z) (G0 := G0) (det := det) hΔ hμ hR0 hz hG0 hdet
  have hGΔ : Δ * (M0 - μ) ^ 2 ≤ G0 := by
    have h1 : Δ * (Δ * (M0 - μ) ^ 2) ≤ Δ * G0 := by
      have : (E - B - μ) = M0 - μ := by rw [hM0]
      rw [this] at hGid
      linarith only [hGid, mul_pos (by linarith only [hl] : (0:ℝ) < 1 + l) hdetpos]
    exact le_of_mul_le_mul_left h1 hΔpos
  have hG1 : l * D / (M0 + 1) * (M0 - μ) ^ 2 ≤ G0 :=
    le_trans (mul_le_mul_of_nonneg_right hΔ2 (sq_nonneg _)) hGΔ
  have hGp : 0 < G0 := lt_of_lt_of_le (by positivity) hGΔ
  have hRp : 0 < R0 := lt_of_lt_of_le (by positivity) h22
  have hc0p : 0 < c0 := by linarith
  refine ⟨hc0p, hQ0, hGp, hJ0, hzp, hRp, ?_⟩
  -- A1, B1
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = M0 * (D + 1) / (M0 + 1) := ⟨_, rfl⟩
  obtain ⟨B1, hB1d⟩ : ∃ B1, B1 = E * (E + l * B) / M0 := ⟨_, rfl⟩
  have hA1p : 0 < A1 := by rw [hA1]; positivity
  have hAE : A1 ≤ E := by
    rw [hA1, div_le_iff₀ (by linarith only [hM0p])]
    have e : E * (M0 + 1) - M0 * (D + 1) = B + l * δ * M0 := by rw [hD, hM0]; ring
    linarith only [e, hB0, mul_nonneg hl.le (mul_nonneg hδ0 hM0p.le)]
  have hEB1 : E ≤ B1 := by
    rw [hB1d, le_div_iff₀ hM0p]; nlinarith only [mul_nonneg hE0.le (sub_nonneg.2 hS)]
  have hAB : A1 ≤ B1 := le_trans hAE hEB1
  have hMB : M0 ≤ B1 := by
    have : M0 ≤ E := by rw [hM0]; linarith only [hB0]
    exact le_trans this hEB1
  have h25 : M0 ≤ (1 + l) * A1 := by
    have := eq25 (M0 := M0) (D := D) (δ := δ) (L := 1 + l) (by linarith only [hl]) hδ1 hMD hDp.le
    rw [hA1, ← mul_div_assoc, le_div_iff₀ (by linarith only [hM0p])]
    nlinarith only [mul_le_mul_of_nonneg_left this hM0p.le]
  have hi24 := ineq24 (l := l) (E := E) (B := B) (M0 := M0) (δ := δ) (D := D) (A1 := A1) (B1 := B1)
    hl hB0 hB1 hδ hM0 hD hMl hA1 hB1d
  -- P and the two squares
  obtain ⟨P, hP⟩ : ∃ P, P = (M0 - μ) / (1 + μ) * D := ⟨_, rfl⟩
  have hPp : 0 < P := by rw [hP]; exact hM1D
  have hTe : (1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D = (1 + l) * (c0 * z - R0) * P := by
    rw [hP]; ring
  rw [hTe]
  have hU1 : P * (l * Q * A1 * ((1 + μ) * (M0 - μ) / M0)) ≤ c0 * Q * G0 := by
    have e : P * (l * Q * A1 * ((1 + μ) * (M0 - μ) / M0))
        = (D + 1) * Q * (l * D / (M0 + 1) * (M0 - μ) ^ 2) := by
      rw [hP, hA1]; field_simp
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc0 hQ0.le) hG1 (by positivity) (by positivity)
  have hU2 : P * (J * (1 + μ) * E * z / (M0 - μ)) ≤ J * z * R0 := by
    have e : P * (J * (1 + μ) * E * z / (M0 - μ)) = J * z * (E * D) := by
      rw [hP]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h22 (by positivity)
  have hT2 := t2_bound (a0 := k - j) (μ := μ) (M0 := M0) (E := E) (S := E + l * B) (J := J)
    (B1 := B1) (z := z) ha0 (by linarith only [hj, hkμ]) hμM hE0 hS hzS hB1d hJ
  have h27 := core27 (l := l) (a0 := k - j) (j := j) (μ := μ) (M0 := M0) (δ := δ) (A1 := A1)
    (B1 := B1) (Q := Q) (J := J) hl ha0 hj (by linarith only [hkμ]) hQ hJ hQ0 hδ0 hδ1 hM hμM hA1p hAB hMB h25
  -- U1', U2'
  obtain ⟨U1, hU1d⟩ : ∃ U1, U1 = l * Q * A1 * ((1 + μ) * (M0 - μ) / M0) := ⟨_, rfl⟩
  obtain ⟨U2, hU2d⟩ : ∃ U2, U2 = J * (1 + μ) * E * z / (M0 - μ) := ⟨_, rfl⟩
  rw [← hU1d] at hU1 h27
  rw [← hU2d] at hU2 hT2
  have hU1p : 0 ≤ U1 := by rw [hU1d]; positivity
  have hU2p : 0 ≤ U2 := by rw [hU2d]; positivity
  -- cross term
  have hJzS : E + l * B ≤ J * z := by
    rw [hJ, hzS]
    have : 1 + (k - j) ≤ E + l * B := by linarith only [hEp, hk, hj, mul_pos hl hB0, hjk]
    nlinarith only [mul_nonneg ha0 (sub_nonneg.2 this)]
  have hlJ : l * B1 ≤ l * J * E * z / M0 := by
    have e : l * B1 = (l * E * (E + l * B)) / M0 := by rw [hB1d]; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hM0p.le
    linarith only [mul_nonneg (mul_nonneg hl.le hE0.le) (sub_nonneg.2 hJzS)]
  have hQl : Q ≤ l := by rw [hQ]; linarith only [hjk]
  have hcr : Q * A1 ≤ l * J * E * z / M0 := by
    have : Q * A1 ≤ l * B1 := mul_le_mul hQl hAB hA1p.le hl.le
    linarith only [this, hlJ]
  have hUU : (Q * A1 * (1 + μ)) ^ 2 ≤ U1 * U2 := by
    have e : U1 * U2 = (Q * A1 * (1 + μ) ^ 2) * (l * J * E * z / M0) := by
      rw [hU1d, hU2d]; field_simp
    rw [e]
    have : (Q * A1 * (1 + μ)) ^ 2 = (Q * A1 * (1 + μ) ^ 2) * (Q * A1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hcr (by positivity)
  -- the chain
  by_cases hT : (1 + l) * (c0 * z - R0) * P - c0 * Q * G0 - J * z * R0 < 0
  · exact Or.inl hT
  · right
    push Not at hT
    have hΨ : (1 + l) * (c0 * z - R0) < (l ^ 2 + 2 * l) * A1 + B1 + (1 + l) * j * (M0 + δ) := by
      have := mul_le_mul_of_nonneg_left h23 (by linarith only [hl] : (0:ℝ) ≤ 1 + l)
      linarith only [this, hi24]
    have hch : (1 + l) * (c0 * z - R0) * P
        < P * (2 * Q * A1 * (1 + μ)) + c0 * Q * G0 + J * z * R0 := by
      have s1 := mul_lt_mul_of_pos_right hΨ hPp
      have s2 : (l ^ 2 + 2 * l) * A1 + B1 + (1 + l) * j * (M0 + δ) ≤ U1 + U2 + 2 * Q * A1 * (1 + μ) := by
        linarith only [h27, hT2]
      have s3 := mul_le_mul_of_nonneg_left s2 hPp.le
      linarith only [s1, s3, hU1, hU2]
    have hTlt : (1 + l) * (c0 * z - R0) * P - c0 * Q * G0 - J * z * R0 < P * (2 * Q * A1 * (1 + μ)) := by
      linarith only [hch]
    have hsq := pow_lt_pow_left₀ hTlt hT (two_ne_zero)
    have hprod : (P * U1) * (P * U2) ≤ (c0 * Q * G0) * (J * z * R0) :=
      mul_le_mul hU1 hU2 (by positivity) (by positivity)
    have hPUU : (P * (Q * A1 * (1 + μ))) ^ 2 ≤ (P * U1) * (P * U2) := by
      have : (P * (Q * A1 * (1 + μ))) ^ 2 = P ^ 2 * (Q * A1 * (1 + μ)) ^ 2 := by ring
      rw [this]
      have : (P * U1) * (P * U2) = P ^ 2 * (U1 * U2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hUU (by positivity)
    have e4 : (P * (2 * Q * A1 * (1 + μ))) ^ 2 = 4 * (P * (Q * A1 * (1 + μ))) ^ 2 := by ring
    have e5 : 4 * c0 * Q * G0 * J * z * R0 = 4 * ((c0 * Q * G0) * (J * z * R0)) := by ring
    rw [e5]
    rw [e4] at hsq
    linarith only [hsq, hprod, hPUU]

/-- The contradiction form: the one-variable bound `(c0 G0 + R0 V)(J z + Q V)
≤ L (c0 z - R0) M1 D V`, `V > 0`, is impossible. -/
theorem jk_false {l i j k Y E B Δ μ R0 z G0 det c0 δ M0 D Q J V : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hk : k < l)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ)
    (hQ : Q = l - (k - j)) (hJ : J = 1 + (k - j))
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔpos : 0 < Δ) (hμ : μ * Δ = j + l * k)
    (hμM : μ < M0)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdetpos : 0 < det)
    (h21 : (1 + l) + (k - j) + l * μ < D)
    (hc0 : D + 1 ≤ c0) (hΔ2 : l * D / (M0 + 1) ≤ Δ) (h22 : E * D ≤ R0)
    (h23 : c0 * z - R0 ≤ (1 + l) * E - l * δ * M0 + j * (M0 + δ))
    (hV : 0 < V)
    (h19 : (c0 * G0 + R0 * V) * (J * z + Q * V)
      ≤ (1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D * V) : False := by
  have key := jk_core hl hi hj hjk hB0 hB1 hk hδ hM0 hD hQ hJ hΔ hΔpos hμ hμM hR0 hz hG0 hdet
    hdetpos h21 hc0 hΔ2 h22 h23
  obtain ⟨hc0p, hQ0, hGp, hJ0, hzp, hRp, key⟩ := key
  have hM1 : (1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D * V
      = ((1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D) * V := by ring
  obtain ⟨h1, h2⟩ := sq_disc hc0p hQ0 hGp hJ0 hzp hRp hV
    (W := (1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D) h19
  rcases key with h | h
  · linarith only [h1, h]
  · linarith only [h, h2]

/-- Satisfiability of the `jk_core` hypotheses: `l = 1, i = j = k = 0, B = 1, E = 3, Y = 1,
c0 = 4` (so `Δ = 1, μ = 0, D = 3, M0 = 2, z = 4, R0 = 11, G0 = 6, Q = J = 1`). -/
example : ∃ (l i j k Y E B Δ μ R0 z G0 det c0 δ M0 D Q J : ℝ),
    0 < l ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ k ∧ 0 < B ∧ B ≤ 1 ∧ k < l ∧ δ = 1 - B ∧ M0 = E - B ∧
    D = E - l * δ ∧ Q = l - (k - j) ∧ J = 1 + (k - j) ∧
    Δ = (l - i) * (1 - i) - i ^ 2 ∧ 0 < Δ ∧ μ * Δ = j + l * k ∧ μ < M0 ∧
    R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y ∧
    z = E + l * B + (j - k) ∧ G0 = (1 + l) * R0 - z ^ 2 ∧
    det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i) ∧
    0 < det ∧ (1 + l) + (k - j) + l * μ < D ∧ D + 1 ≤ c0 ∧ l * D / (M0 + 1) ≤ Δ ∧
    E * D ≤ R0 ∧ c0 * z - R0 ≤ (1 + l) * E - l * δ * M0 + j * (M0 + δ) :=
  ⟨1, 0, 0, 0, 1, 3, 1, 1, 0, 11, 4, 6, 1, 4, 0, 2, 3, 1, 1, by norm_num⟩

/-! ## Cap-derived premises -/

/-- The combined cap-5 row (C5cap, scaled by `f`): `E[(Y+j)i+(g+j)k] ≤ δ(gY-j²)`, `g = l-i`,
implies `i E Y + E g k ≤ δ g Y`. -/
theorem cap_row {l i j k Y E δ : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hE : 0 < E)
    (hδ0 : 0 ≤ δ)
    (cap : E * ((Y + j) * i + ((l - i) + j) * k) ≤ δ * ((l - i) * Y - j ^ 2)) :
    i * E * Y + E * (l - i) * k ≤ δ * (l - i) * Y := by
  linarith only [cap, mul_nonneg hE.le (mul_nonneg hj (add_nonneg hi hk)), mul_nonneg hδ0 (sq_nonneg j)]

/-- Raw cap (C5cap) to scaled: `e = E f`, `β = B f`, `δ = 1 - B`. -/
theorem cap7_scaled {e f bt E B i j k Y l δ : ℝ} (hf : 0 < f) (he : e = E * f) (hb : bt = B * f)
    (hδ : δ = 1 - B)
    (cap : e * ((Y + j) * i + ((l - i) + j) * k) ≤ (f - bt) * ((l - i) * Y - j ^ 2)) :
    E * ((Y + j) * i + ((l - i) + j) * k) ≤ δ * ((l - i) * Y - j ^ 2) := by
  subst he hb hδ
  have h : f * (E * ((Y + j) * i + ((l - i) + j) * k)) ≤ f * ((1 - B) * ((l - i) * Y - j ^ 2)) := by
    linarith [cap]
  exact le_of_mul_le_mul_left h hf

theorem iE_le {l i k Y E δ : ℝ} (hg : 0 < l - i) (hY : 0 < Y) (hk : 0 ≤ k) (hE : 0 < E)
    (row : i * E * Y + E * (l - i) * k ≤ δ * (l - i) * Y) : i * E ≤ δ * (l - i) := by
  have h0 : 0 ≤ E * (l - i) * k := mul_nonneg (mul_nonneg hE.le hg.le) hk
  have : i * E * Y ≤ δ * (l - i) * Y := by linarith
  exact le_of_mul_le_mul_right this hY

private theorem l1cap {l i k Y E δ : ℝ} (hg : 0 < l - i) (hY : 0 < Y) (hk : 0 ≤ k) (hE : 0 < E)
    (row : i * E * Y + E * (l - i) * k ≤ δ * (l - i) * Y) : i * (E + δ) ≤ l * δ := by
  have := iE_le hg hY hk hE row
  linarith only [this]

/-- First premise: `c0 ≥ D + 1`. -/
theorem c0_ge_D1 {l i E B δ M0 D c0 : ℝ} (hδ : δ = 1 - B) (hM0 : M0 = E - B)
    (hD : D = E - l * δ) (hc0 : c0 = E + 1 - i * (M0 + 1)) (hl1 : i * (E + δ) ≤ l * δ) :
    D + 1 ≤ c0 := by
  subst hM0 hD hc0
  have : E - B + 1 = E + δ := by rw [hδ]; ring
  rw [this]; linarith

/-- Second premise: `Δ ≥ l D/(M0+1)`. -/
theorem Delta_ge {l i E B δ M0 D Δ : ℝ} (hl : 0 < l) (hδ : δ = 1 - B) (hM0 : M0 = E - B)
    (hD : D = E - l * δ) (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hM1 : 0 < M0 + 1)
    (hl1 : i * (E + δ) ≤ l * δ) : l * D / (M0 + 1) ≤ Δ := by
  rw [div_le_iff₀ hM1]
  have : M0 + 1 = E + δ := by rw [hM0, hδ]; ring
  rw [this, hD, hΔ]
  linarith only [mul_le_mul_of_nonneg_left hl1 (by linarith : (0 : ℝ) ≤ 1 + l)]

/-- `R0 ≥ E D`. -/
theorem R0_ge {l i j k Y E B δ M0 D R0 : ℝ} (hg : 0 < l - i) (hY : 0 < Y) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hkl : k < l) (hB0 : 0 < B) (hB1 : B ≤ 1) (hE : 1 + l < E)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (row : i * E * Y + E * (l - i) * k ≤ δ * (l - i) * Y) : E * D ≤ R0 := by
  have hl : 0 < l := by linarith
  have hE0 : 0 < E := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ * Y = k * E := ⟨k * E / Y, by field_simp⟩
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ κ * Y := by rw [hκ]; positivity
    exact (mul_nonneg_iff_of_pos_right hY).1 this
  have hκ1 : i * E + (l - i) * κ ≤ δ * (l - i) := by
    have e : (i * E + (l - i) * κ) * Y = i * E * Y + E * (l - i) * k := by
      linear_combination (l - i) * hκ
    have : (i * E + (l - i) * κ) * Y ≤ (δ * (l - i)) * Y := by rw [e]; linarith
    exact le_of_mul_le_mul_right this hY
  have hκδ : κ ≤ δ := by
    have : (l - i) * κ ≤ (l - i) * δ := by linarith only [hκ1, mul_nonneg hi hE0.le]
    exact le_of_mul_le_mul_left this hg
  have hiK : i * (E + δ - κ) ≤ l * (δ - κ) := by linarith only [hκ1]
  have hM2 : i * M0 ^ 2 ≤ l * (δ - κ) * E := by
    have h0 : 0 ≤ E - B := by linarith
    have a1 : i * (E - B) ^ 2 ≤ i * E ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) 2) hi
    have a2 : i * E ^ 2 ≤ E * (i * (E + δ - κ)) := by
      linarith only [mul_nonneg (mul_nonneg hi hE0.le) (sub_nonneg.2 hκδ)]
    have a3 : E * (i * (E + δ - κ)) ≤ E * (l * (δ - κ)) := mul_le_mul_of_nonneg_left hiK hE0.le
    rw [hM0]; linarith only [a1, a2, a3]
  have hfin : 0 ≤ Y - 2 * k * E + l * κ * E := by
    have e : Y * (Y - 2 * k * E + l * κ * E) = (Y - k * E) ^ 2 + (l - k) * k * E ^ 2 := by
      linear_combination (l * E) * hκ
    have : 0 ≤ Y * (Y - 2 * k * E + l * κ * E) := by
      rw [e]; have := mul_nonneg (mul_nonneg (sub_nonneg.2 hkl.le) hk) (sq_nonneg E); linarith only [this, sq_nonneg (Y - k * E)]
    exact (mul_nonneg_iff_of_pos_left hY).1 this
  subst hR0 hD hM0 hδ
  linarith only [mul_nonneg hl.le (sq_nonneg B), mul_nonneg hj hB0.le, hM2, hfin]

/-- `Y ≥ kE + k i (M0+1)`. -/
theorem Y_ge {l i k Y E δ M0 : ℝ} (hg : 0 < l - i) (hY : 0 < Y) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (hE : 1 + l < E) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : M0 + 1 = E + δ)
    (row : i * E * Y + E * (l - i) * k ≤ δ * (l - i) * Y) : k * E + k * i * (M0 + 1) ≤ Y := by
  have hl : 0 < l := by linarith
  have hE0 : 0 < E := by linarith
  have h1δ : 0 ≤ (1 - δ) * ((l - i) * Y) := mul_nonneg (sub_nonneg.2 hδ1) (mul_nonneg hg.le hY.le)
  have hiEY : 0 ≤ i * E * Y := mul_nonneg (mul_nonneg hi hE0.le) hY.le
  have hEgk : 0 ≤ E * (l - i) * k := mul_nonneg (mul_nonneg hE0.le hg.le) hk
  have hkE : k * E ≤ Y := by
    have : (l - i) * (k * E) ≤ (l - i) * Y := by linarith only [row, h1δ, hiEY]
    exact le_of_mul_le_mul_left this hg
  have hs1 : i * E * Y ≤ (l - i) * (Y - k * E) := by linarith only [row, h1δ]
  have hs3 : i * E * (k * E) ≤ i * E * Y := mul_le_mul_of_nonneg_left hkE (mul_nonneg hi hE0.le)
  have hs4 : (l - i) * (M0 + 1) ≤ E ^ 2 := by
    rw [hM]
    nlinarith only [mul_nonneg hi (by linarith : (0 : ℝ) ≤ E + δ), mul_nonneg hl.le (sub_nonneg.2 hδ1), mul_pos (by linarith : (0 : ℝ) < E - 1 - l) (by linarith : (0 : ℝ) < E + 1)]
  have hs5 := mul_le_mul_of_nonneg_left hs4 (mul_nonneg hi hk)
  have : (l - i) * (k * i * (M0 + 1)) ≤ (l - i) * (Y - k * E) := by linarith only [hs5, hs3, hs1]
  have := le_of_mul_le_mul_left this hg
  linarith

/-- The bound `h23` on `c0 z - R0`, from the cap row. -/
theorem h23_of_cap {l i j k Y E B δ M0 R0 z c0 : ℝ} (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hB0 : 0 < B) (hB1 : B ≤ 1) (hE : 1 + l < E)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hc0 : c0 = E + 1 - i * (M0 + 1))
    (hYb : k * E + k * i * (M0 + 1) ≤ Y) :
    c0 * z - R0 ≤ (1 + l) * E - l * δ * M0 + j * (M0 + δ) := by
  have hin : 0 ≤ (E - B) + (E - B + 1) * (1 + l) * B := by
    have h0 : 0 ≤ E - B := by linarith
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ E - B + 1) (by linarith : (0 : ℝ) ≤ 1 + l)) hB0.le
    linarith
  have hf1 := mul_nonneg hi hin
  have hij := mul_nonneg (mul_nonneg hi hj) (by linarith : (0 : ℝ) ≤ E - B + 1)
  subst hδ hM0 hR0 hz hc0
  rw [show E - B + 1 = E - B + 1 from rfl] at hYb
  linarith only [hf1, hYb, hij, hk]

/-- `i < 1`, `l - i > 0`, `Y > 0` from the Gram data. -/
theorem gram_basic {l i j k Y Δ det : ℝ} (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔpos : 0 < Δ)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdetpos : 0 < det) : i < 1 ∧ 0 < l - i ∧ 0 < Y := by
  have h1 : i < 1 := by
    by_contra hn; push Not at hn
    linarith only [mul_le_mul_of_nonneg_left hn hl.le, hn, hΔ, hΔpos]
  have hg : 0 < l - i := by linarith only [hΔ, hΔpos, mul_nonneg hl.le hi]
  refine ⟨h1, hg, ?_⟩
  by_contra hn; push Not at hn
  have : Δ * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΔpos.le hn
  have e : det = Δ * Y - (l - i) * k ^ 2 - 2 * i * j * k - j ^ 2 * (1 - i) := by
    rw [hdet, hΔ]; ring
  linarith only [e, hdetpos, this, mul_nonneg hg.le (sq_nonneg k), mul_nonneg (mul_nonneg hi hj) hk, mul_nonneg (sq_nonneg j) (sub_nonneg.2 h1.le)]

/-- The four premises of `jk_core` from the cap-5 row. -/
theorem derived_premises {l i j k Y E B Δ μ R0 z c0 δ M0 D det e f bt : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hk : k < l) (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ)
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔpos : 0 < Δ) (hμ : μ * Δ = j + l * k)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k))
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdetpos : 0 < det) (h21 : (1 + l) + (k - j) + l * μ < D)
    (hc0 : c0 = E + 1 - i * (M0 + 1))
    (hf : 0 < f) (he : e = E * f) (hb : bt = B * f)
    (cap : e * ((Y + j) * i + ((l - i) + j) * k) ≤ (f - bt) * ((l - i) * Y - j ^ 2)) :
    D + 1 ≤ c0 ∧ l * D / (M0 + 1) ≤ Δ ∧ E * D ≤ R0 ∧
      c0 * z - R0 ≤ (1 + l) * E - l * δ * M0 + j * (M0 + δ) := by
  have hk0 : 0 ≤ k := by linarith
  have hΔl : Δ ≤ l := by rw [hΔ]; nlinarith only [mul_nonneg hi hl.le, hi]
  have hμ0 : 0 ≤ μ := by
    by_contra hn; push Not at hn
    linarith only [mul_neg_of_neg_of_pos hn hΔpos, mul_nonneg hk0 hl.le, hμ, hj]
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hED : E = D + l * δ := by rw [hD]; ring
  have hEp : (1 + l) < E := by
    linarith only [h21, hED, hjk, mul_nonneg hl.le hμ0, mul_nonneg hl.le hδ0]
  have hE0 : 0 < E := by linarith
  obtain ⟨_, hg, hY⟩ := gram_basic hl hi hj hk0 hΔ hΔpos hdet hdetpos
  have hcap := cap7_scaled hf he hb hδ cap
  have row := cap_row hi hj hk0 hE0 hδ0 hcap
  have hl1 := l1cap hg hY hk0 hE0 row
  have hM1 : 0 < M0 + 1 := by rw [hM0]; linarith
  have hMδ : M0 + 1 = E + δ := by rw [hM0, hδ]; ring
  refine ⟨c0_ge_D1 hδ hM0 hD hc0 hl1, Delta_ge hl hδ hM0 hD hΔ hM1 hl1,
    R0_ge hg hY hi hj hk0 hk hB0 hB1 hEp hδ hM0 hD hR0 row, ?_⟩
  exact h23_of_cap hl hi hj hk0 hB0 hB1 hEp hδ hM0 hR0 hz hc0
    (Y_ge hg hY hi hk0 hEp hδ0 hδ1 hMδ row)

/-- (C126): `1/f ≤ c0 = E + 1 - i (M0+1)` from the 126 cap
`1 + (1-β) ν ≤ e + f`, `ν (XY-k²) = (Y+k) i + (X+k) j`, `X = 1 - i`. -/
theorem c0_ge_inv {i j k X Y E B M0 ν e f bt : ℝ} (hf : 0 < f) (he : e = E * f) (hb : bt = B * f)
    (hX : X = 1 - i) (hi : 0 ≤ i) (hi1 : i < 1) (hj : 0 ≤ j) (hk : 0 ≤ k) (hY : 0 < Y)
    (hXY : 0 < X * Y - k ^ 2) (hν : ν * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j)
    (hM0 : M0 = E - B) (hM1 : 0 < M0 + 1)
    (hcap : 1 + (1 - bt) * ν ≤ e + f) :
    1 / f ≤ E + 1 - i * (M0 + 1) := by
  have hXp : 0 < X := by rw [hX]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / f := ⟨_, rfl⟩
  rw [← hw]
  have hwf : w * f = 1 := by rw [hw]; field_simp
  have hwp : 0 < w := by rw [hw]; positivity
  have e1 : w * (1 + (1 - bt) * ν) = w * (1 + ν) - B * ν := by
    rw [hb]; linear_combination (-B * ν) * hwf
  have e2 : w * (e + f) = E + 1 := by rw [he]; linear_combination (E + 1) * hwf
  have h1 := mul_le_mul_of_nonneg_left hcap hwp.le
  rw [e1, e2] at h1
  have hν0 : 0 ≤ ν := by
    have : 0 ≤ ν * (X * Y - k ^ 2) := by
      rw [hν]; have := mul_nonneg hXp.le hj; positivity
    exact (mul_nonneg_iff_of_pos_right hXY).1 this
  have hν1 : i * Y ≤ ν * (X * Y - k ^ 2) := by
    rw [hν]; linarith only [mul_nonneg hk hi, mul_nonneg (add_nonneg hXp.le hk) hj]
  have hν2 : i * Y ≤ ν * X * Y := by linarith only [hν1, mul_nonneg hν0 (sq_nonneg k)]
  have hν3 : i ≤ ν * X := le_of_mul_le_mul_right (by linarith) hY
  have hν4 : i * (1 + ν) ≤ ν := by rw [hX] at hν3; linarith only [hν3]
  have hfin : (1 + ν) * (w - (E + 1 - i * (M0 + 1))) ≤ 0 := by
    rw [hM0] at hM1 ⊢
    linarith only [h1, mul_nonneg hM1.le (sub_nonneg.2 hν4)]
  have h1ν : 0 < 1 + ν := by linarith
  by_contra hn; push Not at hn
  linarith only [hfin, mul_pos h1ν (sub_pos.2 hn)]

set_option maxHeartbeats 1000000 in
/-- `jk_false` with the four premises replaced by the cap-5 row (C5cap), `c0` named by
`E + 1 - i (M0+1)`.  `h19` is the one-variable bound for this `c0` (valid since
`c0 ≥ 1/f`, `c0_ge_inv`). -/
theorem jk_false' {l i j k Y E B Δ μ R0 z G0 det c0 δ M0 D Q J V e f bt : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hk : k < l)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ)
    (hQ : Q = l - (k - j)) (hJ : J = 1 + (k - j))
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔpos : 0 < Δ) (hμ : μ * Δ = j + l * k)
    (hμM : μ < M0)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdetpos : 0 < det)
    (h21 : (1 + l) + (k - j) + l * μ < D)
    (hc0 : c0 = E + 1 - i * (M0 + 1))
    (hf : 0 < f) (he : e = E * f) (hb : bt = B * f)
    (cap : e * ((Y + j) * i + ((l - i) + j) * k) ≤ (f - bt) * ((l - i) * Y - j ^ 2))
    (hV : 0 < V)
    (h19 : (c0 * G0 + R0 * V) * (J * z + Q * V)
      ≤ (1 + l) * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D * V) : False := by
  obtain ⟨p1, p2, p3, p4⟩ := derived_premises hl hi hj hjk hB0 hB1 hk hδ hM0 hD hΔ hΔpos hμ
    hR0 hz hdet hdetpos h21 hc0 hf he hb cap
  exact jk_false hl hi hj hjk hB0 hB1 hk hδ hM0 hD hQ hJ hΔ hΔpos hμ hμM hR0 hz hG0 hdet
    hdetpos h21 p1 p2 p3 p4 hV h19

/-- Satisfiability: `l=1, i=j=k=0, B=1, E=3, Y=1, f=1, e=3, β=1`. -/
example : ∃ (l i j k Y E B Δ μ R0 z det c0 δ M0 D e f bt : ℝ),
    0 < l ∧ 0 ≤ i ∧ 0 ≤ j ∧ j ≤ k ∧ 0 < B ∧ B ≤ 1 ∧ k < l ∧ δ = 1 - B ∧ M0 = E - B ∧
    D = E - l * δ ∧ Δ = (l - i) * (1 - i) - i ^ 2 ∧ 0 < Δ ∧ μ * Δ = j + l * k ∧ μ < M0 ∧
    R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y ∧
    z = E + l * B + (j - k) ∧
    det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i) ∧
    0 < det ∧ (1 + l) + (k - j) + l * μ < D ∧ c0 = E + 1 - i * (M0 + 1) ∧
    0 < f ∧ e = E * f ∧ bt = B * f ∧
    e * ((Y + j) * i + ((l - i) + j) * k) ≤ (f - bt) * ((l - i) * Y - j ^ 2) :=
  ⟨1, 0, 0, 0, 1, 3, 1, 1, 0, 11, 4, 1, 4, 0, 2, 3, 3, 1, 1, by norm_num⟩

end Minimality.LeafB.JKCore
