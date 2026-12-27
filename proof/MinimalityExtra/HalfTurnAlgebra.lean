module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt

/-!
# Pentagonal bipyramids with a half-turn: inequalities

The solid has the vertices `v = (0, 0, h)`, `t, t' = (±1, 0, ta)`, `m, m' = (0, ±1, mu)` and
`d, d' = ±(x, y, 0)` in an oblique frame: The axis of the half-turn is perpendicular to the other two
directions, whose Gram matrix is `K, -g; -g, L`. We write `a = x K - y g` and `b = y L - x g`.

`N` is the view along the normal of the plane through `m, d, t'`. That plane has height
`ta - P` at the axis, where `(1 + x - y) P = ta - y (ta - mu)`, and `R = ta - P - mu`. In the view,
a point at height `z` is shifted by `-z (A, B)`, where `K A - g B = P` and `L B - g A = R`.
We write `D = A y - B x`. `W` is the view along the common direction of the plane through the axis
and `t` and the plane through `d, d', m`.
-/

@[expose] public section

namespace MinimalityExtra.HalfTurn

variable {x y mu ta h K L g A B D P R : ℝ}

/-- The plane of the view `N` has the vertex `t` above it. -/
theorem plane_pos (hmu : 0 < mu) (hmt : mu < ta) (hx : 0 < x) (hS : 0 < 1 + x - y)
    (hP : (1 + x - y) * P = ta - y * (ta - mu))
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g)
    (H2 : (x * (x * K - y * g) + y * (y * L - x * g)) * (ta - mu) + (x * K - y * g) * mu
      ≤ (y * L - x * g) * ta) : 0 < P := by
  have h1 : 0 < (x * K - y * g) * (mu + x * (ta - mu)) :=
    mul_pos ha (add_pos hmu (mul_pos hx (sub_pos.2 hmt)))
  have h2 : 0 < (y * L - x * g) * ((1 + x - y) * P) := by rw [hP]; linarith only [H2, h1]
  have h3 : 0 < (1 + x - y) * P := pos_of_mul_pos_right h2 hb
  exact pos_of_mul_pos_right h3 hS.le

/-- In the view `N` the high end of the axis lies between `d'` and `t'`: the third sign. -/
theorem shift_det_pos (hmu : 0 < mu) (hS : 0 < 1 + x - y)
    (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hR : R = ta - P - mu)
    (hdet : 0 < K * L - g * g) (hA : K * A - g * B = P) (hB : L * B - g * A = R)
    (ha : 0 < x * K - y * g)
    (H2 : (x * (x * K - y * g) + y * (y * L - x * g)) * (ta - mu) + (x * K - y * g) * mu
      ≤ (y * L - x * g) * ta) : 0 < A * y - B * x := by
  have h1 : (K * L - g * g) * (A * y - B * x) = P * (y * L - x * g) - R * (x * K - y * g) := by
    rw [← hA, ← hB]; ring
  have h2 : 2 * (x * K - y * g) * mu
      ≤ (1 + x - y) * (P * (y * L - x * g) - R * (x * K - y * g)) := by
    have h3 : (1 + x - y) * (P * (y * L - x * g) - R * (x * K - y * g))
        = (ta - y * (ta - mu)) * (y * L - x * g)
          - ((1 + x - y) * (ta - mu) - (ta - y * (ta - mu))) * (x * K - y * g) := by
      rw [hR]; linear_combination ((y * L - x * g) + (x * K - y * g)) * hP
    rw [h3]; linarith only [H2]
  have h4 : 0 < (1 + x - y) * ((K * L - g * g) * (A * y - B * x)) := by
    rw [h1]; exact lt_of_lt_of_le (by positivity) h2
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h4 hS.le) hdet.le

/-- The same for `B`. The plane meets the axis at the height `ta - P > 0`. -/
theorem shift_snd_pos (hmt : mu < ta) (hta : 0 < ta) (hP : 0 < P) (hc : 0 < ta - P)
    (hR : R = ta - P - mu) (hK : 0 < K) (hdet : 0 < K * L - g * g)
    (hA : K * A - g * B = P) (hB : L * B - g * A = R) (H3 : K * mu ≤ g * ta) : 0 < B := by
  have h1 : (K * L - g * g) * B = P * g + R * K := by rw [← hA, ← hB]; ring
  have h2 : K * ((ta - P) * (ta - mu)) ≤ ta * ((K * L - g * g) * B) := by
    rw [h1, hR]; linarith only [mul_le_mul_of_nonneg_left H3 hP.le]
  have h3 : 0 < K * ((ta - P) * (ta - mu)) := mul_pos hK (mul_pos hc (sub_pos.2 hmt))
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (h3.trans_le h2) hta.le) hdet.le

/-- View `N`: If `m'` comes before `d'` on the rim, then `t` comes before `d'`. -/
theorem t_before_d (hmu : 0 < mu) (hta : 0 < ta) (hT : y * mu < x * ta) (h : x < mu * D) :
    y < ta * D := by
  refine lt_of_mul_lt_mul_left ?_ hmu.le
  linarith only [hT, mul_lt_mul_of_pos_right h hta]

/-- View `N`: If `t` comes before `d'` on the rim, then `t` comes before `m'`. -/
theorem t_before_m (hy : 0 < y) (hta : 0 < ta) (hmt : mu < ta) (hB : 0 ≤ B)
    (hT : y * mu ≤ x * ta) (hD : D = A * y - B * x) (h : y ≤ ta * D) :
    1 + y - x ≤ ta * A - mu * B + (ta - mu) * D := by
  have h1 : y * (ta * A - mu * B + (ta - mu) * D)
      = ta * D + (ta - mu) * y * D + B * (x * ta - y * mu) := by rw [hD]; ring
  have h2 : 0 ≤ B * (x * ta - y * mu) := mul_nonneg hB (sub_nonneg.2 hT)
  have h3 : y * (y - x) ≤ (ta - mu) * y * D := by
    have h4 : (ta - mu) * y * y ≤ (ta - mu) * y * (ta * D) :=
      mul_le_mul_of_nonneg_left h (mul_pos (sub_pos.2 hmt) hy).le
    refine le_of_mul_le_mul_left ?_ hta
    linarith only [h4, mul_le_mul_of_nonneg_left hT hy.le]
  refine le_of_mul_le_mul_left ?_ hy
  linarith only [h, h1, h2, h3]

/-- View `N`: `d', t, m'` are not all on the rim in this order. -/
theorem not_d_t_m (hB : 0 < B) (hP : 0 < ta - y * (ta - mu)) (h1 : ta * B ≤ y)
    (h2 : 1 ≤ (ta - mu) * B) (hy : 0 < y) : False := by
  linarith only [h1, mul_pos hB hP, mul_le_mul_of_nonneg_left h2 hy.le]

/-- View `N`: `t, d', m'` are not all on the rim in this order. -/
theorem not_t_d_m (hy : 0 < y) (hP : 0 < P) (hc : 0 < x * P + y * R)
    (hta : ta = (1 + x) * P + y * R) (hD : D = A * y - B * x) (h1 : y ≤ ta * D)
    (h2 : A * P + B * R ≤ 1) (h3 : y < ta * B) : False := by
  have h4 : ta * D - y * (A * P + B * R) = (x * P + y * R) * (D - B) := by rw [hta, hD]; ring
  have h5 : 0 ≤ D - B := by
    refine nonneg_of_mul_nonneg_right ?_ hc
    rw [← h4]; nlinarith only [hy, h1, h2]
  have h6 : ta * B ≤ y * (A * P + B * R) := by
    have : y * (A * P + B * R) - ta * B = P * (D - B) := by rw [hta, hD]; ring
    linarith only [this, mul_nonneg hP.le h5]
  nlinarith only [hy, h2, h3, h6]

/-- View `N`: If `v` and `d'` are both on the rim, then `m'` lies between them. The hypothesis `hT`
says that `v` is a vertex of the four faces around it. -/
theorem m_between_v_d (hy : 0 < y) (hD : D = A * y - B * x) (hD0 : 0 < D) (hx : 0 < x)
    (hT : h * (x + y - 1) < x * ta + y * mu) (h1 : 0 ≤ (h - ta) * D + (h * B - y)) :
    (h - mu) * D + x - h * A < 0 := by
  have h2 : y * ((h - mu) * D + x - h * A)
      = -(D * (x * ta + y * mu - h * (x + y - 1))) - x * ((h - ta) * D + (h * B - y)) := by
    rw [hD]; ring
  have h3 : 0 < D * (x * ta + y * mu - h * (x + y - 1)) := mul_pos hD0 (sub_pos.2 hT)
  have h4 := mul_nonneg hx.le h1
  exact neg_of_mul_neg_right (by rw [h2]; linarith) hy.le

/-- View `N`: If `v` comes before `t'` on the rim, then `m'` does not come later. -/
theorem not_v_t_m (hj : 0 ≤ h - mu) (hB : 0 ≤ B) (h1 : 0 ≤ (h - ta) * A - (h - mu) * B - 1)
    (h2 : 0 < 1 - (h - ta) * A - (h - mu) * B) : False := by
  linarith only [h1, h2, mul_nonneg hj hB]

/-- View `W`, with `w = mu y / x`: `d'` and `t` are not both above `m` and `m'`. -/
theorem w_high {a w : ℝ} (hmu : 0 < mu) (hmt : mu < ta) (ha : 0 < a)
    (H3 : a * (ta - mu) + K * mu ≤ g * ta) (h1 : g - w * mu ≤ -a)
    (h2 : g - w * mu ≤ K - ta * w) : False := by
  have h3 : (a + w * mu) * (ta - mu) ≤ g * (ta - mu) := by nlinarith only [hmu, H3, h2]
  have := le_of_mul_le_mul_right h3 (sub_pos.2 hmt)
  linarith

/-- View `W`: `d'` and `t` are not both below `m` and `m'`. -/
theorem w_low {a w : ℝ} (hmu : 0 < mu) (hmt : mu < ta) (hK : 0 < K)
    (H3 : a * (ta - mu) + K * mu ≤ g * ta) (h1 : g + w * mu ≤ a)
    (h2 : K - ta * w ≤ -(g + w * mu)) : False := by
  have h3 : ta * w ≤ a - K := by
    refine le_of_mul_le_mul_left ?_ hmu
    nlinarith
  nlinarith only [hmu, hmt, hK, H3, h1, h2]

/-- View `W`: `d'` and `v` are not both below `m` and `m'`. -/
theorem w_low_top (hx : 0 < x) (hy : 0 < y) (hmu : 0 < mu) (hmt : mu < ta) (hth : ta < h)
    (hg : 0 < g) (hb : 0 ≤ y * L - x * g)
    (H3 : (x * K - y * g) * (ta - mu) + K * mu ≤ g * ta) (H4 : L * (h - ta) ≤ g * (h - mu))
    (h1 : g + mu * y / x * mu ≤ x * K - y * g) (h2 : g ≤ (h - mu) * (mu * y / x)) : False := by
  obtain ⟨w, hw⟩ : ∃ w, w = mu * y / x := ⟨_, rfl⟩
  rw [← hw] at h1 h2
  have hw0 : 0 < w := by rw [hw]; positivity
  have hd : 0 < ta - mu := sub_pos.2 hmt
  have hz : 0 < x * (ta - mu) + mu := by positivity
  have h3 : x * (h - ta) ≤ y * (h - mu) := by
    refine le_of_mul_le_mul_left ?_ hg
    linarith only [mul_le_mul_of_nonneg_left H4 hy.le, mul_nonneg hb (sub_pos.2 hth).le]
  have h4 : w * (x * (ta - mu) + mu) ≤ g * (x - 1 - y) := by
    refine le_of_mul_le_mul_left ?_ hmu
    linarith only [mul_le_mul_of_nonneg_right h1 hz.le, mul_le_mul_of_nonneg_left H3 hx.le]
  have h5 : 0 < x - 1 - y := pos_of_mul_pos_right ((mul_pos hw0 hz).trans_le h4) hg.le
  have h6 : x * (ta - mu) + mu ≤ (h - mu) * (x - 1 - y) := by
    refine le_of_mul_le_mul_left ?_ hw0
    linarith only [h4, mul_le_mul_of_nonneg_right h2 h5.le]
  linarith only [hmu, hmt, hth, h3, h6]

end MinimalityExtra.HalfTurn
