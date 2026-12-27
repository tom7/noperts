module

public import MinimalityExtra.EdgeQuadShadow

/-!
# Pentagonal bipyramids with a half-turn: the view along an edge

The solid has the vertices `v = h n`, `t, t' = ±e₁ + ta n`, `m, m' = ±e₂ + mu n` and `d, d' = ±(x e₁ + y e₂)`,
where the axis `n` of the half-turn is a unit vector perpendicular to `e₁` and `e₂`. Look along the edge `dm`. If `1 ≤ y`,
the shadow is a quadrilateral with the corners `d = m`, `d'`, `m'`, `t`. The other vertices `v` and `t'` are
strictly inside (`EdgeData.hidden_v`, `EdgeData.hidden_t'`). No metric quantity occurs in this statement.
So the view has one hill unless `t` and `d'` are both above `m` and `m'` (`EdgeData.isLocallyRupert_of_edge`).

This covers the case in which the view `N` along the normal of the plane `d m t'` has two hills
because `v`, `m'`, `t` are corners of its rim in this order (`EdgeData.isLocallyRupert_of_pattern`). There the shift
`(A, B)` of `N` satisfies `(ta - mu) A < 1` and `(ta - mu) B ≤ 1`, while `A p + B q = mu`. Here
`p = x K - (y - 1) g` and `q = (y - 1) L - x g`. Hence `mu (ta - mu) < p + |q|`, and this says that `t` is
lower than `m` or lower than `m'` in the view along `dm`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.HalfTurn

variable {x y mu ta h K L g A B D P R p q : ℝ}

/-! ## Inequalities -/

/-- The first coordinate of the shift of `N`, if `d, m', t` and `v, m', t` turn to the left. -/
theorem shift_fst_lt (hmt : mu < ta) (hth : ta < h) (hmu : 0 < mu) (hy : 1 ≤ y)
    (hT2 : h * (x + y - 1) < x * ta + y * mu) (h1 : (h - mu) * B ≤ 1 + (h - ta) * A)
    (h2 : ta * A - mu * B + (ta - mu) * (A * y - B * x) < 1 + y - x) (hx : 0 < x) :
    (ta - mu) * A < 1 := by
  have hj : 0 < h - mu := by linarith
  have hc : 0 < (h - mu) * (1 + y - x) + mu + x * (ta - mu) := by nlinarith only [hmt, hth, hy, hT2]
  have hw : 0 < mu + x * (ta - mu) := add_pos hmu (mul_pos hx (sub_pos.2 hmt))
  have h3 := mul_le_mul_of_nonneg_right h1 hw.le
  have h4 := mul_lt_mul_of_pos_left h2 hj
  refine lt_of_mul_lt_mul_left ?_ hc.le
  linarith [show ((h - mu) * (1 + y - x) + mu + x * (ta - mu)) * ((ta - mu) * A)
    = (h - mu) * (ta * A - mu * B + (ta - mu) * (A * y - B * x))
      + (h - mu) * B * (mu + x * (ta - mu)) - (h - ta) * A * (mu + x * (ta - mu)) by ring]

/-- The second coordinate of the shift of `N`. -/
theorem shift_snd_le (hmt : mu < ta) (hth : ta < h) (h1 : (h - mu) * B ≤ 1 + (h - ta) * A)
    (hA : (ta - mu) * A ≤ 1) : (ta - mu) * B ≤ 1 := by
  have hj : 0 < h - mu := by linarith
  refine le_of_mul_le_mul_left ?_ hj
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_pos.2 hmt).le, mul_le_mul_of_nonneg_left hA (sub_pos.2 hth).le]

/-- The shift of `N` in terms of `p` and `q`. -/
theorem shift_eq (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hR : R = ta - P - mu)
    (hA : K * A - g * B = P) (hB : L * B - g * A = R) :
    A * (x * K - (y - 1) * g) + B * ((y - 1) * L - x * g) = mu := by
  rw [hR] at hB
  linear_combination x * hA + (y - 1) * hB + hP

/-- The inequality behind the view along `dm`. -/
theorem lt_add_abs (hmt : mu < ta) (hp : 0 < p) (hB0 : 0 ≤ B) (hA : (ta - mu) * A < 1)
    (hB : (ta - mu) * B ≤ 1) (h : A * p + B * q = mu) : mu * (ta - mu) < p + |q| := by
  have h1 : (ta - mu) * A * p < 1 * p := mul_lt_mul_of_pos_right hA hp
  have h2 : (ta - mu) * B * q ≤ (ta - mu) * B * |q| :=
    mul_le_mul_of_nonneg_left (le_abs_self q) (mul_nonneg (sub_pos.2 hmt).le hB0)
  have h3 : (ta - mu) * B * |q| ≤ 1 * |q| := mul_le_mul_of_nonneg_right hB (abs_nonneg q)
  have h4 : mu * (ta - mu) = (ta - mu) * A * p + (ta - mu) * B * q := by rw [← h]; ring
  linarith

/-- In the pattern `v, m', t` of `N`, the vertices `t, d', m'` do not all have the same height over `dm`. -/
theorem not_level (hmu : 0 < mu) (hS : 0 < 1 + x - y) (hdet : 0 < K * L - g * g)
    (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hR : R = ta - P - mu)
    (hA : K * A - g * B = P) (hB : L * B - g * A = R) (hT1 : y * mu < x * ta)
    (h2 : ta * A - mu * B + (ta - mu) * (A * y - B * x) < 1 + y - x)
    (e1 : (x * K - (y - 1) * g) + ((y - 1) * L - x * g) = mu * (ta - mu))
    (e2 : x * (x * K - (y - 1) * g) + (y - 1) * ((y - 1) * L - x * g) = mu ^ 2) : False := by
  have p1 : x * K - (y - 1) * g = mu * P := by
    refine mul_left_cancel₀ hS.ne' ?_
    linear_combination e2 - (y - 1) * e1 - mu * hP
  have q1 : (y - 1) * L - x * g = mu * R := by rw [hR]; linear_combination e1 - p1
  have a1 : mu * A = x := by
    refine mul_left_cancel₀ hdet.ne' ?_
    linear_combination mu * L * hA + mu * g * hB - L * p1 - g * q1
  have b1 : mu * B = y - 1 := by
    refine mul_left_cancel₀ hdet.ne' ?_
    linear_combination mu * g * hA + mu * K * hB - g * p1 - K * q1
  have h3 := mul_lt_mul_of_pos_left h2 hmu
  have h4 : mu * (ta * A - mu * B + (ta - mu) * (A * y - B * x))
      = ta * x - mu * (y - 1) + (ta - mu) * x := by
    linear_combination (ta + (ta - mu) * y) * a1 - (mu + (ta - mu) * x) * b1
  linarith only [hT1, h3, h4]

/-! ### The view `N` when the view along `dm` has two hills -/

/-- If `t` is at least as high as `m` and `m'` (this is the inequality `h`), and `d'` is above `m'` in the view along `dm`, then `m'` is
below the plane `d m t'`. -/
theorem m_low (hx : 0 < x) (hS : 0 < 1 + x - y) (hy : 1 ≤ y) (hmu : 0 < mu)
    (h : p + |q| ≤ mu * (ta - mu)) (hd : mu ^ 2 < x * p + (y - 1) * q) : mu < x * (ta - mu) := by
  by_contra hc
  have h1 := mul_le_mul_of_nonneg_left h hx.le
  have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hc) hmu.le
  have h3 : (y - 1) * q ≤ (y - 1) * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) (by linarith)
  have h4 : 0 ≤ (1 + x - y) * |q| := mul_nonneg hS.le (abs_nonneg q)
  linarith only [hd, h1, h2, h3, h4]

/-- In the view `N`, the vertices `d'` and `t` are neighbors on the rim in this order only if they have the same shadow. The
first inequality says that `m'` is on the left of `d' t`, the third says this for `v`, and the second for `d`. -/
theorem same_shadow (hy : 0 < y) (hta : 0 < ta) (hth : ta < h) (hP0 : 0 < P) (hc : 0 < ta - P)
    (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hS : 0 < 1 + x - y) (hD : D = A * y - B * x)
    (h1 : 0 ≤ ta * A - mu * B - (ta - mu) * D - (1 + x - y)) (h2 : ta * D ≤ y)
    (h3 : 0 ≤ y - h * B + (h - ta) * D) : ta * B = y ∧ ta * A = 1 + x := by
  have e1 : (1 + x - y) * (ta - P) = x * ta - y * mu := by linear_combination -hP
  have h4 : 0 ≤ (1 + x - y) * (D * P + B * (ta - P) - y) := by
    have : (1 + x - y) * (D * P + B * (ta - P) - y)
        = y * (ta * A - mu * B - (ta - mu) * D - (1 + x - y)) := by
      rw [hD]; linear_combination (A * y - B * x) * hP + B * e1
    rw [this]; exact mul_nonneg hy.le h1
  have h5 : 0 ≤ D * P + B * (ta - P) - y := nonneg_of_mul_nonneg_right h4 hS
  have h6 : 0 ≤ (ta - P) * (B - D) := by linarith
  have h7 : 0 ≤ B - D := nonneg_of_mul_nonneg_right h6 hc
  have h8 : ta * B ≤ y := by linarith only [h3, mul_nonneg (sub_pos.2 hth).le h7]
  have h9 : ta * B = y := by linarith only [h5, h8, mul_nonneg hP0.le h7]
  have h10 : ta * D = y := by
    refine le_antisymm h2 (le_of_mul_le_mul_left ?_ (sub_pos.2 hth))
    nlinarith only [hta, hth, h9, mul_nonneg hta.le h3]
  refine ⟨h9, mul_left_cancel₀ hy.ne' ?_⟩
  linear_combination h10 + x * h9 - ta * hD

/-! ## The solid -/

/-- The solid, in an oblique frame. The second and third inequality for the heights say that the faces are those
of a pentagonal bipyramid with the equator `v, t, d, d', t'`. -/
structure EdgeData (e₁ e₂ n : ℝ³) (x y mu ta h : ℝ) : Prop where
  det : Minimality.det3 e₁ e₂ n ≠ 0
  x_pos : 0 < x
  y_ge : 1 ≤ y
  mu_pos : 0 < mu
  mu_lt : mu < ta
  ta_lt : ta < h
  t1 : y * mu < x * ta
  t2 : h * (x + y - 1) < x * ta + y * mu

/-- The vertices `v, d, d', m, m', t, t'`. -/
noncomputable def solid (e₁ e₂ n : ℝ³) (x y mu ta h : ℝ) : Finset ℝ³ :=
  {h • n, x • e₁ + y • e₂, -(x • e₁ + y • e₂), e₂ + mu • n, -e₂ + mu • n, e₁ + ta • n, -e₁ + ta • n}

namespace EdgeData

variable {e₁ e₂ n : ℝ³} (H : EdgeData e₁ e₂ n x y mu ta h)

include H

theorem plane : 0 < ta - y * (ta - mu) := by
  have := H.x_pos; have := H.mu_lt; have := H.ta_lt; have := H.y_ge; have := H.t2
  linarith only [this, mul_pos H.x_pos (sub_pos.2 H.ta_lt), mul_nonneg (sub_nonneg.2 H.y_ge) (sub_pos.2 H.ta_lt).le]

theorem slope : 0 < 1 + x - y := by
  by_contra hc
  have h1 : 1 + x ≤ y := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 H.mu_pos.le
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_pos.2 (H.mu_lt.trans H.ta_lt)).le
  have h4 := H.t1; have h5 := H.t2
  have h6 := mul_pos H.x_pos (sub_pos.2 H.ta_lt)
  linarith only [h2, h3, h4, h5, h6]

/-- `v` is under the shadow, seen from the corner `d`. -/
theorem hidden_v (s : ℝ) :
    ∃ m₀ m₂ m₃ r : ℝ, 0 < m₀ ∧ 0 < m₂ ∧ 0 ≤ m₃ ∧ m₀ + m₂ + m₃ = 1 ∧
      h • n + r • ((e₂ + mu • n) - (x • e₁ + y • e₂))
        = m₀ • ((x • e₁ + y • e₂) + s • ((e₂ + mu • n) - (x • e₁ + y • e₂)))
          + m₂ • (-e₂ + mu • n) + m₃ • (e₁ + ta • n) := by
  have hx := H.x_pos; have hmu := H.mu_pos
  have hd := sub_pos.2 H.mu_lt
  have hk := sub_pos.2 H.ta_lt
  have hw : 0 < x * (ta - mu) + mu := by positivity
  have hj : 0 < h - mu := by linarith
  have h1 := H.t2
  have h2 := mul_nonneg (sub_nonneg.2 H.y_ge) hj.le
  have e0 : (mu - x * (h - ta) + (y - 1) * (h - mu)) / (2 * (x * (ta - mu) + mu))
      + (mu - x * (h - ta) - (y - 1) * (h - mu)) / (2 * (x * (ta - mu) + mu))
      + (x * (h - mu)) / (x * (ta - mu) + mu) = 1 := by field_simp; ring
  refine ⟨_, _, _, s * ((mu - x * (h - ta) + (y - 1) * (h - mu)) / (2 * (x * (ta - mu) + mu)))
    - (h - mu * ((mu - x * (h - ta) - (y - 1) * (h - mu)) / (2 * (x * (ta - mu) + mu)))
      - ta * ((x * (h - mu)) / (x * (ta - mu) + mu))) / mu, ?_, ?_, ?_, e0, ?_⟩
  · exact div_pos (by linarith only [h1, h2]) (by positivity)
  · exact div_pos (by linarith only [h1]) (by positivity)
  · positivity
  · match_scalars <;> field_simp <;> ring

/-- `t'` is under the shadow. There are two cases, for the triangle in which its shadow lies. -/
theorem hidden_t' (s : ℝ) :
    ∃ m₀ m₁ m₂ m₃ r : ℝ, 0 < m₀ ∧ 0 ≤ m₁ ∧ 0 < m₂ ∧ 0 ≤ m₃ ∧ m₀ + m₁ + m₂ + m₃ = 1 ∧
      (-e₁ + ta • n) + r • ((e₂ + mu • n) - (x • e₁ + y • e₂))
        = m₀ • ((x • e₁ + y • e₂) + s • ((e₂ + mu • n) - (x • e₁ + y • e₂)))
          + m₁ • (-(x • e₁ + y • e₂)) + m₂ • (-e₂ + mu • n) + m₃ • (e₁ + ta • n) := by
  have hx := H.x_pos; have hmu := H.mu_pos
  have hd := sub_pos.2 H.mu_lt
  have hw : 0 < x * (ta - mu) + mu := by positivity
  have hP := H.plane
  have hy := H.y_ge
  rcases le_total (x * (ta - mu)) mu with hc | hc
  · refine ⟨(x + y - 1) / (2 * x), (mu - x * (ta - mu)) / (2 * x * mu), (x * ta - y * mu) / (2 * x * mu), 0,
      s * ((x + y - 1) / (2 * x)) - (x * ta + y * mu) / (2 * x * mu), ?_, ?_, ?_, le_rfl, ?_, ?_⟩
    · exact div_pos (by linarith) (by positivity)
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_pos (by linarith [H.t1]) (by positivity)
    · field_simp; ring
    · match_scalars <;> field_simp <;> ring
  · refine ⟨(mu + (y - 1) * (ta - mu)) / (x * (ta - mu) + mu), 0, (mu - (y - 1) * (ta - mu)) / (x * (ta - mu) + mu),
      (x * (ta - mu) - mu) / (x * (ta - mu) + mu),
      s * ((mu + (y - 1) * (ta - mu)) / (x * (ta - mu) + mu))
        - (ta - mu * ((mu - (y - 1) * (ta - mu)) / (x * (ta - mu) + mu))
          - ta * ((x * (ta - mu) - mu) / (x * (ta - mu) + mu))) / mu, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by nlinarith only [hmu, hd, hy]) hw
    · exact div_pos (by linarith only [hP]) hw
    · exact div_nonneg (by linarith) hw.le
    · field_simp; ring
    · match_scalars <;> field_simp <;> ring

/-- **The view along the edge `dm`.** The solid is locally Rupert unless `t` and `d'` are both at least as high as `m`
and `m'` in this view; ties of `t`, `d'` and `m'` are excluded. -/
theorem isLocallyRupert_of_edge {u : ℝ³} (hu : u = (e₂ + mu • n) - (x • e₁ + y • e₂))
    (hd : ⟪x • e₁ + y • e₂, u⟫ < ⟪-(x • e₁ + y • e₂), u⟫)
    (hc : ⟪e₁ + ta • n, u⟫ < ⟪-e₂ + mu • n, u⟫ ∨ ⟪-(x • e₁ + y • e₂), u⟫ < ⟪-e₂ + mu • n, u⟫ ∨
      (⟪e₁ + ta • n, u⟫ < ⟪e₂ + mu • n, u⟫ ∨ ⟪-(x • e₁ + y • e₂), u⟫ < ⟪e₂ + mu • n, u⟫) ∧
      (⟪-e₂ + mu • n, u⟫ < ⟪e₁ + ta • n, u⟫ ∨ ⟪-e₂ + mu • n, u⟫ < ⟪-(x • e₁ + y • e₂), u⟫)) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  have hx := H.x_pos; have hmu := H.mu_pos
  have hde := sub_pos.2 H.mu_lt
  have hta := hmu.trans H.mu_lt
  have hy : 0 < y := by linarith [H.y_ge]
  have hN : 0 < x * ta + y * mu := by positivity
  have hl : 0 < (x * (ta - mu) + mu) / (x * ta + y * mu) := by positivity
  have hm : 0 < 2 * x * mu / (x * ta + y * mu) := by positivity
  have hlm : 1 < (x * (ta - mu) + mu) / (x * ta + y * mu) + 2 * x * mu / (x * ta + y * mu) := by
    rw [← add_div, one_lt_div hN]; linarith only [mul_pos H.slope hmu]
  refine HasInwardMotion.isLocallyRupert ?_
  have key : (⟪e₁ + ta • n, u⟫ < ⟪-e₂ + mu • n, u⟫ ∨ ⟪-(x • e₁ + y • e₂), u⟫ < ⟪-e₂ + mu • n, u⟫) ∨
      (⟪e₁ + ta • n, u⟫ < ⟪e₂ + mu • n, u⟫ ∨ ⟪-(x • e₁ + y • e₂), u⟫ < ⟪e₂ + mu • n, u⟫) ∧
      (⟪-e₂ + mu • n, u⟫ < ⟪e₁ + ta • n, u⟫ ∨ ⟪-e₂ + mu • n, u⟫ < ⟪-(x • e₁ + y • e₂), u⟫) := by clear * - hc; tauto
  rcases key with hc | hc
  · -- `d` is the corner
    refine EdgeQuad.hasInwardMotion_of_corner (p := x • e₁ + y • e₂) (a := -(x • e₁ + y • e₂)) (b := e₁ + ta • n)
      (c := -e₂ + mu • n) (u := u) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) ?_
      (g := (y * mu - x * ta) / (x * ta + y * mu)) ?_ hl hm hlm (fun w hw w1 w2 w3 w4 => ?_) ⟨.inl hd, by clear * - hc hc; tauto⟩
    · have : Minimality.det3 (-(x • e₁ + y • e₂) - (x • e₁ + y • e₂)) (e₁ + ta • n - (x • e₁ + y • e₂)) u
          = 2 * (x * ta + y * mu) * Minimality.det3 e₁ e₂ n := by
        rw [hu]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [this]; exact mul_ne_zero (by linarith) H.det
    · rw [hu]; match_scalars <;> field_simp <;> ring
    · simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨m₀, m₂, m₃, r, a0, a2, a3, a, e⟩ := H.hidden_v 0
        exact ⟨m₀, 0, m₂, m₃, r, a0.le, le_rfl, a2.le, a3, by linarith only [a], by rw [hu, e]; module,
          .inl a2, .inl a0, .inl a0, .inr (.inl a2)⟩
      · exact absurd rfl w1
      · exact absurd rfl w2
      · exact ⟨1, 0, 0, 0, -1, by simp, by simp, by simp, by simp, by simp, by rw [hu]; module, by norm_num⟩
      · exact absurd rfl w3
      · exact absurd rfl w4
      · obtain ⟨m₀, m₁, m₂, m₃, r, a0, a1, a2, a3, a, e⟩ := H.hidden_t' 0
        exact ⟨m₀, m₁, m₂, m₃, r, a0.le, a1, a2.le, a3, a, by rw [hu, e]; module,
          .inl a2, .inl a0, .inl a0, .inr (.inl a2)⟩
  · -- `m` is the corner
    refine EdgeQuad.hasInwardMotion_of_corner (p := e₂ + mu • n) (a := -(x • e₁ + y • e₂)) (b := e₁ + ta • n)
      (c := -e₂ + mu • n) (u := -u) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) ?_
      (g := 1 - (x * (ta - mu) + mu) / (x * ta + y * mu) - 2 * x * mu / (x * ta + y * mu)
        - (y * mu - x * ta) / (x * ta + y * mu)) ?_ hl hm hlm (fun w hw w1 w2 w3 w4 => ?_)
      (by simp only [inner_neg_right, neg_lt_neg_iff]; tauto)
    · have : Minimality.det3 (-(x • e₁ + y • e₂) - (e₂ + mu • n)) (e₁ + ta • n - (e₂ + mu • n)) (-u)
          = -(2 * (x * ta + y * mu)) * Minimality.det3 e₁ e₂ n := by
        rw [hu]
        simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [this]; exact mul_ne_zero (by linarith) H.det
    · rw [hu]; match_scalars <;> field_simp <;> ring
    · simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨m₀, m₂, m₃, r, a0, a2, a3, a, e⟩ := H.hidden_v 1
        exact ⟨m₀, 0, m₂, m₃, -r, a0.le, le_rfl, a2.le, a3, by linarith only [a], by rw [neg_smul_neg, hu, e]; module,
          .inl a2, .inl a0, .inl a0, .inr (.inl a2)⟩
      · exact ⟨1, 0, 0, 0, -1, by simp, by simp, by simp, by simp, by simp, by rw [hu]; module, by norm_num⟩
      · exact absurd rfl w2
      · exact absurd rfl w1
      · exact absurd rfl w3
      · exact absurd rfl w4
      · obtain ⟨m₀, m₁, m₂, m₃, r, a0, a1, a2, a3, a, e⟩ := H.hidden_t' 1
        exact ⟨m₀, m₁, m₂, m₃, -r, a0.le, a1, a2.le, a3, a, by rw [neg_smul_neg, hu, e]; module,
          .inl a2, .inl a0, .inl a0, .inr (.inl a2)⟩

/-- **The pattern `v, m', t`.** Let `(A, B)` be the shift of the view `N`, the normal of the plane `d m t'`. If
`d, m', t` turn strictly to the left in `N`, and `v, m', t` turn to the left or are in line, then the solid is
locally Rupert, by the view along the edge `dm`. -/
theorem isLocallyRupert_of_pattern (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1) (hdet : 0 < K * L - g * g)
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g) (hg : 0 ≤ g)
    (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hR : R = ta - P - mu)
    (hA : K * A - g * B = P) (hB : L * B - g * A = R) (hB0 : 0 ≤ B)
    (h1 : (h - mu) * B ≤ 1 + (h - ta) * A)
    (h2 : ta * A - mu * B + (ta - mu) * (A * y - B * x) < 1 + y - x) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  have h21 : ⟪e₂, e₁⟫ = -g := by rw [real_inner_comm, h12]
  have hn1 : ⟪n, e₁⟫ = 0 := by rw [real_inner_comm, h1n]
  have hn2 : ⟪n, e₂⟫ = 0 := by rw [real_inner_comm, h2n]
  have hy := H.y_ge
  have a1 := shift_fst_lt H.mu_lt H.ta_lt H.mu_pos hy H.t2 h1 h2 H.x_pos
  have a2 := shift_snd_le H.mu_lt H.ta_lt h1 a1.le
  have a3 := lt_add_abs H.mu_lt (by linarith) hB0 a1 a2 (shift_eq hP hR hA hB)
  have a4 := not_level H.mu_pos H.slope hdet hP hR hA hB H.t1 h2
  have a5 := mul_pos H.x_pos ha
  have a6 := mul_nonneg (sub_nonneg.2 hy) hb
  refine H.isLocallyRupert_of_edge rfl ?_ ?_
  · simp only [inner_sub_right, inner_add_right, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, h11, h22, h12, h21, h1n, h2n]
    linarith only [a5, a6]
  · obtain ⟨T, hT⟩ : ∃ T, T = ⟪e₁ + ta • n, (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = ⟪-(x • e₁ + y • e₂), (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = ⟪e₂ + mu • n, (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
    obtain ⟨M', hM'⟩ : ∃ M', M' = ⟪-e₂ + mu • n, (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
    rw [← hT, ← hD, ← hM, ← hM']
    simp only [inner_sub_right, inner_add_right, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, h11, h22, h12, h21, h1n, h2n, hn1, hn2, hn] at hT hD hM hM'
    have f1 : T - M' = mu * (ta - mu) - (x * K - (y - 1) * g) - ((y - 1) * L - x * g) := by
      rw [hT, hM']; ring
    have f2 : T - M = mu * (ta - mu) - (x * K - (y - 1) * g) + ((y - 1) * L - x * g) := by
      rw [hT, hM]; ring
    have f3 : D - M' = x * (x * K - (y - 1) * g) + (y - 1) * ((y - 1) * L - x * g) - mu ^ 2 := by
      rw [hD, hM']; ring
    rcases lt_or_ge T M' with c1 | c1
    · exact .inl c1
    rcases lt_or_ge D M' with c2 | c2
    · exact .inr (.inl c2)
    refine .inr (.inr ⟨.inl ?_, ?_⟩)
    · rcases abs_cases ((y - 1) * L - x * g) with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [c] at a3 <;> linarith
    · by_contra hc
      simp only [not_or, not_lt] at hc
      exact a4 (by linarith only [hT, hM', c1, hc.1]) (by linarith only [hD, hM', c2, hc.2])

end EdgeData

end MinimalityExtra.HalfTurn
