module

public import MinimalityExtra
public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Free views for two parallel faces, on the screen

Here are the inequalities for the proof of `TwoParallelFacesInLevelPositionIsLocallyRupert`, and the step from them to a solid.

Coordinates: The face `A` is at the height `0`, and `B` is at the height `h`, with `H = h ^ 2`. We look along `(-t, s, h)`, so that the point `(X, Y, h)` of `B`
is seen at `(X + t, Y - s)`. The face `A` has the single ends `(0, p)` and `(0, -q)` in the direction `Y`. The lower end of `B` is an edge at `Y = -e` that contains points
with `X > 0`, and `s = q - e > 0`. So this edge is seen on the line `Y = -q` through the lower end of `A`. The number `t` is large.

A line on the screen has a normal `(a, b)`. In the lemmas, `(X, Y)` is a vertex on a side line of the shadow with this outer normal, and we show that it moves inward.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow

namespace Minimality.LevelRows

theorem ev {u : ℝ} (v : ℝ) (hu : 0 < u) : ∀ᶠ t : ℝ in atTop, v < u * t :=
  (tendsto_id.const_mul_atTop hu).eventually_gt_atTop v

/-! ### One end of `B` is a single vertex -/

theorem steepA {P η σ s p q c₂ μ X Y : ℝ} (hY1 : -q ≤ Y) (hY2 : Y ≤ p) (h1 : Y = p → X = 0) (h2 : Y = -q → X = 0)
    (hμ : -(μ * q) ≤ X + μ * Y) (hP : μ < P) (hP0 : 0 < P) (hη : 0 < η) (s1 : 0 < σ + s * q) (s2 : σ < s * p) :
    ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a * (c₂ + t) - b * q ≤ a * X + b * Y → -(b * q) ≤ a * X + b * Y → b * p ≤ a * X + b * Y →
      a * (-(P * X * t) + η) + b * (X * t + (σ + s * P * X - s * Y)) < 0 := by
  set C := σ + s * P * X - s * Y with hC
  have e1 : ∀ᶠ t : ℝ in atTop, Y < p → X * (Y + q) - (p - Y) * (c₂ - X) < (p - Y) * t := by
    by_cases h : Y < p
    · exact (ev _ (sub_pos.2 h)).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  have e2 : ∀ᶠ t : ℝ in atTop, X < 0 → C < -X * t ∧ μ * |C| < (P - μ) * -X * t := by
    by_cases h : X < 0
    · filter_upwards [ev C (neg_pos.2 h), ev (μ * |C|) (mul_pos (sub_pos.2 hP) (neg_pos.2 h))] with t a b _ using ⟨a, b⟩
    · exact Eventually.of_forall fun t h' => absurd h' h
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (X - c₂), eventually_gt_atTop (-c₂), e1, e2,
    ev (η * (p + q) - (s * p - σ) * c₂) (sub_pos.2 s2)] with t t0 t1 t2 e1 e2 e3 a b hab g0 g1 g2
  have yq : 0 ≤ Y + q := by linarith
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hη' := mul_neg_of_neg_of_pos ha hη
    rcases lt_trichotomy X 0 with hX | hX | hX
    · obtain ⟨c1, c2⟩ := e2 hX
      have hlt : 0 < Y + q := lt_of_le_of_ne yq fun h => hX.ne (h2 (by linarith))
      have k1 : a * (-(P * X * t)) < 0 := by
        have := mul_pos (mul_pos_of_neg_of_neg ha hX) (mul_pos hP0 t0)
        linarith
      rcases le_or_gt 0 b with hb | hb
      · have := mul_nonneg hb (sub_nonneg.2 c1.le)
        linarith
      · have hμ0 : 0 < μ := by
          by_contra! h
          have := mul_nonneg (neg_nonneg.2 h) yq
          linarith
        -- `-b ≤ -a μ`
        have k2 : -b ≤ -a * μ := by
          have m1 := mul_le_mul_of_nonneg_left (show -X ≤ μ * (Y + q) by linarith) (neg_nonneg.2 ha.le)
          have m2 : -b * (Y + q) ≤ -a * μ * (Y + q) := by linarith
          exact le_of_mul_le_mul_right m2 hlt
        have m3 := mul_le_mul_of_nonneg_right k2 (mul_pos (neg_pos.2 hX) t0).le
        have m4 := mul_le_mul_of_nonneg_right k2 (abs_nonneg C)
        have m5 := mul_le_mul_of_nonneg_left (neg_abs_le C) (neg_nonneg.2 hb.le)
        have m6 := mul_lt_mul_of_pos_left c2 (neg_pos.2 ha)
        linarith
    · rw [hX] at g1 g2 ⊢
      have k : b * (σ - s * Y) ≤ 0 := by
        rcases lt_trichotomy b 0 with hb | hb | hb
        · have : Y = -q := le_antisymm (by
            by_contra! h
            have := mul_pos_of_neg_of_neg hb (sub_neg.2 h)
            linarith) hY1
          rw [this]
          have := mul_pos (neg_pos.2 hb) s1
          linarith
        · rw [hb, zero_mul]
        · have : Y = p := le_antisymm hY2 (by
            by_contra! h
            have := mul_pos hb (sub_pos.2 h)
            linarith)
          rw [this]
          have := mul_pos hb (sub_pos.2 s2)
          linarith
      rw [hC, hX]
      linarith
    · exfalso
      have aX := mul_neg_of_neg_of_pos ha hX
      have b0 : b < 0 := by
        by_contra! h
        have := mul_nonneg h (sub_nonneg.2 hY2)
        linarith
      have := mul_nonneg (neg_nonneg.2 b0.le) yq
      linarith
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    rcases lt_or_gt_of_ne hb with hb | hb
    · have : Y = -q := le_antisymm (by
        by_contra! h
        have := mul_pos_of_neg_of_neg hb (sub_neg.2 h)
        linarith) hY1
      rw [hC, h2 this, this]
      have := mul_pos (neg_pos.2 hb) s1
      linarith
    · have : Y = p := le_antisymm hY2 (by
        by_contra! h
        have := mul_pos hb (sub_pos.2 h)
        linarith)
      rw [hC, h1 this, this]
      have := mul_pos hb (sub_pos.2 s2)
      linarith
  · have k1 : a * (t + c₂ - X) ≤ b * (Y + q) := by linarith
    have k2 : 0 < a * (t + c₂ - X) := mul_pos ha (by linarith)
    have hb : 0 < b := by
      by_contra! h
      have := mul_nonneg (neg_nonneg.2 h) yq
      linarith
    have hYp : Y = p := by
      refine le_antisymm hY2 ?_
      by_contra! h
      have l1 := mul_pos hb (sub_pos.2 h)
      have hX : 0 < X := by
        by_contra! h'
        have := mul_nonneg ha.le (neg_nonneg.2 h')
        linarith
      have l2 := mul_le_mul_of_nonneg_right k1 hX.le
      have l3 := mul_le_mul_of_nonneg_right (show b * (p - Y) ≤ a * X by linarith) (show 0 ≤ t + c₂ - X by linarith)
      have l4 := mul_pos hb (sub_pos.2 (e1 h))
      linarith
    have hX := h1 hYp
    rw [hC, hX, hYp]
    rw [hX, hYp] at k1
    have l1 := mul_le_mul_of_nonneg_right k1 hη.le
    have l2 := mul_pos hb (sub_pos.2 e3)
    have l3 : (t + c₂) * (a * η + b * (σ - s * p)) < 0 := by linarith
    have l4 := neg_of_mul_neg_right l3 (show 0 ≤ t + c₂ by linarith)
    linarith

theorem steepB {P η σ s p q e r c₂ ν x' y' H X Y : ℝ} (hq : q = e + s) (hc : 0 < c₂) (hr : r < p + s) (hY1 : -e ≤ Y) (hY2 : Y ≤ r) (h1 : Y = -e → 0 < X)
    (hν : X + ν * Y ≤ ν * r) (hν0 : 0 < ν) (hP : ν < P) (hx' : 0 < x') (h' : x' + ν * y' = ν * r) (hH : 0 ≤ H) (hη : 0 < η)
    (hs : H * P + η < ν * (H + s * r - σ)) :
    ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → -(b * q) ≤ a * (X + t) + b * (Y - s) → b * p ≤ a * (X + t) + b * (Y - s) →
      a * (c₂ + t) + b * (-e - s) ≤ a * (X + t) + b * (Y - s) → a * t + b * (r - s) ≤ a * (X + t) + b * (Y - s) →
      a * (x' + t) + b * (y' - s) ≤ a * (X + t) + b * (Y - s) →
      a * (-(P * X * t) + (η + H * P)) + b * (X * t + (σ + s * P * X - s * Y - H)) < 0 := by
  subst hq
  set C := σ + s * P * X - s * Y - H with hC
  have hP0 : 0 < P := hν0.trans hP
  have e2 : ∀ᶠ t : ℝ in atTop, 0 < X → -C < X * t ∧ η + H * P < P * X * t ∧ η + H * P + ν * |C| < (P - ν) * X * t := by
    by_cases h : 0 < X
    · filter_upwards [ev (-C) h, ev (η + H * P) (mul_pos hP0 h), ev (η + H * P + ν * |C|) (mul_pos (sub_pos.2 hP) h)] with t a b c _ using ⟨a, b, c⟩
    · exact Eventually.of_forall fun t h' => absurd h' h
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-X), e2] with t t0 t1 e2 a b hab g1 g2 g3 g4 g5
  have ye : 0 ≤ Y + e := by linarith
  have tX : 0 < X + t := by linarith
  have ps : 0 < p + s - Y := by linarith
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exfalso
    have l1 := mul_pos (neg_pos.2 ha) tX
    have b0 : b < 0 := by
      by_contra! h
      have := mul_nonneg h ps.le
      linarith
    have := mul_nonneg (neg_nonneg.2 b0.le) ye
    linarith
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    rcases lt_or_gt_of_ne hb with hb | hb
    · have : Y = -e := le_antisymm (by
        by_contra! h
        have := mul_pos_of_neg_of_neg hb (sub_neg.2 h)
        linarith) hY1
      have := mul_pos (neg_pos.2 hb) (sub_pos.2 (e2 (h1 this)).1)
      linarith
    · exfalso
      have := mul_pos hb ps
      linarith
  · rcases lt_trichotomy X 0 with hX | hX | hX
    · exfalso
      have l1 := mul_neg_of_pos_of_neg ha hX
      have b0 : b < 0 := by
        by_contra! h
        have := mul_nonneg h (sub_nonneg.2 hY2)
        linarith
      have := mul_nonneg (neg_nonneg.2 b0.le) ye
      have := mul_pos ha hc
      linarith
    · have hb : 0 < b := by
        by_contra! h
        have := mul_nonneg (neg_nonneg.2 h) ye
        have := mul_pos ha hc
        rw [hX] at g3
        linarith
      have hYr : Y = r := by
        refine le_antisymm hY2 ?_
        by_contra! h
        have := mul_pos hb (sub_pos.2 h)
        rw [hX] at g4
        linarith
      rw [hX, hYr] at g5
      have hy : 0 < r - y' := by
        by_contra! h
        have := mul_nonneg hν0.le (neg_nonneg.2 h)
        linarith
      have l1 : a * ν ≤ b := by
        have m1 : a * x' = a * (ν * (r - y')) := by rw [show ν * (r - y') = x' by linarith]
        have m2 : a * ν * (r - y') ≤ b * (r - y') := by linarith
        exact le_of_mul_le_mul_right m2 hy
      have l2 : 0 < H + s * r - σ := by
        by_contra! h
        have := mul_nonneg hν0.le (neg_nonneg.2 h)
        have := mul_nonneg hH hP0.le
        linarith
      have l3 := mul_le_mul_of_nonneg_right l1 l2.le
      have l4 := mul_lt_mul_of_pos_left hs ha
      rw [hC, hX, hYr]
      linarith
    · obtain ⟨c1, c2, c3⟩ := e2 hX
      have l0 := mul_pos ha (sub_pos.2 c2)
      rcases le_or_gt b 0 with hb | hb
      · have := mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 c1.le)
        linarith
      · have hy : 0 < r - Y := by
          by_contra! h
          have := mul_nonneg hν0.le (neg_nonneg.2 h)
          linarith
        have l1 : b ≤ a * ν := by
          have m1 := mul_le_mul_of_nonneg_left (show X ≤ ν * (r - Y) by linarith) ha.le
          have m2 : b * (r - Y) ≤ a * ν * (r - Y) := by linarith
          exact le_of_mul_le_mul_right m2 hy
        have l2 := mul_le_mul_of_nonneg_right l1 (mul_pos hX t0).le
        have l3 := mul_le_mul_of_nonneg_right l1 (abs_nonneg C)
        have l4 := mul_le_mul_of_nonneg_left (le_abs_self C) hb.le
        have l5 := mul_lt_mul_of_pos_left c3 ha
        linarith

/-! ### Both ends of `B` have points with `X > 0` -/

theorem edgeA {γ η σ s p q r c₂ x₄ X Y : ℝ} (hY1 : -q ≤ Y) (hY2 : Y ≤ p) (h1 : Y = p → X = 0) (h2 : Y = -q → X = 0)
    (hγ : 0 < γ + s) (hκ : 0 < p - r + s) (hx₄ : 0 < x₄) (hη : 0 < η) (s1 : 0 < σ + s * γ * q) (s2 : (p - r + s) * η + σ < s * γ * p) :
    ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a * (c₂ + t) - b * q ≤ a * X + b * Y → a * (x₄ + t) + b * (r - s) ≤ a * X + b * Y →
      -(b * q) ≤ a * X + b * Y → b * p ≤ a * X + b * Y →
      a * (-(X * t ^ 2) + η * t) + b * ((γ + s) * X * t + (σ - s * γ * Y)) < 0 := by
  set C := σ - s * γ * Y with hC
  have s2' : σ < s * γ * p := by linarith [mul_pos hκ hη]
  have e1 : ∀ᶠ t : ℝ in atTop, Y < p → X * (Y + q) - (p - Y) * (c₂ - X) < (p - Y) * t := by
    by_cases h : Y < p
    · exact (ev _ (sub_pos.2 h)).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  have e2 : ∀ᶠ t : ℝ in atTop, X < 0 → C < (γ + s) * -X * t ∧ (γ + s) * -X + |C| < (Y + q) * t := by
    by_cases h : X < 0
    · have hlt : 0 < Y + q := lt_of_le_of_ne (by linarith) fun h' => h.ne (h2 (by linarith))
      filter_upwards [ev C (mul_pos hγ (neg_pos.2 h)), ev ((γ + s) * -X + |C|) hlt] with t a b _ using ⟨a, b⟩
    · exact Eventually.of_forall fun t h' => absurd h' h
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (X - c₂), e1, e2] with t t1' t1 e1 e2 a b hab g0 g3 g1 g2
  have t0 : 0 < t := by linarith
  have yq : 0 ≤ Y + q := by linarith
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hη' := mul_neg_of_neg_of_pos ha (mul_pos hη t0)
    rcases lt_trichotomy X 0 with hX | hX | hX
    · obtain ⟨c1, c2⟩ := e2 hX
      have hlt : 0 < Y + q := lt_of_le_of_ne yq fun h => hX.ne (h2 (by linarith))
      have k0 := mul_pos_of_neg_of_neg ha hX
      rcases le_or_gt 0 b with hb | hb
      · have := mul_nonneg hb (sub_nonneg.2 c1.le)
        have := mul_pos k0 (pow_pos t0 2)
        linarith
      · have k2 : -b * (Y + q) ≤ a * X := by linarith
        have m1 := mul_lt_mul_of_pos_right c2 t0
        have m2 := mul_le_mul_of_nonneg_left t1' (abs_nonneg C)
        have m3 : -b * ((γ + s) * -X * t + |C|) ≤ -b * ((Y + q) * t ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.2 hb.le)
          linarith
        have m4 := mul_le_mul_of_nonneg_right k2 (pow_pos t0 2).le
        have m5 := mul_le_mul_of_nonneg_left (neg_abs_le C) (neg_nonneg.2 hb.le)
        linarith
    · rw [hX] at g1 g2 ⊢
      have k : b * (σ - s * γ * Y) ≤ 0 := by
        rcases lt_trichotomy b 0 with hb | hb | hb
        · have : Y = -q := le_antisymm (by
            by_contra! h
            have := mul_pos_of_neg_of_neg hb (sub_neg.2 h)
            linarith) hY1
          rw [this]
          have := mul_pos (neg_pos.2 hb) s1
          linarith
        · rw [hb, zero_mul]
        · have : Y = p := le_antisymm hY2 (by
            by_contra! h
            have := mul_pos hb (sub_pos.2 h)
            linarith)
          rw [this]
          have := mul_pos hb (sub_pos.2 s2')
          linarith
      linarith
    · exfalso
      have aX := mul_neg_of_neg_of_pos ha hX
      have b0 : b < 0 := by
        by_contra! h
        have := mul_nonneg h (sub_nonneg.2 hY2)
        linarith
      have := mul_nonneg (neg_nonneg.2 b0.le) yq
      linarith
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    rcases lt_or_gt_of_ne hb with hb | hb
    · have : Y = -q := le_antisymm (by
        by_contra! h
        have := mul_pos_of_neg_of_neg hb (sub_neg.2 h)
        linarith) hY1
      rw [hC, h2 this, this]
      have := mul_pos (neg_pos.2 hb) s1
      linarith
    · have : Y = p := le_antisymm hY2 (by
        by_contra! h
        have := mul_pos hb (sub_pos.2 h)
        linarith)
      rw [hC, h1 this, this]
      have := mul_pos hb (sub_pos.2 s2')
      linarith
  · have k1 : a * (t + c₂ - X) ≤ b * (Y + q) := by linarith
    have k2 : 0 < a * (t + c₂ - X) := mul_pos ha (by linarith)
    have hb : 0 < b := by
      by_contra! h
      have := mul_nonneg (neg_nonneg.2 h) yq
      linarith
    have hYp : Y = p := by
      refine le_antisymm hY2 ?_
      by_contra! h
      have l1 := mul_pos hb (sub_pos.2 h)
      have hX : 0 < X := by
        by_contra! h'
        have := mul_nonneg ha.le (neg_nonneg.2 h')
        linarith
      have l2 := mul_le_mul_of_nonneg_right k1 hX.le
      have l3 := mul_le_mul_of_nonneg_right (show b * (p - Y) ≤ a * X by linarith) (show 0 ≤ t + c₂ - X by linarith)
      have l4 := mul_pos hb (sub_pos.2 (e1 h))
      linarith
    have hX := h1 hYp
    rw [hC, hX, hYp]
    rw [hX, hYp] at g3
    have l0 := mul_pos ha hx₄
    have l1 := mul_le_mul_of_nonneg_right (show a * t ≤ b * (p - r + s) by linarith) hη.le
    have l2 := mul_pos hb (sub_pos.2 s2)
    linarith

theorem edgeB {γ η σ s p q e r c₂ x₄ H X Y : ℝ} (hq : q = e + s) (hc : 0 < c₂) (hx₄ : 0 < x₄) (hY1 : -e ≤ Y) (hY2 : Y ≤ r) (h1 : Y = -e → 0 < X)
    (hγ : 0 < γ + s) (hγ' : γ < p - r) :
    ∀ᶠ t : ℝ in atTop, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → -(b * q) ≤ a * (X + t) + b * (Y - s) → b * p ≤ a * (X + t) + b * (Y - s) →
      a * (c₂ + t) + b * (-e - s) ≤ a * (X + t) + b * (Y - s) → a * (x₄ + t) + b * (r - s) ≤ a * (X + t) + b * (Y - s) →
      a * (-(X * t ^ 2) + (η + H) * t) + b * ((γ + s) * X * t + (σ - s * γ * Y - H * γ)) < 0 := by
  subst hq
  set C := σ - s * γ * Y - H * γ with hC
  have ps : 0 < p + s - Y := by linarith
  set Q := p + s - Y with hQ
  have e2 : ∀ᶠ t : ℝ in atTop, 0 < X → -C < (γ + s) * X * t ∧ η + H < X * t ∧
      Q * (η + H) + (γ + s) * X * X + (1 + X) * |C| < X * (Q - (γ + s)) * t := by
    by_cases h : 0 < X
    · filter_upwards [ev (-C) (mul_pos hγ h), ev (η + H) h, ev (Q * (η + H) + (γ + s) * X * X + (1 + X) * |C|) (mul_pos h (show 0 < Q - (γ + s) by linarith))]
        with t a b c _ using ⟨a, b, c⟩
    · exact Eventually.of_forall fun t h' => absurd h' h
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (-X), e2] with t t1' t1 e2 a b hab g1 g2 g3 g4
  have t0 : 0 < t := by linarith
  have ye : 0 ≤ Y + e := by linarith
  have tX : 0 < X + t := by linarith
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exfalso
    have l1 := mul_pos (neg_pos.2 ha) tX
    have b0 : b < 0 := by
      by_contra! h
      have := mul_nonneg h ps.le
      linarith
    have := mul_nonneg (neg_nonneg.2 b0.le) ye
    linarith
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    rcases lt_or_gt_of_ne hb with hb | hb
    · have : Y = -e := le_antisymm (by
        by_contra! h
        have := mul_pos_of_neg_of_neg hb (sub_neg.2 h)
        linarith) hY1
      have := mul_pos (neg_pos.2 hb) (sub_pos.2 (e2 (h1 this)).1)
      linarith
    · exfalso
      have := mul_pos hb ps
      linarith
  · rcases le_or_gt X 0 with hX | hX
    · exfalso
      have l1 := mul_pos ha (show 0 < x₄ - X by linarith)
      have b0 : b < 0 := by
        by_contra! h
        have := mul_nonneg h (sub_nonneg.2 hY2)
        linarith
      have := mul_nonneg (neg_nonneg.2 b0.le) ye
      have := mul_pos ha (show 0 < c₂ - X by linarith)
      linarith
    · obtain ⟨c1, c2, c3⟩ := e2 hX
      have l0 := mul_pos (mul_pos ha t0) (sub_pos.2 c2)
      rcases le_or_gt b 0 with hb | hb
      · have := mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 c1.le)
        linarith
      · have l1 : b * Q ≤ a * (X + t) := by linarith
        -- multiply by `Q`
        have pos : 0 < (γ + s) * X * t + C := by linarith
        have m1 := mul_le_mul_of_nonneg_right l1 pos.le
        have m2 := mul_lt_mul_of_pos_right c3 t0
        have m3 : (X + t) * C ≤ (1 + X) * |C| * t := by
          have n1 := mul_le_mul_of_nonneg_left (le_abs_self C) tX.le
          have n2 := mul_nonneg (mul_nonneg hX.le (abs_nonneg C)) (sub_nonneg.2 t1')
          linarith
        have m4 : -(X * t ^ 2) * Q + (η + H) * t * Q + (X + t) * ((γ + s) * X * t + C) < 0 := by linarith
        have m5 := mul_neg_of_pos_of_neg ha m4
        have m6 : Q * (a * (-(X * t ^ 2) + (η + H) * t) + b * ((γ + s) * X * t + C)) < 0 := by linarith
        exact neg_of_mul_neg_right m6 ps.le

/-! ### From the screen to the solid -/

/-- As `hasInwardMotion_of_subset`, in terms of the outer normals: It is enough to test the motion at the points of `W`. -/
theorem hasInwardMotion_of_subset {V W : Finset ℝ³} {d ω τ p q r : ℝ³} (hWV : W ⊆ V) (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V)
    (hD : det3 (q - p) (r - p) d ≠ 0) (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • d ∈ convexHull ℝ (W : Set ℝ³))
    (h : ∀ x ∈ W, ∀ n : ℝ³, n ≠ 0 → ⟪n, d⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) → ⟪n, cross ω x + τ⟫ < 0) : HasInwardMotion V := by
  classical
  choose! s hs using hsh
  set t := cross ω d with ht
  have hc0 : ContinuousAt (fun ε : ℝ => det3 (q - p) (r - p) (d + ε • t)) 0 := by
    have : Continuous fun ε : ℝ => det3 (q - p) (r - p) (d + ε • t) := by unfold det3; fun_prop
    exact this.continuousAt
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), det3 (q - p) (r - p) (d + ε • t) ≠ 0 :=
    hc0.eventually_ne (by simpa using hD)
  have ev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ n ∈ Metric.sphere (0 : ℝ³) 1,
      ¬ (⟪n, d + ε • t⟫ = 0 ∧ (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) ∧ 0 ≤ s x * ⟪n, t⟫ ∧ 0 ≤ ⟪n, cross ω x + τ⟫) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    refine (isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
      (P := fun ε n => ¬ (⟪n, d + ε • t⟫ = 0 ∧ (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) ∧ 0 ≤ s x * ⟪n, t⟫ ∧ 0 ≤ ⟪n, cross ω x + τ⟫))
      fun n hn => ?_
    have hcl : IsClosed {z : ℝ × ℝ³ | ⟪z.2, d + z.1 • t⟫ = 0 ∧ (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) ∧
        0 ≤ s x * ⟪z.2, t⟫ ∧ 0 ≤ ⟪z.2, cross ω x + τ⟫} := by
      have c1 : IsClosed {z : ℝ × ℝ³ | ⟪z.2, d + z.1 • t⟫ = 0} := isClosed_eq (by fun_prop) (by fun_prop)
      have c2 : IsClosed {z : ℝ × ℝ³ | ∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} := by
        have : {z : ℝ × ℝ³ | ∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} = ⋂ y ∈ V, {z : ℝ × ℝ³ | ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} := by
          ext z; simp
        rw [this]
        exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)
      have c3 : IsClosed {z : ℝ × ℝ³ | 0 ≤ s x * ⟪z.2, t⟫} := isClosed_le (by fun_prop) (by fun_prop)
      have c4 : IsClosed {z : ℝ × ℝ³ | 0 ≤ ⟪z.2, cross ω x + τ⟫} := isClosed_le (by fun_prop) (by fun_prop)
      exact c1.inter (c2.inter (c3.inter c4))
    refine hcl.isOpen_compl.mem_nhds fun hbad => ?_
    obtain ⟨b1, b2, b3, b4⟩ := hbad
    simp only [zero_smul, add_zero] at b1 b2 b3 b4
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have em : ⟪n, x + s x • d⟫ = ⟪n, x⟫ := by rw [inner_add_right, real_inner_smul_right, b1]; ring
    have h1 := (FreeCorners.neg_of_mem_convexHull (ω := ω) (τ := τ) (fun y hy => b2 y (hWV hy)) (fun y hy e =>
      h y hy n hn0 b1 fun z hz => (b2 z hz).trans e.ge) (hs x hx)).2 em
    have h2 : cross ω (x + s x • d) = cross ω x + s x • t := by
      have := FreeCorners.cross_combo ω x d 1 (s x)
      rwa [one_smul, one_smul] at this
    rw [h2] at h1
    simp only [inner_add_right, real_inner_smul_right] at h1 b4
    linarith
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((ev1.and ev2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ))).exists
  have hε : 0 < ε := hε
  refine hasInwardMotion_of_normals (w := d + ε • t) (ω := ω) (τ := τ) ?_ hp hq hr h1 fun x hx n hn hnw hmax => ?_
  · intro h0; rw [h0] at h1; exact h1 (by simp [det3])
  · by_contra hc
    refine h2 x hx n (by simpa using hn) ⟨hnw, hmax, ?_, not_lt.1 hc⟩
    have h3 : ⟪n, x + s x • d⟫ ≤ ⟪n, x⟫ :=
      convexHull_min (t := {y : ℝ³ | ⟪n, y⟫ ≤ ⟪n, x⟫}) (fun y hy => hmax y (hWV hy))
        (convex_halfSpace_le (innerₛₗ ℝ n).isLinear _) (hs x hx)
    rw [inner_add_right, real_inner_smul_right] at h3 hnw
    have e : ⟪n, d⟫ = -(ε * ⟪n, t⟫) := by linarith
    rw [e] at h3
    have h4 : 0 ≤ ε * (s x * ⟪n, t⟫) := by linarith
    exact nonneg_of_mul_nonneg_right h4 hε

/-- Three perpendicular unit vectors with the usual orientation. -/
structure Frame (i j k : ℝ³) : Prop where
  ii : ⟪i, i⟫ = 1
  jj : ⟪j, j⟫ = 1
  kk : ⟪k, k⟫ = 1
  ij : ⟪i, j⟫ = 0
  ik : ⟪i, k⟫ = 0
  jk : ⟪j, k⟫ = 0
  c1 : cross i j = k
  c2 : cross j k = i
  c3 : cross k i = j

theorem Frame.expand {i j k : ℝ³} (f : Frame i j k) (x : ℝ³) : x = ⟪i, x⟫ • i + ⟪j, x⟫ • j + ⟪k, x⟫ • k := by
  have on : Orthonormal ℝ ![i, j, k] := by
    rw [orthonormal_iff_ite]
    intro a b
    have h1 := real_inner_comm i j
    have h2 := real_inner_comm i k
    have h3 := real_inner_comm j k
    rw [f.ij] at h1
    rw [f.ik] at h2
    rw [f.jk] at h3
    have n : ∀ v : ℝ³, ⟪v, v⟫ = 1 → ‖v‖ = 1 := fun v hv => by
      rw [real_inner_self_eq_norm_sq] at hv
      nlinarith only [hv, norm_nonneg v]
    fin_cases a <;> fin_cases b <;> simp [n _ f.ii, n _ f.jj, n _ f.kk, f.ij, f.ik, f.jk, h1, h2, h3]
  let b := (basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis (by simpa using on)
  have hb : ∀ a, b a = ![i, j, k] a := fun a => by simp [b]
  have h := b.sum_repr x
  simp only [b.repr_apply_apply, Fin.sum_univ_three, hb] at h
  exact h.symm

theorem cross_coords (i j k : ℝ³) (p q c X Y Z : ℝ) : cross (p • i + q • j + c • k) (X • i + Y • j + Z • k) =
    (p * Y - q * X) • cross i j + (q * Z - c * Y) • cross j k + (c * X - p * Z) • cross k i := by
  ext a; fin_cases a <;> simp [cross] <;> ring

theorem cross_sub_point (ω x o : ℝ³) : cross ω (x - o) = cross ω x - cross ω o := by
  ext a; fin_cases a <;> simp [cross] <;> ring

/-- The velocity of a point `(X, Y, Z)` in the direction of a normal `n` of the view `(-t, s, h)`. -/
theorem Frame.velocity {i j k n : ℝ³} (f : Frame i j k) {t s h : ℝ} (hn : ⟪n, (-t) • i + s • j + h • k⟫ = 0) (c α β T₁ T₂ X Y Z : ℝ) :
    ⟪n, cross ((h * β) • i + (-(h * α)) • j + c • k) (X • i + Y • j + Z • k) + (T₁ • i + T₂ • j)⟫ =
      ⟪n, i⟫ * (-(c * Y) + T₁ + t * (α * X + β * Y) - h * Z * α) + ⟪n, j⟫ * (c * X + T₂ - s * (α * X + β * Y) - h * Z * β) := by
  rw [cross_coords, f.c1, f.c2, f.c3]
  simp only [inner_add_right, real_inner_smul_right] at hn ⊢
  linear_combination (α * X + β * Y) * hn

/-- Two parallel faces and a motion that is inward on the screen. The vertices of `B` that are not in `W` are over the side from `a₂` to `b₂`. -/
theorem of_rows {A B W : Finset ℝ³} {i j k a₁ a₂ b₂ : ℝ³} (f : Frame i j k) {X₀ g h t s c α β T₁ T₂ : ℝ} (hh : h ≠ 0)
    (hA : ∀ x ∈ A, ⟪k, x⟫ = g) (hB : ∀ x ∈ B, ⟪k, x⟫ = g + h) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (x₁ : ⟪i, a₁⟫ = X₀) (x₂ : ⟪i, a₂⟫ = X₀)
    (ha : ⟪j, a₂⟫ < ⟪j, a₁⟫) (hWB : W ⊆ B) (hb₂ : b₂ ∈ W) (hb : 0 < ⟪i, b₂⟫ - X₀ + t) (hs : ⟪j, b₂⟫ - s = ⟪j, a₂⟫)
    (hdrop : ∀ x ∈ B, x ∉ W → ⟪j, x⟫ = ⟪j, b₂⟫ ∧ 0 ≤ ⟪i, x⟫ - X₀ + t ∧ ⟪i, x⟫ ≤ ⟪i, b₂⟫)
    (rA : ∀ x ∈ A, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → (∀ y ∈ A, a * (⟪i, y⟫ - X₀) + b * ⟪j, y⟫ ≤ a * (⟪i, x⟫ - X₀) + b * ⟪j, x⟫) →
      (∀ y ∈ B, a * (⟪i, y⟫ - X₀ + t) + b * (⟪j, y⟫ - s) ≤ a * (⟪i, x⟫ - X₀) + b * ⟪j, x⟫) →
      a * (-(c * ⟪j, x⟫) + T₁ + t * (α * (⟪i, x⟫ - X₀) + β * ⟪j, x⟫)) + b * (c * (⟪i, x⟫ - X₀) + T₂ - s * (α * (⟪i, x⟫ - X₀) + β * ⟪j, x⟫)) < 0)
    (rB : ∀ x ∈ W, ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → (∀ y ∈ A, a * (⟪i, y⟫ - X₀) + b * ⟪j, y⟫ ≤ a * (⟪i, x⟫ - X₀ + t) + b * (⟪j, x⟫ - s)) →
      (∀ y ∈ B, a * (⟪i, y⟫ - X₀ + t) + b * (⟪j, y⟫ - s) ≤ a * (⟪i, x⟫ - X₀ + t) + b * (⟪j, x⟫ - s)) →
      a * (-(c * ⟪j, x⟫) + T₁ + t * (α * (⟪i, x⟫ - X₀) + β * ⟪j, x⟫) - h ^ 2 * α) +
        b * (c * (⟪i, x⟫ - X₀) + T₂ - s * (α * (⟪i, x⟫ - X₀) + β * ⟪j, x⟫) - h ^ 2 * β) < 0) : IsLocallyRupert (A ∪ B) := by
  classical
  set u : ℝ³ := (-t) • i + s • j + h • k with hu
  set ω : ℝ³ := (h * β) • i + (-(h * α)) • j + c • k with hω
  set o : ℝ³ := X₀ • i + g • k with ho
  have hx : ∀ x : ℝ³, x - o = (⟪i, x⟫ - X₀) • i + ⟪j, x⟫ • j + (⟪k, x⟫ - g) • k := fun x => by
    conv_lhs => rw [f.expand x, ho]
    module
  have val : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, k⟫ * h = t * ⟪n, i⟫ - s * ⟪n, j⟫ := fun n hn => by
    simp only [hu, inner_add_right, real_inner_smul_right] at hn; linarith
  have iA : ∀ n x : ℝ³, x ∈ A → ⟪n, x⟫ = ⟪n, i⟫ * (⟪i, x⟫ - X₀) + ⟪n, j⟫ * ⟪j, x⟫ + ⟪n, o⟫ := fun n x hxA => by
    have := congrArg (fun z => ⟪n, z⟫) (hx x)
    simp only [inner_sub_right n x o, inner_add_right, real_inner_smul_right, hA x hxA] at this
    linarith
  have iB : ∀ n x : ℝ³, ⟪n, u⟫ = 0 → x ∈ B → ⟪n, x⟫ = ⟪n, i⟫ * (⟪i, x⟫ - X₀ + t) + ⟪n, j⟫ * (⟪j, x⟫ - s) + ⟪n, o⟫ := fun n x hn hxB => by
    have := congrArg (fun z => ⟪n, z⟫) (hx x)
    simp only [inner_sub_right n x o, inner_add_right, real_inner_smul_right, hB x hxB] at this
    linarith [val n hn]
  have ne : ∀ n : ℝ³, n ≠ 0 → ⟪n, u⟫ = 0 → ⟪n, i⟫ ≠ 0 ∨ ⟪n, j⟫ ≠ 0 := fun n hn0 hn => by
    by_contra! hc
    have h1 := val n hn
    rw [hc.1, hc.2] at h1
    have h2 := (mul_eq_zero.1 (h1.trans (by ring))).resolve_right hh
    apply hn0
    rw [f.expand n, real_inner_comm n i, real_inner_comm n j, real_inner_comm n k, hc.1, hc.2, h2]
    simp
  have vel : ∀ x n : ℝ³, ⟪n, cross ω x + ((T₁ • i + T₂ • j) - cross ω o)⟫ = ⟪n, cross ω (x - o) + (T₁ • i + T₂ • j)⟫ := fun x n => by
    rw [cross_sub_point]; congr 1; abel
  have mem : ∀ x ∈ A ∪ W, x ∈ convexHull ℝ ((A ∪ W : Finset ℝ³) : Set ℝ³) := fun x hx => subset_convexHull ℝ _ hx
  refine (hasInwardMotion_of_subset (V := A ∪ B) (W := A ∪ W) (d := u) (ω := ω) (τ := (T₁ • i + T₂ • j) - cross ω o) (p := a₂) (q := a₁) (r := b₂)
    (union_subset_union_right hWB) (mem_union_left _ ha₂) (mem_union_left _ ha₁) (mem_union_right _ (hWB hb₂)) ?_ ?_ ?_).isLocallyRupert
  · have e1 : a₁ - a₂ = (⟪j, a₁⟫ - ⟪j, a₂⟫) • j := by
      have : a₁ - a₂ = (a₁ - o) - (a₂ - o) := by abel
      rw [this, hx, hx, x₁, x₂, hA _ ha₁, hA _ ha₂]; module
    have e2 : b₂ - a₂ = (⟪i, b₂⟫ - X₀) • i + s • j + h • k := by
      have : b₂ - a₂ = (b₂ - o) - (a₂ - o) := by abel
      rw [this, hx, hx, x₂, hA _ ha₂, hB _ (hWB hb₂), ← hs]; module
    have e3 : det3 (a₁ - a₂) (b₂ - a₂) u = -((⟪j, a₁⟫ - ⟪j, a₂⟫) * h * (⟪i, b₂⟫ - X₀ + t)) := by
      have e4 : cross (a₁ - a₂) (b₂ - a₂) = ((⟪j, a₁⟫ - ⟪j, a₂⟫) * h) • i - ((⟪j, a₁⟫ - ⟪j, a₂⟫) * (⟪i, b₂⟫ - X₀)) • k := by
        have := cross_coords i j k 0 (⟪j, a₁⟫ - ⟪j, a₂⟫) 0 (⟪i, b₂⟫ - X₀) s h
        rw [zero_smul, zero_smul, zero_add, add_zero, f.c1, f.c2, f.c3] at this
        rw [e1, e2, this]; module
      rw [det3, e4, hu]
      simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, f.ii, f.kk, f.ij, f.ik, real_inner_comm i k, real_inner_comm j k, f.jk]
      ring
    rw [e3]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (sub_pos.2 ha).ne' hh) hb.ne')
  · intro v hv
    by_cases hvW : v ∈ A ∪ W
    · exact ⟨0, by rw [zero_smul, add_zero]; exact mem v hvW⟩
    have hvB : v ∈ B := (mem_union.1 hv).resolve_left fun h => hvW (mem_union_left _ h)
    obtain ⟨d1, d2, d3⟩ := hdrop v hvB fun h => hvW (mem_union_right _ h)
    set D := ⟪i, b₂⟫ - X₀ + t with hD
    have hl : (⟪i, v⟫ - X₀ + t) / D * D = ⟪i, v⟫ - X₀ + t := div_mul_cancel₀ _ hb.ne'
    set L := (⟪i, v⟫ - X₀ + t) / D with hL
    have l0 : 0 ≤ L := div_nonneg d2 hb.le
    have l1 : L ≤ 1 := (div_le_one hb).2 (by linarith)
    refine ⟨L - 1, ?_⟩
    have e : v + (L - 1) • u = (1 - L) • a₂ + L • b₂ := by
      have h1 : v = o + (v - o) := by abel
      have h2 : a₂ = o + (a₂ - o) := by abel
      have h3 : b₂ = o + (b₂ - o) := by abel
      rw [h1, h2, h3, hx v, hx a₂, hx b₂, x₂, hA _ ha₂, hB _ hvB, hB _ (hWB hb₂), d1, ← hs, hu]
      have h4 : ⟪i, v⟫ - X₀ = L * D - t := by linarith only [hl]
      rw [h4, show ⟪i, b₂⟫ - X₀ = D - t by rw [hD]; ring]
      module
    rw [e]
    exact convex_convexHull ℝ _ (mem _ (mem_union_left _ ha₂)) (mem _ (mem_union_right _ hb₂)) (by linarith) l0 (by ring)
  · intro x hxW n hn0 hn hmax
    rw [vel, hx x, hω, f.velocity (h := h) hn]
    rcases mem_union.1 hxW with hx' | hx'
    · have := rA x hx' ⟪n, i⟫ ⟪n, j⟫ (ne n hn0 hn)
        (fun y hy => by have := hmax y (mem_union_left _ hy); rw [iA n y hy, iA n x hx'] at this; linarith)
        (fun y hy => by have := hmax y (mem_union_right _ hy); rw [iB n y hn hy, iA n x hx'] at this; linarith)
      rw [hA x hx']
      refine lt_of_eq_of_lt ?_ this
      ring
    · have hx'' := hWB hx'
      have := rB x hx' ⟪n, i⟫ ⟪n, j⟫ (ne n hn0 hn)
        (fun y hy => by have := hmax y (mem_union_left _ hy); rw [iA n y hy, iB n x hn hx''] at this; linarith)
        (fun y hy => by have := hmax y (mem_union_right _ hy); rw [iB n y hn hy, iB n x hn hx''] at this; linarith)
      rw [hB x hx'']
      refine lt_of_eq_of_lt ?_ this
      ring

/-- One end of `B` is a single vertex. The number `ν` is a slope of `B` at this vertex, and `μ` one of `A` at the opposite end. -/
theorem of_single {A B : Finset ℝ³} {i j k a₁ a₂ b₂ b₃ b' : ℝ³} (f : Frame i j k) {X₀ g h ν μ : ℝ} (hh : h ≠ 0)
    (hA : ∀ x ∈ A, ⟪k, x⟫ = g) (hB : ∀ x ∈ B, ⟪k, x⟫ = g + h) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (bA : ∀ x ∈ A, ⟪j, a₂⟫ ≤ ⟪j, x⟫ ∧ ⟪j, x⟫ ≤ ⟪j, a₁⟫ ∧ (⟪j, x⟫ = ⟪j, a₁⟫ → ⟪i, x⟫ = X₀) ∧ (⟪j, x⟫ = ⟪j, a₂⟫ → ⟪i, x⟫ = X₀))
    (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (hb' : b' ∈ B) (bB : ∀ x ∈ B, ⟪j, b₂⟫ ≤ ⟪j, x⟫ ∧ ⟪j, x⟫ ≤ ⟪j, b₃⟫)
    (x₂ : X₀ < ⟪i, b₂⟫) (x₃ : ⟪i, b₃⟫ = X₀) (x' : X₀ < ⟪i, b'⟫) (h1 : ⟪j, a₂⟫ < ⟪j, b₂⟫) (h3 : ⟪j, b₃⟫ ≤ ⟪j, a₁⟫) (h4 : ⟪j, a₂⟫ < ⟪j, b₃⟫)
    (hν : 0 < ν) (e' : ⟪i, b'⟫ + ν * ⟪j, b'⟫ = X₀ + ν * ⟪j, b₃⟫) (tB : ∀ x ∈ B, ⟪i, x⟫ + ν * ⟪j, x⟫ ≤ X₀ + ν * ⟪j, b₃⟫)
    (tA : ∀ x ∈ A, X₀ + μ * ⟪j, a₂⟫ ≤ ⟪i, x⟫ + μ * ⟪j, x⟫)
    (hμ : h ^ 2 * μ < ν * (h ^ 2 + (⟪j, b₂⟫ - ⟪j, a₂⟫) * (⟪j, b₃⟫ - ⟪j, a₂⟫))) : IsLocallyRupert (A ∪ B) := by
  classical
  have hH : 0 < h ^ 2 := by positivity
  set H := h ^ 2 with hHd
  set s := ⟪j, b₂⟫ - ⟪j, a₂⟫ with hs
  set p := ⟪j, a₁⟫ with hp
  set r := ⟪j, b₃⟫ with hr
  obtain ⟨q, hq⟩ : ∃ q, ⟪j, a₂⟫ = -q := ⟨-⟪j, a₂⟫, (neg_neg _).symm⟩
  rw [hq] at hμ tA h4 h1
  have hs' : s = ⟪j, b₂⟫ + q := by rw [hs, hq]; ring
  have s0 : 0 < s := by linarith
  have rq : 0 < r + q := by linarith
  have srq := mul_pos s0 rq
  obtain ⟨P, P1, P2⟩ : ∃ P, max ν μ < P ∧ P < ν * (H + s * (r + q)) / H := by
    refine exists_between (max_lt ?_ ?_)
    · rw [lt_div_iff₀ hH]; linarith [mul_pos hν srq]
    · rw [lt_div_iff₀ hH, sub_neg_eq_add] at *; linarith
  rw [lt_div_iff₀ hH] at P2
  have P1' := max_lt_iff.1 P1
  have P0 : 0 < P := hν.trans P1'.1
  obtain ⟨η, η0, hη⟩ : ∃ η, 0 < η ∧ 2 * η < ν * (H + s * (r + q)) - P * H := ⟨(ν * (H + s * (r + q)) - P * H) / 3, by linarith, by linarith⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ, 0 < δ ∧ δ < min (η / ν) (s * (p + q)) := exists_between (lt_min (div_pos η0 hν) (mul_pos s0 (by linarith)))
  rw [lt_min_iff, lt_div_iff₀ hν] at hδ
  set σ := δ - s * q with hσ
  have evA := (eventually_all_finset A).2 fun x hx => steepA (P := P) (η := η) (σ := σ) (s := s) (p := p) (q := q) (c₂ := ⟪i, b₂⟫ - X₀) (μ := μ) (X := ⟪i, x⟫ - X₀)
    (Y := ⟪j, x⟫) (by linarith [(bA x hx).1]) (bA x hx).2.1 (fun h => sub_eq_zero.2 ((bA x hx).2.2.1 h)) (fun h => sub_eq_zero.2 ((bA x hx).2.2.2 (h.trans hq.symm)))
    (by linarith [tA x hx]) P1'.2 P0 η0 (by linarith) (by linarith)
  set W := B.filter fun x => ⟪j, x⟫ = ⟪j, b₂⟫ → X₀ < ⟪i, x⟫ with hW
  have evB := (eventually_all_finset W).2 fun x hx => steepB (P := P) (η := η) (σ := σ) (s := s) (p := p) (q := q) (e := -⟪j, b₂⟫) (r := r) (c₂ := ⟪i, b₂⟫ - X₀) (ν := ν)
    (x' := ⟪i, b'⟫ - X₀) (y' := ⟪j, b'⟫) (H := H) (X := ⟪i, x⟫ - X₀) (Y := ⟪j, x⟫) (by linarith) (by linarith) (by linarith)
    (by linarith [(bB x (mem_filter.1 hx).1).1]) (bB x (mem_filter.1 hx).1).2 (fun h => sub_pos.2 ((mem_filter.1 hx).2 (by linarith)))
    (by linarith [tB x (mem_filter.1 hx).1]) hν P1'.1 (by linarith) (by linarith) hH.le η0 (by linarith)
  obtain ⟨t, t0, tB', kA, kB⟩ := ((eventually_gt_atTop 0).and (((eventually_all_finset B).2 fun x _ => eventually_gt_atTop (-(⟪i, x⟫ - X₀))).and
    (evA.and evB))).exists
  refine of_rows (W := W) f (X₀ := X₀) (t := t) (s := s) (c := 1) (α := -(P / t)) (β := 1 / t) (T₁ := η / t) (T₂ := σ / t) hh hA hB ha₁ ha₂ ((bA _ ha₁).2.2.1 rfl)
    ((bA _ ha₂).2.2.2 rfl) (by linarith) (filter_subset _ _) (mem_filter.2 ⟨hb₂, fun _ => x₂⟩) (by linarith [tB' _ hb₂])
      (by linarith only []) ?_ ?_ ?_
  · intro x hx hxW
    simp only [hW, mem_filter, not_and, Classical.not_imp, not_lt] at hxW
    obtain ⟨c1, c2⟩ := hxW hx
    exact ⟨c1, by linarith [tB' x hx], by linarith⟩
  · intro x hx a b hab g1 g2
    have := kA x hx a b hab (by have := g2 _ hb₂; rw [show ⟪j, b₂⟫ - s = -q by linarith] at this; linarith) (by have := g1 _ ha₂; rw [(bA _ ha₂).2.2.2 rfl, hq] at this; linarith)
      (by have := g1 _ ha₁; rw [(bA _ ha₁).2.2.1 rfl] at this; linarith)
    refine neg_of_mul_neg_right (a := t) (lt_of_eq_of_lt ?_ this) t0.le
    field_simp
    ring
  · intro x hx a b hab g1 g2
    have := kB x hx a b hab (by have := g1 _ ha₂; rw [(bA _ ha₂).2.2.2 rfl, hq] at this; linarith)
      (by have := g1 _ ha₁; rw [(bA _ ha₁).2.2.1 rfl] at this; linarith) (by linarith [g2 _ hb₂]) (by have := g2 _ hb₃; rw [x₃] at this; linarith) (by linarith [g2 _ hb'])
    refine neg_of_mul_neg_right (a := t) (lt_of_eq_of_lt ?_ this) t0.le
    field_simp
    ring

/-- Both ends of `B` have points on the same side of the plane through the ends of `A`, and both are less far out than those of `A`. -/
theorem of_edges {A B : Finset ℝ³} {i j k a₁ a₂ b₂ b₄ : ℝ³} (f : Frame i j k) {X₀ g h : ℝ} (hh : h ≠ 0)
    (hA : ∀ x ∈ A, ⟪k, x⟫ = g) (hB : ∀ x ∈ B, ⟪k, x⟫ = g + h) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (bA : ∀ x ∈ A, ⟪j, a₂⟫ ≤ ⟪j, x⟫ ∧ ⟪j, x⟫ ≤ ⟪j, a₁⟫ ∧ (⟪j, x⟫ = ⟪j, a₁⟫ → ⟪i, x⟫ = X₀) ∧ (⟪j, x⟫ = ⟪j, a₂⟫ → ⟪i, x⟫ = X₀))
    (hb₂ : b₂ ∈ B) (hb₄ : b₄ ∈ B) (bB : ∀ x ∈ B, ⟪j, b₂⟫ ≤ ⟪j, x⟫ ∧ ⟪j, x⟫ ≤ ⟪j, b₄⟫)
    (x₂ : X₀ < ⟪i, b₂⟫) (x₄ : X₀ < ⟪i, b₄⟫) (h1 : ⟪j, a₂⟫ < ⟪j, b₂⟫) (h3 : ⟪j, b₄⟫ < ⟪j, a₁⟫) : IsLocallyRupert (A ∪ B) := by
  classical
  have hH : 0 < h ^ 2 := by positivity
  set H := h ^ 2 with hHd
  set s := ⟪j, b₂⟫ - ⟪j, a₂⟫ with hs
  set p := ⟪j, a₁⟫ with hp
  set r := ⟪j, b₄⟫ with hr
  obtain ⟨q, hq⟩ : ∃ q, ⟪j, a₂⟫ = -q := ⟨-⟪j, a₂⟫, (neg_neg _).symm⟩
  rw [hq] at h1
  have hs' : s = ⟪j, b₂⟫ + q := by rw [hs, hq]; ring
  have s0 : 0 < s := by linarith
  have h24 := (bB _ hb₂).2
  have pq : 0 < p + q := by linarith
  set γ := (p - r) / 2 with hγ
  have γ0 : 0 < γ := by linarith
  have κ0 : 0 < p - r + s := by linarith
  set δ := s * γ * (p + q) / 3 with hδ
  have δ0 : 0 < δ := by positivity
  have hη : (p - r + s) * (δ / (p - r + s)) = δ := mul_div_cancel₀ _ κ0.ne'
  have η0 : 0 < δ / (p - r + s) := div_pos δ0 κ0
  set η := δ / (p - r + s) with hηd
  set σ := δ - s * γ * q with hσ
  have evA := (eventually_all_finset A).2 fun x hx => edgeA (γ := γ) (η := η) (σ := σ) (s := s) (p := p) (q := q) (r := r) (c₂ := ⟪i, b₂⟫ - X₀) (x₄ := ⟪i, b₄⟫ - X₀)
    (X := ⟪i, x⟫ - X₀) (Y := ⟪j, x⟫) (by linarith [(bA x hx).1]) (bA x hx).2.1 (fun h => sub_eq_zero.2 ((bA x hx).2.2.1 h))
    (fun h => sub_eq_zero.2 ((bA x hx).2.2.2 (h.trans hq.symm))) (by linarith) κ0 (by linarith) η0 (by linarith) (by rw [hη]; linarith)
  set W := B.filter fun x => ⟪j, x⟫ = ⟪j, b₂⟫ → X₀ < ⟪i, x⟫ with hW
  have evB := (eventually_all_finset W).2 fun x hx => edgeB (γ := γ) (η := η) (σ := σ) (s := s) (p := p) (q := q) (e := -⟪j, b₂⟫) (r := r) (c₂ := ⟪i, b₂⟫ - X₀)
    (x₄ := ⟪i, b₄⟫ - X₀) (H := H) (X := ⟪i, x⟫ - X₀) (Y := ⟪j, x⟫) (by linarith only [hq]) (by linarith) (by linarith)
    (by linarith [(bB x (mem_filter.1 hx).1).1])
      (bB x (mem_filter.1 hx).1).2 (fun h => sub_pos.2 ((mem_filter.1 hx).2 (by linarith only [h])))
    (by linarith) (by linarith)
  obtain ⟨t, t0, tB', kA, kB⟩ := ((eventually_gt_atTop 0).and (((eventually_all_finset B).2 fun x _ => eventually_gt_atTop (-(⟪i, x⟫ - X₀))).and
    (evA.and evB))).exists
  refine of_rows (W := W) f (X₀ := X₀) (t := t) (s := s) (c := γ / t) (α := -(1 / t)) (β := γ / t ^ 2) (T₁ := η / t) (T₂ := σ / t ^ 2) hh hA hB ha₁ ha₂
    ((bA _ ha₁).2.2.1 rfl) ((bA _ ha₂).2.2.2 rfl) (by linarith) (filter_subset _ _) (mem_filter.2 ⟨hb₂, fun _ => x₂⟩)
      (by linarith only [x₂, t0]) (by linarith only []) ?_ ?_ ?_
  · intro x hx hxW
    simp only [hW, mem_filter, not_and, Classical.not_imp, not_lt] at hxW
    obtain ⟨c1, c2⟩ := hxW hx
    exact ⟨c1, by linarith only [tB' x hx], by linarith only [x₂, c2]⟩
  · intro x hx a b hab g1 g2
    have := kA x hx a b hab (by have := g2 _ hb₂; rw [show ⟪j, b₂⟫ - s = -q by linarith only [hq]] at this; linarith)
      (by linarith [g2 _ hb₄]) (by have := g1 _ ha₂; rw [(bA _ ha₂).2.2.2 rfl, hq] at this; linarith)
      (by have := g1 _ ha₁; rw [(bA _ ha₁).2.2.1 rfl] at this; linarith)
    refine neg_of_mul_neg_right (a := t ^ 2) (lt_of_eq_of_lt ?_ this) (pow_pos t0 2).le
    field_simp
    ring
  · intro x hx a b hab g1 g2
    have := kB x hx a b hab (by have := g1 _ ha₂; rw [(bA _ ha₂).2.2.2 rfl, hq] at this; linarith)
      (by have := g1 _ ha₁; rw [(bA _ ha₁).2.2.1 rfl] at this; linarith) (by linarith only [g2 _ hb₂]) (by linarith [g2 _ hb₄])
    refine neg_of_mul_neg_right (a := t ^ 2) (lt_of_eq_of_lt ?_ this) (pow_pos t0 2).le
    field_simp
    ring

end Minimality.LevelRows

end
