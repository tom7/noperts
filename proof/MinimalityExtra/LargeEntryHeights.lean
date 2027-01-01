module

public import Mathlib

/-!
# One large entry: the heights at the separated view, on real numbers

Letters: `I`, `J`, `K` are the edges from the common point `C` of three face planes to three vertices. The cap vertices are `X = a J + b K`,
`Y = d I + f K`, `Z = g I + h J`, and the tip is `T = l I + m J + n K`. The number `a` is the large entry. The view is `w = p K - A I`.
`II`, `IJ`, `IK`, `JK`, `KK` are the products of the edges. `NI`, `NK` are the values at `I`, `K` of the normal of the face `X Y Z`.

* `cap_pos`, `view_pos`, `tip_turn`, `tip_high`, `inner_cap`, `inner_side`: signs that follow from the shape.
* `first_high`, `second_high`: `K` and `Y` are higher than `X`, `J`, `Z`, `T`.
-/

@[expose] public section

namespace MinimalityExtra

namespace LargeEntryView

variable {a b d f g h l m n A p α β r₁ r₂ : ℝ}

/-! ## The shape -/

/-- The normal of the face `X Y Z` is positive at `K`. -/
theorem cap_pos (a0 : 0 < a) (h0 : 0 < h) (b0 : 0 < b) (d0 : 0 < d) (d1 : d < 1) (g0 : 0 < g) (g1 : g < 1) (W : a * (1 - g) < h * (1 - b)) :
    0 < d * h + a * g - d * a := by
  rcases le_total d g with c | c
  · have h1 := mul_nonneg a0.le (sub_nonneg.2 c)
    have h2 := mul_pos d0 h0
    linarith only [h1, h2]
  · refine pos_of_mul_pos_right (a := 1 - g) ?_ (sub_pos.2 g1).le
    have h1 := mul_nonneg (sub_nonneg.2 c) (sub_pos.2 W).le
    have h2 := mul_pos h0 (mul_pos g0 (sub_pos.2 d1))
    have h3 := mul_nonneg (sub_nonneg.2 c) (mul_pos h0 b0).le
    linarith only [h1, h2, h3]

/-- The view is between `K` and `-I`. -/
theorem view_pos (hA : A = m * (d - g) + h * l) (hp : p = h * (1 - n) - f * m) (l0 : 0 < l) (m0 : 0 < m) (s1 : l < 1 - m - n) (E1 : A < p)
    (E2 : l * (h - f) < (d - g) * (1 - m - n)) : 0 < A ∧ l * p < (1 - m - n) * A := by
  have h1 : l * p < (1 - m - n) * A := by
    have h2 := mul_lt_mul_of_pos_left E2 m0
    rw [hA, hp]; linarith only [h2]
  refine ⟨pos_of_mul_pos_right (a := 1 - m - n - l) ?_ (sub_pos.2 s1).le, h1⟩
  have h3 := mul_lt_mul_of_pos_left E1 l0
  linarith only [h1, h3]

/-- The turn at the corner `T` between `K` and `J` has the right sign for `X - Z`. Two identities for `g (h - f) - (a + b - h) (d - g)` prove it. -/
theorem tip_turn (ah : h < a) (b0 : 0 < b) (f0 : 0 < f) (h0 : 0 < h) (l0 : 0 < l) (g0 : 0 < g) (s0 : 0 < 1 - m - n)
    (K0 : 0 < d * h + a * g - d * a) (p0 : 0 < p) (V : l * p < (1 - m - n) * A) (E2 : l * (h - f) < (d - g) * (1 - m - n))
    (E4 : (f * a + b * h - f * h) * A < (d * h + a * g - d * a) * p) : l * (a + b - h) < g * (1 - m - n) := by
  have I0 : 0 < f * a + b * h - f * h := by linarith only [mul_pos f0 (sub_pos.2 ah), mul_pos b0 h0]
  have N : l * (f * a + b * h - f * h) < (1 - m - n) * (d * h + a * g - d * a) := by
    refine lt_of_mul_lt_mul_right (a := p) ?_ p0.le
    have h1 := mul_lt_mul_of_pos_left V I0
    have h2 := mul_lt_mul_of_pos_left E4 s0
    linarith only [h1, h2]
  rcases le_or_gt (g * (h - f) - (a + b - h) * (d - g)) 0 with c | c
  · refine lt_of_mul_lt_mul_left (a := d * h + a * g - d * a) ?_ K0.le
    have h1 := mul_lt_mul_of_pos_left N g0
    have h2 := mul_nonneg l0.le (mul_nonneg (sub_pos.2 ah).le (neg_nonneg.2 c))
    linarith only [h1, h2]
  · have h1 := mul_lt_mul_of_pos_left E2 g0
    have h2 := mul_pos l0 c
    rcases le_or_gt (d - g) 0 with u | u
    · exfalso
      have h3 := mul_nonneg_of_nonpos_of_nonpos u (sub_neg.2 N).le
      have h4 := mul_pos l0 (mul_pos h0 c)
      have h5 := mul_lt_mul_of_pos_left E2 K0
      linarith only [h3, h4, h5]
    · refine lt_of_mul_lt_mul_left (a := d - g) ?_ u.le
      linarith only [h1, h2]

/-- The tip is below the height of `Y`: the number that is needed for it. -/
theorem tip_high (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (a0 : 0 < a) (d0 : 0 < d) (b1 : b < 1) (β0 : 0 ≤ β)
    (T2 : l * (a * (1 - f)) + m * (d * (1 - b)) + n * (a * d) < a * d) (G2 : (d - l) * α ≤ m) (dl : 0 ≤ d - l) : 0 < f - n := by
  have r0 : 0 ≤ r₂ := nonneg_of_mul_nonneg_left (by rw [hr2]; exact (sub_pos.2 b1).le) a0
  have h1 := mul_le_mul_of_nonneg_left G2 r0
  have h2 := mul_nonneg dl β0
  have h3 : 0 < 1 - r₁ * l - r₂ * m - n := by
    refine pos_of_mul_pos_right (a := a * d) ?_ (mul_pos a0 d0).le
    linear_combination T2 + a * l * hr1 + d * m * hr2
  rw [hβ] at h2
  linarith only [h1, h2, h3, hr1]

/-- The third row view sees the face `I Y Z`. -/
theorem inner_side (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (a1 : 1 ≤ a) (b0 : 0 < b) (d0 : 0 < d) (f0 : 0 < f)
    (h0 : 0 < h) (s : 1 < d + f) (W : a * (1 - g) < h * (1 - b)) (α0 : 0 ≤ α) (G1 : α * d ≤ 1) :
    0 ≤ f * h - α * (f * (1 - g)) + β * (h * (1 - d)) := by
  have a0 := one_pos.trans_le a1
  have r1 : r₂ ≤ 1 := by
    refine le_of_mul_le_mul_right (a := a) ?_ a0
    linarith only [hr2, a1, b0]
  have W' : 1 - g ≤ h * r₂ := by
    refine le_of_mul_le_mul_right (a := a) ?_ a0
    linear_combination W.le + h * hr2 * (-1)
  have h1 := mul_le_mul_of_nonneg_left W' (mul_nonneg α0 f0.le)
  have h2 : α * d * r₂ ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left r1 (mul_nonneg α0 d0.le)
    linarith only [h3, G1]
  have h4 : 0 ≤ f - α * f * r₂ + (1 - d) * (α * r₂ - r₁) := by
    refine nonneg_of_mul_nonneg_right (a := d) ?_ d0
    have h5 := mul_nonneg (sub_pos.2 s).le (sub_nonneg.2 h2)
    linear_combination h5 + (1 - d) * hr1
  have h6 := mul_nonneg h0.le h4
  rw [hβ]
  linarith only [h1, h6]

/-- The third row view sees the face `X Y Z`. -/
theorem inner_cap (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (a1 : 1 ≤ a) (d0 : 0 < d)
    (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d) (G1 : α * d ≤ 1) :
    0 ≤ (f * a + b * h - f * h) - α * (f * g + b * d - b * g) + β * (d * h + a * g - d * a) := by
  have a0 := one_pos.trans_le a1
  refine nonneg_of_mul_nonneg_right (a := a * d) ?_ (mul_pos a0 d0)
  have h1 : 0 ≤ a - α * d := by linarith only [a1, G1]
  have h2 := mul_nonneg (sub_pos.2 F2).le h1
  rw [hβ]
  linear_combination h2 + (a * (d * h + a * g - d * a)) * hr1 - (α * d * (d * h + a * g - d * a)) * hr2

/-! ## The heights -/

section heights
variable {II IJ IK JK KK : ℝ}

/-- The rows of the view `J`. -/
theorem third_product (s : 1 < d + f) (d0 : 0 < d) (d1 : d < 1) (R3 : 0 ≤ d * IJ + f * JK - IJ) (R4 : 0 ≤ d * IJ + f * JK - JK) : 0 ≤ JK := by
  refine nonneg_of_mul_nonneg_right (a := d + f - 1) ?_ (by linarith only [s])
  have h1 := mul_nonneg d0.le R3
  have h2 := mul_nonneg (sub_pos.2 d1).le R4
  linarith only [h1, h2]

/-- `K` is higher than `X`, `Z`, `J` and `T`, if it is higher than `X`. -/
theorem first_high (A0 : 0 < A) (Ap : A < p) (a1 : 1 ≤ a) (b0 : 0 < b) (l0 : 0 < l) (m0 : 0 < m) (sum : l + m + n < 1)
    (KK0 : 0 < KK) (R1 : 0 ≤ II - IK) (R5 : 0 ≤ KK - IK)
    (X : p * (a * JK + b * KK) - A * (a * IJ + b * IK) < p * KK - A * IK) :
    p * JK - A * IJ < p * KK - A * IK ∧ p * (l * IK + m * JK + n * KK) - A * (l * II + m * IJ + n * IK) < p * KK - A * IK := by
  have p0 := A0.trans Ap
  have h0 : 0 < p * KK - A * IK := by
    have h1 := mul_nonneg A0.le R5
    have h2 := mul_pos (sub_pos.2 Ap) KK0
    linarith only [h1, h2]
  have hJ : p * JK - A * IJ < p * KK - A * IK := by
    refine lt_of_mul_lt_mul_left (a := a) ?_ (one_pos.trans_le a1).le
    have h1 := mul_nonneg (sub_nonneg.2 a1) h0.le
    have h2 := mul_pos b0 h0
    linarith only [X, h1, h2]
  refine ⟨hJ, ?_⟩
  have h1 := mul_nonneg l0.le (add_nonneg (mul_nonneg p0.le R5) (mul_nonneg A0.le R1))
  have h2 := mul_pos m0 (sub_pos.2 hJ)
  have h3 := mul_pos (sub_pos.2 sum) h0
  linarith only [h1, h2, h3]

/-- The product of `K` with `I` is positive. -/
theorem second_product (g0 : 0 < g) (b0 : 0 < b) (ah : h ≤ a) (KK0 : 0 < KK) (J0 : 0 ≤ JK) (R7 : 0 ≤ g * IK + h * JK - (a * JK + b * KK)) : 0 < IK := by
  refine pos_of_mul_pos_right (a := g) ?_ g0.le
  have h1 := mul_pos b0 KK0
  have h2 := mul_nonneg (sub_nonneg.2 ah) J0
  linarith only [R7, h1, h2]

/-- In the view `K`, `Y` is higher than `X`. -/
theorem cap_above (a1 : 1 ≤ a) (b0 : 0 < b) (f0 : 0 < f) (f1 : f < 1) (h0 : 0 < h) (h1 : h < 1)
    (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d) (I0 : 0 < IK) (R6 : 0 ≤ KK - (a * JK + b * KK))
    (R7 : 0 ≤ g * IK + h * JK - (a * JK + b * KK)) : a * JK + b * KK < d * IK + f * KK := by
  have ah : h < a := h1.trans_le a1
  have N0 : 0 < a - h * (1 - b) := by linarith only [ah, mul_pos h0 b0]
  have k : 0 ≤ a - h * (1 - b) - (1 - f) * (a - h) := by linarith only [mul_pos f0 (sub_pos.2 ah), mul_pos h0 b0]
  have e1 := mul_nonneg k R6
  have e2 := mul_nonneg (mul_nonneg (sub_pos.2 f1).le (one_pos.trans_le a1).le) R7
  have e3 := mul_pos (sub_pos.2 F2) I0
  refine lt_of_mul_lt_mul_left (a := a - h * (1 - b)) ?_ N0.le
  linarith only [e1, e2, e3]

/-- In the view `K`, `Y` is higher than the tip. -/
theorem cap_above_tip (hr2 : r₂ * a = 1 - b) (a1 : 1 ≤ a) (b0 : 0 < b) (d0 : 0 < d) (s : 1 < d + f) (g0 : 0 < g)
    (m0 : 0 < m) (sum : l + m + n < 1) (T2 : l * (a * (1 - f)) + m * (d * (1 - b)) + n * (a * d) < a * d)
    (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d) (hi : 0 ≤ d - l → 0 < f - n) (KK0 : 0 < KK) (J0 : 0 ≤ JK) (R5 : 0 ≤ KK - IK)
    (R6 : 0 ≤ KK - (a * JK + b * KK)) (R7 : 0 ≤ g * IK + h * JK - (a * JK + b * KK)) : l * IK + m * JK + n * KK < d * IK + f * KK := by
  have a0 := one_pos.trans_le a1
  have r1 : r₂ ≤ 1 := by
    refine le_of_mul_le_mul_right (a := a) ?_ a0
    linarith only [hr2, a1, b0]
  have J1 : 0 ≤ r₂ * KK - JK := by
    refine nonneg_of_mul_nonneg_right (a := a) ?_ a0
    linear_combination R6 - KK * hr2
  rcases le_total 0 (d - l) with c | c
  · have B0 : 0 < (d - l) * b + g * (f - n) := by linarith only [mul_nonneg c b0.le, mul_pos g0 (hi c)]
    have B1 : 0 < (d - l) * b + g * (f - n) + r₂ * ((d - l) * (a - h) - g * m) := by
      refine pos_of_mul_pos_right (a := a * d) ?_ (mul_pos a0 d0).le
      have e1 : 0 ≤ (d - l) * (a * d - (g * (a * (1 - f)) + h * (d * (1 - b)))) := mul_nonneg c (sub_pos.2 F2).le
      have e2 := mul_pos g0 (sub_pos.2 T2)
      linear_combination e1 + e2 - d * ((d - l) * (a - h) - g * m) * hr2
    refine lt_of_mul_lt_mul_left (a := g) ?_ g0.le
    have e3 := mul_nonneg c R7
    have e4 : 0 < ((d - l) * b + g * (f - n)) * KK + ((d - l) * (a - h) - g * m) * JK := by
      rcases le_total 0 ((d - l) * (a - h) - g * m) with k | k
      · exact add_pos_of_pos_of_nonneg (mul_pos B0 KK0) (mul_nonneg k J0)
      · have e5 := mul_pos B1 KK0
        have e6 := mul_nonneg (neg_nonneg.2 k) J1
        linarith only [e5, e6]
    linarith only [e3, e4]
  · have e1 := mul_nonneg (neg_nonneg.2 c) R5
    have e2 := mul_nonneg m0.le J1
    have e3 : 0 < d + f - l - n - m * r₂ := by
      have := mul_le_mul_of_nonneg_left r1 m0.le
      linarith only [this, s, sum]
    have e4 := mul_pos e3 KK0
    linarith only [e1, e2, e4]

/-- **The key identity.** For a point `V = (v₁, v₂, v₃)`, the product of `K - I` with `Y - V` comes from the new row `R8`. -/
theorem edge_above {v₁ v₂ v₃ : ℝ} (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (a0 : 0 < a) (R1 : 0 ≤ II - IK) (R5 : 0 ≤ KK - IK)
    (R26 : 0 ≤ KK - (a * JK + b * KK) + (a * IJ + b * IK - IK)) (R8 : 0 ≤ (IK - II) - α * (JK - IJ) + β * (KK - IK))
    (H : 0 ≤ d - v₁ ∧ 0 ≤ v₂ - (d - v₁) * α ∧ 0 ≤ 1 - r₁ * v₁ - r₂ * v₂ - v₃ ∨ d - v₁ ≤ 0 ∧ 0 ≤ v₂ ∧ 0 ≤ f - r₂ * v₂ - v₃) :
    0 ≤ (d * IK + f * KK - (v₁ * IK + v₂ * JK + v₃ * KK)) - (d * II + f * IK - (v₁ * II + v₂ * IJ + v₃ * IK)) := by
  have S : 0 ≤ r₂ * (KK - IK) - (JK - IJ) := by
    refine nonneg_of_mul_nonneg_right (a := a) ?_ a0
    linear_combination R26 - (KK - IK) * hr2
  rcases H with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · have e1 := mul_nonneg c1 R8
    have e2 := mul_nonneg c2 S
    have e3 := mul_nonneg c3 R5
    rw [hβ] at e1
    linear_combination e1 + e2 + e3 - (KK - IK) * hr1
  · have e1 := mul_nonneg (neg_nonneg.2 c1) R1
    have e2 := mul_nonneg c2 S
    have e3 := mul_nonneg c3 R5
    linear_combination e1 + e2 + e3

/-- `Y` is higher than `X`, `J` and `T`. -/
theorem second_high (hr1 : r₁ * d = 1 - f) (hr2 : r₂ * a = 1 - b) (hβ : β = α * r₂ - r₁) (A0 : 0 < A) (Ap : A < p) (a1 : 1 ≤ a) (b0 : 0 < b) (b1 : b < 1)
    (d0 : 0 < d) (d1 : d < 1) (f0 : 0 < f) (f1 : f < 1) (s : 1 < d + f) (g0 : 0 < g) (h0 : 0 < h) (h1 : h < 1) (m0 : 0 < m)
    (sum : l + m + n < 1) (F2 : g * (a * (1 - f)) + h * (d * (1 - b)) < a * d)
    (T2 : l * (a * (1 - f)) + m * (d * (1 - b)) + n * (a * d) < a * d) (β0 : 0 ≤ β) (G1 : α * d ≤ 1) (G2 : (d - l) * α ≤ m)
    (KK0 : 0 < KK) (R1 : 0 ≤ II - IK) (R2 : 0 ≤ a * IJ + b * IK - IK) (R3 : 0 ≤ d * IJ + f * JK - IJ) (R4 : 0 ≤ d * IJ + f * JK - JK)
    (R5 : 0 ≤ KK - IK) (R6 : 0 ≤ KK - (a * JK + b * KK)) (R7 : 0 ≤ g * IK + h * JK - (a * JK + b * KK))
    (R8 : 0 ≤ (IK - II) - α * (JK - IJ) + β * (KK - IK)) :
    p * (a * JK + b * KK) - A * (a * IJ + b * IK) < p * (d * IK + f * KK) - A * (d * II + f * IK) ∧
      p * JK - A * IJ < p * (d * IK + f * KK) - A * (d * II + f * IK) ∧
      p * (l * IK + m * JK + n * KK) - A * (l * II + m * IJ + n * IK) < p * (d * IK + f * KK) - A * (d * II + f * IK) := by
  have a0 := one_pos.trans_le a1
  have J0 := third_product s d0 d1 R3 R4
  have I0 := second_product g0 b0 (h1.le.trans a1) KK0 J0 R7
  have X := cap_above a1 b0 f0 f1 h0 h1 F2 I0 R6 R7
  have T := cap_above_tip hr2 a1 b0 d0 s g0 m0 sum T2 F2 (tip_high hr1 hr2 hβ a0 d0 b1 β0 T2 G2) KK0 J0 R5 R6 R7
  have J : JK < d * IK + f * KK := by linarith only [X, mul_nonneg (sub_nonneg.2 a1) J0, mul_pos b0 KK0]
  have key := fun v₁ v₂ v₃ => edge_above (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) hr1 hr2 hβ a0 R1 R5 (add_nonneg R6 R2) R8
  have r1 : r₂ ≤ 1 := by
    refine le_of_mul_le_mul_right (a := a) ?_ a0
    linarith only [hr2, a1, b0]
  have t : 0 < 1 - r₁ * l - r₂ * m - n := by
    refine pos_of_mul_pos_right (a := a * d) ?_ (mul_pos a0 d0).le
    linear_combination T2 + a * l * hr1 + d * m * hr2
  have kX := key 0 a b (.inl ⟨by linarith only [d0], by linarith only [a1, G1], by linarith only [hr2]⟩)
  have kJ := key 0 1 0 (.inl ⟨by linarith only [d0], by linarith only [G1], by linarith only [r1]⟩)
  have kT := key l m n (by
    rcases le_total 0 (d - l) with c | c
    · exact .inl ⟨c, by linarith only [G2], t.le⟩
    · refine .inr ⟨c, m0.le, ?_⟩
      have r0 : 0 ≤ r₁ := nonneg_of_mul_nonneg_left (by rw [hr1]; exact (sub_pos.2 f1).le) d0
      have := mul_nonneg r0 (neg_nonneg.2 c)
      linarith only [this, t, hr1])
  have up : ∀ {k i : ℝ}, 0 < k → 0 ≤ k - i → 0 < p * k - A * i := fun {k i} h1 h2 => by
    have e1 := mul_nonneg A0.le h2
    have e2 := mul_pos (sub_pos.2 Ap) h1
    linarith only [e1, e2]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [up (i := d * II + f * IK - (a * IJ + b * IK)) (sub_pos.2 X) (by linarith only [kX])]
  · linarith only [up (i := d * II + f * IK - IJ) (sub_pos.2 J) (by linarith only [kJ])]
  · linarith only [up (i := d * II + f * IK - (l * II + m * IJ + n * IK)) (sub_pos.2 T) (by linarith only [kT])]

end heights

end LargeEntryView

end MinimalityExtra
