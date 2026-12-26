module

public import MinimalityExtra.TriakisTetrahedron
public import MinimalityExtra.LimitMotionAt
import MinimalityExtra.PassageSymmetry
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed

/-!
# The triakis tetrahedron at `a = 1/√3`, close to the normal of a mirror

`TriakisTetrahedron.rigidAlong` needs `3 a² < 1`: at `3 a² = 1` there is a curve of motions without obstacle to second order. Here the views close to
the normal of the mirror are done for `1/2 ≤ a ≤ 1/√3`, with explicit constants and without a limit (`flat_eq_zero`).

Take the coordinates `turned a`, with the mirror `x₂ = 0`. Both shadows are written in the plane of the mirror, by the inverse of the plane part of the
outer pose. Then the outer shadow is the oblique shadow `x + x₂ s`, and the inner one is `τ + (1 + e) x + x₂ t`, where
`(1 + e) (1 + e)ᵀ = 1 + s sᵀ - t tᵀ` exactly. So the shadows of the vertices in the mirror plane, the corners `(± √2, -1)` and the tops `(± a √2, a)`, are
fixed on the outer side, and the edge above them has the ends `(0, 1) ± √2 s`.

* The loads are the exact normals `(W₂, Y₁)`, `(-W₁, Y₂)` of the two edges between a top `(± a √2, a)` and the upper edge, with weights `W₁`, `W₂`, and
  vertical loads at the corners. Their work (`balance`) is `A₁ x + A₂ y + G q + (positive) |e₂₁|`, up to squares of `e`. Here `x`, `y` are the changes
  `U² - U'²`, `V² - V'²` of the squares of the tilts, seen along the two edges, and `q = s₂² - t₂²`. The weights `A₁`, `A₂` are positive, and
  `G ≥ 2 √2 a (1 - 3 a²) + (positive) (U + V)`, so `G` is positive also at the end point (`coef`).
* The upper edge does not go up, so `q ≥ 0` (`height`), and its ends are inside of the two edges, so `x, y ≥ 0` (`top`, `square`), all up to squares of `e`.
* But the work is at most zero. So `x = y = q = 0` and `e = 0` (`finish`, `collect`), and the shift `τ` is zero.
-/

@[expose] public section

open Finset Filter Topology
open scoped RealInnerProductSpace Matrix

namespace TriakisTetrahedron.Wall

open MinimalityExtra Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The sizes: `a`, `w = √2`, and the entries of the two loads at the tops of the pyramids. -/
structure Sizes (a w W1 W2 Y1 Y2 K : ℝ) : Prop where
  a0 : 1 / 2 ≤ a
  a1 : a ≤ 0.5774
  w0 : 1.414 ≤ w
  w1 : w ≤ 1.415
  b0 : 0.707 ≤ a * w
  b1 : a * w ≤ 0.8171
  W10 : 0.42 ≤ W1
  W11 : W1 ≤ 0.51
  W20 : 0.42 ≤ W2
  W21 : W2 ≤ 0.51
  Y10 : 0.70 ≤ Y1
  Y11 : Y1 ≤ 0.82
  Y20 : 0.70 ≤ Y2
  Y21 : Y2 ≤ 0.82
  hK : K = W1 * Y1 + W2 * Y2
  dW : |W1 - W2| ≤ 0.0001
  dY : |Y1 - Y2| ≤ 0.0001

theorem Sizes.swap {a w W1 W2 Y1 Y2 K : ℝ} (h : Sizes a w W1 W2 Y1 Y2 K) : Sizes a w W2 W1 Y2 Y1 K := by
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := h
  exact ⟨a0, a1, w0, w1, b0, b1, W20, W21, W10, W11, Y20, Y21, Y10, Y11, by rw [hK]; ring, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩

/-- A product of numbers in intervals. -/
theorem mulb {x y l u l' u' : ℝ} (h0 : l ≤ x) (h1 : x ≤ u) (h2 : l' ≤ y) (h3 : y ≤ u') (hl : 0 ≤ l) (hl' : 0 ≤ l') :
    l * l' ≤ x * y ∧ x * y ≤ u * u' :=
  ⟨mul_le_mul h0 h2 hl' (hl.trans h0), mul_le_mul h1 h3 (hl'.trans h2) (hl.trans (h0.trans h1))⟩

theorem Sizes.K_bd {a w W1 W2 Y1 Y2 K : ℝ} (h : Sizes a w W1 W2 Y1 Y2 K) :
    0.588 ≤ K ∧ K ≤ 0.8364 ∧ |W1 * Y1 - W2 * Y2| ≤ 0.001 := by
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := h
  obtain ⟨p0, p1⟩ := mulb W10 W11 Y10 Y11 (by norm_num) (by norm_num)
  obtain ⟨q0, q1⟩ := mulb W20 W21 Y20 Y21 (by norm_num) (by norm_num)
  refine ⟨by rw [hK]; linarith only [p0, q0], by rw [hK]; linarith only [p1, q1], ?_⟩
  have e : W1 * Y1 - W2 * Y2 = (W1 - W2) * Y1 + W2 * (Y1 - Y2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [Y10] : 0 ≤ Y1), abs_of_nonneg (by linarith only [W20] : 0 ≤ W2)]
  have h1 := mul_le_mul dW Y11 (by linarith only [Y10]) (by norm_num)
  have h2 := mul_le_mul W21 dY (abs_nonneg _) (by norm_num)
  linarith only [h1, h2]

/-- The loads. -/
theorem sizes_of {a w ε1 ε2 s1 s2 : ℝ} (a0 : 1 / 2 ≤ a) (ha : 3 * a ^ 2 ≤ 1) (w0 : 0 < w) (hw : w * w = 2) (h1 : ε1 = 1 ∨ ε1 = -1)
    (h2 : ε2 = 1 ∨ ε2 = -1) (b1 : |s1| ≤ 1 / 1000000) (b2 : |s2| ≤ 1 / 1000000) :
    Sizes a w (1 - a + ε2 * w * s2) (1 - a + ε1 * w * s2) (a * w - ε1 * w * s1) (a * w + ε2 * w * s1)
      ((1 - a + ε2 * w * s2) * (a * w - ε1 * w * s1) + (1 - a + ε1 * w * s2) * (a * w + ε2 * w * s1)) := by
  have a1 : a ≤ 0.5774 := by by_contra h; push Not at h; nlinarith only [a0, ha, h]
  have w1 : w ≤ 1.415 := by by_contra h; push Not at h; nlinarith only [w0, hw, h]
  have w2 : 1.414 ≤ w := by by_contra h; push Not at h; nlinarith only [w0, hw, w1, h]
  obtain ⟨p0, p1⟩ := mulb a0 a1 w2 w1 (by norm_num) (by norm_num)
  have key : ∀ s : ℝ, |s| ≤ 1 / 1000000 → |w * s| ≤ 0.000002 := by
    intro s hs
    rw [abs_mul, abs_of_pos w0]
    have := mul_le_mul w1 hs (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨c1, c2⟩ := abs_le.1 (key s1 b1)
  obtain ⟨c3, c4⟩ := abs_le.1 (key s2 b2)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    refine ⟨a0, a1, w2, w1, by linarith only [p0], by linarith only [p1], by linarith, by linarith, by linarith only [a1, c3, c4],
      by linarith only [a0, c4, c3], by linarith only [p0, c2, c1],
      by linarith only [p1, c1, c2], by linarith, by linarith,
      rfl, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The coefficient of `s₂² - t₂²` in the balance. It vanishes at `3 a² = 1`, `s = 0`, and is at least linear in `s`. -/
theorem coef {a w ε1 ε2 s1 s2 : ℝ} (a0 : 1 / 2 ≤ a) (ha : 3 * a ^ 2 ≤ 1) (w0 : 0 < w) (hw : w * w = 2) (h1 : ε1 = 1 ∨ ε1 = -1)
    (h2 : ε2 = 1 ∨ ε2 = -1) (b1 : |s1| ≤ 1 / 1000000) (hU : 0 ≤ ε1 * ((1 - a) * s1 + a * w * s2))
    (hV : 0 ≤ ε2 * (-((1 - a) * s1) + a * w * s2)) :
    0.4 * (ε1 * ((1 - a) * s1 + a * w * s2) + ε2 * (-((1 - a) * s1) + a * w * s2)) ≤
      (1 + a) * ((1 - a + ε2 * w * s2) * (a * w - ε1 * w * s1) + (1 - a + ε1 * w * s2) * (a * w + ε2 * w * s1))
        - 2 * (a * w) * ((a * w - ε1 * w * s1) * (a * w + ε2 * w * s1)) := by
  have a1 : a ≤ 0.5774 := by by_contra h; push Not at h; nlinarith only [a0, ha, h]
  have w1 : w ≤ 1.415 := by by_contra h; push Not at h; nlinarith only [w0, hw, h]
  have w2 : 1.414 ≤ w := by by_contra h; push Not at h; nlinarith only [w0, hw, w1, h]
  obtain ⟨p0, p1⟩ := mulb a0 a1 w2 w1 (by norm_num) (by norm_num)
  have g0 : 0 ≤ a * w * (1 - 3 * a ^ 2) := mul_nonneg (by positivity) (by linarith only [ha])
  have g1 : 0 ≤ a * w * s1 ^ 2 := by positivity
  obtain ⟨c1, c2⟩ := abs_le.1 b1
  -- equal signs
  have same : ∀ s : ℝ, 0 ≤ a * w * s → 0.4 * (2 * (a * w * s)) ≤ (1 + a) * w * (2 * (a * w * s)) := by
    intro s hs
    have : 0.4 ≤ (1 + a) * w := by linarith only [w2, p0]
    exact mul_le_mul_of_nonneg_right this (by linarith only [hs])
  -- opposite signs
  have opp : ∀ s : ℝ, 0 ≤ (1 - a) * s → s ≤ 1 / 1000000 → 0.4 * (2 * ((1 - a) * s)) ≤ 2 * w * (5 * a ^ 2 - 1) * s - 4 * (a * w) * s ^ 2 := by
    intro s hs hs'
    have s0 : 0 ≤ s := nonneg_of_mul_nonneg_right hs (by linarith only [a1])
    have h3 : 0.25 ≤ 5 * a ^ 2 - 1 := by nlinarith only [a0]
    have h4 : 1.414 * 0.25 ≤ w * (5 * a ^ 2 - 1) := mul_le_mul w2 h3 (by norm_num) w0.le
    have h5 : a * w * s ≤ 0.8171 * (1 / 1000000) := mul_le_mul (by linarith only [p1]) hs' s0 (by norm_num)
    have h6 : 0 ≤ s * (2 * (w * (5 * a ^ 2 - 1)) - 4 * (a * w * s) - 0.8 * (1 - a)) := mul_nonneg s0 (by linarith only [a0, h4, h5])
    linarith only [h6]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · have := same s2 (by linarith only [hU, hV])
    linear_combination this + 2 * g0 + 4 * g1 + (2 * a ^ 3 * w - 2 * a * w * s1 ^ 2) * hw
  · have := opp s1 (by linarith only [hU, hV]) c2
    linear_combination this + 2 * g0 + 2 * a * w * (a - s1) ^ 2 * hw
  · have := opp (-s1) (by linarith only [hU, hV]) (by linarith only [c1])
    linear_combination this + 2 * g0 + 2 * a * w * (a + s1) ^ 2 * hw
  · have := same (-s2) (by linarith only [hU, hV])
    linear_combination this + 2 * g0 + 4 * g1 + (2 * a ^ 3 * w - 2 * a * w * s1 ^ 2) * hw

/-- The two forms at the loads determine the quadratic form. -/
theorem forms {W1 W2 Y1 Y2 K p q c x y : ℝ} (hK : K = W1 * Y1 + W2 * Y2) (K0 : 0 < K) (hx : x = W2 ^ 2 * p + 2 * W2 * Y1 * c + Y1 ^ 2 * q)
    (hy : y = W1 ^ 2 * p - 2 * W1 * Y2 * c + Y2 ^ 2 * q) :
    W1 * W2 * p = W1 * Y2 / K * x + W2 * Y1 / K * y - Y1 * Y2 * q ∧
      2 * (W1 * W2) * c = W1 ^ 2 / K * x - W2 ^ 2 / K * y - (W1 * Y1 - W2 * Y2) * q := by
  constructor
  · field_simp; rw [hx, hy, hK]; ring
  · field_simp; rw [hx, hy, hK]; ring

/-- The balance: the rows of the two tops `(± a √2, a)` and of the two corners `(± √2, -1)`. -/
theorem balance {a w W1 W2 Y1 Y2 K p q c x y e11 e12 e21 e22 τ1 τ2 G : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K)
    (hx : x = W2 ^ 2 * p + 2 * W2 * Y1 * c + Y1 ^ 2 * q) (hy : y = W1 ^ 2 * p - 2 * W1 * Y2 * c + Y2 ^ 2 * q)
    (h11 : 2 * e11 + e11 ^ 2 + e12 ^ 2 = p) (h22 : 2 * e22 + e21 ^ 2 + e22 ^ 2 = q)
    (hG : G = (1 + a) * K - 2 * (a * w) * (Y1 * Y2))
    (R1 : W2 * (a * w * e11 + a * e12 + τ1) + Y1 * (a * w * e21 + a * e22 + τ2) ≤ 0)
    (R2 : -W1 * (-(a * w) * e11 + a * e12 + τ1) + Y2 * (-(a * w) * e21 + a * e22 + τ2) ≤ 0)
    (R3 : e22 + w * |e21| ≤ τ2) :
    2 * (a * w) * (W1 * Y2 / K) * x + 2 * (a * w) * (W2 * Y1 / K) * y + G * q + |e21| ≤ 2 * (e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2) := by
  obtain ⟨K0, K1, K2⟩ := S.K_bd
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  obtain ⟨F1, -⟩ := forms hK (by linarith only [K0]) hx hy
  have t1 := mul_le_mul_of_nonneg_left R1 (by linarith only [W10] : 0 ≤ W1)
  have t2 := mul_le_mul_of_nonneg_left R2 (by linarith only [W20] : 0 ≤ W2)
  have t3 := mul_le_mul_of_nonneg_left R3 (by linarith only [K0] : 0 ≤ K)
  have sum : 2 * (a * w) * (W1 * W2) * (2 * e11) + (1 + a) * K * (2 * e22) + 2 * (K * w) * |e21| + 2 * (a * w) * (W1 * Y1 - W2 * Y2) * e21 ≤ 0 := by
    rw [hK] at t3 ⊢
    linear_combination 2 * t1 + 2 * t2 + 2 * t3
  obtain ⟨m0, m1⟩ := mulb W10 W11 W20 W21 (by norm_num) (by norm_num)
  obtain ⟨m2, m3⟩ := mulb b0 b1 m0 m1 (by norm_num) (by norm_num)
  obtain ⟨m4, m5⟩ := mulb (by linarith only [a0] : 1.5 ≤ 1 + a) (by linarith only [a1] : 1 + a ≤ 1.5774) K0 K1 (by norm_num) (by norm_num)
  obtain ⟨m6, m7⟩ := mulb K0 K1 w0 w1 (by norm_num) (by norm_num)
  have n1 : |2 * (a * w) * (W1 * Y1 - W2 * Y2) * e21| ≤ 0.01 * |e21| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (by linarith only [b0] : 0 ≤ 2 * (a * w))]
    have := mul_le_mul (by linarith only [b1] : 2 * (a * w) ≤ 2) K2 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have n1' := (abs_le.1 n1).1
  have n2 := mul_le_mul_of_nonneg_right m6 (abs_nonneg e21)
  have n3 := mul_le_mul_of_nonneg_right m3 (add_nonneg (sq_nonneg e11) (sq_nonneg e12))
  have n4 := mul_le_mul_of_nonneg_right m5 (add_nonneg (sq_nonneg e21) (sq_nonneg e22))
  have n5 := sq_nonneg e11
  have n6 := sq_nonneg e12
  have n7 := sq_nonneg e21
  have n8 := sq_nonneg e22
  have n9 := abs_nonneg e21
  have id : 2 * (a * w) * (W1 * Y2 / K) * x + 2 * (a * w) * (W2 * Y1 / K) * y + G * q = 2 * (a * w) * (W1 * W2) * (2 * e11)
      + (1 + a) * K * (2 * e22) + 2 * (a * w * (W1 * W2) * (e11 ^ 2 + e12 ^ 2)) + (1 + a) * K * (e21 ^ 2 + e22 ^ 2) := by
    rw [hG]
    linear_combination (-2 * (a * w)) * F1 - 2 * (a * w) * (W1 * W2) * h11 - (1 + a) * K * h22
  rw [id]
  linarith only [sum, n1', n2, n3, n4, n5, n6, n7, n8, n9]

/-- The upper edge: the height `s₂` of the outer edge above its middle is not smaller. -/
theorem height {w s2 t2 e21 e22 τ2 : ℝ} (w0 : 1.414 ≤ w) (b2 : |s2| ≤ 1 / 1000000) (b3 : |t2| ≤ 1 / 1000000)
    (h22 : 2 * e22 + e21 ^ 2 + e22 ^ 2 = s2 ^ 2 - t2 ^ 2) (R3 : e22 + w * |e21| ≤ τ2) (R6 : e22 + τ2 + w * |t2| ≤ w * |s2|) :
    -(1 / 100000) * (e21 ^ 2 + e22 ^ 2) ≤ s2 ^ 2 - t2 ^ 2 := by
  have p1 := sq_abs s2
  have p2 := sq_abs t2
  have q1 := abs_nonneg s2
  have q2 := abs_nonneg t2
  have q3 : 0 ≤ w * |e21| := mul_nonneg (by linarith only [w0]) (abs_nonneg _)
  rw [← p1, ← p2] at h22 ⊢
  generalize |s2| = s at *
  generalize |t2| = t at *
  have e0 : 0 ≤ e21 ^ 2 + e22 ^ 2 := by positivity
  rcases le_total t s with h | h
  · nlinarith only [w0, R3, q3, b2, q1, b3, q2, h22, R6]
  · have h3 : (t - s) * (w - (s + t)) ≤ e21 ^ 2 + e22 ^ 2 := by linarith only [R3, q3, h22, R6]
    have h4 : (t - s) * 1 ≤ (t - s) * (w - (s + t)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith only [h])
    have h5 : (t - s) * (s + t) ≤ (e21 ^ 2 + e22 ^ 2) * (1 / 100000) := mul_le_mul (by linarith only [R3, q3, h22, R6, h4])
      (by linarith only [b2, b3]) (by linarith only [q1, q2]) e0
    linarith only [h5]

/-- The coefficient of `q` in `top`. -/
theorem top_q {a w W1 W2 Y1 Y2 K Q B : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K) (hQ : Q = W1 * Y1 + K + a * (W2 * Y2))
    (hB : B = Q - a * w * (Y1 * Y2) - (1 - a) * (W1 * Y1 - W2 * Y2)) : 0 ≤ B ∧ B ≤ 2 := by
  obtain ⟨K0, K1, K2⟩ := S.K_bd
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  obtain ⟨r0, r1⟩ := mulb W10 W11 Y10 Y11 (by norm_num) (by norm_num)
  obtain ⟨r2, r3⟩ := mulb W20 W21 Y20 Y21 (by norm_num) (by norm_num)
  obtain ⟨r4, r5⟩ := mulb a0 a1 r2 r3 (by norm_num) (by norm_num)
  obtain ⟨n1, n2⟩ := abs_le.1 K2
  obtain ⟨i0, i1⟩ := mulb Y10 Y11 Y20 Y21 (by norm_num) (by norm_num)
  obtain ⟨i2, i3⟩ := mulb b0 b1 i0 i1 (by norm_num) (by norm_num)
  have i4 : (1 - a) * (W1 * Y1 - W2 * Y2) ≤ 0.5 * 0.001 :=
    (mul_le_mul_of_nonneg_left n2 (by linarith only [a1])).trans (mul_le_mul_of_nonneg_right (by linarith only [a0]) (by norm_num))
  have i5 : (1 - a) * (-0.001) ≤ (1 - a) * (W1 * Y1 - W2 * Y2) := mul_le_mul_of_nonneg_left (by linarith only [n1])
    (by linarith only [a1])
  rw [hB, hQ]
  constructor <;> linarith only [K0, r0, r4, i3, i4, K1, a0, r1, r5, i2, i5]

theorem top_x {a w W1 W2 Y1 Y2 K : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K) :
    |((1 - a) * W1 ^ 2 + a * w * (W1 * Y2)) / K| ≤ 2 := by
  obtain ⟨K0, K1, -⟩ := S.K_bd
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  have Kp : 0 < K := by linarith only [K0]
  obtain ⟨i0, i1⟩ := mulb W10 W11 Y20 Y21 (by norm_num) (by norm_num)
  obtain ⟨i2, i3⟩ := mulb b0 b1 i0 i1 (by norm_num) (by norm_num)
  obtain ⟨i4, i5⟩ := mulb W10 W11 W10 W11 (by norm_num) (by norm_num)
  obtain ⟨i6, i7⟩ := mulb (by linarith only [K1, a1, Kp] : 0.42 ≤ 1 - a) (by linarith only [a0] : 1 - a ≤ 0.5) i4 i5 (by norm_num)
    (by norm_num)
  rw [abs_div, abs_of_pos Kp, div_le_iff₀ Kp, abs_le, sq]
  constructor <;> linarith only [Kp, i2, i6, K0, i3, i7]

theorem top_y {a w W1 W2 Y1 Y2 K : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K) :
    |(-(1 - a) * W2 ^ 2 + a * w * (W2 * Y1)) / K| ≤ 2 := by
  obtain ⟨K0, K1, -⟩ := S.K_bd
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  have Kp : 0 < K := by linarith only [K0]
  obtain ⟨i0, i1⟩ := mulb W20 W21 Y10 Y11 (by norm_num) (by norm_num)
  obtain ⟨i2, i3⟩ := mulb b0 b1 i0 i1 (by norm_num) (by norm_num)
  obtain ⟨i4, i5⟩ := mulb W20 W21 W20 W21 (by norm_num) (by norm_num)
  obtain ⟨i6, i7⟩ := mulb (by linarith only [a1] : 0.42 ≤ 1 - a) (by linarith only [a0] : 1 - a ≤ 0.5) i4 i5 (by norm_num)
    (by norm_num)
  rw [abs_div, abs_of_pos Kp, div_le_iff₀ Kp, abs_le, sq]
  constructor <;> linarith only [K1, Kp, i2, i7, K0, i3, i6]

/-- The top: the outer tilt, seen along an edge, is almost not smaller than the inner tilt. -/
theorem top {a w W1 W2 Y1 Y2 K p q c x y e11 e12 e21 e22 τ1 τ2 U U' : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K)
    (hx : x = W2 ^ 2 * p + 2 * W2 * Y1 * c + Y1 ^ 2 * q) (hy : y = W1 ^ 2 * p - 2 * W1 * Y2 * c + Y2 ^ 2 * q)
    (h11 : 2 * e11 + e11 ^ 2 + e12 ^ 2 = p) (h22 : 2 * e22 + e21 ^ 2 + e22 ^ 2 = q) (h12 : e12 + e21 + e11 * e21 + e12 * e22 = c)
    (hq : -(1 / 100000) * (e21 ^ 2 + e22 ^ 2) ≤ q)
    (R2 : -W1 * (-(a * w) * e11 + a * e12 + τ1) + Y2 * (-(a * w) * e21 + a * e22 + τ2) ≤ 0)
    (R3 : e22 + w * |e21| ≤ τ2) (R4 : W2 * (e12 + τ1) + Y1 * (e22 + τ2) + w * U' ≤ w * U) :
    -(2 * |x| + 2 * |y| + 3 * (e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2)) ≤ 2 * (W1 * w) * (U - U') := by
  have S' := S
  obtain ⟨K0, K1, K2⟩ := S.K_bd
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  have Kp : 0 < K := by linarith only [K0]
  obtain ⟨F1, F2⟩ := forms hK Kp hx hy
  have t1 := mul_le_mul_of_nonneg_left R4 (by linarith only [W10] : 0 ≤ W1)
  have t2 := mul_le_mul_of_nonneg_left R2 (by linarith only [W20] : 0 ≤ W2)
  have t3 := mul_le_mul_of_nonneg_left R3 (by linarith only [Kp] : 0 ≤ K)
  obtain ⟨m0, m1⟩ := mulb W10 W11 W20 W21 (by norm_num) (by norm_num)
  obtain ⟨m2, m3⟩ := mulb b0 b1 m0 m1 (by norm_num) (by norm_num)
  obtain ⟨m6, m7⟩ := mulb K0 K1 w0 w1 (by norm_num) (by norm_num)
  obtain ⟨r0, r1⟩ := mulb W10 W11 Y10 Y11 (by norm_num) (by norm_num)
  obtain ⟨r2, r3⟩ := mulb W20 W21 Y20 Y21 (by norm_num) (by norm_num)
  obtain ⟨r4, r5⟩ := mulb a0 a1 r2 r3 (by norm_num) (by norm_num)
  obtain ⟨r6, r7⟩ := mulb b0 b1 r2 r3 (by norm_num) (by norm_num)
  obtain ⟨r8, r9⟩ := mulb (by linarith only [K1, a1, Kp] : 0.42 ≤ 1 - a) (by linarith only [a0] : 1 - a ≤ 0.5) m0 m1 (by norm_num)
    (by norm_num)
  obtain ⟨n1, n2⟩ := abs_le.1 K2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = W1 * Y1 + K + a * (W2 * Y2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Q - a * w * (Y1 * Y2) - (1 - a) * (W1 * Y1 - W2 * Y2) := ⟨_, rfl⟩
  obtain ⟨B0, B1⟩ := top_q S' hQ hB
  have cx := top_x S'
  have cy := top_y S'
  have lx : -(2 * |x|) ≤ ((1 - a) * W1 ^ 2 + a * w * (W1 * Y2)) / K * x := by
    have := mul_le_mul_of_nonneg_right cx (abs_nonneg x)
    rw [← abs_mul] at this
    exact (abs_le.1 this).1
  have ly : -(2 * |y|) ≤ (-(1 - a) * W2 ^ 2 + a * w * (W2 * Y1)) / K * y := by
    have := mul_le_mul_of_nonneg_right cy (abs_nonneg y)
    rw [← abs_mul] at this
    exact (abs_le.1 this).1
  have low : 2 * ((1 - a) * (W1 * W2)) * e12 + a * w * (W1 * W2) * (2 * e11) + Q * (2 * e22) + 2 * (K * w) * |e21|
      - 2 * (a * w * (W2 * Y2)) * e21 ≤ 2 * (W1 * w) * (U - U') := by
    rw [hQ]
    rw [hK] at t3 ⊢
    linear_combination 2 * t1 + 2 * t2 + 2 * t3
  have id : 2 * ((1 - a) * (W1 * W2)) * e12 + a * w * (W1 * W2) * (2 * e11) + Q * (2 * e22) =
      ((1 - a) * W1 ^ 2 + a * w * (W1 * Y2)) / K * x + (-(1 - a) * W2 ^ 2 + a * w * (W2 * Y1)) / K * y + B * q
      - 2 * ((1 - a) * (W1 * W2)) * e21 - 2 * ((1 - a) * (W1 * W2)) * (e11 * e21 + e12 * e22) - a * w * (W1 * W2) * (e11 ^ 2 + e12 ^ 2)
      - Q * (e21 ^ 2 + e22 ^ 2) := by
    rw [hB]
    linear_combination (a * w) * F1 + (1 - a) * F2 + 2 * ((1 - a) * (W1 * W2)) * h12 + a * w * (W1 * W2) * h11 + Q * h22
  rw [id] at low
  have z21 := le_abs_self e21
  have z0 := abs_nonneg e21
  have k1 : 2 * (a * w * (W2 * Y2)) * e21 + 2 * ((1 - a) * (W1 * W2)) * e21 ≤ 2 * (K * w) * |e21| := by
    have : (2 * (a * w * (W2 * Y2)) + 2 * ((1 - a) * (W1 * W2))) * e21 ≤ (2 * (K * w)) * |e21| :=
      (mul_le_mul_of_nonneg_left z21 (by linarith only [r6, r8])).trans (mul_le_mul_of_nonneg_right (by linarith only [m6, r7, r9]) z0)
    linarith only [this]
  have n5 := sq_nonneg e11
  have n6 := sq_nonneg e12
  have n7 := sq_nonneg e21
  have n8 := sq_nonneg e22
  have k2 : 2 * ((1 - a) * (W1 * W2)) * (e11 * e21 + e12 * e22) ≤ 0.2 * (e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2) := by
    have h1 : 2 * (e11 * e21 + e12 * e22) ≤ e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2 := by
      linarith only [sq_nonneg (e11 - e21), sq_nonneg (e12 - e22)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [r8] : 0 ≤ (1 - a) * (W1 * W2))
    have h3 := mul_le_mul_of_nonneg_right (by linarith only [r9] : (1 - a) * (W1 * W2) ≤ 0.2)
      (by linarith only [n5, n6, n7, n8] : 0 ≤ e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2)
    linarith only [h2, h3]
  have k3 := mul_le_mul_of_nonneg_right m3 (add_nonneg n5 n6)
  have k4 := mul_le_mul_of_nonneg_right (by rw [hQ]; linarith only [K1, Kp, r1, r5] : Q ≤ 1.6) (add_nonneg n7 n8)
  have k5 : -(0.1 * (e21 ^ 2 + e22 ^ 2)) ≤ B * q := by
    have h1 := mul_le_mul_of_nonneg_left hq B0
    have h2 := mul_le_mul_of_nonneg_right B1 (by linarith only [n7, n8] : 0 ≤ (1 / 100000) * (e21 ^ 2 + e22 ^ 2))
    linarith only [n7, n8, h1, h2]
  linarith

/-- From the tilts to their squares. -/
theorem square {W1 w x y U U' e : ℝ} (hW : 0.42 ≤ W1) (hw : 1.414 ≤ w) (hx : x = U ^ 2 - U' ^ 2) (hU : 0 ≤ U) (hU' : 0 ≤ U') (bU : U ≤ 1 / 100000)
    (bU' : U' ≤ 1 / 100000) (he : 0 ≤ e) (h : -(2 * |x| + 2 * |y| + 3 * e) ≤ 2 * (W1 * w) * (U - U')) :
    -(1 / 10000) * (|x| + |y| + e) ≤ x := by
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  rcases le_total U' U with g | g
  · have : 0 ≤ x := by rw [hx]; nlinarith only [hU, hU', g]
    linarith only [he, hx0, hy0, this]
  · have h1 : 1 ≤ 2 * (W1 * w) := by nlinarith only [hW, hw]
    have h2 : 1 * (U' - U) ≤ 2 * (W1 * w) * (U' - U) := mul_le_mul_of_nonneg_right h1 (by linarith only [g])
    have h3 : (U' - U) * (U + U') ≤ (2 * |x| + 2 * |y| + 3 * e) * (2 / 100000) := mul_le_mul (by linarith only [h, h2])
      (by linarith only [bU, bU']) (by linarith only [hU, hU']) (by linarith only [he, hx0, hy0])
    rw [show (U' - U) * (U + U') = -x by rw [hx]; ring] at h3
    linarith only [he, hx0, hy0, h3]

/-- All entries of the motion are bounded by the rows. -/
theorem entries {a w W1 W2 Y1 Y2 K p q c x y e11 e12 e21 e22 : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K)
    (hx : x = W2 ^ 2 * p + 2 * W2 * Y1 * c + Y1 ^ 2 * q) (hy : y = W1 ^ 2 * p - 2 * W1 * Y2 * c + Y2 ^ 2 * q)
    (h11 : 2 * e11 + e11 ^ 2 + e12 ^ 2 = p) (h22 : 2 * e22 + e21 ^ 2 + e22 ^ 2 = q) (h12 : e12 + e21 + e11 * e21 + e12 * e22 = c)
    (b4 : |e11| ≤ 1 / 1000000) (b5 : |e12| ≤ 1 / 1000000) (b6 : |e21| ≤ 1 / 1000000) (b7 : |e22| ≤ 1 / 1000000) :
    |e11| + |e12| + |e21| + |e22| ≤ 10 * (|x| + |y| + |q| + |e21|) := by
  obtain ⟨K0, K1, K2⟩ := S.K_bd
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  have Kp : 0 < K := by linarith only [K0]
  obtain ⟨F1, F2⟩ := forms hK Kp hx hy
  obtain ⟨m0, m1⟩ := mulb W10 W11 W20 W21 (by norm_num) (by norm_num)
  have dv : ∀ s z : ℝ, 0 ≤ s → s ≤ 0.42 → |s / K * z| ≤ 0.8 * |z| := by
    intro s z s0 s1
    rw [abs_mul, abs_of_nonneg (div_nonneg s0 Kp.le)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg z)
    rw [div_le_iff₀ Kp]; linarith only [K0, Kp, s1]
  obtain ⟨i0, i1⟩ := mulb W10 W11 Y20 Y21 (by norm_num) (by norm_num)
  obtain ⟨i2, i3⟩ := mulb W20 W21 Y10 Y11 (by norm_num) (by norm_num)
  obtain ⟨i4, i5⟩ := mulb W10 W11 W10 W11 (by norm_num) (by norm_num)
  obtain ⟨i6, i7⟩ := mulb W20 W21 W20 W21 (by norm_num) (by norm_num)
  obtain ⟨i8, i9⟩ := mulb Y10 Y11 Y20 Y21 (by norm_num) (by norm_num)
  have d1 := dv (W1 * Y2) x (by linarith only [i0]) (by linarith only [K1, Kp, i1])
  have d2 := dv (W2 * Y1) y (by linarith only [i2]) (by linarith only [K1, Kp, i3])
  have d3 := dv (W1 ^ 2) x (by rw [sq]; linarith only [i4]) (by rw [sq]; linarith only [K1, Kp, i5])
  have d4 := dv (W2 ^ 2) y (by rw [sq]; linarith only [i6]) (by rw [sq]; linarith only [K1, Kp, i7])
  have d5 : |Y1 * Y2 * q| ≤ 0.7 * |q| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [i8] : 0 ≤ Y1 * Y2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [K1, Kp, i9]) (abs_nonneg _)
  have d6 : |(W1 * Y1 - W2 * Y2) * q| ≤ 0.001 * |q| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right K2 (abs_nonneg _)
  have xp := abs_nonneg x
  have yp := abs_nonneg y
  have qp := abs_nonneg q
  have pp : 0.17 * |p| ≤ 0.8 * |x| + 0.8 * |y| + 0.7 * |q| := by
    have h1 : 0.17 * |p| ≤ |W1 * W2 * p| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [m0] : 0 ≤ W1 * W2)]
      exact mul_le_mul_of_nonneg_right (by linarith only [m0]) (abs_nonneg _)
    refine h1.trans ?_
    rw [F1, abs_le]
    obtain ⟨k1, k2⟩ := abs_le.1 d1
    obtain ⟨k3, k4⟩ := abs_le.1 d2
    obtain ⟨k5, k6⟩ := abs_le.1 d5
    constructor <;> linarith only [k1, k3, k6, k2, k4, k5]
  have cc : 0.34 * |c| ≤ 0.8 * |x| + 0.8 * |y| + 0.001 * |q| := by
    have h1 : 0.34 * |c| ≤ |2 * (W1 * W2) * c| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [m0] : 0 ≤ 2 * (W1 * W2))]
      exact mul_le_mul_of_nonneg_right (by linarith only [m0]) (abs_nonneg _)
    refine h1.trans ?_
    rw [F2, abs_le]
    obtain ⟨k1, k2⟩ := abs_le.1 d3
    obtain ⟨k3, k4⟩ := abs_le.1 d4
    obtain ⟨k5, k6⟩ := abs_le.1 d6
    constructor <;> linarith only [k1, k4, k6, k2, k3, k5]
  have pr : ∀ s t : ℝ, |s| ≤ 1 / 1000000 → |s * t| ≤ 1 / 1000000 * |t| := by
    intro s t hs; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have c11 := abs_le.1 (pr e11 e11 b4)
  have c12 := abs_le.1 (pr e12 e12 b5)
  have c21 := abs_le.1 (pr e21 e21 b6)
  have c22 := abs_le.1 (pr e22 e22 b7)
  have c13 := abs_le.1 (pr e11 e21 b4)
  have c24 := abs_le.1 (pr e12 e22 b5)
  have np := abs_le.1 (le_refl |p|)
  have nq := abs_le.1 (le_refl |q|)
  have nc := abs_le.1 (le_refl |c|)
  have n21 := abs_le.1 (le_refl |e21|)
  have v11 : 2 * |e11| ≤ |p| + 1 / 1000000 * |e11| + 1 / 1000000 * |e12| := by
    have : |2 * e11| ≤ |p| + 1 / 1000000 * |e11| + 1 / 1000000 * |e12| := by
      rw [abs_le]; constructor <;> linarith [c11.1, c11.2, c12.1, c12.2, np.1, np.2]
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have v22 : 2 * |e22| ≤ |q| + 1 / 1000000 * |e21| + 1 / 1000000 * |e22| := by
    have : |2 * e22| ≤ |q| + 1 / 1000000 * |e21| + 1 / 1000000 * |e22| := by
      rw [abs_le]; constructor <;> linarith [c21.1, c21.2, c22.1, c22.2, nq.1, nq.2]
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  have v12 : |e12| ≤ |c| + |e21| + 1 / 1000000 * |e21| + 1 / 1000000 * |e22| := by
    rw [abs_le]; constructor <;> linarith [c13.1, c13.2, c24.1, c24.2, nc.1, nc.2, n21.1, n21.2]
  have z1 := abs_nonneg e11
  have z2 := abs_nonneg e12
  have z3 := abs_nonneg e21
  have z4 := abs_nonneg e22
  linarith

/-- The end of the estimate. `D` is the sum of the two outer tilts. -/
theorem finish {A1 A2 G D x y q z S e : ℝ} (hA1 : 0.4 ≤ A1) (hA1' : A1 ≤ 2) (hA2 : 0.4 ≤ A2) (hA2' : A2 ≤ 2) (hG : 0.4 * D ≤ G) (hG' : G ≤ 2) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hz' : z ≤ 1 / 1000000) (bx : |x| ≤ 1 / 1000000) (by' : |y| ≤ 1 / 1000000) (he : 0 ≤ e) (heS : e ≤ S ^ 2) (he1 : e ≤ 1) (hS0 : 0 ≤ S)
    (hS : S ≤ 10 * (|x| + |y| + |q| + z)) (hq : -(1 / 100000) * e ≤ q) (hqD : q ≤ 1 / 1000000 * D)
    (h1 : -(1 / 10000) * (|x| + |y| + e) ≤ x) (h2 : -(1 / 10000) * (|x| + |y| + e) ≤ y)
    (hm : A1 * x + A2 * y + G * q + z ≤ 2 * e) : e = 0 := by
  have x0 := abs_nonneg x
  have y0 := abs_nonneg y
  obtain ⟨m, hm'⟩ : ∃ m, m = |x| + |y| + z := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm']; linarith only [hz, x0, y0]
  have m1 : m ≤ 3 / 1000000 := by rw [hm']; linarith only [hz', bx, by']
  have mm : m ^ 2 ≤ 3 / 1000000 * m := by rw [sq]; exact mul_le_mul_of_nonneg_right m1 m0
  -- the squares of the entries
  have s1 : e ≤ 200 * (m ^ 2 + q ^ 2) := by
    have : S ^ 2 ≤ (10 * (m + |q|)) ^ 2 := pow_le_pow_left₀ hS0 (by rw [hm']; linarith only [hS]) 2
    have h3 := sq_abs q
    linarith only [heS, this, h3, sq_nonneg (m - |q|)]
  -- a term with a sign
  have pos : ∀ {A u : ℝ}, 0.4 ≤ A → A ≤ 2 → -(1 / 10000) * (|x| + |y| + e) ≤ u → 0.4 * |u| - 1 / 1000 * (|x| + |y| + e) ≤ A * u := by
    intro A u hA hA' hu
    rcases le_total 0 u with g | g
    · rw [abs_of_nonneg g]
      have := mul_le_mul_of_nonneg_right hA g
      linarith only [he, x0, y0, this]
    · rw [abs_of_nonpos g]
      have := mul_le_mul_of_nonneg_right hA' (neg_nonneg.2 g)
      linarith only [he, x0, y0, hu, this]
  have p1 := pos hA1 hA1' h1
  have p2 := pos hA2 hA2' h2
  rcases le_total 0 q with g | g
  · have g1 := mul_le_mul_of_nonneg_right hG g
    have g2 := mul_le_mul_of_nonneg_right hqD g
    have g3 := mul_nonneg hD g
    linarith only [hz, he, hm, hm', mm, s1, p1, p2, g1, g2, g3]
  · have g1 := mul_le_mul_of_nonneg_right hG' (neg_nonneg.2 g)
    have g2 : q ^ 2 ≤ 1 / 100000 * e := by nlinarith only [hA1, hA1', hG, hG', hz, he, he1, hq, hqD, h1, hm, x0, y0, p1, p2]
    linarith

/-! ### The rows -/

theorem exists_sign (r : ℝ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * r := by
  rcases le_total 0 r with h | h
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

/-- The normal of the edge between the top `5` of a pyramid and the higher end of the upper edge. -/
theorem dir1 {a W1 W2 Y1 Y2 K s1 s2 U : ℝ} (S : Sizes a √2 W1 W2 Y1 Y2 K) (hN : W2 * (a * √2) + Y1 * a = Y1 + √2 * U)
    (h1 : W2 * s1 + Y1 * s2 ≤ U) (h2 : -(W2 * s1 + Y1 * s2) ≤ U) (hU : 0 ≤ U) (j : Fin 8) :
    W2 * (turned a j 0 + s1 * turned a j 2) + Y1 * (turned a j 1 + s2 * turned a j 2) ≤ W2 * (a * √2) + Y1 * a := by
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  obtain ⟨p0, p1⟩ := mulb W20 W21 w0 w1 (by norm_num) (by norm_num)
  obtain ⟨p2, p3⟩ := mulb W20 W21 b0 b1 (by norm_num) (by norm_num)
  obtain ⟨p4, p5⟩ := mulb a0 a1 Y10 Y11 (by norm_num) (by norm_num)
  have k1 := mul_le_mul_of_nonneg_left h1 (by linarith only [w0] : 0 ≤ √2)
  have k2 := mul_le_mul_of_nonneg_left h2 (by linarith only [w0] : 0 ≤ √2)
  have k3 := mul_le_mul_of_nonneg_left h1 (by linarith only [b0] : 0 ≤ a * √2)
  have k4 := mul_le_mul_of_nonneg_left h2 (by linarith only [b0] : 0 ≤ a * √2)
  have k5 : a * √2 * U ≤ √2 * U := mul_le_mul_of_nonneg_right (by linarith only [w0, b1]) hU
  fin_cases j <;> simp [turned] <;> linarith only [hN, k1, Y10, p0, k2, p1, p4, k4, k5, p2, k3]

/-- The other edge. -/
theorem dir2 {a W1 W2 Y1 Y2 K s1 s2 V : ℝ} (S : Sizes a √2 W1 W2 Y1 Y2 K) (hN : W1 * (a * √2) + Y2 * a = Y2 + √2 * V)
    (h1 : -W1 * s1 + Y2 * s2 ≤ V) (h2 : -(-W1 * s1 + Y2 * s2) ≤ V) (hV : 0 ≤ V) (j : Fin 8) :
    -W1 * (turned a j 0 + s1 * turned a j 2) + Y2 * (turned a j 1 + s2 * turned a j 2) ≤ W1 * (a * √2) + Y2 * a := by
  obtain ⟨a0, a1, w0, w1, b0, b1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, hK, dW, dY⟩ := S
  obtain ⟨p0, p1⟩ := mulb W10 W11 w0 w1 (by norm_num) (by norm_num)
  obtain ⟨p2, p3⟩ := mulb W10 W11 b0 b1 (by norm_num) (by norm_num)
  obtain ⟨p4, p5⟩ := mulb a0 a1 Y20 Y21 (by norm_num) (by norm_num)
  have k1 := mul_le_mul_of_nonneg_left h1 (by linarith only [w0] : 0 ≤ √2)
  have k2 := mul_le_mul_of_nonneg_left h2 (by linarith only [w0] : 0 ≤ √2)
  have k3 := mul_le_mul_of_nonneg_left h1 (by linarith only [b0] : 0 ≤ a * √2)
  have k4 := mul_le_mul_of_nonneg_left h2 (by linarith only [b0] : 0 ≤ a * √2)
  have k5 : a * √2 * V ≤ √2 * V := mul_le_mul_of_nonneg_right (by linarith only [w0, b1]) hV
  fin_cases j <;> simp [turned] <;> linarith only [hN, k1, Y20, p1, k2, p0, p4, k4, k5, p2, k3]

/-- The oblique shadow, along the mirror plane, of an inner point, in the direction `m`. -/
def inn (m0 m1 e11 e12 e21 e22 τ1 τ2 t1 t2 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  m0 * (τ1 + (1 + e11) * x 0 + e12 * x 1 + t1 * x 2) + m1 * (τ2 + e21 * x 0 + (1 + e22) * x 1 + t2 * x 2)

/-- The six rows. -/
theorem rows6 {a W1 W2 Y1 Y2 K s1 s2 t1 t2 e11 e12 e21 e22 τ1 τ2 U V : ℝ} (S : Sizes a √2 W1 W2 Y1 Y2 K)
    (hN : W2 * (a * √2) + Y1 * a = Y1 + √2 * U) (h1 : W2 * s1 + Y1 * s2 ≤ U) (h2 : -(W2 * s1 + Y1 * s2) ≤ U) (hU : 0 ≤ U)
    (hN' : W1 * (a * √2) + Y2 * a = Y2 + √2 * V) (h1' : -W1 * s1 + Y2 * s2 ≤ V) (h2' : -(-W1 * s1 + Y2 * s2) ≤ V) (hV : 0 ≤ V)
    (b2 : |s2| ≤ 1 / 1000000)
    (F : ∀ m0 m1 : ℝ, ∀ i, ∃ j, inn m0 m1 e11 e12 e21 e22 τ1 τ2 t1 t2 (turned a i) ≤
      m0 * (turned a j 0 + s1 * turned a j 2) + m1 * (turned a j 1 + s2 * turned a j 2)) :
    W2 * (a * √2 * e11 + a * e12 + τ1) + Y1 * (a * √2 * e21 + a * e22 + τ2) ≤ 0 ∧
    -W1 * (-(a * √2) * e11 + a * e12 + τ1) + Y2 * (-(a * √2) * e21 + a * e22 + τ2) ≤ 0 ∧
    e22 + √2 * |e21| ≤ τ2 ∧
    W2 * (e12 + τ1) + Y1 * (e22 + τ2) + √2 * |W2 * t1 + Y1 * t2| ≤ √2 * U ∧
    -W1 * (e12 + τ1) + Y2 * (e22 + τ2) + √2 * |-W1 * t1 + Y2 * t2| ≤ √2 * V ∧
    e22 + τ2 + √2 * |t2| ≤ √2 * |s2| := by
  have G1 : ∀ i, inn W2 Y1 e11 e12 e21 e22 τ1 τ2 t1 t2 (turned a i) ≤ W2 * (a * √2) + Y1 * a := fun i => by
    obtain ⟨j, hj⟩ := F W2 Y1 i
    exact hj.trans (dir1 S hN h1 h2 hU j)
  have G2 : ∀ i, inn (-W1) Y2 e11 e12 e21 e22 τ1 τ2 t1 t2 (turned a i) ≤ W1 * (a * √2) + Y2 * a := fun i => by
    obtain ⟨j, hj⟩ := F (-W1) Y2 i
    exact hj.trans (dir2 S hN' h1' h2' hV j)
  obtain ⟨a0, a1, w0, w1, b0, b1, -⟩ := S
  obtain ⟨c1, c2⟩ := abs_le.1 (le_refl |s2|)
  have q0 := abs_nonneg s2
  have k1 := mul_le_mul_of_nonneg_left c1 (by linarith only [w0] : 0 ≤ √2)
  have k2 := mul_le_mul_of_nonneg_left c2 (by linarith only [w0] : 0 ≤ √2)
  have k3 := mul_le_mul_of_nonneg_left c1 (by linarith only [b0] : 0 ≤ a * √2)
  have k4 := mul_le_mul_of_nonneg_left c2 (by linarith only [b0] : 0 ≤ a * √2)
  have k5 : a * √2 * |s2| ≤ √2 * |s2| := mul_le_mul_of_nonneg_right (by linarith only [w0, b1]) q0
  have k6 : √2 * |s2| ≤ 1.415 * (1 / 1000000) := mul_le_mul w1 b2 q0 (by norm_num)
  have k7 : 0 ≤ √2 * |s2| := mul_nonneg (by linarith only [w0]) q0
  have G3 : ∀ i, inn 0 (-1) e11 e12 e21 e22 τ1 τ2 t1 t2 (turned a i) ≤ 1 := fun i => by
    obtain ⟨j, hj⟩ := F 0 (-1) i
    refine hj.trans ?_
    fin_cases j <;> simp [turned] <;> linarith only [k1, k6, k2, a1, k4, k5, a0, k3]
  have G4 : ∀ i, inn 0 1 e11 e12 e21 e22 τ1 τ2 t1 t2 (turned a i) ≤ 1 + √2 * |s2| := fun i => by
    obtain ⟨j, hj⟩ := F 0 1 i
    refine hj.trans ?_
    fin_cases j <;> simp [turned] <;> linarith only [k2, k1, a0, k3, k5, a1, k4]
  have w' : ∀ {r c : ℝ}, √2 * r ≤ c → -(√2 * r) ≤ c → √2 * |r| ≤ c := by
    intro r c h h'
    rw [← abs_of_nonneg (by linarith only [w0] : 0 ≤ √2), ← abs_mul]
    exact abs_le.2 ⟨by linarith only [h'], h⟩
  have r5 := G1 5
  have r6 := G2 6
  have r1 := G3 1
  have r2 := G3 2
  have r0 := G1 0
  have r3 := G1 3
  have r0' := G2 0
  have r3' := G2 3
  have g0 := G4 0
  have g3 := G4 3
  simp [inn, turned] at r5 r6 r1 r2 r0 r3 r0' r3' g0 g3
  refine ⟨by linarith only [r5], by linarith only [r6], ?_, ?_, ?_, ?_⟩
  · have := w' (r := e21) (c := τ2 - e22) (by linarith only [r1]) (by linarith only [r2])
    linarith only [this]
  · have := w' (r := W2 * t1 + Y1 * t2) (c := √2 * U - (W2 * (e12 + τ1) + Y1 * (e22 + τ2))) (by linarith only [hN, r0])
      (by linarith only [hN, r3])
    linarith only [this]
  · have := w' (r := -W1 * t1 + Y2 * t2) (c := √2 * V - (-W1 * (e12 + τ1) + Y2 * (e22 + τ2))) (by linarith only [hN', r0'])
      (by linarith only [hN', r3'])
    linarith only [this]
  · have := w' (r := t2) (c := √2 * |s2| - (e22 + τ2)) (by linarith only [g0]) (by linarith only [g3])
    linarith only [this]

/-- The weights of the two rows at the tops. -/
theorem weight {a w K W Y : ℝ} (c0 : 0.707 ≤ a * w) (c1 : a * w ≤ 0.8171) (K0 : 0.588 ≤ K) (K1 : K ≤ 0.8364) (h1 : 0.42 ≤ W) (h2 : W ≤ 0.51)
    (h3 : 0.70 ≤ Y) (h4 : Y ≤ 0.82) : 0.4 ≤ 2 * (a * w) * (W * Y / K) ∧ 2 * (a * w) * (W * Y / K) ≤ 2 := by
  have Kp : 0 < K := by linarith only [K0]
  obtain ⟨i0, i1⟩ := mulb h1 h2 h3 h4 (by norm_num) (by norm_num)
  have j0 : 0.35 ≤ W * Y / K := by rw [le_div_iff₀ Kp]; linarith only [K1, Kp, i0]
  have j1 : W * Y / K ≤ 0.72 := by rw [div_le_iff₀ Kp]; linarith only [K0, Kp, i1]
  obtain ⟨i2, i3⟩ := mulb c0 c1 j0 j1 (by norm_num) (by norm_num)
  constructor <;> linarith only [i2, K1, Kp, i3]

theorem sq_sub {u v : ℝ} (h1 : 0 ≤ u) (h2 : 0 ≤ v) (h3 : u ≤ 1 / 100000) (h4 : v ≤ 1 / 100000) : |u ^ 2 - v ^ 2| ≤ 1 / 1000000 := by
  have h5 := mul_le_mul h3 h3 h1 (by norm_num)
  have h6 := mul_le_mul h4 h4 h2 (by norm_num)
  have h7 := sq_nonneg u
  have h8 := sq_nonneg v
  rw [abs_le]; constructor <;> linarith

theorem sum_sq (p q r s : ℝ) : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ≤ (|p| + |q| + |r| + |s|) ^ 2 := by
  rw [← sq_abs p, ← sq_abs q, ← sq_abs r, ← sq_abs s]
  have z1 := abs_nonneg p
  have z2 := abs_nonneg q
  have z3 := abs_nonneg r
  have z4 := abs_nonneg s
  have p1 := mul_nonneg z1 z2
  have p2 := mul_nonneg z1 z3
  have p3 := mul_nonneg z1 z4
  have p4 := mul_nonneg z2 z3
  have p5 := mul_nonneg z2 z4
  have p6 := mul_nonneg z3 z4
  linarith

theorem small_sq {p q r s : ℝ} (hp : |p| ≤ 1 / 1000000) (hq : |q| ≤ 1 / 1000000) (hr : |r| ≤ 1 / 1000000) (hs : |s| ≤ 1 / 1000000) :
    p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ≤ 1 := by
  have sm : ∀ r : ℝ, |r| ≤ 1 / 1000000 → r ^ 2 ≤ 1 / 4 := by
    intro r hr
    obtain ⟨g1, g2⟩ := abs_le.1 hr
    nlinarith only [g1, g2]
  linarith only [sm _ hp, sm _ hq, sm _ hr, sm _ hs]

theorem zero_of_sq {p q r s : ℝ} (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 0) : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have n1 := sq_nonneg p
  have n2 := sq_nonneg q
  have n3 := sq_nonneg r
  have n4 := sq_nonneg s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)) <;> linarith

/-- A translation that satisfies the rows is zero. -/
theorem shift {W1 W2 Y1 Y2 τ1 τ2 : ℝ} (h1 : 0 < W1) (h2 : 0 < W2) (h3 : 0 < Y1) (h4 : 0 < Y2) (R1 : W2 * τ1 + Y1 * τ2 ≤ 0)
    (R2 : -W1 * τ1 + Y2 * τ2 ≤ 0) (R3 : 0 ≤ τ2) : τ1 = 0 ∧ τ2 = 0 := by
  have v1 := mul_nonneg h3.le R3
  have v2 := mul_nonneg h4.le R3
  have u1 : τ1 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [R1, v1] : W2 * τ1 ≤ 0) h2
  have u2 : 0 ≤ τ1 := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ W1 * τ1) h1
  obtain rfl : τ1 = 0 := le_antisymm u1 u2
  exact ⟨rfl, le_antisymm (nonpos_of_mul_nonpos_right (by linarith : Y1 * τ2 ≤ 0) h3) R3⟩

/-- The balance and the three signs together give `e = 0`. -/
theorem collect {a w W1 W2 Y1 Y2 K G U V U' V' x y s2 t2 z S e : ℝ} (H : Sizes a w W1 W2 Y1 Y2 K)
    (hx : x = U ^ 2 - U' ^ 2) (hy : y = V ^ 2 - V' ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU' : 0 ≤ U') (hV' : 0 ≤ V') (bU : U ≤ 1 / 100000) (bV : V ≤ 1 / 100000) (bU' : U' ≤ 1 / 100000)
    (bV' : V' ≤ 1 / 100000) (hs2 : |s2| ≤ U + V) (b2 : |s2| ≤ 1 / 1000000)
    (hG : G = (1 + a) * K - 2 * (a * w) * (Y1 * Y2)) (hG0 : 0.4 * (U + V) ≤ G) (hz : 0 ≤ z) (hz' : z ≤ 1 / 1000000)
    (he : 0 ≤ e) (heS : e ≤ S ^ 2) (he1 : e ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ 10 * (|x| + |y| + |s2 ^ 2 - t2 ^ 2| + z))
    (hq : -(1 / 100000) * e ≤ s2 ^ 2 - t2 ^ 2)
    (T1 : -(2 * |x| + 2 * |y| + 3 * e) ≤ 2 * (W1 * w) * (U - U')) (T2 : -(2 * |y| + 2 * |x| + 3 * e) ≤ 2 * (W2 * w) * (V - V'))
    (hm : 2 * (a * w) * (W1 * Y2 / K) * x + 2 * (a * w) * (W2 * Y1 / K) * y + G * (s2 ^ 2 - t2 ^ 2) + z ≤ 2 * e) : e = 0 := by
  obtain ⟨K0, K1, -⟩ := H.K_bd
  obtain ⟨a0, a1, w0, w1, c0, c1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, -⟩ := H
  obtain ⟨A1, A1'⟩ := weight c0 c1 K0 K1 W10 W11 Y20 Y21
  obtain ⟨A2, A2'⟩ := weight c0 c1 K0 K1 W20 W21 Y10 Y11
  have G1 : G ≤ 2 := by
    have h1 : (1 + a) * K ≤ 1.5774 * 0.8364 := mul_le_mul (by linarith only [a1]) K1 (by linarith only [K0]) (by norm_num)
    have h2 : 0 ≤ a * w * (Y1 * Y2) := mul_nonneg (by linarith only [c0]) (mul_nonneg (by linarith only [Y10]) (by linarith only [Y20]))
    rw [hG]; linarith only [h1, h2]
  have hqD : s2 ^ 2 - t2 ^ 2 ≤ 1 / 1000000 * (U + V) := by
    have h1 : |s2| * |s2| ≤ 1 / 1000000 * (U + V) := mul_le_mul b2 hs2 (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h1
    have h2 := sq_nonneg t2
    linarith only [h1, h2]
  have q1 := square W10 w0 hx hU hU' bU bU' he T1
  have q2 := square W20 w0 hy hV hV' bV bV' he T2
  have bx : |x| ≤ 1 / 1000000 := by rw [hx]; exact sq_sub hU hU' bU bU'
  have bY : |y| ≤ 1 / 1000000 := by rw [hy]; exact sq_sub hV hV' bV bV'
  exact finish A1 A1' A2 A2' hG0 G1 (add_nonneg hU hV) hz hz' bx bY he heS he1 hS0 hS hq hqD q1 (by linarith only [q2]) hm

/-- The two sides of the balance, put together. -/
theorem still_of_rows {a w W1 W2 Y1 Y2 K G U V U' V' s1 s2 t1 t2 e11 e12 e21 e22 τ1 τ2 : ℝ} (S : Sizes a w W1 W2 Y1 Y2 K)
    (hUs : U ^ 2 = (W2 * s1 + Y1 * s2) ^ 2) (hVs : V ^ 2 = (-W1 * s1 + Y2 * s2) ^ 2)
    (hUt : U' ^ 2 = (W2 * t1 + Y1 * t2) ^ 2) (hVt : V' ^ 2 = (-W1 * t1 + Y2 * t2) ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU' : 0 ≤ U') (hV' : 0 ≤ V') (bU : U ≤ 1 / 100000) (bV : V ≤ 1 / 100000) (bU' : U' ≤ 1 / 100000)
    (bV' : V' ≤ 1 / 100000) (hs2 : |s2| ≤ U + V) (b2 : |s2| ≤ 1 / 1000000) (b3 : |t2| ≤ 1 / 1000000)
    (b4 : |e11| ≤ 1 / 1000000) (b5 : |e12| ≤ 1 / 1000000) (b6 : |e21| ≤ 1 / 1000000) (b7 : |e22| ≤ 1 / 1000000)
    (h11 : 2 * e11 + e11 ^ 2 + e12 ^ 2 = s1 ^ 2 - t1 ^ 2) (h22 : 2 * e22 + e21 ^ 2 + e22 ^ 2 = s2 ^ 2 - t2 ^ 2)
    (h12 : e12 + e21 + e11 * e21 + e12 * e22 = s1 * s2 - t1 * t2)
    (hG : G = (1 + a) * K - 2 * (a * w) * (Y1 * Y2)) (hG0 : 0.4 * (U + V) ≤ G)
    (R1 : W2 * (a * w * e11 + a * e12 + τ1) + Y1 * (a * w * e21 + a * e22 + τ2) ≤ 0)
    (R2 : -W1 * (-(a * w) * e11 + a * e12 + τ1) + Y2 * (-(a * w) * e21 + a * e22 + τ2) ≤ 0)
    (R3 : e22 + w * |e21| ≤ τ2) (R4 : W2 * (e12 + τ1) + Y1 * (e22 + τ2) + w * U' ≤ w * U)
    (R5 : -W1 * (e12 + τ1) + Y2 * (e22 + τ2) + w * V' ≤ w * V) (R6 : e22 + τ2 + w * |t2| ≤ w * |s2|) :
    e11 = 0 ∧ e12 = 0 ∧ e21 = 0 ∧ e22 = 0 ∧ τ1 = 0 ∧ τ2 = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = U ^ 2 - U' ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = V ^ 2 - V' ^ 2 := ⟨_, rfl⟩
  have hx' : x = W2 ^ 2 * (s1 ^ 2 - t1 ^ 2) + 2 * W2 * Y1 * (s1 * s2 - t1 * t2) + Y1 ^ 2 * (s2 ^ 2 - t2 ^ 2) := by rw [hx, hUs, hUt]; ring
  have hy' : y = W1 ^ 2 * (s1 ^ 2 - t1 ^ 2) - 2 * W1 * Y2 * (s1 * s2 - t1 * t2) + Y2 ^ 2 * (s2 ^ 2 - t2 ^ 2) := by rw [hy, hVs, hVt]; ring
  have hm := balance S hx' hy' h11 h22 hG R1 R2 R3
  have hq := height S.w0 b2 b3 h22 R3 R6
  have T1 := top S hx' hy' h11 h22 h12 hq R2 R3 R4
  have T2 := top (x := y) (y := x) (p := s1 ^ 2 - t1 ^ 2) (q := s2 ^ 2 - t2 ^ 2) (e11 := e11) (e22 := e22) (τ2 := τ2) (e12 := -e12) (e21 := -e21) (τ1 := -τ1) (c := -(s1 * s2 - t1 * t2)) (U := V) (U' := V') S.swap (by rw [hy']; ring) (by rw [hx']; ring)
    (by linarith only [h11]) (by linarith only [h22]) (by linarith only [h12]) (by linarith only [hq]) (by linarith only [R1])
      (by rwa [abs_neg]) (by linarith only [R5])
  have hS := entries S hx' hy' h11 h22 h12 b4 b5 b6 b7
  have hE : ∀ p r u v : ℝ, 0 ≤ p ^ 2 + r ^ 2 + (u ^ 2 + v ^ 2) := fun p r u v => by positivity
  have hE' := hE e11 e12 e21 e22
  rw [← add_assoc] at hE'
  have hq' : -(1 / 100000) * (e11 ^ 2 + e12 ^ 2 + e21 ^ 2 + e22 ^ 2) ≤ s2 ^ 2 - t2 ^ 2 := by
    refine le_trans ?_ hq
    have n1 := sq_nonneg e11
    have n2 := sq_nonneg e12
    linarith only [n1, n2]
  have hS0 : 0 ≤ |e11| + |e12| + |e21| + |e22| := by positivity
  rw [neg_sq, neg_sq] at T2
  have he0 := collect S hx hy hU hV hU' hV' bU bV bU' bV' hs2 b2 hG hG0 (abs_nonneg e21) b6 hE' (sum_sq e11 e12 e21 e22) (small_sq b4 b5 b6 b7) hS0 hS hq'
    T1 T2 hm
  obtain ⟨-, -, -, -, -, -, W10, -, W20, -, Y10, -, Y20, -⟩ := S
  obtain ⟨rfl, rfl, rfl, rfl⟩ := zero_of_sq he0
  simp only [mul_zero, zero_add, abs_zero] at R1 R2 R3
  obtain ⟨u1, u2⟩ := shift (by linarith only [W10]) (by linarith only [W20]) (by linarith only [Y10]) (by linarith only [Y20]) R1 R2 R3
  exact ⟨rfl, rfl, rfl, rfl, u1, u2⟩

/-- **Two oblique shadows.** The outer shadow is taken along `(s, -1)` and the inner one along `(t, -1)`, followed by the affine map `x ↦ τ + (1 + e) x`,
where `(1 + e) (1 + e)ᵀ = 1 + s sᵀ - t tᵀ`. If all of `s`, `t`, `e` are small and the second shadow fits into the first, then `e = 0` and `τ = 0`. -/
theorem still {a s1 s2 t1 t2 e11 e12 e21 e22 τ1 τ2 : ℝ} (a0 : 1 / 2 ≤ a) (ha : 3 * a ^ 2 ≤ 1)
    (b1 : |s1| ≤ 1 / 1000000) (b2 : |s2| ≤ 1 / 1000000) (b3 : |t1| ≤ 1 / 1000000) (b3' : |t2| ≤ 1 / 1000000)
    (b4 : |e11| ≤ 1 / 1000000) (b5 : |e12| ≤ 1 / 1000000) (b6 : |e21| ≤ 1 / 1000000) (b7 : |e22| ≤ 1 / 1000000)
    (h11 : 2 * e11 + e11 ^ 2 + e12 ^ 2 = s1 ^ 2 - t1 ^ 2) (h22 : 2 * e22 + e21 ^ 2 + e22 ^ 2 = s2 ^ 2 - t2 ^ 2)
    (h12 : e12 + e21 + e11 * e21 + e12 * e22 = s1 * s2 - t1 * t2)
    (F : ∀ m0 m1 : ℝ, ∀ i, ∃ j, inn m0 m1 e11 e12 e21 e22 τ1 τ2 t1 t2 (turned a i) ≤
      m0 * (turned a j 0 + s1 * turned a j 2) + m1 * (turned a j 1 + s2 * turned a j 2)) :
    e11 = 0 ∧ e12 = 0 ∧ e21 = 0 ∧ e22 = 0 ∧ τ1 = 0 ∧ τ2 = 0 := by
  have w0 : 0 < √2 := by positivity
  have hw : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨ε1, o1, hU⟩ := exists_sign ((1 - a) * s1 + a * √2 * s2)
  obtain ⟨ε2, o2, hV⟩ := exists_sign (-((1 - a) * s1) + a * √2 * s2)
  have S := sizes_of a0 ha w0 hw o1 o2 b1 b2
  have hG := coef a0 ha w0 hw o1 o2 b1 hU hV
  have i1 : (1 - a + ε1 * √2 * s2) * s1 + (a * √2 - ε1 * √2 * s1) * s2 = (1 - a) * s1 + a * √2 * s2 := by ring
  have i2 : -(1 - a + ε2 * √2 * s2) * s1 + (a * √2 + ε2 * √2 * s1) * s2 = -((1 - a) * s1) + a * √2 * s2 := by ring
  have i3 : (1 - a + ε1 * √2 * s2) * (a * √2) + (a * √2 - ε1 * √2 * s1) * a = (a * √2 - ε1 * √2 * s1) + √2 * (ε1 * ((1 - a) * s1 + a * √2 * s2)) := by
    ring
  have i4 : (1 - a + ε2 * √2 * s2) * (a * √2) + (a * √2 + ε2 * √2 * s1) * a = (a * √2 + ε2 * √2 * s1) + √2 * (ε2 * (-((1 - a) * s1) + a * √2 * s2)) := by
    ring
  have ab : ∀ {ε r : ℝ}, (ε = 1 ∨ ε = -1) → 0 ≤ ε * r → r ≤ ε * r ∧ -r ≤ ε * r ∧ (ε * r) ^ 2 = r ^ 2 ∧ ε * r = |r| := by
    rintro ε r (rfl | rfl) h
    · exact ⟨by linarith only [], by linarith only [h], by ring, by rw [abs_of_nonneg (by linarith only [h])]; ring⟩
    · exact ⟨by linarith only [h], by linarith only [], by ring, by rw [abs_of_nonpos (by linarith only [h])]; ring⟩
  obtain ⟨j1, j2, j3, j4⟩ := ab o1 hU
  obtain ⟨k1, k2, k3, k4⟩ := ab o2 hV
  generalize ε1 * ((1 - a) * s1 + a * √2 * s2) = U at *
  generalize ε2 * (-((1 - a) * s1) + a * √2 * s2) = V at *
  generalize 1 - a + ε1 * √2 * s2 = W2 at *
  generalize 1 - a + ε2 * √2 * s2 = W1 at *
  generalize a * √2 - ε1 * √2 * s1 = Y1 at *
  generalize a * √2 + ε2 * √2 * s1 = Y2 at *
  obtain ⟨R1, R2, R3, R4, R5, R6⟩ := rows6 S i3 (by rw [i1]; exact j1) (by rw [i1]; exact j2) hU i4 (by rw [i2]; exact k1) (by rw [i2]; exact k2) hV b2 F
  have S' := S
  obtain ⟨-, a1, -, -, c0, c1, W10, W11, W20, W21, Y10, Y11, Y20, Y21, -⟩ := S'
  have sm : ∀ {A B p q : ℝ}, |A| ≤ 1 → |B| ≤ 1 → |p| ≤ 1 / 1000000 → |q| ≤ 1 / 1000000 → |A * p + B * q| ≤ 1 / 100000 := by
    intro A B p q h1 h2 h3 h4
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 h3 (abs_nonneg _) (by norm_num)
    have := mul_le_mul h2 h4 (abs_nonneg _) (by norm_num)
    linarith
  have aW1 : |-W1| ≤ 1 := by rw [abs_neg, abs_of_nonneg] <;> linarith only [W11, W10]
  have aW2 : |W2| ≤ 1 := by rw [abs_of_nonneg] <;> linarith only [W21, W20]
  have aY1 : |Y1| ≤ 1 := by rw [abs_of_nonneg] <;> linarith only [Y11, Y10]
  have aY2 : |Y2| ≤ 1 := by rw [abs_of_nonneg] <;> linarith only [Y21, Y20]
  refine still_of_rows S (U' := |W2 * t1 + Y1 * t2|) (V' := |-W1 * t1 + Y2 * t2|) (by rw [i1, j3]) (by rw [i2, k3]) (sq_abs _) (sq_abs _) hU hV
    (abs_nonneg _) (abs_nonneg _) (by rw [j4, ← i1]; exact sm aW2 aY1 b1 b2) (by rw [k4, ← i2]; exact sm aW1 aY2 b1 b2) (sm aW2 aY1 b3 b3')
    (sm aW1 aY2 b3 b3') ?_ b2 b3' b4 b5 b6 b7 h11 h22 h12 rfl hG R1 R2 R3 R4 R5 R6
  have h1 : 1 * |s2| ≤ 2 * (a * √2) * |s2| := mul_le_mul_of_nonneg_right (by linarith only [c0]) (abs_nonneg _)
  have h2 : 2 * (a * √2) * |s2| ≤ U + V := by
    rcases abs_cases s2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith only [j1, k1, j2, k2]
  linarith only [h1, h2]

/-! ### Poses -/

/-- The inverse of the plane part of a pose whose view is close to the normal. -/
theorem exists_inverse {M : M₃} (hM : M * Mᵀ = 1) (h0 : |M 0 2| ≤ 1 / 100000000) (h1 : |M 1 2| ≤ 1 / 100000000) :
    ∃ c11 c12 c21 c22 : ℝ, |c11| ≤ 2 ∧ |c12| ≤ 2 ∧ |c21| ≤ 2 ∧ |c22| ≤ 2 ∧ c11 * M 0 0 + c12 * M 1 0 = 1 ∧ c11 * M 0 1 + c12 * M 1 1 = 0 ∧
      c21 * M 0 0 + c22 * M 1 0 = 0 ∧ c21 * M 0 1 + c22 * M 1 1 = 1 := by
  obtain ⟨p0, p1, p2⟩ := MirrorView.rows hM
  obtain ⟨D, hD⟩ : ∃ D, D = M 0 0 * M 1 1 - M 0 1 * M 1 0 := ⟨_, rfl⟩
  have hD2 : D ^ 2 = 1 - M 0 2 ^ 2 - M 1 2 ^ 2 := by
    rw [hD]
    linear_combination (M 1 0 ^ 2 + M 1 1 ^ 2) * p0 + (1 - M 0 2 ^ 2) * p1 - (M 0 0 * M 1 0 + M 0 1 * M 1 1 - M 0 2 * M 1 2) * p2
  have sm : ∀ r : ℝ, |r| ≤ 1 / 100000000 → r ^ 2 ≤ 1 / 4 := by
    intro r hr
    obtain ⟨g1, g2⟩ := abs_le.1 hr
    nlinarith only [g1, g2]
  have q0 := sm _ h0
  have q1 := sm _ h1
  have hDa : 1 / 2 ≤ |D| := by
    by_contra h
    push Not at h
    have := sq_abs D
    nlinarith only [hD2, q0, q1, h, this, abs_nonneg D]
  have D0 : D ≠ 0 := by rintro h; rw [h, abs_zero] at hDa; linarith only [hDa]
  have en : ∀ r : ℝ, r ^ 2 ≤ 1 → |r / D| ≤ 2 := by
    intro r hr
    have : |r| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hr]
    rw [abs_div, div_le_iff₀ (by linarith only [hDa])]; linarith only [hDa, this]
  refine ⟨M 1 1 / D, -M 0 1 / D, -M 1 0 / D, M 0 0 / D, en _ ?_, en _ ?_, en _ ?_, en _ ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [p1, sq_nonneg (M 1 0), sq_nonneg (M 1 2)]
  · linarith only [p0, sq_nonneg (M 0 0), sq_nonneg (M 0 2)]
  · linarith only [p1, sq_nonneg (M 1 1), sq_nonneg (M 1 2)]
  · linarith only [p0, sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
  · field_simp; rw [hD]; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; rw [hD]; ring

/-- **Views close to the normal of the mirror, for `1/2 ≤ a ≤ 1/√3`.** If two poses look almost along the normal, their plane parts are close, and one shadow fits
into the other, even with contact, then the plane parts agree and the offset is zero. So the fit is trivial, or it is the mirror image of the trivial fit. -/
theorem flat_eq_zero {a : ℝ} (a0 : 1 / 2 ≤ a) (ha : 3 * a ^ 2 ≤ 1) {M M' : M₃} (hM : M * Mᵀ = 1) (hM' : M' * M'ᵀ = 1)
    (n0 : |M 0 2| ≤ 1 / 100000000) (n1 : |M 1 2| ≤ 1 / 100000000) (n0' : |M' 0 2| ≤ 1 / 100000000) (n1' : |M' 1 2| ≤ 1 / 100000000)
    (hd : ∀ i j : Fin 2, |M' i.castSucc j.castSucc - M i.castSucc j.castSucc| ≤ 1 / 100000000) {o : EuclideanSpace ℝ (Fin 2)}
    (hf : MirrorView.Fits (turned a) M' o M) : MirrorView.flat (M' - M) = 0 ∧ o = 0 := by
  obtain ⟨c11, c12, c21, c22, k11, k12, k21, k22, i1, i2, i3, i4⟩ := exists_inverse hM n0 n1
  obtain ⟨p0, p1, p2⟩ := MirrorView.rows hM
  obtain ⟨q0, q1, q2⟩ := MirrorView.rows hM'
  have d00 : |M' 0 0 - M 0 0| ≤ 1 / 100000000 := hd 0 0
  have d01 : |M' 0 1 - M 0 1| ≤ 1 / 100000000 := hd 0 1
  have d10 : |M' 1 0 - M 1 0| ≤ 1 / 100000000 := hd 1 0
  have d11 : |M' 1 1 - M 1 1| ≤ 1 / 100000000 := hd 1 1
  have sm : ∀ {A B p q : ℝ}, |A| ≤ 2 → |B| ≤ 2 → |p| ≤ 1 / 100000000 → |q| ≤ 1 / 100000000 → |A * p + B * q| ≤ 1 / 1000000 := by
    intro A B p q h1 h2 h3 h4
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 h3 (abs_nonneg _) (by norm_num)
    have := mul_le_mul h2 h4 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨E11, E12, E21, E22, T1, T2⟩ := still (τ1 := c11 * o 0 + c12 * o 1) (τ2 := c21 * o 0 + c22 * o 1) a0 ha (sm k11 k12 n0 n1) (sm k21 k22 n0 n1)
    (sm k11 k12 n0' n1') (sm k21 k22 n0' n1') (sm k11 k12 d00 d10) (sm k11 k12 d01 d11) (sm k21 k22 d00 d10) (sm k21 k22 d01 d11)
    (by
      have e1 : c11 * (M' 0 0 - M 0 0) + c12 * (M' 1 0 - M 1 0) = c11 * M' 0 0 + c12 * M' 1 0 - 1 := by linear_combination -i1
      have e2 : c11 * (M' 0 1 - M 0 1) + c12 * (M' 1 1 - M 1 1) = c11 * M' 0 1 + c12 * M' 1 1 := by linear_combination -i2
      rw [e1, e2]
      linear_combination c11 ^ 2 * (q0 - p0) + c12 ^ 2 * (q1 - p1) + 2 * c11 * c12 * (q2 - p2) + (c11 * M 0 0 + c12 * M 1 0 + 1) * i1
        + (c11 * M 0 1 + c12 * M 1 1) * i2)
    (by
      have e1 : c21 * (M' 0 0 - M 0 0) + c22 * (M' 1 0 - M 1 0) = c21 * M' 0 0 + c22 * M' 1 0 := by linear_combination -i3
      have e2 : c21 * (M' 0 1 - M 0 1) + c22 * (M' 1 1 - M 1 1) = c21 * M' 0 1 + c22 * M' 1 1 - 1 := by linear_combination -i4
      rw [e1, e2]
      linear_combination c21 ^ 2 * (q0 - p0) + c22 ^ 2 * (q1 - p1) + 2 * c21 * c22 * (q2 - p2) + (c21 * M 0 0 + c22 * M 1 0) * i3
        + (c21 * M 0 1 + c22 * M 1 1 + 1) * i4)
    (by
      have e1 : c11 * (M' 0 0 - M 0 0) + c12 * (M' 1 0 - M 1 0) = c11 * M' 0 0 + c12 * M' 1 0 - 1 := by linear_combination -i1
      have e2 : c11 * (M' 0 1 - M 0 1) + c12 * (M' 1 1 - M 1 1) = c11 * M' 0 1 + c12 * M' 1 1 := by linear_combination -i2
      have e3 : c21 * (M' 0 0 - M 0 0) + c22 * (M' 1 0 - M 1 0) = c21 * M' 0 0 + c22 * M' 1 0 := by linear_combination -i3
      have e4 : c21 * (M' 0 1 - M 0 1) + c22 * (M' 1 1 - M 1 1) = c21 * M' 0 1 + c22 * M' 1 1 - 1 := by linear_combination -i4
      rw [e1, e2, e3, e4]
      linear_combination c11 * c21 * (q0 - p0) + c12 * c22 * (q1 - p1) + (c11 * c22 + c12 * c21) * (q2 - p2) + (c21 * M 0 0 + c22 * M 1 0) * i1
        + i3 + (c21 * M 0 1 + c22 * M 1 1) * i2)
    (by
      intro m0 m1 i
      obtain ⟨j, hj⟩ := hf (m0 * c11 + m1 * c21) (m0 * c12 + m1 * c22) i
      refine ⟨j, ?_⟩
      simp only [MirrorView.sh0, MirrorView.sh1] at hj
      rw [inn]
      linear_combination hj - (m0 * (turned a i 0 - turned a j 0)) * i1 - (m0 * (turned a i 1 - turned a j 1)) * i2
        - (m1 * (turned a i 0 - turned a j 0)) * i3 - (m1 * (turned a i 1 - turned a j 1)) * i4)
  -- back to the poses
  have det : c11 * c22 - c12 * c21 ≠ 0 := by
    intro h
    have : (c11 * c22 - c12 * c21) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = 1 := by
      linear_combination (c21 * M 0 1 + c22 * M 1 1) * i1 + i4 - (c21 * M 0 0 + c22 * M 1 0) * i2
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have solve : ∀ {p q : ℝ}, c11 * p + c12 * q = 0 → c21 * p + c22 * q = 0 → p = 0 ∧ q = 0 := by
    intro p q h1 h2
    exact ⟨(mul_eq_zero.1 (by linear_combination c22 * h1 - c12 * h2 : (c11 * c22 - c12 * c21) * p = 0)).resolve_left det,
      (mul_eq_zero.1 (by linear_combination c11 * h2 - c21 * h1 : (c11 * c22 - c12 * c21) * q = 0)).resolve_left det⟩
  obtain ⟨f1, f2⟩ := solve E11 E21
  obtain ⟨f3, f4⟩ := solve E12 E22
  obtain ⟨f5, f6⟩ := solve T1 T2
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [MirrorView.flat, f1, f2, f3, f4]
  · ext i
    fin_cases i
    exacts [f5, f6]

/-! ### The solid -/

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-- For `1/2 ≤ a ≤ 1/√3`: Suppose that every view is rigid, up to the symmetries and the views in `W`. If `W` contains only the normal of a mirror and views
without limit motions, then the solid is not locally Rupert. -/
theorem not_isLocallyRupert {a : ℝ} (a0 : 1 / 2 ≤ a) (ha : 3 * a ^ 2 ≤ 1) {W : Set ℝ³} (hgood : ∀ u : ℝ³, u ≠ 0 → Good a W u)
    (hW : ∀ w ∈ W, w = normal ∨ IsEmpty (LimitMotion (solid a) w)) :
    ¬ IsLocallyRupert (univ.image (solid a)) := by
  intro hL
  have key : ∀ k : ℕ, ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, (∀ i j, |(Ri - Ro) i j| < 1 / ((k : ℝ) + 1)) ∧ Pass (solid a) Ri o Ro := by
    intro k
    obtain ⟨Ri, hRi, o, Ro, hRo, hd, -, hsub⟩ := hL _ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨Ri, hRi, Ro, hRo, o, hd, pass_of_subset hsub⟩
  choose Ri hRi Ro hRo o hd hp using key
  obtain ⟨R, hR, φ, hφ, lR⟩ := isCompact_SO3.tendsto_subseq hRo
  have hφ' := hφ.tendsto_atTop
  have ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact squeeze_zero_norm (fun k => (hd k i j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : ∀ i, view R i = R 2 i := fun i => by rw [view, tel_apply]; simp
  obtain ⟨r0, r1, r2⟩ := MirrorView.rows (mul_transpose_self_of_mem hR)
  have hRR := mul_transpose_self_of_mem hR
  have n22 : R 2 0 * R 2 0 + R 2 1 * R 2 1 + R 2 2 * R 2 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 2) 2
  have n02 : R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 0) 2
  have n12 : R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 1) 2
  have hv0 : view R ≠ 0 := by
    intro h
    rw [← hv, ← hv, ← hv, h] at n22
    simp at n22
  rcases hgood _ hv0 with h | ⟨G, ⟨g1, σ, hσ, g2⟩, w, hw, c, hc⟩
  · exact h.no_limit hR lR (w := fun _ => solid a) (fun _ => tendsto_const_nhds) (fun k => hRi _) (fun k => hRo _) (ld.comp hφ') fun k => hp _
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hv0 (by rw [hc, zero_smul])
  rcases hW w hw with rfl | hE
  swap
  · exact hE.false (exists_limitMotion_of_pass (fun k => hRi (φ k)) (fun k => hRo (φ k)) lR (ld.comp hφ') (fun k => hp (φ k)) (mul_eq_one_comm.mp g1)
      hσ g2 c0 hc).some
  -- the view is the normal of a mirror
  let N : M₃ := G * turnᵀ
  have hN : N * Nᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ turn, turn_transpose_mul, Matrix.one_mul, g1]
  have orth : ∀ {M : M₃}, M ∈ SO3 → (M * N) * (M * N)ᵀ = 1 := by
    intro M hM
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul, mul_transpose_self_of_mem hM]
  have shN : ∀ (M : M₃) i, sh (M * N) (turned a i) = sh M (solid a (σ i)) := by
    intro M i
    have : (M * N).toEuclideanLin (turned a i) = M.toEuclideanLin (solid a (σ i)) := by
      rw [turned_eq, MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← MinimalityExtra.tel_mul turnᵀ, turn_transpose_mul, g2]
      simp
    rw [sh, sh, this]
  have hc' : ∀ i, R 2 i = c * (G i 0 + G i 1) := fun i => by
    rw [← hv, hc]; simp only [PiLp.smul_apply, tel_apply]; simp [normal]
  have col : ∀ i, R i 0 * R 2 0 + R i 1 * R 2 1 + R i 2 * R 2 2 = 0 → (R * N) i 2 = 0 := by
    intro i h
    rw [hc', hc', hc'] at h
    have : c * (R * N) i 2 = √2 / 2 * (R i 0 * (c * (G 0 0 + G 0 1)) + R i 1 * (c * (G 1 0 + G 1 1)) + R i 2 * (c * (G 2 0 + G 2 1))) := by
      simp [N, turn, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [h, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  have lmul : ∀ {A : ℕ → M₃} {L : M₃}, Tendsto A atTop (𝓝 L) → Tendsto (fun k => A k * N) atTop (𝓝 (L * N)) := fun h => h.mul tendsto_const_nhds
  let ρ : Fin 8 → Fin 8 := ![3, 1, 2, 0, 7, 5, 6, 4]
  -- poses close to the limit
  have l0 := lmul lR
  have l1 := lmul (ld.comp hφ')
  rw [Matrix.zero_mul] at l1
  have e1 : ∀ i j, Tendsto (fun k => ((Ri (φ k) - Ro (φ k)) * N) i j) atTop (𝓝 0) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 l1 i) j
  have e0 : ∀ i j, Tendsto (fun k => (Ro (φ k) * N) i j) atTop (𝓝 ((R * N) i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 l0 i) j
  have sm : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ k in atTop, |f k| ≤ 1 / 200000000 := by
    intro f hf
    have := hf.abs
    rw [abs_zero] at this
    exact (this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 200000000 by norm_num))).mono fun _ h => h.le
  have s0 := sm (by simpa only [col 0 n02] using e0 0 2)
  have s1 := sm (by simpa only [col 1 n12] using e0 1 2)
  have s2 : ∀ᶠ k in atTop, ∀ i j, |((Ri (φ k) - Ro (φ k)) * N) i j| ≤ 1 / 200000000 :=
    eventually_all.2 fun i => eventually_all.2 fun j => sm (e1 i j)
  obtain ⟨k, ⟨g0, g1⟩, g2⟩ := ((s0.and s1).and s2).exists
  have g3 : ∀ i j, |(Ri (φ k) * N) i j - (Ro (φ k) * N) i j| ≤ 1 / 200000000 := by
    intro i j
    have := g2 i j
    rwa [Matrix.sub_mul, Matrix.sub_apply] at this
  have g4 : ∀ i, |(Ro (φ k) * N) i 2| ≤ 1 / 200000000 → |(Ri (φ k) * N) i 2| ≤ 1 / 100000000 := by
    intro i h
    have h1 := abs_add_le ((Ri (φ k) * N) i 2 - (Ro (φ k) * N) i 2) ((Ro (φ k) * N) i 2)
    rw [sub_add_cancel] at h1
    linarith only [h, h1, g3 i 2]
  have hfit : MirrorView.Fits (turned a) (Ri (φ k) * N) (o (φ k)) (Ro (φ k) * N) := by
    intro m0 m1 i
    by_cases hm : (!₂[m0, m1] : ℝ²) = 0
    · have e0 : m0 = 0 := by simpa using congrArg (fun x : ℝ² => x 0) hm
      have e1 : m1 = 0 := by simpa using congrArg (fun x : ℝ² => x 1) hm
      exact ⟨i, by simp [e0, e1]⟩
    · obtain ⟨j, hj⟩ := hp (φ k) _ hm (σ i)
      obtain ⟨j, rfl⟩ := hσ j
      refine ⟨j, ?_⟩
      rw [shN, shN]
      simp [PiLp.inner_apply, Fin.sum_univ_two] at hj
      linarith only [hj]
  obtain ⟨h0, e1⟩ := flat_eq_zero a0 ha (orth (hRo _)) (orth (hRi _)) (by linarith) (by linarith) (g4 0 g0) (g4 1 g1)
    (fun i j => (g3 _ _).trans (by norm_num)) hfit
  -- a passage is not the trivial fit or its mirror image
  have e2 := MirrorView.eq_or_neg (orth (hRo (φ k))) (orth (hRi (φ k))) h0
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪(!₂[1, 0] : ℝ²), sh (Ro (φ k)) (solid a j)⟫
  obtain ⟨i, rfl⟩ := hσ i
  have m0 : (!₂[1, 0] : ℝ²) ≠ 0 := fun h => by simpa using congrArg (fun x : ℝ² => x 0) h
  rcases e2 with e2 | e2
  · obtain ⟨j, hj⟩ := hp (φ k) _ m0 (σ i)
    rw [e1, zero_add, ← shN, e2, shN] at hj
    exact absurd (hi j) (not_le.2 hj)
  · obtain ⟨j, hj⟩ := hp (φ k) _ m0 (σ (ρ i))
    rw [e1, zero_add, ← shN, e2 _ (turned a i) (by fin_cases i <;> simp [turned, ρ]) (by fin_cases i <;> simp [turned, ρ])
      (by fin_cases i <;> simp [turned, ρ]), shN] at hj
    exact absurd (hi j) (not_le.2 hj)

/-- For `1/2 ≤ a ≤ 1/√3` only the views with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z` are left. If they are rigid, except the normal
`(1, 1, 0)` of a mirror and multiples of views without limit motions, then the solid is not locally Rupert. -/
theorem not_isLocallyRupert_of_views_or {a : ℝ} (h0 : 1 / 2 ≤ a) (h : 3 * a ^ 2 ≤ 1) {W : Set ℝ³} (hW : ∀ w ∈ W, IsEmpty (LimitMotion (solid a) w))
    (H : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → (1 - a) * (x - y) ≤ 2 * a * z → ¬ (x = y ∧ z = 0) →
      Robust.RigidAt (solid a) !₂[x, y, z] ∨ ∃ w ∈ W, ∃ c : ℝ, !₂[x, y, z] = c • w) :
    ¬ IsLocallyRupert (univ.image (solid a)) := by
  have one : Sym a 1 := ⟨by simp, id, Function.surjective_id, fun i => by simp⟩
  refine not_isLocallyRupert (W := insert normal W) h0 h (fun u hu => good_of_cone (fun x y z hz hy hx h1 => ?_) hu)
    fun w hw => hw.imp id (hW w)
  rcases lt_or_ge (2 * a * z) ((1 - a) * (x - y)) with h2 | h2
  · exact Or.inl (rigidAt_axis h0 (by nlinarith only [h0, h]) hz hy h2)
  by_cases h3 : x = y ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := h3
    refine Or.inr ⟨1, one, normal, Set.mem_insert _ _, x, ?_⟩
    ext k; fin_cases k <;> simp [normal]
  · rcases H x y z hz hy hx h1 h2 h3 with h4 | ⟨w, hw, c, hc⟩
    · exact Or.inl h4
    · exact Or.inr ⟨1, one, w, Set.mem_insert_of_mem _ hw, c, by rw [hc]; simp⟩

/-- The case without other exceptional views. -/
theorem not_isLocallyRupert_of_views {a : ℝ} (h0 : 1 / 2 ≤ a) (h : 3 * a ^ 2 ≤ 1)
    (H : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → (1 - a) * (x - y) ≤ 2 * a * z → ¬ (x = y ∧ z = 0) → Robust.RigidAt (solid a) !₂[x, y, z]) :
    ¬ IsLocallyRupert (univ.image (solid a)) :=
  not_isLocallyRupert_of_views_or (W := ∅) h0 h (by simp) fun x y z hz hy hx h1 h2 h3 => Or.inl (H x y z hz hy hx h1 h2 h3)

end TriakisTetrahedron.Wall
