module

public import MinimalityExtra.RightAngledTip.Numbers

/-!
# A right-angled tip with one nonpositive product: the numbers for `q i j ≤ q k j`

The letters: The lower vertices have the coordinates `(d, x, y)`, `(p, e, z)`, `(r, s, h)`, in the order `i`, `j`, `k` of the edges. The squared lengths of the edges are `w`, `1`, `t`. Here `x ≤ s`: The vertex `x (3 + k)` is at least as far as `x (3 + i)` from the face at the tip without `x j`.

- `Scaled`: the inequalities that are left after a division by `r`. `Scaled.half` and `Scaled.third` say that `d` is small, `Scaled.alpha` says that `α` is not small, and `Scaled.result` is the inequality for the second height.
- `Shape`: the coordinates and the products with the normals. `Shape.dr`, `dp`, `pr`, `JX`, `hy` are the order of the coordinates, and `Shape.guard` is the sign of a product with a normal. These do not need `x ≤ s`.
- `FarMid`, `Shape.first`, `Shape.second`: the bounds for the lengths, and the two products for the view from `x k` to `x (3 + j)`. Both are positive.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct

/-! ## Numbers: the first bound for `d` -/

/-- The bound for `d = 1 / 2` and `v = a`. Why: up to a positive term, the difference is `1 - a` times a function that is linear in `a`. It is not negative for `a = 0` and for `a = h`. -/
private theorem half_left {a y h : ℝ} (a0 : 0 ≤ a) (ah : a ≤ h) (yh : h < y) (y0 : 1 / 2 ≤ y) (y1 : y < 1) (hF : h * (1 + y - a) < y - a / 2) :
    (y - h / 2 - a) * (2 * y - y * h - h / 2 - a / 2) ≤ 2 * y * (y - h) * (1 + h) * (1 - a) ^ 2 := by
  have h0 : 0 ≤ h := a0.trans ah
  have h1 : h ≤ 1 / 2 := by
    by_contra! c
    have hh : h < 1 := yh.trans y1
    nlinarith [mul_nonneg (sub_nonneg.2 ah) (sub_nonneg.2 c.le), mul_pos (sub_pos.2 c) (by linarith : 0 < 2 - h), mul_pos (sub_pos.2 hh) (sub_pos.2 y1)]
  have hy : h * (1 + y) ≤ y := by nlinarith [mul_nonneg a0 (sub_nonneg.2 h1)]
  have K0 : 0 ≤ h / 4 * (12 * y ^ 2 - 2 * y - 10 * y * h - h) := by
    refine mul_nonneg (by linarith) ?_
    have e : 0 ≤ (1 + y) * (12 * y ^ 2 - 2 * y - 10 * y * h - h) := by nlinarith [mul_nonneg (by linarith : 0 ≤ 10 * y + 1) (sub_nonneg.2 hy), mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * y) (by nlinarith : 0 ≤ 4 * y ^ 2 - 1)]
    exact nonneg_of_mul_nonneg_right e (by linarith)
  have K1 : 0 ≤ h * (y - h * (2 * y ^ 2 + 1 / 2) + 2 * y * h ^ 2) := by
    refine mul_nonneg h0 ?_
    nlinarith [mul_nonneg h0 (mul_nonneg (by linarith : 0 ≤ 2 * y - 1 / 2) (sub_nonneg.2 y1.le)), mul_nonneg (by linarith : 0 ≤ y) (sq_nonneg (h - 5 / 8))]
  have K : 0 ≤ 2 * y * (y - h) * (1 + h) * (1 - a) - (y - h / 2) * (2 * y - y * h - h / 2 - a / 2) + a * y * (1 - y + h / 2) := by
    rcases h0.eq_or_lt with e | e
    · have : a = 0 := by linarith
      subst this; rw [← e]; nlinarith
    · refine nonneg_of_mul_nonneg_right (a := h) ?_ e
      have := add_nonneg (mul_nonneg (sub_nonneg.2 ah) K0) (mul_nonneg a0 K1)
      nlinarith
  have q0 : 0 ≤ 2 * y - y * h - h / 2 - a / 2 - y := by linarith
  have w : 0 ≤ a * (1 - y + h / 2) := mul_nonneg a0 (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - a) K, mul_nonneg w q0, mul_nonneg w (mul_nonneg a0 (by linarith : 0 ≤ y))]

/-- The bound for `d = 1 - y` and `v = a`. -/
private theorem half_right {a y h : ℝ} (a0 : 0 ≤ a) (ah : a ≤ h) (hy : h < y) (y1 : y ≤ 1 / 2) (hF : h * (2 - y - a) < y * (1 - a)) :
    (y - a - (1 - y) * h) * (2 * y - h - a * y) ≤ (y - h) * (1 + h) * (1 - a) ^ 2 := by
  have h0 : 0 ≤ h := a0.trans ah
  have k : 0 ≤ y - h * (2 - y) := by nlinarith [mul_nonneg a0 (sub_nonneg.2 hy.le)]
  have g0 : 0 ≤ h * (y - h * (2 - y)) + (1 - 2 * y) * (y - h * (1 - y)) := add_nonneg (mul_nonneg h0 k) (mul_nonneg (by linarith) (by linarith))
  have r : 0 ≤ h + 2 * h ^ 2 - 3 * y * h + y ^ 2 + y ^ 2 * h - a * (h + h ^ 2 - y * h) := by
    have c : 0 ≤ h + h ^ 2 - y * h := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 ah) c, mul_nonneg h0 (by linarith : 0 ≤ 1 - 2 * y), mul_nonneg (sq_nonneg h) (sub_nonneg.2 hy.le), sq_nonneg (y - h), mul_nonneg (sq_nonneg y) h0, mul_nonneg h0 (sub_nonneg.2 hy.le)]
  nlinarith [mul_nonneg a0 r]

/-- The two bounds with `v` instead of `a`. -/
private theorem half_both {d a y h v : ℝ} (hd : d = 1 / 2 ∧ 1 / 2 ≤ y ∨ d = 1 - y ∧ y ≤ 1 / 2) (v0 : 0 ≤ v) (va : v ≤ a) (vh : v ≤ h) (ay : a < y) (hy : h < y) (y1 : y < 1) (f0 : 0 < y - a - d * h)
    (hF : h * (d + y - a) < y - a - d * (h - v)) : (1 - d) * (y - a - d * h) * (y * (1 - h) + (y - a - d * (h - v))) ≤ y * (y - h) * (1 + h) * (1 - v) * (1 - a) := by
  have d0 : 0 < d ∧ d < 1 := by rcases hd with ⟨e, -⟩ | ⟨e, -⟩ <;> constructor <;> linarith
  have h0 : 0 ≤ h := v0.trans vh
  have y0 : 0 < y := h0.trans_lt hy
  -- both vertices the same
  have key : ∀ a, 0 ≤ a → a ≤ h → h * (d + y - a) < y - a - d * (h - a) → (1 - d) * (y - a - d * h) * (y * (1 - h) + (y - a - d * (h - a))) ≤ y * (y - h) * (1 + h) * (1 - a) * (1 - a) := fun a a0 ah hF => by
    rcases hd with ⟨rfl, k⟩ | ⟨rfl, k⟩
    · linarith [half_left a0 ah hy k y1 (by linarith)]
    · have := mul_le_mul_of_nonneg_left (half_right a0 ah hy k (by linarith)) y0.le
      linarith
  have A : 0 ≤ (1 - d) * (y - a - d * h) := (mul_pos (sub_pos.2 d0.2) f0).le
  have P : 0 ≤ y * (y - h) * (1 + h) := by have := sub_pos.2 hy; positivity
  rcases le_total a h with c | c
  · have k := key a (v0.trans va) c (by linarith [mul_le_mul_of_nonneg_left va d0.1.le])
    have k1 := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left va d0.1.le] : y * (1 - h) + (y - a - d * (h - v)) ≤ y * (1 - h) + (y - a - d * (h - a))) A
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : 1 - a ≤ 1 - v) (by linarith : 0 ≤ 1 - a)) P
    linarith
  · have k := key h h0 le_rfl (by nlinarith [mul_nonneg (sub_nonneg.2 c) (by linarith : 0 ≤ 1 - h), mul_nonneg d0.1.le (sub_nonneg.2 vh)])
    have h1 : 0 < 1 - h := by linarith
    -- from `a = h` to `a`
    have s1 : (y - a - d * h) * (1 - h) ≤ (y - h - d * h) * (1 - a) := by nlinarith [mul_nonneg (sub_nonneg.2 c) (add_nonneg (sub_nonneg.2 y1.le) (mul_nonneg d0.1.le h0))]
    have s2 : y * (1 - h) + (y - a - d * (h - v)) ≤ y * (1 - h) + (y - h - d * (h - h)) := by nlinarith [mul_nonneg d0.1.le (sub_nonneg.2 vh)]
    have T : 0 ≤ y * (1 - h) + (y - h - d * (h - h)) := by nlinarith [mul_pos y0 h1]
    refine le_of_mul_le_mul_right ?_ h1
    calc _ ≤ (1 - d) * (y - a - d * h) * (y * (1 - h) + (y - h - d * (h - h))) * (1 - h) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s2 A) h1.le
      _ = (1 - d) * ((y - a - d * h) * (1 - h)) * (y * (1 - h) + (y - h - d * (h - h))) := by ring
      _ ≤ (1 - d) * ((y - h - d * h) * (1 - a)) * (y * (1 - h) + (y - h - d * (h - h))) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 (sub_pos.2 d0.2).le) T
      _ = (1 - d) * (y - h - d * h) * (y * (1 - h) + (y - h - d * (h - h))) * (1 - a) := by ring
      _ ≤ y * (y - h) * (1 + h) * (1 - h) * (1 - h) * (1 - a) := mul_le_mul_of_nonneg_right k (by linarith)
      _ ≤ y * (y - h) * (1 + h) * (1 - v) * (1 - h) * (1 - a) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) P) h1.le) (by linarith)
      _ = _ := by ring

/-- The hypotheses about the numbers of the solid, after a division by `r`. Here `d` is `q i i / q k i`, `a = 1 - q i j`, `y = q i k`, `h = q k k`, `v = 1 - q k j`. -/
structure Scaled (d a y h v F t α : ℝ) : Prop where
  a0 : 0 < a
  ad : a ≤ d
  bd : 1 - y ≤ d
  d1 : d < 1
  y1 : y < 1
  v0 : 0 ≤ v
  va : v ≤ a
  vh : v ≤ h
  hF : h < F
  hy : h < y
  ord : h - v < y - a
  t0 : 0 < t
  α0 : 0 < α
  α1 : α < 1
  hFn : F * (d + y - a) ≤ y - a - d * (h - v)
  /-- The failed view and a length bound. -/
  one : y * (y - h) * t * (1 + h) ≤ (1 - d) * (y - a - d * h)
  /-- Another length bound. -/
  two : t * h ≤ F - v
  /-- The failed view close to an edge and a third length bound. -/
  key : (1 - a) * (1 - a + α * (a - v)) < t * (y * (1 - y + α * (y - h)) + (1 - a) * (α * F))

namespace Scaled

variable {d a y h v F t α : ℝ} (K : Scaled d a y h v F t α)
include K

private theorem h0 : 0 ≤ h := K.v0.trans K.vh
private theorem y0 : 0 < y := K.h0.trans_lt K.hy
private theorem ay : a < y := by linarith [K.ord, K.vh]
private theorem d0 : 0 < d := K.a0.trans_le K.ad
private theorem F0 : 0 < F := K.h0.trans_lt K.hF

/-- The right side of `one` is positive. -/
private theorem f0 : 0 < y - a - d * h := by
  have p := mul_pos (mul_pos (mul_pos K.y0 (sub_pos.2 K.hy)) K.t0) (by linarith [K.h0] : 0 < 1 + h)
  exact pos_of_mul_pos_right (p.trans_le K.one) (sub_pos.2 K.d1).le

/-- `(F - v) * (d + y - a)` is small. -/
private theorem two' : t * h * (d + y - a) ≤ y - a - d * h := by
  have p : 0 < d + y - a := by linarith [K.ay, K.d0]
  nlinarith [mul_le_mul_of_nonneg_right K.two p.le, K.hFn, mul_nonneg K.v0 (sub_nonneg.2 K.ay.le)]

/-- The condition `key` for `α = 1`. -/
private theorem key_one : (1 - a) * (1 - v) < t * (y * (1 - h) + (1 - a) * F) := by
  have k := K.key
  have x0 : 0 < 1 - a := by linarith [K.ay, K.y1]
  have o := K.α0
  have o' := K.α1
  rcases lt_or_ge (t * y) (1 - a) with c | c
  · -- the value for `α = 0` is negative
    have z : t * y * (1 - y) - (1 - a) * (1 - a) < 0 := by nlinarith [mul_lt_mul_of_pos_right c (sub_pos.2 K.y1), mul_pos x0 (sub_pos.2 K.ay)]
    refine sub_pos.1 (pos_of_mul_pos_right (a := α) ?_ o.le)
    nlinarith [mul_pos (sub_pos.2 o') (neg_pos.2 z)]
  · have sl : 0 ≤ t * y * (y - h) + t * (1 - a) * F - (1 - a) * (a - v) := by
      nlinarith [mul_le_mul_of_nonneg_right c (sub_pos.2 K.hy).le, mul_pos x0 (by linarith [K.ord] : 0 < y - h - (a - v)), mul_pos (mul_pos K.t0 x0) K.F0]
    nlinarith [mul_nonneg (sub_pos.2 o').le sl]

/-- **The first bound.** -/
private theorem half : 2 * d < 1 := by
  by_contra! c
  obtain ⟨e, he, ed, e1⟩ : ∃ e, (e = 1 / 2 ∧ 1 / 2 ≤ y ∨ e = 1 - y ∧ y ≤ 1 / 2) ∧ e ≤ d ∧ 1 ≤ e + y := by
    rcases le_total (1 / 2) y with k | k
    · exact ⟨_, .inl ⟨rfl, k⟩, by linarith, by linarith⟩
    · exact ⟨_, .inr ⟨rfl, k⟩, K.bd, by linarith⟩
  have h0 := K.h0
  have ay := K.ay
  have x0 : 0 < 1 - a := by linarith [K.y1]
  have m1 := mul_le_mul_of_nonneg_right ed h0
  have m2 := mul_le_mul_of_nonneg_right ed (sub_nonneg.2 K.vh)
  have n1 : F * (e + y - a) ≤ y - a - e * (h - v) := (mul_le_mul_of_nonneg_left (by linarith) K.F0.le).trans (K.hFn.trans (by linarith))
  have p1 : 0 < e + y - a := by linarith
  have n2 := mul_lt_mul_of_pos_right K.hF p1
  have n3 : (1 - a) * F ≤ y - a - e * (h - v) := le_trans (by nlinarith [mul_nonneg K.F0.le (by linarith : 0 ≤ e + y - 1)]) n1
  have B := half_both he K.v0 K.va K.vh ay K.hy K.y1 (by linarith [K.f0]) (by linarith)
  have P : 0 < y * (y - h) * (1 + h) := mul_pos (mul_pos K.y0 (sub_pos.2 K.hy)) (by linarith)
  have s0 : 0 < y * (1 - h) + (1 - a) * F := add_pos (mul_pos K.y0 (by linarith [K.hy, K.y1])) (mul_pos x0 K.F0)
  have c1 := mul_lt_mul_of_pos_left K.key_one P
  have c2 := mul_le_mul_of_nonneg_right K.one s0.le
  have c3 : (1 - d) * (y - a - d * h) ≤ (1 - e) * (y - a - e * h) := mul_le_mul (by linarith) (by linarith) K.f0.le (by linarith [K.d1])
  have c4 := mul_le_mul c3 (by linarith : y * (1 - h) + (1 - a) * F ≤ y * (1 - h) + (y - a - e * (h - v))) s0.le (mul_nonneg (by linarith [K.d1]) (by linarith [K.f0]))
  linarith

end Scaled

/-! ## Numbers: the second bound for `d` -/

/-- The two conditions for `d = 1 / 3` contradict each other. Why: the first one gives a lower bound for `h`. Then the second one, which is quadratic in `a`, has a negative discriminant. -/
private theorem third_left {a y h : ℝ} (y0 : 2 / 3 ≤ y) (y1 : y < 1) (a0 : 0 ≤ a) (ay : a < y) (h0 : 0 ≤ h) (hy : h < y)
    (c1 : (1 - a) * (y - h) * (1 + h) ≤ 2 / 3 * (y - a - h / 3)) (c2 : h * (1 - a) * (1 / 3 + y - a) ≤ y * (y - a - h / 3)) : False := by
  have x0 : 0 < 1 - a := by linarith
  have q : 0 ≤ 3 * h ^ 2 + (7 / 3 - 3 * y) * h - y := by
    have e : y - a - h / 3 ≤ (1 - a) * (y - h / 3) := by nlinarith [mul_nonneg a0 (by linarith : 0 ≤ 1 - y + h / 3)]
    have := le_of_mul_le_mul_left (by linarith : (1 - a) * ((y - h) * (1 + h)) ≤ (1 - a) * (2 / 3 * (y - h / 3))) x0
    linarith
  have l : (14 * y - 3) / 16 < h := by
    by_contra! c
    have q1 : 3 * ((14 * y - 3) / 16) ^ 2 + (7 / 3 - 3 * y) * ((14 * y - 3) / 16) - y < 0 := by nlinarith [sq_nonneg (y - 119 / 126)]
    have l0 : 0 < (14 * y - 3) / 16 := by linarith
    have : (14 * y - 3) / 16 * (3 * h ^ 2 + (7 / 3 - 3 * y) * h - y) < 0 := by
      nlinarith [mul_nonneg h0 (mul_nonneg l0.le (sub_nonneg.2 c)), mul_nonneg (by linarith : 0 ≤ y) (sub_nonneg.2 c), mul_nonneg h0 (neg_pos.2 q1).le]
    exact absurd (mul_nonneg l0.le q) this.not_ge
  have l0 : 0 < (14 * y - 3) / 16 := by linarith
  have n1 : 0 < 8 * y / 3 - y ^ 2 - 4 / 9 := by nlinarith
  have n2 : 0 < 8 * y / 3 - 2 * y ^ 2 := by nlinarith
  have N : 0 < (8 * y / 3 - y ^ 2 - 4 / 9) * h ^ 2 + (8 * y / 3 - 2 * y ^ 2) * h - y ^ 2 := by
    have N0 : 0 < (8 * y / 3 - y ^ 2 - 4 / 9) * ((14 * y - 3) / 16) ^ 2 + (8 * y / 3 - 2 * y ^ 2) * ((14 * y - 3) / 16) - y ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 y0) (sub_nonneg.2 y1.le), mul_nonneg (mul_nonneg (sub_nonneg.2 y0) (sub_nonneg.2 y1.le)) (by linarith : 0 ≤ y), mul_nonneg (mul_nonneg (sub_nonneg.2 y0) (sub_nonneg.2 y1.le)) (sq_nonneg y)]
    have s : ((14 * y - 3) / 16) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ l0.le l.le 2
    linarith [mul_le_mul_of_nonneg_left s n1.le, mul_le_mul_of_nonneg_left l.le n2.le]
  nlinarith [sq_nonneg (2 * h * a + (y - h * (4 / 3 + y))), mul_nonneg h0 (sub_nonneg.2 c2)]

/-- The two conditions for `d = 1 - y` contradict each other. -/
private theorem third_right {a y h : ℝ} (y1 : y ≤ 2 / 3) (a0 : 0 ≤ a) (ay : a < y) (h0 : 0 ≤ h) (y0 : 0 < y)
    (c1 : (1 - a) * (y - h) * (1 + h) ≤ y * (y - a - (1 - y) * h)) (c2 : h * (1 - a) * (1 - a) ≤ y * (y - a - (1 - y) * h)) : False := by
  have x0 : 0 < 1 - a := by linarith
  have e1 : y * (1 - y) ≤ h ^ 2 + (1 - y) ^ 2 * h := by
    have e : y - a - (1 - y) * h ≤ (1 - a) * (y - (1 - y) * h) := by nlinarith [mul_nonneg a0 (add_nonneg (by linarith : 0 ≤ 1 - y) (mul_nonneg (by linarith : 0 ≤ 1 - y) h0))]
    have := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left e y0.le] : (1 - a) * ((y - h) * (1 + h)) ≤ (1 - a) * (y * (y - (1 - y) * h))) x0
    linarith
  have e2 : 4 * (1 - y) * (h * (1 + h)) ≤ y := by
    refine le_of_mul_le_mul_left (a := y) ?_ y0
    nlinarith [sq_nonneg (2 * h * (1 - a) - y), mul_nonneg h0 (sub_nonneg.2 c2)]
  have hp : 0 < h := by
    rcases h0.eq_or_lt with e | e
    · rw [← e] at e1; nlinarith
    · exact e
  rcases le_total y (1 / 2) with c | c
  · have : y * (1 - y) < h * (1 + h) := by nlinarith [mul_pos hp (by nlinarith : 0 < 1 - (1 - y) ^ 2)]
    nlinarith [mul_lt_mul_of_pos_left this (by linarith : 0 < 4 * (1 - y)), mul_nonneg y0.le (by nlinarith : 0 ≤ 4 * (1 - y) ^ 2 - 1)]
  · have h3 : 1 / 3 < h := by
      by_contra! c'
      nlinarith [mul_nonneg h0 (sub_nonneg.2 c'), mul_nonneg (sq_nonneg (1 - y)) (sub_nonneg.2 c')]
    have : y * (1 - y) + (1 - (1 - y) ^ 2) / 3 < h * (1 + h) := by nlinarith [mul_pos (sub_pos.2 h3) (by nlinarith : 0 < 1 - (1 - y) ^ 2)]
    nlinarith [mul_lt_mul_of_pos_left this (by linarith : 0 < 4 * (1 - y)), mul_nonneg y0.le (by nlinarith : 0 ≤ 4 * (1 - y) ^ 2 + 4 / 3 * (1 - y) * (2 - y) - 1)]

/-- **The second bound**, if the first of the two quotients is large. -/
private theorem Scaled.third {d a y h v F t α : ℝ} (K : Scaled d a y h v F t α) (c : 1 - a ≤ t * y) : 3 * d < 1 := by
  by_contra! hd
  have h0 := K.h0
  have ay := K.ay
  have y0 := K.y0
  have f0 := K.f0
  have R0 := sub_pos.2 K.hy
  have s0 : 0 ≤ d + y - a := by linarith [K.d0]
  have x0 : 0 < 1 - a := by linarith [K.y1]
  have c1 : (1 - a) * (y - h) * (1 + h) ≤ (1 - d) * (y - a - d * h) := by
    linarith [mul_le_mul_of_nonneg_right c (mul_nonneg R0.le (by linarith : 0 ≤ 1 + h)), K.one]
  have c2 : h * (1 - a) * (d + y - a) ≤ y * (y - a - d * h) := by
    linarith [mul_le_mul_of_nonneg_right c (mul_nonneg h0 s0), mul_le_mul_of_nonneg_left K.two' y0.le]
  have mono : ∀ e, e ≤ d → (1 - a) * (y - h) * (1 + h) ≤ (1 - e) * (y - a - e * h) ∧ h * (1 - a) * (e + y - a) ≤ y * (y - a - e * h) := fun e he => by
    have m := mul_le_mul_of_nonneg_right he h0
    exact ⟨c1.trans (mul_le_mul (by linarith) (by linarith) f0.le (by linarith [K.d1])), (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h0 x0.le)).trans (c2.trans (mul_le_mul_of_nonneg_left (by linarith) y0.le))⟩
  rcases le_total (2 / 3) y with k | k
  · obtain ⟨m1, m2⟩ := mono (1 / 3) (by linarith)
    exact third_left k K.y1 K.a0.le ay h0 K.hy (by linarith) (by linarith)
  · obtain ⟨m1, m2⟩ := mono (1 - y) K.bd
    exact third_right k K.a0.le ay h0 y0 (by linarith) (by linarith)

/-! ## Numbers: `α` is not small -/

/-- The part of `alpha_product` without `J`. -/
private theorem alpha_one {a b v d : ℝ} (v0 : 0 ≤ v) (va : v ≤ a) (a1 : a ≤ 1 / 2) (b0 : 0 ≤ b) (b1 : b ≤ 1 / 2) (ad : a ≤ d) (bd : b ≤ d) :
    1 - a - b - d * v ≤ (1 + v) * (1 - b - v) * (d + (1 - a - b)) := by
  have a0 := v0.trans va
  have q0 : 0 ≤ (1 + v) * (1 - b - v) + v := by nlinarith
  rcases le_total a b with c | c
  · nlinarith [mul_nonneg (sub_nonneg.2 bd) q0, mul_nonneg a0 b0, mul_nonneg (mul_nonneg a0 b0) v0, mul_nonneg a0 (sq_nonneg v), mul_nonneg v0 (sub_nonneg.2 (va.trans c)), mul_nonneg (v0.trans (va.trans c)) (sub_nonneg.2 va)]
  · have z0 : 0 ≤ a - b + b ^ 2 := by nlinarith [sq_nonneg b]
    have z1 : 0 ≤ (a - b) * (1 - b) + a * b * (a + b) := add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have z : 0 ≤ (1 + v) * (1 - b - v) * (1 - b) - (1 - a - b) + a * v := by
      rcases a0.eq_or_lt with e | e
      · have : v = 0 := by linarith
        have : b = 0 := by linarith
        subst_vars; norm_num
      · refine nonneg_of_mul_nonneg_right (a := a) ?_ e
        nlinarith [mul_nonneg (sub_nonneg.2 va) z0, mul_nonneg v0 z1, mul_nonneg (mul_nonneg a0 (by linarith : 0 ≤ 1 - b)) (mul_nonneg v0 (sub_nonneg.2 va))]
    nlinarith [mul_nonneg (sub_nonneg.2 ad) q0]

/-- A bound for the part of `alpha_product` with `J`. -/
private theorem alpha_two {a b v d : ℝ} (v0 : 0 ≤ v) (va : v ≤ a) (a1 : a ≤ 1 / 2) (b0 : 0 ≤ b) (b1 : b ≤ 1 / 2) (ad : a ≤ d) (bd : b ≤ d) :
    (d + (1 - a - b)) * ((1 + b) * (2 * b - b ^ 2 + v * (2 - b))) ≤ (d + (1 - a - b)) * (1 + v) + d := by
  have v1 := va.trans a1
  have c0 : 2 * b + b ^ 2 - b ^ 3 - 1 ≤ b - 3 / 8 := by nlinarith [mul_nonneg (sub_nonneg.2 b1) (by nlinarith : 0 ≤ 5 / 4 + b / 2 - b ^ 2)]
  have m : 0 ≤ 1 + b - b ^ 2 := by nlinarith
  -- the bracket minus `1 + v`
  have k : ∀ n M, 0 ≤ n → n ≤ 1 → (n = v ∧ M = b ∧ v ≤ b ∨ n = b ∧ M = v ∧ b ≤ v) → (1 - n) * (2 * b + b ^ 2 - b ^ 3 - 1 + v * (1 + b - b ^ 2)) ≤ M := fun n M n0 n1 h => by
    rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · have := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg v0 (by nlinarith : 0 ≤ 1 / 4 - M + M ^ 2)] : 2 * M + M ^ 2 - M ^ 3 - 1 + n * (1 + M - M ^ 2) ≤ M - 3 / 8 + n * (5 / 4)) (by linarith : 0 ≤ 1 - n)
      nlinarith [mul_nonneg v0 (sub_nonneg.2 h), sq_nonneg (n - 13 / 36)]
    · have e : (1 - n) * (2 * n + n ^ 2 - n ^ 3 - 1) ≤ n ^ 3 * (2 - n) := by
        rcases le_total n (3 / 8) with c | c
        · have := mul_nonneg (by linarith : 0 ≤ 1 - n) (by linarith : 0 ≤ -(2 * n + n ^ 2 - n ^ 3 - 1))
          linarith [mul_nonneg (pow_nonneg n0 3) (by linarith : 0 ≤ 2 - n)]
        · have := mul_le_mul_of_nonneg_left c0 (by linarith : 0 ≤ 1 - n)
          have s : 9 / 64 ≤ n ^ 2 := by nlinarith
          have : 27 / 512 ≤ n ^ 3 := by nlinarith
          nlinarith
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ 2 - n)) (sub_nonneg.2 h)]
  obtain ⟨n, M, n0, n1, h, nm, dn⟩ : ∃ n M, 0 ≤ n ∧ n ≤ 1 ∧ (n = v ∧ M = b ∧ v ≤ b ∨ n = b ∧ M = v ∧ b ≤ v) ∧ M ≤ d ∧ a + b ≥ M + n := by
    rcases le_total v b with c | c
    · exact ⟨v, b, v0, by linarith, .inl ⟨rfl, rfl, c⟩, bd, by linarith⟩
    · exact ⟨b, v, b0, by linarith, .inr ⟨rfl, rfl, c⟩, va.trans ad, by linarith⟩
  have k' := k n M n0 n1 h
  have hM : 0 ≤ M := by rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> assumption
  have small : 2 * b + b ^ 2 - b ^ 3 - 1 + v * (1 + b - b ^ 2) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right v1 m]
  rcases le_total (2 * b + b ^ 2 - b ^ 3 - 1 + v * (1 + b - b ^ 2)) 0 with c | c
  · nlinarith [mul_nonneg (by linarith : 0 ≤ d + (1 - a - b)) (neg_nonneg.2 c)]
  · nlinarith [mul_le_mul_of_nonneg_left small (sub_nonneg.2 nm), mul_nonneg c (by linarith : 0 ≤ a + b - M - n)]

/-- `v + J` is the number `h`. -/
private theorem alpha_product {a b v d J : ℝ} (v0 : 0 ≤ v) (va : v ≤ a) (a1 : a ≤ 1 / 2) (b0 : 0 ≤ b) (b1 : b ≤ 1 / 2) (ad : a ≤ d) (bd : b ≤ d) (X0 : 0 < 1 - a - b) (J0 : 0 ≤ J) (J1 : J ≤ b * (1 - a - b))
    (f0 : 0 ≤ 1 - a - b - d * (v + J)) :
    (1 - a - b - d * (v + J)) * (1 - a - b - d * J) ≤ (1 + (v + J)) * (1 - b - (v + J)) * (1 - a - b + J) * (d + (1 - a - b)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = 1 - a - b := ⟨_, rfl⟩
  have A1 := alpha_one v0 va a1 b0 b1 ad bd
  have A2 := alpha_two v0 va a1 b0 b1 ad bd
  rw [← hX] at A1 A2 X0 J1 f0 ⊢
  have d0 : 0 ≤ d := b0.trans bd
  have s0 : 0 ≤ d + X := by linarith
  have e1 : X * (1 + v) ≤ (1 + v) * (1 - b - v) := by nlinarith
  have e2 : (b + 2 * v + J) * (X + J) ≤ (2 * b - b ^ 2 + v * (2 - b)) * (X * (1 + b)) :=
    mul_le_mul (by nlinarith [mul_nonneg b0 (sub_nonneg.2 va)]) (by linarith) (by linarith) (by nlinarith [mul_nonneg v0 (by linarith : 0 ≤ 2 - b)])
  have E : 0 ≤ (d + X) * ((1 + v) * (1 - b - v)) + d * X - (d + X) * ((b + 2 * v + J) * (X + J)) := by
    linarith [mul_le_mul_of_nonneg_left e1 s0, mul_le_mul_of_nonneg_left e2 s0, mul_le_mul_of_nonneg_left A2 X0.le]
  nlinarith [mul_nonneg X0.le (sub_nonneg.2 A1), mul_nonneg J0 E, mul_nonneg (mul_nonneg d0 J0) f0]

/-- **A bound for `α`.** -/
private theorem Scaled.alpha {d a y h v F t α : ℝ} (K : Scaled d a y h v F t α) (c : t * y < 1 - a) : 1 / 2 ≤ α := by
  by_contra! hα
  have hd := K.half
  have h0 := K.h0
  have ay := K.ay
  have y0 := K.y0
  have f0 := K.f0
  have F0 := K.F0
  have t0 := K.t0
  have R0 := sub_pos.2 K.hy
  have x0 : 0 < 1 - a := by linarith [K.y1]
  have s0 : 0 < d + y - a := by linarith [K.d0]
  have J0 := sub_nonneg.2 K.vh
  have z : t * y * (1 - y) - (1 - a) * (1 - a) < 0 := by nlinarith [mul_lt_mul_of_pos_right c (sub_pos.2 K.y1), mul_pos x0 (sub_pos.2 ay)]
  have k2 : 0 < 2 * (t * y * (1 - y)) + t * y * (y - h) + t * (1 - a) * F - 2 * (1 - a) * (1 - a) - (1 - a) * (a - v) := by
    refine pos_of_mul_pos_right (a := α) ?_ K.α0.le
    nlinarith [K.key, mul_pos (by linarith : 0 < 1 - 2 * α) (neg_pos.2 z)]
  have k3 : y - a + (h - v) < t * F := by
    refine lt_of_mul_lt_mul_left (a := 1 - a) ?_ x0.le
    nlinarith [mul_lt_mul_of_pos_right c (by linarith [K.y1] : 0 < 2 * (1 - y) + (y - h))]
  have U : 0 < y - a + (h - v) := by linarith
  -- a bound for `h - v`
  have j1 : y * (y - a + (h - v)) < y - a - d * (h - v) := by
    refine lt_of_mul_lt_mul_left (a := 1 - a) ?_ x0.le
    have i1 := mul_lt_mul_of_pos_left k3 (mul_pos y0 s0)
    have i2 := mul_lt_mul_of_pos_right c (mul_pos F0 s0)
    have i3 := mul_le_mul_of_nonneg_left K.hFn x0.le
    have i4 := mul_nonneg (mul_nonneg y0.le U.le) (by linarith [K.bd] : 0 ≤ d + y - a - (1 - a))
    linarith
  have j2 : h - v ≤ (1 - y) * (1 - a - (1 - y)) := by nlinarith [mul_nonneg J0 (by linarith [K.bd] : 0 ≤ d + y - 1)]
  have A := alpha_product (b := 1 - y) (d := d) K.v0 K.va (by linarith [K.ad]) (sub_pos.2 K.y1).le (by linarith [K.bd]) K.ad K.bd (by linarith) J0 j2 (by linarith)
  have P : 0 < y * (y - h) * (1 + h) := mul_pos (mul_pos y0 R0) (by linarith)
  have b1 := mul_lt_mul_of_pos_left k3 (mul_pos P s0)
  have b2 := mul_le_mul_of_nonneg_right K.one (mul_pos F0 s0).le
  have b3 := mul_le_mul_of_nonneg_left K.hFn (mul_pos (sub_pos.2 K.d1) f0).le
  have n0 : 0 ≤ y - a - d * (h - v) := (mul_pos y0 U).le.trans j1.le
  have b4 := mul_le_mul_of_nonneg_right (by linarith [K.bd] : 1 - d ≤ y) (mul_nonneg f0.le n0)
  have A' : (y - a - d * h) * (y - a - d * (h - v)) ≤ (1 + h) * (y - h) * (y - a + (h - v)) * (d + y - a) := (le_of_eq (by ring)).trans (A.trans_eq (by ring))
  have b5 := mul_le_mul_of_nonneg_left A' y0.le
  linarith

/-! ## Numbers: the last inequality -/

/-- The last inequality for small `h`. Why: it is a polynomial in `y - 1 / 2` with coefficients that are not negative. -/
private theorem last_small {y h : ℝ} (y0 : 1 / 2 ≤ y) (y1 : y < 1) (h0 : 0 ≤ h) (h1 : h ≤ 7 / 25) :
    ((y - (1 - y) * h - h) * ((y - h) * (1 + h)) + h * (y * (y - (1 - y) * h))) * (2 - y - h) ≤ 3 * y * (y - h) * ((y - h) * (1 + h)) := by
  have z0 := sub_nonneg.2 y0
  have h2 := mul_nonneg h0 (sub_nonneg.2 h1)
  have c0 : 0 ≤ h / 4 * (1 - 3 * h - 3 * h ^ 2 + 6 * h ^ 3) := mul_nonneg (by linarith) (by nlinarith [pow_nonneg h0 3])
  have h3 : h ^ 4 ≤ h ^ 3 := by nlinarith [mul_nonneg (pow_nonneg h0 3) (by linarith : 0 ≤ 1 - h)]
  have c1 : 0 ≤ 1 - 7 * h / 2 + 3 * h ^ 2 / 2 + 3 * h ^ 3 - h ^ 4 := by nlinarith [pow_nonneg h0 3, sq_nonneg h]
  have c2 : 0 ≤ 4 - 5 * h - 9 * h ^ 2 + h ^ 3 := by nlinarith [pow_nonneg h0 3]
  have c3 : 0 ≤ 2 * h ^ 2 + 6 * h + 4 := by positivity
  linarith [mul_nonneg c1 z0, mul_nonneg c2 (pow_nonneg z0 2), mul_nonneg c3 (pow_nonneg z0 3)]

/-- The last inequality for large `h`. Why: the difference is concave in `h`, so it is enough to look at the ends of the interval. -/
private theorem last_large {y h : ℝ} (y0 : 1 / 2 ≤ y) (y1 : y < 1) (h0 : 7 / 25 ≤ h) (h1 : 2 * y - 1 ≤ h) (h2 : h * (2 - y) ≤ y) : ((y - (1 - y) * h) * (1 + y) - h) * (2 - y - h) ≤ 3 * y * (y - h) := by
  -- a concave function of `h`, at two ends `p`, `s`
  have conc : ∀ p s : ℝ, p ≤ h → h ≤ s → 0 ≤ -(2 - y ^ 2) * p ^ 2 + (4 - 4 * y - y ^ 2 + y ^ 3) * p - y * (2 - 2 * y - y ^ 2) → 0 ≤ -(2 - y ^ 2) * s ^ 2 + (4 - 4 * y - y ^ 2 + y ^ 3) * s - y * (2 - 2 * y - y ^ 2) →
      0 ≤ -(2 - y ^ 2) * h ^ 2 + (4 - 4 * y - y ^ 2 + y ^ 3) * h - y * (2 - 2 * y - y ^ 2) := fun p s hp hs P S => by
    rcases (hp.trans hs).eq_or_lt with e | e
    · rwa [show h = p by linarith]
    · refine nonneg_of_mul_nonneg_right (a := s - p) ?_ (sub_pos.2 e)
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 e.le) (by nlinarith : 0 ≤ 2 - y ^ 2)) (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hs))
      nlinarith [mul_nonneg (sub_nonneg.2 hs) P, mul_nonneg (sub_nonneg.2 hp) S]
  have w : 0 < 2 - y := by linarith
  have s : 0 ≤ -(2 - y ^ 2) * (y / (2 - y)) ^ 2 + (4 - 4 * y - y ^ 2 + y ^ 3) * (y / (2 - y)) - y * (2 - 2 * y - y ^ 2) := by
    have e : -(2 - y ^ 2) * (y / (2 - y)) ^ 2 + (4 - 4 * y - y ^ 2 + y ^ 3) * (y / (2 - y)) - y * (2 - 2 * y - y ^ 2) = 2 * y ^ 2 * (1 - y) ^ 2 / (2 - y) ^ 2 := by field_simp; ring
    rw [e]; positivity
  have hs : h ≤ y / (2 - y) := (le_div_iff₀ w).2 h2
  have P : 0 ≤ -(2 - y ^ 2) * h ^ 2 + (4 - 4 * y - y ^ 2 + y ^ 3) * h - y * (2 - 2 * y - y ^ 2) := by
    rcases le_total y (16 / 25) with c | c
    · refine conc _ _ h0 hs ?_ s
      linarith [mul_nonneg (by linarith : 0 ≤ y) (sq_nonneg (y - 547 / 1000)), sq_nonneg (y - 547 / 1000)]
    · refine conc _ _ h1 hs ?_ s
      have := mul_nonneg (sq_nonneg (1 - y)) (by nlinarith : 0 ≤ y ^ 2 + y - 1)
      linarith
  linarith

/-- The bound for the quotient, for all `v`. -/
private theorem last_linear {d a y h v : ℝ} (d0 : 1 / 3 ≤ d) (ad : a ≤ d) (bd : 1 - y ≤ d) (d1 : d ≤ 1 / 2) (y1 : y < 1) (v0 : 0 ≤ v) (va : v ≤ a) (ay : a < y) (h0 : 7 / 25 ≤ h) (h1 : 2 * y - 1 ≤ h) (hF : h * (d + y) ≤ y - d * h) (f0 : 0 ≤ y - d * h) :
    (d + y) * ((y - a - d * h + d * v) * (1 - a + y) - y * v * (d + y - a)) ≤ (y - d * h) * (1 + y) * ((1 - a) * (d + y - a)) := by
  have a0 := v0.trans va
  have y0 : 0 < y := a0.trans_lt ay
  have s1 : 1 ≤ d + y := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = y - d * h := ⟨_, rfl⟩
  have y2 : y < 96 / 125 := by
    by_contra! c
    nlinarith [mul_le_mul h1 (by linarith : 2 / 3 + y ≤ 2 * d + y) (by linarith) (by linarith : 0 ≤ h)]
  have f1 : f ≤ 3 / 5 := by
    rw [hf]
    rcases le_total y (2 / 3) with c | c
    · nlinarith [mul_le_mul bd h0 (by norm_num) (by linarith : 0 ≤ d)]
    · nlinarith [mul_le_mul d0 h1 (by linarith) (by linarith : 0 ≤ d)]
  have e0 : ∀ w, y - a - d * h + d * w = f - a + d * w := fun w => by rw [hf]; ring
  rw [e0, ← hf]
  rw [← hf] at f0 hF
  -- the two ends for `a`, if `v = 0`
  have p0 : f * (1 + y + y * (d + y)) ≤ (d + y) * (1 + y) := by nlinarith [mul_nonneg (by linarith : 0 ≤ d + y - 1) (by nlinarith : 0 ≤ 1 + y - f * y)]
  have p1 : f * y ^ 2 ≤ (d + y - f) * (1 + y - d) := by
    have : f * y ^ 2 ≤ 3 / 5 * (96 / 125) ^ 2 := mul_le_mul f1 (pow_le_pow_left₀ y0.le y2.le 2) (by positivity) (by norm_num)
    have : 2 / 5 * 1 ≤ (d + y - f) * (1 + y - d) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have V0 : (d + y) * ((f - a) * (1 - a + y)) ≤ f * (1 + y) * ((1 - a) * (d + y - a)) := by
    have : 0 ≤ (d + y) * (1 + y) - f * (1 + y + y * (d + y)) + a * (f * (1 + y) - (d + y)) := by
      refine nonneg_of_mul_nonneg_right (a := d) ?_ (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 ad) (sub_nonneg.2 p0), mul_nonneg a0 (sub_nonneg.2 p1)]
    nlinarith [mul_nonneg a0 this]
  -- the two ends, if `v = a`
  have C2 : 0 ≤ (d + y) * (1 - d + y) - f * (1 + y) := by nlinarith
  have fy : f ≤ y := by rw [hf]; nlinarith
  have C1 : f * (1 + y + y * (d + y)) - (1 - d) * (1 + y) * (d + y) - y * (d + y) ^ 2 + d * ((d + y) * (1 - d + y) - f * (1 + y)) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 fy) (by nlinarith : 0 ≤ 1 + y + y * (d + y) - d * (1 + y)), mul_nonneg (by linarith : 0 ≤ d) (sq_nonneg (1 - d))]
  have V1 : (d + y) * ((f - a + d * a) * (1 - a + y) - y * a * (d + y - a)) ≤ f * (1 + y) * ((1 - a) * (d + y - a)) := by
    nlinarith [mul_nonneg a0 (neg_nonneg.2 C1), mul_nonneg a0 (mul_nonneg (sub_nonneg.2 ad) C2)]
  rcases a0.eq_or_lt with e | e
  · have : v = 0 := by linarith
    rw [this]; linarith
  · refine le_of_mul_le_mul_left (a := a) ?_ e
    nlinarith [mul_nonneg (sub_nonneg.2 va) (sub_nonneg.2 V0), mul_nonneg v0 (sub_nonneg.2 V1)]

/-- **The last inequality**, for `α = 1 / 2`. The number `T` is the first quotient. -/
private theorem Scaled.last {d a y h v F t α T : ℝ} (K : Scaled d a y h v F t α) (d0 : 1 / 3 ≤ d) (hR : y - h ≤ 1 - y) (hT : T * (1 - a) = t * y) : (F - h * (1 - T)) * (2 - y - h) ≤ 3 * y * (y - h) := by
  have hd := K.half
  have h0 := K.h0
  have ay := K.ay
  have y0 := K.y0
  have F0 := K.F0
  have t0 := K.t0
  have bd := K.bd
  have R0 := sub_pos.2 K.hy
  have x0 : 0 < 1 - a := by linarith [K.y1]
  have s0 : 0 < d + y - a := by linarith [K.d0]
  have s1 : 1 ≤ d + y := by linarith
  have w0 : 0 < 2 - y - h := by linarith [K.y1, K.hy]
  have dv := mul_le_mul_of_nonneg_left K.va K.d0.le
  -- the bound of `F` for `a = 0`
  have F1 : F * (d + y) ≤ y - d * h := by
    refine le_of_mul_le_mul_right (a := d + y - a) ?_ s0
    have i1 := mul_le_mul_of_nonneg_right K.hFn (by linarith : 0 ≤ d + y)
    have i2 : y - d * h ≤ (1 - d) * (d + y) := by nlinarith [K.d0]
    nlinarith [mul_nonneg K.a0.le (sub_nonneg.2 i2), mul_le_mul_of_nonneg_right dv (by linarith : 0 ≤ d + y)]
  have f0 : 0 < y - d * h := (mul_pos F0 (by linarith)).trans_le F1
  have db := mul_le_mul_of_nonneg_right bd h0
  rcases le_total h (7 / 25) with k | k
  · have M := last_small (by linarith) K.y1 h0 k
    have P : 0 < (y - h) * (1 + h) := mul_pos R0 (by linarith)
    have F2 : F ≤ y - (1 - y) * h := by nlinarith [mul_nonneg F0.le (by linarith : 0 ≤ d + y - 1)]
    have T1 : (y - h) * (1 + h) * T ≤ y * (y - (1 - y) * h) := by
      refine le_of_mul_le_mul_left (a := 1 - a) ?_ x0
      have i1 : y - a - d * h ≤ (1 - a) * (y - (1 - y) * h) := by nlinarith [mul_nonneg K.a0.le (add_nonneg (sub_pos.2 K.y1).le (mul_nonneg (sub_pos.2 K.y1).le h0))]
      have i2 := mul_le_mul (by linarith : 1 - d ≤ y) i1 K.f0.le y0.le
      have i3 : (1 - a) * ((y - h) * (1 + h) * T) = y * (y - h) * t * (1 + h) := by linear_combination (y - h) * (1 + h) * hT
      rw [i3]; linarith [K.one]
    refine le_of_mul_le_mul_right (a := (y - h) * (1 + h)) ?_ P
    have i1 : (F - h * (1 - T)) * ((y - h) * (1 + h)) ≤ (y - (1 - y) * h - h) * ((y - h) * (1 + h)) + h * (y * (y - (1 - y) * h)) := by
      linarith [mul_le_mul_of_nonneg_right F2 P.le, mul_le_mul_of_nonneg_left T1 h0]
    linarith [mul_le_mul_of_nonneg_right i1 w0.le]
  · have hF1 : h * (d + y) ≤ y - d * h := (mul_le_mul_of_nonneg_right K.hF.le (by linarith)).trans F1
    have M := last_large (by linarith) K.y1 k (by linarith) (by nlinarith)
    have V := last_linear d0 K.ad bd (by linarith) K.y1 K.v0 K.va ay k (by linarith) hF1 f0.le
    have i1 : (F + h * T) * (1 - a) ≤ F * (1 - a + y) - y * v := by
      have : h * T * (1 - a) = y * (t * h) := by linear_combination h * hT
      linarith [mul_le_mul_of_nonneg_left K.two y0.le]
    have i2 : (F + h * T) * (d + y) ≤ (y - d * h) * (1 + y) := by
      refine le_of_mul_le_mul_right (a := (1 - a) * (d + y - a)) ?_ (mul_pos x0 s0)
      linarith [mul_le_mul_of_nonneg_right i1 (mul_pos s0 (by linarith : 0 < d + y)).le, mul_le_mul_of_nonneg_right K.hFn (mul_pos (by linarith : 0 < 1 - a + y) (by linarith : 0 < d + y)).le]
    have i3 : F + h * T ≤ (y - (1 - y) * h) * (1 + y) := by
      refine le_of_mul_le_mul_right (a := d + y) ?_ (by linarith)
      have : y - d * h ≤ (y - (1 - y) * h) * (d + y) := by nlinarith [mul_nonneg (by linarith : 0 ≤ y - (1 - y) * h) (by linarith : 0 ≤ d + y - 1)]
      linarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ 1 + y)]
    linarith [mul_le_mul_of_nonneg_right (by linarith : F - h * (1 - T) ≤ (y - (1 - y) * h) * (1 + y) - h) w0.le]

/-- **All cases together.** -/
private theorem Scaled.result {d a y h v F t α T : ℝ} (K : Scaled d a y h v F t α) (hT : T * (1 - a) = t * y) :
    3 * d ≤ 1 ∨ 2 * d < 1 ∧ T < 1 ∧ (F - h * (1 - T)) * (1 - y + α * (y - h)) ≤ y * (y - h) * (1 + α) := by
  have x0 : 0 < 1 - a := by linarith [K.ay, K.y1]
  rcases le_or_gt (3 * d) 1 with hd | hd
  · exact .inl hd
  rcases le_or_gt (1 - a) (t * y) with c | c
  · exact .inl (K.third c).le
  have T1 : T < 1 := lt_of_mul_lt_mul_right (by linarith) x0.le
  have R0 := sub_pos.2 K.hy
  have Fy : F < y := by
    have s0 : 0 < d + y - a := by linarith [K.ay, K.d0]
    refine lt_of_mul_lt_mul_right (K.hFn.trans_lt ?_) s0.le
    nlinarith [mul_nonneg K.d0.le (sub_nonneg.2 K.vh), mul_nonneg (sub_pos.2 K.y1).le (sub_pos.2 K.ay).le, K.bd, K.a0, mul_pos K.d0 K.y0, mul_nonneg (sub_nonneg.2 K.bd) K.y0.le]
  have G1 : F - h * (1 - T) ≤ y := by linarith [mul_nonneg K.h0 (sub_pos.2 T1).le]
  refine .inr ⟨K.half, T1, ?_⟩
  have α0 := K.α0
  have α1 := K.α1
  rcases le_total (1 - y) (y - h) with r | r
  · have := mul_le_mul_of_nonneg_right G1 (add_pos (sub_pos.2 K.y1) (mul_pos α0 R0)).le
    linarith [mul_le_mul_of_nonneg_left r K.y0.le]
  · have A := K.alpha c
    have L := K.last (by linarith) r hT
    have B : (F - h * (1 - T)) * (1 - h) ≤ 2 * y * (y - h) := by
      rcases le_total 0 (F - h * (1 - T)) with g | g
      · linarith [mul_le_mul_of_nonneg_left (by linarith : 3 * (1 - h) ≤ 2 * (2 - y - h)) g]
      · linarith [mul_nonneg (neg_nonneg.2 g) (by linarith [K.hy, K.y1] : 0 ≤ 1 - h), mul_pos K.y0 R0]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - α) (sub_nonneg.2 L), mul_nonneg (by linarith : 0 ≤ 2 * α - 1) (sub_nonneg.2 B)]

/-! ## Numbers: the order of the coordinates -/

/-- The coordinates `(d, x, y)`, `(p, e, z)`, `(r, s, h)` of the three lower vertices, in the order `i`, `j`, `k`, and the products of two normals and of the normal of the base with the edges at the tip. -/
structure Shape (d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂ : ℝ) : Prop where
  d0 : 0 < d
  e0 : 0 < e
  h0 : 0 < h
  z0 : 0 < z
  s0 : 0 < s
  x1 : x < 1
  y1 : y < 1
  p1 : p < 1
  z1 : z < 1
  /-- The case `r = 1` is allowed. -/
  r1 : r ≤ 1
  s1 : s < 1
  h1 : h < 1
  dx : 1 ≤ d + x
  dy : 1 ≤ d + y
  ez : 1 ≤ e + z
  hr : 1 ≤ h + r
  hs : 1 ≤ h + s
  X0 : 0 < x + y - 1
  Y0 : 0 < p + z - 1
  Z0 : 0 < r + s - 1
  two₀₂ : d * h < (x + y - 1) * (r + s - 1)
  two₁₂ : e * h < (p + z - 1) * (r + s - 1)
  pierce₁ : d * (e + z - 1) < p * (x + y - 1)
  pierce₂ : d * (s + h - 1) < r * (x + y - 1)
  sum : d / (d + (x + y - 1)) + e / (e + (p + z - 1)) + h / (h + (r + s - 1)) ≤ 1
  sign : b₀₁ ≤ 0
  g₀₀ : d + x * b₀₁ + y * b₀₂ < 1
  g₀₁ : p + e * b₀₁ + z * b₀₂ = 1
  g₀₂ : r + s * b₀₁ + h * b₀₂ = 1
  g₁₀ : d * b₁₀ + x + y * b₁₂ = 1
  g₁₁ : p * b₁₀ + e + z * b₁₂ < 1
  g₁₂ : r * b₁₀ + s + h * b₁₂ = 1
  below : b₁₂ < 1
  k₀ : d * H₀ + x * H₁ + y * H₂ = 1
  k₁ : p * H₀ + e * H₁ + z * H₂ = 1
  k₂ : r * H₀ + s * H₁ + h * H₂ = 1
  top : H₁ < 1
  order : H₂ < H₁

namespace Shape

variable {d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂ : ℝ} (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂)
include S

/-- The product of the normal at `x i` with the edge to `x k` is positive. -/
theorem b_pos : 0 < b₀₂ := by
  refine pos_of_mul_pos_right (a := z) ?_ S.z0.le
  linarith [S.g₀₁, S.p1, mul_nonneg S.e0.le (neg_nonneg.2 S.sign)]

/-- The first coordinate of the third vertex is larger than that of the first one. -/
theorem dr : d < r := by
  by_contra! c
  have X0 := S.X0
  have X1 : x + y - 1 < y := by linarith [S.x1]
  have r0 : 0 < r := by linarith [S.Z0, S.s1]
  have a1 : h < (x + y - 1) * s := by
    refine lt_of_mul_lt_mul_left (a := d) ?_ S.d0.le
    have : r + s - 1 ≤ r * s := by nlinarith [mul_nonneg (sub_nonneg.2 S.r1) (sub_pos.2 S.s1).le]
    linarith [S.two₀₂, mul_le_mul_of_nonneg_left this X0.le, mul_le_mul_of_nonneg_right c (mul_pos X0 S.s0).le]
  have a2 : h < y * s := a1.trans (mul_lt_mul_of_pos_right X1 S.s0)
  have b := S.b_pos
  have a3 : 0 < s * (r - d) := by
    have e1 : (y - h) * b₀₂ + -b₀₁ * (s - x) < r - d := by linarith [S.g₀₀, S.g₀₂]
    have e2 := mul_lt_mul_of_pos_left e1 S.s0
    rcases le_total x s with k | k
    · have : h < y := a2.trans_le (by nlinarith [S.s1, X0])
      linarith [mul_pos S.s0 (mul_pos (sub_pos.2 this) b), mul_nonneg S.s0.le (mul_nonneg (neg_nonneg.2 S.sign) (sub_nonneg.2 k))]
    · have e3 : s * -b₀₁ ≤ h * b₀₂ := by linarith [S.g₀₂, S.r1]
      have e4 := mul_le_mul_of_nonneg_right e3 (sub_nonneg.2 k)
      have e5 : h * x < y * s := lt_of_le_of_lt (by nlinarith [S.h0, S.x1]) a2
      linarith [mul_pos (sub_pos.2 e5) b]
  linarith [pos_of_mul_pos_right a3 S.s0.le]

/-- The determinant of the coordinates is positive. -/
theorem det_pos : 0 < d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r) := by
  have D : 0 < r * y - d * h := by
    have r0 : 0 < r := by linarith [S.Z0, S.s1]
    have : (x + y - 1) * (r + s - 1) < y * r := mul_lt_mul'' (by linarith [S.x1]) (by linarith [S.s1]) S.X0.le S.Z0.le
    linarith [S.two₀₂]
  have e1 : (1 - H₁) * (d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) = (r * y - d * h) * (1 - (p * b₁₀ + e + z * b₁₂)) := by
    linear_combination (z * r - p * h) * S.g₁₀ + (y * p - d * z) * S.g₁₂ - (z * r - p * h) * S.k₀ - (d * h - y * r) * S.k₁ - (y * p - d * z) * S.k₂
  exact pos_of_mul_pos_right (by rw [e1]; exact mul_pos D (sub_pos.2 S.g₁₁)) (sub_pos.2 S.top).le

/-- The height of `x j` over the base, times the determinant. -/
theorem value₁ : H₁ * (d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) = (p - d) * (y - h) + (r - d) * (z - y) := by
  linear_combination (z * r - p * h) * S.k₀ + (d * h - y * r) * S.k₁ + (y * p - d * z) * S.k₂

/-- The height of `x k` over the base, times the determinant. -/
theorem value₂ : H₂ * (d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) = (p - d) * (s - x) + (r - d) * (x - e) := by
  linear_combination (p * s - e * r) * S.k₀ + (x * r - d * s) * S.k₁ + (d * e - x * p) * S.k₂

/-- The inequality that comes from the order of the heights over the base. -/
theorem slope : (r - p) * ((x + y - 1) - (s + h - 1)) < (r - d) * ((e + z - 1) - (s + h - 1)) := by
  linarith [mul_pos (sub_pos.2 S.order) S.det_pos, S.value₁, S.value₂]

/-- The first coordinate of the second vertex is larger than that of the first one. -/
theorem dp : d < p := by
  by_contra! c
  have a := S.slope
  have b := mul_nonneg (sub_nonneg.2 c) (sub_pos.2 S.pierce₂).le
  have a' := mul_lt_mul_of_pos_left a S.d0
  have := mul_lt_mul_of_pos_left S.pierce₁ (sub_pos.2 S.dr)
  linarith

private theorem J0 : 0 ≤ s + h - 1 := by linarith [S.hs]

/-- If the last coordinate of the second vertex is not larger than that of the third one, then `e < s`. -/
private theorem es (c : z ≤ h) : e < s := by
  have : (p + z - 1) * (r + s - 1) < z * s := mul_lt_mul (by linarith [S.p1]) (by linarith [S.r1]) S.Z0 S.z0.le
  refine lt_of_mul_lt_mul_right (a := h) ?_ S.h0.le
  linarith [S.two₁₂, mul_le_mul_of_nonneg_right c S.s0.le]

/-- The first coordinate of the third vertex is larger than that of the second one. Why: otherwise the three piercing numbers are too large. -/
theorem pr : p < r := by
  rcases S.r1.lt_or_eq with r1 | r1
  swap
  · rw [r1]; exact S.p1
  by_contra! c
  have dr := S.dr
  have sl := S.slope
  have h0 := S.h0
  have X0 := S.X0
  have J0 := S.J0
  -- the two sums with the first normal
  have five : (1 - r) * z ≤ h * (1 - p) := by
    have : e * h < s * z := by
      have : (p + z - 1) * (r + s - 1) < z * s := mul_lt_mul (by linarith [S.p1]) (by linarith [S.r1]) S.Z0 S.z0.le
      linarith [S.two₁₂]
    have : (1 - r) * z = h * (1 - p) - -b₀₁ * (s * z - e * h) := by linear_combination h * S.g₀₁ - z * S.g₀₂
    linarith [mul_nonneg (neg_nonneg.2 S.sign) (sub_pos.2 ‹e * h < s * z›).le]
  have zh : z ≤ h := by
    refine le_of_mul_le_mul_left (a := 1 - r) ?_ (sub_pos.2 r1)
    linarith [mul_le_mul_of_nonneg_left c h0.le]
  have es := S.es zh
  have i1 := mul_pos (sub_pos.2 dr) (by linarith : 0 < (s + h - 1) - (e + z - 1))
  have p1 : 0 < p - r := by
    rcases c.eq_or_lt with k | k
    · rw [k] at sl i1; linarith
    · exact sub_pos.2 k
  have JX : 0 < (x + y - 1) - (s + h - 1) := pos_of_mul_pos_right (by linarith : 0 < (p - r) * ((x + y - 1) - (s + h - 1))) p1.le
  have q1 : h * (p - r) ≤ (1 - r) * (h - z) := by linarith
  have hz : 0 < h - z := pos_of_mul_pos_right ((mul_pos h0 p1).trans_le q1) (sub_pos.2 r1).le
  have six : r - d < (x + y - 1) - (s + h - 1) := by
    refine lt_of_mul_lt_mul_left (a := h * (h - z)) ?_ (mul_pos h0 hz).le
    have k1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith : h - z < (s + h - 1) - (e + z - 1)) (sub_pos.2 dr)) h0
    have k2 := mul_lt_mul_of_pos_left sl h0
    have k3 := mul_le_mul_of_nonneg_right q1 JX.le
    linarith [mul_le_mul_of_nonneg_right (by linarith [S.hr] : 1 - r ≤ h) (mul_pos hz JX).le]
  -- the sum of the piercing numbers
  have A0 : 0 < d + (x + y - 1) := by linarith [S.d0]
  have B0 : 0 < h + (r + s - 1) := by linarith [S.Z0]
  have c1 : 1 - z ≤ e / (e + (p + z - 1)) := by
    rw [le_div_iff₀ (by linarith [S.e0, S.Y0])]
    nlinarith [mul_nonneg (by linarith [S.ez] : 0 ≤ e - (1 - z)) S.z0.le, mul_pos (sub_pos.2 S.z1) (sub_pos.2 S.p1)]
  have c2 : d / (d + (x + y - 1)) + h / (h + (r + s - 1)) < h := by linarith [S.sum]
  rw [div_add_div _ _ A0.ne' B0.ne', div_lt_iff₀ (mul_pos A0 B0)] at c2
  have hX : h * (x + y - 1) < 1 := by nlinarith [S.h1, S.x1, S.y1]
  have k : d ≥ h + (r + s - 1) - 1 := by linarith [S.x1, S.y1]
  have n := mul_nonneg h0.le A0.le
  rcases le_total (h + (r + s - 1) - 1) 0 with q | q
  · nlinarith [mul_nonneg n (neg_nonneg.2 q), mul_pos S.d0 B0]
  · nlinarith [mul_nonneg q (sub_nonneg.2 k), mul_nonneg q (sub_pos.2 hX).le, mul_nonneg (mul_nonneg q S.d0.le) (sub_pos.2 S.h1).le]

/-- The sum of the other two coordinates is larger for the first vertex than for the third one. -/
theorem JX : s + h - 1 < x + y - 1 := by
  by_contra! c
  have X0 := S.X0
  have sl := S.slope
  have I : x + y - 1 < e := by
    have k1 := mul_nonneg (sub_pos.2 S.dp).le (sub_nonneg.2 c)
    have : x + y - 1 < e + z - 1 := by
      refine lt_of_mul_lt_mul_left (a := r - d) ?_ (sub_pos.2 S.dr).le
      linarith
    linarith [S.z1]
  have hX : x + y - 1 ≤ h := by linarith [S.s1]
  have p0 : 0 < 1 + (x + y - 1) := by linarith
  have c0 : (1 - (x + y - 1)) / (1 + (x + y - 1)) ≤ d / (d + (x + y - 1)) := by
    rw [div_le_div_iff₀ p0 (by linarith [S.d0])]
    nlinarith [mul_nonneg X0.le (by linarith [S.dx, S.dy] : 0 ≤ 2 * d - (1 - (x + y - 1)))]
  have c1 : (x + y - 1) / (1 + (x + y - 1)) < e / (e + (p + z - 1)) := by
    rw [div_lt_div_iff₀ p0 (by linarith [S.e0, S.Y0])]
    nlinarith [mul_pos X0 (by linarith [S.p1, S.z1] : 0 < 1 - (p + z - 1))]
  have c2 : (x + y - 1) / (1 + (x + y - 1)) ≤ h / (h + (r + s - 1)) := by
    rw [div_le_div_iff₀ p0 (by linarith [S.h0, S.Z0])]
    nlinarith [mul_pos X0 (by linarith [S.r1, S.s1] : 0 < 1 - (r + s - 1))]
  have e1 : (1 - (x + y - 1)) / (1 + (x + y - 1)) + (x + y - 1) / (1 + (x + y - 1)) + (x + y - 1) / (1 + (x + y - 1)) = 1 := by field_simp; ring
  linarith [S.sum]

/-- `e + z - 1` is larger than `s + h - 1`. -/
private theorem JI : s + h - 1 < e + z - 1 := by
  have := mul_pos (sub_pos.2 S.pr) (sub_pos.2 S.JX)
  exact sub_pos.1 (pos_of_mul_pos_right (this.trans S.slope) (sub_pos.2 S.dr).le)

/-- The last coordinate of the first vertex is larger than that of the third one. -/
theorem hy : h < y := by
  have J0 := S.J0
  have JI := S.JI
  have p0 : 0 < 1 + (s + h - 1) := by linarith
  have c0 : 1 - y ≤ d / (d + (x + y - 1)) := by
    rw [le_div_iff₀ (by linarith [S.d0, S.X0])]
    nlinarith [mul_nonneg (by linarith [S.dy] : 0 ≤ d - (1 - y)) (by linarith [S.X0, S.x1] : 0 ≤ y), mul_pos (sub_pos.2 S.y1) (sub_pos.2 S.x1)]
  have c1 : (s + h - 1) / (1 + (s + h - 1)) < e / (e + (p + z - 1)) := by
    rw [div_lt_div_iff₀ p0 (by linarith [S.e0, S.Y0])]
    nlinarith [mul_nonneg J0 (by linarith [S.p1, S.z1] : 0 ≤ 1 - (p + z - 1)), S.z1]
  have c2 : h / (1 + (s + h - 1)) ≤ h / (h + (r + s - 1)) := div_le_div_of_nonneg_left S.h0.le (by linarith [S.h0, S.Z0]) (by linarith [S.r1])
  have c3 : h ≤ (s + h - 1) / (1 + (s + h - 1)) + h / (1 + (s + h - 1)) := by
    rw [← add_div, le_div_iff₀ p0]
    nlinarith [mul_nonneg J0 (sub_pos.2 S.h1).le]
  linarith [S.sum]

/-- The product of the normal at `x j` with the view is positive. -/
theorem guard : 0 < p * b₁₀ + e + (z - 1) * b₁₂ := by
  have D : 0 < r * y - d * h := by linarith [mul_pos (sub_pos.2 S.dr) (S.h0.trans S.hy), mul_pos S.d0 (sub_pos.2 S.hy)]
  have e1 : (r * y - d * h) * b₁₀ = h * (x + y - 1) - y * (s + h - 1) := by linear_combination (-h) * S.g₁₀ + y * S.g₁₂
  have hh := S.h0
  have k1 : 0 < (r * y - d * h) - p * (y - h) := by linarith [mul_pos (sub_pos.2 S.pr) (S.h0.trans S.hy), mul_pos (sub_pos.2 S.dp) S.h0]
  have k2 : 0 < (r - d) * ((r * y - d * h) * ((e + z - 1) + p * b₁₀)) := by
    have : (r - d) * ((r * y - d * h) * ((e + z - 1) + p * b₁₀)) = (r * y - d * h) * ((r - d) * ((e + z - 1) - (s + h - 1)) - (r - p) * ((x + y - 1) - (s + h - 1))) + (r * (x + y - 1) - d * (s + h - 1)) * ((r * y - d * h) - p * (y - h)) := by
      linear_combination (r - d) * p * e1
    rw [this]
    exact add_pos (mul_pos D (sub_pos.2 S.slope)) (mul_pos (sub_pos.2 S.pierce₂) k1)
  have k3 := pos_of_mul_pos_right (pos_of_mul_pos_right k2 (sub_pos.2 S.dr).le) D.le
  linarith [mul_pos (sub_pos.2 S.below) (sub_pos.2 S.z1)]

end Shape

/-! ## Numbers: the two heights -/

/-- The last inequality, if `d` is small. -/
private theorem small_d {d x y r s h F α : ℝ} (d0 : 3 * d ≤ r) (r1 : r ≤ 1) (s1 : s ≤ 1) (sh : 1 ≤ s + h) (dx : 1 ≤ d + x) (dy : 1 ≤ d + y) (y1 : y < 1) (hF : h < F) (Fy : F < y) (hy : h < y) (gap : (1 - y) * h ≤ y - F) (α0 : 0 < α)
    (el : h * (d + (x + y - 1)) < α * (h * (d + (x + y - 1)) + (F - h) * (r + (s + h - 1)))) : F * (1 - y + α * (y - h)) ≤ y * (y - h) * (1 + 2 * α) := by
  have R0 := sub_pos.2 hy
  have g0 := sub_pos.2 hF
  have y2 : 2 / 3 ≤ y := by linarith
  rcases le_total (1 - y) (y - h) with c | c
  · have := mul_le_mul_of_nonneg_right Fy.le (add_pos (sub_pos.2 y1) (mul_pos α0 R0)).le
    linarith [mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ y), mul_pos α0 (mul_pos (by linarith : 0 < y) R0)]
  · have h3 : 1 / 3 ≤ h := by linarith
    have k1 : y - h < α * ((y - h) + 2 * (F - h)) := by
      have S0 : 2 / 3 ≤ d + (x + y - 1) := by linarith
      have i1 : (y - h) * (r + (s + h - 1)) ≤ 2 * (h * (d + (x + y - 1))) := by
        have := mul_le_mul (by linarith : y - h ≤ 1 / 3) (by linarith : r + (s + h - 1) ≤ 1 + h) (by linarith) (by norm_num)
        linarith [mul_le_mul_of_nonneg_left S0 (by linarith : 0 ≤ h)]
      have T0 : 0 < h * (d + (x + y - 1)) := mul_pos (by linarith) (by linarith)
      refine lt_of_mul_lt_mul_left (a := h * (d + (x + y - 1))) ?_ T0.le
      linarith [mul_lt_mul_of_pos_left el R0, mul_le_mul_of_nonneg_left i1 (mul_pos α0 g0).le]
    have k2 : (y - h) / 2 ≤ (F - h) + α * (y - h) := by
      refine le_of_mul_le_mul_right (a := (y - h) + 2 * (F - h)) ?_ (by linarith)
      nlinarith [mul_lt_mul_of_pos_left k1 R0, sq_nonneg (F - h), sq_nonneg (y - h)]
    have k3 : F * (1 - y) ≤ (y - h) - y * (F - h) := by linarith
    have k4 := mul_le_mul_of_nonneg_right Fy.le (mul_pos α0 R0).le
    have k5 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ y)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - y ≤ y / 2) R0.le]

/-- The bound with the failed view, after a division by `r`. Here `X = x + y - 1`. -/
private theorem scaled_one {D X r s h T w : ℝ} (T0 : 0 < T) (r0 : 0 < r) (r1 : r ≤ 1) (s0 : 0 < s) (s1 : s < 1) (h0 : 0 < h) (D0 : 0 < D) (D1 : D < 1) (X0 : 0 < X) (Z0 : 0 < r + s - 1) (sh : 1 ≤ s + h) (fail : T ≤ w * (D * r) * (r - D * r))
    (P : w * (D * r) * (h + (r + s - 1)) ≤ X * (r + s - 1) - D * r * h) : T * (1 + h) ≤ (1 - D) * (X - D * h) := by
  obtain ⟨k, hk⟩ : ∃ k, k = X * s - D * h := ⟨_, rfl⟩
  have B0 : 0 < h + (r + s - 1) := by linarith
  have rd : 0 < r - D * r := by linarith [mul_pos r0 (sub_pos.2 D1)]
  have i1 : T * (h + (r + s - 1)) ≤ r * (1 - D) * (r * k) := by
    have j1 := mul_le_mul_of_nonneg_right fail B0.le
    have j3 : X * (r + s - 1) - D * r * h ≤ r * k := by
      rw [hk]; linarith [mul_nonneg X0.le (mul_nonneg (sub_nonneg.2 r1) (sub_pos.2 s1).le)]
    have j4 := mul_le_mul_of_nonneg_right (P.trans j3) rd.le
    linarith
  have k0 : 0 < k := pos_of_mul_pos_right (pos_of_mul_pos_right ((mul_pos T0 B0).trans_le i1) (mul_pos r0 (sub_pos.2 D1)).le) r0.le
  have i2 : T * (s + h) ≤ (1 - D) * k := by
    refine le_of_mul_le_mul_right (a := h + (r + s - 1)) ?_ B0
    have q1 : r * r * (s + h) ≤ h + (r + s - 1) := by
      have a1 := mul_nonneg (sub_nonneg.2 sh) (mul_nonneg (sub_nonneg.2 r1) (by linarith : 0 ≤ 1 + r))
      have a2 := mul_nonneg r0.le (sub_nonneg.2 r1)
      linarith
    have q2 := mul_le_mul_of_nonneg_right i1 (by linarith : 0 ≤ s + h)
    have q3 := mul_le_mul_of_nonneg_right q1 (mul_pos (sub_pos.2 D1) k0).le
    linarith
  have i3 : k ≤ s * (X - D * h) := by rw [hk]; linarith [mul_nonneg (mul_pos D0 h0).le (sub_pos.2 s1).le]
  refine le_of_mul_le_mul_left (a := s) ?_ s0
  have i4 : s * (1 + h) ≤ s + h := by linarith [mul_pos h0 (sub_pos.2 s1)]
  linarith [mul_le_mul_of_nonneg_left i4 T0.le, mul_le_mul_of_nonneg_left i3 (sub_pos.2 D1).le]

/-- The bound for `F`, after a division by `r`. Here `J = s + h - 1`. -/
private theorem scaled_two {D X r J F : ℝ} (r1 : r ≤ 1) (X0 : 0 < X) (A0 : 0 < D * r + X) (n0 : 0 ≤ X - D * J) (F1 : F * (D * r + X) = r * X - D * r * J) : F * (D + X) ≤ X - D * J := by
  refine le_of_mul_le_mul_right (a := D * r + X) ?_ A0
  have e1 : F * (D + X) * (D * r + X) = r * (D + X) * (X - D * J) := by linear_combination (D + X) * F1
  have e2 : r * (D + X) ≤ D * r + X := by linarith [mul_nonneg X0.le (sub_nonneg.2 r1)]
  rw [e1]
  linarith [mul_le_mul_of_nonneg_right e2 n0]

/-- The bounds in `Numbers.Mid`, and three more for `x ≤ s`. -/
structure FarMid (d x y p e z r s h w t α F : ℝ) : Prop extends Numbers.Mid d x y p e z r s h t α F where
  far₁ : (1 - x) * h ≤ y * (y - F)
  far₂ : (1 - y) * h ≤ y - F
  /-- The view that fails. -/
  fail : t * y * (y - h) ≤ w * d * (r - d)

variable {d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂ w t α F : ℝ}

/-- The bounds for the two numbers `α` and `F`. Why: these are the length bounds, with the inequality `Shape.slope`. -/
theorem Shape.mid (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂) (t0 : 0 < t)
    (P₁₂ : e * (d + (x + y - 1)) ≤ t * ((p + z - 1) * (x + y - 1) - d * e)) (P₂₁ : t * h * (d + (x + y - 1)) ≤ (r + s - 1) * (x + y - 1) - d * h)
    (xs : x ≤ s) (fail : t * y * (y - h) + (1 - x) * (s - x) ≤ w * d * (r - d)) : ∃ α F, FarMid d x y p e z r s h w t α F := by
  have h0 := S.h0
  have y0 := h0.trans S.hy
  have X0 := S.X0
  have a0 := sub_pos.2 S.x1
  have A0 : 0 < d + (x + y - 1) := by linarith [S.d0]
  obtain ⟨α, F, M⟩ : ∃ α F, Numbers.Mid d x y p e z r s h t α F := Numbers.exists_mid S.d0 S.dp S.pr S.r1 S.x1 S.z1 S.e0 h0 (by linarith [S.hs]) X0 (by linarith [S.dy]) t0 (by linarith [S.slope]) (by linarith) (by linarith)
  have F1 := M.F1
  -- a bound for `F`
  have far : d * h ≤ (y - F) * (d + (x + y - 1)) := by
    have i1 := mul_le_mul_of_nonneg_right S.r1 X0.le
    have i2 := mul_nonneg (by linarith [S.dy] : 0 ≤ d - (1 - y)) X0.le
    linarith [mul_nonneg S.d0.le (sub_nonneg.2 xs)]
  have far₁ : (1 - x) * h ≤ y * (y - F) := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ A0
    have := mul_nonneg (mul_nonneg h0.le (by linarith [S.dx] : 0 ≤ d - (1 - x))) X0.le
    linarith [mul_le_mul_of_nonneg_left far y0.le]
  have far₂ : (1 - y) * h ≤ y - F := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ A0
    have : (1 - y) * (d + (x + y - 1)) ≤ d := by linarith [mul_nonneg (by linarith [S.dy] : 0 ≤ d - (1 - y)) y0.le, mul_pos (sub_pos.2 S.y1) a0]
    linarith [mul_le_mul_of_nonneg_right this h0.le]
  have fail' : t * y * (y - h) ≤ w * d * (r - d) := by linarith [mul_nonneg a0.le (sub_nonneg.2 xs)]
  exact ⟨α, F, M, far₁, far₂, fail'⟩

/-- **The first height.** -/
theorem Shape.first (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂) (t0 : 0 < t) (M : FarMid d x y p e z r s h w t α F) : 0 < w * p * d - e * (1 - x) - t * (1 - z) * y := by
  have tyR := mul_pos (mul_pos t0 (S.h0.trans S.hy)) (sub_pos.2 S.hy)
  have wd : 0 < w * d := pos_of_mul_pos_left (tyR.trans_le M.fail) (sub_pos.2 S.dr).le
  have i1 : α * (t * y * (y - h)) < w * p * d := by
    have := mul_le_mul_of_nonneg_left M.fail M.α0.le
    have e1 : w * p * d = d * (w * d) + α * (w * d * (r - d)) := by rw [M.hp]; ring
    linarith [mul_pos S.d0 wd]
  have i2 := mul_lt_mul_of_pos_right M.n1 (sub_pos.2 S.x1)
  have i3 := mul_lt_mul_of_pos_left M.n2 (mul_pos t0 S.X0)
  have i4 := mul_le_mul_of_nonneg_left M.far₁ (mul_pos t0 M.α0).le
  linarith

/-- The two heights over the base, up to the same factor. -/
private theorem Shape.near (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂) (hp : p = d + α * (r - d)) (close : 0 < H₁ → x * H₂ ≤ t * y * H₁) (c : 0 < x - e + α * (s - x)) :
    0 < (1 - y) - (1 - z) + α * (y - h) ∧ x * (x - e + α * (s - x)) ≤ t * y * ((1 - y) - (1 - z) + α * (y - h)) := by
  have dr := sub_pos.2 S.dr
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = (1 - y) - (1 - z) + α * (y - h) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = x - e + α * (s - x) := ⟨_, rfl⟩
  rw [← hD₂] at c
  rw [← hD₁, ← hD₂]
  have T := S.det_pos
  have v1 := S.value₁
  have v2 := S.value₂
  have ep : p - d = α * (r - d) := by rw [hp]; ring
  rw [ep] at v1 v2
  generalize d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r) = Q at T v1 v2
  have w1 : H₁ * Q = (r - d) * D₁ := by rw [v1, hD₁]; ring
  have w2 : H₂ * Q = (r - d) * D₂ := by rw [v2, hD₂]; ring
  have H2 : 0 < H₂ := pos_of_mul_pos_left (by rw [w2]; exact mul_pos dr c) T.le
  have H1 := H2.trans S.order
  refine ⟨pos_of_mul_pos_right (by rw [← w1]; exact mul_pos H1 T) dr.le, ?_⟩
  refine le_of_mul_le_mul_left (a := r - d) ?_ dr
  have := mul_le_mul_of_nonneg_right (close H1) T.le
  calc _ = x * (H₂ * Q) := by rw [w2]; ring
    _ = x * H₂ * Q := by ring
    _ ≤ t * y * H₁ * Q := this
    _ = t * y * (H₁ * Q) := by ring
    _ = _ := by rw [w1]; ring

/-- The numbers after a division by `r`. -/
private theorem Shape.scaled (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂) (t0 : 0 < t) (M : FarMid d x y p e z r s h w t α F) (P₀₁ : w * d * (h + (r + s - 1)) ≤ (x + y - 1) * (r + s - 1) - d * h)
    (xs : x ≤ s) (close : 0 < H₁ → x * H₂ ≤ t * y * H₁) : Scaled (d / r) (1 - x) y h (1 - s) F t α := by
  have d0 := S.d0
  have h0 := S.h0
  have hy := S.hy
  have y0 := h0.trans hy
  have R0 := sub_pos.2 hy
  have X0 := S.X0
  have r0 : 0 < r := d0.trans S.dr
  have x0 : 0 < x := by linarith [S.y1]
  have α0 := M.α0
  have dr' : d ≤ d / r := by rw [le_div_iff₀ r0]; linarith [mul_nonneg d0.le (sub_nonneg.2 S.r1)]
  have hD : d = d / r * r := by field_simp
  have D1 : d / r < 1 := (div_lt_one r0).2 S.dr
  generalize d / r = D at dr' hD D1
  have D0 : 0 < D := d0.trans_le dr'
  have F1 := M.F1
  have fail := M.fail
  have p2 := S.pierce₂
  rw [hD] at F1 fail P₀₁ p2
  refine ⟨sub_pos.2 S.x1, by linarith [S.dx], by linarith [S.dy], D1, S.y1, by linarith [S.s1], by linarith, by linarith [S.hs], M.hF, hy, by linarith [S.JX], t0, α0, M.α1, ?_, ?_, M.two, ?_⟩
  · have n0 : 0 < (x + y - 1) - D * (s + h - 1) := pos_of_mul_pos_right (a := r) (by linarith) r0.le
    linarith [scaled_two S.r1 X0 (by linarith [mul_pos D0 r0]) n0.le F1]
  · linarith [scaled_one (mul_pos (mul_pos t0 y0) R0) r0 S.r1 S.s0 S.s1 h0 D0 D1 X0 S.Z0 (by linarith [S.hs]) fail P₀₁]
  · have i0 : e < t * (α * F) := by linarith [mul_pos t0 (sub_pos.2 S.z1), M.n1]
    have m0 : 0 < 1 - y + α * (y - h) := add_pos (sub_pos.2 S.y1) (mul_pos α0 R0)
    have near := S.near M.hp close
    have e1 : (1 - (1 - x)) * (1 - (1 - x) + α * ((1 - x) - (1 - s))) = x * ((x - e + α * (s - x)) + e) := by ring
    rw [e1]
    generalize x - e + α * (s - x) = D₂ at near ⊢
    have i1 := mul_lt_mul_of_pos_left i0 x0
    have ty := mul_pos t0 y0
    rcases le_or_gt D₂ 0 with c | c
    · linarith [mul_nonneg x0.le (neg_nonneg.2 c), mul_pos ty m0]
    · linarith [(near c).2, mul_pos ty (sub_pos.2 S.z1)]

/-- **The second height.** -/
theorem Shape.second (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂) (t0 : 0 < t) (M : FarMid d x y p e z r s h w t α F) (P₀₁ : w * d * (h + (r + s - 1)) ≤ (x + y - 1) * (r + s - 1) - d * h)
    (xs : x ≤ s) (close : 0 < H₁ → x * H₂ ≤ t * y * H₁) : 0 < w * p * (p - d) + e * (e - x) + t * (1 - z) * (y - z) := by
  have K := S.scaled t0 M P₀₁ xs close
  have near := S.near M.hp close
  have d0 := S.d0
  have h0 := S.h0
  have hy := S.hy
  have y0 := h0.trans hy
  have R0 := sub_pos.2 hy
  have X0 := S.X0
  have L0 := sub_pos.2 S.z1
  have x0 : 0 < x := by linarith [S.y1]
  have A0 : 0 < d + (x + y - 1) := by linarith
  have r0 : 0 < r := d0.trans S.dr
  obtain ⟨⟨α0, α1, hp, F1, seven, n1, two, n2, hF', Fy⟩, -, far₂, fail'⟩ := M
  have tyR := mul_pos (mul_pos t0 y0) R0
  have ty := mul_pos t0 y0
  have D1m : (1 - y) - (1 - z) + α * (y - h) ≤ 1 - y + α * (y - h) := by linarith
  have xe : x - e ≤ x - e + α * (s - x) := by linarith [mul_nonneg α0.le (sub_nonneg.2 xs)]
  have xe' : x - e < (1 - y) - (1 - z) + α * (y - h) := by linarith [mul_nonneg α0.le (sub_nonneg.2 xs)]
  have zy : z - y ≤ (1 - y) - (1 - z) + α * (y - h) := by linarith [mul_pos α0 R0]
  generalize (1 - y) - (1 - z) + α * (y - h) = D₁ at near D1m xe' zy
  generalize x - e + α * (s - x) = D₂ at near xe
  have hT : t * y / (1 - (1 - x)) * (1 - (1 - x)) = t * y := div_mul_cancel₀ _ (by linarith)
  obtain ⟨T, hT'⟩ : ∃ T, T = t * y / (1 - (1 - x)) := ⟨_, rfl⟩
  rw [← hT'] at hT
  have res := K.result hT
  have T0 : 0 < T := by rw [hT']; exact div_pos ty (by linarith)
  have g3 : 3 * (d / r) ≤ 1 ↔ 3 * d ≤ r := by rw [← mul_div_assoc, div_le_one r0]
  have g2 : 2 * (d / r) < 1 ↔ 2 * d < r := by rw [← mul_div_assoc, div_lt_one r0]
  rw [g3, g2] at res
  have two_d : 2 * d < r := res.elim (fun c => by linarith) fun c => c.1
  have b1 : 1 - y < y := by linarith [S.dy, S.r1]
  -- the first term
  have first : α * (p * (t * y * (y - h))) ≤ d * (w * p * (p - d)) := by
    have e1 : d * (w * p * (p - d)) = α * (p * (w * d * (r - d))) := by
      have : p - d = α * (r - d) := by rw [hp]; ring
      rw [this]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fail' (d0.trans S.dp).le) α0.le
  refine pos_of_mul_pos_right (a := d) ?_ d0.le
  suffices M : d * (e * (x - e) + t * (1 - z) * (z - y)) < α * (p * (t * y * (y - h))) by linarith
  have pd : d * (1 + α) ≤ p := by rw [hp]; linarith [mul_pos α0 (by linarith : 0 < r - 2 * d)]
  rcases le_or_gt D₂ 0 with c | c
  · have i1 := mul_nonneg S.e0.le (by linarith : 0 ≤ -(x - e))
    have i2 : (1 - z) * (z - y) < α * (y - h) * y := by
      have j1 : (1 - z) * (z - y) ≤ (1 - z) * (1 - y) := mul_le_mul_of_nonneg_left (by linarith) L0.le
      have j2 : (1 - z) * (1 - y) < α * (y - h) * y := mul_lt_mul'' (n2.trans_le (mul_le_mul_of_nonneg_left (by linarith) α0.le)) b1 L0.le (sub_pos.2 S.y1).le
      linarith
    have i3 := mul_lt_mul_of_pos_left i2 (mul_pos d0 t0)
    have i4 := mul_lt_mul_of_pos_right S.dp (mul_pos α0 tyR)
    linarith [mul_nonneg d0.le i1]
  obtain ⟨D1p, nr⟩ := near c
  have goal₂ : ∀ G, G * (1 - y + α * (y - h)) * d ≤ y * (y - h) * p → e * (x - e) + t * (1 - z) * (z - y) < t * α * (G * (1 - y + α * (y - h))) → d * (e * (x - e) + t * (1 - z) * (z - y)) < α * (p * (t * y * (y - h))) := fun G g1 g2 => by
    linarith [mul_lt_mul_of_pos_left g2 d0, mul_le_mul_of_nonneg_left g1 (mul_pos t0 α0).le]
  rcases res with c3 | ⟨-, T1, G⟩
  · refine goal₂ F ?_ ?_
    · have el : h * (d + (x + y - 1)) < α * (h * (d + (x + y - 1)) + (F - h) * (r + (s + h - 1))) := by
        have i1 : (x + y - 1) - α * ((x + y - 1) - (s + h - 1)) < t * (α * F) := by linarith [mul_pos t0 L0]
        have i2 := mul_lt_mul_of_pos_left i1 h0
        have i3 := mul_le_mul_of_nonneg_right two (mul_pos α0 (h0.trans hF')).le
        have i4 : h * (x + y - 1) < α * (h * (x + y - 1) + (F - h) * (F + (s + h - 1))) := by linarith
        have i5 := mul_lt_mul_of_pos_right i4 A0
        refine lt_of_mul_lt_mul_left (a := x + y - 1) ?_ X0.le
        have e1 : (F + (s + h - 1)) * (d + (x + y - 1)) = (x + y - 1) * (r + (s + h - 1)) := by linear_combination F1
        have e2 : α * (F - h) * ((F + (s + h - 1)) * (d + (x + y - 1))) = α * (F - h) * ((x + y - 1) * (r + (s + h - 1))) := by rw [e1]
        linarith
      have q := small_d c3 S.r1 S.s1.le (by linarith [S.hs]) S.dx S.dy S.y1 hF' Fy hy far₂ α0 el
      have pd' : d * (1 + 2 * α) ≤ p := by rw [hp]; linarith [mul_nonneg α0.le (by linarith : 0 ≤ r - 3 * d)]
      linarith [mul_le_mul_of_nonneg_right q d0.le, mul_le_mul_of_nonneg_left pd' (mul_pos y0 R0).le]
    · have i2 := mul_lt_mul_of_pos_left xe' S.e0
      have i4 := mul_le_mul_of_nonneg_left zy (mul_pos t0 L0).le
      have i5 := mul_lt_mul_of_pos_right n1 D1p
      have i6 := mul_le_mul_of_nonneg_left D1m (mul_pos t0 (mul_pos α0 (h0.trans hF'))).le
      linarith
  · have G0 : 0 < F - h * (1 - T) := by linarith [mul_pos h0 T0]
    refine goal₂ (F - h * (1 - T)) ?_ ?_
    · linarith [mul_le_mul_of_nonneg_right G d0.le, mul_le_mul_of_nonneg_left pd (mul_pos y0 R0).le]
    · have i1 : D₂ ≤ T * D₁ := by
        refine le_of_mul_le_mul_left (a := x) ?_ x0
        have : x * (T * D₁) = t * y * D₁ := by rw [← hT]; ring
        linarith
      have i2 := mul_le_mul_of_nonneg_left (xe.trans i1) S.e0.le
      have i4 := mul_le_mul_of_nonneg_left zy (mul_pos t0 L0).le
      have i5 := mul_lt_mul_of_pos_right n1 (mul_pos T0 D1p)
      have i7 := mul_le_mul_of_nonneg_right n2.le (mul_pos (mul_pos t0 (sub_pos.2 T1)) D1p).le
      have i6 := mul_le_mul_of_nonneg_left D1m (mul_pos t0 (mul_pos α0 G0)).le
      linarith

/-! ## Examples -/

/-- An instance of the hypotheses of `Scaled`. -/
example : Scaled (3 / 10) (1 / 5) (9 / 10) (1 / 20) (1 / 20) (7 / 10) (59 / 100) (99 / 100) := by constructor <;> norm_num

/-- An instance of the hypotheses of `Shape`: the numbers of `Below.exampleView`. -/
example : Shape (132 / 1500) (1384 / 1500) (1382 / 1500) (1464 / 1500) (666 / 1500) (876 / 1500) (1499 / 1500) (807 / 1500) (694 / 1500) (-2009 / 20394) (1577 / 13596) (438611 / 990005) (10301 * 64500 / 15963830625)
    (101011 * 142500 / 30017953890) (112357 * 66000 / 13903052328) (106471 * 64500 / 13587073866) := by constructor <;> norm_num

end MinimalityExtra.NonpositiveProduct
