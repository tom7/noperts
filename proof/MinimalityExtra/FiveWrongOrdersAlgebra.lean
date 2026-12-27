module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inequalities for a bipyramid over a pentagon

The inequalities for `BipyramidWithFiveWrongOrdersIsLocallyRupert`, in terms of nine positive numbers. The vertex `3` is the origin, and `p`, `e`, `q` are the vertices `5`, `4`, `6`.
The other vertices are `0 = J p + c e + k q`, `1 = i p - d e + f q` and `a 2 = p - b e + m q`. The normals are scaled such that one product is `1`.

- `Nums`: The numbers and the conditions for the faces. The normals of `015`, `016`, `125`, `126`, `045`, `046` are `(1, t, G)`, `(H, s, 1)`, `(1, u₁, G₁)`, `(H₁, r₁, 1)`, `(1, 1, G₄)`, `(H₄, 1, 1)`.
- `Hidden2`, `Hidden3`: There is a view in which the faces at `2` (or at `3`) are hidden.
- `sides`: The plane of `3`, `0`, `1` separates `5` and `4` from `6` and `2`, or the same with `5` and `6` exchanged.
- `criterion`, `s_nonpos`: Conditions for `Hidden2`. The views are close to the edge from `6` to `2` or to the side `01`.
- `limit_a`, `limit_b`: A limit view in the plane of `016`.
- `parallel`: `125` and `046` are parallel, if no view between `0 - 3` and `1 - 3` hides the faces at `3`.
- `front`, `back`, `limit_1`, `hidden3_a`, `hidden3_b`: Conditions for the view along the edge `26`.
-/

@[expose] public section

namespace MinimalityExtra.FiveWrongOrders

structure Nums (J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ : ℝ) : Prop where
  J0 : 0 < J
  c0 : 0 < c
  k0 : 0 < k
  i0 : 0 < i
  d0 : 0 < d
  f0 : 0 < f
  a0 : 0 < a
  b0 : 0 < b
  m0 : 0 < m
  uA : J + c * t + k * G = 1
  uB : i - d * t + f * G = 1
  uC : 1 - b * t + m * G < a
  G1 : G < 1
  vA : J * H + c * s + k = 1
  vB : i * H - d * s + f = 1
  vC : H - b * s + m < a
  H1 : H < 1
  uB₁ : i - d * u₁ + f * G₁ = 1
  uC₁ : 1 - b * u₁ + m * G₁ = a
  uA₁ : J + c * u₁ + k * G₁ < 1
  G₁1 : G₁ < 1
  vB₁ : i * H₁ - d * r₁ + f = 1
  vC₁ : H₁ - b * r₁ + m = a
  vA₁ : J * H₁ + c * r₁ + k < 1
  H₁1 : H₁ < 1
  uB₂ : m * d < b * f
  vB₂ : d < b * i
  uA₄ : J + c + k * G₄ = 1
  G₄1 : G₄ < 1
  vA₄ : J * H₄ + c + k = 1
  H₄1 : H₄ < 1

variable {J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ : ℝ}

/-- There is a view in which the faces at `2` are hidden, and those at the sides `01` and `34` are visible. -/
def Hidden2 (b m t G H s u₁ G₁ H₁ r₁ : ℝ) : Prop :=
  ∃ α β γ : ℝ, α < 0 ∧ γ < 0 ∧ 0 < b * α + β ∧ 0 < m * β + b * γ ∧ 0 < α + β * t + γ * G ∧ 0 < α * H + β * s + γ ∧ α + β * u₁ + γ * G₁ < 0 ∧ α * H₁ + β * r₁ + γ < 0

/-- There is a view in which the faces at `3` are hidden, and those at the sides `12` and `40` are visible. -/
def Hidden3 (b m u₁ G₁ H₁ r₁ G₄ H₄ : ℝ) : Prop :=
  ∃ α β γ : ℝ, 0 < α ∧ 0 < γ ∧ 0 < b * α + β ∧ 0 < m * β + b * γ ∧ 0 < α + β * u₁ + γ * G₁ ∧ 0 < α * H₁ + β * r₁ + γ ∧ 0 < α + β + γ * G₄ ∧ 0 < α * H₄ + β + γ

theorem small {p q r l : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hl : 0 < l) (p' q' r' l' : ℝ) : ∃ y : ℝ, 0 < y ∧ y * p' < p ∧ y * q' < q ∧ y * r' < r ∧ y * l' < l := by
  obtain ⟨y, y0, h⟩ := exists_pos_mul_lt (lt_min (lt_min hp hq) (lt_min hr hl)) (|p'| + |q'| + |r'| + |l'|)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h1
  obtain ⟨h5, h6⟩ := lt_min_iff.1 h2
  have k1 := mul_nonneg y0.le (abs_nonneg p')
  have k2 := mul_nonneg y0.le (abs_nonneg q')
  have k3 := mul_nonneg y0.le (abs_nonneg r')
  have k4 := mul_nonneg y0.le (abs_nonneg l')
  refine ⟨y, y0, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self p') y0.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self q') y0.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self r') y0.le]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self l') y0.le]

section
variable (N : Nums J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄)
include N

/-! ### Views from the direction of `01` to the direction of `12` -/

theorem hidden2_of {X Y : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) (v2 : 0 < X * ((b * J + c) - (b * i - d)) + Y * (a * (b * i - d)))
    (u2 : 0 < X * ((b * k + m * c) - (b * f - m * d)) + Y * (a * (b * f - m * d))) (v3 : X * (J - i) + Y * (a * i - 1) < 0) (u3 : X * (k - f) + Y * (a * f - m) < 0) :
    Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  refine ⟨X * (J - i) + Y * (a * i - 1), X * (c + d) + Y * (b - a * d), X * (k - f) + Y * (a * f - m), v3, u3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have e : X * (J - i) + Y * (a * i - 1) + (X * (c + d) + Y * (b - a * d)) * t + (X * (k - f) + Y * (a * f - m)) * G = Y * (a - (1 - b * t + m * G)) := by
      linear_combination X * N.uA + (Y * a - X) * N.uB
    rw [e]; exact mul_pos Y0 (sub_pos.2 N.uC)
  · have e : (X * (J - i) + Y * (a * i - 1)) * H + (X * (c + d) + Y * (b - a * d)) * s + (X * (k - f) + Y * (a * f - m)) = Y * (a - (H - b * s + m)) := by
      linear_combination X * N.vA + (Y * a - X) * N.vB
    rw [e]; exact mul_pos Y0 (sub_pos.2 N.vC)
  · have e : X * (J - i) + Y * (a * i - 1) + (X * (c + d) + Y * (b - a * d)) * u₁ + (X * (k - f) + Y * (a * f - m)) * G₁ = X * ((J + c * u₁ + k * G₁) - 1) := by
      linear_combination (Y * a - X) * N.uB₁ - Y * N.uC₁
    rw [e]; exact mul_neg_of_pos_of_neg X0 (sub_neg.2 N.uA₁)
  · have e : (X * (J - i) + Y * (a * i - 1)) * H₁ + (X * (c + d) + Y * (b - a * d)) * r₁ + (X * (k - f) + Y * (a * f - m)) = X * ((J * H₁ + c * r₁ + k) - 1) := by
      linear_combination (Y * a - X) * N.vB₁ - Y * N.vC₁
    rw [e]; exact mul_neg_of_pos_of_neg X0 (sub_neg.2 N.vA₁)

theorem first_view (h : b * J + c < b * i - d) (h' : (b * J + c) * (b * f - m * d) ≤ (b * i - d) * (b * k + m * c))
    (h3 : 0 < a * (f * (b * J + c) - k * (b * i - d)) + ((b * i - d) - (b * J + c)) * m) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  have I0 := sub_pos.2 N.vB₂
  have F0 := sub_pos.2 N.uB₂
  have a0 := N.a0
  have p : 0 < a * (i * c + J * d) + ((b * i - d) - (b * J + c)) := by
    linarith [mul_pos a0 (add_pos (mul_pos N.i0 N.c0) (mul_pos N.J0 N.d0))]
  obtain ⟨y, y0, y1, y2, -, -⟩ := small p h3 one_pos one_pos (a * i - 1) (a * f - m) 0 0
  refine hidden2_of N (X := a * (b * i - d)) (Y := (b * i - d) - (b * J + c) + y) (mul_pos a0 I0) (by linarith) ?_ ?_ ?_ ?_
  · have := mul_pos y0 (mul_pos a0 I0)
    linarith
  · have := mul_pos y0 (mul_pos a0 F0)
    have := mul_nonneg a0.le (sub_nonneg.2 h')
    linarith
  · linarith
  · linarith

theorem second_view (h : b * J + c < b * i - d) (h' : (b * i - d) * (b * k + m * c) ≤ (b * J + c) * (b * f - m * d)) (h3 : J * f ≤ k * i) :
    Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  have I0 := sub_pos.2 N.vB₂
  have F0 := sub_pos.2 N.uB₂
  have a0 := N.a0
  have KF : b * k + m * c < b * f - m * d := by
    by_contra! g
    linarith [mul_pos (sub_pos.2 h) F0, mul_nonneg I0.le (sub_nonneg.2 g)]
  have p : 0 < a * (b * (k * i - J * f) + m * (i * c + J * d)) + ((b * f - m * d) - (b * k + m * c)) := by
    linarith [mul_nonneg a0.le (mul_nonneg N.b0.le (sub_nonneg.2 h3)), mul_pos a0 (mul_pos N.m0 (add_pos (mul_pos N.i0 N.c0) (mul_pos N.J0 N.d0)))]
  have q : 0 < a * (m * (f * c + k * d)) + ((b * f - m * d) - (b * k + m * c)) * m := by
    linarith [mul_pos a0 (mul_pos N.m0 (add_pos (mul_pos N.f0 N.c0) (mul_pos N.k0 N.d0))), mul_pos (sub_pos.2 KF) N.m0]
  obtain ⟨y, y0, y1, y2, -, -⟩ := small p q one_pos one_pos (a * i - 1) (a * f - m) 0 0
  refine hidden2_of N (X := a * (b * f - m * d)) (Y := (b * f - m * d) - (b * k + m * c) + y) (mul_pos a0 F0) (by linarith) ?_ ?_ ?_ ?_
  · have := mul_pos y0 (mul_pos a0 I0)
    have := mul_nonneg a0.le (sub_nonneg.2 h')
    linarith
  · have := mul_pos y0 (mul_pos a0 F0)
    linarith
  · linarith
  · linarith

/-- Lemma N. -/
theorem sides (h : b * J + c < b * i - d) (hC : ¬ Hidden2 b m t G H s u₁ G₁ H₁ r₁) :
    (J * f < k * i ∧ (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c)) ∨
      (k * i < J * f ∧ (b * i - d) * (b * k + m * c) < (b * J + c) * (b * f - m * d) ∧ b * k + m * c < b * f - m * d) := by
  have KF : (b * i - d) * (b * k + m * c) < (b * J + c) * (b * f - m * d) → b * k + m * c < b * f - m * d := fun h' => by
    by_contra! g
    linarith [mul_pos (sub_pos.2 h) (sub_pos.2 N.uB₂), mul_nonneg (sub_pos.2 N.vB₂).le (sub_nonneg.2 g)]
  have p : k * i ≤ J * f → 0 < a * (f * (b * J + c) - k * (b * i - d)) + ((b * i - d) - (b * J + c)) * m := fun h' => by
    linarith [mul_nonneg N.a0.le (mul_nonneg N.b0.le (sub_nonneg.2 h')), mul_pos N.a0 (add_pos (mul_pos N.f0 N.c0) (mul_pos N.k0 N.d0)), mul_pos (sub_pos.2 h) N.m0]
  rcases lt_or_ge (J * f) (k * i) with g | g
  · rcases lt_or_ge ((b * J + c) * (b * f - m * d)) ((b * i - d) * (b * k + m * c)) with g' | g'
    · exact .inl ⟨g, g'⟩
    · exact (hC (second_view N h g' g.le)).elim
  · rcases lt_or_ge ((b * i - d) * (b * k + m * c)) ((b * J + c) * (b * f - m * d)) with g' | g'
    · rcases g.lt_or_eq with g | g
      · exact .inr ⟨g, g', KF g'⟩
      · exact (hC (second_view N h g'.le g.ge)).elim
    · exact (hC (first_view N h g' (p g))).elim

/-! ### Equations -/

theorem eq_t : (c * f + d * k) * t = (f - k) + (k * i - J * f) := by linear_combination f * N.uA - k * N.uB
theorem eq_H : (c + d) * (H * t - s) = (k - f) * (1 - G * H) := by linear_combination H * N.uA - H * N.uB - N.vA + N.vB
theorem eq_s : (c * i + d * J) * s = (i - J) - (k * i - J * f) := by linear_combination i * N.vA - J * N.vB

theorem cd0 : 0 < c + d := add_pos N.c0 N.d0

theorem GH1 : G * H < 1 := by
  have cd := cd0 N
  have μ0 : 0 < c * i + d * J := add_pos (mul_pos N.c0 N.i0) (mul_pos N.d0 N.J0)
  have ν0 : 0 < c * f + d * k := add_pos (mul_pos N.c0 N.f0) (mul_pos N.d0 N.k0)
  have e1 : (c * f + d * k) * G = (c + d) - (c * i + d * J) := by linear_combination d * N.uA + c * N.uB
  have e2 : (c * i + d * J) * H = (c + d) - (c * f + d * k) := by linear_combination d * N.vA + c * N.vB
  by_contra! h
  rcases lt_or_ge 0 G with g | g
  · linarith [mul_pos g (sub_pos.2 N.H1), N.G1]
  · have g1 : (c + d) - (c * i + d * J) ≤ 0 := by rw [← e1]; exact mul_nonpos_of_nonneg_of_nonpos ν0.le g
    have e : (c * i + d * J) * (c * f + d * k) * (G * H) = ((c + d) - (c * i + d * J)) * ((c + d) - (c * f + d * k)) := by rw [← e1, ← e2]; ring
    linarith [mul_nonneg (mul_pos μ0 ν0).le (sub_nonneg.2 h), mul_pos cd ν0, mul_nonneg cd.le (neg_nonneg.2 g1)]

theorem H₁H : H₁ < H := by
  refine sub_pos.1 (pos_of_mul_pos_right (a := c * i + d * J) ?_ (add_pos (mul_pos N.c0 N.i0) (mul_pos N.d0 N.J0)).le)
  linarith [mul_pos N.d0 (sub_pos.2 N.vA₁), congrArg (d * ·) N.vA, congrArg (c * ·) N.vB, congrArg (c * ·) N.vB₁]

/-! ### Views close to the edge from `6` to `2` -/

theorem hidden2_of' {h r : ℝ} (h0 : 0 < h) (h1 : h < 1) (r0 : 0 < r) (rm : r < m) (u0 : h + r * G < b * t) (v0 : h * H + r < b * s) (u1 : 1 + m * G₁ - a < h + r * G₁)
    (v1 : H₁ + m - a < h * H₁ + r) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ :=
  ⟨-h, b, -r, by linarith, by linarith, by linarith [mul_pos N.b0 (sub_pos.2 h1)], by linarith [mul_pos N.b0 (sub_pos.2 rm)], by linarith, by linarith, by linarith [N.uC₁], by linarith [N.vC₁]⟩

/-- The view `6 - 2`, moved a little. -/
theorem near_edge {r : ℝ} (r0 : 0 ≤ r) (ra : m - a ≤ r) (rm : r < m) (u0 : 1 + r * G < b * t) (v0 : H + r < b * s) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  have p : 0 < a - (m - r) * G₁ := by linarith [mul_pos (sub_pos.2 rm) (sub_pos.2 N.G₁1)]
  obtain ⟨y, y0, y1, y2, y3, y4⟩ := small (sub_pos.2 rm) one_pos p (show 0 < b * s - H - r by linarith) 1 1 (1 - G₁) (1 - H)
  refine hidden2_of' N (h := 1 - y) (r := r + y) (by linarith) (by linarith) (by linarith) (by linarith) ?_ (by linarith) (by linarith) ?_
  · linarith [mul_pos y0 (sub_pos.2 N.G1)]
  · linarith [mul_pos y0 (sub_pos.2 N.H₁1)]

theorem near_wall (kf : f ≤ k) (s0 : 0 < s) (H0 : 0 < H) (h1 : b * s ≤ H) (hu : u₁ * H < s) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  have b0 := N.b0
  have gh := GH1 N
  obtain ⟨h, hh⟩ : ∃ h, h = b * s / H := ⟨_, rfl⟩
  have e : h * H = b * s := by rw [hh, div_mul_cancel₀ _ H0.ne']
  have h0 : 0 < h := by rw [hh]; exact div_pos (mul_pos b0 s0) H0
  have h1' : h ≤ 1 := by rw [hh]; exact (div_le_one H0).2 h1
  have ht : h ≤ b * t := by
    have : 0 ≤ H * t - s := nonneg_of_mul_nonneg_right (by rw [eq_H N]; exact mul_nonneg (sub_nonneg.2 kf) (sub_pos.2 gh).le) (cd0 N)
    refine le_of_mul_le_mul_right (a := H) ?_ H0
    linarith [mul_nonneg b0.le this]
  have p1 : 0 < h - b * u₁ := by
    refine pos_of_mul_pos_left (b := H) ?_ H0.le
    linarith [mul_pos b0 (sub_pos.2 hu)]
  have p2 : 0 < h * H₁ - (H₁ + m - a) := by
    refine pos_of_mul_pos_left (b := H) ?_ H0.le
    have k1 := mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 (H₁H N)).le
    have k2 := mul_pos H0 (show 0 < a - m - (H - b * s) by linarith [N.vC])
    have e' : (h * H₁ - (H₁ + m - a)) * H = (H - b * s) * (H - H₁) + H * (a - m - (H - b * s)) := by linear_combination H₁ * e
    rw [e']; linarith
  obtain ⟨y, y0, y1, y2, y3, y4⟩ := small N.m0 h0 p1 p2 (H / 2) 1 (1 - H / 2 * G₁) (H₁ - H / 2)
  have yH := mul_pos y0 H0
  refine hidden2_of' N (h := h - y) (r := y * (H / 2)) (by linarith) (by linarith) (by linarith) y1 ?_ (by linarith) ?_ (by linarith)
  · linarith [mul_pos y0 (sub_pos.2 gh)]
  · linarith [N.uC₁]

/-- The criterion for a view in which the faces at `2` are hidden. -/
theorem criterion (kf : f ≤ k) (s0 : 0 < s) (H0 : 0 < H) (hu : u₁ * H < s) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  have b0 := N.b0
  have gh := GH1 N
  rcases le_or_gt (b * s) H with h | h
  · exact near_wall N kf s0 H0 h hu
  have ht : 0 ≤ H * t - s := nonneg_of_mul_nonneg_right (by rw [eq_H N]; exact mul_nonneg (sub_nonneg.2 kf) (sub_pos.2 gh).le) (cd0 N)
  have ht' := mul_nonneg b0.le ht
  rcases le_or_gt m a with ma | ma
  · refine near_edge N le_rfl (by linarith) N.m0 ?_ (by linarith)
    have : 0 < b * t - 1 := pos_of_mul_pos_right (a := H) (by linarith) H0.le
    linarith
  · refine near_edge N (r := m - a) (by linarith) le_rfl (by linarith [N.a0]) ?_ (by linarith [N.vC])
    have : 0 < b * t - 1 - (m - a) * G := pos_of_mul_pos_right (a := H) (by linarith [N.vC, mul_pos (sub_pos.2 ma) (sub_pos.2 gh)]) H0.le
    linarith

/-! ### Lemma M -/

theorem near_side (h : b * J + c < b * i - d) (kf : k ≤ f) (h1 : J * f < k * i) (ma : m < a) (bt : b * t ≤ 1) : Hidden2 b m t G H s u₁ G₁ H₁ r₁ := by
  have b0 := N.b0
  have cd := cd0 N
  have gh := GH1 N
  have e1 : b * (f - k) * G = (c + d) * (b * t) - b * (i - J) := by linear_combination b * N.uB - b * N.uA
  have e2 := eq_H N
  have q : b * (f - k) * G < -((c + d) * (1 - b * t)) := by rw [e1]; linarith
  have G0 : G < 0 := by
    by_contra! g
    linarith [mul_nonneg (mul_nonneg b0.le (sub_nonneg.2 kf)) g, mul_nonneg cd.le (sub_nonneg.2 bt)]
  rcases lt_or_ge (1 - b * t + m * G) 0 with g | g
  · -- the edge from `6` to `2`
    have q' : (1 - b * t) / (-G) < b * s - H := by
      rw [div_lt_iff₀ (neg_pos.2 G0)]
      refine lt_of_mul_lt_mul_left (a := c + d) ?_ cd.le
      have k1 := mul_pos (show 0 < -((c + d) * (1 - b * t)) - b * (f - k) * G by linarith) (sub_pos.2 gh)
      have k2 : (c + d) * ((b * s - H) * -G) = -G * (b * (f - k) * (1 - G * H)) + (c + d) * (G * H) * (1 - b * t) := by linear_combination (b * G) * e2
      rw [k2]; linarith
    have q2 : (1 - b * t) / (-G) < m := by rw [div_lt_iff₀ (neg_pos.2 G0)]; linarith
    obtain ⟨r, r1, r2⟩ := exists_between (lt_min q2 q')
    obtain ⟨r2, r3⟩ := lt_min_iff.1 r2
    have r0 : 0 ≤ r := (div_nonneg (sub_nonneg.2 bt) (neg_pos.2 G0).le).trans r1.le
    rw [div_lt_iff₀ (neg_pos.2 G0)] at r1
    exact near_edge N r0 (by linarith) r2 (by linarith) (by linarith)
  · have mG := mul_pos N.m0 (neg_pos.2 G0)
    have t0 : 0 < t := by
      refine pos_of_mul_pos_right (a := c * f + d * k) ?_ (add_pos (mul_pos N.c0 N.f0) (mul_pos N.d0 N.k0)).le
      rw [eq_t N]; linarith
    have bt0 := mul_pos b0 t0
    have q1 : (c + d) * m < b * (f - k) := by
      by_contra! g'
      linarith [mul_nonneg (sub_nonneg.2 g') (neg_pos.2 G0).le, mul_nonneg cd.le g]
    have p1 : 0 < b * s - (b * t - m * G) * H - m := by
      refine pos_of_mul_pos_right (a := c + d) ?_ cd.le
      have k1 := mul_pos (sub_pos.2 q1) (sub_pos.2 gh)
      have e : (c + d) * (b * s - (b * t - m * G) * H - m) = (b * (f - k) - (c + d) * m) * (1 - G * H) := by linear_combination (-b) * e2
      rw [e]; exact k1
    have p2 : 0 < b * t - m * G - 1 + a := by linarith [N.uC]
    have p3 : 0 < (b * t - m * G) * H₁ - H₁ + a := by linarith [mul_nonneg g (sub_pos.2 N.H₁1).le]
    obtain ⟨y, y0, y1, y2, y3, y4⟩ := small (lt_min N.m0 (show 0 < b * t - m * G by linarith)) p1 p2 p3 (1 + (1 - G)) (-1 - (1 - G) * H) ((1 - G) + G₁) ((1 - G) * H₁ + 1)
    obtain ⟨y1, y5⟩ := lt_min_iff.1 y1
    have yG := mul_pos y0 (neg_pos.2 G0)
    exact hidden2_of' N (h := b * t - m * G - y * (1 - G)) (r := m - y) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- Lemma M. -/
theorem s_nonpos (h : b * J + c < b * i - d) (kf : k ≤ f) (h1 : J * f < k * i) (h2 : (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c))
    (hC : ¬ Hidden2 b m t G H s u₁ G₁ H₁ r₁) : s ≤ 0 := by
  by_contra! s0
  have b0 := N.b0
  have es := eq_s N
  have s1 : 0 < (i - J) - (k * i - J * f) := by rw [← es]; exact mul_pos (add_pos (mul_pos N.c0 N.i0) (mul_pos N.d0 N.J0)) s0
  rcases le_or_gt a m with am | am
  · refine hC (first_view N h h2.le ?_)
    suffices 0 < f * (b * J + c) - k * (b * i - d) + ((b * i - d) - (b * J + c)) by
      linarith [mul_pos N.a0 this, mul_nonneg (sub_pos.2 h).le (sub_nonneg.2 am)]
    have Jc : 0 < b * J + c := add_pos (mul_pos b0 N.J0) N.c0
    rcases lt_or_ge k 1 with k1 | k1
    · linarith [mul_nonneg Jc.le (sub_nonneg.2 kf), mul_pos (sub_pos.2 h) (sub_pos.2 k1)]
    · rcases k1.lt_or_eq with k1 | k1
      · have f1 : 0 < f - 1 := by linarith
        linarith [mul_pos b0 s1, mul_pos N.c0 f1, mul_pos N.d0 (sub_pos.2 k1)]
      · subst k1
        have f1 : 0 < f - 1 := pos_of_mul_pos_right (a := J) (by linarith) N.J0.le
        linarith [mul_pos Jc f1]
  · rcases le_or_gt (b * t) 1 with bt | bt
    · exact hC (near_side N h kf h1 am bt)
    · refine hC (near_edge N le_rfl (by linarith) N.m0 (by linarith) ?_)
      rcases le_or_gt H 0 with H0 | H0
      · linarith [mul_pos b0 s0]
      · have : H * t - s ≤ 0 := by
          by_contra! g
          have := mul_pos (cd0 N) g
          rw [eq_H N] at this
          linarith [mul_nonneg (sub_nonneg.2 kf) (sub_pos.2 (GH1 N)).le]
        linarith [mul_pos H0 (sub_pos.2 bt), mul_nonneg b0.le (neg_nonneg.2 this)]

/-- `1 < k`, or the faces `016` and `345` are parallel. -/
theorem one_lt_k (kf : k ≤ f) (h1 : J * f < k * i) (s0 : s ≤ 0) : 1 < k ∨ H = 0 ∧ s = 0 := by
  have t0 : 0 < t := by
    refine pos_of_mul_pos_right (a := c * f + d * k) ?_ (add_pos (mul_pos N.c0 N.f0) (mul_pos N.d0 N.k0)).le
    rw [eq_t N]; linarith
  have h : H * t - s ≤ 0 := by
    by_contra! g
    have := mul_pos (cd0 N) g
    rw [eq_H N] at this
    linarith [mul_nonneg (sub_nonneg.2 kf) (sub_pos.2 (GH1 N)).le]
  have H0 : H ≤ 0 := by
    by_contra! g
    linarith [mul_pos g t0]
  have vA := N.vA
  rcases H0.lt_or_eq with H0 | H0
  · exact .inl (by linarith [mul_pos N.J0 (neg_pos.2 H0), mul_nonneg N.c0.le (neg_nonneg.2 s0)])
  · rcases s0.lt_or_eq with s0 | s0
    · exact .inl (by rw [H0] at vA; linarith [mul_pos N.c0 (neg_pos.2 s0)])
    · exact .inr ⟨H0, s0⟩

/-! ### Lemma W -/

theorem limit_a (kf : f ≤ k) (iJ : i ≤ J) : ∃ x : ℝ, 0 ≤ x ∧ (i - J) - x * J ≤ 0 ∧ (f - k) + x * (1 - k) ≤ 0 ∧ 0 ≤ ((i - J) - x * J) + (-(c + d) - x * c) * u₁ + ((f - k) + x * (1 - k)) * G₁ :=
  ⟨0, le_rfl, by linarith, by linarith, by linarith [N.uB₁, N.uA₁]⟩

theorem limit_b (iJ : J < i) (s0 : s ≤ 0) (h : u₁ ≤ s * G₁) :
    ∃ x : ℝ, 0 ≤ x ∧ (i - J) - x * J ≤ 0 ∧ (f - k) + x * (1 - k) ≤ 0 ∧ 0 ≤ ((i - J) - x * J) + (-(c + d) - x * c) * u₁ + ((f - k) + x * (1 - k)) * G₁ := by
  have J0 := N.J0
  obtain ⟨x, hx⟩ : ∃ x, x = (i - J) / J := ⟨_, rfl⟩
  have e : x * J = i - J := by rw [hx, div_mul_cancel₀ _ J0.ne']
  have w0 : 0 < c * i + d * J := add_pos (mul_pos N.c0 N.i0) (mul_pos N.d0 N.J0)
  have e3 : J * ((f - k) + x * (1 - k)) = (c * i + d * J) * s := by rw [eq_s N]; linear_combination (1 - k) * e
  have e1 : J * (((i - J) - x * J) + (-(c + d) - x * c) * u₁ + ((f - k) + x * (1 - k)) * G₁) = (c * i + d * J) * (s * G₁ - u₁) := by
    linear_combination (-J - c * u₁) * e + G₁ * e3
  refine ⟨x, by rw [hx]; exact div_nonneg (sub_pos.2 iJ).le J0.le, by linarith, ?_, ?_⟩
  · by_contra! g
    have := mul_pos J0 g
    rw [e3] at this
    linarith [mul_nonneg w0.le (neg_nonneg.2 s0)]
  · exact nonneg_of_mul_nonneg_right (by rw [e1]; exact mul_nonneg w0.le (sub_nonneg.2 h)) J0

theorem slope {α β γ : ℝ} (hα : α < 0) (hγ : γ < 0) (v0 : α * H + β * s + γ < 0) (u1 : 0 < α + β * u₁ + γ * G₁) (hu : u₁ ≤ 0) (g : 0 ≤ G₁) : u₁ ≤ s * G₁ := by
  have k1 := mul_nonneg (neg_pos.2 hγ).le g
  have hβ : β < 0 := by
    by_contra! h
    linarith [mul_nonneg h (neg_nonneg.2 hu)]
  have k2 := mul_nonneg g (neg_pos.2 v0).le
  have k3 : 0 < 1 - G₁ * H := by
    rcases le_or_gt H 0 with h | h
    · linarith [mul_nonneg g (neg_nonneg.2 h)]
    · linarith [mul_pos (sub_pos.2 N.G₁1) h, N.H1]
  have k4 := mul_pos (neg_pos.2 hα) k3
  by_contra! h
  linarith [mul_pos (neg_pos.2 hβ) (sub_pos.2 h)]

/-- The view `r (5 - 1) - (2 - 1)`, in which `346` is seen from the side. -/
theorem label_slope {r : ℝ} (hu : 0 < u₁) (v3 : a * r * (1 - i) - (1 - a * i) = 0) (u3 : 0 < a * r * (0 - f) - (m - a * f))
    (v0 : (a * r * (1 - i) - (1 - a * i)) * H + (a * r * d + (b - a * d)) * s + (a * r * (0 - f) - (m - a * f)) ≤ 0) : u₁ ≤ s * G₁ := by
  have e : (a * r * d + (b - a * d)) * u₁ + (a * r * (0 - f) - (m - a * f)) * G₁ = 0 := by linear_combination (a - a * r) * N.uB₁ - N.uC₁ - v3
  rw [v3] at v0
  by_contra! g
  linarith [mul_pos u3 (sub_pos.2 g), mul_nonneg hu.le (neg_nonneg.2 v0), congrArg (s * ·) e]

/-! ### Lemma T5 -/

theorem parallel (h1 : J * f < k * i) (h2 : (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c)) (e2 : H₄ ≤ i * H₄ - d + f) (f2 : G₁ ≤ J + c * u₁ + k * G₁)
    (hD : ¬ Hidden3 b m u₁ G₁ H₁ r₁ G₄ H₄) : G₁ < 0 ∧ u₁ = G₁ ∧ G₁ * H₄ = 1 := by
  have I0 := sub_pos.2 N.vB₂
  have F0 := sub_pos.2 N.uB₂
  have cd := cd0 N
  have b0 := N.b0
  -- the other faces
  have w4 : i * H₄ - d + f < i - d + f * G₄ := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := k) ?_ N.k0.le)
    have e : k * ((i - d + f * G₄) - (i * H₄ - d + f)) = (k * i - J * f) * (1 - H₄) := by linear_combination f * N.uA₄ - f * N.vA₄
    rw [e]; exact mul_pos (sub_pos.2 h1) (sub_pos.2 N.H₄1)
  have w1 : J + c * u₁ + k * G₁ < J * H₁ + c * r₁ + k := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := b * (b * i - d)) ?_ (mul_pos b0 I0).le)
    have e : b * (b * i - d) * ((J * H₁ + c * r₁ + k) - (J + c * u₁ + k * G₁)) = ((b * i - d) * (b * k + m * c) - (b * J + c) * (b * f - m * d)) * (1 - G₁) := by
      linear_combination (b * (b * J + c)) * (N.vB₁ - N.uB₁) - (b * (d * J + c * i)) * (N.vC₁ - N.uC₁)
    rw [e]; exact mul_pos (sub_pos.2 h2) (sub_pos.2 N.G₁1)
  have key : ∀ X Y : ℝ, 0 < X → 0 < Y → 0 < Y + X * (J + c * u₁ + k * G₁) → 0 < X + Y * (i * H₄ - d + f) → False := fun X Y X0 Y0 p q => by
    refine hD ⟨X * J + Y * i, X * c - Y * d, X * k + Y * f, add_pos (mul_pos X0 N.J0) (mul_pos Y0 N.i0), add_pos (mul_pos X0 N.k0) (mul_pos Y0 N.f0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [mul_pos X0 (add_pos (mul_pos b0 N.J0) N.c0), mul_pos Y0 I0]
    · linarith [mul_pos X0 (add_pos (mul_pos b0 N.k0) (mul_pos N.m0 N.c0)), mul_pos Y0 F0]
    · linarith [congrArg (Y * ·) N.uB₁]
    · linarith [congrArg (Y * ·) N.vB₁, mul_pos X0 (sub_pos.2 w1)]
    · linarith [congrArg (X * ·) N.uA₄, mul_pos Y0 (sub_pos.2 w4)]
    · linarith [congrArg (X * ·) N.vA₄]
  have eH : c * (i * H₄ - d + f) + d = (c * i + d * J) * H₄ + (c * f + d * k) := by linear_combination (-d) * N.vA₄
  have eG : c + d * (J + c * u₁ + k * G₁) = (c * i + d * J) + (c * f + d * k) * G₁ := by linear_combination (-c) * N.uB₁
  have ν0 : 0 < c * f + d * k := add_pos (mul_pos N.c0 N.f0) (mul_pos N.d0 N.k0)
  have μν : c + d < (c * i + d * J) + (c * f + d * k) := by
    have e1 : (c * f + d * k) * G = (c + d) - (c * i + d * J) := by linear_combination d * N.uA + c * N.uB
    linarith [mul_pos ν0 (sub_pos.2 N.G1)]
  set g := J + c * u₁ + k * G₁ with hg
  set h := i * H₄ - d + f with hh
  have g0 : g < 0 := by
    by_contra! g0
    exact key (1 + |h|) 1 (by positivity) one_pos (by linarith [mul_nonneg (show 0 ≤ 1 + |h| by positivity) g0]) (by linarith [neg_abs_le h])
  have h0 : h < 0 := by
    by_contra! h0
    exact key 1 (1 + |g|) one_pos (by positivity) (by linarith [neg_abs_le g]) (by linarith [mul_nonneg (show 0 ≤ 1 + |g| by positivity) h0])
  have gh : 1 ≤ g * h := by
    by_contra! gh
    obtain ⟨y, y1, y2⟩ := exists_between (show -g < 1 / -h by rw [lt_div_iff₀ (neg_pos.2 h0)]; linarith)
    rw [lt_div_iff₀ (neg_pos.2 h0)] at y2
    exact key 1 y one_pos (by linarith) (by linarith) (by linarith)
  have G0 : G₁ < 0 := by linarith
  have H0 : H₄ < 0 := by linarith
  -- `X` and `Y`
  obtain ⟨X, hX⟩ : ∃ X, X = (c * i + d * J) - c := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * f + d * k) - d := ⟨_, rfl⟩
  have x1 : X = d * (g - G₁) + (-G₁) * Y := by rw [hX, hY]; linear_combination (-1) * eG
  have y1 : Y = c * (h - H₄) + (-H₄) * X := by rw [hX, hY]; linear_combination (-1) * eH
  have q1 := mul_nonneg N.d0.le (sub_nonneg.2 f2)
  have q2 := mul_nonneg N.c0.le (sub_nonneg.2 e2)
  have X0 : 0 < X := by
    by_contra! X0
    have Y0 : 0 < Y := by linarith
    linarith [mul_pos (neg_pos.2 G0) Y0]
  have GH : G₁ * H₄ ≤ 1 := by
    by_contra! GH
    linarith [mul_pos (sub_pos.2 GH) X0, congrArg ((-G₁) * ·) y1, mul_nonneg (neg_pos.2 G0).le q2]
  have r1 := mul_nonneg (sub_nonneg.2 f2) (neg_pos.2 h0).le
  have r2 := mul_nonneg (sub_nonneg.2 e2) (neg_pos.2 G0).le
  have E : G₁ * H₄ = 1 := by linarith
  have E1 : h = H₄ := by
    have : (h - H₄) * -G₁ = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (neg_pos.2 G0).ne']
  refine ⟨G0, ?_, E⟩
  have e3 : d * (u₁ - G₁) = 0 := by linear_combination (-1) * N.uB₁ + G₁ * hh.symm.trans E1 + (1 - i) * E
  linarith [(mul_eq_zero.1 e3).resolve_left N.d0.ne']

/-! ### Conditions for the view along the edge from `2` to `6` -/

theorem one_lt_b (h : b * J + c < b * i - d) (e0 : b * i - d ≤ b) {α β γ : ℝ} (hα : α < 0) (hγ : γ < 0) (v2 : b * α + β < 0) (u4 : 0 < α + β + γ * G₄) : 1 < b := by
  by_contra! b1
  have J0 := N.J0
  have n : α + β < 0 := by
    rcases le_or_gt β 0 with h | h
    · linarith
    · linarith [mul_nonneg (sub_nonneg.2 b1) (neg_pos.2 hα).le]
  have G0 : G₄ < 0 := by
    by_contra! g
    linarith [mul_nonneg (neg_pos.2 hγ).le g]
  have k1 := mul_pos N.k0 (neg_pos.2 G0)
  have k2 : b * J + b * c < b := by linarith [mul_nonneg (sub_nonneg.2 b1) N.c0.le]
  have k3 : 0 < b * (1 - J - c) := by linarith
  linarith [N.uA₄, pos_of_mul_pos_right k3 N.b0.le]

/-- The face `015` is visible in the view from `2` to `6`. -/
theorem front (h : b * J + c < b * i - d) (e0 : b * i - d ≤ b) (bal : b < b * (J + k) + c * (1 + m - a)) : 0 < b * t - 1 + (a - m) * G := by
  have b0 := N.b0
  by_contra! Z
  have q1 : b * (b * (1 - H) + (H * (b - (b * J + c)))) > 0 := by
    have := mul_pos b0 (sub_pos.2 N.H1)
    rcases le_or_gt 0 H with h | h
    · exact mul_pos b0 (by linarith [mul_nonneg h (show 0 ≤ b - (b * J + c) by linarith)])
    · refine mul_pos b0 ?_
      have : 0 < b * J + c := add_pos (mul_pos b0 N.J0) N.c0
      linarith [mul_pos (neg_pos.2 h) this]
  have q2 : 0 < b - H * (b * i - d) := by
    rcases le_or_gt 0 H with h' | h'
    · linarith [mul_nonneg h' (sub_nonneg.2 e0), mul_pos b0 (sub_pos.2 N.H1)]
    · linarith [mul_pos (neg_pos.2 h') (sub_pos.2 N.vB₂)]
  have q3 : 0 < b - H * (b * J + c) := by linarith [pos_of_mul_pos_right q1 b0.le]
  have eK : c * (b * t - 1 + (a - m) * G) = (b - (b * J + c)) - G * (b * k - c * (a - m)) := by linear_combination b * N.uA
  have eF : d * (b * t - 1 + (a - m) * G) = ((b * i - d) - b) + G * (b * f + d * (a - m)) := by linear_combination (-b) * N.uB
  have K1 : b * k - c * (a - m) < b - H * (b * J + c) := by linarith [mul_pos N.c0 (sub_pos.2 N.vC), congrArg (b * ·) N.vA]
  have F1 : b - H * (b * i - d) < b * f + d * (a - m) := by linarith [mul_pos N.d0 (sub_pos.2 N.vC), congrArg (b * ·) N.vB]
  have z1 := mul_nonneg N.c0.le (neg_nonneg.2 Z)
  have z2 := mul_nonneg N.d0.le (neg_nonneg.2 Z)
  have K0 : 0 < b * k - c * (a - m) := by
    rcases le_or_gt a m with h' | h'
    · linarith [mul_pos b0 N.k0, mul_nonneg N.c0.le (sub_nonneg.2 h')]
    · linarith
  have G0 : 0 < G := pos_of_mul_pos_left (b := b * k - c * (a - m)) (by linarith) K0.le
  have r1 : b - (b * J + c) < G * (b - H * (b * J + c)) := by linarith [mul_pos G0 (sub_pos.2 K1)]
  have r2 : G * (b - H * (b * i - d)) < b - (b * i - d) := by linarith [mul_pos G0 (sub_pos.2 F1)]
  have r3 := mul_pos (sub_pos.2 r1) q2
  have r4 := mul_pos (sub_pos.2 r2) q3
  linarith [mul_pos (mul_pos b0 (sub_pos.2 N.H1)) (sub_pos.2 h)]

/-- The face `345` is hidden in the view from `2` to `6`. -/
theorem back (Z : 0 < b * t - 1 + (a - m) * G) (hC : ¬ Hidden2 b m t G H s u₁ G₁ H₁ r₁) : m < a := by
  by_contra! am
  exact hC (near_edge N (r := m - a) (by linarith) le_rfl (by linarith [N.a0]) (by linarith) (by linarith [N.vC]))

/-- The first limit view. -/
theorem limit_1 (b1 : 1 < b) (e0 : b * i - d ≤ b) (e2 : i * H₄ - d + f ≤ H₄) {α β γ : ℝ} (hγ : γ < 0) (u0 : α + β * t + γ * G < 0) (v0 : α * H + β * s + γ < 0)
    (u1 : α + β * u₁ + γ * G₁ < 0) (v2 : b * α + β < 0) (u2 : m * β + b * γ < 0) (u4 : 0 < α + β + γ * G₄) (v4 : 0 < α * H₄ + β + γ) (uB₄ : i - d + f * G₄ < 1) :
    ∃ M : ℝ, 0 < M ∧ -(1 - M) + (1 - M) * b * t + (-(1 - M) * m - M * a) * G ≤ 0 ∧ -(1 - M) * H + (1 - M) * b * s + (-(1 - M) * m - M * a) ≤ 0 ∧
      -(1 - M) + (1 - M) * b * u₁ + (-(1 - M) * m - M * a) * G₁ ≤ 0 ∧ 0 ≤ -(1 - M) + (1 - M) * b + (-(1 - M) * m - M * a) * G₄ ∧ 0 ≤ -(1 - M) * H₄ + (1 - M) * b + (-(1 - M) * m - M * a) := by
  have b0 := N.b0
  have a0 := N.a0
  -- the point `σ v + τ (5 - 1)` with `β = b h`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = b - (b * i - d) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -(b * α + β) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by linarith
  have τ0 : 0 < τ := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = -(σ * α) + τ * (i - 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = -(σ * γ) + τ * f := ⟨_, rfl⟩
  have hb : σ * β + τ * d = b * h := by rw [hh, hσ, hτ]; ring
  have r0 : 0 < r := by linarith [mul_nonneg σ0 (neg_pos.2 hγ).le, mul_pos τ0 N.f0]
  have rm : m * h < r := by
    refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
    have : b * (m * h) = m * (σ * β + τ * d) := by rw [hb]; ring
    rw [this, hr]
    linarith [mul_nonneg σ0 (neg_pos.2 u2).le, mul_pos τ0 (sub_pos.2 N.uB₂)]
  have c4 : 0 ≤ -h * H₄ + b * h - r := by
    rw [← hb, hh, hr]; linarith [mul_nonneg σ0 v4.le, mul_nonneg τ0.le (sub_nonneg.2 e2)]
  have h0 : 0 < h := pos_of_mul_pos_left (b := b - H₄) (by linarith) (by linarith [N.H₄1])
  have d4 : 0 ≤ -h + b * h - r * G₄ := by
    rw [← hb, hh, hr]; linarith [mul_nonneg σ0 u4.le, mul_nonneg τ0.le (sub_pos.2 uB₄).le]
  have c0 : -h + b * h * t - r * G ≤ 0 := by
    rw [← hb, hh, hr]; linarith [mul_nonneg σ0 (neg_pos.2 u0).le, congrArg (τ * ·) N.uB]
  have d0 : -h * H + b * h * s - r ≤ 0 := by
    rw [← hb, hh, hr]; linarith [mul_nonneg σ0 (neg_pos.2 v0).le, congrArg (τ * ·) N.vB, mul_pos τ0 (sub_pos.2 N.H1)]
  have c1 : -h + b * h * u₁ - r * G₁ ≤ 0 := by
    rw [← hb, hh, hr]; linarith [mul_nonneg σ0 (neg_pos.2 u1).le, congrArg (τ * ·) N.uB₁]
  -- the number `M`
  have D0 : 0 < h * a + (r - m * h) := add_pos (mul_pos h0 a0) (sub_pos.2 rm)
  obtain ⟨z, hz⟩ : ∃ z, z = a / (h * a + (r - m * h)) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; exact div_pos a0 D0
  have ez : z * (h * a + (r - m * h)) = a := by rw [hz, div_mul_cancel₀ _ D0.ne']
  have M1 : 1 - (1 - z * h) = z * h := by ring
  have e : -(z * h) * m - (1 - z * h) * a = -(z * r) := by linear_combination ez
  refine ⟨1 - z * h, ?_, ?_⟩
  · refine pos_of_mul_pos_left (b := a) ?_ a0.le
    linarith [mul_pos z0 (sub_pos.2 rm)]
  · rw [M1, e]
    exact ⟨by linarith [mul_nonneg z0.le (neg_nonneg.2 c0)], by linarith [mul_nonneg z0.le (neg_nonneg.2 d0)], by linarith [mul_nonneg z0.le (neg_nonneg.2 c1)],
      by linarith [mul_nonneg z0.le d4], by linarith [mul_nonneg z0.le c4]⟩

theorem km (h1 : J * f < k * i) (h : m * i ≤ f) : m * J < k := by
  by_contra! g
  linarith [mul_nonneg N.J0.le (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 g) N.i0.le]

/-- A view `1 - y 2`, where `y` is a little less than `a i`. -/
theorem hidden3_a (b1 : 1 < b) (h1 : J * f < k * i) (h2 : (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c)) (ai : a * i ≤ 1) (h : m * i ≤ f) : Hidden3 b m u₁ G₁ H₁ r₁ G₄ H₄ := by
  have b0 := N.b0
  have I0 := sub_pos.2 N.vB₂
  have kJ := sub_pos.2 (km N h1 h)
  have q := sub_nonneg.2 h
  have p4 : 0 < (b * i - d) + (f - m * i) * G₄ := by
    rcases le_or_gt 0 G₄ with g | g
    · linarith [mul_nonneg q g]
    · refine pos_of_mul_pos_right (a := k) ?_ N.k0.le
      have e : k * ((b * i - d) + (f - m * i) * G₄) = k * (b * i - d) - (f - m * i) * (J + c - 1) := by linear_combination (f - m * i) * N.uA₄
      rw [e]
      have k1 : (b * J + c) * (f - m * i) < (b * i - d) * (k - m * J) := by
        refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
        linarith
      linarith [mul_pos (mul_pos N.m0 N.J0) I0, mul_nonneg (mul_nonneg (sub_pos.2 b1).le N.J0.le) q]
  have p4' : 0 < (b * i - d) + (f - m * i) := by linarith
  obtain ⟨y, y0, y1, y2, y3, -⟩ := small N.i0 p4 p4' one_pos 1 (-(1 - b + m * G₄)) (-(H₄ - b + m)) 0
  have ya := mul_pos y0 N.a0
  refine ⟨y, b * (i - y) - d, f - m * (i - y), y0, by linarith [mul_pos y0 N.m0], by linarith, by linarith [N.uB₂], ?_, ?_, by linarith, by linarith⟩
  · have e : y + (b * (i - y) - d) * u₁ + (f - m * (i - y)) * G₁ = 1 - (i - y) * a := by linear_combination N.uB₁ - (i - y) * N.uC₁
    rw [e]; linarith
  · have e : y * H₁ + (b * (i - y) - d) * r₁ + (f - m * (i - y)) = 1 - (i - y) * a := by linear_combination N.vB₁ - (i - y) * N.vC₁
    rw [e]; linarith

/-- A view `1 - y 2`, where `y` is a little less than `1`. -/
theorem hidden3_b (J1 : b * J + c < b) (h1 : J * f < k * i) (h2 : (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c)) (ai : 1 < a * i) (h : m ≤ a * f)
    (v4 : H₄ - b + m < a * (i * H₄ - d + f)) : Hidden3 b m u₁ G₁ H₁ r₁ G₄ H₄ := by
  have a0 := N.a0
  have b0 := N.b0
  have k0 := N.k0
  have J0 := N.J0
  have p4 : 0 < a * (i - d + f * G₄) - (1 - b + m * G₄) := by
    by_contra! g
    have w := mul_pos k0 (sub_pos.2 N.G₄1)
    have e : k * J * ((a * (i - d + f * G₄) - (1 - b + m * G₄)) - (a * (i * H₄ - d + f) - (H₄ - b + m))) = k * (1 - G₄) * (k * (a * i - 1) - J * (a * f - m)) := by
      linear_combination (k * (a * i - 1)) * (N.uA₄ - N.vA₄)
    have kJ := mul_pos k0 J0
    have q1 : k * (a * i - 1) < J * (a * f - m) := by
      by_contra! g'
      have := mul_nonneg w.le (sub_nonneg.2 g')
      rw [← e] at this
      linarith [mul_pos kJ (sub_pos.2 v4), mul_nonneg kJ.le (neg_nonneg.2 g)]
    have km : 0 < k - m * J := by linarith [mul_pos a0 (sub_pos.2 h1)]
    have J1' : 0 < 1 - J := pos_of_mul_pos_right (a := b) (by linarith [N.c0]) b0.le
    -- the second condition for the sides
    have s2 : 0 < b * (k * i - J * f) - d * (k - m * J) - c * (f - m * i) := by
      refine pos_of_mul_pos_right (a := b) ?_ b0.le
      linarith
    have r1 := mul_pos a0 s2
    have r2 : (k - m * J) * ((a * i - 1) + (a * f - m) * G₄) + c * ((a * f - m) - m * (a * i - 1)) < 0 := by
      linarith [mul_nonneg km.le (neg_nonneg.2 g), mul_pos b0 (sub_pos.2 q1)]
    have r3 : 0 < (k - m * J) * (1 - J) + c * m * J := add_pos (mul_pos km J1') (mul_pos (mul_pos N.c0 N.m0) J0)
    have r4 := mul_pos (sub_pos.2 q1) r3
    have r5 := mul_pos (mul_pos k0 J0) (neg_pos.2 r2)
    have r6 := mul_pos (mul_pos k0 (sub_pos.2 ai)) km
    linarith [congrArg ((k - m * J) * (a * f - m) * J * ·) N.uA₄]
  obtain ⟨y, y0, y1, y2, y3, -⟩ := small one_pos p4 (sub_pos.2 v4) one_pos 1 (-(1 - b + m * G₄)) (-(H₄ - b + m)) 0
  have ya := mul_pos y0 a0
  have y5 := sub_pos.2 y1
  refine ⟨a * i - (1 - y), b * (1 - y) - a * d, a * f - m * (1 - y), by linarith, by linarith [mul_pos y0 N.m0], by linarith [mul_pos a0 (sub_pos.2 N.vB₂)],
    by linarith [mul_pos a0 (sub_pos.2 N.uB₂)], ?_, ?_, by linarith, by linarith⟩
  · have e : a * i - (1 - y) + (b * (1 - y) - a * d) * u₁ + (a * f - m * (1 - y)) * G₁ = a * y := by linear_combination a * N.uB₁ - (1 - y) * N.uC₁
    rw [e]; linarith
  · have e : (a * i - (1 - y)) * H₁ + (b * (1 - y) - a * d) * r₁ + (a * f - m * (1 - y)) = a * y := by linear_combination a * N.vB₁ - (1 - y) * N.vC₁
    rw [e]; linarith

end

end MinimalityExtra.FiveWrongOrders
