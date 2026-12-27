module

public import Mathlib

/-!
# One coefficient larger than one, and a small diagonal coefficient: the numbers

The letters are those of `MinimalityExtra.OneLargeCoefficient`: `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k`. The coefficient `r` is larger than `1`, and `d * (s + h) ≤ (r - 1) * (x + y - 1)`. The piercing numbers are `G`, `k`, `Q`, for `i`, `j`, `k`.

- `Small`: what is used about these numbers, for a solid that is not locally Rupert. `Ordinary`: two comparisons of heights in a view with the outline `p j`, `p k`, `A j`, `A k`, if the segment from `p j` to `A k` is the higher one.
- `Small.reverse`: the other segment is not the higher one.
- `Small.G_le`, `Small.d_le`, `Small.om_le`, ...: `G`, `d` and `w * d` are small.
- `Small.first`: a condition for the view from `u • p j` to `p i`, where `u` is slightly larger than `w * d / x`. `Small.wp`, `Small.wr`: two conditions for the view from `p i` to `p j`.
- `Small.hidden`, `Small.h_lt_y`, `Small.k_le`, `Small.y_le_z`: inequalities if these views do not apply. `Small.product`: the first product for the view from `p k` to `A j`.
- `Small.guard`, `Small.second`: the other two conditions for this view.
-/

@[expose] public section

namespace MinimalityExtra.OneLargeCoefficient

/-- What is used about a solid that is not locally Rupert, with `1 < r` and `d * (s + h) ≤ (r - 1) * (x + y - 1)`. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k` (up to a factor). The numbers `G`, `k`, `Q` are the piercing numbers for `i`, `j`, `k`. -/
structure Small (d x y p e z r s h w t G k Q : ℝ) : Prop where
  d0 : 0 < d
  p0 : 0 < p
  e0 : 0 < e
  s0 : 0 < s
  h0 : 0 < h
  w0 : 0 < w
  t0 : 0 < t
  r1 : 1 < r
  x1 : x < 1
  y1 : y < 1
  p1 : p < 1
  z1 : z < 1
  s1 : s < 1
  /-- The sums of the diagonal and one more coefficient. -/
  da : 1 - x ≤ d
  db : 1 - y ≤ d
  ep : 1 - p ≤ e
  ez : 1 - z ≤ e
  hv : 1 - s ≤ h
  X0 : 0 < x + y - 1
  Y0 : 0 < p + z - 1
  /-- The faces. -/
  m01 : d * e < x * p
  m12 : e * h < z * s
  skj : k * (r + s + h - 1) < s
  /-- The piercing numbers. -/
  G0 : 0 < G
  k0 : 0 < k
  Q0 : 0 < Q
  eG : d = G * (d + (x + y - 1))
  ek : e = k * (e + (p + z - 1))
  eQ : h = Q * (r + s + h - 1)
  sum : G + k + Q ≤ 1
  /-- The diagonal coefficient `d` is small. -/
  low : d * (s + h) ≤ (r - 1) * (x + y - 1)
  /-- Three views through two piercing points. -/
  P10 : k ≤ w * (1 - k - Q)
  P20 : t * Q ≤ w * (1 - k - Q)
  P12 : k ≤ t * (1 - G - k)
  /-- The view from `p j` to `A i`: `A k` is at least as high as `A i`. -/
  view : t * y * (y - h) ≤ w * d * (r - d) + (1 - x) * (x - s)

/-- Two comparisons of heights in the direction with the coordinates `G`, `1 - G - Q`, `Q`: `A k` is not higher than `A j` or `p j`. -/
structure Ordinary (p e z r s h w t G Q : ℝ) : Prop where
  kj : w * G * (r - p) + (1 - G - Q) * (s - e) ≤ t * Q * (z - h)
  kB : w * G * r + t * Q * h ≤ (1 - G - Q) * (1 - s)

variable {d x y p e z r s h w t G k Q : ℝ}

/-- A product of two numbers that are at most `1`. -/
theorem prod_le_one {a b : ℝ} (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : a * b ≤ 1 := (mul_le_of_le_one_left b0 a1).trans b1

/-! ## Polynomials -/

/-- A polynomial with nonnegative coefficients in `R` and `J`, for `9 / 22 ≤ h`. -/
theorem poly_large {R J h : ℝ} (R0 : 0 ≤ R) (J0 : 0 ≤ J) (h0 : 9 / 22 ≤ h) (h1 : h ≤ 1) :
    0 ≤ (R * (1 + R + J) + h + (1 - h + J) * h) * ((1 + R + J) * (1 + R + (1 - h + J))) - (1 + R + J + h) * (1 - h) * ((1 + R) * (1 + R + J) + (1 - h + J) * h) := by
  have hh := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)
  have c1 : 0 ≤ 1 + 7 * h - h ^ 2 := by linarith
  have c2 : 0 ≤ 5 * h - 1 - h ^ 2 := by linarith
  have c3 : 0 ≤ h ^ 3 - 3 * h ^ 2 + 7 * h - 2 := by
    have := mul_nonneg (by linarith : 0 ≤ h) (sq_nonneg (h - 1))
    linarith
  have c4 : 0 ≤ -h ^ 4 + 2 * h ^ 3 - 2 * h ^ 2 + 3 * h - 1 := by
    have a1 := mul_nonneg (mul_self_nonneg h) hh
    have a2 := mul_nonneg (mul_self_nonneg h) (sub_nonneg.2 h0)
    linarith
  have h' : 0 ≤ h := by linarith
  have e : (R * (1 + R + J) + h + (1 - h + J) * h) * ((1 + R + J) * (1 + R + (1 - h + J))) - (1 + R + J + h) * (1 - h) * ((1 + R) * (1 + R + J) + (1 - h + J) * h) =
      R ^ 4 + 3 * (R ^ 3 * J) + 3 * R ^ 3 + 3 * (R ^ 2 * J ^ 2) + (h + 6) * (R ^ 2 * J) + 2 * (h + 1) * R ^ 2 + R * J ^ 3 + (2 * h + 3) * (R * J ^ 2) + (1 + 7 * h - h ^ 2) * (R * J) + (5 * h - 1 - h ^ 2) * R +
        h * J ^ 3 + (5 * h - 1 - h ^ 2) * J ^ 2 + (h ^ 3 - 3 * h ^ 2 + 7 * h - 2) * J + (-h ^ 4 + 2 * h ^ 3 - 2 * h ^ 2 + 3 * h - 1) := by ring
  rw [e]; positivity

/-- A polynomial with nonnegative coefficients in `R` and `J`, for `h ≤ 1`. -/
theorem poly_small {R J h : ℝ} (R0 : 0 ≤ R) (J0 : 0 ≤ J) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ (1 + R + J - h) * (1 - h + J) * (R * (1 + R + J) + h + (1 - h + J) * h) * (1 + h - h ^ 2) - (1 - h) ^ 2 * h * (2 - h) * ((1 + R) * (1 + R + J) + (1 - h + J) * h) := by
  have g := sub_nonneg.2 h1
  have m := mul_nonneg h0 g
  have c1 : 0 ≤ 1 + h - h ^ 2 := by linarith
  have c2 : 0 ≤ 3 - 4 * h ^ 3 + 2 * h ^ 4 := by linarith [mul_nonneg (mul_nonneg h0 h0) g, mul_nonneg h0 g, sq_nonneg (h ^ 2 - h), mul_nonneg h0 (sq_nonneg (h - 1))]
  have c3 : 0 ≤ h ^ 4 - 4 * h ^ 3 + 5 * h ^ 2 - 2 * h + 1 := by linarith [sq_nonneg (h ^ 2 - 2 * h), sq_nonneg (h - 1)]
  have c4 : 0 ≤ 2 * h ^ 3 - 6 * h ^ 2 + 3 * h + 3 := by linarith [mul_nonneg h0 (sq_nonneg (h - 1)), mul_nonneg g (by linarith : 0 ≤ 1 + h), m]
  have g2 : 0 ≤ 2 - h := by linarith
  have g3 : 0 ≤ 3 - h := by linarith
  have g4 : 0 ≤ 4 - 3 * h := by linarith
  have e : (1 + R + J - h) * (1 - h + J) * (R * (1 + R + J) + h + (1 - h + J) * h) * (1 + h - h ^ 2) - (1 - h) ^ 2 * h * (2 - h) * ((1 + R) * (1 + R + J) + (1 - h + J) * h) =
      (1 + h - h ^ 2) * (R ^ 3 * J) + (1 - h) * (1 + h - h ^ 2) * R ^ 3 + 2 * (1 + h - h ^ 2) * (R ^ 2 * J ^ 2) + (4 - 3 * h) * (1 + h - h ^ 2) * (R ^ 2 * J) + (2 - h) * (1 - h) * R ^ 2 + (1 + h - h ^ 2) * (R * J ^ 3) +
        (3 - h) * (1 + h - h ^ 2) * (R * J ^ 2) + (3 - 4 * h ^ 3 + 2 * h ^ 4) * (R * J) + (1 - h) * (h ^ 4 - 4 * h ^ 3 + 5 * h ^ 2 - 2 * h + 1) * R + h * (1 + h - h ^ 2) * J ^ 3 + h * (4 - 3 * h) * (1 + h - h ^ 2) * J ^ 2 +
          h * (1 - h) * (2 * h ^ 3 - 6 * h ^ 2 + 3 * h + 3) * J := by ring
  rw [e]; positivity

/-- Two quadratic inequalities. -/
theorem poly_third {v h : ℝ} (v0 : 0 < v) (vh : v ≤ h) : (3 * (1 - v) - h) * (h + 2 * v) ≤ 3 * (1 - v) ∧ (3 * (1 - v) - h) * (5 * h + 7 * v) ≤ 12 * (1 - v) := by
  constructor
  · rcases le_or_gt v (3 / 7) with c | c
    · linarith [sq_nonneg (h - (3 - 5 * v) / 2), mul_nonneg v0.le (sub_nonneg.2 c)]
    · linarith [mul_nonneg (sub_nonneg.2 vh) (by linarith : 0 ≤ 7 * v - 3), sq_nonneg (h - v), sq_nonneg (2 * v - 1)]
  · rcases le_or_gt v (15 / 32) with c | c
    · linarith [sq_nonneg (h - (15 - 22 * v) / 10), mul_nonneg v0.le (sub_nonneg.2 c)]
    · linarith [mul_nonneg (sub_nonneg.2 vh) (by linarith : 0 ≤ 32 * v - 15), sq_nonneg (h - v), sq_nonneg (2 * v - 1)]

/-- A polynomial in one variable. -/
theorem poly_five {Q : ℝ} (Q0 : 0 ≤ Q) (Q1 : Q ≤ 1) : Q * (1 - Q) ^ 2 * (1 + Q + Q ^ 2) ≤ 13 / 50 * ((1 - Q * (1 - Q)) * (1 + Q ^ 2)) := by
  have A := sub_nonneg.2 Q1
  nlinarith [mul_nonneg Q0 (sq_nonneg (Q - 2 / 5)), sq_nonneg (Q - 2 / 5), mul_nonneg (mul_nonneg (mul_nonneg Q0 Q0) Q0) A, mul_nonneg (mul_nonneg (mul_nonneg Q0 Q0) (mul_nonneg Q0 Q0)) A, mul_nonneg (mul_nonneg Q0 Q0) A]

namespace Small

section
variable (S : Small d x y p e z r s h w t G k Q)
include S

/-! ## Simple inequalities -/

theorem x0 : 0 < x := by linarith [S.X0, S.y1]
theorem y0 : 0 < y := by linarith [S.X0, S.x1]
theorem z0 : 0 < z := by linarith [S.Y0, S.p1]
theorem T1 : 1 < r + s + h - 1 := by linarith [S.r1, S.hv]
theorem f0 : 0 < 1 - k - Q := pos_of_mul_pos_right (S.k0.trans_le S.P10) S.w0.le
theorem k1 : k < 1 := by linarith [S.f0, S.Q0]
theorem G1 : G < 1 := by linarith [S.sum, S.k0, S.Q0]
theorem Q1 : Q < 1 := by linarith [S.f0, S.k0]
theorem g0 : 0 < 1 - G - Q := by linarith [S.sum, S.k0]

theorem Q_lt : Q < h := by
  have := mul_lt_mul_of_pos_left S.T1 S.Q0
  linarith [S.eQ]

/-- `Z = (1 - Q) * T`. -/
theorem eZ : r + s - 1 = (1 - Q) * (r + s + h - 1) := by linear_combination (-1) * S.eQ

/-- `X = (1 - G) * V`. -/
theorem eX : x + y - 1 = (1 - G) * (d + (x + y - 1)) := by linear_combination (-1) * S.eG

theorem V0 : 0 < d + (x + y - 1) := add_pos S.d0 S.X0

theorem a_le : 1 - x ≤ G := by
  have k1 := mul_le_mul_of_nonneg_right S.da (sub_pos.2 S.G1).le
  have k2 := mul_le_mul_of_nonneg_left (by linarith [S.y1] : x + y - 1 ≤ x) S.G0.le
  linarith [S.eG]

theorem b_le : 1 - y ≤ G := by
  have k1 := mul_le_mul_of_nonneg_right S.db (sub_pos.2 S.G1).le
  have k2 := mul_le_mul_of_nonneg_left (by linarith [S.x1] : x + y - 1 ≤ y) S.G0.le
  linarith [S.eG]

theorem kp_eq : k * p - (1 - z) = (1 - k) * (e - (1 - z)) := by linear_combination (-1) * S.ek

theorem L_le : 1 - z ≤ k * p := by
  linarith [S.kp_eq, mul_nonneg (sub_pos.2 S.k1).le (sub_nonneg.2 S.ez)]

theorem kp_le : k * p - (1 - z) ≤ k * z := by
  have k1 := mul_le_mul_of_nonneg_right S.k1.le (sub_pos.2 S.z1).le
  have k2 := mul_le_mul_of_nonneg_left S.p1.le S.k0.le
  linarith

theorem e_eq : (1 - k) * e = k * (p + z - 1) := by linear_combination S.ek

/-- The coefficient `r` is at least `d + 1`. -/
theorem r_ge : d + 1 ≤ r := by
  have k1 := mul_le_mul_of_nonneg_left (by linarith [S.hv] : 1 ≤ s + h) S.d0.le
  have k2 := mul_le_mul_of_nonneg_left (by linarith [S.x1, S.y1] : x + y - 1 ≤ 1) (sub_pos.2 S.r1).le
  linarith [S.low]

/-! ## The other segment is not higher -/

section Reverse
variable (rev : w * p * G + e * (1 - G - Q) ≤ t * Q * (1 - z))
include rev

theorem rev1 : p * G < (1 - k - Q) * (1 - z) := by
  have k1 := mul_pos S.e0 S.g0
  have k2 := mul_le_mul_of_nonneg_right S.P20 (sub_pos.2 S.z1).le
  exact lt_of_mul_lt_mul_left (by linarith : w * (p * G) < w * ((1 - k - Q) * (1 - z))) S.w0.le

theorem rev2 : G < k * (1 - k - Q) := by
  have k1 := mul_le_mul_of_nonneg_left S.L_le S.f0.le
  exact lt_of_mul_lt_mul_left (by linarith [S.rev1 rev] : p * G < p * (k * (1 - k - Q))) S.p0.le

theorem rev_quarter : G < 1 / 4 := by
  have k1 := mul_pos S.k0 S.Q0
  linarith [S.rev2 rev, sq_nonneg (k - 1 / 2)]

theorem rev_d : d ≤ (1 - k - Q) * x := by
  have f := S.f0
  have k1 := mul_le_mul_of_nonneg_right (S.rev2 rev).le (by linarith : 0 ≤ 1 + (1 - k - Q))
  have k2 := mul_pos (mul_pos f f) (sub_pos.2 S.k1)
  have k3 := mul_nonneg f.le S.Q0.le
  have k4 : G ≤ (1 - k - Q) * (1 - G) := by linarith
  have k5 := mul_le_mul_of_nonneg_left (by linarith [S.y1] : x + y - 1 ≤ x) S.G0.le
  have k6 := mul_le_mul_of_nonneg_right k4 S.x0.le
  exact le_of_mul_le_mul_right (by linarith [S.eG] : d * (1 - G) ≤ (1 - k - Q) * x * (1 - G)) (sub_pos.2 S.G1)

theorem rev_b : p * (1 - y) < (1 - k - Q) * (1 - z) :=
  (mul_le_mul_of_nonneg_left S.b_le S.p0.le).trans_lt (S.rev1 rev)

variable {n m : ℝ} (ki : d * n + x * m + y = 1) (kj : p * n + e * m + z = 1)
include ki kj

/-- The first case for the face at `p k`. -/
theorem rev_first (c : r * e ≤ s * p) : p * (1 - y) - (s * p - r * e) * m ≤ (1 - k - Q) * (1 - z) := by
  have b := S.rev_b rev
  have f := S.f0
  rcases le_or_gt 0 m with m0 | m0
  · linarith [mul_nonneg (sub_nonneg.2 c) m0]
  have k1 : d * (s * p - r * e) ≤ (1 - k - Q) * (x * p - d * e) := by
    have a1 := mul_le_mul_of_nonneg_right (S.rev_d rev) S.p0.le
    have a2 := mul_le_mul_of_nonneg_left S.s1.le (mul_pos S.d0 S.p0).le
    have a3 := mul_le_mul_of_nonneg_left S.r1.le (mul_pos S.d0 S.e0).le
    have a4 := mul_nonneg (by linarith [S.k0, S.Q0] : 0 ≤ k + Q) (mul_pos S.d0 S.e0).le
    linarith
  have k2 := mul_le_mul_of_nonneg_right k1 (neg_pos.2 m0).le
  have k3 : m * (x * p - d * e) = (1 - y) * p - d * (1 - z) := by linear_combination p * ki - d * kj
  have k4 : (1 - k - Q) * (x * p - d * e) * -m = (1 - k - Q) * (d * (1 - z) - (1 - y) * p) := by linear_combination (-(1 - k - Q)) * k3
  have k5 : d ≤ 1 - k - Q := (S.rev_d rev).trans (mul_le_of_le_one_right f.le S.x1.le)
  have k6 := mul_nonneg (sub_nonneg.2 k5) (mul_pos S.p0 (sub_pos.2 S.y1)).le
  refine le_of_mul_le_mul_left ?_ S.d0
  linarith

omit ki kj in
theorem rev_e : (1 - k - Q) * e ≤ p * (k - G * (k + Q)) := by
  have k1 := mul_lt_mul_of_pos_left (S.rev1 rev) S.k0
  have Gk : G ≤ k := by linarith [S.rev2 rev, mul_pos S.k0 (add_pos S.k0 S.Q0)]
  have k2 := mul_nonneg S.p0.le (add_nonneg (mul_nonneg S.Q0.le (sub_nonneg.2 Gk)) (mul_pos (mul_pos S.G0 S.k0) (add_pos S.k0 S.Q0)).le)
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 S.k1)
  have k3 : (1 - k) * ((1 - k - Q) * e) = (1 - k - Q) * (k * (p + z - 1)) := by linear_combination (1 - k - Q) * S.e_eq
  rw [k3]; linarith

/-- The second case for the face at `p k`. -/
theorem rev_second (c : s * p < r * e) : (1 - G) * (p * (1 - y) + (r * e - s * p) * m) ≤ r * (1 - z) * (1 - G - Q) := by
  have b := S.rev_b rev
  have f := S.f0
  have L := sub_pos.2 S.z1
  have g := sub_pos.2 S.G1
  have b0 := sub_pos.2 S.y1
  have r0 : 0 < r := by linarith [S.r1]
  have fe := S.rev_e rev
  have xG : 1 - G ≤ x := by linarith [S.a_le]
  have k1 := mul_le_mul_of_nonneg_right fe L.le
  have k2 := mul_lt_mul_of_pos_right b S.e0
  -- the product with the edge to `p i` is not negative
  have n0 : (1 - y) * e ≤ x * (1 - z) := by
    refine le_of_mul_le_mul_left ?_ S.p0
    have a1 := mul_le_mul_of_nonneg_left (by linarith [mul_pos S.G0 (add_pos S.k0 S.Q0), S.sum, S.Q0] : k - G * (k + Q) ≤ x) (mul_pos S.p0 L).le
    linarith
  have k3 : (1 - G) * (p * (1 - y) + r * e * (1 - y) / (1 - G)) = (1 - G) * (p * (1 - y)) + r * e * (1 - y) := by field_simp
  have key : (1 - G) * (p * (1 - y)) + r * e * (1 - y) ≤ r * (1 - z) * (1 - G - Q) := by
    refine le_of_mul_le_mul_left ?_ S.p0
    have a1 := mul_le_mul_of_nonneg_left b.le (mul_pos g S.p0).le
    have a2 := mul_le_mul_of_nonneg_left k2.le r0.le
    have a3 := mul_le_mul_of_nonneg_left k1 r0.le
    have a4 := mul_le_mul_of_nonneg_right S.r1.le (mul_pos (mul_pos g S.p0) (mul_pos f L)).le
    linarith
  rcases le_or_gt m 0 with m0 | m0
  · have a1 := mul_nonneg (mul_nonneg g.le (sub_pos.2 c).le) (neg_nonneg.2 m0)
    have a2 := mul_pos (mul_pos r0 S.e0) b0
    linarith
  · have k4 : n * (x * p - d * e) = x * (1 - z) - (1 - y) * e := by linear_combination x * kj - e * ki
    have k5 : 0 ≤ n := nonneg_of_mul_nonneg_left (by rw [k4]; linarith) (sub_pos.2 S.m01)
    have k6 : (1 - G) * m ≤ 1 - y := by linarith [mul_le_mul_of_nonneg_right xG m0.le, mul_nonneg S.d0.le k5]
    have a1 := mul_le_mul_of_nonneg_left k6 (mul_pos r0 S.e0).le
    have a2 := mul_pos (mul_pos g (mul_pos S.s0 S.p0)) m0
    linarith

/-- The face at `p k` gives a lower bound for `y - h`. -/
theorem rev_y (below : r * n + s * m + h < 1) : r * (1 - z) * Q < p * (y - h) * (1 - G) := by
  have g := sub_pos.2 S.G1
  have r0 : 0 < r := by linarith [S.r1]
  have k1 : r * (1 - z) - p * (1 - y) + (s * p - r * e) * m < p * (y - h) := by
    have a1 := mul_lt_mul_of_pos_left below S.p0
    have a2 : p * (r * n) = r * (1 - z) - r * e * m := by linear_combination r * kj
    linarith
  have k2 := mul_lt_mul_of_pos_right k1 g
  rcases le_or_gt (r * e) (s * p) with c | c
  · have a1 := mul_le_mul_of_nonneg_right (S.rev_first rev ki kj c) g.le
    have L := sub_pos.2 S.z1
    have a2 : (1 - k - Q) * (1 - G) ≤ 1 - G - Q := by
      have Gk : G ≤ k := by linarith [S.rev2 rev, mul_pos S.k0 (add_pos S.k0 S.Q0)]
      linarith [mul_pos S.f0 S.G0]
    have a3 := mul_le_mul_of_nonneg_left a2 L.le
    have a4 := mul_le_mul_of_nonneg_right S.r1.le (mul_pos L S.g0).le
    linarith
  · linarith [S.rev_second rev ki kj c]

end Reverse

/-- **The segment from `p k` to `A j` is not the higher one.** The numbers `n`, `m` are the products of the normal of the face `p k`, `A i`, `A j` with `p i` and `p j`. -/
theorem reverse {n m : ℝ} (ki : d * n + x * m + y = 1) (kj : p * n + e * m + z = 1) (below : r * n + s * m + h < 1) : t * Q * (1 - z) < w * p * G + e * (1 - G - Q) := by
  by_contra! rev
  have g := sub_pos.2 S.G1
  have rd : 0 < r - d := by linarith [S.r_ge]
  have k1 := S.rev_y rev ki kj below
  have L := sub_pos.2 S.z1
  have r0 : 0 < r := by linarith [S.r1]
  have V := S.V0
  have pyh : 0 < p * (y - h) := pos_of_mul_pos_left ((mul_pos (mul_pos r0 L) S.Q0).trans k1) g.le
  have Vy : y ≤ d + (x + y - 1) := by linarith [S.da]
  have k2 : (r - d) * (1 - z) * Q * (d + (x + y - 1)) < p * (y - h) * y := by
    have a1 := mul_lt_mul_of_pos_right k1 V
    have a2 := mul_le_mul_of_nonneg_left (by linarith [S.x1] : x + y - 1 ≤ y) pyh.le
    have a3 : p * (y - h) * (1 - G) * (d + (x + y - 1)) = p * (y - h) * (x + y - 1) := by linear_combination (-(p * (y - h))) * S.eX
    have a4 := mul_pos (mul_pos S.d0 (mul_pos L S.Q0)) V
    linarith
  have k3 := mul_lt_mul_of_pos_left k2 S.t0
  have k4 := mul_le_mul_of_nonneg_left S.view S.p0.le
  have k5 := mul_le_mul_of_nonneg_right rev (mul_pos V rd).le
  have k6 : w * p * G * ((d + (x + y - 1)) * (r - d)) = w * p * d * (r - d) := by linear_combination (-(w * p * (r - d))) * S.eG
  have k7 : e * (1 - G - Q) * ((d + (x + y - 1)) * (r - d)) < p * ((1 - x) * (x - s)) := by linarith
  have k8 : p * ((1 - x) * (x - s)) ≤ p * (G * (1 - G)) := by
    refine mul_le_mul_of_nonneg_left ?_ S.p0.le
    have a1 := mul_nonneg (sub_nonneg.2 S.a_le) (by linarith [S.a_le, S.rev_quarter rev] : 0 ≤ 1 - G - (1 - x))
    have a2 := mul_pos (sub_pos.2 S.x1) S.s0
    linarith
  have k9 : p * (G * (1 - G)) ≤ e * (1 - G - Q) * ((d + (x + y - 1)) * (r - d)) := by
    have Gk : G ≤ k := by linarith [S.rev2 rev, mul_pos S.k0 (add_pos S.k0 S.Q0)]
    have a1 : p * G ≤ e * (1 - G - Q) := by
      have := mul_le_mul_of_nonneg_left S.ez S.f0.le
      have := mul_le_mul_of_nonneg_left (by linarith : 1 - k - Q ≤ 1 - G - Q) S.e0.le
      linarith [S.rev1 rev]
    have a2 : 1 - G ≤ (d + (x + y - 1)) * (r - d) := by
      have := mul_le_mul_of_nonneg_left (by linarith [S.r_ge] : 1 ≤ r - d) V.le
      linarith [S.b_le]
    calc p * (G * (1 - G)) = p * G * (1 - G) := by ring
      _ ≤ _ := mul_le_mul a1 a2 g.le (mul_pos S.e0 S.g0).le
  linarith

end

/-! ## Bounds for `d` and `w * d` -/

section
variable (S : Small d x y p e z r s h w t G k Q) (O : Ordinary p e z r s h w t G Q)
include S O

omit O in
theorem rp : 0 < w * G * (r - p) := mul_pos (mul_pos S.w0 S.G0) (by linarith [S.r1, S.p1])

theorem h_lt_z : h < z := by
  by_contra! c
  have k1 := mul_nonneg (mul_pos S.t0 S.Q0).le (sub_nonneg.2 c)
  have k2 : 0 < (1 - G - Q) * (e - s) := by linarith [O.kj, S.rp]
  have k3 := pos_of_mul_pos_right k2 S.g0.le
  linarith [S.m12, mul_le_mul_of_nonneg_left c S.s0.le, mul_pos k3 S.h0]

/-- Both comparisons together, without `t`. -/
theorem eliminate : w * G * (r * z - p * h) ≤ (1 - G - Q) * (h * (e - (1 - z)) - (h - (1 - s)) * z) := by
  have k1 := mul_le_mul_of_nonneg_left O.kj S.h0.le
  have k2 := mul_le_mul_of_nonneg_left O.kB (sub_pos.2 (S.h_lt_z O)).le
  linarith

/-- A bound for `w`. -/
theorem w_le : w * G ≤ 1 - G - Q := by
  have k1 := mul_le_mul_of_nonneg_left S.r1.le (mul_pos S.w0 S.G0).le
  have k2 := mul_pos (mul_pos S.t0 S.Q0) S.h0
  have k3 := mul_pos S.g0 S.s0
  linarith [O.kB]

/-- A bound for the ratio of `G` and `1 - G - Q`. -/
theorem ratio : k * G * z ≤ Q * (1 - G - Q) * (k * p - (1 - z)) := by
  have z0 := S.z0
  have K := sub_pos.2 S.k1
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  have wG := mul_pos S.w0 S.G0
  have k1 := mul_le_mul_of_nonneg_left (S.eliminate O) K.le
  have e1 : (1 - k) * (r * z - p * h) = (1 - k - Q) * (r + s + h - 1) * z - (1 - k) * ((h - (1 - s)) * z) + h * (z - p + k * p) := by linear_combination (-z) * S.eQ
  have k2 := mul_nonneg wG.le (mul_nonneg S.h0.le (by linarith [S.L_le, S.p1] : 0 ≤ z - p + k * p))
  have k3 := mul_nonneg (mul_nonneg K.le (mul_nonneg (by linarith [S.hv] : 0 ≤ h - (1 - s)) z0.le)) (sub_nonneg.2 (S.w_le O))
  have e2 : (1 - k) * (w * G * (r * z - p * h)) = w * G * ((1 - k - Q) * (r + s + h - 1) * z) - w * G * ((1 - k) * ((h - (1 - s)) * z)) + w * G * (h * (z - p + k * p)) := by linear_combination w * G * e1
  have e3 : (1 - k) * ((1 - G - Q) * (h * (e - (1 - z)) - (h - (1 - s)) * z)) = (1 - G - Q) * h * (k * p - (1 - z)) - (1 - k) * ((h - (1 - s)) * z) * (1 - G - Q) := by linear_combination (-((1 - G - Q) * h)) * S.kp_eq
  rw [e2, e3] at k1
  have k4 := mul_le_mul_of_nonneg_right S.P10 (mul_pos (mul_pos S.G0 T0) z0).le
  have e4 : (1 - G - Q) * h * (k * p - (1 - z)) = Q * (1 - G - Q) * (k * p - (1 - z)) * (r + s + h - 1) := by linear_combination ((1 - G - Q) * (k * p - (1 - z))) * S.eQ
  refine le_of_mul_le_mul_right ?_ T0
  linarith

theorem G_le' : G ≤ Q * (1 - G - Q) := by
  have k1 := mul_le_mul_of_nonneg_left S.kp_le (mul_pos S.Q0 S.g0).le
  exact le_of_mul_le_mul_left (by linarith [S.ratio O] : k * z * G ≤ k * z * (Q * (1 - G - Q))) (mul_pos S.k0 S.z0)

/-- The piercing number `G` is small. -/
theorem G_le : G * (1 + Q) ≤ Q * (1 - Q) := by linarith [S.G_le' O]

theorem G_fifth : G < 1 / 5 := by
  by_contra! c
  have k1 := mul_le_mul_of_nonneg_right c (by linarith [S.Q0] : 0 ≤ 1 + Q)
  linarith [S.G_le O, sq_nonneg (Q - 2 / 5)]

theorem G_lt_Q : G < Q := by
  have := mul_pos S.Q0 (add_pos S.G0 S.Q0)
  linarith [S.G_le' O]

/-- `d` is small. -/
theorem d_le : d * (1 + Q ^ 2) ≤ Q * (1 - Q) * (x + y - 1) := by
  have Q2 : 0 < 1 + Q := by linarith [S.Q0]
  have k1 := mul_le_mul_of_nonneg_right (S.G_le O) S.V0.le
  have k2 : G * (1 + Q) * (d + (x + y - 1)) = (1 + Q) * d := by linear_combination (-(1 + Q)) * S.eG
  rw [k2] at k1
  linarith

theorem d_le' : d ≤ Q * (1 - Q) * (x + y - 1) := by
  linarith [S.d_le O, mul_nonneg S.d0.le (sq_nonneg Q)]

theorem d_lt : d < 5 / 24 := by
  have k1 := mul_le_mul_of_nonneg_left (by linarith [S.x1, S.y1] : x + y - 1 ≤ 1) (mul_pos S.Q0 (sub_pos.2 S.Q1)).le
  by_contra! c
  have k2 := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + Q ^ 2)
  linarith [S.d_le O, sq_nonneg (Q - 12 / 29)]

theorem d_half : 2 * d ≤ r + s - 1 := by
  have A := sub_pos.2 S.Q1
  have k0 : 1 - Q ≤ r + s - 1 := by rw [S.eZ]; linarith [mul_lt_mul_of_pos_left S.T1 A]
  have k1 := mul_le_mul_of_nonneg_left (by linarith [S.x1, S.y1] : x + y - 1 ≤ 1) (mul_pos S.Q0 A).le
  have k2 := mul_le_mul_of_nonneg_left k0 S.Q0.le
  have k3 := mul_nonneg (A.trans_le k0).le (sq_nonneg (1 - Q))
  exact le_of_mul_le_mul_right (by linarith [S.d_le O] : 2 * d * (1 + Q ^ 2) ≤ (r + s - 1) * (1 + Q ^ 2)) (by positivity)

/-- A bound with the factor `k * p - (1 - z)`. -/
theorem d_ratio : k * d * z ≤ Q * (1 - Q) * (x + y - 1) * (k * p - (1 - z)) := by
  have M := sub_nonneg.2 S.L_le
  have k1 := mul_le_mul_of_nonneg_right (S.ratio O) S.V0.le
  have k2 : k * G * z * (d + (x + y - 1)) = k * d * z := by linear_combination (-(k * z)) * S.eG
  have k3 : (1 - G) * (Q * (d + (x + y - 1)) * (k * p - (1 - z))) = Q * (x + y - 1) * (k * p - (1 - z)) := by linear_combination (-(Q * (k * p - (1 - z)))) * S.eX
  have k4 := mul_nonneg (mul_pos S.G0 S.Q0).le (mul_nonneg (mul_pos S.Q0 S.V0).le M)
  linarith [congrArg (· * (1 - Q)) k3]

theorem d_p : d ≤ Q * (1 - Q) * (x + y - 1) * p := by
  have A := sub_pos.2 S.Q1
  have k1 : k * p - (1 - z) ≤ k * p * z := by
    have := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left S.p1.le S.k0.le, S.k1] : k * p ≤ 1) (sub_pos.2 S.z1).le
    linarith
  have k2 := mul_le_mul_of_nonneg_left k1 (mul_pos (mul_pos S.Q0 A) S.X0).le
  exact le_of_mul_le_mul_left (by linarith [S.d_ratio O] : k * z * d ≤ k * z * (Q * (1 - Q) * (x + y - 1) * p)) (mul_pos S.k0 S.z0)

/-- `s + h` is not much larger than `1`. -/
theorem J_lt' : (1 - k) * (h - (1 - s)) * z < h * (k * p - (1 - z)) := by
  have wG := mul_pos S.w0 S.G0
  have hz := S.h_lt_z O
  have k0 : 0 < r * z - p * h := by
    linarith [mul_lt_mul_of_pos_right S.r1 S.z0, mul_lt_mul_of_pos_right S.p1 S.h0]
  have k1 := pos_of_mul_pos_right ((mul_pos wG k0).trans_le (S.eliminate O)) S.g0.le
  have k2 := mul_pos (sub_pos.2 S.k1) k1
  have k4 : (1 - k) * (h * (e - (1 - z)) - (h - (1 - s)) * z) = h * (k * p - (1 - z)) - (1 - k) * (h - (1 - s)) * z := by linear_combination (-h) * S.kp_eq
  linarith

theorem J_lt : (1 - k) * (h - (1 - s)) < h * k := by
  have k3 := mul_le_mul_of_nonneg_left S.kp_le S.h0.le
  exact lt_of_mul_lt_mul_right (by linarith [S.J_lt' O] : (1 - k) * (h - (1 - s)) * z < h * k * z) S.z0.le

/-- The comparison of `A k` and `p j`, without the denominator. -/
theorem kB' : w * d * r + t * Q * h * (d + (x + y - 1)) ≤ ((1 - Q) * (d + (x + y - 1)) - d) * (1 - s) := by
  have k1 := mul_le_mul_of_nonneg_right O.kB S.V0.le
  have k2 : w * G * r * (d + (x + y - 1)) = w * d * r := by linear_combination (-(w * r)) * S.eG
  have k3 : (1 - G - Q) * (1 - s) * (d + (x + y - 1)) = ((1 - Q) * (d + (x + y - 1)) - d) * (1 - s) := by linear_combination (1 - s) * S.eG
  linarith

theorem v_le : 1 - s ≤ Q * r := by
  have h1 : h ≤ r := by linarith [S.h_lt_z O, S.z1, S.r1]
  have J := by have := S.hv; exact (by linarith : 0 ≤ h - (1 - s))
  have k1 := mul_nonneg J (sub_nonneg.2 h1)
  have k2 := mul_nonneg J J
  have e1 : Q * r * (r + s + h - 1) = h * r := by linear_combination (-r) * S.eQ
  refine le_of_mul_le_mul_right ?_ (by linarith [S.T1] : 0 < r + s + h - 1)
  rw [e1]; linarith

/-- `w * d` is small. -/
theorem om_le : w * d ≤ x * (Q * (1 - Q)) := by
  have A := sub_pos.2 S.Q1
  have r0 : 0 < r := by linarith [S.r1]
  have v := sub_pos.2 S.s1
  have k1 := S.kB' O
  have k2 := mul_pos (mul_pos (mul_pos S.t0 S.Q0) S.h0) S.V0
  have k3 := mul_nonneg (mul_pos S.Q0 S.d0).le v.le
  have k4 := mul_le_mul_of_nonneg_left (by linarith [S.y1] : x + y - 1 ≤ x) (mul_pos A v).le
  have k5 := mul_le_mul_of_nonneg_left (S.v_le O) (mul_pos S.x0 A).le
  exact le_of_mul_le_mul_right (by linarith : w * d * r ≤ x * (Q * (1 - Q)) * r) r0

theorem om_quarter : w * d ≤ x * (1 / 4) := by
  linarith [S.om_le O, mul_nonneg S.x0.le (sq_nonneg (Q - 1 / 2))]

omit O in
/-- `p i` is long: `A j` is lower than the tip in the view from `p i` to `p j`. -/
theorem wp : e < w * p := by
  have k1 := mul_pos S.w0 S.Q0
  have k2 := mul_lt_mul_of_pos_right (by linarith [S.P10] : k < w * (1 - k)) S.p0
  have k3 := mul_pos S.k0 (sub_pos.2 S.z1)
  exact lt_of_mul_lt_mul_left (by linarith [S.e_eq] : (1 - k) * e < (1 - k) * (w * p)) (sub_pos.2 S.k1).le

/-! ## The conditions for the views from `u • p j` to `p i` and from `p i` to `p j` -/

/-- A condition for the view from `u • p j` to `p i`: The number `w * d / x` is smaller than the product of `p i` with the normal of the face `p j`, `A i`, `A k`. -/
theorem first : w * d * (r * y - d * h) < x * ((1 - s) * y - (1 - x) * h) := by
  have y0 := S.y0
  have V := S.V0
  have v := sub_pos.2 S.s1
  have K := sub_pos.2 S.k1
  have k1 := mul_le_mul_of_nonneg_left (S.kB' O) y0.le
  -- `t * h` is larger than `h - (1 - s)`
  have k2 : h - (1 - s) < t * h := by
    have a1 := mul_le_mul_of_nonneg_right (by linarith [S.P12, mul_pos S.t0 S.G0] : k ≤ t * (1 - k)) S.h0.le
    exact lt_of_mul_lt_mul_left (by linarith [S.J_lt O] : (1 - k) * (h - (1 - s)) < (1 - k) * (t * h)) K.le
  have k3 : G * (r + s + h - 1) ≤ h * (1 - Q) := by
    have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
    have a1 := mul_le_mul_of_nonneg_right (S.G_le O) T0.le
    have a2 := mul_pos (mul_pos S.G0 S.Q0) T0
    have a3 : Q * (1 - Q) * (r + s + h - 1) = h * (1 - Q) := by linear_combination (-(1 - Q)) * S.eQ
    linarith
  have k4 : G * (r + s + h - 1) * x < y * (1 - s + t * h) := by
    have a1 := mul_le_mul_of_nonneg_left S.x1.le (mul_pos S.G0 (by linarith [S.T1] : 0 < r + s + h - 1)).le
    have a2 := mul_le_mul_of_nonneg_left (by linarith [S.b_le, S.G_lt_Q O] : 1 - Q ≤ y) S.h0.le
    have a3 := mul_lt_mul_of_pos_left (by linarith : h < 1 - s + t * h) y0
    linarith
  have k5 := mul_lt_mul_of_pos_left k4 (mul_pos V S.Q0)
  have k6 := mul_le_mul_of_nonneg_right S.da (mul_pos S.h0 S.x0).le
  have k7 : (d + (x + y - 1)) * Q * (G * (r + s + h - 1) * x) = d * (h * x) := by
    have a1 : G * (d + (x + y - 1)) * (Q * (r + s + h - 1)) = d * h := by rw [← S.eG, ← S.eQ]
    linear_combination x * a1
  have k8 := mul_pos (mul_pos (mul_pos S.w0 S.d0) S.d0) S.h0
  have k9 := mul_pos (mul_pos v y0) (sub_pos.2 S.y1)
  rw [k7] at k5
  linarith

/-! ### `s < w * r` -/

section
variable {q : ℝ} (hq : q * (1 - k) = k) (c : w * r ≤ s)
include hq

omit O in
theorem q_pos : 0 < q := pos_of_mul_pos_left (hq.symm ▸ S.k0) (sub_pos.2 S.k1).le

include c

omit O in
/-- An upper bound for the ratio `q = k / (1 - k)`. -/
theorem q_le : q * (r * (r + s + h - 1) + s * h) ≤ s * (r + s - 1) := by
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  have r0 : 0 < r := by linarith [S.r1]
  have k1 := mul_le_mul_of_nonneg_left S.P10 r0.le
  have k2 := mul_le_mul_of_nonneg_right c S.f0.le
  have k3 := mul_le_mul_of_nonneg_right (by linarith : r * k ≤ s * (1 - k - Q)) T0.le
  have e1 : s * (1 - k - Q) * (r + s + h - 1) = s * (r + s - 1) - s * k * (r + s + h - 1) := by linear_combination (-s) * S.eZ
  refine le_of_mul_le_mul_right ?_ (sub_pos.2 S.k1)
  have e2 : q * (r * (r + s + h - 1) + s * h) * (1 - k) = k * (r * (r + s + h - 1) + s * h) := by linear_combination (r * (r + s + h - 1) + s * h) * hq
  rw [e2]; rw [e1] at k3; linarith

omit O in
theorem q_lt : q < s := by
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  have r0 : 0 < r := by linarith [S.r1]
  have D0 : 0 < r * (r + s + h - 1) + s * h := add_pos (mul_pos r0 T0) (mul_pos S.s0 S.h0)
  have k1 := mul_lt_mul_of_pos_right S.r1 T0
  have k2 := mul_lt_mul_of_pos_left (by linarith [S.h0, mul_pos S.s0 S.h0] : r + s - 1 < r * (r + s + h - 1) + s * h) S.s0
  exact lt_of_mul_lt_mul_right ((S.q_le hq c).trans_lt k2) D0.le

/-- The comparison of `A k` and `A j`, if `p i` is short. -/
theorem star : (1 - Q) * (s - q) < (1 + Q) * (t * Q) * (1 - h) := by
  have z0 := S.z0
  have K := sub_pos.2 S.k1
  have hz := S.h_lt_z O
  have qs := S.q_lt hq c
  have q0 := S.q_pos hq
  have k1 : e ≤ q * z := by
    have a1 := mul_le_mul_of_nonneg_left (by linarith [S.p1] : p + z - 1 ≤ z) S.k0.le
    have a2 : (1 - k) * (q * z) = k * z := by linear_combination z * hq
    exact le_of_mul_le_mul_left (by linarith [S.e_eq] : (1 - k) * e ≤ (1 - k) * (q * z)) K
  have k2 : 0 ≤ s - q * z := by linarith [mul_lt_mul_of_pos_left S.z1 q0]
  have k3 : 1 - Q ≤ (1 + Q) * (1 - G - Q) := by linarith [S.G_le O]
  have k4 := mul_le_mul_of_nonneg_right k3 k2
  have k5 := mul_le_mul_of_nonneg_left (by linarith : s - q * z ≤ s - e) (mul_pos (by linarith [S.Q0] : 0 < 1 + Q) S.g0).le
  have k6 := mul_lt_mul_of_pos_left (by linarith [O.kj, S.rp] : (1 - G - Q) * (s - e) < t * Q * (z - h)) (by linarith [S.Q0] : 0 < 1 + Q)
  have k7 : (1 - Q) * (s - q * z) < (1 + Q) * (t * Q) * (z - h) := by linarith
  have h1 : 0 < 1 - h := by linarith [S.z1]
  have k8 := mul_lt_mul_of_pos_right k7 h1
  have k9 : (s - q) * (z - h) ≤ (s - q * z) * (1 - h) := by
    have : 0 ≤ s - q * h := by linarith [mul_lt_mul_of_pos_left (hz.trans S.z1) q0]
    linarith [mul_nonneg (sub_pos.2 S.z1).le this]
  have l1 := mul_le_mul_of_nonneg_left k9 (sub_pos.2 S.Q1).le
  exact lt_of_mul_lt_mul_right (by linarith : (1 - Q) * (s - q) * (z - h) < (1 + Q) * (t * Q) * (1 - h) * (z - h)) (sub_pos.2 hz).le

end

omit O in
theorem poly_large' (h0 : 9 / 22 ≤ h) (h1 : h ≤ 1) :
    0 ≤ (r * (r + s + h - 1) + s * h - (r + s - 1)) * ((r + s + h - 1) * (r + s)) - (r + s + h - 1 + h) * (1 - h) * (r * (r + s + h - 1) + s * h) := by
  have := poly_large (R := r - 1) (J := h - (1 - s)) (by linarith [S.r1]) (by linarith [S.hv]) h0 h1
  convert this using 1; ring

omit O in
theorem poly_small' (h1 : h ≤ 1) :
    (1 - h) ^ 2 * h * (2 - h) * (r * (r + s + h - 1) + s * h) ≤ (r + s - 1) * s * (r * (r + s + h - 1) + s * h - (r + s - 1)) * (1 + h - h ^ 2) := by
  have := poly_small (R := r - 1) (J := h - (1 - s)) (by linarith [S.r1]) (by linarith [S.hv]) S.h0.le h1
  refine sub_nonneg.1 ?_
  convert this using 1; ring

/-- The case of a large `h`. -/
theorem wr_large (h0 : 9 / 22 ≤ h) : s < w * r := by
  by_contra! c
  have K := sub_pos.2 S.k1
  obtain ⟨q, hq⟩ : ∃ q, q * (1 - k) = k := ⟨k / (1 - k), div_mul_cancel₀ _ K.ne'⟩
  have q0 := S.q_pos hq
  have qs := S.q_lt hq c
  have h1 : h < 1 := (S.h_lt_z O).trans S.z1
  have r0 : 0 < r := by linarith [S.r1]
  have T1 := S.T1
  obtain ⟨T, hT⟩ : ∃ T, T = r + s + h - 1 := ⟨_, rfl⟩
  have B := S.poly_large' h0 h1.le
  have qD := S.q_le hq c
  have st := S.star O hq c
  have eQ := S.eQ
  rw [← hT] at B qD eQ T1
  have Z0 : 0 < T - h := by linarith [S.s0, S.r1]
  have hZ : r + s - 1 = T - h := by linarith
  rw [hZ] at B qD
  have T0 : 0 < T := by linarith
  -- the view through two piercing points
  have k1 : r * (t * Q) * (1 + q) ≤ s * (1 - Q - Q * q) := by
    have a1 := mul_le_mul_of_nonneg_left S.P20 r0.le
    have a2 := mul_le_mul_of_nonneg_right c S.f0.le
    have a3 := mul_le_mul_of_nonneg_right (by linarith : r * (t * Q) ≤ s * (1 - k - Q)) (by linarith : 0 ≤ 1 + q)
    have a4 : s * (1 - k - Q) * (1 + q) = s * (1 - Q - Q * q) := by linear_combination s * hq
    linarith
  have k2 := mul_lt_mul_of_pos_right st (mul_pos r0 (by linarith : 0 < 1 + q))
  have k3 := mul_le_mul_of_nonneg_left k1 (mul_pos (by linarith [S.Q0] : 0 < 1 + Q) (sub_pos.2 h1)).le
  have k4 : (1 - Q) * (s - q) * (r * (1 + q)) < (1 + Q) * (1 - h) * (s * (1 - Q - Q * q)) := by linarith
  have k5 := mul_lt_mul_of_pos_right k4 (mul_pos T0 T0)
  have k6 : (T - h) * (s - q) * (r * (1 + q)) * T < (T + h) * (1 - h) * (s * (T - h - h * q)) := by
    have e1 : (1 - Q) * (s - q) * (r * (1 + q)) * (T * T) = (T - h) * (s - q) * (r * (1 + q)) * T := by linear_combination ((s - q) * (r * (1 + q)) * T) * eQ
    have e2 : (1 + Q) * (1 - h) * (s * (1 - Q - Q * q)) * (T * T) = (T + h) * (1 - h) * (s * (T - h - h * q)) := by
      have a1 : (1 + Q) * T = T + h := by linear_combination -eQ
      have a2 : (1 - Q - Q * q) * T = T - h - h * q := by linear_combination (1 + q) * eQ
      rw [← a1, ← a2]; ring
    rwa [e1, e2] at k5
  -- the number is concave in `q`
  obtain ⟨D, hD⟩ : ∃ D, D = r * T + s * h := ⟨_, rfl⟩
  rw [← hD] at B qD
  have D0 : 0 < D := hD ▸ add_pos (mul_pos r0 T0) (mul_pos S.s0 S.h0)
  obtain ⟨θ, hθ⟩ : ∃ θ, q * D = θ * (s * (T - h)) := ⟨q * D / (s * (T - h)), (div_mul_cancel₀ _ (mul_pos S.s0 Z0).ne').symm⟩
  have θ0 : 0 ≤ θ := (pos_of_mul_pos_left (hθ ▸ mul_pos q0 D0) (mul_pos S.s0 Z0).le).le
  have θ1 : θ ≤ 1 := le_of_mul_le_mul_right (by linarith) (mul_pos S.s0 Z0)
  have k7 := mul_lt_mul_of_pos_right k6 (mul_pos D0 D0)
  have a0 : 0 ≤ T * r - (T + h) * (1 - h) := by
    linarith [mul_lt_mul_of_pos_left S.r1 T0, mul_lt_mul_of_pos_right T1 S.h0, mul_pos S.h0 S.h0]
  have b1 := mul_nonneg (mul_nonneg (sub_nonneg.2 θ1) (mul_pos (mul_pos S.s0 Z0) (mul_pos D0 D0)).le) a0
  have b2 := mul_nonneg (mul_nonneg θ0 (mul_pos (mul_pos (mul_pos T0 r0) Z0) S.s0).le) B
  have b3 := mul_nonneg (mul_nonneg θ0 (sub_nonneg.2 θ1)) (mul_pos (mul_pos (mul_pos T0 r0) Z0) (mul_pos (mul_pos S.s0 Z0) (mul_pos S.s0 Z0))).le
  have e3 : (T - h) * (s - q) * (r * (1 + q)) * T * (D * D) = (T - h) * r * T * ((s * D - θ * (s * (T - h))) * (D + θ * (s * (T - h)))) := by rw [← hθ]; ring
  have e4 : (T + h) * (1 - h) * (s * (T - h - h * q)) * (D * D) = (T + h) * (1 - h) * (s * ((T - h) * D - h * (θ * (s * (T - h))))) * D := by rw [← hθ]; ring
  rw [e3, e4] at k7
  subst hD
  linarith

omit O in
/-- The length of `p k` is small. -/
theorem t_le (c : w * r ≤ s) : t * (y - h) * (1 - G) ≤ G := by
  have y0 := S.y0
  have k1 : t * y * (y - h) ≤ d := by
    have a1 := mul_le_mul_of_nonneg_left c S.d0.le
    have a2 := mul_pos (mul_pos S.w0 S.d0) S.d0
    have a3 := mul_le_mul_of_nonneg_right S.da (sub_pos.2 S.s1).le
    have a4 := mul_nonneg (sub_pos.2 S.x1).le (sub_pos.2 S.x1).le
    linarith [S.view]
  have k2 := mul_le_mul_of_nonneg_right k1 (sub_pos.2 S.G1).le
  have k3 := mul_le_mul_of_nonneg_left (by linarith [S.x1] : x + y - 1 ≤ y) S.G0.le
  exact le_of_mul_le_mul_left (by linarith [S.eG] : y * (t * (y - h) * (1 - G)) ≤ y * G) y0

/-- The case of a small `h`. -/
theorem wr_small (h0 : h < 9 / 22) : s < w * r := by
  by_contra! c
  have K := sub_pos.2 S.k1
  obtain ⟨q, hq⟩ : ∃ q, q * (1 - k) = k := ⟨k / (1 - k), div_mul_cancel₀ _ K.ne'⟩
  have st := S.star O hq c
  have hp := S.h0
  have g := sub_pos.2 S.G1
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  have h1 : 0 < 1 - h := by linarith
  have G5 := S.G_fifth O
  have k1 : t * (1 - G - h) * (1 - G) ≤ G := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [S.b_le] : 1 - G - h ≤ y - h) S.t0.le) g.le
    linarith [S.t_le c]
  have k2 : G * (1 + h) ≤ h * (1 - h) := by
    have a1 := mul_le_mul_of_nonneg_right (S.G_le O) (by linarith : 0 ≤ 1 + h)
    have a2 : Q * (1 - Q) * (1 + h) ≤ h * (1 - h) * (1 + Q) := by
      have b1 := mul_lt_mul_of_pos_left (S.Q_lt.trans h0) hp
      have := mul_nonneg (sub_pos.2 S.Q_lt).le (by linarith [S.Q_lt] : 0 ≤ 1 - h - Q - h * Q)
      linarith
    exact le_of_mul_le_mul_right (by linarith) (by linarith [S.Q0] : 0 < 1 + Q)
  have k3 : t * (1 + h ^ 2) ≤ h * (1 + h) := by
    have a1 : 1 - h ≤ (1 + h) * (1 - G - h) := by linarith
    have a2 : 1 + h ^ 2 ≤ (1 + h) * (1 - G) := by linarith
    have a3 := mul_le_mul a1 a2 (by positivity) (h1.le.trans a1)
    have a4 := mul_le_mul_of_nonneg_left a3 S.t0.le
    have a5 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ (1 + h) ^ 2)
    have a6 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 1 + h)
    exact le_of_mul_le_mul_left (by linarith : (1 - h) * (t * (1 + h ^ 2)) ≤ (1 - h) * (h * (1 + h))) h1
  -- the comparison of `A k` and `A j`
  have k4 : (r + s - 1) * (s - q) < (1 + h) * (t * h) * (1 - h) := by
    have a1 := mul_lt_mul_of_pos_right st T0
    have a2 : (1 - Q) * (s - q) * (r + s + h - 1) = (r + s - 1) * (s - q) := by linear_combination (-(s - q)) * S.eZ
    have a3 : (1 + Q) * (t * Q) * (1 - h) * (r + s + h - 1) = (1 + Q) * (t * h) * (1 - h) := by linear_combination (-((1 + Q) * t * (1 - h))) * S.eQ
    have a4 := mul_le_mul_of_nonneg_right S.Q_lt.le (mul_pos (mul_pos S.t0 hp) h1).le
    rw [a2, a3] at a1; linarith
  have k5 : (r + s - 1) * (s - q) * (1 + h ^ 2) < (1 + h) ^ 2 * h ^ 2 * (1 - h) := by
    have a1 := mul_lt_mul_of_pos_right k4 (by positivity : 0 < 1 + h ^ 2)
    have a2 := mul_le_mul_of_nonneg_left k3 (mul_pos (mul_pos (by linarith : 0 < 1 + h) hp) h1).le
    linarith
  have c1 : 0 < 1 + h - h ^ 2 := by linarith [mul_pos hp h1]
  have k6 : (1 - h) ^ 2 * h * (2 - h) ≤ (r + s - 1) * (s - q) * (1 + h - h ^ 2) := by
    have r0 : 0 < r := by linarith [S.r1]
    refine le_of_mul_le_mul_right ?_ (add_pos (mul_pos r0 T0) (mul_pos S.s0 hp))
    have a1 := mul_le_mul_of_nonneg_left (S.q_le hq c) (mul_pos (by linarith [S.r1, S.s0] : 0 < r + s - 1) c1).le
    linarith [S.poly_small' (by linarith)]
  have k7 := mul_le_mul_of_nonneg_right k6 (by positivity : 0 ≤ 1 + h ^ 2)
  have k8 := mul_lt_mul_of_pos_right k5 c1
  have k9 : h * (1 - h) * ((1 - h) * (2 - h) * (1 + h ^ 2)) < h * (1 - h) * (h * (1 + h) ^ 2 * (1 + h - h ^ 2)) := by linarith
  have l1 := lt_of_mul_lt_mul_left k9 (mul_pos hp h1).le
  have l2 : 0 < h ^ 5 + 2 * h ^ 4 - 5 * h ^ 3 - 4 * h + 2 := by
    have a1 : h ^ 2 < (9 / 22) ^ 2 := by gcongr
    have a2 := mul_lt_mul_of_pos_left a1 hp
    have a3 : 0 < h ^ 5 := by positivity
    have a4 : 0 < h ^ 4 := by positivity
    linarith
  linarith

/-- **`A k` is lower than the tip** in the view from `p i` to `p j`. -/
theorem wr : s < w * r := by
  rcases le_or_gt (9 / 22) h with c | c
  exacts [S.wr_large O c, S.wr_small O c]

/-! ## If the view from `u • p j` to `p i` does not apply -/

/-- The numbers `n`, `m` are the products of the normal of the face `p k`, `A i`, `A j` with `p i` and `p j`. The inequality `x * n ≤ w * d * m` says that this face is not visible in the view from `u • p j` to `p i`, for `u = w * d / x`. -/
theorem hidden {n m : ℝ} (ki : d * n + x * m + y = 1) (kj : p * n + e * m + z = 1) (c : x * n ≤ w * d * m) : n < m ∧ (1 - z) * x ^ 2 ≤ (1 - y) * (w * d * p + x * e) := by
  have x0 := S.x0
  have L := sub_pos.2 S.z1
  have C : 0 < w * d * p + x * e := add_pos (mul_pos (mul_pos S.w0 S.d0) S.p0) (mul_pos x0 S.e0)
  have k1 : x * (1 - z) ≤ m * (w * d * p + x * e) := by
    have a1 : x * n * p = x * (1 - z) - x * e * m := by linear_combination x * kj
    linarith [mul_le_mul_of_nonneg_right c S.p0.le]
  have m0 : 0 < m := pos_of_mul_pos_left ((mul_pos x0 L).trans_le k1) C.le
  constructor
  · exact lt_of_mul_lt_mul_left (by linarith [mul_le_mul_of_nonneg_right (S.om_quarter O) m0.le, mul_pos x0 m0] : x * n < x * m) x0.le
  · have k2 := mul_le_mul_of_nonneg_right k1 (sub_pos.2 S.m01).le
    have k3 : m * (w * d * p + x * e) * (x * p - d * e) = (w * d * p + x * e) * ((1 - y) * p - d * (1 - z)) := by linear_combination (w * d * p + x * e) * (p * ki - d * kj)
    have k4 := mul_pos (mul_pos (mul_pos (mul_pos S.w0 S.d0) S.d0) S.p0) L
    exact le_of_mul_le_mul_left (by linarith : p * ((1 - z) * x ^ 2) ≤ p * ((1 - y) * (w * d * p + x * e))) S.p0

/-! ## The guard for the view from `p k` to `A j` -/

omit O in
/-- The first condition for the view from `p k` to `A j`. The numbers `n`, `m` are the products of the normal of the face `p j`, `A i`, `A k` with `p i` and `p k`. Here the segment from `p j` to `A k` is the higher one. -/
theorem guard {n m : ℝ} (ji : d * n + x + y * m = 1) (jk : r * n + s + h * m = 1) (m1 : m < 1) (m02 : d * h < y * r) (o : p * (h - (1 - s)) ≤ r * (e - (1 - z))) : 0 < e + n * p + m * (z - 1) := by
  have L := sub_pos.2 S.z1
  have k1 := mul_lt_mul_of_pos_right m1 L
  suffices k : 0 ≤ p * n + (e - (1 - z)) by linarith
  rcases le_or_gt 0 n with n0 | n0
  · linarith [mul_nonneg S.p0.le n0, S.ez]
  have r0 : 0 < r := by linarith [S.r1]
  have D := sub_pos.2 m02
  have e1 : n * (y * r - d * h) = (1 - s) * y - (1 - x) * h := by linear_combination y * jk - h * ji
  have k2 : 0 ≤ (h - (1 - s)) + r * n := by
    refine le_of_mul_le_mul_right ?_ D
    have e2 : ((h - (1 - s)) + r * n) * (y * r - d * h) = h * (r * (x + y - 1) - d * (h - (1 - s))) := by linear_combination r * e1
    have a1 := mul_le_mul_of_nonneg_left (by linarith [S.r1] : s + h - 1 ≤ s + h) S.d0.le
    have a2 := S.X0
    rw [zero_mul, e2]
    exact mul_nonneg S.h0.le (by linarith [S.low])
  exact le_of_mul_le_mul_left (by linarith [mul_nonneg S.p0.le k2] : r * 0 ≤ r * (p * n + (e - (1 - z)))) r0

/-! ## The first product for the view from `p k` to `A j` -/

/-- A consequence of the views from `p j` to `A i`, and with the outline `p j`, `p k`, `A j`, `A k`. -/
theorem length_le : t * y * (y - h * (1 - Q)) ≤ (1 - s) * ((1 - Q) * y - Q * (d - (1 - x))) := by
  have k1 := S.kB' O
  have D := sub_nonneg.2 S.da
  have a2 := mul_pos (mul_pos S.w0 S.d0) S.d0
  have a4 := mul_nonneg (sub_pos.2 S.x1).le (sub_pos.2 S.x1).le
  have a5 := mul_nonneg (mul_pos (mul_pos S.t0 S.Q0) S.h0).le D
  linarith [S.view]

theorem length_le' : t * (y - h * (1 - Q)) ≤ (1 - s) * (1 - Q) := by
  have a1 := mul_nonneg (sub_pos.2 S.s1).le (mul_nonneg S.Q0.le (sub_nonneg.2 S.da))
  exact le_of_mul_le_mul_left (by linarith [S.length_le O] : y * (t * (y - h * (1 - Q))) ≤ y * ((1 - s) * (1 - Q))) S.y0

/-- The piercing number for `j` is at most `1 / 3`. -/
theorem k_le : k ≤ 1 / 3 := by
  by_contra! c
  have A := sub_pos.2 S.Q1
  have v := sub_pos.2 S.s1
  have G5 := S.G_fifth O
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  have k1 : 1 < t * (2 - 3 * G) := by linarith [S.P12, mul_lt_mul_of_pos_left c S.t0]
  have vA := mul_pos v A
  have k2 : 1 - G - h * (1 - Q) < (1 - s) * (1 - Q) * (2 - 3 * G) := by
    rcases le_or_gt (1 - G - h * (1 - Q)) 0 with n | n
    · exact n.trans_lt (mul_pos vA (by linarith))
    · have a1 := mul_lt_mul_of_pos_right k1 n
      have a2 := mul_le_mul_of_nonneg_left (by linarith [S.b_le] : 1 - G - h * (1 - Q) ≤ y - h * (1 - Q)) S.t0.le
      have a3 := mul_le_mul_of_nonneg_right (a2.trans (S.length_le' O)) (by linarith : 0 ≤ 2 - 3 * G)
      linarith
  have k3 : (1 - Q) * (3 * (1 - (1 - s))) ≤ 3 * (1 - (1 - s)) - h := by
    have a1 := mul_lt_mul_of_pos_right c T0
    have a2 := mul_lt_mul_of_pos_left (by linarith [S.skj] : r + s + h - 1 < 3 * s) S.Q0
    linarith [S.eQ]
  obtain ⟨p1, p2⟩ := poly_third v S.hv
  have s3 : 0 < 3 * (1 - (1 - s)) := by linarith [S.s0]
  have hv0 : 0 < h + 2 * (1 - s) := by linarith [S.h0]
  have hv1 : 0 < 5 * h + 7 * (1 - s) := by linarith [S.h0]
  have q1 : (1 - Q) * (h + 2 * (1 - s)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right k3 hv0.le
    exact le_of_mul_le_mul_left (by linarith : 3 * (1 - (1 - s)) * ((1 - Q) * (h + 2 * (1 - s))) ≤ 3 * (1 - (1 - s)) * 1) s3
  have q2 : (1 - Q) * (5 * h + 7 * (1 - s)) ≤ 4 := by
    have := mul_le_mul_of_nonneg_right k3 hv1.le
    exact le_of_mul_le_mul_left (by linarith : 3 * (1 - (1 - s)) * ((1 - Q) * (5 * h + 7 * (1 - s))) ≤ 3 * (1 - (1 - s)) * 4) s3
  rcases le_or_gt 1 (3 * ((1 - s) * (1 - Q))) with a | a
  · linarith [mul_nonneg S.G0.le (sub_nonneg.2 a)]
  · linarith [mul_lt_mul_of_pos_right G5 (sub_pos.2 a)]

section
variable (seven : (z - y) * (r + s - 1) + (y - h) * (e + p - 1) ≤ (z - h) * (d - (1 - x)))
include seven

/-- The coefficient of `A k` for `p k` is smaller than that of `A i`, if the plane of the second triangle is not lower on the side of `p j` than on the side of `p i`. -/
theorem h_lt_y : h < y := by
  by_contra! c
  have hz := sub_pos.2 (S.h_lt_z O)
  have ZD : 0 < r + s - 1 - (d - (1 - x)) := by linarith [S.d_half O, S.x1, S.d0]
  have k1 : 0 < (h - y) * (e + p - 1 - (r + s - 1)) := by linarith [mul_pos hz ZD]
  have k2 := pos_of_mul_pos_right k1 (sub_nonneg.2 c)
  have R1 : 1 - h ≤ r - 1 := by linarith [S.r_ge, S.db]
  have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
  have k3 : e * (r - 1 + h) < s := by
    have a1 := mul_lt_mul_of_pos_right S.skj S.e0
    have a2 : k * (r + s + h - 1) * (e + (p + z - 1)) = e * (r + s + h - 1) := by linear_combination (-(r + s + h - 1)) * S.ek
    have a3 := mul_lt_mul_of_pos_right S.skj (add_pos S.e0 S.Y0)
    have a4 := mul_lt_mul_of_pos_left (by linarith [S.p1, S.z1] : p + z - 1 < 1) S.s0
    linarith
  have k4 : s ≤ (r + s - 1) * (r - 1 + h) := by
    have a1 := mul_le_mul_of_nonneg_left (by linarith [S.hv, S.r1] : 1 ≤ s + h + (r - 1)) (sub_pos.2 S.r1).le
    have a2 := mul_le_mul_of_nonneg_right S.s1.le (by linarith [S.z1] : 0 ≤ 1 - h)
    linarith
  have k5 := lt_of_mul_lt_mul_right (k3.trans_le k4) (by linarith [S.r1, S.h0] : 0 ≤ r - 1 + h)
  linarith [S.p1]

variable (six : (1 - z) * x ^ 2 ≤ (1 - y) * (w * d * p + x * e))
include six

omit seven in
/-- The coefficient of `A i` for `p k` is not larger than that of `A j`. -/
theorem y_le_z : y ≤ z := by
  by_contra! c
  have x0 := S.x0
  have k0 := S.k_le O
  have k1 := mul_lt_mul_of_pos_right (sub_lt_sub_left c 1) (add_pos (mul_pos (mul_pos S.w0 S.d0) S.p0) (mul_pos x0 S.e0))
  have k2 := lt_of_mul_lt_mul_left (six.trans_lt k1) (sub_pos.2 S.z1).le
  have k3 := mul_le_mul_of_nonneg_right (S.om_quarter O) S.p0.le
  have k4 := mul_lt_mul_of_pos_left S.p1 x0
  have k5 : e ≤ 1 / 2 := by
    have a1 := mul_le_mul_of_nonneg_right k0 S.e0.le
    have a2 := mul_le_mul k0 (by linarith [S.p1, S.z1] : p + z - 1 ≤ 1) S.Y0.le (by norm_num)
    linarith [S.e_eq]
  have k6 : x < 3 / 4 := lt_of_mul_lt_mul_left (by linarith [mul_le_mul_of_nonneg_left k5 x0.le] : x * x < x * (3 / 4)) x0.le
  linarith [S.da, S.d_lt O]

/-- **The first product for the view from `p k` to `A j` is positive.** -/
theorem product : 0 < w * d * p - e * (1 - x) - t * y * (1 - z) := by
  by_contra! P
  have x0 := S.x0
  have y0 := S.y0
  have A := sub_pos.2 S.Q1
  have Q0 := S.Q0
  have L := sub_pos.2 S.z1
  have b := sub_pos.2 S.y1
  have a := sub_pos.2 S.x1
  have hy := sub_pos.2 (S.h_lt_y O seven)
  have yz := sub_nonneg.2 (S.y_le_z O six)
  have dh := S.d_half O
  have dl := S.d_lt O
  obtain ⟨D, hD⟩ : ∃ D, D = d - (1 - x) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by linarith [S.da]
  obtain ⟨N, hN⟩ : ∃ N, N = r + s - 1 - D := ⟨_, rfl⟩
  have N0 : 0 < N := by linarith [S.d0]
  -- the coordinates `om`, `B`, `c`
  obtain ⟨om, hom⟩ : ∃ om, w * d = om * x := ⟨w * d / x, (div_mul_cancel₀ _ x0.ne').symm⟩
  obtain ⟨B, hB⟩ : ∃ B, t * y * (1 - y) = B * x := ⟨t * y * (1 - y) / x, (div_mul_cancel₀ _ x0.ne').symm⟩
  obtain ⟨c, hc⟩ : ∃ c, t * y * (y - h) = c * N := ⟨t * y * (y - h) / N, (div_mul_cancel₀ _ N0.ne').symm⟩
  have ty := mul_pos S.t0 y0
  have om0 : 0 < om := pos_of_mul_pos_left (hom ▸ mul_pos S.w0 S.d0) x0.le
  have B0 : 0 < B := pos_of_mul_pos_left (hB ▸ mul_pos ty b) x0.le
  have c0 : 0 < c := pos_of_mul_pos_left (hc ▸ mul_pos ty hy) N0.le
  have om1 : om ≤ 1 / 4 := le_of_mul_le_mul_right (by linarith [S.om_quarter O]) x0
  rw [hom] at P six
  -- the plane of the second triangle
  have k1 : (z - y) * N + (y - h) * (e + p - 1) ≤ (y - h) * D := by
    rw [hN]; rw [← hD] at seven; linarith
  have k2 : e + p - 1 ≤ D := le_of_mul_le_mul_left (by linarith [mul_nonneg yz N0.le]) hy
  have k3 : (z - y) * N ≤ (y - h) * D := by linarith [mul_nonneg hy.le (by linarith [S.ep] : 0 ≤ e + p - 1)]
  have k4 : e ≤ (1 + D) / 3 := by
    have a1 := mul_le_mul_of_nonneg_left (by linarith [S.z1] : p + z - 1 ≤ 1 - e + D) S.k0.le
    have a2 := mul_le_mul_of_nonneg_right (S.k_le O) (by linarith : 0 ≤ 1 + D)
    linarith [S.e_eq]
  -- the number `M`
  obtain ⟨M, hM⟩ : ∃ M, M = x - e - p * om := ⟨_, rfl⟩
  have M1 : 1 / 2 - (1 - x) - D / 2 ≤ M := by
    have a1 := mul_le_mul_of_nonneg_right (by linarith : p ≤ 1 - e + D) om0.le
    have a2 := mul_le_mul_of_nonneg_right k4 (by linarith : 0 ≤ 1 - om)
    have a3 := mul_le_mul_of_nonneg_left om1 (by linarith : 0 ≤ 1 + D)
    linarith
  have M0 : 0 < M := by linarith
  have six' : (1 - z) * x ≤ (1 - y) * (om * p + e) := le_of_mul_le_mul_right (by linarith) x0
  have k5 : B * M ≤ c * D := by
    have a1 : B * M * x ≤ t * y * (z - y) * x := by
      have b1 := mul_le_mul_of_nonneg_left six' ty.le
      have b2 : B * M * x = t * y * (1 - y) * M := by rw [hB]; ring
      rw [b2, hM]; linarith
    have a2 := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right a1 x0) N0.le
    have a3 := mul_le_mul_of_nonneg_left k3 ty.le
    have a4 : t * y * ((y - h) * D) = c * D * N := by linear_combination D * hc
    exact le_of_mul_le_mul_right (by linarith) N0
  -- a lower bound for `B`
  have k6 : x * (D + Q * (1 - x)) ≤ B * (d + (1 - Q) * x) := by
    rcases le_or_gt x B with q | q
    · have a1 := mul_le_mul_of_nonneg_right q (add_pos S.d0 (mul_pos A x0)).le
      have a2 := mul_nonneg x0.le (mul_nonneg A.le x0.le)
      have a3 := mul_nonneg x0.le (mul_nonneg A.le a.le)
      rw [hD]; linarith
    · have a1 : om * p * (x - B) ≤ e * ((1 - x) + B) := by
        have b1 := mul_le_mul_of_nonneg_left six' ty.le
        have b2 : t * y * (1 - z) ≤ B * (om * p + e) := by
          have : t * y * ((1 - y) * (om * p + e)) = B * (om * p + e) * x := by linear_combination (om * p + e) * hB
          exact le_of_mul_le_mul_right (by linarith) x0
        linarith
      have a2 : d * e ≤ om * x * (1 - Q) * p := by
        have b1 := mul_nonneg (mul_pos S.w0 S.k0).le Q0.le
        have b2 := mul_le_mul_of_nonneg_right (by linarith [S.P10] : k ≤ w * ((1 - k) * (1 - Q))) S.p0.le
        have b3 := mul_pos S.k0 L
        have b4 : (1 - k) * e ≤ (1 - k) * (w * (1 - Q) * p) := by linarith [S.e_eq]
        have b5 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left b4 (sub_pos.2 S.k1)) S.d0.le
        rw [← hom]; linarith
      have a3 := mul_le_mul_of_nonneg_right a2 (sub_pos.2 q).le
      have a4 := mul_le_mul_of_nonneg_left a1 (mul_pos x0 A).le
      have a5 : d * (x - B) ≤ x * (1 - Q) * ((1 - x) + B) := le_of_mul_le_mul_left (by linarith) S.e0
      rw [hD]; linarith
  -- an upper bound for `c`
  have q1 : 0 < 1 - Q * (1 - Q) := by linarith [mul_pos Q0 Q0]
  have k7 : c * (1 - Q * (1 - Q)) ≤ Q * (1 - Q) * (1 + 2 * D) := by
    have a1 : (y - h) * (1 - Q * (1 - Q)) ≤ (1 - Q) * (y - h * (1 - Q)) := by
      have := mul_nonneg Q0.le (by linarith [mul_lt_mul_of_pos_left S.y1 Q0, S.Q_lt] : 0 ≤ h - y * Q)
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 ty.le
    have a3 := mul_le_mul_of_nonneg_left (S.length_le O) A.le
    rw [← hD] at a3
    have a4 : ((1 - Q) * y - Q * D) * (r + s + h - 1) = y * N + D * (y - h) := by
      rw [hN]; linear_combination (y + D) * S.eQ
    have T0 : 0 < r + s + h - 1 := by linarith [S.T1]
    have a5 : 0 ≤ y * N + D * (y - h) := add_nonneg (mul_pos y0 N0).le (mul_nonneg D0 hy.le)
    have a6 : 0 ≤ (1 - Q) * y - Q * D := nonneg_of_mul_nonneg_left (by rw [a4]; exact a5) T0
    have a7 : (1 - s) * ((1 - Q) * y - Q * D) ≤ Q * (y * N + D * (y - h)) := by
      have b1 := mul_le_mul_of_nonneg_right S.hv a6
      have b2 : h * ((1 - Q) * y - Q * D) = Q * (y * N + D * (y - h)) := by linear_combination ((1 - Q) * y - Q * D) * S.eQ + Q * a4
      linarith
    have a8 : y * N + D * (y - h) ≤ N * (1 + 2 * D) := by
      have b1 := mul_le_mul_of_nonneg_right S.y1.le N0.le
      have b2 := mul_le_mul_of_nonneg_left (by linarith [S.hv, S.r1, S.y1] : y - h ≤ 2 * N) D0
      linarith
    have a9 := mul_le_mul_of_nonneg_left a7 A.le
    have b1 := mul_le_mul_of_nonneg_left a8 (mul_pos Q0 A).le
    have b2 : t * y * ((y - h) * (1 - Q * (1 - Q))) = c * (1 - Q * (1 - Q)) * N := by linear_combination (1 - Q * (1 - Q)) * hc
    exact le_of_mul_le_mul_right (by linarith) N0
  have k8 : c * (d + (1 - Q) * x) ≤ 13 / 50 * (1 + 2 * D) * x := by
    have q2 : 0 < 1 + Q ^ 2 := by positivity
    have D1 : 0 < 1 + 2 * D := by linarith
    have a1 : (d + (1 - Q) * x) * (1 + Q ^ 2) ≤ (1 - Q) * (1 + Q + Q ^ 2) * x := by
      have := mul_le_mul_of_nonneg_left (by linarith [S.y1] : x + y - 1 ≤ x) (mul_pos Q0 A).le
      linarith [S.d_le O]
    have a2 := mul_le_mul k7 a1 (mul_pos (add_pos S.d0 (mul_pos A x0)) q2).le (mul_pos (mul_pos Q0 A) D1).le
    have a3 := mul_le_mul_of_nonneg_right (poly_five Q0.le S.Q1.le) (mul_pos D1 x0).le
    exact le_of_mul_le_mul_right (by linarith) (mul_pos q1 q2)
  have k9 := mul_le_mul_of_nonneg_right k5 (add_pos S.d0 (mul_pos A x0)).le
  have l1 := mul_le_mul_of_nonneg_left k6 M0.le
  have l2 := mul_le_mul_of_nonneg_left k8 D0
  have l3 := mul_le_mul_of_nonneg_left (by linarith : 13 / 50 * (1 + 2 * D) ≤ M) (mul_nonneg D0 x0.le)
  have l4 := mul_pos (mul_pos M0 x0) (mul_pos Q0 a)
  linarith

end

/-! ## The second product for the view from `p k` to `A j` -/

theorem b_le' : 1 - y ≤ Q * (1 - Q) * p := by
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [S.x1, S.y1] : x + y - 1 ≤ 1) (mul_pos S.Q0 (sub_pos.2 S.Q1)).le) S.p0.le
  linarith [S.d_p O, S.db]

/-- A bound for the last term of the second product. -/
theorem square : (1 - z) * (z - y) * 4 ≤ p * Q * (1 - Q) * (1 - y) := by
  have k2 := mul_le_mul_of_nonneg_right (S.b_le' O) (sub_pos.2 S.y1).le
  linarith [sq_nonneg ((1 - y) - 2 * (1 - z))]

/-- The view through two piercing points, for the last term. -/
theorem last : t * (1 - z) * (z - y) * 4 ≤ w * p * ((1 - k - Q) * (1 - Q) * (1 - y)) := by
  have k1 := mul_le_mul_of_nonneg_left (S.square O) S.t0.le
  have k2 := mul_le_mul_of_nonneg_right S.P20 (mul_pos S.p0 (mul_pos (sub_pos.2 S.Q1) (sub_pos.2 S.y1))).le
  linarith

omit O in
theorem p_ge : 1 - k ≤ p := by
  have k2 := mul_nonneg (sub_pos.2 S.p1).le (sub_pos.2 S.z1).le
  have k3 : (k - (1 - p)) * (e + (p + z - 1)) = e - (1 - p) * (e + (p + z - 1)) := by linear_combination (-1) * S.ek
  have k4 : 0 ≤ (k - (1 - p)) * (e + (p + z - 1)) := by
    rw [k3]
    linarith [mul_le_mul_of_nonneg_right S.ep S.p0.le]
  linarith [nonneg_of_mul_nonneg_left k4 (add_pos S.e0 S.Y0)]


/-- An upper bound for `1 - z`. -/
theorem face_lt : r * (1 - z) < p * (1 - h) := by
  have z0 := S.z0
  have p0 := S.p0
  have k1 := mul_lt_mul_of_pos_left (S.J_lt' O) p0
  have k2 : p * h ≤ r * z := by
    linarith [mul_lt_mul_of_pos_right S.r1 z0, mul_lt_mul_of_pos_right S.p1 S.h0, S.h_lt_z O]
  have k3 := mul_le_mul_of_nonneg_right k2 (sub_nonneg.2 S.L_le)
  have k4 := mul_pos (mul_pos p0 (sub_pos.2 S.skj)) z0
  exact lt_of_mul_lt_mul_right (by linarith : r * (1 - z) * z < p * (1 - h) * z) z0.le

/-- The last term of the second product, for a small `Q` and a large `h`. -/
theorem last_large (q : Q < 1 / 6) (h2 : 2 / 3 ≤ h) : t * (1 - z) * (z - y) < w * p * (Q - d) := by
  have Q0 := S.Q0
  have k0 := S.k0
  have z0 := S.z0
  have L := sub_pos.2 S.z1
  have A := sub_pos.2 S.Q1
  have T4 : 4 < r + s + h - 1 := by
    by_contra! c
    linarith [S.eQ, mul_le_mul_of_nonneg_left c Q0.le]
  have k4 : k < 1 / 4 := by
    by_contra! c
    linarith [S.skj, S.s1, mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ r + s + h - 1)]
  have hk : h * k < Q * s := by
    have a1 := mul_lt_mul_of_pos_left S.skj Q0
    have a2 : Q * (k * (r + s + h - 1)) = h * k := by linear_combination (-k) * S.eQ
    linarith
  have s3 : s < 3 / 7 := by
    have a1 := mul_le_mul_of_nonneg_left (by linarith : s - 1 / 3 ≤ h - (1 - s)) (sub_pos.2 S.k1).le
    have a2 := mul_lt_mul_of_pos_right q S.s0
    by_contra! c
    have a3 := mul_le_mul_of_nonneg_right k4.le (by linarith : 0 ≤ s - 1 / 3)
    linarith [S.J_lt O]
  have k5 : k < Q * (1 - k) := by
    have a1 : s < (1 - k) * h := by linarith [mul_le_mul_of_nonneg_left h2 (sub_pos.2 S.k1).le]
    have a2 := mul_lt_mul_of_pos_left a1 k0
    have a3 := mul_lt_mul_of_pos_left hk (sub_pos.2 S.k1)
    exact lt_of_mul_lt_mul_right (by linarith : k * s < Q * (1 - k) * s) S.s0.le
  have k6 : 1 - z ≤ p * (Q - d) := by
    have M := sub_nonneg.2 S.L_le
    have a1 : k * d * z ≤ Q * (k * p - (1 - z)) := by
      have b1 := mul_le_mul_of_nonneg_right (prod_le_one (by linarith : 1 - Q ≤ 1) S.X0.le (by linarith [S.x1, S.y1] : x + y - 1 ≤ 1)) (mul_nonneg Q0.le M)
      linarith [S.d_ratio O]
    have a2 := mul_le_mul_of_nonneg_left a1 S.p0.le
    have a3 := mul_le_mul_of_nonneg_right S.p1.le (mul_nonneg Q0.le M)
    have a4 := mul_le_mul_of_nonneg_left S.p1.le (mul_pos (mul_pos Q0 L) k0).le
    have a5 := mul_lt_mul_of_pos_right k5 L
    have a6 := mul_le_mul_of_nonneg_left S.z1.le (mul_pos k0 L).le
    exact le_of_mul_le_mul_left (by linarith : k * z * (1 - z) ≤ k * z * (p * (Q - d))) (mul_pos k0 z0)
  have k7 : t * (z - y) < w := by
    have a1 := mul_lt_mul_of_pos_left (by linarith [S.b_le' O] : z - y < Q * (1 - Q) * p) S.t0
    have a2 := mul_le_mul_of_nonneg_right S.P20 (mul_pos A S.p0).le
    have a3 : (1 - k - Q) * ((1 - Q) * p) ≤ 1 := prod_le_one (by linarith) (mul_pos A S.p0).le (prod_le_one (by linarith) S.p0.le S.p1.le)
    linarith [mul_le_mul_of_nonneg_left a3 S.w0.le]
  linarith [mul_lt_mul_of_pos_left k7 L, mul_le_mul_of_nonneg_left k6 S.w0.le]

/-- The last term of the second product, for a small `Q` and a small `h`. -/
theorem last_small (q : Q < 1 / 6) (h2 : h < 2 / 3) : t * (1 - z) * (z - y) < w * p * (Q ^ 2 + Q * (1 - Q) * (1 - y) + 4 * Q * (1 - x)) := by
  have Q0 := S.Q0
  have L := sub_pos.2 S.z1
  have A := sub_pos.2 S.Q1
  have a := sub_pos.2 S.x1
  have b := sub_pos.2 S.y1
  have v := sub_pos.2 S.s1
  have y0 := S.y0
  have wp := mul_pos S.w0 S.p0
  have QA := mul_pos Q0 A
  have bQ : 1 - y ≤ Q * (1 - Q) := (S.b_le' O).trans (mul_le_of_le_one_right QA.le S.p1.le)
  have b5 : 1 - y < 5 / 36 := by linarith [mul_pos (sub_pos.2 q) (by linarith : 0 < 5 / 6 - Q)]
  have N : 7 / 36 < y - h := by linarith
  have k1 := mul_le_mul_of_nonneg_right S.view (mul_pos L b).le
  -- the two terms of the view from `p j` to `A i`
  have k2 : w * d * (r - d) * ((1 - z) * (1 - y)) ≤ w * p * (Q * (1 - Q) * y * (1 - y) * (1 - h)) := by
    have wd := mul_pos (mul_pos S.w0 S.d0) b
    have a1 := mul_le_mul_of_nonneg_left (S.face_lt O).le wd.le
    have a2 := mul_pos (mul_pos wd S.d0) L
    have a3 : d ≤ Q * (1 - Q) * y := by linarith [S.d_le' O, mul_le_mul_of_nonneg_left (by linarith : x + y - 1 ≤ y) QA.le]
    have a4 := mul_le_mul_of_nonneg_right a3 (mul_pos (mul_pos wp b) (by linarith : 0 < 1 - h)).le
    linarith
  have k3 : (1 - x) * (x - s) * ((1 - z) * (1 - y)) ≤ w * p * ((1 - x) * (2 / 3) * (Q * (1 - Q) * y)) := by
    have a1 : 1 - z ≤ w * p := by
      have b1 := mul_le_mul_of_nonneg_right S.P10 S.p0.le
      have b2 := mul_pos wp (add_pos S.k0 Q0)
      linarith [S.L_le]
    have a2 : x - s ≤ 2 / 3 := by linarith [S.hv]
    have a3 : 1 - y ≤ Q * (1 - Q) * y := by linarith [S.db, S.d_le' O, mul_le_mul_of_nonneg_left (by linarith : x + y - 1 ≤ y) QA.le]
    have a4 := mul_le_mul_of_nonneg_left a2 (mul_pos a (mul_pos L b)).le
    have a5 := mul_le_mul a1 a3 b.le wp.le
    have a6 := mul_le_mul_of_nonneg_left a5 a.le
    linarith
  have k4 : Q * (1 - Q) * (1 - y) * (1 - h) + (1 - x) * (2 / 3) * (Q * (1 - Q)) < (y - h) * (Q ^ 2 + Q * (1 - Q) * (1 - y) + 4 * Q * (1 - x)) := by
    have a1 : (1 - y) * (1 - y) ≤ Q * Q := by
      have : 1 - y ≤ Q := bQ.trans (mul_le_of_le_one_right Q0.le (by linarith))
      exact mul_le_mul this this b.le Q0.le
    have a2 := mul_le_mul_of_nonneg_left a1 QA.le
    have a3 := mul_lt_mul_of_pos_right (by linarith : Q < y - h) (mul_pos Q0 Q0)
    have a4 := mul_pos (mul_pos Q0 Q0) (mul_pos Q0 Q0)
    have a5 := mul_lt_mul_of_pos_right N (mul_pos Q0 a)
    have a6 := mul_pos (mul_pos Q0 Q0) a
    linarith [mul_pos Q0 a]
  have k5 := mul_lt_mul_of_pos_left k4 (mul_pos wp y0)
  have k6 := mul_pos (mul_pos S.t0 L) L
  have yN := mul_pos y0 (by linarith : 0 < y - h)
  have k7 := mul_pos k6 yN
  exact lt_of_mul_lt_mul_right (by linarith : t * (1 - z) * (z - y) * (y * (y - h)) < w * p * (Q ^ 2 + Q * (1 - Q) * (1 - y) + 4 * Q * (1 - x)) * (y * (y - h))) yN.le

/-- **The second product for the view from `p k` to `A j` is positive.** -/
theorem second : 0 < w * p * (p - d) - e * (x - e) - t * (1 - z) * (z - y) := by
  have Q0 := S.Q0
  have A := sub_pos.2 S.Q1
  have a := sub_pos.2 S.x1
  have b := sub_pos.2 S.y1
  have p0 := S.p0
  have f := S.f0
  have K := sub_pos.2 S.k1
  have wp := mul_pos S.w0 p0
  have bp := S.b_le' O
  have last := S.last O
  have fA : (1 - k - Q) * (1 - Q) ≤ 1 := prod_le_one (by linarith [S.k0]) A.le (by linarith)
  rcases lt_or_ge x e with c | c
  · have k1 := mul_pos S.e0 (sub_pos.2 c)
    have q4 : Q * (1 - Q) ≤ 1 / 4 := by linarith [sq_nonneg (Q - 1 / 2)]
    have k2 := mul_le_mul_of_nonneg_right q4 p0.le
    have k3 : d ≤ p / 4 := by
      have a1 := mul_le_mul_of_nonneg_left (by linarith [S.x1, S.y1] : x + y - 1 ≤ 1) (mul_pos (mul_pos Q0 A) p0).le
      linarith [S.d_p O]
    have k4 := mul_le_mul_of_nonneg_right fA b.le
    have k5 := mul_lt_mul_of_pos_left (by linarith : (1 - k - Q) * (1 - Q) * (1 - y) < 4 * (p - d)) wp
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m * (1 - k) = 1 - k - Q := ⟨(1 - k - Q) / (1 - k), div_mul_cancel₀ _ K.ne'⟩
  have m0 : 0 < m := pos_of_mul_pos_left (hm.symm ▸ f) K.le
  have m1 : m ≤ 1 := le_of_mul_le_mul_right (by linarith) K
  have fm : 1 - k - Q ≤ m := by linarith [mul_pos m0 S.k0]
  -- the first two terms
  have k1 : w * p * (Q - d + m * (1 - x)) ≤ w * p * (p - d) - e * (x - e) := by
    have a1 : e ≤ w * m * p := by
      have b1 := mul_le_mul_of_nonneg_right S.P10 p0.le
      have b2 := mul_pos S.k0 (sub_pos.2 S.z1)
      have b3 : (1 - k) * (w * m * p) = w * (1 - k - Q) * p := by linear_combination w * p * hm
      exact le_of_mul_le_mul_left (by linarith [S.e_eq] : (1 - k) * e ≤ (1 - k) * (w * m * p)) K
    have a2 := mul_le_mul_of_nonneg_right a1 (sub_nonneg.2 c)
    have a3 := mul_le_mul_of_nonneg_left (by linarith [S.ep] : x - e ≤ p - (1 - x)) m0.le
    have a4 := mul_le_mul_of_nonneg_right S.p_ge (sub_nonneg.2 m1)
    have a5 := mul_le_mul_of_nonneg_left (by linarith : Q - d + m * (1 - x) ≤ p - d - m * (x - e)) wp.le
    linarith
  have k2 : Q ^ 2 + Q * (1 - Q) * (1 - y) ≤ Q - d := by
    linarith [S.d_le' O, mul_pos (mul_pos Q0 A) a]
  have ma := mul_pos m0 a
  suffices k : t * (1 - z) * (z - y) < w * p * (Q - d + m * (1 - x)) by linarith
  -- the case of a large `Q`
  have large : (1 - k - Q) * (1 - Q) ^ 2 < 4 * Q → t * (1 - z) * (z - y) < w * p * (Q - d + m * (1 - x)) := fun l => by
    have a1 := mul_lt_mul_of_pos_right l Q0
    have a2 := mul_le_mul_of_nonneg_left (bp.trans (mul_le_of_le_one_right (mul_pos Q0 A).le S.p1.le)) (mul_pos f A).le
    have a3 := mul_pos (mul_pos Q0 A) b
    have a4 := mul_lt_mul_of_pos_left (by linarith : (1 - k - Q) * (1 - Q) * (1 - y) < 4 * (Q - d + m * (1 - x))) wp
    linarith
  rcases le_or_gt (1 / 6) Q with q | q
  · refine large ?_
    have a1 := mul_le_mul_of_nonneg_right (by linarith [S.k0] : 1 - k - Q ≤ 1 - Q) (sq_nonneg (1 - Q))
    have a2 : (1 - Q) ^ 3 ≤ (5 / 6) ^ 3 := by gcongr; linarith
    linarith
  rcases le_or_gt (1 - k - Q) (4 * Q) with g | g
  · refine large ?_
    have a1 : (1 - Q) ^ 2 < 1 := by linarith [mul_pos Q0 (by linarith : 0 < 2 - Q)]
    linarith [mul_lt_mul_of_pos_left a1 f]
  rcases le_or_gt (2 / 3) h with h2 | h2
  · linarith [S.last_large O q h2, mul_pos wp ma]
  · have a1 := mul_lt_mul_of_pos_right (g.trans_le fm) a
    have a2 := mul_lt_mul_of_pos_left (by linarith : Q ^ 2 + Q * (1 - Q) * (1 - y) + 4 * Q * (1 - x) < Q - d + m * (1 - x)) wp
    exact (S.last_small O q h2).trans a2

end

end Small

/-- An instance of `Small` and `Ordinary`. The numbers are the coefficients `![![1/10, 93/100, 91/100], ![99/100, 41/100, 99/100], ![7/5, 47/100, 27/50]]`. -/
example : Small (1 / 10) (93 / 100) (91 / 100) (99 / 100) (41 / 100) (99 / 100) (7 / 5) (47 / 100) (27 / 50) (109 / 100) (1 / 2) (5 / 47) (41 / 139) (18 / 47) ∧ Ordinary (99 / 100) (41 / 100) (99 / 100) (7 / 5) (47 / 100) (27 / 50) (109 / 100) (1 / 2) (5 / 47) (18 / 47) := by
  constructor <;> constructor <;> norm_num

end MinimalityExtra.OneLargeCoefficient
