module

public import MinimalityExtra.OneLargeCoefficient

/-!
# One coefficient that is not smaller than one: a face is visible

The letters are those of `MinimalityExtra.OneLargeCoefficient`: `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, and `r` is at least `1`. The number `N = (r - 1) * nki + s * nkj + h` is the product of the normal of the face `p k`, `A i`, `A j` with `A k - p i`.

- `Hidden`: a shape with `N ≤ 0`. The lengths do not occur. `Hidden.nkj_neg`, ..., `Hidden.ten`: inequalities for such a shape.
- `Hidden.y_ge`, ..., `Hidden.excess`: more inequalities, if the plane of the second triangle is not lower on the side of `p i` than on the side of `p j`.
- `Lengths`: the views that are used, for a solid that is not locally Rupert. `Hidden.first`, ..., `Hidden.false`: `N ≤ 0` is impossible.
- `visible`: the result for the solid. `guard`: the condition in `heights_inner` is always true.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OneLargeCoefficient

/-! ## Numbers for the shape -/

/-- A shape for which the face `p k`, `A i`, `A j` is not visible in the direction from `p i` to `A k`. This is the field `N`. The numbers `ci`, `cj`, `ck` are the piercing numbers, and `k` is the ratio `h / s`. -/
structure Hidden (d x y p e z r s h nji njk nki nkj ci cj ck k : ℝ) : Prop where
  d0 : 0 < d
  x0 : 0 < x
  y0 : 0 < y
  e0 : 0 < e
  z0 : 0 < z
  s0 : 0 < s
  h0 : 0 < h
  r1 : 1 ≤ r
  x1 : x < 1
  y1 : y < 1
  p1 : p < 1
  z1 : z < 1
  s1 : s < 1
  /-- The sums of the diagonal and one more coefficient. -/
  da : 1 - x ≤ d
  ez : 1 - z ≤ e
  hv : 1 - s ≤ h
  X0 : 0 < x + y - 1
  Y0 : 0 < p + z - 1
  /-- The faces. -/
  m01 : d * e < x * p
  m02 : d * h < y * r
  ji : d * nji + x + y * njk = 1
  jk : r * nji + s + h * njk = 1
  ki : d * nki + x * nkj + y = 1
  kj : p * nki + e * nkj + z = 1
  nki1 : nki < 1
  /-- The piercing numbers. -/
  ci0 : 0 < ci
  cj0 : 0 < cj
  ck0 : 0 < ck
  di : ci * (d + (x + y - 1)) = d
  dj : cj * (e + (p + z - 1)) = e
  dk : ck * (h + (r + s - 1)) = h
  sum : ci + cj + ck ≤ 1
  skj : cj * (h + (r + s - 1)) < s
  /-- The face is hidden. -/
  N : (r - 1) * nki + s * nkj + h ≤ 0
  K : h = k * s

variable {d x y p e z r s h w t nij nik nji njk nki nkj Hi Hj Hk ci cj ck k : ℝ}

section
variable (B : Hidden d x y p e z r s h nji njk nki nkj ci cj ck k)
include B

theorem Hidden.Z0 : 0 < r + s - 1 := by linarith [B.r1, B.s0]

/-- The product of the normal with a piercing direction is positive. So `nkj < nki`. -/
theorem Hidden.n_lt : nkj < nki := by
  by_contra! c
  have Z0 := B.Z0
  have e0 := B.e0
  have p0 : 0 < p := by linarith [B.Y0, B.z1]
  have id : (e + (p + z - 1)) * ((r - 1) * nki + s * nkj + h) = (1 - nki) * ((1 - z) * (r + s - 1) + (e + p) * h) + (e + (p + z - 1)) * ((s - cj * (h + (r + s - 1))) * (nkj - nki)) := by
    linear_combination (h + (r + s - 1)) * B.kj + (h + (r + s - 1)) * (nkj - nki) * B.dj
  have R : 0 < e + (p + z - 1) := by linarith [B.Y0]
  have k1 : 0 < (1 - nki) * ((1 - z) * (r + s - 1) + (e + p) * h) :=
    mul_pos (sub_pos.2 B.nki1) (add_pos (mul_pos (sub_pos.2 B.z1) Z0) (mul_pos (add_pos e0 p0) B.h0))
  have k2 := mul_nonneg R.le (mul_nonneg (sub_pos.2 B.skj).le (sub_nonneg.2 c))
  linarith [mul_nonpos_of_nonneg_of_nonpos R.le B.N]

theorem Hidden.nkj_neg : nkj < 0 := by
  by_contra! c
  linarith [B.N, B.h0, mul_nonneg B.s0.le c, mul_nonneg (sub_nonneg.2 B.r1) (c.trans_lt B.n_lt).le]

theorem Hidden.nki_pos : 0 < nki := by
  refine pos_of_mul_pos_right (a := d) ?_ B.d0.le
  linarith [B.ki, B.y1, mul_pos B.x0 (neg_pos.2 B.nkj_neg)]

theorem Hidden.k0 : 0 < k := pos_of_mul_pos_left (B.K ▸ B.h0) B.s0.le

theorem Hidden.k_le : k ≤ -nkj := by
  refine le_of_mul_le_mul_left (a := s) ?_ B.s0
  linarith [B.N, B.K, mul_nonneg (sub_nonneg.2 B.r1) B.nki_pos.le]

theorem Hidden.d_gt : 1 - y + x * k < d := by
  linarith [B.ki, mul_lt_mul_of_pos_left B.nki1 B.d0, mul_le_mul_of_nonneg_left B.k_le B.x0.le]

theorem Hidden.p_gt : 1 - z + e * k < p := by
  have p0 : 0 < p := by linarith [B.Y0, B.z1]
  linarith [B.kj, mul_lt_mul_of_pos_left B.nki1 p0, mul_le_mul_of_nonneg_left B.k_le B.e0.le]

theorem Hidden.p0 : 0 < p := by linarith [B.Y0, B.z1]

/-- A bound for `r - 1`. -/
theorem Hidden.R_lt : x * (r - 1) < s * (d - (1 - y) - x * k) := by
  refine lt_of_mul_lt_mul_left (a := nki) ?_ B.nki_pos.le
  have id : nki * (s * (d - (1 - y) - x * k)) - nki * (x * (r - 1)) = -(x * ((r - 1) * nki + s * nkj + h)) + s * ((1 - nki) * (1 - y + x * k)) := by
    linear_combination s * B.ki + x * B.K
  have k1 := mul_pos B.s0 (mul_pos (sub_pos.2 B.nki1) (add_pos (sub_pos.2 B.y1) (mul_pos B.x0 B.k0)))
  linarith [mul_nonpos_of_nonneg_of_nonpos B.x0.le B.N]

/-- The condition of the view `P01` is true. -/
theorem Hidden.guard01 : (r - 1) * (x + y - 1) < d * (s + h) := by
  have k1 := mul_nonneg (sub_nonneg.2 B.r1) (sub_pos.2 B.y1).le
  have k2 := mul_pos B.s0 (add_pos (sub_pos.2 B.y1) (mul_pos B.x0 B.k0))
  linarith [B.R_lt, mul_pos B.d0 B.h0]

theorem Hidden.ij : (1 - ci - cj) * ((d + (x + y - 1)) * (e + (p + z - 1))) = (x + y - 1) * (p + z - 1) - d * e := by
  linear_combination (-(e + (p + z - 1))) * B.di - (d + (x + y - 1)) * B.dj

theorem Hidden.ik : (1 - ci - ck) * ((d + (x + y - 1)) * (h + (r + s - 1))) = (x + y - 1) * (r + s - 1) - d * h := by
  linear_combination (-(h + (r + s - 1))) * B.di - (d + (x + y - 1)) * B.dk

theorem Hidden.Ri : 0 < d + (x + y - 1) := add_pos B.d0 B.X0
theorem Hidden.Rj : 0 < e + (p + z - 1) := add_pos B.e0 B.Y0
theorem Hidden.Rk : 0 < h + (r + s - 1) := add_pos B.h0 B.Z0

theorem Hidden.E0 : d * e < (x + y - 1) * (p + z - 1) := by
  linarith [B.ij, mul_pos (by linarith [B.sum, B.ck0] : 0 < 1 - ci - cj) (mul_pos B.Ri B.Rj)]

theorem Hidden.dh : d * h < (x + y - 1) * (r + s - 1) := by
  linarith [B.ik, mul_pos (by linarith [B.sum, B.cj0] : 0 < 1 - ci - ck) (mul_pos B.Ri B.Rk)]

theorem Hidden.kx_lt : k * x < x + y - 1 := by
  refine lt_of_mul_lt_mul_left (a := s * (d + (x + y - 1))) ?_ (mul_pos B.s0 B.Ri).le
  have id : s * (d + (x + y - 1)) * (x + y - 1) - s * (d + (x + y - 1)) * (k * x) = (x + y - 1) * (s * (d - (1 - y) - x * k) - x * (r - 1)) + x * ((x + y - 1) * (r + s - 1) - d * h) := by
    linear_combination x * d * B.K
  linarith [mul_pos B.X0 (sub_pos.2 B.R_lt), mul_pos B.x0 (sub_pos.2 B.dh)]

theorem Hidden.h_le : h ≤ k := by
  linarith [B.K, mul_lt_mul_of_pos_left B.s1 B.k0]

theorem Hidden.k_lt_y : k < y := by
  refine lt_of_mul_lt_mul_right (a := x) ?_ B.x0.le
  linarith [B.kx_lt, mul_pos (sub_pos.2 B.x1) (sub_pos.2 B.y1)]

theorem Hidden.h_lt_y : h < y := B.h_le.trans_lt B.k_lt_y
theorem Hidden.k1 : k < 1 := B.k_lt_y.trans B.y1

/-- The piercing number `ck` is large. -/
theorem Hidden.ck_gt : k * (1 - ci) < ck := by
  have k1 : (x + y - 1) * (h + (r + s - 1)) < s * (d + (x + y - 1)) := by
    refine lt_of_mul_lt_mul_left (a := x) ?_ B.x0.le
    have id : x * (s * (d + (x + y - 1))) - x * ((x + y - 1) * (h + (r + s - 1))) = (x + y - 1) * (s * (d - (1 - y) - x * k) - x * (r - 1)) + s * (d + (x + y - 1)) * (1 - y) := by
      linear_combination (-(x * (x + y - 1))) * B.K
    linarith [mul_pos B.X0 (sub_pos.2 B.R_lt), mul_pos (mul_pos B.s0 B.Ri) (sub_pos.2 B.y1)]
  refine lt_of_mul_lt_mul_left (a := (d + (x + y - 1)) * (h + (r + s - 1))) ?_ (mul_pos B.Ri B.Rk).le
  have id : (d + (x + y - 1)) * (h + (r + s - 1)) * ck - (d + (x + y - 1)) * (h + (r + s - 1)) * (k * (1 - ci)) = k * (s * (d + (x + y - 1)) - (x + y - 1) * (h + (r + s - 1))) := by
    linear_combination (d + (x + y - 1)) * B.dk + k * (h + (r + s - 1)) * B.di + (d + (x + y - 1)) * B.K
  linarith [mul_pos B.k0 (sub_pos.2 k1)]

theorem Hidden.z_large : 1 - z < (1 - k) * (1 - ci) := by
  have k1 : 1 - z ≤ cj := by
    refine le_of_mul_le_mul_right (a := e + (p + z - 1)) ?_ B.Rj
    linarith [B.dj, mul_nonneg B.z0.le (sub_nonneg.2 B.ez), mul_pos (sub_pos.2 B.z1) (sub_pos.2 B.p1)]
  linarith [B.sum, B.ck_gt]

/-- Two faces, without the normal. -/
theorem Hidden.two_faces : p * (1 - y + x * k) ≤ d * (1 - z + e * k) := by
  have id : d * (1 - z + e * k) - p * (1 - y + x * k) = (-nkj - k) * (x * p - d * e) := by linear_combination p * B.ki - d * B.kj
  linarith [mul_nonneg (sub_nonneg.2 B.k_le) (sub_pos.2 B.m01).le]

theorem Hidden.de_ge : p * (x * k) ≤ d * e * (1 + k) := by
  linarith [B.two_faces, mul_pos B.p0 (sub_pos.2 B.y1), mul_nonneg B.d0.le (sub_nonneg.2 B.ez)]

theorem Hidden.u_lt : (1 - z) * (1 + k) < p := by
  linarith [B.p_gt, mul_nonneg B.k0.le (sub_nonneg.2 B.ez)]

theorem Hidden.E_le : (1 + k) * ((x + y - 1) * (p + z - 1) - d * e) ≤ x * (p - (1 - z) * (1 + k)) := by
  linarith [B.de_ge, mul_pos (mul_pos (sub_pos.2 B.y1) B.Y0) (by linarith [B.k0] : 0 < 1 + k)]

theorem Hidden.Ri_gt : x * (1 + k) < d + (x + y - 1) := by linarith [B.d_gt]

theorem Hidden.U0 : 0 < 1 - (1 - z) * (1 + k) := by linarith [B.u_lt, B.p1]

/-- The sum of the piercing numbers gives a bound for `k`. -/
theorem Hidden.k_sq : k * k ≤ (1 - (1 - z) * (1 + k)) * ci * (1 - k) := by
  have Ri := B.Ri
  have E := sub_pos.2 B.E0
  have k0 := B.k0
  have c1 := sub_pos.2 B.k1
  have g0 : 0 < 1 + k := by linarith
  have a1 : e * h * ((d + (x + y - 1)) * (d + (x + y - 1))) ≤ ((x + y - 1) * (p + z - 1) - d * e) * ((x + y - 1) * (r + s - 1) - d * h) := by
    have m := mul_le_mul (by linarith [B.sum] : cj ≤ 1 - ci - ck) (by linarith [B.sum] : ck ≤ 1 - ci - cj) B.ck0.le (by linarith [B.sum, B.cj0])
    have m' := mul_le_mul_of_nonneg_right m (mul_pos (mul_pos Ri Ri) (mul_pos B.Rj B.Rk)).le
    have i1 : e * h * ((d + (x + y - 1)) * (d + (x + y - 1))) = cj * ck * ((d + (x + y - 1)) * (d + (x + y - 1)) * ((e + (p + z - 1)) * (h + (r + s - 1)))) := by
      linear_combination (-(h * ((d + (x + y - 1)) * (d + (x + y - 1))))) * B.dj - cj * (e + (p + z - 1)) * ((d + (x + y - 1)) * (d + (x + y - 1))) * B.dk
    rw [i1, ← B.ij, ← B.ik]
    linarith
  have a2 : (x + y - 1) * (r + s - 1) - d * h ≤ s * ((d + (x + y - 1)) * (1 - k)) := by
    have id : s * ((d + (x + y - 1)) * (1 - k)) - ((x + y - 1) * (r + s - 1) - d * h) = (s * (d - (1 - y) - x * k) - x * (r - 1)) + (1 - y) * (r - 1) + s * (1 - y) * (1 + k) := by
      linear_combination d * B.K
    linarith [B.R_lt, mul_nonneg (sub_pos.2 B.y1).le (sub_nonneg.2 B.r1), mul_pos (mul_pos B.s0 (sub_pos.2 B.y1)) g0]
  have a3 : e * k * (d + (x + y - 1)) ≤ ((x + y - 1) * (p + z - 1) - d * e) * (1 - k) := by
    refine le_of_mul_le_mul_left (a := s * (d + (x + y - 1))) ?_ (mul_pos B.s0 Ri)
    have i : s * (d + (x + y - 1)) * (e * k * (d + (x + y - 1))) = e * h * ((d + (x + y - 1)) * (d + (x + y - 1))) := by rw [B.K]; ring
    rw [i]
    linarith [mul_le_mul_of_nonneg_left a2 E.le]
  have a4 : k * k * (d + (x + y - 1)) ≤ (1 - (1 - z) * (1 + k)) * d * (1 - k) := by
    refine le_of_mul_le_mul_left (a := p * x) ?_ (mul_pos B.p0 B.x0)
    have b1 := mul_le_mul_of_nonneg_left a3 (mul_pos B.d0 g0).le
    have b2 := mul_le_mul_of_nonneg_right B.de_ge (mul_pos k0 Ri).le
    have b3 := mul_le_mul_of_nonneg_left B.E_le (mul_pos B.d0 c1).le
    have b4 := mul_nonneg (mul_pos (mul_pos B.d0 c1) B.x0).le (mul_pos (mul_pos (sub_pos.2 B.z1) g0) (sub_pos.2 B.p1)).le
    linarith
  refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ Ri
  have i : (1 - (1 - z) * (1 + k)) * ci * (1 - k) * (d + (x + y - 1)) = (1 - (1 - z) * (1 + k)) * d * (1 - k) := by linear_combination (1 - (1 - z) * (1 + k)) * (1 - k) * B.di
  rw [i]; exact a4

theorem Hidden.gap : h * k < (1 - (1 - z) * (1 + k)) * (z - h) := by
  have k1 := mul_pos B.U0 (sub_pos.2 B.z_large)
  have k2 := mul_le_mul_of_nonneg_left B.h_le B.U0.le
  linarith [B.k_sq, mul_le_mul_of_nonneg_right B.h_le B.k0.le]

theorem Hidden.h_lt_z : h < z :=
  sub_pos.1 (pos_of_mul_pos_right (B.gap.trans' (mul_pos B.h0 B.k0)) B.U0.le)

/-- The second height in the view from `p i` to `A j`, without the lengths. -/
theorem Hidden.ten : (s - e) * ((x + y - 1) * (p + z - 1) - d * e) < z * (z - h) * (d + (x + y - 1)) := by
  have E := sub_pos.2 B.E0
  have hz := mul_pos B.z0 (sub_pos.2 B.h_lt_z)
  have g0 : 0 < 1 + k := by linarith [B.k0]
  rcases le_or_gt s e with c | c
  · linarith [mul_nonneg (sub_nonneg.2 c) E.le, mul_pos hz B.Ri]
  · refine lt_of_mul_lt_mul_left (a := (1 + k) * (1 + k)) ?_ (mul_pos g0 g0).le
    have a1 : (1 + k) * (1 + k) * ((x + y - 1) * (p + z - 1) - d * e) ≤ (d + (x + y - 1)) * (1 - (1 - z) * (1 + k)) := by
      have b1 := mul_le_mul_of_nonneg_left B.E_le g0.le
      have b2 := mul_le_mul_of_nonneg_right B.Ri_gt.le B.U0.le
      have b3 := mul_pos (mul_pos g0 B.x0) (sub_pos.2 B.p1)
      linarith
    have a2 : (s - (1 - z)) * (1 - (1 - z) * (1 + k)) < (1 + k) * (1 + k) * (z * (z - h)) := by
      have id : (1 + k) * (1 + k) * (z * (z - h)) - (s - (1 - z)) * (1 - (1 - z) * (1 + k)) = (1 - (1 - z) * (1 + k)) * (1 - s) + k * ((1 - (1 - z) * (1 + k)) * (z - h) - h * k) + k * z * (1 - s) * (1 + k) := by
        rw [B.K]; ring
      have v := sub_pos.2 B.s1
      linarith [mul_pos B.U0 v, mul_pos B.k0 (sub_pos.2 B.gap), mul_pos (mul_pos (mul_pos B.k0 B.z0) v) g0]
    have b1 := mul_le_mul_of_nonneg_left a1 (sub_pos.2 c).le
    have b2 := mul_nonneg (mul_pos B.Ri B.U0).le (sub_nonneg.2 B.ez)
    have b3 := mul_lt_mul_of_pos_right a2 B.Ri
    linarith

/-! ## The plane of the second triangle -/

section
variable (P : (z - h) * (d - (1 - x)) ≤ (z - y) * (r + s - 1) + (y - h) * (e + p - 1))
include P

theorem Hidden.y_ge : z ≤ y := by
  by_contra! c
  have b0 := sub_pos.2 B.y1
  have hy := sub_pos.2 B.h_lt_y
  have c1 : p * (1 - y) < d * (1 - z) := by
    have id : d * (1 - z) - p * (1 - y) = -nkj * (x * p - d * e) := by linear_combination p * B.ki - d * B.kj
    linarith [mul_pos (neg_pos.2 B.nkj_neg) (sub_pos.2 B.m01)]
  have dp : 0 < d - p := by
    refine pos_of_mul_pos_left (b := 1 - z) ?_ (sub_pos.2 B.z1).le
    linarith [mul_lt_mul_of_pos_left c B.p0]
  have c2 : d * (z - y) < (1 - y) * (d - p) := by linarith
  have c3 : (d - p) * (d + x) < d * (d - p + x - e) := by linarith [B.m01]
  have dx := add_pos B.d0 B.x0
  have m3 : 0 < d - p + x - e := pos_of_mul_pos_right (c3.trans' (mul_pos dp dx)) B.d0.le
  have H : (y - h) * (d - p + x - e) ≤ (z - y) * (r + s - 1 - (d - (1 - x))) := by linarith
  have V : 0 < r + s - 1 - (d - (1 - x)) := pos_of_mul_pos_right (H.trans_lt' (mul_pos hy m3)) (sub_pos.2 c).le
  have c4 : (y - h) * (d + x) < (1 - y) * (r + s - 1 - (d - (1 - x))) := by
    refine lt_of_mul_lt_mul_left (a := d - p) ?_ dp.le
    linarith [mul_lt_mul_of_pos_left c3 hy, mul_le_mul_of_nonneg_left H B.d0.le, mul_lt_mul_of_pos_right c2 V]
  have id : x * ((y - h) * (d + x)) - x * ((1 - y) * (r + s - 1 - (d - (1 - x)))) = (d + (x + y - 1)) * ((x + y - 1 - k * x) + (1 - y) * (1 - s) + (k - h) * x) + (1 - y) * (s * (d - (1 - y) - x * k) - x * (r - 1)) := by
    rw [B.K]; ring
  have p1 := mul_pos B.Ri (add_pos_of_pos_of_nonneg (add_pos (sub_pos.2 B.kx_lt) (mul_pos b0 (sub_pos.2 B.s1))) (mul_nonneg (sub_nonneg.2 B.h_le) B.x0.le))
  linarith [mul_lt_mul_of_pos_left c4 B.x0, mul_pos b0 (sub_pos.2 B.R_lt)]

theorem Hidden.Z_ge : d - (1 - x) ≤ r + s - 1 := by
  by_contra! c
  have hy := sub_pos.2 B.h_lt_y
  have yz := B.y_ge P
  have k1 : r + s - 1 ≤ e + p - 1 := by
    refine le_of_mul_le_mul_left (a := y - h) ?_ hy
    linarith [mul_lt_mul_of_pos_left c (sub_pos.2 B.h_lt_z)]
  have k2 : s ≤ cj * (1 + s) := by
    have q0 := sub_pos.2 B.p1
    have k3 := mul_le_mul_of_nonneg_right (by linarith [B.r1] : s + (1 - p) ≤ e) (by linarith [B.sum, B.ci0, B.ck0] : 0 ≤ 1 - cj)
    linarith [B.dj, mul_lt_mul_of_pos_left B.z1 B.cj0]
  have k4 : s ≤ ci * (1 + s) := by
    have k3 := mul_le_mul_of_nonneg_right (by linarith [B.r1] : 1 - x + s ≤ d) (by linarith [B.sum, B.cj0, B.ck0] : 0 ≤ 1 - ci)
    linarith [B.di, mul_lt_mul_of_pos_left B.y1 B.ci0, B.x1]
  have k5 : 1 - s < ck * (1 + s) := by
    refine lt_of_mul_lt_mul_left (a := s) ?_ B.s0.le
    have a1 := mul_lt_mul_of_pos_right B.ck_gt (mul_pos B.s0 (by linarith [B.s0] : 0 < 1 + s))
    have a2 := mul_le_mul_of_nonneg_left (by linarith [B.sum, B.ck0] : cj ≤ 1 - ci) (mul_pos B.h0 (by linarith [B.s0] : 0 < 1 + s)).le
    have a3 := mul_le_mul_of_nonneg_left k2 B.h0.le
    have a4 := mul_le_mul_of_nonneg_right B.hv B.s0.le
    rw [B.K] at a2 a3 a4
    linarith
  linarith [mul_le_mul_of_nonneg_right B.sum (by linarith [B.s0] : 0 ≤ 1 + s)]

theorem Hidden.q_le : d - (1 - x) ≤ e + p - 1 := by
  refine le_of_mul_le_mul_left (a := y - h) ?_ (sub_pos.2 B.h_lt_y)
  linarith [mul_le_mul_of_nonneg_left (B.Z_ge P) (sub_nonneg.2 (B.y_ge P))]

omit P in
theorem Hidden.q_lt : d * e < x * (p + z - 1) := by
  linarith [B.E0, mul_pos (sub_pos.2 B.y1) B.Y0]

theorem Hidden.d1 : d < 1 := by
  by_contra! c
  have k1 := mul_le_mul_of_nonneg_left (by linarith [B.q_le P, B.p1] : d - (1 - x) ≤ e) B.d0.le
  have k2 := mul_pos B.x0 (by linarith [B.p1, B.z1] : 0 < 1 - (p + z - 1))
  linarith [B.q_lt, mul_nonneg (sub_nonneg.2 c) (by linarith [B.da] : 0 ≤ d + x)]

/-- The view from `p i` to `A j` exists. -/
theorem Hidden.guard_vj : 0 ≤ e + z * njk - (1 - p) * nji := by
  have a0 := sub_pos.2 B.x1
  have v0 := sub_pos.2 B.s1
  have q0 := sub_pos.2 B.p1
  rcases le_or_gt nji 0 with c | c
  · have k1 : 0 < njk := by
      refine pos_of_mul_pos_right (a := y) ?_ B.y0.le
      linarith [B.ji, mul_nonneg B.d0.le (neg_nonneg.2 c)]
    linarith [mul_pos B.z0 k1, mul_nonneg q0.le (neg_nonneg.2 c), B.e0]
  · have R0 : 0 < r * y - d * h := by linarith [B.m02]
    have i1 : njk * (r * y - d * h) = r * (1 - x) - d * (1 - s) := by linear_combination r * B.ji - d * B.jk
    have i2 : nji * (r * y - d * h) = (1 - s) * y - h * (1 - x) := by linear_combination y * B.jk - h * B.ji
    have T := mul_pos c R0
    rw [i2] at T
    have D0 := sub_nonneg.2 B.da
    have yz := B.y_ge P
    have b1 : (d - (1 - x)) * h ≤ s * z := by
      have c1 := mul_le_mul_of_nonneg_right (by linarith [B.q_le P] : d - (1 - x) ≤ e) (mul_pos B.k0 B.s0).le
      have c2 := mul_lt_mul_of_pos_right (by linarith [B.p_gt, B.p1] : e * k < z) B.s0
      rw [B.K]; linarith
    refine nonneg_of_mul_nonneg_left ?_ R0
    have i3 : (e + z * njk - (1 - p) * nji) * (r * y - d * h) = (e * (y * s - (d - (1 - x)) * h) + (1 - x) * (s * z - (d - (1 - x)) * h) + (d - (1 - x)) * (1 - s) * (y - z)) + (r - 1) * (e * y + z * (1 - x)) + (e + p - 1 - (d - (1 - x))) * ((1 - s) * y - h * (1 - x)) := by
      linear_combination z * i1 - (1 - p) * i2
    rw [i3]
    have c1 := mul_nonneg B.e0.le (by linarith [mul_le_mul_of_nonneg_left yz B.s0.le] : 0 ≤ y * s - (d - (1 - x)) * h)
    have c2 := mul_nonneg a0.le (sub_nonneg.2 b1)
    have c3 := mul_nonneg (mul_nonneg D0 v0.le) (sub_nonneg.2 yz)
    have c4 := mul_nonneg (sub_nonneg.2 B.r1) (add_pos (mul_pos B.e0 B.y0) (mul_pos B.z0 a0)).le
    have c5 := mul_nonneg (sub_nonneg.2 (B.q_le P)) T.le
    linarith

theorem Hidden.q_small : 1 - p < z * (1 - d) := by
  have D0 := sub_nonneg.2 B.da
  have k1 : 0 < 1 + (d - (1 - x)) := by linarith
  refine lt_of_mul_lt_mul_left (a := 1 + (d - (1 - x))) ?_ k1.le
  linarith [B.q_lt, mul_le_mul_of_nonneg_left (B.q_le P) B.d0.le, mul_nonneg (mul_nonneg D0 B.d0.le) (sub_pos.2 B.z1).le]

theorem Hidden.A1_pos : 0 < z * (r - d) - (y - h) * (1 - p) := by
  have q0 := sub_pos.2 B.p1
  linarith [B.q_small P, mul_nonneg B.z0.le (sub_nonneg.2 B.r1), mul_pos (by linarith [B.y1, B.h0] : 0 < 1 - (y - h)) q0]

/-- The lower bound for `excess`, as a polynomial in `1 - p`. -/
theorem Hidden.poly : 0 ≤ d * e * (1 - d) * (z + e) - (1 - p) * x * (2 * (d * e) + (p + z - 1) * (1 - x)) := by
  have D0 := sub_nonneg.2 B.da
  have a0 := sub_pos.2 B.x1
  have x0 := B.x0
  have d0 := B.d0
  have e0 := B.e0
  have z0 := B.z0
  have L0 := sub_pos.2 B.z1
  have q0 := sub_pos.2 B.p1
  have c1 := B.q_le P
  have mono : (1 - x) * (1 - p) ≤ d * e := mul_le_mul B.da (by linarith) q0.le d0.le
  rcases le_or_gt (z * x) e with c | c
  · -- `q` is at most `z - d * e / x`
    refine nonneg_of_mul_nonneg_right (a := x) ?_ x0
    have g0 : 0 ≤ x * (p + z - 1) - d * e := (sub_pos.2 B.q_lt).le
    have id : x * (d * e * (1 - d) * (z + e) - (1 - p) * x * (2 * (d * e) + (p + z - 1) * (1 - x))) =
        d * e * (1 + (d - (1 - x))) * (e - z * x) + (x * (p + z - 1) - d * e) * (x * (d * e + (d * e - (1 - x) * (1 - p))) + (1 - x) * (d * e)) := by ring
    rw [id]
    have de := mul_pos d0 e0
    exact add_nonneg (mul_nonneg (mul_pos de (by linarith)).le (sub_nonneg.2 c)) (mul_nonneg g0 (add_nonneg (mul_nonneg x0.le (by linarith)) (mul_pos a0 de).le))
  · obtain ⟨D, hD⟩ : ∃ D, D = d - (1 - x) := ⟨_, rfl⟩
    rw [← hD] at D0 c1
    have hd : d = 1 - x + D := by linarith
    have De : D < e := by linarith
    have w0 : 0 < z * x - D := by linarith
    have k1 : 0 ≤ d * e * (1 - d) * (z + e) - (e - D) * x * (2 * (d * e) + (z - (e - D)) * (1 - x)) := by
      refine nonneg_of_mul_nonneg_right (a := z * x - D) ?_ w0
      have id : (z * x - D) * (d * e * (1 - d) * (z + e) - (e - D) * x * (2 * (d * e) + (z - (e - D)) * (1 - x))) =
          D * ((z * x - e) * (d * (1 - d) * (z + D)) + (e - D) * ((1 - z) * x * (D * (2 * z + (1 - z) * (1 - x)) + (1 - x) * z)) + (1 + D) * (e - D) * (z * x - e) * (z * x - D)) := by
        rw [hd]; ring
      rw [id]
      have s1 := sub_pos.2 c
      have s2 := sub_pos.2 De
      have s3 := sub_pos.2 (B.d1 P)
      positivity
    have k2 : 0 ≤ x * ((e - D) - (1 - p)) * (2 * (d * e) + z * (1 - x) - (1 - x) * ((e - D) + (1 - p))) := by
      refine mul_nonneg (mul_nonneg x0.le (by linarith)) ?_
      linarith [mul_nonneg a0.le D0, mul_pos z0 a0, mul_le_mul_of_nonneg_right B.da e0.le]
    linarith

/-- The comparison that is left after the lengths are removed. -/
theorem Hidden.excess : ((x + y - 1) * (p + z - 1) - d * e) * (e * (r - d) + ((1 - x) - (1 - s)) * (1 - p)) < (d + (x + y - 1)) * e * (z * (r - d) - (y - h) * (1 - p)) := by
  have X0 := B.X0
  have Y0 := B.Y0
  have q0 := sub_pos.2 B.p1
  have de := mul_pos B.d0 B.e0
  have v0 := sub_pos.2 B.s1
  have a0 := sub_pos.2 B.x1
  have b0 := sub_pos.2 B.y1
  have R0 := sub_nonneg.2 B.r1
  have id : (d + (x + y - 1)) * e * (z * (r - d) - (y - h) * (1 - p)) - ((x + y - 1) * (p + z - 1) - d * e) * (e * (r - d) + ((1 - x) - (1 - s)) * (1 - p)) =
      (d * e * (1 - d) * (z + e) - (1 - p) * x * (2 * (d * e) + (p + z - 1) * (1 - x))) + d * e * (z + e) * (r - 1) + (1 - p) * (e * (x + y - 1) * ((1 - y) + h + (r - 1))) + (1 - p) * (d * e * (h + s - 1)) + (1 - p) * ((x + y - 1) * (p + z - 1) * (1 - s)) + (1 - p) * ((1 - y) * (2 * (d * e) + (p + z - 1) * (1 - x))) := by ring
  have c1 := B.poly P
  have c2 := mul_nonneg (mul_pos de (add_pos B.z0 B.e0)).le R0
  have c3 := mul_pos q0 (mul_pos (mul_pos B.e0 X0) (add_pos_of_pos_of_nonneg (add_pos b0 B.h0) R0))
  have c4 := mul_nonneg q0.le (mul_nonneg de.le (by linarith [B.hv] : 0 ≤ h + s - 1))
  have c5 := mul_pos q0 (mul_pos (mul_pos X0 Y0) v0)
  have c6 := mul_pos q0 (mul_pos b0 (add_pos (mul_pos two_pos de) (mul_pos Y0 a0)))
  linarith

end

/-! ## Views -/

/-- What is used about a solid that is not locally Rupert, with the squared lengths `w`, `1`, `t` of `p i`, `p j`, `p k`. The first four fields are views through two piercing points. -/
structure Lengths (d x y p e z r s h w t nji njk nki nkj Hi Hj : ℝ) : Prop where
  w0 : 0 < w
  t0 : 0 < t
  P12 : e * (d + (x + y - 1)) ≤ t * ((x + y - 1) * (p + z - 1) - d * e)
  P10 : e * (h + (r + s - 1)) ≤ w * ((p + z - 1) * (r + s - 1) - e * h)
  P20 : t * h * (e + (p + z - 1)) ≤ w * ((p + z - 1) * (r + s - 1) - e * h)
  P01 : (r - 1) * (x + y - 1) < d * (s + h) → w * d * (h + (r + s - 1)) ≤ (x + y - 1) * (r + s - 1) - d * h
  /-- The view from `p i` to `A j`. -/
  vj : 0 ≤ e + z * njk - (1 - p) * nji → 0 < w * (1 - p) * (r - p) + e * (e - s) + t * z * (z - h) → t * h * z ≤ w * r * (1 - p) + e * (1 - s)
  /-- The view from `p j` to `A k`. -/
  vk : 0 ≤ h + r * nki - (1 - s) * nkj → 0 < w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h) → w * r * d ≤ x * (1 - s) + t * h * (1 - y)
  /-- The view from `p j` to `A i`. -/
  vi : (1 - x) * s < t * y * h + w * d * (r - 1) → t * y * (y - h) ≤ w * d * (r - d) + (1 - x) * (x - s)
  /-- The view from `p j` to `p i`, and the plane of the second triangle. -/
  ci : nkj < nki → w * d < x → w * r < s → (z - h) * (d - (1 - x)) ≤ (z - y) * (r + s - 1) + (y - h) * (e + p - 1)

variable (L : Lengths d x y p e z r s h w t nji njk nki nkj Hi Hj)
include L

/-- A lower bound for the length of `p i`. -/
theorem Hidden.w_large : (1 + w) * ((1 - y) * (r + s - 1) + x * h) ≤ w * d * (r + s - 1) := by
  have Z0 := B.Z0
  refine le_of_mul_le_mul_left (a := p) ?_ B.p0
  have a1 : (1 + w) * ((1 - z) * (r + s - 1) + e * h) ≤ w * p * (r + s - 1) := by
    linarith [L.P10, mul_nonneg Z0.le (sub_nonneg.2 B.ez)]
  have a2 : p * ((1 - y) * (r + s - 1) + x * h) ≤ d * ((1 - z) * (r + s - 1) + e * h) := by
    have m := B.nkj_neg
    have m1 : h ≤ -nkj * (r + s - 1) := by
      linarith [B.N, mul_nonneg (sub_nonneg.2 B.r1) B.nki_pos.le, mul_nonneg (sub_nonneg.2 B.r1) (neg_pos.2 m).le]
    have id : d * ((1 - z) * (r + s - 1) + e * h) - p * ((1 - y) * (r + s - 1) + x * h) = (-nkj * (r + s - 1) - h) * (x * p - d * e) := by
      linear_combination (r + s - 1) * (p * B.ki - d * B.kj)
    linarith [mul_nonneg (sub_nonneg.2 m1) (sub_pos.2 B.m01).le]
  linarith [mul_le_mul_of_nonneg_left a1 B.d0.le, mul_le_mul_of_nonneg_left a2 (by linarith [L.w0] : 0 ≤ 1 + w)]

theorem Hidden.th_lt : t * h < w * (r + s - 1) := by
  refine lt_of_mul_lt_mul_right (a := e + (p + z - 1)) ?_ B.Rj.le
  linarith [L.P20, mul_pos L.w0 (mul_pos B.e0 B.h0), mul_pos L.w0 (mul_pos B.e0 B.Z0)]

/-- In the view from `p j` to `A k`, the vertex `A i` is not higher than `A k`. -/
theorem Hidden.first : w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h) ≤ 0 := by
  by_contra! c
  have v0 := sub_pos.2 B.s1
  have k := L.vk (by linarith [mul_pos (by linarith [B.r1] : 0 < r) B.nki_pos, mul_pos v0 (neg_pos.2 B.nkj_neg), B.h0]) c
  have b0 := sub_pos.2 B.y1
  have k1 := mul_lt_mul_of_pos_right (B.th_lt L) b0
  have k2 := mul_le_mul_of_nonneg_left B.hv B.x0.le
  have k3 := mul_pos (mul_pos L.w0 B.d0) v0
  have k4 := mul_pos b0 B.Z0
  have k5 := mul_pos L.w0 (mul_pos B.x0 B.h0)
  linarith [B.w_large L]

/-- In the view from `p j` to `A i`, the vertex `A k` is lower than `A i`. -/
theorem Hidden.not_second : w * d * (r - d) + (1 - x) * (x - s) < t * y * (y - h) := by
  by_contra! c
  have hy := sub_pos.2 B.h_lt_y
  have a0 := sub_pos.2 B.x1
  have v0 := sub_pos.2 B.s1
  have Q := B.first L
  have X0 := B.X0
  have dr : d < r := by
    by_contra! c'
    have h1 : h < x + y - 1 := by
      by_contra! c2
      linarith [B.dh, mul_le_mul c2 (by linarith [B.s1] : r + s - 1 ≤ d) B.Z0.le B.h0.le]
    have k0 := B.k0
    have g0 : 0 < 1 + k := by linarith
    have t1 : x * (1 - s) < t * (x + y - 1) := by
      refine lt_of_mul_lt_mul_left (a := p * (1 + k)) ?_ (mul_pos B.p0 g0).le
      have a1 : d * e < t * ((x + y - 1) * p) := by
        linarith [L.P12, mul_pos B.e0 X0, mul_pos L.t0 (mul_pos B.d0 B.e0), mul_pos L.t0 (mul_pos X0 (sub_pos.2 B.z1))]
      have a2 : (1 - s) * (1 + k) ≤ k := by linarith [B.hv, B.K]
      linarith [mul_lt_mul_of_pos_right a1 g0, B.de_ge, mul_le_mul_of_nonneg_left a2 (mul_pos B.p0 B.x0).le]
    have t2 : 1 - s < t * y := by
      refine lt_of_mul_lt_mul_left (a := x) ?_ B.x0.le
      linarith [mul_pos L.t0 (mul_pos a0 (sub_pos.2 B.y1))]
    have t3 := mul_lt_mul_of_pos_right t2 hy
    have t4 := mul_lt_mul_of_pos_left (by linarith : 1 - x < y - h) v0
    linarith [mul_nonneg (mul_pos L.w0 B.d0).le (sub_nonneg.2 c'), mul_pos a0 a0]
  have rd := sub_pos.2 dr
  have m := sub_pos.2 B.m02
  rcases le_or_gt (1 - x) (1 - s) with c' | c'
  · have id : y * (w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h)) = h * (w * d * (r - d) + (1 - x) * (x - s) - t * y * (y - h)) + w * (r - d) * (y * r - d * h) + (x - s) * ((1 - s) * y - (1 - x) * h) := by ring
    have k1 : (1 - x) * h ≤ (1 - s) * y := mul_le_mul c' B.h_lt_y.le B.h0.le v0.le
    linarith [mul_nonneg B.h0.le (sub_nonneg.2 c), mul_pos (mul_pos L.w0 rd) m, mul_nonneg (by linarith : 0 ≤ x - s) (sub_nonneg.2 k1), mul_nonpos_of_nonneg_of_nonpos B.y0.le Q]
  · have id : d * (w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h)) = r * (w * d * (r - d) + (1 - x) * (x - s) - t * y * (y - h)) + t * (y - h) * (y * r - d * h) + (s - x) * (r * (1 - x) - d * (1 - s)) := by ring
    have k1 : d * (1 - s) ≤ r * (1 - x) := mul_le_mul dr.le c'.le v0.le (by linarith [B.r1])
    linarith [mul_nonneg (by linarith [B.r1] : 0 ≤ r) (sub_nonneg.2 c), mul_pos (mul_pos L.t0 hy) m, mul_nonneg (by linarith : 0 ≤ s - x) (sub_nonneg.2 k1), mul_nonpos_of_nonneg_of_nonpos B.d0.le Q]

theorem Hidden.low : t * y * h + w * d * (r - 1) ≤ (1 - x) * s := by
  by_contra! c
  exact absurd (L.vi c) (B.not_second L).not_ge

theorem Hidden.wr_lt : w * r < s := by
  by_contra! c
  have Q := B.first L
  have R0 := sub_nonneg.2 B.r1
  have v0 := sub_pos.2 B.s1
  have r0 : 0 < r := by linarith [B.r1]
  have wd := mul_pos L.w0 B.d0
  have id : w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h) = s * (1 - y) + (1 - s) * (d - (1 - x)) + (1 - s) * (1 - s) + (r - 1) * (s - (x + y - 1)) + w * d * (r - 1) + t * h * h + r * (w * r - s) +
      ((x + y - 1) * (r + s - 1) - d * (1 - s) - w * d * r) + ((1 - x) * s - t * y * h - w * d * (r - 1)) := by ring
  have k1 : 0 ≤ (x + y - 1) * (r + s - 1) - d * (1 - s) - w * d * r := by
    linarith [L.P01 B.guard01, mul_le_mul_of_nonneg_left B.hv B.d0.le, mul_nonneg wd.le (by linarith [B.hv] : 0 ≤ h + s - 1)]
  have k2 : 0 < (1 - s) * (1 - s) + (r - 1) * (s - (x + y - 1)) + w * d * (r - 1) := by
    refine pos_of_mul_pos_right (a := r) ?_ r0.le
    have a1 : x * (r - 1) ≤ w * d * r := by
      linarith [B.R_lt, mul_pos B.s0 (add_pos (sub_pos.2 B.y1) (mul_pos B.x0 B.k0)), mul_le_mul_of_nonneg_right c B.d0.le]
    have a2 := mul_le_mul_of_nonneg_right a1 R0
    have a3 : 0 ≤ r * (r - 1) * (s - (x + y - 1) + x * (1 - s)) :=
      mul_nonneg (mul_nonneg r0.le R0) (by linarith [mul_pos B.s0 (sub_pos.2 B.x1), B.y1])
    have a4 : 0 < r * ((1 - s) * (1 - s)) - r * (r - 1) * (x * (1 - s)) + x * (r - 1) * (r - 1) := by
      have b1 : 0 < s * ((r - 1) * (r - 1)) - s * (r - 1) * (1 - s) + (1 - s) * (1 - s) := by
        have : 0 < (1 - s) * (1 - s) := mul_pos v0 v0
        have c1 := mul_nonneg B.s0.le (mul_self_nonneg ((r - 1) - (1 - s) / 2))
        have c2 := mul_pos (by linarith [B.s1] : 0 < 1 - s / 4) this
        linarith
      have b2 := mul_pos B.x0 b1
      have b3 := mul_pos (mul_pos r0 (mul_pos v0 v0)) (sub_pos.2 B.x1)
      linarith
    linarith
  linarith [mul_pos B.s0 (sub_pos.2 B.y1), mul_nonneg v0.le (sub_nonneg.2 B.da), mul_pos (mul_pos L.t0 B.h0) B.h0, mul_nonneg r0.le (sub_nonneg.2 c), B.low L]

theorem Hidden.plane : (z - h) * (d - (1 - x)) ≤ (z - y) * (r + s - 1) + (y - h) * (e + p - 1) := by
  refine L.ci B.n_lt ?_ (B.wr_lt L)
  have Z0 := B.Z0
  have k1 : w * d < x + y - 1 := by
    refine lt_of_mul_lt_mul_right (a := r + s - 1) ?_ Z0.le
    linarith [L.P01 B.guard01, mul_pos B.d0 B.h0, mul_pos (mul_pos L.w0 B.d0) B.h0]
  linarith [B.y1]

/-- **A hidden face is impossible.** -/
theorem Hidden.false : False := by
  have P := B.plane L
  have Q := B.first L
  have E := sub_pos.2 B.E0
  have q0 := sub_pos.2 B.p1
  have v0 := sub_pos.2 B.s1
  have th := mul_pos L.t0 B.h0
  have rd : 0 < r - d := by linarith [B.d1 P, B.r1]
  have k1 : 0 < e * (e - s) + t * z * (z - h) := by
    refine pos_of_mul_pos_left (b := (x + y - 1) * (p + z - 1) - d * e) ?_ E.le
    linarith [mul_lt_mul_of_pos_left B.ten B.e0, mul_le_mul_of_nonneg_right L.P12 (mul_pos B.z0 (sub_pos.2 B.h_lt_z)).le]
  have k2 := L.vj (B.guard_vj P) (by linarith [mul_pos (mul_pos L.w0 q0) (by linarith [B.r1, B.p1] : 0 < r - p)])
  obtain ⟨A, hA⟩ : ∃ A, A = z * (r - d) - (y - h) * (1 - p) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = e * (r - d) + ((1 - x) - (1 - s)) * (1 - p) := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ B.A1_pos P
  have F := B.excess P
  rw [← hA, ← hC] at F
  have k3 : t * h * A ≤ (1 - s) * C := by
    rw [hA, hC]
    linarith [mul_le_mul_of_nonneg_right k2 rd.le, mul_le_mul_of_nonneg_left Q q0.le]
  have C0 : 0 < C := pos_of_mul_pos_right (k3.trans_lt' (mul_pos th A0)) v0.le
  have k4 := mul_le_mul_of_nonneg_left k3 E.le
  have k5 := mul_le_mul_of_nonneg_right L.P12 (mul_pos B.h0 A0).le
  have k6 := mul_le_mul_of_nonneg_right B.hv (mul_pos E C0).le
  linarith [mul_lt_mul_of_pos_left F B.h0]

end

/-! ## From the solid to the numbers -/

section Solid

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

variable {q n : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {w t : ℝ}

/-- The views, for a solid that is not locally Rupert. -/
theorem lengths (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (xij : q i j < 1) (xik : q i k < 1) (xji : q j i < 1) (xjk : q j k < 1) (xkj : q k j < 1) (hw : ⟪p i, p i⟫ = w * ⟪p j, p j⟫) (ht : ⟪p k, p k⟫ = t * ⟪p j, p j⟫) :
    Lengths (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) w t (n j i) (n j k) (n k i) (n k j) (h i) (h j) := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have r12 := row_right hp S hr hN hij.symm hik hjk (.inl xij.le) xji.le
  have r10 := row_right hp S hr hN hjk hik.symm hij.symm (.inl xkj.le) xjk.le
  have r20 := row_right hp S hr hN hjk.symm hij.symm hik.symm (.inl xjk.le) xkj.le
  have r01 := fun g => row_right hp S hr hN hik hjk.symm hij (.inr g) xik.le
  rw [si, sj, ht] at r12
  rw [sj, sk, hw] at r10
  rw [sj, sk, hw, ht] at r20
  rw [si, sk, hw] at r01
  have he : ∀ a, h i * q a i + h j * q a j + h k * q a k = 1 := fun a => by
    rw [← sum_three hij hjk hik fun m => h m * q a m]; exact (hh a).2
  have fe : ∀ b, i ≠ b → q b i + n i j * q b j + n i k * q b k = 1 := fun b hb => by
    have := (S.face i b hb).2
    rwa [sum_three hij hjk hik fun m => n i m * q b m, S.one, one_mul] at this
  have x0 := S.pos i j
  have y0 := S.pos i k
  have e0 := S.pos j j
  have s0 := S.pos k j
  have h0 := S.pos k k
  refine {
    w0 := pos_of_mul_pos_left (hw ▸ real_inner_self_pos.2 (hp.ne_zero i)) Wj.le, t0 := pos_of_mul_pos_left (ht ▸ real_inner_self_pos.2 (hp.ne_zero k)) Wj.le,
    P12 := le_of_mul_le_mul_right (by linarith) Wj, P10 := le_of_mul_le_mul_right (by linarith) Wj, P20 := le_of_mul_le_mul_right (by linarith) Wj,
    P01 := fun g => le_of_mul_le_mul_right (by linarith [r01 (by linarith)]) Wj, vj := fun g up => ?_, vk := fun g up => ?_, vi := fun up => ?_, ci := fun g l1 l2 => ?_ }
  · by_contra! C
    have k := vertex_right hp S hh hr hN hjk hik.symm hij.symm xji (by rw [mul_comm (n j k)]; linarith) (by rw [hw, ht]; linarith [mul_pos (sub_pos.2 C) Wj])
    rw [hw, ht] at k
    linarith [mul_pos up Wj]
  · by_contra! C
    have k := vertex_right hp S hh hr hN hik.symm hij hjk.symm xkj (by linarith) (by rw [hw, ht]; linarith [mul_pos (sub_pos.2 C) Wj])
    rw [hw, ht] at k
    linarith [mul_pos up Wj]
  · have e1 := fe j hij
    have e2 := fe k hik
    have m := minor S hjk
    have n1 : 0 < n i k := by
      refine pos_of_mul_pos_left (b := q j k * q k j - q j j * q k k) ?_ (sub_pos.2 m).le
      have id : n i k * (q j k * q k j - q j j * q k k) = q k j * (1 - q j i) + q j j * (q k i - 1) := by linear_combination q k j * e1 - q j j * e2
      rw [id]
      exact add_pos_of_pos_of_nonneg (mul_pos s0 (sub_pos.2 xji)) (mul_nonneg e0.le (sub_nonneg.2 q1))
    have n2 : n i j < 0 := by
      refine neg_of_mul_neg_right (a := q k j) ?_ s0.le
      linarith [mul_pos h0 n1]
    have k := vertex_right hp S hh hr hN hik hjk.symm hij xij (by linarith [mul_pos n1 y0, mul_pos_of_neg_of_neg n2 (sub_neg.2 xij), S.pos i i]) (by rw [hw, ht]; linarith [mul_lt_mul_of_pos_right up Wj])
    rw [hw, ht] at k
    exact le_of_mul_le_mul_right (by linarith) Wj
  · have Ri := Shape.R_pos S i
    have H : h i ≤ h j := by
      by_contra! C
      refine close_right hp S hh hr hN hik.symm hij hjk.symm one_pos le_rfl ?_ (fun _ => ?_) (by rwa [one_mul]) ?_ (.inr ⟨xik, ?_, by rwa [one_mul]⟩)
      · linarith
      · linarith
      · rw [hw]; linarith [mul_lt_mul_of_pos_right l1 Wj]
      · rw [hw]; linarith [mul_lt_mul_of_pos_right l2 Wj]
    have K := mul_nonneg (det_pos S hh hij hjk hik).le (sub_nonneg.2 H)
    have H1 := he i
    have H2 := he j
    have H3 := he k
    have id : (q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i)) * (h j - h i) =
        (q j k - q i k) * (q k i + q k j - 1) + (q i k - q k k) * (q j j + q j i - 1) - (q j k - q k k) * (q i i - (1 - q i j)) := by
      linear_combination (-((q j j * q k k - q j k * q k j) + (q j i * q k k - q j k * q k i))) * H1 + ((q i j * q k k - q i k * q k j) + (q i i * q k k - q i k * q k i)) * H2 - ((q i j * q j k - q i k * q j j) + (q i i * q j k - q i k * q j i)) * H3
    linarith

/-- **The face `p k`, `A i`, `A j` is visible** in the direction from `p i` to `A k`. Only three of the sums are used. -/
theorem visible (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt1 : 1 ≤ q i i + q i j) (alt2 : 1 ≤ q j j + q j k) (alt3 : 1 ≤ q k k + q k j) : 0 < (q k i - 1) * n k i + q k j * n k j + q k k := by
  by_contra! N
  have xij := B i j hij (.inl hik)
  have xik := B i k hik (.inl hik)
  have xji := B j i hij.symm (.inl hjk)
  have xjk := B j k hjk (.inl hjk)
  have xkj := B k j hjk.symm (.inr hij.symm)
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨w, hw⟩ : ∃ w, ⟪p i, p i⟫ = w * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  obtain ⟨t, ht⟩ : ∃ t, ⟪p k, p k⟫ = t * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  have L := lengths hp S hh hr hN hij hjk hik q1 xij xik xji xjk xkj hw ht
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have di := S.diag i
  have dj := S.diag j
  have dk := S.diag k
  have off := S.off j k hjk
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  rw [si] at di Ri
  rw [sj] at dj Rj
  rw [sk] at dk off
  have fe : ∀ a b, a ≠ b → n a i * q b i + n a j * q b j + n a k * q b k = 1 := fun a b hab => by
    rw [← sum_three hij hjk hik fun m => n a m * q b m]; exact (S.face a b hab).2
  have oj := S.one j
  have ok := S.one k
  have B : Hidden (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) (n j i) (n j k) (n k i) (n k j) (c i) (c j) (c k) (q k k / q k j) := {
    d0 := S.pos i i, x0 := S.pos i j, y0 := S.pos i k, e0 := S.pos j j, z0 := S.pos j k, s0 := S.pos k j, h0 := S.pos k k, r1 := q1, x1 := xij, y1 := xik, p1 := xji, z1 := xjk, s1 := xkj,
    da := by linarith, ez := by linarith, hv := by linarith, X0 := by linarith [mul_lt_mul_of_pos_right (by linarith : c i < 1) Ri], Y0 := by linarith [mul_lt_mul_of_pos_right (by linarith : c j < 1) Rj],
    m01 := minor S hij, m02 := minor S hik, ji := by linarith [fe j i hij.symm, congrArg (· * q i j) oj], jk := by linarith [fe j k hjk, congrArg (· * q k j) oj],
    ki := by linarith [fe k i hik.symm, congrArg (· * q i k) ok], kj := by linarith [fe k j hjk.symm, congrArg (· * q j k) ok], nki1 := (S.face k i hik.symm).1,
    ci0 := ci, cj0 := cj, ck0 := ck, di := by linarith, dj := by linarith, dk := by linarith, sum := hs, skj := by linarith, N := N, K := (div_mul_cancel₀ _ (S.pos k j).ne').symm }
  exact B.false L

/-- The condition of `heights_inner` is always true. -/
theorem guard (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) : Guard q n h i j k := by
  have N := visible hp S hh hr hN hij hjk hik q1 B (alt i j hij) (alt j k hjk) (alt k j hjk.symm)
  rcases q1.eq_or_lt with r | r
  · have he : h i * q k i + h j * q k j + h k * q k k = 1 := by rw [← sum_three hij hjk hik fun m => h m * q k m]; exact (hh k).2
    rw [← r] at he N
    refine .inl ⟨?_, ?_⟩ <;> rw [← r]
    · linarith
    · linarith [(hh i).1]
  · exact .inr ⟨r, .inl N.le⟩

end Solid

/-! ## The statements -/

section Statements

open MinimalityExtra.LargeCoordinates

theorem _root_.MinimalityExtra.faceNextToALargeCoefficientIsVisible : FaceNextToALargeCoefficientIsVisible := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 B alt1 alt2 alt3 hN
  exact visible hp (shape_of S) hH hr hN hij hjk hik q1 B alt1 alt2 alt3

theorem _root_.MinimalityExtra.heightsForOneLargeCoefficientAtARightAngledTip : HeightsForOneLargeCoefficientAtARightAngledTip := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 B alt hN
  exact heights_inner hp (shape_of S) hH hr hN hij hjk hik q1 B alt (guard hp (shape_of S) hH hr hN hij hjk hik q1 B alt)

theorem _root_.MinimalityExtra.boundsForACoefficientOneAtARightAngledTip : BoundsForACoefficientOneAtARightAngledTip := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 B alt hN
  refine of_eq_one hp (shape_of S) hH hr hN hij hjk hik q1 B alt ?_
  have N := visible hp (shape_of S) hH hr hN hij hjk hik q1.ge B (alt i j hij) (alt j k hjk) (alt k j hjk.symm)
  rw [q1] at N
  linarith

/-! ## Examples -/

/-- The matrix `larger` satisfies all conditions of `heightsForOneLargeCoefficientAtARightAngledTip` on the coefficients. -/
theorem larger_heights {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p larger)) :
    ⟪p 0, ∑ m, larger 0 m • p m - p 1⟫ < ⟪∑ m, larger 2 m • p m, ∑ m, larger 0 m • p m - p 1⟫ ∧ ⟪∑ m, larger 0 m • p m, ∑ m, larger 0 m • p m - p 1⟫ ≤ ⟪∑ m, larger 2 m • p m, ∑ m, larger 0 m • p m - p 1⟫ := by
  refine heightsForOneLargeCoefficientAtARightAngledTip p larger _ _ _ 0 1 2 hp larger_faces larger_top hr (by decide) (by decide) (by decide) ?_ ?_ ?_ hN
  · norm_num [larger]
  · intro l m h h'; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [larger]; done) | (norm_num at h')
  · intro l m h; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [larger]

/-- A shape for which the face `p 2`, `A 0`, `A 1` is not visible in the direction from `p 0` to `A 2`. -/
noncomputable def hidden : Fin 3 → Fin 3 → ℝ := ![![5 / 8, 7 / 8, 7 / 8], ![7 / 8, 3 / 8, 5 / 8], ![9 / 8, 7 / 8, 1 / 8]]

theorem hidden_faces : HasFacesAroundTheTip hidden ![![1, -(3 / 16), 5 / 16], ![3 / 29, 1, 2 / 29], ![9 / 17, -(4 / 17), 1]] ![5 / 11, 3 / 7, 1 / 9] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [hidden, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [hidden])
  | (fin_cases i <;> norm_num [hidden, Fin.sum_univ_three])

/-- An example for `faceNextToALargeCoefficientIsVisible`: With right angles at the tip, the solid for the matrix `hidden` is locally Rupert for all lengths of the three edges. -/
theorem hidden_isLocallyRupert {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p hidden) := by
  by_contra hN
  have hH : ∀ l, (![48 / 65, 8 / 65, 32 / 65] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![48 / 65, 8 / 65, 32 / 65] : Fin 3 → ℝ) m * hidden l m = 1 := fun l => by
    fin_cases l <;> norm_num [hidden, Fin.sum_univ_three]
  have k := faceNextToALargeCoefficientIsVisible p hidden _ _ _ 0 1 2 hp hidden_faces hH hr (by decide) (by decide) (by decide) (by norm_num [hidden])
    (fun l m h h' => by fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [hidden]; done) | (norm_num at h')) (by norm_num [hidden]) (by norm_num [hidden]) (by norm_num [hidden]) hN
  norm_num [hidden] at k

/-- An instance of `Hidden`. It also satisfies the inequality for the plane of the second triangle. -/
example : Hidden (5 / 12) (7 / 12) (11 / 12) (5 / 6) (1 / 2) (3 / 4) 1 (11 / 12) (1 / 12) (6 / 127) (55 / 127) (3 / 8) (-(1 / 8)) (5 / 11) (6 / 13) (1 / 12) (1 / 11) ∧
    ((3 / 4 : ℝ) - 1 / 12) * (5 / 12 - (1 - 7 / 12)) ≤ (3 / 4 - 11 / 12) * (1 + 11 / 12 - 1) + (11 / 12 - 1 / 12) * (1 / 2 + 5 / 6 - 1) :=
  ⟨by constructor <;> norm_num, by norm_num⟩

/-- An instance of `Lengths`. -/
example : Lengths (1 / 12) (11 / 12) (11 / 12) (11 / 12) (1 / 2) (5 / 6) 1 (1 / 2) (1 / 2) 4 (79 / 100) (10 / 21) (1 / 21) (16 / 115) (9 / 115) (10 / 21) (13 / 14) := by
  constructor <;> norm_num

end Statements

end MinimalityExtra.OneLargeCoefficient
