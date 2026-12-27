module

public import Mathlib

/-!
# The numbers of a right-angled tip

The solid is a `RightTip` with one product `b i j ≤ 0`, for the order `i`, `j`, `k` of the edges at the tip. No geometry is left here.

- `Hyp`: inequalities between the coordinates of the three lower vertices and the lengths of the edges at the tip.
- `Mid`, `exists_mid`: the numbers `α = (p - d) / (r - d)` and `F = (r X - d J) / (d + X)`, with `X = x + y - 1` and `J = s + h - 1`, and the bounds for them.
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

/-- The rows `(d, x, y)`, `(p, e, z)`, `(r, s, h)` are the coordinates of the three lower vertices, and `w`, `1`, `t` are the squared lengths of the edges at the tip. The fields `P12`, `P21`, `P10` are views through two piercing points. `S1` and `S2` say that the view from `x j` to `x (3 + i)` has a positive first product and a second product that is not positive. -/
structure Hyp (d x y p e z r s h w t : ℝ) : Prop where
  d_pos : 0 < d
  dp : d < p
  pr : p < r
  /-- The case `r = 1` is allowed. -/
  r_lt : r ≤ 1
  x_pos : 0 < x
  x_lt : x < 1
  y_lt : y < 1
  z_lt : z < 1
  s_pos : 0 < s
  s_lt : s < 1
  h_pos : 0 < h
  hy : h < y
  w_pos : 0 < w
  t_pos : 0 < t
  da : 1 - x ≤ d
  db : 1 - y ≤ d
  hu : 1 - r ≤ h
  hv : 1 - s ≤ h
  eL : 1 - z ≤ e
  J_lt : h - (1 - s) < y - (1 - x)
  Y_pos : 0 < p - (1 - z)
  Z_pos : 0 < r - (1 - s)
  D_pos : 0 < r * y - d * h
  /-- `ε > 0`, times `r - d`. -/
  eps : (r - p) * (y - (1 - x)) + (p - d) * (h - (1 - s)) < (r - d) * (e - (1 - z))
  sx : s < x
  P12 : e * (d + (y - (1 - x))) ≤ t * ((y - (1 - x)) * (p - (1 - z)) - d * e)
  /-- `t h ≤ F - v`, times `d + X`. -/
  P21 : (t * h + (1 - s)) * (d + (y - (1 - x))) ≤ r * (y - (1 - x)) - d * (h - (1 - s))
  P10 : e * (h + (r - (1 - s))) ≤ w * ((p - (1 - z)) * (r - (1 - s)) - e * h)
  S1 : (1 - x) * s + w * d * (1 - r) < t * y * h
  S2 : t * y * (y - h) - (1 - x) * ((1 - s) - (1 - x)) ≤ w * d * (r - d)

/-- The numbers `α` and `F`, and the bounds for them. -/
structure Mid (d x y p e z r s h t α F : ℝ) : Prop where
  α0 : 0 < α
  α1 : α < 1
  hp : p = d + α * (r - d)
  F1 : F * (d + (x + y - 1)) = r * (x + y - 1) - d * (s + h - 1)
  seven : (1 - z) + (1 - α) * (x + y - 1) + α * (s + h - 1) < e
  /-- The first length bound. -/
  n1 : e + t * (1 - z) < t * (α * F)
  /-- The second length bound. -/
  two : t * h ≤ F - (1 - s)
  n2 : 1 - z < α * (F - h)
  hF : h < F
  Fy : F < y

variable {d x y p e z r s h w t : ℝ}

/-- The numbers `α` and `F` exist. Why: these are two of the length bounds, with the inequality `eps` for the order of the heights. -/
theorem exists_mid (d0 : 0 < d) (dp : d < p) (pr : p < r) (r1 : r ≤ 1) (x1 : x < 1) (z1 : z < 1) (e0 : 0 < e) (h0 : 0 < h) (hv : 1 - s ≤ h) (X0 : 0 < x + y - 1) (db : 1 - y ≤ d) (t0 : 0 < t)
    (eps : (r - p) * (y - (1 - x)) + (p - d) * (h - (1 - s)) < (r - d) * (e - (1 - z))) (P12 : e * (d + (y - (1 - x))) ≤ t * ((y - (1 - x)) * (p - (1 - z)) - d * e))
    (P21 : (t * h + (1 - s)) * (d + (y - (1 - x))) ≤ r * (y - (1 - x)) - d * (h - (1 - s))) : ∃ α F, Mid d x y p e z r s h t α F := by
  have dr := sub_pos.2 (dp.trans pr)
  have J0 : 0 ≤ s + h - 1 := by linarith [hv]
  have L0 := sub_pos.2 z1
  have a0 := sub_pos.2 x1
  have A0 : 0 < d + (x + y - 1) := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = (p - d) / (r - d) := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ div_pos (sub_pos.2 dp) dr
  have α1 : α < 1 := by rw [hα, div_lt_one dr]; linarith [pr]
  have hp : p = d + α * (r - d) := by rw [hα]; field_simp; ring
  obtain ⟨F, hF⟩ : ∃ F, F = (r * (x + y - 1) - d * (s + h - 1)) / (d + (x + y - 1)) := ⟨_, rfl⟩
  have F1 : F * (d + (x + y - 1)) = r * (x + y - 1) - d * (s + h - 1) := by rw [hF]; field_simp
  have seven : (1 - z) + (1 - α) * (x + y - 1) + α * (s + h - 1) < e := by
    have : (r - d) * ((1 - z) + (1 - α) * (x + y - 1) + α * (s + h - 1)) < (r - d) * e := by
      have e1 : r - p = (r - d) * (1 - α) := by rw [hp]; ring
      have e2 : p - d = (r - d) * α := by rw [hp]; ring
      rw [e1, e2] at eps
      linarith
    exact lt_of_mul_lt_mul_left this dr.le
  have n1 : e + t * (1 - z) < t * (α * F) := by
    refine lt_of_mul_lt_mul_right (a := d + (x + y - 1)) ?_ A0.le
    have e1 : t * (α * F) * (d + (x + y - 1)) = t * (α * (r * (x + y - 1) - d * (s + h - 1))) := by rw [← F1]; ring
    have e2 := mul_lt_mul_of_pos_left seven (mul_pos t0 d0)
    have e4 : t * (p * (x + y - 1)) = t * ((d + α * (r - d)) * (x + y - 1)) := by rw [← hp]
    rw [e1]; linarith [P12]
  have two : t * h ≤ F - (1 - s) := by
    refine le_of_mul_le_mul_right (a := d + (x + y - 1)) ?_ A0
    linarith [P21]
  have L1 : 0 < α * F - (1 - z) := pos_of_mul_pos_right (by linarith : 0 < t * (α * F - (1 - z))) t0.le
  have FJ : 0 < F + (s + h - 1) := by linarith [mul_pos t0 h0]
  have n2 : 1 - z < α * (F - h) := by
    refine lt_of_mul_lt_mul_right (a := F + (s + h - 1)) ?_ FJ.le
    have i1 := mul_le_mul_of_nonneg_right two L1.le
    have i2 := mul_lt_mul_of_pos_left (by linarith [mul_pos (sub_pos.2 α1) X0] : (1 - z) + α * (s + h - 1) < t * (α * F - (1 - z))) h0
    linarith
  have hF' : h < F := sub_pos.1 (pos_of_mul_pos_right (L0.trans n2) α0.le)
  have Fy : F < y := by
    refine lt_of_mul_lt_mul_right (a := d + (x + y - 1)) ?_ A0.le
    have i1 := mul_le_mul_of_nonneg_right r1 X0.le
    have i2 := mul_nonneg (by linarith [db] : 0 ≤ d - (1 - y)) X0.le
    linarith [mul_nonneg d0.le J0, mul_pos d0 a0]
  exact ⟨α, F, α0, α1, hp, F1, seven, n1, two, n2, hF', Fy⟩

theorem Hyp.mid (H : Hyp d x y p e z r s h w t) : ∃ α F, Mid d x y p e z r s h t α F :=
  exists_mid H.d_pos H.dp H.pr H.r_lt H.x_lt H.z_lt ((sub_pos.2 H.z_lt).trans_le H.eL) H.h_pos H.hv (by linarith [H.J_lt, H.hv]) H.db H.t_pos H.eps H.P12 H.P21

/-- An instance of `Hyp`. -/
example : Hyp (13 / 100) (89 / 100) (89 / 100) (47 / 50) (23 / 50) (49 / 50) (49 / 50) (4 / 5) (1 / 5) (1393 / 100) (243 / 100) := by constructor <;> norm_num

end MinimalityExtra.NonpositiveProduct.Numbers
