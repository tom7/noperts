module

public import MinimalityExtra.LargeEntry
public import MinimalityExtra.ViewFromVertex
public import MinimalityExtra.CloseView

/-!
# Right angles at the tip, and exactly one coefficient that is not smaller than one

The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`. The large coefficient is `q k i`. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k`.

- `Facts`: what is used about these numbers, for a solid that is not locally Rupert. `Low`: the letters after division, if `A k` is not higher than `p i` in the view from `p j` to `A i`.
- `Low.row`, ..., `Low.false`: the case `Low` is impossible, one step in each lemma. `Facts.up`: the conclusion.
- `d_lt_one`, `h_lt_y`: two inequalities if the large coefficient is equal to one.
- `pentagon`: the view with five corners, for all orders and any angles. `vertex`, `close`: views from a vertex and close to an edge, in the coefficients `q`. `det_pos`: the determinant of `q` is positive.
- `vertex_right`, `close_right`, `row_right`, `pentagon_right`: the same views for right angles, as inequalities for the squared lengths.
- `facts`: from the solid to the numbers. `heights`, `of_eq_one`: the results.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.OneLargeCoefficient

/-! ## Numbers -/

/-- What is used about a solid that is not locally Rupert. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k` (up to a factor). The numbers `nij`, ... are the products of the normal of the face `p i`, `A j`, `A k` with `p j`, and so on, and `Hi`, `Hj`, `Hk` are the products of the normal of `A i`, `A j`, `A k` with the three edges. -/
structure Facts (d x y p e z r s h w t nij nik nji njk nki nkj Hi Hj Hk : ℝ) : Prop where
  d0 : 0 < d
  x0 : 0 < x
  y0 : 0 < y
  e0 : 0 < e
  z0 : 0 < z
  s0 : 0 < s
  h0 : 0 < h
  w0 : 0 < w
  t0 : 0 < t
  r1 : 1 ≤ r
  x1 : x < 1
  y1 : y < 1
  p1 : p < 1
  z1 : z < 1
  s1 : s < 1
  /-- The sums of the diagonal and one more coefficient. -/
  da : 1 - x ≤ d
  db : 1 - y ≤ d
  ep : 1 - p ≤ e
  hv : 1 - s ≤ h
  /-- The piercing numbers. -/
  XY : d * e < (x + y - 1) * (p + z - 1)
  X0 : 0 < x + y - 1
  /-- The faces. -/
  m01 : d * e < x * p
  m02 : d * h < y * r
  m12 : e * h < z * s
  ij : p + e * nij + z * nik = 1
  ik : r + s * nij + h * nik = 1
  ji : d * nji + x + y * njk = 1
  jk : r * nji + s + h * njk = 1
  ki : d * nki + x * nkj + y = 1
  kj : p * nki + e * nkj + z = 1
  nik1 : nik < 1
  nji1 : nji < 1
  nkj1 : nkj < 1
  H1 : d * Hi + x * Hj + y * Hk = 1
  H2 : p * Hi + e * Hj + z * Hk = 1
  H3 : r * Hi + s * Hj + h * Hk = 1
  det : 0 < d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)
  /-- Three views through two piercing points. -/
  P12 : e * (d + (x + y - 1)) ≤ t * ((x + y - 1) * (p + z - 1) - d * e)
  P10 : e * (h + (r + s - 1)) ≤ w * ((p + z - 1) * (r + s - 1) - e * h)
  P01 : (r - 1) * (x + y - 1) < d * (s + h) → w * d * (h + (r + s - 1)) ≤ (x + y - 1) * (r + s - 1) - d * h
  /-- A view with five or four corners: `A k` is not higher than `A j`. -/
  pent : t * h < s → s * (s - e) ≤ t * h * (z - h)
  /-- The view from `p i` to `A j`. -/
  vj : 0 ≤ e + z * njk - (1 - p) * nji → 0 < w * (1 - p) * (r - p) + e * (e - s) + t * z * (z - h) → t * h * z ≤ w * r * (1 - p) + e * (1 - s)
  /-- The view from `p j` to `A k`. -/
  vk : 0 ≤ h + r * nki - (1 - s) * nkj → 0 < w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h) → w * r * d ≤ x * (1 - s) + t * h * (1 - y)
  /-- The view from `u • p i` to `p k`. -/
  ck : ∀ u, 0 < u → u * nji < njk → t * h < u * (w * r) → nik ≤ u
  /-- The view from `p i` to `p j`. -/
  cj : nki < nkj → e < w * p → s < w * r → Hj ≤ Hi

/-- The letters that are used in the proof, after division by `y` and by `s`: `1 - x = A * y`, `1 - y = B * y`, `d = D * y`, `t * h = G * s`. The last field says that `A k` is not higher than `p i` in the view from `p j` to `A i`. -/
structure Low (d x y s w t r h A B D G : ℝ) : Prop where
  a : 1 - x = A * y
  b : 1 - y = B * y
  d : d = D * y
  g : t * h = G * s
  A0 : 0 < A
  A1 : A < 1
  B0 : 0 < B
  G0 : 0 < G
  AD : A ≤ D
  BD : B ≤ D
  low : G * s + w * D * (r - 1) ≤ A * s
  GA : G ≤ A

variable {d x y p e z r s h w t nij nik nji njk nki nkj Hi Hj Hk A B D G : ℝ}

theorem Facts.exists_low (F : Facts d x y p e z r s h w t nij nik nji njk nki nkj Hi Hj Hk) (hU : t * y * h + w * d * (r - 1) ≤ (1 - x) * s) : ∃ A B D G, Low d x y s w t r h A B D G := by
  have y0 := F.y0
  have s0 := F.s0
  have a : 1 - x = (1 - x) / y * y := by field_simp
  have b : 1 - y = (1 - y) / y * y := by field_simp
  have e : d = d / y * y := by field_simp
  have g : t * h = t * h / s * s := by field_simp
  have low : t * h / s * s + w * (d / y) * (r - 1) ≤ (1 - x) / y * s := by
    refine le_of_mul_le_mul_right (a := y) ?_ y0
    have e1 : (t * h / s * s + w * (d / y) * (r - 1)) * y = t * y * h + w * d * (r - 1) := by rw [← g]; field_simp
    have e2 : (1 - x) / y * s * y = (1 - x) * s := by field_simp
    rw [e1, e2]; exact hU
  have D0 : 0 < d / y := div_pos F.d0 y0
  refine ⟨_, _, _, _, a, b, e, g, div_pos (sub_pos.2 F.x1) y0, ?_, div_pos (sub_pos.2 F.y1) y0, div_pos (mul_pos F.t0 F.h0) s0, ?_, ?_, low, ?_⟩
  · rw [div_lt_one y0]; linarith [F.X0]
  · exact div_le_div_of_nonneg_right F.da y0.le
  · exact div_le_div_of_nonneg_right F.db y0.le
  · refine le_of_mul_le_mul_right (a := s) ?_ s0
    linarith [mul_nonneg (mul_pos F.w0 D0).le (sub_nonneg.2 F.r1)]

section
variable (F : Facts d x y p e z r s h w t nij nik nji njk nki nkj Hi Hj Hk) (L : Low d x y s w t r h A B D G)
include F L

/-- The view with five or four corners applies. -/
theorem Low.e_ge : s - G * (z - h) ≤ e := by
  have k := F.pent (by rw [L.g]; linarith [mul_lt_mul_of_pos_right (L.GA.trans_lt L.A1) F.s0])
  rw [L.g] at k
  linarith [le_of_mul_le_mul_left (by linarith : s * (s - e) ≤ s * (G * (z - h))) F.s0]

theorem Low.hz : h < z := by
  by_contra! c
  have k := mul_nonpos_of_nonneg_of_nonpos L.G0.le (sub_nonpos.2 c)
  linarith [F.m12, mul_le_mul c (by linarith [L.e_ge F] : s ≤ e) F.s0.le F.h0.le]

theorem Low.e_ge' : s * (1 - G) + G * (1 - z) ≤ e := by
  linarith [L.e_ge F, mul_le_mul_of_nonneg_left F.hv L.G0.le]

theorem Low.e_ge'' : s * (1 - A) + A * (1 - z) ≤ e := by
  linarith [L.e_ge F, mul_le_mul_of_nonneg_left F.hv L.A0.le, mul_le_mul_of_nonneg_right L.GA (sub_pos.2 (L.hz F)).le]

theorem Low.small : h * (D + (1 - A)) < G * (z - s * D) := by
  have y0 := F.y0
  have k1 : h * e * (D + (1 - A)) ≤ G * s * ((1 - A) * (p + z - 1) - D * e) := by
    refine le_of_mul_le_mul_right (a := y) ?_ y0
    have k := mul_le_mul_of_nonneg_left F.P12 F.h0.le
    have ex : x + y - 1 = (1 - A) * y := by linarith [L.a]
    rw [ex, L.d] at k
    have e1 : h * (t * ((1 - A) * y * (p + z - 1) - D * y * e)) = G * s * ((1 - A) * (p + z - 1) - D * e) * y := by rw [← L.g]; ring
    rw [e1] at k
    linarith
  have c0 := sub_pos.2 L.A1
  have k2 : s * (1 - A) < e := by linarith [L.e_ge'' F, mul_pos L.A0 (sub_pos.2 F.z1)]
  have Y0 : 0 < p + z - 1 := pos_of_mul_pos_right (F.XY.trans' (mul_pos F.d0 F.e0)) F.X0.le
  have k3 : s * (1 - A) * (p + z - 1) < e * z := (mul_lt_mul_of_pos_right k2 Y0).trans (mul_lt_mul_of_pos_left (by linarith [F.p1]) F.e0)
  have k4 := mul_lt_mul_of_pos_left k3 L.G0
  refine lt_of_mul_lt_mul_left (a := e) ?_ F.e0.le
  linarith

theorem Low.h_lt : h < G * z := by
  have k1 := mul_le_mul_of_nonneg_left (by linarith [L.AD] : 1 ≤ D + (1 - A)) F.h0.le
  have k2 := mul_pos L.G0 (mul_pos F.s0 (L.A0.trans_le L.AD))
  linarith [L.small F]

theorem Low.v_lt' : 1 < s * (1 + G) := by
  have k1 := mul_le_mul_of_nonneg_left (by linarith [L.AD] : 1 ≤ D + (1 - A)) F.h0.le
  have k2 := mul_le_mul_of_nonneg_left (L.GA.trans L.AD) (mul_pos L.G0 F.s0).le
  have k3 := mul_lt_mul_of_pos_left F.z1 L.G0
  have k4 : 1 - s < G * (1 - s * G) := by linarith [L.small F, F.hv]
  refine lt_of_mul_lt_mul_left (a := 1 - G) ?_ (by linarith [L.GA, L.A1])
  linarith

theorem Low.n_eq : D * nji + njk = A := by
  refine mul_right_cancel₀ F.y0.ne' ?_
  linear_combination F.ji - nji * L.d + L.a

theorem Low.n_lt : nji < njk := by
  have k := L.small F
  have D0 : 0 < D := L.A0.trans_le L.AD
  have e1 := L.n_eq F
  have k0 : 0 < r - D * h := by
    refine pos_of_mul_pos_left (b := y) ?_ F.y0.le
    have := F.m02
    rw [L.d] at this
    linarith
  have k1 : 0 < z - s * D := pos_of_mul_pos_right (k.trans' (mul_pos F.h0 (by linarith [L.A1]))) L.G0.le
  have k2 := mul_le_mul_of_nonneg_right L.GA k1.le
  have k3 := mul_le_mul_of_nonneg_right F.hv (by linarith [L.A1] : 0 ≤ D + (1 - A))
  have k4 := mul_lt_mul_of_pos_left F.z1 L.A0
  have k5 := mul_le_mul_of_nonneg_left F.hv L.A0.le
  have k6 := mul_le_mul_of_nonneg_left F.r1 L.A0.le
  have k7 := mul_pos L.A0 (mul_pos F.s0 D0)
  have k8 : (1 - s) * (1 + D) < A * (r + h) := by linarith
  have e2 : nji * (r - D * h) = 1 - s - A * h := by linear_combination F.jk - h * e1
  have k9 : (nji * (1 + D)) * (r - D * h) < A * (r - D * h) := by
    have : (nji * (1 + D)) * (r - D * h) = (1 - s - A * h) * (1 + D) := by linear_combination (1 + D) * e2
    rw [this]; linarith
  linarith [lt_of_mul_lt_mul_right k9 k0.le]

theorem Low.n_pos : 0 < njk := by
  have e1 := L.n_eq F
  rcases le_or_gt nji 0 with c | c
  · linarith [mul_nonneg (L.A0.trans_le L.AD).le (neg_nonneg.2 c), L.A0]
  · exact c.trans (L.n_lt F)

/-- The view from `p i` to `A j`. -/
theorem Low.first : t * h * z ≤ w * r * (1 - p) + e * (1 - s) := by
  have p1 := sub_pos.2 F.p1
  have hz := sub_pos.2 (L.hz F)
  refine F.vj ?_ ?_
  · have k1 := mul_pos F.z0 (L.n_pos F)
    have k2 := mul_lt_mul_of_pos_left F.nji1 p1
    linarith [F.ep]
  · have k1 : 0 < w * (1 - p) * (r - p) := mul_pos (mul_pos F.w0 p1) (by linarith [F.r1])
    have k2 : e * (s - e) ≤ t * z * (z - h) := by
      refine le_of_mul_le_mul_left (a := s) ?_ F.s0
      have a1 := mul_le_mul_of_nonneg_left (by linarith [L.e_ge F] : s - e ≤ G * (z - h)) (mul_pos F.e0 F.s0).le
      have a2 := mul_le_mul_of_nonneg_left F.m12.le (mul_pos F.t0 hz).le
      have a3 : e * s * (G * (z - h)) = t * (z - h) * (e * h) := by linear_combination (-(e * (z - h))) * L.g
      rw [a3] at a1
      linarith
    linarith

theorem Low.sum_ge : s ≤ e + t * h := by
  have k := mul_le_mul_of_nonneg_left (by linarith [F.z1, F.hv] : z - h ≤ s) L.G0.le
  linarith [L.e_ge F, L.g]

theorem Low.w_large : s < w * r * z := by
  have Z0 : 0 < r + s - 1 := by linarith [F.r1, F.s0]
  have r0 : 0 < r := by linarith [F.r1]
  have eh := mul_pos F.e0 F.h0
  have a1 := mul_le_mul_of_nonneg_left (by linarith [L.e_ge F] : s - e ≤ G * (z - h)) F.s0.le
  have a2 := mul_le_mul_of_nonneg_left (L.first F) Z0.le
  have a3 := mul_le_mul_of_nonneg_left F.P10 r0.le
  have a5 := mul_pos (mul_pos F.w0 r0) eh
  have a6 := mul_nonneg eh.le (by linarith [F.s1] : 0 ≤ r - (r + s - 1))
  have a7 := mul_le_mul_of_nonneg_left (L.sum_ge F) F.h0.le
  have a8 := mul_nonneg F.s0.le (by linarith [F.hv] : 0 ≤ h + s - 1)
  have a9 := mul_nonneg (sub_nonneg.2 F.r1) F.e0.le
  have b1 : t * h * (z - h) = s * (G * (z - h)) := by rw [L.g]; ring
  have b2 : s ≤ (r + s - 1) * e + t * h * z + e * h := by linarith
  have b3 := mul_le_mul_of_nonneg_left b2 Z0.le
  refine lt_of_mul_lt_mul_left (a := r + s - 1) ?_ Z0.le
  linarith

theorem Low.wr : s < w * r := by
  have := mul_lt_mul_of_pos_left F.z1 (mul_pos F.w0 (by linarith [F.r1] : 0 < r))
  linarith [L.w_large F]

omit L in
theorem Facts.nik_pos : 0 < nik := by
  have k : nik * (s * z - e * h) = s * (1 - p) + e * (r - 1) := by linear_combination s * F.ij - e * F.ik
  refine pos_of_mul_pos_left (b := s * z - e * h) ?_ (by linarith [F.m12])
  rw [k]
  exact add_pos_of_pos_of_nonneg (mul_pos F.s0 (sub_pos.2 F.p1)) (mul_nonneg F.e0.le (sub_nonneg.2 F.r1))

omit L in
theorem Facts.nij_neg : nij < 0 := by
  have k := mul_pos F.h0 F.nik_pos
  refine neg_of_mul_neg_right (a := s) ?_ F.s0.le
  linarith [F.ik, F.r1]

/-- The view close to the edge from `p i` to `p k`. -/
theorem Low.nik_le : nik * (w * r) ≤ G * s := by
  have wr0 : 0 < w * r := F.s0.trans (L.wr F)
  by_contra! c
  rw [← L.g, ← div_lt_iff₀ wr0] at c
  obtain ⟨u, u1, u2⟩ := exists_between c
  have u0 : 0 < u := (div_pos (mul_pos F.t0 F.h0) wr0).trans u1
  refine absurd (F.ck u u0 ?_ ((div_lt_iff₀ wr0).1 u1)) (not_le.2 u2)
  have uu := u2.trans F.nik1
  rcases le_or_gt nji 0 with n | n
  · linarith [mul_nonneg u0.le (neg_nonneg.2 n), L.n_pos F]
  · linarith [mul_lt_mul_of_pos_right uu n, L.n_lt F]

theorem Low.p_near : 1 - p < G * z := by
  have n0 := F.nik_pos
  have k1 : nik < G * z := by
    refine lt_of_mul_lt_mul_right (a := s) ?_ F.s0.le
    linarith [mul_lt_mul_of_pos_left (L.w_large F) n0, mul_le_mul_of_nonneg_right (L.nik_le F) F.z0.le]
  have k2 := mul_pos F.e0 (neg_pos.2 F.nij_neg)
  linarith [F.ij, mul_lt_mul_of_pos_left F.z1 n0]

/-- The two cases of the row `P01`. -/
theorem Low.cases : (w * D * (h + (r + s - 1)) + D * h ≤ (1 - A) * (r + s - 1) ∧ D < (1 - A) * (r + s - 1)) ∨ D * (s + h) ≤ (r - 1) * (1 - A) := by
  have ex : x + y - 1 = (1 - A) * y := by linarith [L.a]
  have D0 : 0 < D := L.A0.trans_le L.AD
  rcases le_or_gt (D * (s + h)) ((r - 1) * (1 - A)) with c | c
  · exact .inr c
  · left
    have k := F.P01 (by rw [ex, L.d]; linarith [mul_lt_mul_of_pos_right c F.y0])
    rw [ex, L.d] at k
    have k1 : w * D * (h + (r + s - 1)) + D * h ≤ (1 - A) * (r + s - 1) := le_of_mul_le_mul_right (by linarith) F.y0
    refine ⟨k1, ?_⟩
    have k2 := mul_le_mul_of_nonneg_left (by linarith [F.hv] : r ≤ h + (r + s - 1)) (mul_pos F.w0 D0).le
    have k3 := mul_lt_mul_of_pos_left (L.wr F) D0
    have k4 := mul_le_mul_of_nonneg_left (by linarith [F.hv] : 1 ≤ s + h) D0.le
    linarith

theorem Low.D_le (c : D * (s + h) ≤ (r - 1) * (1 - A)) : D ≤ (r - 1) * (1 - A) := by
  linarith [mul_le_mul_of_nonneg_left (by linarith [F.hv] : 1 ≤ s + h) (L.A0.trans_le L.AD).le]

theorem Low.D_lt : D < (1 - A) * r := by
  have c0 := sub_pos.2 L.A1
  rcases L.cases F with ⟨-, c⟩ | c
  · linarith [mul_lt_mul_of_pos_left F.s1 c0]
  · linarith [L.D_le F c]

/-- A bound for `D * (r - 1)`. -/
theorem Low.R_le : D * (r - 1) ≤ r * (A - G) := by
  have D0 : 0 < D := L.A0.trans_le L.AD
  have k1 := mul_le_mul_of_nonneg_left (L.wr F).le (mul_nonneg D0.le (sub_nonneg.2 F.r1))
  have k2 := mul_le_mul_of_nonneg_left L.low (by linarith [F.r1] : 0 ≤ r)
  exact le_of_mul_le_mul_right (by linarith) F.s0

theorem Low.G_half : G < 1 / 2 := by
  have r0 : 0 < r := by linarith [F.r1]
  have k1 := mul_le_mul_of_nonneg_left L.AD r0.le
  have k2 : G < 1 - A := lt_of_mul_lt_mul_left (by linarith [L.R_le F, L.D_lt F] : r * G < r * (1 - A)) r0.le
  linarith [L.GA]

theorem Low.s_large : 2 / 3 < s := by
  linarith [L.v_lt' F, mul_lt_mul_of_pos_left (L.G_half F) F.s0]

/-- The second product in the view from `p j` to `A k`. -/
theorem Low.second : 0 < w * r * (r - d) - (1 - s) * (s - x) - t * h * (y - h) := by
  have D0 : 0 < D := L.A0.trans_le L.AD
  have c0 := sub_pos.2 L.A1
  have v0 := sub_pos.2 F.s1
  have r0 : 0 < r := by linarith [F.r1]
  have gs := mul_pos L.G0 F.s0
  have vs : 1 - s < s * G := by linarith [L.v_lt' F]
  suffices k : y * (A * (1 - s) + s * G) < w * r * (r - d) by
    have a1 := mul_pos v0 v0
    have a2 := mul_pos gs F.h0
    rw [L.g]
    have e1 : s - x = A * y - (1 - s) := by linarith [L.a]
    rw [e1]; linarith
  rcases L.cases F with ⟨c, -⟩ | c
  · have b1 : w * D * r ≤ (1 - A) * (r + s - 1) - D * (1 - s) := by
      linarith [mul_le_mul_of_nonneg_left (by linarith [F.hv] : r ≤ h + (r + s - 1)) (mul_pos F.w0 D0).le, mul_le_mul_of_nonneg_left F.hv D0.le]
    have b2 := mul_le_mul_of_nonneg_right b1 F.y0.le
    have b3 := mul_lt_mul_of_pos_right (L.wr F) r0
    have b4 : (1 - A) * y ≤ s := by
      have : (1 - A) * y ≤ 1 - A := mul_le_of_le_one_right c0.le F.y1.le
      linarith [mul_lt_mul_of_pos_right F.s1 L.G0, L.GA]
    have b5 := mul_nonneg (sub_nonneg.2 F.r1) (sub_nonneg.2 b4)
    have b6 := mul_pos F.s0 (sub_pos.2 F.y1)
    have b7 := mul_le_mul_of_nonneg_right L.AD (mul_pos F.y0 v0).le
    have b8 := mul_le_mul_of_nonneg_left L.GA (mul_pos F.y0 F.s0).le
    rw [L.d]; linarith
  · have b1 := L.D_le F c
    have b2 : D * y ≤ D := mul_le_of_le_one_right D0.le F.y1.le
    have b3 : 1 ≤ r - D * y := by linarith [mul_nonneg (sub_nonneg.2 F.r1) L.A0.le]
    have b4 := mul_le_mul_of_nonneg_left b3 (F.s0.trans (L.wr F)).le
    have b5 : r * G ≤ A := by linarith [L.R_le F, mul_le_mul_of_nonneg_right L.AD (sub_nonneg.2 F.r1)]
    have b6 : 1 ≤ r * (1 - A) := by linarith [L.AD]
    have b7 : G ≤ A * (1 - A) := by linarith [mul_le_mul_of_nonneg_left b6 L.G0.le, mul_le_mul_of_nonneg_right b5 c0.le]
    have b8 : A * (1 - s) + s * G < s := by
      have a1 := mul_lt_mul_of_pos_left vs L.A0
      have a2 := mul_le_mul_of_nonneg_left b7 (mul_pos F.s0 (by linarith [L.A0] : 0 < 1 + A)).le
      have a3 : A * (1 - A) * (1 + A) ≤ 1 := by
        have : (1 - A) * (1 + A) ≤ 1 := by linarith [mul_pos L.A0 L.A0]
        linarith [mul_le_mul_of_nonneg_left this L.A0.le, L.A1]
      linarith [mul_le_mul_of_nonneg_left a3 F.s0.le]
    have b9 : y * (A * (1 - s) + s * G) ≤ A * (1 - s) + s * G := mul_le_of_le_one_left (add_pos (mul_pos L.A0 v0) (mul_pos F.s0 L.G0)).le F.y1.le
    rw [L.d]; linarith [L.wr F]

omit F L in
/-- Numbers for `Low.nki_neg`. -/
theorem no_step {σ : ℝ} (hσ : σ * z = s) (z0 : 0 < z) (s0 : 0 < s) (z1 : z < 1) (s2 : 2 / 3 < s) (G2 : G < 1 / 2) (BD : B ≤ D) (GD : G ≤ D) (vs : 1 - s < s * G)
    (h1 : s + z * s * (D - B) < z * z) (h2 : B * s ≤ (1 - z) * (1 + B)) : False := by
  have σs : s < σ := by
    have : 0 < σ := pos_of_mul_pos_left (hσ ▸ s0) z0.le
    linarith [mul_lt_mul_of_pos_left z1 this]
  have k1 : σ + s * (D - B) < z := by
    refine lt_of_mul_lt_mul_right (a := z) ?_ z0.le
    linarith
  have k2 : (1 + σ) * (1 - z) + s * (D - B) < 1 - s := by linarith
  have db := mul_nonneg s0.le (sub_nonneg.2 BD)
  have L0 := sub_pos.2 z1
  rcases le_or_gt B σ with c | c
  · linarith [mul_le_mul_of_nonneg_right c L0.le, mul_le_mul_of_nonneg_left GD s0.le]
  · have k3 : s * σ ≤ (1 + σ) * (1 - z) := by
      refine le_of_mul_le_mul_right (a := 1 + B) ?_ (by linarith)
      linarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + σ), mul_lt_mul_of_pos_left c s0]
    linarith [mul_lt_mul_of_pos_left σs s0, mul_lt_mul_of_pos_left (by linarith : G < s) s0]

theorem Low.nki_neg : nki < 0 := by
  by_contra! c
  have D0 : 0 < D := L.A0.trans_le L.AD
  have c0 := sub_pos.2 L.A1
  have v0 := sub_pos.2 F.s1
  have r0 : 0 < r := by linarith [F.r1]
  have ex : x = ((1 - A) + B) * y := by linarith [L.a, L.b]
  have k := F.vk (by linarith [mul_nonneg r0.le c, mul_lt_mul_of_pos_left F.nkj1 v0, F.hv]) (L.second F)
  rw [L.g, L.d, L.b, ex] at k
  have k1 : w * r * D ≤ ((1 - A) + B) * (1 - s) + G * s * B := le_of_mul_le_mul_right (by linarith) F.y0
  have k2 := mul_le_mul_of_nonneg_left F.hv (by linarith [L.B0] : 0 ≤ (1 - A) + B)
  have k3 := mul_le_mul_of_nonneg_left L.BD F.h0.le
  have k4 : w * r * D < G * (z - s * (D - B)) := by linarith [L.small F]
  have q0 : 0 < z - s * (D - B) := pos_of_mul_pos_right (k4.trans' (mul_pos (F.s0.trans (L.wr F)) D0)) L.G0.le
  have k5 := mul_le_mul_of_nonneg_right (L.GA.trans L.AD) q0.le
  have k6 : s < z * (z - s * (D - B)) := by
    refine lt_of_mul_lt_mul_left (a := D) ?_ D0.le
    linarith [mul_lt_mul_of_pos_left (L.w_large F) D0, mul_lt_mul_of_pos_right k4 F.z0, mul_le_mul_of_nonneg_right k5 F.z0.le]
  have e1 : nki * (x * p - d * e) = x * (1 - z) - (1 - y) * e := by linear_combination x * F.kj - e * F.ki
  have k7 : (1 - y) * e ≤ x * (1 - z) := by linarith [mul_nonneg c (sub_pos.2 F.m01).le]
  rw [L.b, ex] at k7
  have k8 : B * e ≤ ((1 - A) + B) * (1 - z) := le_of_mul_le_mul_right (by linarith) F.y0
  have k9 : B * s ≤ (1 - z) * (1 + B) := by
    refine le_of_mul_le_mul_left (a := 1 - A) ?_ c0
    linarith [mul_le_mul_of_nonneg_left (L.e_ge'' F) L.B0.le]
  exact no_step (σ := s / z) (div_mul_cancel₀ _ F.z0.ne') F.z0 F.s0 F.z1 (L.s_large F) (L.G_half F) L.BD (L.GA.trans L.AD) (by linarith [L.v_lt' F]) (by linarith) k9

omit L in
theorem Facts.e_lt : e < w * (p + z - 1) := by
  have Z0 : 0 < r + s - 1 := by linarith [F.r1, F.s0]
  refine lt_of_mul_lt_mul_right (a := r + s - 1) ?_ Z0.le
  linarith [F.P10, mul_pos F.e0 F.h0, mul_pos F.w0 (mul_pos F.e0 F.h0)]

/-- The view along the edge from `p i` to `p j`. -/
theorem Low.H_le : Hj ≤ Hi := by
  have n := L.nki_neg F
  refine F.cj ?_ ?_ (L.wr F)
  · refine n.trans (pos_of_mul_pos_right (a := x) ?_ F.x0.le)
    linarith [F.ki, mul_pos F.d0 (neg_pos.2 n), F.y1]
  · linarith [F.e_lt, mul_lt_mul_of_pos_left (by linarith [F.z1] : p + z - 1 < p) F.w0]

/-- The plane of the second triangle. -/
theorem Low.plane : (z - y) * (r + s - 1) + (y - h) * (e + p - 1) ≤ (z - h) * (d - (1 - x)) := by
  have k := mul_nonneg F.det.le (sub_nonneg.2 (L.H_le F))
  have e1 : (d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) * (Hi - Hj) = (z - h) * (d - (1 - x)) - ((z - y) * (r + s - 1) + (y - h) * (e + p - 1)) := by
    linear_combination ((e * h - z * s) + (p * h - z * r)) * F.H1 + (-(x * h - y * s) - (d * h - y * r)) * F.H2 + ((x * z - y * e) + (d * z - y * p)) * F.H3
  linarith

theorem Low.R_lt : r - 1 < p + z - 1 := by
  have D0 : 0 < D := L.A0.trans_le L.AD
  have g1 : 0 < 1 - G := by linarith [L.GA, L.A1]
  have k1 : A - G ≤ D * (1 - G) := by linarith [mul_le_mul_of_nonneg_right L.AD g1.le, mul_le_mul_of_nonneg_left L.A1.le L.G0.le]
  have k2 : w * (r - 1) ≤ s * (1 - G) := by
    refine le_of_mul_le_mul_left (a := D) ?_ D0
    linarith [L.low, mul_le_mul_of_nonneg_left k1 F.s0.le]
  refine lt_of_mul_lt_mul_left (a := w) ?_ F.w0.le
  linarith [F.e_lt, L.e_ge' F, mul_pos L.G0 (sub_pos.2 F.z1)]

omit F L in
/-- Numbers for `Low.y_le`. -/
theorem half {Y : ℝ} (Yy : Y < y) (y1 : y < 1) (X0 : 0 < x + y - 1) (xe : x < e) (h1 : (1 - x) * e < (x + y - 1) * Y) (h2 : (1 - y) * e < (x + y - 1) * Y) : 1 - y ≤ 2 * (x + y - 1) := by
  have b0 := sub_pos.2 y1
  have k0 := mul_lt_mul_of_pos_left Yy X0
  rcases le_or_gt (1 / 2) x with c | c
  · linarith [mul_lt_mul_of_pos_left xe b0, mul_lt_mul_of_pos_left y1 X0, mul_le_mul_of_nonneg_left c b0.le]
  · have k1 : (1 - x) * x < (x + y - 1) * y := by linarith [mul_lt_mul_of_pos_left xe (by linarith : 0 < 1 - x)]
    have k2 : (1 - y) * (1 - x) < (x + y - 1) * (1 - x) := by
      have : (x + y - 1) * (x + y - 1) ≤ (x + y - 1) * (1 - x) := mul_le_mul_of_nonneg_left (by linarith) X0.le
      linarith
    linarith [lt_of_mul_lt_mul_right k2 (by linarith : 0 ≤ 1 - x)]

theorem Low.y_le : y ≤ z := by
  by_contra! c
  have hz := sub_pos.2 (L.hz F)
  have yz := sub_pos.2 c
  have b0 := sub_pos.2 F.y1
  have Y0 : 0 < p + z - 1 := pos_of_mul_pos_right (F.XY.trans' (mul_pos F.d0 F.e0)) F.X0.le
  -- the right side
  have k1 := L.R_lt F
  have k2 := L.e_ge F
  have k3 := mul_lt_mul_of_pos_right (L.G_half F) hz
  have k4 := mul_lt_mul_of_pos_right (L.G_half F) F.z0
  have k5 : r + s - 1 - (e + p - 1) < 5 / 2 * (z - h) := by linarith [L.h_lt F]
  -- the left side
  have n : x * (1 - z) < (1 - y) * e := by
    have e1 : nki * (x * p - d * e) = x * (1 - z) - (1 - y) * e := by linear_combination x * F.kj - e * F.ki
    linarith [mul_neg_of_neg_of_pos (L.nki_neg F) (sub_pos.2 F.m01)]
  have m1 : x * (y - z) < (1 - y) * (e - x) := by linarith
  have xe : x < e := by linarith [pos_of_mul_pos_right (m1.trans' (mul_pos F.x0 yz)) b0.le]
  have m2 : d < p + z - 1 := by
    refine lt_of_mul_lt_mul_right (a := e) ?_ F.e0.le
    linarith [F.XY, mul_lt_mul_of_pos_right (by linarith [F.y1] : x + y - 1 < e) Y0]
  have m3 := half (Y := p + z - 1) (by linarith [F.p1]) F.y1 F.X0 xe (by linarith [F.XY, mul_le_mul_of_nonneg_right F.da F.e0.le]) (by linarith [F.XY, mul_le_mul_of_nonneg_right F.db F.e0.le])
  have m4 : 3 / 2 * (y - z) < e - x := by
    refine lt_of_mul_lt_mul_left (a := 1 - y) ?_ b0.le
    linarith [mul_le_mul_of_nonneg_right (by linarith : 3 / 2 * (1 - y) ≤ x) yz.le]
  have m5 : 5 / 2 * (y - z) < e + p - 1 - (d - (1 - x)) := by linarith [F.y1]
  linarith [L.plane F, mul_lt_mul_of_pos_right m5 hz, mul_lt_mul_of_pos_right k5 yz]

theorem Low.h_lt_y : h < y := by
  have B0 := L.B0
  have k0 := mul_lt_mul_of_pos_right (L.G_half F) F.z0
  have k1 := mul_le_mul_of_nonneg_left (by linarith [L.AD] : 1 ≤ D + (1 - A)) F.h0.le
  have k2 := mul_le_mul_of_nonneg_left (by linarith [L.BD, L.A1] : B ≤ D + (1 - A)) F.h0.le
  have k3 := mul_pos L.G0 (mul_pos F.s0 (L.A0.trans_le L.AD))
  refine lt_of_mul_lt_mul_right (a := 1 + B) ?_ (by linarith)
  linarith [L.small F, F.z1, L.b]

theorem Low.D_large : s * (1 - A) * r < D * (1 - s * (r - 1)) := by
  have hz := sub_pos.2 (L.hz F)
  have g1 := mul_pos F.s0 L.G0
  obtain ⟨T, hT⟩ : ∃ T, T = s * (1 - G) - G := ⟨_, rfl⟩
  have k1 : T < e + p - 1 := by
    linarith [L.p_near F, L.e_ge' F, mul_lt_mul_of_pos_left F.z1 L.G0, mul_pos L.G0 (sub_pos.2 F.z1)]
  have k2 : T < r + s - 1 := by linarith [F.r1, L.G0]
  have k3 : T < d - (1 - x) := by
    refine lt_of_mul_lt_mul_left (a := z - h) ?_ hz.le
    linarith [L.plane F, mul_nonneg (sub_nonneg.2 (L.y_le F)) (sub_pos.2 k2).le, mul_pos (sub_pos.2 (L.h_lt_y F)) (sub_pos.2 k1)]
  have k4 : d - (1 - x) ≤ D - A := by
    have : d - (1 - x) = (D - A) * y := by linarith [L.a, L.d]
    rw [this]; exact mul_le_of_le_one_right (sub_nonneg.2 L.AD) F.y1.le
  have r0 : 0 < r := by linarith [F.r1]
  have k5 := mul_lt_mul_of_pos_left (k3.trans_le k4) r0
  have k6 := mul_le_mul_of_nonneg_left (L.R_le F) (by linarith [F.s0] : 0 ≤ 1 + s)
  rw [hT] at k5
  linarith

theorem Low.false : False := by
  have k := L.D_large F
  have s2 := L.s_large F
  have s0 := F.s0
  have D0 : 0 < D := L.A0.trans_le L.AD
  have c0 := sub_pos.2 L.A1
  have r0 : 0 < r := by linarith [F.r1]
  have R0 := sub_nonneg.2 F.r1
  have ss := mul_lt_mul_of_pos_left s2 s0
  have f0 : 0 < 1 - s * (r - 1) := pos_of_mul_pos_right (k.trans' (mul_pos (mul_pos s0 c0) r0)) D0.le
  rcases L.cases F with ⟨-, c⟩ | c
  · have k1 := mul_lt_mul_of_pos_right c f0
    have k2 : s * r < (r + s - 1) * (1 - s * (r - 1)) := lt_of_mul_lt_mul_left (by linarith : (1 - A) * (s * r) < (1 - A) * ((r + s - 1) * (1 - s * (r - 1)))) c0.le
    have k3 : 0 ≤ (r - 1) * (s - 1 + s * (r + s - 1)) := mul_nonneg R0 (by linarith [mul_nonneg s0.le R0])
    linarith
  · have k1 := mul_le_mul_of_nonneg_right (L.D_le F c) f0.le
    have k2 : s * r < (r - 1) * (1 - s * (r - 1)) := lt_of_mul_lt_mul_left (by linarith : (1 - A) * (s * r) < (1 - A) * ((r - 1) * (1 - s * (r - 1)))) c0.le
    have k3 : s < (r - 1) * (1 - s) := by linarith [mul_nonneg s0.le (mul_nonneg R0 R0)]
    linarith [mul_lt_mul_of_pos_left k3 s0, mul_pos f0 (sub_pos.2 F.s1)]

end

/-- **The first product is positive**: In the view from `p j` to `A i`, `A k` is higher than `p i`. -/
theorem Facts.up (F : Facts d x y p e z r s h w t nij nik nji njk nki nkj Hi Hj Hk) : (1 - x) * s < t * y * h + w * d * (r - 1) := by
  by_contra! c
  obtain ⟨A, B, D, G, L⟩ := F.exists_low c
  exact L.false F

/-- A weaker form of the comparison of `A j` and `A k`. -/
theorem weaken {b : ℝ} (h0 : 0 < h) (s0 : 0 < s) (t0 : 0 < t) (sb : s ≤ b) (m : e * h < z * s) (k : b * (s - e) ≤ t * h * (z - h)) : s * (s - e) ≤ t * h * (z - h) := by
  have th := mul_pos t0 h0
  have hz : h < z := by
    by_contra! c
    have k2 : s - e ≤ 0 := nonpos_of_mul_nonpos_right (k.trans (mul_nonpos_of_nonneg_of_nonpos th.le (by linarith))) (s0.trans_le sb)
    linarith [mul_le_mul c (by linarith : s ≤ e) s0.le h0.le]
  rcases le_or_gt s e with c | c
  · linarith [mul_nonneg s0.le (sub_nonneg.2 c), mul_pos th (sub_pos.2 hz)]
  · linarith [mul_le_mul_of_nonneg_right sb (sub_pos.2 c).le]

/-! ## Numbers for a coefficient equal to one -/

/-- The diagonal coefficient `d` is smaller than one. -/
theorem d_lt_one (a0 : x < 1) (d0 : 0 < d) (h0 : 0 < h) (y0 : 0 < y) (s0 : 0 < s) (s1 : s < 1) (w0 : 0 < w) (X0 : 0 < x + y - 1) (m : d * h < (x + y - 1) * s)
    (U : (1 - x) * s < t * y * h) (V : t * y * (y - h) ≤ w * d * (1 - d) + (1 - x) * (x - s)) : d < 1 := by
  by_contra! c
  have a := sub_pos.2 a0
  rcases le_or_gt y h with k | k
  · linarith [mul_le_mul c k y0.le d0.le, mul_lt_mul_of_pos_left s1 X0]
  · have yh := sub_pos.2 k
    have k1 := mul_nonneg (mul_pos w0 d0).le (sub_nonneg.2 c)
    have k2 := mul_le_mul_of_nonneg_left (by linarith : t * y * (y - h) ≤ (1 - x) * (x - s)) h0.le
    have k3 : s * (y - h) < h * (x - s) := lt_of_mul_lt_mul_left (by linarith [mul_lt_mul_of_pos_right U yh] : (1 - x) * (s * (y - h)) < (1 - x) * (h * (x - s))) a.le
    have k4 : s * y < h * x := by linarith
    have x0 : 0 < x := pos_of_mul_pos_right (k4.trans' (mul_pos s0 y0)) h0.le
    have k5 : d * y < (x + y - 1) * x := by
      refine lt_of_mul_lt_mul_left (a := s) ?_ s0.le
      linarith [mul_lt_mul_of_pos_left k4 d0, mul_lt_mul_of_pos_right m x0]
    linarith [mul_le_mul_of_nonneg_right c y0.le, mul_lt_mul_of_pos_left a0 X0]

/-- The coefficient `h` is smaller than `y`. The number `f` is `1` minus two of the piercing numbers. -/
theorem h_lt_y {f : ℝ} (d0 : 0 < d) (e0 : 0 < e) (z1 : z < 1) (p1 : p < 1) (x1 : x < 1) (y1 : y < 1) (s0 : 0 < s) (h0 : 0 < h) (t0 : 0 < t) (db : 1 - y ≤ d) (X0 : 0 < x + y - 1) (m : e * h < z * s)
    (f0 : 0 < f) (hf : f * ((d + (x + y - 1)) * (h + s)) = (x + y - 1) * s - d * h) (cj : e ≤ f * (e + (p + z - 1))) (P21 : t * h ≤ f * (h + s)) (B : s * (s - e) ≤ t * h * (z - h)) : h < y := by
  by_contra! c
  have th := mul_pos t0 h0
  have hs := add_pos h0 s0
  have hz : h < z := by
    by_contra! c'
    have k2 : s - e ≤ 0 := nonpos_of_mul_nonpos_right (B.trans (mul_nonpos_of_nonneg_of_nonpos th.le (by linarith))) s0
    linarith [mul_le_mul c' (by linarith : s ≤ e) s0.le h0.le]
  have b := sub_pos.2 y1
  obtain ⟨J, hJ⟩ : ∃ J, J = h + s - 1 := ⟨_, rfl⟩
  have F1 : f * (h + s) ≤ h * J := by
    refine le_of_mul_le_mul_left (a := d + (x + y - 1)) ?_ (add_pos d0 X0)
    have k1 : (x + y - 1) * (1 - h) ≤ h * d := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - h ≤ 1 - y) X0.le, mul_lt_mul_of_pos_right (by linarith : x + y - 1 < y) b, mul_le_mul c db b.le h0.le]
    have k2 := mul_le_mul_of_nonneg_right k1 hs.le
    rw [hJ]; linarith
  have J0 : 0 < J := pos_of_mul_pos_right ((mul_pos f0 hs).trans_le F1) h0.le
  have k1 : e * (h + s - h * J) < h * J := by
    have a1 := mul_lt_mul_of_pos_left (by linarith : e + (p + z - 1) < e + 1) (mul_pos f0 hs)
    have a2 := mul_le_mul_of_nonneg_right cj hs.le
    have a3 := mul_le_mul_of_nonneg_right F1 (by linarith : 0 ≤ e + 1)
    linarith
  have k2 : s * (s - e) < h * J * (1 - h) := by
    have a1 := mul_le_mul_of_nonneg_right (P21.trans F1) (sub_pos.2 hz).le
    have a2 := mul_lt_mul_of_pos_left z1 (mul_pos h0 J0)
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - h := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  have eh : h = 1 - g := by linarith
  have es : s = g + J := by linarith
  have k3 := mul_lt_mul_of_pos_right k2 (by rw [eh, es]; linarith [mul_pos g0 J0] : 0 < h + s - h * J)
  have k4 := mul_lt_mul_of_pos_left k1 s0
  rw [eh, es] at k3 k4
  have q1 := mul_pos g0 J0
  linarith [mul_pos g0 g0, mul_pos g0 q1, mul_pos J0 q1, mul_pos g0 (mul_pos g0 q1), mul_pos q1 q1, mul_pos g0 (mul_pos q1 q1), mul_pos J0 (mul_pos J0 q1)]

/-! ## Views, in coefficients -/

section Views

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {f g : Fin 3 → ℝ³} {T : Fin 3 → ℝ³} {p : Fin 3 → ℝ³} {u v m : ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {a : ℝ}

/-- The outline is `x 6`, `x 2`, `x 4`, `x 5`, `x 1`. -/
theorem model_pentagon (M : Model x q n c h T f g m) (hs : c 1 + c 2 < 1) (c0 : c 2 < 1) (q1 : 1 ≤ q 2 0) (v1 : 0 < q 2 2 + (q 2 0 + q 2 1 - 1) * n 2 1) (v2 : 0 < (q 2 0 + q 2 1 - 1) * h 1 + q 2 2 * h 2)
    (hu : u = (q 2 0 + q 2 1 - 1) • (x 1 - x 6) + q 2 2 • (x 2 - x 6)) (p1 : 0 < ⟪x 1 - x 6, u⟫) (p2 : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫)
    (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 5 - x 6, u⟫ ∨ ⟪x 1 - x 6, u⟫ < ⟪x 5 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨H, S, hD, hm, nm, gn, ⟨-, f1, f2⟩, -, m1, m2⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  have d := S.diag 2
  have R := Shape.R_pos S 2
  have h2 := S.pos 2 2
  have c1 := S.c_pos 1
  have c2 := S.c_pos 2
  have e0 := (S.face 0 2 (by decide)).2
  have e1 := (S.face 1 2 (by decide)).2
  have b01 := (S.face 0 1 (by decide)).1
  have b10 := (S.face 1 0 (by decide)).1
  rw [Fin.sum_univ_three] at d R e0 e1
  rw [S.one] at e0 e1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q 2 0 + q 2 1 - 1 := ⟨_, rfl⟩
  rw [← hZ] at v1 v2 hu
  have d' : c 2 * (Z + q 2 2) = q 2 2 := by rw [hZ]; linarith
  have R' : 0 < Z + q 2 2 := by rw [hZ]; linarith
  have hu' : ∀ N : ℝ³, ⟪N, u⟫ = Z * ⟪N, x 1 - x 6⟫ + q 2 2 * ⟪N, x 2 - x 6⟫ := fun N => by rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have neg : ∀ N : ℝ³, ⟪N, -(x 0 - x 6)⟫ = -⟪N, x 0 - x 6⟫ := fun N => inner_neg_right _ _
  have Z0 : 0 < Z := by linarith [mul_lt_mul_of_pos_right c0 R']
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at p1; exact lt_irrefl _ p1
  have T0 : 0 < ⟪T 0, u⟫ ∨ ⟪T 0, u⟫ = 0 ∧ 0 < ⟪T 0, -(x 0 - x 6)⟫ := .inr ⟨by rw [hu', t1, t2]; ring, by rw [neg, H.nt0]; norm_num⟩
  have T1 : ⟪T 1, u⟫ < 0 := by rw [hu', t4, H.nt1]; linarith
  have T2 : ⟪T 2, u⟫ < 0 := by rw [hu', t6, H.nt2]; linarith
  have F1 : ⟪f 1, u⟫ < 0 := by
    have k : c 1 * (Z + q 2 2) < Z := by linarith [mul_lt_mul_of_pos_right hs R']
    have k1 : Z + q 2 2 < Z / c 1 := by rw [lt_div_iff₀ c1]; linarith
    have e : Z * (1 - 1 / c 1) = Z - Z / c 1 := by ring
    rw [hu', H.nf1, f1, e]; linarith
  have F2 : ⟪f 2, u⟫ < 0 ∨ ⟪f 2, u⟫ = 0 ∧ ⟪f 2, -(x 0 - x 6)⟫ < 0 := .inr ⟨by
    have k1 : q 2 2 / c 2 = Z + q 2 2 := by rw [div_eq_iff c2.ne']; linarith
    have e : q 2 2 * (1 - 1 / c 2) = q 2 2 - q 2 2 / c 2 := by ring
    rw [hu', a3, f2, e, k1]; ring, by rw [neg, H.nf2]; norm_num⟩
  have G0 : ⟪g 0, u⟫ < 0 ∨ ⟪g 0, u⟫ = 0 ∧ ⟪g 0, -(x 0 - x 6)⟫ < 0 := lex_neg (by
    have : Z * n 0 1 + q 2 2 * n 0 2 = -((q 2 0 - 1) * (1 - n 0 1)) := by rw [hZ]; linear_combination e0
    rw [hu', (gn 0).2.1, (gn 0).2.2, this]
    exact neg_nonpos.2 (mul_nonneg (sub_nonneg.2 q1) (sub_pos.2 b01).le)) (by rw [neg, H.ng0]; norm_num)
  have G1 : 0 < ⟪g 1, u⟫ := by
    have : Z * 1 + q 2 2 * n 1 2 = q 2 0 * (1 - n 1 0) := by rw [hZ]; linear_combination e1
    rw [hu', (gn 1).2.1, (gn 1).2.2, S.one, this]
    exact mul_pos (S.pos 2 0) (sub_pos.2 b10)
  have G2 : 0 < ⟪g 2, u⟫ := by rw [hu', (gn 2).2.1, (gn 2).2.2, S.one]; linarith
  have M0 : 0 < ⟪m, u⟫ := by rw [hu', m1, m2]; exact v2
  obtain ⟨-, -, -, -, m24, -⟩ := H.sides hD u (-(x 0 - x 6))
  obtain ⟨-, -, -, -, -, -, m61, m26⟩ := H.sides hD (-u) (-(-(x 0 - x 6)))
  obtain ⟨-, m51, -⟩ := H.sides' hD u (-(x 0 - x 6))
  obtain ⟨m45, -⟩ := H.sides_top hD hm nm u (-(x 0 - x 6))
  have T0' : ⟪T 0, -u⟫ < 0 ∨ ⟪T 0, -u⟫ = 0 ∧ ⟪T 0, -(-(x 0 - x 6))⟫ < 0 := by
    rw [inner_neg_right (T 0) u, inner_neg_right (T 0) (-(x 0 - x 6))]
    exact T0.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have s62 : Side x u (-(x 0 - x 6)) 6 2 := side_rev (m26 (.inl (by rw [inner_neg_right]; linarith)) T0')
  have s16 : Side x u (-(x 0 - x 6)) 1 6 := side_rev (m61 (.inl (by rw [inner_neg_right]; linarith)) T0')
  refine hill5 H.injective hu0 6 2 4 5 1 (by decide) s62 (m24 (.inl G2) (.inl F1)) (m45 (.inl M0) G0) (m51 (.inl G1) F2) s16 (by rw [sub_self, inner_zero_left]; exact p1) (fun _ k => ?_) fun k1 k2 => ?_
  · exact absurd k p2.not_ge
  · rcases p3 with k | k
    exacts [absurd k1 k.not_ge, absurd k2 k.not_ge]

/-- **The view with five corners**, for all orders of the indices and any angles. -/
theorem pentagon (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q k i)
    (v1 : 0 < q k k + (q k i + q k j - 1) * n k j) (v2 : 0 < (q k i + q k j - 1) * h j + q k k * h k) (hu : u = (q k i + q k j - 1) • p j + q k k • p k) (p1 : 0 < ⟪p j, u⟫) (p2 : ⟪p k, u⟫ < ⟪∑ m, q j m • p m, u⟫)
    (p3 : ⟪∑ m, q j m • p m, u⟫ < ⟪∑ m, q k m • p m, u⟫ ∨ ⟪p j, u⟫ < ⟪∑ m, q k m • p m, u⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have cj := S.c_pos j
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨-, x4, x5⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  refine hN (ho (model_pentagon (u := σ • u) M ?_ ?_ q1 v1 v2 ?_ ?_ ?_ ?_))
  · change c (π 1) + c (π 2) < 1; linarith
  · change c (π 2) < 1; linarith
  · rw [hu, x1, x2]; module
  · rw [x1, scale_inner hσ]; exact p1
  · rw [x2, x4, scale_inner hσ, scale_inner hσ]; exact p2
  · rw [x1, x4, x5, scale_inner hσ, scale_inner hσ, scale_inner hσ]; exact p3

/-- **The view from `p k` to `A i`.** This is `viewFromAVertexIsLocallyRupert` at a corner of the triangle. -/
theorem vertex (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : q i k < 1) (g0 : 0 ≤ q i i + n i j * q i j + n i k * (q i k - 1))
    (hv : v = ∑ m, q i m • p m - p k) (p1 : 0 < ⟪p i, v⟫ ∨ 0 < ⟪p j, v⟫) (p2 : ⟪p i, v⟫ < ⟪∑ m, q j m • p m, v⟫) (p3 : ⟪∑ m, q j m • p m, v⟫ < ⟪∑ m, q i m • p m, v⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, -, ⟨x0, x1, x2⟩, ⟨x3, x4, -⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, H, S', -, hm, nm, gn, -, -, -, m2⟩ := hM h hh
  have d : ∀ a b : Fin 7, x a - x b = (x a - x 6) - (x b - x 6) := fun a b => by abel
  refine ho (Below.triangle_first H hm (a := 0) (b := 1) (c := 0) le_rfl zero_le_one le_rfl (by ring) (v := σ • v) ?_ ?_ ?_ ?_ (.inl rfl) ?_ ?_ ?_)
  · rw [d 3 2, x3, x2, hv]; module
  · linarith
  · have e : σ • v = q (π 0) (π 0) • (x 0 - x 6) + q (π 0) (π 1) • (x 1 - x 6) + (q (π 0) (π 2) - 1) • (x 2 - x 6) := by
      rw [hv, sum_vec hij hjk hik fun m => q (π 0) m • p m, x0, x1, x2]; module
    rw [e, TipPiercing.comb, show ⟪g 0, x 0 - x 6⟫ = 1 from (gn 0).1.trans (S.one (π 0)), show ⟪g 0, x 1 - x 6⟫ = n (π 0) (π 1) from (gn 0).2.1, show ⟪g 0, x 2 - x 6⟫ = n (π 0) (π 2) from (gn 0).2.2]
    linarith
  · rw [hv, smul_sub, ← x3, ← x2, inner_sub_right, nm, m2]; exact (sub_pos.2 (hh _).1).le
  · rw [x0, x1, scale_inner hσ, scale_inner hσ]; exact p1
  · rw [d, x4, x0, ← smul_sub, scale_inner hσ, inner_sub_left]; linarith
  · rw [d, x4, x3, ← smul_sub, scale_inner hσ, inner_sub_left]; linarith

/-- **The view close to an edge**, from `a • p k` to `p j`. This is `viewCloseToAnEdgeIsLocallyRupert`. -/
theorem close (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a0 : 0 < a) (a1 : a ≤ 1) (two : 1 < q j i + a * q j j + q j k) (one : a = 1 → 1 < q i j + q i k)
    (g0 : a * n i k < n i j) (hv : v = p j - a • p k) (p0 : ⟪p i, v⟫ ≤ 0) (p1 : ⟪∑ m, q j m • p m, v⟫ < ⟪p i, v⟫) (p2 : ⟪p k, v⟫ < ⟪p i, v⟫)
    (C : a < n k j ∨ q j i < 1 ∧ ⟪∑ m, q i m • p m, v⟫ < ⟪p i, v⟫ ∧ a * h k < h j) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, -, ⟨x0, x1, x2⟩, ⟨x3, x4, -⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, H, S', -, hm, nm, gn, -, -, m1, m2⟩ := hM h hh
  have e : σ • v = (x 1 - x 6) - a • (x 2 - x 6) := by rw [hv, x1, x2]; module
  have e' : ∀ N : ℝ³, ⟪N, σ • v⟫ = ⟪N, x 1 - x 6⟫ - a * ⟪N, x 2 - x 6⟫ := fun N => by rw [e, inner_sub_right, real_inner_smul_right]
  refine ho (Below.close_first H hm a0 a1 e two one ?_ ?_ ?_ ?_ (C.imp (fun C => ?_) fun ⟨C1, C2, C3⟩ => ⟨C1, ?_, ?_⟩))
  · rw [e', (gn 0).2.1, (gn 0).2.2]; linarith
  · rw [x0, scale_inner hσ]; exact p0
  · rw [x0, x4, scale_inner hσ, scale_inner hσ]; exact p1
  · rw [x0, x2, scale_inner hσ, scale_inner hσ]; exact p2
  · rw [e', (gn 2).2.1, show ⟪g 2, x 2 - x 6⟫ = 1 from (gn 2).2.2.trans (S.one (π 2)), mul_one]; exact sub_pos.2 C
  · rw [x0, x3, scale_inner hσ, scale_inner hσ]; exact C2
  · rw [e', m1, m2]; exact sub_pos.2 C3

/-- The faces give the sign of the determinant of `q`. -/
theorem det_pos (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 < q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i) := by
  have e1 := (hh i).2
  have e2 := (hh j).2
  have e3 := (hh k).2
  have n1 := (S.face k i hik.symm).2
  have n2 := (S.face k j hjk.symm).2
  have n3 := S.below k
  have o := S.one k
  have mi := minor S hij
  rw [sum_three hij hjk hik fun m => h m * q i m] at e1
  rw [sum_three hij hjk hik fun m => h m * q j m] at e2
  rw [sum_three hij hjk hik fun m => h m * q k m] at e3
  rw [sum_three hij hjk hik fun m => n k m * q i m, o] at n1
  rw [sum_three hij hjk hik fun m => n k m * q j m, o] at n2
  rw [sum_three hij hjk hik fun m => n k m * q k m, o] at n3
  refine pos_of_mul_pos_left (b := 1 - h k) ?_ (sub_pos.2 (hh k).1).le
  have e : (q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i)) * (1 - h k) =
      (q i j * q j i - q i i * q j j) * (1 - (n k i * q k i + n k j * q k j + 1 * q k k)) := by
    linear_combination (q j i * q k j - q j j * q k i) * (n1 - e1) - (q i i * q k j - q i j * q k i) * (n2 - e2) - (q i i * q j j - q i j * q j i) * e3 
  rw [e]
  exact mul_pos (sub_pos.2 mi) (sub_pos.2 n3)

/-! ## Right angles at the tip -/

/-- The inner product of two vectors, for right angles. -/
theorem value (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b e a' b' e' : ℝ) :
    ⟪a • p i + b • p j + e • p k, a' • p i + b' • p j + e' • p k⟫ = a * a' * ⟪p i, p i⟫ + b * b' * ⟪p j, p j⟫ + e * e' * ⟪p k, p k⟫ := by
  obtain ⟨h1, h2, h3⟩ := right_three hr hij hjk hik a' b' e'
  rw [TipPiercing.comb', h1, h2, h3]; ring

/-- `vertex` for right angles. -/
theorem vertex_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q i k < 1) (g0 : 0 ≤ q i i + n i j * q i j + n i k * (q i k - 1))
    (up : 0 < (q j i - 1) * q i i * ⟪p i, p i⟫ + q j j * q i j * ⟪p j, p j⟫ + q j k * (q i k - 1) * ⟪p k, p k⟫) :
    (q i i - q j i) * q i i * ⟪p i, p i⟫ + (q i j - q j j) * q i j * ⟪p j, p j⟫ + (q i k - q j k) * (q i k - 1) * ⟪p k, p k⟫ ≤ 0 := by
  by_contra! top
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ m, q i m • p m - p k := ⟨_, rfl⟩
  have ev : v = q i i • p i + q i j • p j + (q i k - 1) • p k := by rw [hv, sum_vec hij hjk hik fun m => q i m • p m]; module
  have A : ∀ l, ⟪∑ m, q l m • p m, v⟫ = q l i * q i i * ⟪p i, p i⟫ + q l j * q i j * ⟪p j, p j⟫ + q l k * (q i k - 1) * ⟪p k, p k⟫ := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, ev, value hr hij hjk hik]
  obtain ⟨h1, h2, h3⟩ := right_three hr hij hjk hik (q i i) (q i j) (q i k - 1)
  rw [← ev] at h1 h2 h3
  refine hN (vertex hp S hh hij hjk hik q1 g0 hv (.inl ?_) ?_ ?_)
  · rw [h1]; exact mul_pos (S.pos i i) (real_inner_self_pos.2 (hp.ne_zero i))
  · rw [h1, A]; linarith
  · rw [A, A]; linarith

/-- `close` for right angles. -/
theorem close_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a0 : 0 < a) (a1 : a ≤ 1) (two : 1 < q j i + a * q j j + q j k) (one : a = 1 → 1 < q i j + q i k) (g0 : a * n i k < n i j) (d : q j j * ⟪p j, p j⟫ < a * (q j k * ⟪p k, p k⟫))
    (C : a < n k j ∨ q j i < 1 ∧ q i j * ⟪p j, p j⟫ < a * (q i k * ⟪p k, p k⟫) ∧ a * h k < h j) : False := by
  obtain ⟨v, hv⟩ : ∃ v, v = p j - a • p k := ⟨_, rfl⟩
  have ev : v = (0 : ℝ) • p i + (1 : ℝ) • p j + (-a) • p k := by rw [hv]; module
  have A : ∀ l, ⟪∑ m, q l m • p m, v⟫ = q l j * ⟪p j, p j⟫ - a * (q l k * ⟪p k, p k⟫) := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, ev, value hr hij hjk hik]; ring
  obtain ⟨h1, -, h3⟩ := right_three hr hij hjk hik 0 1 (-a)
  rw [← ev] at h1 h3
  rw [zero_mul] at h1
  refine hN (close hp S hh hij hjk hik a0 a1 two one g0 hv h1.le ?_ ?_ (C.imp_right fun ⟨C1, C2, C3⟩ => ⟨C1, ?_, C3⟩))
  · rw [h1, A]; linarith
  · rw [h1, h3]; linarith [mul_pos a0 (real_inner_self_pos.2 (hp.ne_zero k))]
  · rw [h1, A]; linarith

/-- The view through two piercing points, for right angles. -/
theorem row_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (g1 : q j i ≤ 1 ∨ (∑ m, q i m - 1) * (∑ m, q j m - 1) - q i i * (∑ m, q j m - 1) - q j j * (∑ m, q i m - 1) < q j k * (∑ m, q i m - 1)) (g2 : q i j ≤ 1) :
    q i i * (∑ m, q j m - 1) * ⟪p i, p i⟫ ≤ ((∑ m, q i m - 1) * (∑ m, q j m - 1) - q i i * (∑ m, q j m - 1) - q j j * (∑ m, q i m - 1)) * ⟪p k, p k⟫ := by
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have di := S.diag i
  have dj := S.diag j
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have k := (pierce_row hp S hij hjk hik (fun h => hN h.self) (u := c i • p i + c j • p j + (1 - c i - c j) • p k) ?_ ?_ rfl).1.1
  · obtain ⟨h1, -, h3⟩ := right_three hr hij hjk hik (c i) (c j) (1 - c i - c j)
    rw [h1, h3] at k
    have := mul_le_mul_of_nonneg_left k (mul_pos Ri Rj).le
    rw [← di, ← dj]; linarith
  · rcases g1 with g1 | g1
    · linarith [mul_pos (S.c_pos i) Rj]
    · refine lt_of_mul_lt_mul_right (a := ∑ m, q i m - 1) ?_ Ri.le
      rw [← di, ← dj] at g1; linarith
  · linarith [mul_pos (S.c_pos j) Ri]

/-- `pentagon` for right angles: two comparisons of heights. -/
theorem pentagon_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (alt : 1 ≤ q j j + q j k) (v1 : 0 < q k k + (q k i + q k j - 1) * n k j) (v2 : 0 < (q k i + q k j - 1) * h j + q k k * h k) (low : q k k * ⟪p k, p k⟫ < (q k i + q k j - 1) * ⟪p j, p j⟫) :
    (q k i + q k j - 1) * (q k j - q j j) * ⟪p j, p j⟫ ≤ q k k * (q j k - q k k) * ⟪p k, p k⟫ ∧ q k k * q k k * ⟪p k, p k⟫ ≤ (q k i + q k j - 1) * (1 - q k j) * ⟪p j, p j⟫ := by
  obtain ⟨u, hu⟩ : ∃ u, u = (q k i + q k j - 1) • p j + q k k • p k := ⟨_, rfl⟩
  have eu : u = (0 : ℝ) • p i + (q k i + q k j - 1) • p j + q k k • p k := by rw [hu]; module
  have A : ∀ l, ⟪∑ m, q l m • p m, u⟫ = q l j * (q k i + q k j - 1) * ⟪p j, p j⟫ + q l k * q k k * ⟪p k, p k⟫ := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, eu, value hr hij hjk hik]; ring
  obtain ⟨-, h2, h3⟩ := right_three hr hij hjk hik 0 (q k i + q k j - 1) (q k k)
  rw [← eu] at h2 h3
  have Wk := mul_pos (S.pos k k) (real_inner_self_pos.2 (hp.ne_zero k))
  have p2 : ⟪p k, u⟫ < ⟪∑ m, q j m • p m, u⟫ := by
    rw [h3, A]; linarith [mul_lt_mul_of_pos_left low (S.pos j j), mul_le_mul_of_nonneg_right alt Wk.le]
  have key := fun h => hN (pentagon hp S hh hij hjk hik q1 v1 v2 hu (by rw [h2]; exact Wk.trans low) p2 h)
  rw [A, A, h2] at key
  constructor <;> by_contra! C
  · exact key (.inl (by linarith))
  · exact key (.inr (by linarith))

/-- A view with the outline `p j`, `p k`, `A j`, `A k`, in a direction for which the points of the face `p i`, `p j`, `A k` have the same depth. This is `view_row` for right angles. -/
theorem quad_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a0 : 0 < a) (a1 : a ≤ q k i - 1) (a2 : a ≤ c i * (∑ m, q k m - 1)) (gj : 0 ≤ n j i * a + (q k i + q k j - 1 - a) + n j k * q k k) (gk : 0 ≤ n k i * a + n k j * (q k i + q k j - 1 - a) + q k k)
    (gh : 0 < h i * a + h j * (q k i + q k j - 1 - a) + h k * q k k) (low : q k k * ⟪p k, p k⟫ < (q k i + q k j - 1 - a) * ⟪p j, p j⟫) :
    (q k i - q j i) * a * ⟪p i, p i⟫ + (q k i + q k j - 1 - a) * (q k j - q j j) * ⟪p j, p j⟫ ≤ q k k * (q j k - q k k) * ⟪p k, p k⟫ := by
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have R := Shape.R_pos S k
  have d := S.diag k
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have e0 := (S.face i k hik).2
  rw [sum_three hij hjk hik fun m => n i m * q k m, S.one] at e0
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik a (q k i + q k j - 1 - a) (q k k)
  have er : ∑ l, r l = ∑ m, q k m - 1 := by rw [sum_three hij hjk hik r, ri, rj, rk, sk]; ring
  have eF : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i * a + F j * (q k i + q k j - 1 - a) + F k * q k k := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]
  have V : View n c h i j k r := by
    refine ⟨by rw [ri]; exact a0.le, by rw [ri, er]; exact a2, ?_, by rw [rk, er, d], ?_, ?_, ?_, by rw [eF]; exact gh⟩
    · rw [rj, er]; linarith [mul_nonneg (sub_nonneg.2 hs) R.le]
    · rw [eF, S.one]
      linarith [mul_nonneg (sub_nonneg.2 a1) (sub_pos.2 (S.face i j hij).1).le]
    · rw [eF, S.one]; linarith
    · rw [eF, S.one]; linarith
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, r l • p l := ⟨_, rfl⟩
  have eu : u = a • p i + (q k i + q k j - 1 - a) • p j + q k k • p k := by rw [hu, sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk]
  obtain ⟨-, h2, h3⟩ := right_three hr hij hjk hik a (q k i + q k j - 1 - a) (q k k)
  rw [← eu] at h2 h3
  obtain ⟨k1, k2⟩ := view_row hp S hh hij hjk hik (fun h => hN h.self) V (by rw [ri]; exact a0) hu
  rcases le_total (q k i * (q j k + q j j - 1)) (q j i * (q k k + q k j - 1)) with D | D
  · have := (k1 D).1.1
    rw [h2, h3] at this
    exact absurd low this.not_gt
  · have := (k2 D).2.2
    rw [sum_vec hij hjk hik fun m => q k m • p m, sum_vec hij hjk hik fun m => q j m • p m, eu, value hr hij hjk hik, value hr hij hjk hik] at this
    linarith

/-- The conditions for one of the views in `pentagon_right` and `quad_right`. For the second one, the direction is `A k - p i`, or a piercing direction. -/
def Guard (q n : Fin 3 → Fin 3 → ℝ) (h : Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  (0 < q k k + (q k i + q k j - 1) * n k j ∧ 0 < (q k i + q k j - 1) * h j + q k k * h k) ∨
    1 < q k i ∧ (0 ≤ (q k i - 1) * n k i + q k j * n k j + q k k ∨ q i i * (q k j + q k k) ≤ (q k i - 1) * (q i j + q i k - 1))

/-- `A k` is not higher than `A j` in one of these views. -/
theorem compare (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (y1 : q i k ≤ 1) (p1 : q j i ≤ 1) (alt : 1 ≤ q j j + q j k) (g : Guard q n h i j k) (low : q k k * ⟪p k, p k⟫ < q k j * ⟪p j, p j⟫) :
    ∃ b, q k j ≤ b ∧ b * (q k j - q j j) * ⟪p j, p j⟫ ≤ q k k * (q j k - q k k) * ⟪p k, p k⟫ := by
  have Wi : 0 < ⟪p i, p i⟫ := real_inner_self_pos.2 (hp.ne_zero i)
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  rcases g with ⟨v1, v2⟩ | ⟨r1, g⟩
  · exact ⟨q k i + q k j - 1, by linarith, (pentagon_right hp S hh hr hN hij hjk hik q1 alt v1 v2 (low.trans_le (mul_le_mul_of_nonneg_right (by linarith) Wj.le))).1⟩
  have Ri := Shape.R_pos S i
  have Rk := Shape.R_pos S k
  have di := S.diag i
  have dk := S.diag k
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have finish : ∀ a, 0 < a → a ≤ q k i - 1 → a ≤ c i * (∑ m, q k m - 1) → 0 ≤ n j i * a + (q k i + q k j - 1 - a) + n j k * q k k → 0 ≤ n k i * a + n k j * (q k i + q k j - 1 - a) + q k k → 0 < h i * a + h j * (q k i + q k j - 1 - a) + h k * q k k →
      ∃ b, q k j ≤ b ∧ b * (q k j - q j j) * ⟪p j, p j⟫ ≤ q k k * (q j k - q k k) * ⟪p k, p k⟫ := fun a a0 a1 a2 gj gk gh => by
    have K := quad_right hp S hh hr hN hij hjk hik a0 a1 a2 gj gk gh (low.trans_le (mul_le_mul_of_nonneg_right (by linarith) Wj.le))
    exact ⟨q k i + q k j - 1 - a, by linarith, by linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ q k i - q j i) a0.le) Wi.le]⟩
  rcases le_or_gt (c i * (∑ m, q k m - 1)) (q k i - 1) with C | C
  · -- the piercing direction
    have F0 : ∀ F : Fin 3 → ℝ, ∑ m, F m * q i m = 1 → (∑ m, q i m - 1) * (F i * (c i * (∑ m, q k m - 1)) + F j * (q k i + q k j - 1 - c i * (∑ m, q k m - 1)) + F k * q k k) =
        (∑ m, q k m - 1) * ((1 - F k) * (q i k - c k * (∑ m, q i m - 1)) + (1 - F j) * (q i j - (1 - c k - c i) * (∑ m, q i m - 1))) := fun F hF => by
      rw [← plane_value S hik.symm hij hjk.symm hF, ← dk, sk]
      have : q k i + q k j - 1 = (1 - c k) * (q k i + q k j + q k k - 1) := by rw [sk] at dk; linarith
      rw [this]; ring
    have g1 := sub_pos.2 (S.off k i hik.symm)
    have g2 : 0 < q i j - (1 - c k - c i) * (∑ m, q i m - 1) := by linarith [mul_pos (S.c_pos k) Ri]
    have pos : ∀ F : Fin 3 → ℝ, ∑ m, F m * q i m = 1 → 0 < (1 - F k) * (q i k - c k * (∑ m, q i m - 1)) + (1 - F j) * (q i j - (1 - c k - c i) * (∑ m, q i m - 1)) →
        0 < F i * (c i * (∑ m, q k m - 1)) + F j * (q k i + q k j - 1 - c i * (∑ m, q k m - 1)) + F k * q k k := fun F hF hp => pos_of_mul_pos_right ((F0 F hF).symm ▸ mul_pos Rk hp) Ri.le
    have k1 := pos (n j) (S.face j i hij.symm).2 (by rw [S.one, sub_self, zero_mul, add_zero]; exact mul_pos (sub_pos.2 (S.face j k hjk).1) g1)
    have k2 := pos (n k) (S.face k i hik.symm).2 (by rw [S.one, sub_self, zero_mul, zero_add]; exact mul_pos (sub_pos.2 (S.face k j hjk.symm).1) g2)
    have k3 := pos h (hh i).2 (add_pos (mul_pos (sub_pos.2 (hh k).1) g1) (mul_pos (sub_pos.2 (hh j).1) g2))
    rw [S.one] at k1 k2
    exact finish _ (mul_pos (S.c_pos i) Rk) C le_rfl (by linarith) (by linarith) k3
  · -- the direction from `p i` to `A k`
    have N : 0 ≤ (q k i - 1) * n k i + q k j * n k j + q k k := g.resolve_right fun g => by
      have K := mul_lt_mul_of_pos_right C Ri
      have : c i * (∑ m, q k m - 1) * (∑ m, q i m - 1) = q i i * (∑ m, q k m - 1) := by rw [← di]; ring
      rw [this, si, sk] at K
      linarith
    have e1 := (S.face j k hjk).2
    have e2 := (hh k).2
    rw [sum_three hij hjk hik fun m => n j m * q k m, S.one] at e1
    rw [sum_three hij hjk hik fun m => h m * q k m] at e2
    exact finish _ (sub_pos.2 r1) le_rfl C.le (by linarith [(S.face j i hij.symm).1]) (by linarith) (by linarith [(hh i).1])

end Views

/-! ## From the solid to the numbers -/

section Solid

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

variable {q n : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {w t : ℝ}

/-- **From the solid to the numbers.** -/
theorem facts (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) (g : Guard q n h i j k)
    (hw : ⟪p i, p i⟫ = w * ⟪p j, p j⟫) (ht : ⟪p k, p k⟫ = t * ⟪p j, p j⟫) :
    Facts (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) w t (n i j) (n i k) (n j i) (n j k) (n k i) (n k j) (h i) (h j) (h k) := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have w0 : 0 < w := pos_of_mul_pos_left (hw ▸ real_inner_self_pos.2 (hp.ne_zero i)) Wj.le
  have t0 : 0 < t := pos_of_mul_pos_left (ht ▸ real_inner_self_pos.2 (hp.ne_zero k)) Wj.le
  have xij := B i j hij (.inl hik)
  have xik := B i k hik (.inl hik)
  have xji := B j i hij.symm (.inl hjk)
  have xjk := B j k hjk (.inl hjk)
  have xkj := B k j hjk.symm (.inr hij.symm)
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have Ri := Shape.R_pos S i
  have di := S.diag i
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have X0 : 0 < q i j + q i k - 1 := by linarith [mul_lt_mul_of_pos_right (by linarith : c i < 1) Ri]
  have r12 := row_right hp S hr hN hij.symm hik hjk (.inl xij.le) xji.le
  have r10 := row_right hp S hr hN hjk hik.symm hij.symm (.inl xkj.le) xjk.le
  have r01 := fun g => row_right hp S hr hN hik hjk.symm hij (.inr g) xik.le
  have fe : ∀ a b, a ≠ b → n a i * q b i + n a j * q b j + n a k * q b k = 1 := fun a b hab => by
    rw [← sum_three hij hjk hik fun m => n a m * q b m]; exact (S.face a b hab).2
  have he : ∀ a, h i * q a i + h j * q a j + h k * q a k = 1 := fun a => by
    rw [← sum_three hij hjk hik fun m => h m * q a m]; exact (hh a).2
  have oi := S.one i
  have oj := S.one j
  have ok := S.one k
  rw [si, sj, ht] at r12
  rw [sj, sk, hw] at r10
  rw [si, sk, hw] at r01
  have P12 : q j j * (q i i + (q i j + q i k - 1)) ≤ t * ((q i j + q i k - 1) * (q j i + q j k - 1) - q i i * q j j) := le_of_mul_le_mul_right (by linarith) Wj
  refine {
    d0 := S.pos i i, x0 := S.pos i j, y0 := S.pos i k, e0 := S.pos j j, z0 := S.pos j k, s0 := S.pos k j, h0 := S.pos k k, w0 := w0, t0 := t0, r1 := q1, x1 := xij, y1 := xik, p1 := xji, z1 := xjk, s1 := xkj,
    da := by linarith [alt i j hij], db := by linarith [alt i k hik], ep := by linarith [alt j i hij.symm], hv := by linarith [alt k j hjk.symm],
    XY := ?_, X0 := X0, m01 := minor S hij, m02 := minor S hik, m12 := minor S hjk,
    ij := by linarith [fe i j hij, congrArg (· * q j i) oi], ik := by linarith [fe i k hik, congrArg (· * q k i) oi], ji := by linarith [fe j i hij.symm, congrArg (· * q i j) oj],
    jk := by linarith [fe j k hjk, congrArg (· * q k j) oj], ki := by linarith [fe k i hik.symm, congrArg (· * q i k) ok], kj := by linarith [fe k j hjk.symm, congrArg (· * q j k) ok],
    nik1 := (S.face i k hik).1, nji1 := (S.face j i hij.symm).1, nkj1 := (S.face k j hjk.symm).1, H1 := by linarith [he i], H2 := by linarith [he j], H3 := by linarith [he k], det := det_pos S hh hij hjk hik,
    P12 := P12, P10 := le_of_mul_le_mul_right (by linarith) Wj, P01 := fun g => le_of_mul_le_mul_right (by linarith [r01 (by linarith)]) Wj, pent := fun low => ?_, vj := fun g up => ?_, vk := fun g up => ?_, ck := fun u u0 g l => ?_, cj := fun g l1 l2 => ?_ }
  · have := pos_of_mul_pos_right ((mul_pos (S.pos j j) (by linarith [S.pos i i] : 0 < q i i + (q i j + q i k - 1))).trans_le P12) t0.le
    linarith
  · obtain ⟨b, sb, K⟩ := compare hp S hh hr hN hij hjk hik q1 xik.le xji.le (alt j k hjk) g (by rw [ht]; linarith [mul_lt_mul_of_pos_right low Wj])
    rw [ht] at K
    exact weaken (S.pos k k) (S.pos k j) t0 sb (minor S hjk) (le_of_mul_le_mul_right (by linarith) Wj)
  · by_contra! C
    have k := vertex_right hp S hh hr hN hjk hik.symm hij.symm xji (by rw [mul_comm (n j k)]; linarith) (by rw [hw, ht]; linarith [mul_pos (sub_pos.2 C) Wj])
    rw [hw, ht] at k
    linarith [mul_pos up Wj]
  · by_contra! C
    have k := vertex_right hp S hh hr hN hik.symm hij hjk.symm xkj (by linarith) (by rw [hw, ht]; linarith [mul_pos (sub_pos.2 C) Wj])
    rw [hw, ht] at k
    linarith [mul_pos up Wj]
  · by_contra! C
    refine close_right hp S hh hr hN hjk hik.symm hij.symm u0 (C.trans (S.face i k hik).1).le ?_ (fun e => ?_) g ?_ (.inl C)
    · linarith [mul_pos u0 (S.pos k k), S.pos k j]
    · linarith [C, (S.face i k hik).1]
    · rw [hw, ht]; linarith [mul_lt_mul_of_pos_right l Wj]
  · by_contra! C
    refine close_right hp S hh hr hN hjk.symm hij.symm hik.symm one_pos le_rfl ?_ (fun _ => ?_) (by rwa [one_mul]) ?_ (.inr ⟨xjk, ?_, by rwa [one_mul]⟩)
    · linarith [alt j i hij.symm, S.pos j k]
    · linarith [S.pos k j]
    · rw [hw]; linarith [mul_lt_mul_of_pos_right l1 Wj]
    · rw [hw]; linarith [mul_lt_mul_of_pos_right l2 Wj]

/-- **The view from `p j` to `A i`.** -/
theorem heights (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) (g : Guard q n h i j k) :
    (1 - q i j) * q k j * ⟪p j, p j⟫ < q i k * q k k * ⟪p k, p k⟫ + q i i * (q k i - 1) * ⟪p i, p i⟫ ∧
      q i k * (q i k - q k k) * ⟪p k, p k⟫ ≤ q i i * (q k i - q i i) * ⟪p i, p i⟫ + (1 - q i j) * (q i j - q k j) * ⟪p j, p j⟫ := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨w, hw⟩ : ∃ w, ⟪p i, p i⟫ = w * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  obtain ⟨t, ht⟩ : ∃ t, ⟪p k, p k⟫ = t * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  have F := facts hp S hh hr hN hij hjk hik q1 B alt g hw ht
  have U : (1 - q i j) * q k j * ⟪p j, p j⟫ < q i k * q k k * ⟪p k, p k⟫ + q i i * (q k i - 1) * ⟪p i, p i⟫ := by
    rw [hw, ht]; linarith [mul_lt_mul_of_pos_right F.up Wj]
  refine ⟨U, ?_⟩
  have g' : 0 ≤ q i i + n i k * q i k + n i j * (q i j - 1) := by
    linarith [mul_pos F.nik_pos F.y0, mul_pos_of_neg_of_neg F.nij_neg (sub_neg.2 F.x1), F.d0]
  linarith [vertex_right hp S hh hr hN hik hjk.symm hij F.x1 g' (by linarith)]

/-- `heights` with inner products. -/
theorem heights_inner (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) (g : Guard q n h i j k) :
    ⟪p i, ∑ m, q i m • p m - p j⟫ < ⟪∑ m, q k m • p m, ∑ m, q i m • p m - p j⟫ ∧ ⟪∑ m, q i m • p m, ∑ m, q i m • p m - p j⟫ ≤ ⟪∑ m, q k m • p m, ∑ m, q i m • p m - p j⟫ := by
  obtain ⟨U, V⟩ := heights hp S hh hr hN hij hjk hik q1 B alt g
  have ev : ∑ m, q i m • p m - p j = q i i • p i + (q i j - 1) • p j + q i k • p k := by rw [sum_vec hij hjk hik fun m => q i m • p m]; module
  have A : ∀ l, ⟪∑ m, q l m • p m, ∑ m, q i m • p m - p j⟫ = q l i * q i i * ⟪p i, p i⟫ + q l j * (q i j - 1) * ⟪p j, p j⟫ + q l k * q i k * ⟪p k, p k⟫ := fun l => by
    rw [ev, sum_vec hij hjk hik fun m => q l m • p m, value hr hij hjk hik]
  have h1 : ⟪p i, ∑ m, q i m • p m - p j⟫ = q i i * ⟪p i, p i⟫ := by rw [ev]; exact (right_three hr hij hjk hik _ _ _).1
  rw [A, A, h1]
  constructor <;> linarith

/-- **A coefficient equal to one**: two more inequalities. The second guard is true. -/
theorem of_eq_one (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q k i = 1) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) (v1 : 0 < q k k + q k j * n k j) : q i i < 1 ∧ q k k < q i k := by
  have he : h i * q k i + h j * q k j + h k * q k k = 1 := by rw [← sum_three hij hjk hik fun m => h m * q k m]; exact (hh k).2
  have eZ : q k i + q k j - 1 = q k j := by rw [q1]; ring
  have v1' : 0 < q k k + (q k i + q k j - 1) * n k j := by rw [eZ]; exact v1
  have v2 : 0 < (q k i + q k j - 1) * h j + q k k * h k := by rw [eZ]; rw [q1] at he; linarith [(hh i).1]
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨w, hw⟩ : ∃ w, ⟪p i, p i⟫ = w * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  obtain ⟨t, ht⟩ : ∃ t, ⟪p k, p k⟫ = t * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  have F := facts hp S hh hr hN hij hjk hik q1.ge B alt (.inl ⟨v1', v2⟩) hw ht
  obtain ⟨-, V⟩ := heights hp S hh hr hN hij hjk hik q1.ge B alt (.inl ⟨v1', v2⟩)
  have U := F.up
  have cj := S.c_pos j
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have Ri := Shape.R_pos S i
  have Rk := Shape.R_pos S k
  have di := S.diag i
  have dj := S.diag j
  have dk := S.diag k
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  rw [si] at di Ri
  rw [sj] at dj
  rw [sk, q1] at dk Rk
  have r21 := row_right hp S hr hN hik.symm hij hjk.symm (.inl (B i k hik (.inl hik)).le) q1.le
  rw [si, sk, ht, q1] at r21
  have P21 : q k k * t * (q i i + (q i j + q i k - 1)) ≤ (q i j + q i k - 1) * q k j - q i i * q k k := le_of_mul_le_mul_right (by linarith) Wj
  obtain ⟨f, hf⟩ : ∃ f, f = 1 - c i - c k := ⟨_, rfl⟩
  have ef : f * ((q i i + (q i j + q i k - 1)) * (q k k + q k j)) = (q i j + q i k - 1) * q k j - q i i * q k k := by
    rw [hf]; linear_combination (-(q k k + q k j)) * di - (q i i + (q i j + q i k - 1)) * dk
  have R1 : 0 < q i i + (q i j + q i k - 1) := by linarith
  have R2 : 0 < q k k + q k j := by linarith
  have m : q i i * q k k < (q i j + q i k - 1) * q k j := by linarith [mul_pos (mul_pos F.h0 F.t0) R1]
  rw [hw, ht, q1] at V
  constructor
  · rw [q1, sub_self, mul_zero, add_zero] at U
    exact d_lt_one F.x1 F.d0 F.h0 F.y0 F.s0 F.s1 F.w0 F.X0 m U (le_of_mul_le_mul_right (by linarith) Wj)
  · have f0 : 0 < f := by linarith
    have P : t * q k k ≤ f * (q k k + q k j) := by
      refine le_of_mul_le_mul_left (a := q i i + (q i j + q i k - 1)) ?_ R1
      linarith
    have low : t * q k k < q k j := by
      refine lt_of_mul_lt_mul_left (a := q i i + (q i j + q i k - 1)) ?_ R1.le
      linarith [mul_pos F.d0 F.h0, mul_pos F.d0 F.s0]
    have b := F.pent low
    refine h_lt_y F.d0 F.e0 F.z1 F.p1 F.x1 F.y1 F.s0 F.h0 F.t0 F.db F.X0 F.m12 f0 ef ?_ P b
    have := mul_le_mul_of_nonneg_right (by linarith : c j ≤ f) (Shape.R_pos S j).le
    rw [sj] at this
    linarith

end Solid

/-! ## The statements -/

section Statements

open MinimalityExtra.LargeCoordinates

theorem _root_.MinimalityExtra.viewWithFiveCornersAtALargeCoefficientIsLocallyRupert : ViewWithFiveCornersAtALargeCoefficientIsLocallyRupert := by
  intro p q b c H i j k hp S hH hij hjk hik q1 v1 v2 A u p1 p2 p3
  exact pentagon hp (shape_of S) hH hij hjk hik q1 v1 v2 rfl p1 p2 p3

theorem _root_.MinimalityExtra.heightsInTheViewWithFiveCorners : HeightsInTheViewWithFiveCorners := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 alt v1 v2 hN low
  exact pentagon_right hp (shape_of S) hH hr hN hij hjk hik q1 alt v1 v2 low

theorem _root_.MinimalityExtra.heightsForOneLargeCoefficientAtARightAngledTip : HeightsForOneLargeCoefficientAtARightAngledTip := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 B alt g hN
  exact heights_inner hp (shape_of S) hH hr hN hij hjk hik q1 B alt g

theorem _root_.MinimalityExtra.boundsForACoefficientOneAtARightAngledTip : BoundsForACoefficientOneAtARightAngledTip := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 B alt v1 hN
  exact of_eq_one hp (shape_of S) hH hr hN hij hjk hik q1 B alt v1

/-! ## Examples -/

/-- Checks `HasFacesAroundTheTip` for numbers. -/
local macro "faces" s:ident : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [$s:ident, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [$s:ident])
  | (fin_cases i <;> norm_num [$s:ident, Fin.sum_univ_three])))

/-- One coefficient is larger than one. -/
noncomputable def larger : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 3 / 4], ![3 / 4, 1 / 4, 3 / 4], ![5 / 4, 3 / 4, 1 / 4]]

theorem larger_faces : HasFacesAroundTheTip larger ![![1, -(1 / 2), 1 / 2], ![1 / 7, 1, 2 / 7], ![1 / 4, 1 / 4, 1]] ![1 / 3, 1 / 3, 1 / 5] := by faces larger

theorem larger_top (l : Fin 3) : (![2 / 5, 2 / 5, 4 / 5] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![2 / 5, 2 / 5, 4 / 5] : Fin 3 → ℝ) m * larger l m = 1 := by
  fin_cases l <;> norm_num [larger, Fin.sum_univ_three]

/-- An example for `viewWithFiveCornersAtALargeCoefficientIsLocallyRupert`: three perpendicular edges of the same length. -/
theorem larger_isLocallyRupert {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then 1 else 0) : IsLocallyRupert (tipAndTwoTriangles p larger) := by
  refine viewWithFiveCornersAtALargeCoefficientIsLocallyRupert p larger _ _ _ 0 1 2 hp larger_faces larger_top (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ (.inl ?_)
  · norm_num [larger]
  · norm_num [larger]
  · norm_num [larger]
  all_goals
    simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr]
    norm_num [larger]

/-- The matrix `larger` satisfies all conditions of `heightsForOneLargeCoefficientAtARightAngledTip` on the coefficients. -/
theorem larger_heights {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p larger)) :
    ⟪p 0, ∑ m, larger 0 m • p m - p 1⟫ < ⟪∑ m, larger 2 m • p m, ∑ m, larger 0 m • p m - p 1⟫ ∧ ⟪∑ m, larger 0 m • p m, ∑ m, larger 0 m • p m - p 1⟫ ≤ ⟪∑ m, larger 2 m • p m, ∑ m, larger 0 m • p m - p 1⟫ := by
  refine heightsForOneLargeCoefficientAtARightAngledTip p larger _ _ _ 0 1 2 hp larger_faces larger_top hr (by decide) (by decide) (by decide) ?_ ?_ ?_ (.inl ⟨?_, ?_⟩) hN
  · norm_num [larger]
  · intro l m h h'; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [larger]; done) | (norm_num at h')
  · intro l m h; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [larger]
  · norm_num [larger]
  · norm_num [larger]

/-- One coefficient is equal to one. -/
noncomputable def equal : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 3 / 4], ![3 / 4, 1 / 4, 3 / 4], ![1, 3 / 4, 1 / 4]]

theorem equal_faces : HasFacesAroundTheTip equal ![![1, -(1 / 8), 3 / 8], ![2 / 11, 1, 3 / 11], ![1 / 4, 1 / 4, 1]] ![1 / 3, 1 / 3, 1 / 4] := by faces equal

/-- The matrix `equal` satisfies all conditions of `boundsForACoefficientOneAtARightAngledTip` on the coefficients. -/
theorem equal_conditions : (∀ l, (![8 / 17, 8 / 17, 12 / 17] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![8 / 17, 8 / 17, 12 / 17] : Fin 3 → ℝ) m * equal l m = 1) ∧ equal 2 0 = 1 ∧ (∀ l m, l ≠ m → l ≠ 2 ∨ m ≠ 0 → equal l m < 1) ∧ (∀ l m, l ≠ m → 1 ≤ equal l l + equal l m) ∧
    0 < equal 2 2 + equal 2 1 * (1 / 4) := by
  refine ⟨fun l => ?_, by norm_num [equal], fun l m h h' => ?_, fun l m h => ?_, by norm_num [equal]⟩
  · fin_cases l <;> norm_num [equal, Fin.sum_univ_three]
  · fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [equal]; done) | (norm_num at h')
  · fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [equal]

/-- An instance of `Facts`. -/
example : Facts (1 / 12) (11 / 12) (11 / 12) (11 / 12) (1 / 2) (5 / 6) 1 (1 / 2) (1 / 2) 4 (27 / 20) (-(1 / 4)) (1 / 4) (10 / 21) (1 / 21) (16 / 115) (9 / 115) (10 / 21) (13 / 14) (5 / 42) := by
  constructor <;> first
  | (norm_num; done)
  | (intro u u0 h1 h2; linarith)

/-- An instance of the hypotheses of `h_lt_y`. -/
example : ∃ d x y p e z s h t f : ℝ, 0 < d ∧ 0 < e ∧ z < 1 ∧ p < 1 ∧ x < 1 ∧ y < 1 ∧ 0 < s ∧ 0 < h ∧ 0 < t ∧ 1 - y ≤ d ∧ 0 < x + y - 1 ∧ e * h < z * s ∧ 0 < f ∧ f * ((d + (x + y - 1)) * (h + s)) = (x + y - 1) * s - d * h ∧
    e ≤ f * (e + (p + z - 1)) ∧ t * h ≤ f * (h + s) ∧ s * (s - e) ≤ t * h * (z - h) :=
  ⟨1 / 12, 11 / 12, 11 / 12, 11 / 12, 1 / 2, 5 / 6, 1 / 2, 1 / 2, 27 / 40, 9 / 22, by norm_num⟩

end Statements

end MinimalityExtra.OneLargeCoefficient
