module

public import MinimalityExtra.OneCloseOuterFace
public import MinimalityExtra.LinearMotionInACell

/-!
# A tetrahedron with three caps and one close outer face: nine inequalities for the linear motion

Proofs of `TricappedWithCapBehindAParallelPlaneIsLocallyRupert` and `TricappedWithNineInequalitiesIsLocallyRupert`. The notation is that of `MinimalityExtra.OneCloseOuterFace` and `MinimalityExtra.LinearMotionInACell`: The numbers of the caps are `d` and `b`, and `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`. Then `L` and `M` are the caps `5` and `6`.

* `Shape`: Inequalities between `al = b₁₃/d₁`, `be = b₁₂/d₁`, `e = 1/d₁`, `b = d₂`, `v = 1/b₂₁`, `κ = b₂₃/b₂₁`, `z = d₃/b₃₁`. `Rows`: Inequalities between the products of `l`, `m`, `w`, `h L`, `n M`, where `h` and `n` are the positive factors that remove the denominators. `rows_example`: An example for both.
* `Rows.rule`: The rule `b₂₃/b₂₁ ≤ (1 - d₁ + b₁₂)/d₁`. Then `Rows.foot_ge`: The product of `m` with the cap `5` is large. `Rows.foot_le`, `Rows.foot_lt`, `Rows.cap_ge`: The product of `m` with the cap `6` is between two bounds. `Rows.near`: Their combination, an inequality without products.
* `Rows.rise`, `Rows.rise'`: The cap `6` against the corner `1` in the view of the motion. `Rows.cap5`: The caps `5` and `6` against the side `25`.
* `Rows.corner1`, `Rows.hub`, `Rows.side25`: The same for the velocities.
* `Scaled`, `Scaled.first`, `Scaled.second`: Inequalities in the numbers of the caps. `Rows.speed5`: The speed of the cap `5` to the right, against its distance from the side `25`.
* `shape_of`, `rows_of`: The inequalities are true for a solid that is not locally Rupert. `inv_le`: `1 ≤ d₁`. This is used for the inequalities with the cap `5` only.
* `Ten`, `Ten.seventeen`, `isLocallyRupert_of_thirteen`, `isLocallyRupert_of_ten`, `Nine`, `isLocallyRupert_of_nine`: Fewer inequalities. `isLocallyRupert_of_nine'`: One rotation for all shapes.
* `exP`, `exS_nine`, `exW_plane`, `exW_nine`: Examples.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.NineInequalities

/-! ### Numbers -/

/-- Inequalities between the numbers of the caps. -/
structure Shape (al be e b v κ z : ℝ) : Prop where
  al0 : 0 < al
  al1 : al < 1
  s0 : 0 < e - 1 + al
  b1 : 1 ≤ b
  v0 : 0 < v
  κ0 : 0 < κ
  κu : κ ≤ b * v
  ube : b * v < be
  be1 : be ≤ 1
  similar : b * e * (1 - b * v + κ) ≤ b * v * (b * v - (1 - al))
  z0 : 0 < z
  zal : z < al
  zs : z * (b * v) ≤ κ * (e - 1 + al)
  fold : 1 - b * v ≤ z

/-- Inequalities between the products. -/
structure Rows (al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw : ℝ) : Prop where
  en : n = 1 - b * v + κ + v
  eh : h = be + (e - 1 + al)
  ey : lm = al * mw + y * mm
  eLl : Ll = -ll + be * lm + al * lw
  eLm : Lm = -lm + be * mm + al * mw
  eLw : Lw = -lw + be * mw + al * ww
  eMl : Ml = ll - b * v * lm + κ * lw
  eMm : Mm = lm - b * v * mm + κ * mw
  eMw : Mw = lw - b * v * mw + κ * ww
  mw0 : 0 < mw
  mm0 : 0 < mm
  mwlw : mw < lw
  lwlm : lw < lm
  lwww : lw < ww
  third : 0 ≤ Ll + b * e * Lm + (e - 1 - b * e) * Lw
  foot : Lm ≤ Lw
  edge : h * mw ≤ Lw
  angle : 0 ≤ Ml - al * Mw - y * Mm
  low : Mw ≤ n * lw
  side : Ml ≤ Mw
  second : 0 ≤ κ * (Ml - n * lw) + al * (b * v) * (Mm - n * mw) - al * κ * (Mw - n * ww)
  first1 : 0 ≤ (ll - b * v * lm - z * lw) - (lw - b * v * mw - z * ww)
  first2 : lm ≤ b * v * mm + z * mw
  caps : h * Mw ≤ n * Lw
  level : (b - 1) * y ≤ b * (1 - al)

variable {al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw : ℝ}

/-- An example for `Shape` and `Rows`. The slacks are not all zero, and the products are not those of a known solid. -/
theorem rows_example : Shape (5 / 6) 1 1 1 (5 / 6) (1 / 4) (1 / 4) ∧ Rows (5 / 6) 1 1 1 (5 / 6) (1 / 4) (1 / 4) (3 / 4) (5 / 4) (11 / 6) (17 / 2) (25 / 3) (7 / 4) 10 1 5 (31 / 24) (5 / 2) (41 / 12) (287 / 144) (1 / 4) (13 / 6) := by
  constructor <;> constructor <;> norm_num

theorem Shape.b0 (S : Shape al be e b v κ z) : 0 < b := one_pos.trans_le S.b1
theorem Shape.e0 (S : Shape al be e b v κ z) : 0 < e := by linarith [S.s0, S.al1]
theorem Shape.u0 (S : Shape al be e b v κ z) : 0 < b * v := mul_pos S.b0 S.v0

theorem Rows.y0 (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : 0 < y := by
  refine pos_of_mul_pos_left (b := mm) ?_ R.mm0.le
  linarith [R.ey, mul_pos (sub_pos.2 S.al1) R.mw0, R.mwlw, R.lwlm]

theorem Rows.yu (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : y < b * v := by
  refine lt_of_mul_lt_mul_right (a := mm) ?_ R.mm0.le
  linarith [R.ey, mul_pos (sub_pos.2 S.zal) R.mw0, R.first2]

theorem Shape.rk (S : Shape al be e b v κ z) (en : n = 1 - b * v + κ + v) : be - b * v + κ < n := by linarith [S.be1, S.v0]

/-- **The rule for the numbers.** -/
theorem Rows.rule (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : κ ≤ be + e - 1 := by
  by_contra! k
  have y0 := R.y0 S
  have yu := R.yu S
  have p1 := mul_pos (mul_pos (add_pos S.s0 y0) (sub_pos.2 k)) R.mw0
  have p2 := mul_nonneg (add_pos (mul_pos S.b0 S.e0) y0).le (sub_nonneg.2 R.foot)
  have p3 := mul_nonneg (show 0 ≤ κ + 1 - e - y by linarith [S.ube]) (sub_nonneg.2 R.edge)
  have h1 := R.third
  have h2 := R.angle
  have id : (e - 1 + al + y) * (be + e - 1 - κ) * mw = (Ll + b * e * Lm + (e - 1 - b * e) * Lw) + (b * e + y) * (Lw - Lm) + (Ml - al * Mw - y * Mm) + (κ + 1 - e - y) * (Lw - h * mw) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The cap `5` against the corner `2`. -/
theorem Rows.foot_ge (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : (al + κ) * mw ≤ Lm := by
  have p0 := mul_nonneg (sub_nonneg.2 S.b1) S.e0.le
  have p1 := mul_nonneg (mul_nonneg (add_nonneg (sub_pos.2 S.al1).le p0) (sub_nonneg.2 (R.rule S))) R.mw0.le
  have p2 := mul_nonneg (add_nonneg (add_pos one_pos S.κ0).le p0) (sub_nonneg.2 R.edge)
  have h1 := R.third
  have h2 := R.angle
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := b * e + y) ?_ (add_pos (mul_pos S.b0 S.e0) (R.y0 S)))
  have id : (b * e + y) * (Lm - (al + κ) * mw) = (1 - al + (b - 1) * e) * (be + e - 1 - κ) * mw + (1 + κ + (b - 1) * e) * (Lw - h * mw) + (Ml - al * Mw - y * Mm) + (Ll + b * e * Lm + (e - 1 - b * e) * Lw) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The cap `6` is not far from the hub in the direction of `2`. -/
theorem Rows.foot_le (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : (be - y) * Mm ≤ (be - b * v) * ((al + κ) * mw) := by
  have p := mul_nonneg (sub_pos.2 (R.yu S)).le (sub_nonneg.2 (R.foot_ge S))
  have id : (be - y) * Mm = (be - b * v) * ((al + κ) * mw) - (b * v - y) * (Lm - (al + κ) * mw) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The cap `6` is lower than `2` in the direction of `2`. -/
theorem Rows.foot_lt (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : Mm < n * mm := by
  have r := S.rk R.en
  have yb := (R.yu S).trans S.ube
  have K0 := add_pos S.al0 S.κ0
  have p1 := mul_pos (mul_pos (show 0 < n - (be - b * v) by linarith [S.κ0]) K0) R.mw0
  have p2 := mul_nonneg (show 0 ≤ n + b * v - y by linarith [S.κ0, S.ube, R.yu S]) (sub_nonneg.2 (R.foot_ge S))
  refine sub_pos.1 (pos_of_mul_pos_right (a := be - y) ?_ (sub_pos.2 yb).le)
  have id : (be - y) * (n * mm - Mm) = (n - (be - b * v)) * (al + κ) * mw + (n + b * v - y) * (Lm - (al + κ) * mw) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The cap `6` against `2` and `3`. -/
theorem Rows.cap_ge (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : (b - 1) * (n * lw) ≤ b * Mm := by
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have p1 := mul_nonneg (add_nonneg (mul_nonneg S.κ0.le (sub_pos.2 S.al1).le) (mul_pos S.al0 n0).le) (sub_nonneg.2 R.low)
  have p2 := mul_nonneg S.κ0.le (sub_nonneg.2 R.side)
  have h1 := R.second
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := al * v) ?_ (mul_pos S.al0 S.v0))
  have id : al * v * (b * Mm - (b - 1) * (n * lw)) = (κ * (Ml - n * lw) + al * (b * v) * (Mm - n * mw) - al * κ * (Mw - n * ww)) + (κ * (1 - al) + al * n) * (n * lw - Mw) + κ * (Mw - Ml) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The shape and the three products: `b₂` is close to `1`, or `n` is small. -/
theorem Rows.near (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) : (b - 1) * (n * (be - y)) ≤ b * ((be - b * v) * (al + κ)) := by
  have yb := (R.yu S).trans S.ube
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have p1 := mul_le_mul_of_nonneg_left (R.foot_le S) S.b0.le
  have p2 := mul_le_mul_of_nonneg_left (R.cap_ge S) (sub_pos.2 yb).le
  have p3 := mul_nonneg (mul_nonneg (sub_nonneg.2 S.b1) (mul_pos n0 (sub_pos.2 yb)).le) (sub_pos.2 R.mwlw).le
  refine le_of_mul_le_mul_right (a := mw) ?_ R.mw0
  linarith

/-- The height of the cap `6` above the corner `1`, in the view of the motion. -/
theorem Rows.rise (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) :
    0 < b * v / 2 * Mm + Mw - Ml - n * (b * v / 2 * lm + lw - ll) := by
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have kz := add_pos S.κ0 S.z0
  have t0 := sub_pos.2 S.al1
  have p1 := mul_pos (mul_pos (mul_pos S.al0 kz) (mul_pos S.u0 n0)) (sub_pos.2 (R.mwlw.trans R.lwlm))
  have p2 := mul_nonneg kz.le R.second
  have p3 := mul_nonneg (mul_pos (mul_pos S.al0 S.κ0) n0).le R.first1
  have p4 := mul_nonneg (mul_pos (mul_pos S.κ0 t0) kz).le (sub_nonneg.2 R.low)
  have c1 := mul_pos (mul_pos t0 S.κ0) kz
  have c2 := mul_nonneg (sub_nonneg.2 S.b1) S.v0.le
  have c3 := mul_nonneg (mul_pos S.al0 S.κ0).le (show 0 ≤ (b - 1) * v + 1 - z by linarith [S.zal, S.al1])
  have c4 := mul_nonneg (mul_pos S.al0 S.z0).le c2
  have p5 := mul_nonneg (show 0 ≤ (1 - al) * κ * (κ + z) + al * κ * ((b - 1) * v + 1 - z) + 2 * (al * z * ((b - 1) * v)) by linarith) (sub_nonneg.2 R.side)
  refine pos_of_mul_pos_right (a := 2 * al * (κ + z)) ?_ (mul_pos (mul_pos two_pos S.al0) kz).le
  have id : 2 * al * (κ + z) * (b * v / 2 * Mm + Mw - Ml - n * (b * v / 2 * lm + lw - ll)) =
      al * (κ + z) * (b * v * n) * (lm - mw) + (κ + z) * (κ * (Ml - n * lw) + al * (b * v) * (Mm - n * mw) - al * κ * (Mw - n * ww)) +
      al * κ * n * ((ll - b * v * lm - z * lw) - (lw - b * v * mw - z * ww)) + κ * (1 - al) * (κ + z) * (n * lw - Mw) +
      ((1 - al) * κ * (κ + z) + al * κ * ((b - 1) * v + 1 - z) + 2 * (al * z * ((b - 1) * v))) * (Mw - Ml) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The same for the second coordinate of the velocity. -/
theorem Rows.rise' (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) :
    0 ≤ b * v * (Mm - n * lm) + 2 * (b * v / 2 * Mm + Mw - Ml - n * (b * v / 2 * lm + lw - ll)) := by
  have t0 := sub_pos.2 S.al1
  have p1 := mul_nonneg (mul_pos t0 S.κ0).le (sub_nonneg.2 R.low)
  have p2 := mul_nonneg (add_nonneg (mul_nonneg (mul_pos S.al0 S.v0).le (sub_nonneg.2 S.b1)) (mul_pos t0 S.κ0).le) (sub_nonneg.2 R.side)
  have p3 := R.second
  refine nonneg_of_mul_nonneg_right (a := al) ?_ S.al0
  have id : al * (b * v * (Mm - n * lm) + 2 * (b * v / 2 * Mm + Mw - Ml - n * (b * v / 2 * lm + lw - ll))) =
      2 * (κ * (Ml - n * lw) + al * (b * v) * (Mm - n * mw) - al * κ * (Mw - n * ww)) + 2 * ((1 - al) * κ * (n * lw - Mw)) + 2 * ((al * v * (b - 1) + (1 - al) * κ) * (Mw - Ml)) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  linarith

/-- The inequality in the numbers of the caps for the cap `5` on the side `25`. -/
theorem Shape.speed (S : Shape al be e b v κ z) (e1 : e ≤ 1) (en : n = 1 - b * v + κ + v) (eh : h = be + (e - 1 + al)) {c ω : ℝ} (y0 : 0 < y) (yu : y < b * v) (ω0 : 0 ≤ ω) (hω : ω * (b * v) ≤ κ * (e - 1 + al)) (hc : c * (b * v) = 2 * (1 - ω * (b * v))) :
    0 < c ∧ 0 < c * (n * (be - y)) * (e - 1 + al + y) + (ω * (b * v) + c * (b * v - y)) * (n * (be - y) - h * (be - b * v)) := by
  have u0 := S.u0
  have s0 := S.s0
  have κ1 : κ < 1 := by linarith [S.κu, S.ube, S.be1]
  have s1 : e - 1 + al < 1 := by linarith [S.al1]
  have q1 := mul_pos (sub_pos.2 κ1) s0
  have w1 : 0 < 1 - ω * (b * v) := by linarith
  have c0 : 0 < c := pos_of_mul_pos_left (hc ▸ mul_pos two_pos w1) u0.le
  refine ⟨c0, ?_⟩
  have yb := sub_pos.2 (yu.trans S.ube)
  have k0 := sub_pos.2 S.ube
  have rk := S.rk en
  have h0 : 0 < h := by linarith
  -- the main step
  have R0 : 0 < 1 - b * v + κ := by linarith [S.ube, S.be1, S.κ0]
  have v1 : (1 - b * v + κ) * (e - 1 + al) ≤ v := by
    refine le_of_mul_le_mul_left (a := b) ?_ S.b0
    have a1 := mul_nonneg (mul_pos S.b0 R0).le (sub_pos.2 S.al1).le
    have a2 := mul_pos u0 (show 0 < 1 - b * v + (1 - al) by linarith [S.ube, S.be1, S.al1])
    linarith [S.similar]
  have g1 : -((1 + (e - 1 + al)) * (b * v - κ)) ≤ n - h := by linarith [S.be1]
  have g2 := mul_le_mul_of_nonneg_left g1 (mul_nonneg (mul_nonneg ω0 u0.le) u0.le)
  have uk := sub_nonneg.2 S.κu
  have g3 := mul_le_mul_of_nonneg_right hω (mul_nonneg u0.le (mul_nonneg (add_pos one_pos s0).le uk))
  have g4 : b * v - κ ≤ 1 - ω * (b * v) := by linarith [mul_nonneg S.κ0.le (sub_pos.2 s1).le, S.ube, S.be1]
  have g5 := mul_le_mul_of_nonneg_left g4 (mul_nonneg (mul_pos S.κ0 s0).le (mul_nonneg u0.le (add_pos one_pos s0).le))
  have g6 : (e - 1 + al) * (b * v * (1 + (e - 1 + al))) < 2 * (e - 1 + al + b * v) := by
    have a1 := mul_pos s0 (sub_pos.2 (show b * v < 1 by linarith [S.ube, S.be1]))
    have a2 := mul_pos (mul_pos s0 u0) (sub_pos.2 s1)
    linarith
  have g7 := mul_lt_mul_of_pos_left g6 (mul_pos S.κ0 w1)
  have W : 0 < c * (e - 1 + al + b * v) * κ + ω * (b * v) * (n - h) := by
    refine pos_of_mul_pos_left (b := b * v) ?_ u0.le
    have id : (c * (e - 1 + al + b * v) * κ + ω * (b * v) * (n - h)) * (b * v) = 2 * (1 - ω * (b * v)) * ((e - 1 + al + b * v) * κ) + ω * (b * v) * (b * v) * (n - h) := by
      linear_combination (e - 1 + al + b * v) * κ * hc
    linarith
  have t1 := mul_pos (mul_pos (mul_pos c0 (add_pos s0 u0)) (show 0 < n - (be - b * v) - κ by linarith)) yb
  have t2 := mul_pos (mul_pos c0 (mul_pos k0 k0)) (add_pos s0 y0)
  have t3 := mul_nonneg (mul_nonneg (mul_nonneg ω0 u0.le) h0.le) (sub_pos.2 yu).le
  have t4 := mul_pos yb W
  have id : c * (n * (be - y)) * (e - 1 + al + y) + (ω * (b * v) + c * (b * v - y)) * (n * (be - y) - h * (be - b * v)) =
      c * (e - 1 + al + b * v) * (n - (be - b * v) - κ) * (be - y) + c * ((be - b * v) * (be - b * v)) * (e - 1 + al + y) + ω * (b * v) * h * (b * v - y) + (be - y) * (c * (e - 1 + al + b * v) * κ + ω * (b * v) * (n - h)) := by
    subst eh; ring
  linarith

/-- **The cap `5` on the side `25`.** -/
theorem Rows.cap5 (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) (e1 : e ≤ 1) {c ω D : ℝ} (ω0 : 0 ≤ ω) (hω : ω * (b * v) ≤ κ * (e - 1 + al))
    (hc : c * (b * v) = 2 * (1 - ω * (b * v))) (D0 : 0 ≤ D) :
    h * (Mm + c * (b * v / 2 * Mm + Mw - Ml) + D * Mw) < n * (Lm + c * (b * v / 2 * Lm + Lw - Ll) + D * Lw) := by
  obtain ⟨c0, E⟩ := S.speed e1 R.en R.eh (R.y0 S) (R.yu S) ω0 hω hc
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have h0 : 0 < h := by linarith [R.eh, S.s0, S.u0, S.ube]
  have yb := sub_pos.2 ((R.yu S).trans S.ube)
  have uy := sub_pos.2 (R.yu S)
  have K0 := add_pos S.al0 S.κ0
  have ka : 0 ≤ ω * (b * v) + c * (b * v - y) := add_nonneg (mul_nonneg ω0 S.u0.le) (mul_pos c0 uy).le
  have p1 := mul_pos (mul_pos K0 R.mw0) E
  have p2 := mul_nonneg (mul_pos (mul_pos c0 K0) (mul_pos n0 yb)).le (sub_nonneg.2 R.edge)
  have p3 := mul_nonneg (mul_pos c0 (mul_pos (add_pos n0 h0) yb)).le R.angle
  have p4 := mul_nonneg (mul_nonneg ka (add_pos (mul_pos n0 yb) (mul_pos h0 uy)).le) (sub_nonneg.2 (R.foot_ge S))
  have p5 := mul_nonneg (mul_nonneg (add_nonneg D0 (mul_pos c0 (sub_pos.2 S.al1)).le) yb.le) (sub_nonneg.2 R.caps)
  refine sub_pos.1 (pos_of_mul_pos_right (a := be - y) ?_ yb.le)
  have id : (be - y) * (n * (Lm + c * (b * v / 2 * Lm + Lw - Ll) + D * Lw) - h * (Mm + c * (b * v / 2 * Mm + Mw - Ml) + D * Mw)) =
      (al + κ) * mw * (c * (n * (be - y)) * (e - 1 + al + y) + (ω * (b * v) + c * (b * v - y)) * (n * (be - y) - h * (be - b * v))) + c * (al + κ) * (n * (be - y)) * (Lw - h * mw) +
      c * ((n + h) * (be - y)) * (Ml - al * Mw - y * Mm) + (ω * (b * v) + c * (b * v - y)) * (n * (be - y) + h * (b * v - y)) * (Lm - (al + κ) * mw) + (D + c * (1 - al)) * (be - y) * (n * Lw - h * Mw) - (be - y) * (n * Lm - h * Mm) / 2 * (c * (b * v) - 2 * (1 - ω * (b * v))) := by
    obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
    subst en eh ey e1 e2 e3 e4 e5 e6; ring
  rw [hc, sub_self, mul_zero, sub_zero] at id
  linarith

/-! ### The motion -/

/-- **Two inequalities for the corner `1`.** Here `F` is `n` times the height of the cap `6` above the corner `1` in the view of the motion. The upper bound `Xl` is positive, and the corner `1` moves to the inner side of `61`. -/
theorem Rows.corner1 (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) {θ η c2 B X1 Y1 X6 Y6 : ℝ} (θ0 : 0 < θ) (η0 : 0 ≤ η) (hη : 0 < η ∨ 1 < b)
    (hc : c2 * (b * v) = 2 + η * (b * v)) (hB : B * (b * (1 + n)) = -2 * (b - 1)) (x1 : X1 = θ * (b * v / 2 * lm + lw - ll) - lw) (y1 : Y1 = lm + c2 * (b * v / 2 * lm + lw - ll))
    (x6 : n * X6 = θ * (b * v / 2 * Mm + Mw - Ml) - Mw) (y6 : n * Y6 = Mm + c2 * (b * v / 2 * Mm + Mw - Ml)) : 0 < X6 - X1 ∧ Y1 - Y6 < B * (X1 - X6) := by
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have F0 := R.rise S
  have J0 := R.rise' S
  have l0 := sub_nonneg.2 R.low
  obtain ⟨G, hG⟩ : ∃ G, G = b * v / 2 * Mm + Mw - Ml - n * (b * v / 2 * lm + lw - ll) := ⟨_, rfl⟩
  rw [← hG] at F0 J0
  have p1 := mul_pos θ0 F0
  have ex : n * (X6 - X1) = θ * G + (n * lw - Mw) := by rw [mul_sub, x6, x1, hG]; ring
  have b1n : 0 < b * (1 + n) := mul_pos S.b0 (by linarith)
  have B0 : B ≤ 0 := by
    by_contra! k
    linarith [mul_pos k b1n, S.b1]
  refine ⟨pos_of_mul_pos_right (a := n) (by rw [ex]; linarith) n0.le, sub_pos.1 (pos_of_mul_pos_right (a := n * (b * v)) ?_ (mul_pos n0 S.u0).le)⟩
  have id : n * (b * v) * (B * (X1 - X6) - (Y1 - Y6)) = (b * v * (Mm - n * lm) + 2 * G) + η * (b * v) * G + -B * (b * v) * (θ * G + (n * lw - Mw)) := by
    rw [← ex]
    have ey' : n * (Y6 - Y1) = (Mm - n * lm) + c2 * G := by rw [mul_sub, y6, y1, hG]; ring
    linear_combination (b * v) * ey' + G * hc
  have q1 := mul_nonneg (mul_nonneg η0 S.u0.le) F0.le
  have q2 := mul_nonneg (mul_nonneg (neg_nonneg.2 B0) S.u0.le) (add_pos_of_pos_of_nonneg p1 l0).le
  rw [id]
  rcases hη with k | k
  · linarith [mul_pos (mul_pos k S.u0) F0]
  · have B1 : 0 < -B := by
      by_contra! k'
      linarith [mul_nonpos_of_nonpos_of_nonneg k' b1n.le]
    linarith [mul_pos (mul_pos B1 S.u0) (add_pos_of_pos_of_nonneg p1 l0)]

/-- **The hub and the side `61`.** For every slope between `0` and `-B`, the hub is not on the outer side of the line with this slope through the moving cap `6`. -/
theorem Rows.hub (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) {θ η c2 B E X6 Y6 : ℝ} (θ0 : 0 < θ) (η0 : 0 ≤ η)
    (hc : c2 * (b * v) = 2 + η * (b * v)) (hB : B * (b * (1 + n)) = -2 * (b - 1)) (E0 : 0 ≤ E) (hE : B + E ≤ 0)
    (x6 : n * X6 = θ * (b * v / 2 * Mm + Mw - Ml) - Mw) (y6 : n * Y6 = Mm + c2 * (b * v / 2 * Mm + Mw - Ml)) : 0 ≤ Y6 + E * X6 := by
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have lw0 := R.mw0.trans R.mwlw
  have r0 := sub_nonneg.2 R.side
  have c := R.cap_ge S
  have m0 : 0 ≤ Mm := nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.2 S.b1) (mul_pos n0 lw0).le).trans c) S.b0
  have c20 : 0 < c2 := pos_of_mul_pos_left (by rw [hc]; linarith [mul_nonneg η0 S.u0.le]) S.u0.le
  -- the part with `E`
  have k1 : E * Mw ≤ 2 * Mm := by
    refine (mul_le_mul_of_nonneg_left R.low E0).trans ?_
    refine (mul_le_mul_of_nonneg_right (show E ≤ -B by linarith) (mul_pos n0 lw0).le).trans ?_
    refine le_of_mul_le_mul_left (a := b * (1 + n)) ?_ (mul_pos S.b0 (by linarith))
    have id : b * (1 + n) * (-B * (n * lw)) = 2 * ((b - 1) * (n * lw)) := by linear_combination (-(n * lw)) * hB
    linarith [mul_nonneg (mul_nonneg S.b0.le n0.le) m0]
  have k2 := mul_nonneg (add_pos_of_pos_of_nonneg c20 (mul_nonneg E0 θ0.le)).le r0
  have k3 := mul_nonneg (mul_nonneg (mul_nonneg E0 θ0.le) S.u0.le) m0
  have k4 := mul_nonneg (mul_nonneg η0 S.u0.le) m0
  refine nonneg_of_mul_nonneg_right (a := n) ?_ n0
  have id : n * (Y6 + E * X6) = 2 * Mm - E * Mw + η * (b * v) * Mm / 2 + E * θ * (b * v) * Mm / 2 + (c2 + E * θ) * (Mw - Ml) := by
    linear_combination y6 + E * x6 + Mm / 2 * hc
  linarith

/-- The cap `5` moves to the inner side of the side `25`, seen from the cap `6`. -/
theorem Rows.side25 (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) (e1 : e ≤ 1) {θ η c2 D X5 Y5 X6 Y6 : ℝ}
    (hc : c2 * (b * v) = 2 + η * (b * v)) (D0 : 0 ≤ D) (h1 : η ≤ D * θ) (h2 : (D * θ - η) * (b * v) ≤ 2 * (κ * (e - 1 + al)))
    (x5 : h * X5 = θ * (b * v / 2 * Lm + Lw - Ll) - Lw) (y5 : h * Y5 = Lm + c2 * (b * v / 2 * Lm + Lw - Ll))
    (x6 : n * X6 = θ * (b * v / 2 * Mm + Mw - Ml) - Mw) (y6 : n * Y6 = Mm + c2 * (b * v / 2 * Mm + Mw - Ml)) : 0 < Y5 - Y6 - D * (X5 - X6) := by
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have h0 : 0 < h := by linarith [R.eh, S.s0, S.u0, S.ube]
  have k := R.cap5 S e1 (c := c2 - D * θ) (ω := (D * θ - η) / 2) (D := D) (by linarith) (by linarith) (by linear_combination hc) D0
  refine pos_of_mul_pos_right (a := n * h) ((sub_pos.2 k).trans_eq ?_) (mul_pos n0 h0).le
  linear_combination (-n) * y5 + n * D * x5 + h * y6 - h * D * x6

/-! ### The cap `5` and the lower bound `X 6 - X 5` -/

/-- The numbers of the caps in units of `b * v`. Here `q = j + τ`, and `p`, `r'` are quotients that occur in the bounds. -/
structure Scaled (r w j τ p p' : ℝ) : Prop where
  r0 : 0 < r
  w0 : 0 < w
  w1 : w < 1
  j0 : 0 < j
  j1 : j ≤ 1
  τ0 : 0 < τ
  τ1 : τ ≤ 1
  jr : j ≤ r * τ
  rw : r + w ≤ 1 + j
  hp : p * (4 + (j + τ)) ≤ j + τ
  hp' : 4 * p' ≤ 1 - w
  p0' : 0 ≤ p'

theorem Shape.scaled (S : Shape al be e b v κ z) (e1 : e ≤ 1) (en : n = 1 - b * v + κ + v) (eh : h = be + (e - 1 + al)) {p p' : ℝ} (hp : p * h = be - b * v) (hp' : p' * n = be - b * v) :
    ∃ r w j τ, e - 1 + al = r * (b * v) ∧ 1 - al = w * (b * v) ∧ 1 - b * v = j * (b * v) ∧ κ = τ * (b * v) ∧ Scaled r w j τ p p' ∧ (j + τ) * (1 + r) * (b * v) ≤ (1 - w) * n := by
  have u0 := S.u0
  have k0 := sub_pos.2 S.ube
  have n0 : 0 < n := by linarith [S.rk en, S.κ0, S.ube]
  have s0 := S.s0
  have h0 : 0 < h := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = b * v := ⟨_, rfl⟩
  have u1 : u < 1 := by linarith [S.ube, S.be1]
  obtain ⟨r, hr⟩ : ∃ r, e - 1 + al = r * u := ⟨_, (div_mul_cancel₀ _ (hu ▸ u0.ne')).symm⟩
  obtain ⟨w, hw⟩ : ∃ w, 1 - al = w * u := ⟨_, (div_mul_cancel₀ _ (hu ▸ u0.ne')).symm⟩
  obtain ⟨j, hj⟩ : ∃ j, 1 - u = j * u := ⟨_, (div_mul_cancel₀ _ (hu ▸ u0.ne')).symm⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, κ = τ * u := ⟨_, (div_mul_cancel₀ _ (hu ▸ u0.ne')).symm⟩
  have b0 := S.b0
  have v0 := S.v0
  have sim := S.similar
  have fold := S.fold
  have zs := S.zs
  have κ0 := S.κ0
  have κu := S.κu
  have t0 := sub_pos.2 S.al1
  have be1 := S.be1
  rw [← hu] at u0 k0 hp hp' en sim fold zs κu ⊢
  have r0 : 0 < r := pos_of_mul_pos_left (hr ▸ s0) u0.le
  have w0 : 0 < w := pos_of_mul_pos_left (hw ▸ t0) u0.le
  have j0 : 0 < j := pos_of_mul_pos_left (hj ▸ sub_pos.2 u1) u0.le
  have τ0 : 0 < τ := pos_of_mul_pos_left (hτ ▸ κ0) u0.le
  have τ1 : τ ≤ 1 := le_of_mul_le_mul_right (a := u) (by linarith) u0
  have jr : j ≤ r * τ := by
    refine le_of_mul_le_mul_right (a := u) (le_of_mul_le_mul_right (a := u) ?_ u0) u0
    rw [hτ, hr] at zs
    linarith [mul_le_mul_of_nonneg_right fold u0.le, congrArg (· * u) hj]
  have rw' : r + w ≤ 1 + j := le_of_mul_le_mul_right (a := u) (by linarith) u0
  -- the rule for two similar caps
  have g : (r + w) * u * (j + τ) ≤ v * (1 - w) := by
    have e' : e = (r + w) * u := by linarith
    refine le_of_mul_le_mul_left (a := b * u) ?_ (mul_pos b0 u0)
    rw [e', hw] at sim
    have k1 : b * ((r + w) * u) * (1 - u + κ) = b * u * ((r + w) * u * (j + τ)) := by rw [hj, hτ]; ring
    have k2 : u * (u - w * u) = b * u * (v * (1 - w)) := by rw [show b * u * (v * (1 - w)) = (b * v) * u * (1 - w) by ring, ← hu]; ring
    rwa [k1, k2] at sim
  have q0 := add_pos j0 τ0
  have w1 : w < 1 := by
    have := pos_of_mul_pos_right ((mul_pos (mul_pos (add_pos r0 w0) u0) q0).trans_le g) v0.le
    linarith
  have big : (j + τ) * (1 + r) * u ≤ (1 - w) * n := by
    have : n = (j + τ) * u + v := by rw [en, hj, hτ]; ring
    rw [this]
    linarith
  have m1 : 4 * j ≤ (j + τ) * (1 + r) := by
    refine le_of_mul_le_mul_right (a := r) ?_ r0
    have a1 := mul_nonneg (sub_nonneg.2 jr) (add_pos one_pos r0).le
    have a2 := mul_nonneg j0.le (sq_nonneg (r - 1))
    linarith
  have m2 := mul_le_mul_of_nonneg_right m1 u0.le
  have kj : be - u ≤ j * u := by linarith
  have j1 : j ≤ 1 := by
    refine le_of_mul_le_mul_right (a := v * r) ?_ (mul_pos v0 r0)
    have u' : v ≤ u := by rw [hu]; linarith [mul_nonneg (sub_nonneg.2 S.b1) v0.le]
    have a0 : (r + w) * (j + τ) ≤ 1 - w := by
      refine le_of_mul_le_mul_left (a := v) ?_ v0
      linarith [mul_le_mul_of_nonneg_right u' (mul_pos (add_pos r0 w0) q0).le]
    have a1 : j * (1 + r) ≤ (j + τ) * r := by linarith
    have a2 : j * r < r := by
      have b1 := mul_le_mul_of_nonneg_left a1 (add_pos r0 w0).le
      have b2 := mul_le_mul_of_nonneg_right a0 r0.le
      linarith [mul_pos (mul_pos r0 j0) r0, mul_pos (mul_pos w0 j0) r0, mul_pos w0 j0, mul_pos w0 r0]
    linarith [mul_lt_mul_of_pos_left a2 v0]
  refine ⟨r, w, j, τ, hr, hw, hj, hτ, ⟨r0, w0, w1, j0, j1, τ0, τ1, jr, rw', ?_, ?_, ?_⟩, big⟩
  · refine le_of_mul_le_mul_right (a := h) ?_ h0
    have : h = (be - u) + (1 + r) * u := by rw [eh, hr]; ring
    have a1 : p * (4 + (j + τ)) * h = (be - u) * (4 + (j + τ)) := by linear_combination (4 + (j + τ)) * hp
    rw [a1, this]
    linarith
  · refine le_of_mul_le_mul_right (a := n) ?_ n0
    linarith
  · exact (pos_of_mul_pos_left (by rw [hp']; exact k0) n0.le).le

/-- The bound that is needed if the slope `B` is small. -/
theorem Scaled.first {r w j τ p p' E : ℝ} (S : Scaled r w j τ p p') (E0 : 0 ≤ E) (hE : E ≤ r * τ * (4 + 5 * r)) : E < 2 * ((1 - w + (j + τ)) * (1 - p - p')) * (1 + E) := by
  obtain ⟨r0, w0, w1, j0, j1, τ0, τ1, jr, rw', hp, hp', -⟩ := S
  obtain ⟨q, hq⟩ : ∃ q, q = j + τ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - w := ⟨_, rfl⟩
  rw [← hq] at hp ⊢
  rw [← ha] at hp' ⊢
  have q0 : 0 < q := by linarith
  have a0 : 0 < a := by linarith
  have q4 : 0 < 4 + q := by linarith
  have half : 1 / 2 < (a + q) * (1 - p - p') → E < 2 * ((a + q) * (1 - p - p')) * (1 + E) := fun h => by
    linarith [mul_lt_mul_of_pos_right h (show 0 < 1 + E by linarith)]
  rcases le_total 1 q with h | h
  · refine half ?_
    have c : 1 / 2 < q * (1 - p - p') := by
      refine lt_of_mul_lt_mul_right (a := 4 + q) ?_ q4.le
      have k1 := mul_le_mul_of_nonneg_left hp q0.le
      have k2 := mul_le_mul_of_nonneg_left (show p' ≤ 1 / 4 by linarith) (mul_pos q0 q4).le
      have k3 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 - q by linarith)
      linarith
    have c' : 0 < 1 - p - p' := pos_of_mul_pos_right (by linarith) q0.le
    linarith [mul_pos a0 c']
  · have p1 : p ≤ 1 / 5 := by
      refine le_of_mul_le_mul_right (a := 4 + q) ?_ q4
      linarith
    have φ : 11 / 20 ≤ 1 - p - p' := by linarith
    rcases le_total 1 (a + q) with h' | h'
    · exact half (by linarith [mul_le_mul h' φ (by norm_num) (by linarith)])
    · have F0 : 0 < a + q := by linarith
      have f1 : r + τ ≤ a + q := by linarith
      have f2 : 4 * (r * τ) ≤ (a + q) * (a + q) := by linarith [sq_nonneg (r - τ), mul_le_mul f1 f1 (by linarith) F0.le]
      have f3 : 4 * E ≤ (a + q) * (a + q) * (4 + 5 * (a + q)) := by
        have := mul_le_mul f2 (show 4 + 5 * r ≤ 4 + 5 * (a + q) by linarith) (by linarith) (mul_pos F0 F0).le
        linarith
      have f4 : E * (1 - (a + q)) < a + q := by
        have g1 := mul_le_mul_of_nonneg_right f3 (sub_nonneg.2 h')
        have g2 : (a + q) * ((1 - (a + q)) * (4 + 5 * (a + q))) < 4 := by
          have g3 : (1 - (a + q)) * (4 + 5 * (a + q)) ≤ 81 / 20 := by linarith [sq_nonneg (10 * (a + q) - 1)]
          have g4 := mul_nonneg F0.le (sub_nonneg.2 h')
          have g5 := mul_le_mul_of_nonneg_right g4 F0.le
          nlinarith [sq_nonneg (2 * (a + q) - 1)]
        linarith [mul_lt_mul_of_pos_left g2 F0]
      have f5 := mul_le_mul_of_nonneg_left φ (mul_pos F0 (show 0 < 1 + E by linarith)).le
      linarith [mul_pos F0 (show 0 < 1 + E by linarith)]

/-- The bound that is needed if the slope `B` is large. Then `w` is small. -/
theorem Scaled.second {r w j τ p p' g : ℝ} (S : Scaled r w j τ p p') (hw : 4 * w < 1 + j) (hg : g ≤ 41 / 100 * (1 - w)) (hg' : 1 ≤ j + τ → g ≤ 3 / 8 * (1 - w)) : 1 < 2 * ((1 - w + (j + τ)) * (1 - p - g)) := by
  obtain ⟨r0, w0, w1, j0, j1, τ0, τ1, -, -, hp, -, -⟩ := S
  obtain ⟨q, hq⟩ : ∃ q, q = j + τ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - w := ⟨_, rfl⟩
  rw [← hq] at hp hg' ⊢
  rw [← ha] at hg hg' ⊢
  have q0 : 0 < q := by linarith
  have q4 : 0 < 4 + q := by linarith
  have F0 : 0 < a + q := by linarith
  rcases le_total 1 q with h | h
  · have hp1 : p ≤ 1 / 3 := by
      refine le_of_mul_le_mul_right (a := 4 + q) ?_ q4
      linarith
    have φ : 2 / 3 - 3 / 8 * a ≤ 1 - p - g := by linarith [hg' h]
    have k1 := mul_le_mul_of_nonneg_left φ F0.le
    have k2 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 2 / 3 - 3 / 8 * a by linarith)
    have k3 := mul_nonneg (show 0 ≤ a - 1 / 2 by linarith) (show 0 ≤ 1 - a by linarith)
    linarith
  · have hp1 : p ≤ q / 4 := by
      refine le_of_mul_le_mul_right (a := 4 + q) ?_ q4
      linarith [mul_nonneg q0.le q0.le]
    have φ : 1 - q / 4 - 41 / 100 * a ≤ 1 - p - g := by linarith
    have k1 := mul_le_mul_of_nonneg_left φ F0.le
    have k2 := mul_nonneg (show 0 ≤ a - (3 - q) / 4 by linarith) (show 0 ≤ 1 - a by linarith)
    have k3 := mul_nonneg q0.le (sub_nonneg.2 h)
    have k4 := mul_nonneg q0.le (show 0 ≤ 1 - a by linarith)
    nlinarith

/-- **The cap `5` moves to the right more slowly than its distance from the side `25`.** The number `ν = -B b v / 2` is compared with `1 - al`. -/
theorem Rows.speed5 (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) (e1 : e ≤ 1) {θ η c2 B E X5 Y5 X6 Y6 : ℝ} (θ0 : 0 ≤ θ) (η0 : 0 ≤ η)
    (hc : c2 * (b * v) = 2 + η * (b * v)) (hB : B * (b * (1 + n)) = -2 * (b - 1)) (hE : E * (b * v) = κ * (e - 1 + al) * (4 * (b * v) + 5 * (e - 1 + al))) (hN : b * v / 2 * η + (1 - al) * θ ≤ E)
    (x5 : h * X5 = θ * (b * v / 2 * Lm + Lw - Ll) - Lw) (y5 : h * Y5 = Lm + c2 * (b * v / 2 * Lm + Lw - Ll))
    (x6 : n * X6 = θ * (b * v / 2 * Mm + Mw - Ml) - Mw) (y6 : n * Y6 = Mm + c2 * (b * v / 2 * Mm + Mw - Ml)) : 0 < Y5 - B * X5 - (Y6 - B * X6) := by
  have n0 : 0 < n := by linarith [S.rk R.en, S.κ0, S.ube]
  have h0 : 0 < h := by linarith [R.eh, S.s0, S.u0, S.ube]
  have u0 := S.u0
  have yb := sub_pos.2 ((R.yu S).trans S.ube)
  have uy := sub_pos.2 (R.yu S)
  have k0 := sub_pos.2 S.ube
  have K0 := add_pos S.al0 S.κ0
  have N0 := R.mw0
  have b1n : 0 < b * (1 + n) := mul_pos S.b0 (by linarith)
  obtain ⟨p, hp⟩ : ∃ p, p * h = be - b * v := ⟨_, div_mul_cancel₀ _ h0.ne'⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' * n = be - b * v := ⟨_, div_mul_cancel₀ _ n0.ne'⟩
  obtain ⟨r, w, j, τ, hr, hw, hj, hτ, C, big⟩ := S.scaled e1 R.en R.eh hp hp'
  have Kq : al + κ = (1 - w + (j + τ)) * (b * v) := by linarith
  have m0 : 0 ≤ Mm := nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.2 S.b1) (mul_pos n0 (N0.trans R.mwlw)).le).trans (R.cap_ge S)) S.b0
  have W0 : 0 ≤ Mw := by
    have u1 : 0 < 1 - b * v := by linarith [S.be1]
    rw [R.eMw]
    linarith [mul_pos u1 N0, R.mwlw, mul_pos S.κ0 ((N0.trans R.mwlw).trans R.lwww)]
  have Z0 : 0 < Lw := (mul_pos h0 N0).trans_le R.edge
  obtain ⟨ν, hν⟩ : ∃ ν, ν = -B * (b * v / 2) := ⟨_, rfl⟩
  have hν' : ν * (1 + n) = v * (b - 1) := by rw [hν]; linear_combination (-v / 2) * hB
  have ν0 : 0 ≤ ν := nonneg_of_mul_nonneg_left (by rw [hν']; exact mul_nonneg S.v0.le (sub_nonneg.2 S.b1)) (show 0 < 1 + n by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = b * v / 2 * (η - B * θ) := ⟨_, rfl⟩
  have hM' : M = b * v / 2 * η + ν * θ := by rw [hM, hν]; ring
  have M0 : 0 ≤ M := by rw [hM']; exact add_nonneg (mul_nonneg (by linarith) η0) (mul_nonneg ν0 θ0)
  obtain ⟨T, hT⟩ : ∃ T, T = n * (b * v / 2 * Lm + Lw - Ll) - h * (b * v / 2 * Mm + Mw - Ml) + b * v / 2 * (n * Lm - h * Mm) := ⟨_, rfl⟩
  have lw0 := sub_nonneg.2 R.caps
  -- the lower bound for `T`
  have T1 : n * ((al + κ) * (1 - p - p') * Lw) ≤ T - (1 - al) * (n * Lw - h * Mw) := by
    have a1 := R.foot_le S
    have a2 : h * ((be - y) * Mm) ≤ h * ((be - b * v) * ((al + κ) * mw)) := mul_le_mul_of_nonneg_left a1 h0.le
    have a3 := mul_nonneg (mul_nonneg h0.le k0.le) m0
    have a4 := mul_le_mul_of_nonneg_left a1 n0.le
    have a5 := mul_nonneg (add_pos n0 h0).le R.angle
    have p0 : 0 ≤ p := nonneg_of_mul_nonneg_left (by rw [hp]; exact k0.le) h0
    have a6 := mul_le_mul_of_nonneg_left R.edge (mul_nonneg (mul_nonneg n0.le K0.le) p0)
    have a7 := mul_le_mul_of_nonneg_left R.edge (mul_nonneg (mul_nonneg n0.le K0.le) C.p0')
    have id : T - (1 - al) * (n * Lw - h * Mw) = n * (al + κ) * Lw - (n * (be - y) + h * (b * v - y)) * Mm + (n + h) * (Ml - al * Mw - y * Mm) := by
      rw [hT]
      obtain ⟨en, eh, ey, e1, e2, e3, e4, e5, e6, -⟩ := R
      subst en eh ey e1 e2 e3 e4 e5 e6; ring
    have b6 : n * (al + κ) * p * (h * mw) = n * ((be - b * v) * ((al + κ) * mw)) := by linear_combination n * (al + κ) * mw * hp
    have b7 : n * (al + κ) * p' * (h * mw) = h * ((be - b * v) * ((al + κ) * mw)) := by linear_combination h * (al + κ) * mw * hp'
    rw [id]
    linarith
  have L1 : n * Lm - h * Mm ≤ n * Lw := by linarith [mul_le_mul_of_nonneg_left R.foot n0.le, mul_nonneg h0.le m0]
  have L2 : n * Lw - h * Mw ≤ n * Lw := by linarith [mul_nonneg h0.le W0]
  have nZ := mul_pos n0 Z0
  -- the main inequality
  have key : 0 < (1 + M) * (T - ν * (n * Lw - h * Mw)) - M * (b * v / 2) * (n * Lm - h * Mm) := by
    have f1 := mul_le_mul_of_nonneg_left L1 (mul_nonneg M0 (show 0 ≤ b * v / 2 by linarith))
    rcases le_or_gt ν (1 - al) with g | g
    · have ME : M ≤ E := by rw [hM']; linarith [mul_le_mul_of_nonneg_right g θ0]
      have E0 := M0.trans ME
      have E1 : E ≤ r * τ * (4 + 5 * r) := by
        have : E = r * τ * (4 + 5 * r) * ((b * v) * (b * v)) := by
          refine mul_right_cancel₀ u0.ne' ?_
          rw [hE, hr, hτ]; ring
        rw [this]
        have u1 : b * v ≤ 1 := by linarith [S.be1]
        exact mul_le_of_le_one_right (mul_pos (mul_pos C.r0 C.τ0) (by linarith [C.r0])).le ((mul_le_mul u1 u1 u0.le one_pos.le).trans_eq (one_mul 1))
      have M1 : M ≤ r * τ * (4 + 5 * r) := ME.trans E1
      have c := mul_lt_mul_of_pos_right (C.first M0 M1) (mul_pos (half_pos u0) nZ)
      have t1 : n * ((al + κ) * (1 - p - p') * Lw) ≤ T - ν * (n * Lw - h * Mw) := T1.trans (by linarith [mul_le_mul_of_nonneg_right g lw0])
      have t2 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 1 + M by linarith)
      rw [Kq] at t2
      linarith
    · -- `b` is large and `1 - al` is small
      have g' : (1 - al) * (1 + n) < v * (b - 1) := by rw [← hν']; exact mul_lt_mul_of_pos_right g (by linarith)
      have near : v * (b - 1) - (1 - al) ≤ p' * (al + κ) := by
        refine le_of_mul_le_mul_left (a := b * n) ?_ (mul_pos S.b0 n0)
        have a1 := R.near S
        have a2 := mul_le_mul_of_nonneg_left R.level n0.le
        have a3 := mul_nonneg (mul_nonneg (sub_nonneg.2 S.b1) n0.le) k0.le
        have a4 : b * n * (p' * (al + κ)) = b * ((be - b * v) * (al + κ)) := by linear_combination b * (al + κ) * hp'
        rw [a4]
        linarith
      have nK : (al + κ) * (1 - p') ≤ n := by rw [R.en]; linarith
      have p1 : 0 < 1 - p' := by linarith [C.hp', C.w0]
      have a1 : (1 - al) * (1 - p') < p' := by
        refine lt_of_mul_lt_mul_right (a := al + κ) ?_ K0.le
        linarith [mul_le_mul_of_nonneg_left nK (sub_pos.2 S.al1).le]
      have uj : b * v * (1 + j) = 1 := by linarith
      have w4 : 4 * w < 1 + j := by
        rw [hw] at a1
        have a2 := mul_le_mul_of_nonneg_left C.hp' (show 0 ≤ 1 + w * (b * v) by linarith [mul_pos C.w0 u0])
        have a3 : w * (b * v) * (3 + w) < 1 - w := by linarith
        have a4 := mul_lt_mul_of_pos_left a3 (show 0 < 1 + j by linarith [C.j0])
        have a5 : (1 + j) * (w * (b * v) * (3 + w)) = w * (3 + w) := by linear_combination w * (3 + w) * uj
        linarith [mul_pos C.w0 C.w0, mul_pos C.w0 C.j0]
      obtain ⟨m, hm⟩ : ∃ m, m * (1 + n) = p' := ⟨_, div_mul_cancel₀ _ (show (1 + n) ≠ 0 by linarith)⟩
      have q0 := add_pos C.j0 C.τ0
      have n1 : 9 / 16 ≤ n := by
        have a2 : 3 / 4 ≤ (1 - w + (j + τ)) * (b * v) := by
          have : 3 / 4 * (1 + j) ≤ 1 - w + (j + τ) := by linarith [C.τ0]
          linarith [mul_le_mul_of_nonneg_right this u0.le]
        rw [← Kq] at a2
        have := mul_le_mul a2 (show 3 / 4 ≤ 1 - p' by linarith [C.hp', C.w0]) (by norm_num) K0.le
        linarith
      have m1 : m ≤ 16 / 25 * p' := by
        refine le_of_mul_le_mul_right (a := 1 + n) ?_ (by linarith)
        linarith [mul_le_mul_of_nonneg_left n1 C.p0']
      have m2 : 1 ≤ j + τ → m ≤ 1 / 2 * p' := fun hq => by
        have a2 : 1 ≤ n := by
          have a3 : 1 ≤ (1 + r) * (b * v) := by
            have := mul_le_of_le_one_right C.r0.le C.τ1
            have := mul_le_mul_of_nonneg_right (show 1 + j ≤ 1 + r by linarith [C.jr]) u0.le
            linarith
          have a4 := mul_le_mul_of_nonneg_right hq (show 0 ≤ (1 + r) * (b * v) by linarith)
          linarith [mul_pos C.w0 n0]
        refine le_of_mul_le_mul_right (a := 1 + n) ?_ (by linarith)
        linarith [mul_le_mul_of_nonneg_left a2 C.p0']
      have c := C.second (g := p' + m) w4 (by linarith [C.hp']) (fun hq => by linarith [C.hp', m2 hq])
      have c' := mul_lt_mul_of_pos_right c (mul_pos (half_pos u0) nZ)
      -- the difference `ν - (1 - al)`
      have d1 : ν - (1 - al) ≤ m * (al + κ) := by
        refine le_of_mul_le_mul_right (a := 1 + n) ?_ (by linarith)
        have : m * (al + κ) * (1 + n) = p' * (al + κ) := by linear_combination (al + κ) * hm
        rw [sub_mul, hν', this]
        linarith [mul_pos (sub_pos.2 S.al1) n0]
      have m0' : 0 ≤ m := nonneg_of_mul_nonneg_left (by rw [hm]; exact C.p0') (show 0 < 1 + n by linarith)
      have d2 := mul_le_mul d1 L2 lw0 (mul_nonneg m0' K0.le)
      have t1 : b * v / 2 * (n * Lw) < T - ν * (n * Lw - h * Mw) := by
        rw [Kq] at d2 T1
        linarith
      have t2 := mul_lt_mul_of_pos_left t1 (show 0 < 1 + M by linarith)
      linarith [mul_pos u0 nZ]
  refine pos_of_mul_pos_right (a := b * v / 2 * (n * h)) ?_ (mul_pos (half_pos u0) (mul_pos n0 h0)).le
  have id : b * v / 2 * (n * h) * (Y5 - B * X5 - (Y6 - B * X6)) = (1 + M) * (T - ν * (n * Lw - h * Mw)) - M * (b * v / 2) * (n * Lm - h * Mm) + M * ν * (n * Lw - h * Mw) := by
    rw [hM, hν, hT]
    linear_combination b * v / 2 * n * y5 - b * v / 2 * n * B * x5 - b * v / 2 * h * y6 + b * v / 2 * h * B * x6 + (n * (b * v / 2 * Lm + Lw - Ll) - h * (b * v / 2 * Mm + Mw - Ml)) / 2 * hc
  rw [id]
  exact add_pos_of_pos_of_nonneg key (mul_nonneg (mul_nonneg M0 ν0) lw0)

/-! ### The numbers and the products of a solid -/

section Solid

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews Minimality.OneCloseOuterFace

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³}

/-- The numbers of the caps, if the solid is not locally Rupert. -/
theorem shape_of (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    Shape (b 1 3 / d 1) (b 1 2 / d 1) (1 / d 1) (d 2) (1 / b 2 1) (b 2 3 / b 2 1) (d 3 / b 3 1) := by
  have R := ranked hS F hN h12 h23 h3 ne
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have b23 := F.T.cj.b1
  have b31 := F.T.ck.b0
  have unimodal := not_lt.1 fun h => hN (LevelOfACorner.isLocallyRupert_of_unimodal' hS F h12 h23 h3.le h3.lt_or h)
  have s0 : 0 < 1 + b 1 3 - d 1 := pos_of_mul_pos_left ((mul_pos d1 F.T.ck.b1).trans_le unimodal) b31.le
  have sim := not_similar hS F hN h12 h3.le h3.lt_or
  have es : 1 / d 1 - 1 + b 1 3 / d 1 = (1 + b 1 3 - d 1) / d 1 := by field_simp; ring
  refine ⟨div_pos F.T.ci.b1 d1, (div_lt_one d1).2 R.h13, es ▸ div_pos s0 d1, R.d2, by positivity, div_pos b23 b21, ?_, ?_, (div_le_one d1).2 h12, ?_, div_pos F.T.ck.d0 b31, ?_, ?_, by rw [mul_one_div]; linarith [R.fold]⟩
  · rw [mul_one_div]; exact div_le_div_of_nonneg_right h23 b21.le
  · rw [mul_one_div, div_lt_div_iff₀ b21 d1]; linarith [F.T.ij]
  · have k := mul_le_mul_of_nonneg_left sim (show 0 ≤ d 2 / (d 1 * b 2 1) by positivity)
    have e1 : d 2 / (d 1 * b 2 1) * ((1 - d 2 / b 2 1) * (d 1 + b 2 1)) = d 2 * (1 / b 2 1) * (1 - d 2 / b 2 1) + d 2 * (1 / d 1) * (1 - d 2 / b 2 1) := by field_simp
    have e2 : d 2 / (d 1 * b 2 1) * (b 1 3 - b 2 3) = d 2 * (1 / b 2 1) * (b 1 3 / d 1) - d 2 * (1 / d 1) * (b 2 3 / b 2 1) := by field_simp
    have e3 : d 2 * (1 / b 2 1) = d 2 / b 2 1 := by ring
    rw [e1, e2, e3] at k
    rw [e3]
    linarith
  · rw [div_lt_div_iff₀ b31 d1]; linarith [F.T.ik]
  · rw [es, mul_one_div, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (mul_pos b31 b21) (mul_pos b21 d1)]
    have k1 := mul_lt_mul_of_pos_left F.T.jk d1
    have k2 := mul_le_mul_of_nonneg_left unimodal b23.le
    have k3 : d 1 * (d 2 * d 3) ≤ b 2 3 * ((1 + b 1 3 - d 1) * b 3 1) := by linarith
    have k4 := mul_le_mul_of_nonneg_left k3 b21.le
    linarith

/-- The outer face `235` is not closer to the hub than to `1`. If `d 3 < 1`, this is a theorem. -/
theorem inv_le (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (hd : d 3 < 1 ∨ 1 ≤ d 1) : 1 / d 1 ≤ 1 :=
  (div_le_one F.T.ci.d0).2 (hd.elim (fun h3 => not_lt.1 fun h => hN (TwoCloseOuterFaces.isLocallyRupert_of_two hS F h12 h23 (Or.inr (Or.inl ⟨h, h3⟩)))) id)

/-- **The inequalities for the products**, if the solid is not locally Rupert. The number `y` is that of `Rows.ey`. -/
theorem rows_of (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    ∃ y, Rows (b 1 3 / d 1) (b 1 2 / d 1) (1 / d 1) (d 2) (1 / b 2 1) (b 2 3 / b 2 1) (d 3 / b 3 1) y (D d b 2 1 3 / b 2 1) (D d b 1 2 3 / d 1)
      ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫
      (D d b 1 2 3 / d 1 * ⟪x 1 - x 0, x 5 - x 0⟫) (D d b 1 2 3 / d 1 * ⟪x 2 - x 0, x 5 - x 0⟫) (D d b 1 2 3 / d 1 * ⟪x 3 - x 0, x 5 - x 0⟫)
      (D d b 2 1 3 / b 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫) (D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫) (D d b 2 1 3 / b 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫) := by
  have R := ranked hS F hN h12 h23 h3 ne
  have P := prods hS F hN R
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have b23 := F.T.cj.b1
  have b31 := F.T.ck.b0
  have n0 : 0 < D d b 2 1 3 / b 2 1 := div_pos F.T.cj.D0 b21
  have h0 : 0 < D d b 1 2 3 / d 1 := div_pos F.T.ci.D0 d1
  have mm := P.N0.trans P.E0
  -- the caps in coordinates
  have c5 : ∀ u : ℝ³, D d b 1 2 3 / d 1 * ⟪u, x 5 - x 0⟫ = -⟪u, x 1 - x 0⟫ + b 1 2 / d 1 * ⟪u, x 2 - x 0⟫ + b 1 3 / d 1 * ⟪u, x 3 - x 0⟫ := fun u => by
    have := F.T.ci.inner u
    field_simp
    linear_combination this
  have c6 : ∀ u : ℝ³, D d b 2 1 3 / b 2 1 * ⟪u, x 6 - x 0⟫ = ⟪u, x 1 - x 0⟫ - d 2 * (1 / b 2 1) * ⟪u, x 2 - x 0⟫ + b 2 3 / b 2 1 * ⟪u, x 3 - x 0⟫ := fun u => by
    have := F.T.cj.inner u
    field_simp
    linear_combination this
  have r12 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have r13 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have r23 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have s5 : ∀ j, ⟪x 5 - x 0, x j - x 0⟫ = ⟪x j - x 0, x 5 - x 0⟫ := fun j => real_inner_comm _ _
  have s6 : ∀ j, ⟪x 6 - x 0, x j - x 0⟫ = ⟪x j - x 0, x 6 - x 0⟫ := fun j => real_inner_comm _ _
  have hz : d 1 * (b 1 3 / d 1) = b 1 3 := mul_div_cancel₀ _ d1.ne'
  have H1 := first hS F hN R (y := d 2 / b 2 1) (z := d 3 / b 3 1) (mul_div_cancel₀ _ b21.ne') (mul_div_cancel₀ _ b31.ne')
  have H2 := (second hS F hN R (z := b 1 3 / d 1) (q := d 2 * (b 1 3 / d 1) / b 2 3) hz (mul_div_cancel₀ _ b23.ne')).2.2
  have H3 := (third hS F hN R).1.1
  have H4 := not_lt.1 fun h => hN (isLocallyRupert_of_acute hS F h12 h23 h3 ne h)
  have H5 := cap_not_below hS F hN h3.le R.h21
  have H6 := (cap_not_above_of_le hS F hN h3.le h3.lt_or R.h21).1
  have H7 := P.side
  have H8 := Minimality.TricappedInterval.inner_cap_nonneg F.T.rot.rot.swap hS.injective hN
    (PathInTheBasePlane.order F.T hS.injective hN h12 R.h13.le h23).2.2.2.1.le
  have H9 := LinearMotion.caps_order hS F hN h12 h3.le h3.lt_or
  obtain ⟨y, hy⟩ : ∃ y, ⟪x 1 - x 0, x 2 - x 0⟫ = b 1 3 / d 1 * ⟪x 2 - x 0, x 3 - x 0⟫ + y * ⟪x 2 - x 0, x 2 - x 0⟫ :=
    ⟨(⟪x 1 - x 0, x 2 - x 0⟫ - b 1 3 / d 1 * ⟪x 2 - x 0, x 3 - x 0⟫) / ⟪x 2 - x 0, x 2 - x 0⟫, by rw [div_mul_cancel₀ _ mm.ne']; ring⟩
  have H1a := H1.1.1
  have H1b := H1.2.2
  rw [inner_dir] at H1a H2 H3 H1b H7
  rw [split 3 1, split 3 1, split 3 1] at H1b
  rw [split 6 3, split 6 3, split 6 3] at H2
  rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, inner_sub_right] at H8
  simp only [s5, s6] at H2 H3 H7 H8
  refine ⟨y, ⟨by rw [D]; field_simp; ring, by rw [D]; field_simp; ring, hy, c5 _, by rw [c5, r12], by rw [c5, r13, r23], c6 _, by rw [c6, r12], by rw [c6, r13, r23],
    P.N0, mm, P.a0, P.A0, P.V0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine (mul_nonneg (mul_pos (one_div_pos.2 d1) h0).le H3).trans_eq ?_
    field_simp
  · exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  · exact mul_le_mul_of_nonneg_left (r23 ▸ H5) h0.le
  · refine nonneg_of_mul_nonneg_right (a := ⟪x 2 - x 0, x 2 - x 0⟫) ?_ mm
    refine (mul_nonneg (mul_pos n0 h0).le (sub_nonneg.2 H4)).trans_eq ?_
    have a1 := c5 (x 2 - x 0)
    have a2 := c5 (x 6 - x 0)
    rw [s6, s6, s6, s6] at a2
    rw [r12] at a1
    linear_combination (D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫) * a1 - (D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 2 - x 0⟫) * a2 - (D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫) * hy
  · refine mul_le_mul_of_nonneg_left ?_ n0.le
    rw [← r13, inner_sub_right, inner_sub_right]; linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) n0.le
  · refine (mul_nonneg (mul_pos n0 (div_pos b23 b21)).le H2).trans_eq ?_
    rw [r13, r23]
    field_simp
    ring
  · refine H1b.trans_eq ?_
    rw [r13, r23]
    ring
  · rw [r12] at H1a
    rw [mul_one_div]
    linarith
  · refine (mul_le_mul_of_nonneg_left H9 (mul_pos h0 n0).le).trans_eq' ?_ |>.trans_eq ?_ <;> ring
  · by_contra! k
    have al1 : b 1 3 / d 1 < 1 := (div_lt_one d1).2 R.h13
    have zal : d 3 / b 3 1 < b 1 3 / d 1 := by rw [div_lt_div_iff₀ b31 d1]; linarith [F.T.ik]
    have yu : y < d 2 / b 2 1 := by
      refine lt_of_mul_lt_mul_right (a := ⟪x 2 - x 0, x 2 - x 0⟫) ?_ mm.le
      rw [r12] at H1a
      linarith [mul_pos (sub_pos.2 zal) P.N0]
    have c0 : 0 < d 2 - 1 := by
      refine lt_of_le_of_ne (sub_nonneg.2 R.d2) fun h => ?_
      rw [← h] at k
      linarith [mul_pos d2 (sub_pos.2 al1)]
    obtain ⟨t, ht⟩ : ∃ t, (d 2 - 1) * t = d 2 * (1 - b 1 3 / d 1) := ⟨_, mul_div_cancel₀ _ c0.ne'⟩
    have ty : t < y := lt_of_mul_lt_mul_left (a := d 2 - 1) (by linarith) c0.le
    have H := (fourth hS F hN R hz ht (by have := mul_lt_mul_of_pos_left (ty.trans yu) b21; rwa [mul_div_cancel₀ _ b21.ne'] at this)).1.1
    rw [inner_dir, r12] at H
    linarith [mul_pos (sub_pos.2 ty) mm]

/-- **The rule for the numbers of the caps.** -/
theorem isLocallyRupert_of_plane (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2)
    (h : (1 - d 1 + b 1 2) * b 2 1 < d 1 * b 2 3) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have S := shape_of hS F hN h12 h23 h3 ne
  obtain ⟨y, R⟩ := rows_of hS F hN h12 h23 h3 ne
  have k := R.rule S
  have d1 := F.T.ci.d0
  have e1 : b 1 2 / d 1 + 1 / d 1 - 1 = (1 - d 1 + b 1 2) / d 1 := by field_simp; ring
  rw [e1, div_le_div_iff₀ F.T.cj.b0 d1] at k
  linarith

/-! ### Fewer inequalities -/

open Minimality.LinearMotionInACell (Seventeen upperCm upperD slopeB slopeC slopeD slopeE isLocallyRupert_of_seventeen' flat_of_not slopeB_lt_slopeD slopeE_nonneg)

/-- **The ten inequalities**, with the names of `LinearMotionInACell.Seventeen`. -/
structure Ten (B C D E : ℝ) (X Y : Fin 7 → ℝ) : Prop where
  AM_Cm : 0 < upperCm B C X Y
  AM_Dm : 0 < upperD B D X Y 2
  XL_Cm : X 6 - X 5 < upperCm B C X Y
  XL_Dm : X 6 - X 5 < upperD B D X Y 2
  XL_DL : X 6 - X 5 < upperD B D X Y 5
  XL_Xl : X 6 - X 5 < X 6 - X 1
  EH_Cm : Y 6 + E * X 6 < (B + E) * upperCm B C X Y
  EH_Dm : Y 6 + E * X 6 < (B + E) * upperD B D X Y 2
  EH_DL : Y 6 + E * X 6 < (B + E) * upperD B D X Y 5
  EH_Xl : Y 6 + E * X 6 < (B + E) * (X 6 - X 1)

/-- **The lower bound `X 6` is not needed.** The hypothesis `hub` is `Rows.hub`. It is used for the slopes `-B` and `E`. -/
theorem Ten.seventeen {B C D E : ℝ} {X Y : Fin 7 → ℝ} (H : Ten B C D E X Y) (B0 : B ≤ 0) (E0 : 0 ≤ E) (hub : ∀ s, 0 ≤ s → B + s ≤ 0 → 0 ≤ Y 6 + s * X 6) (h5 : 0 < upperD B D X Y 5) (h1 : 0 < X 6 - X 1)
    (hl : Y 1 - Y 6 < B * (X 1 - X 6)) : Seventeen B C D E X Y := by
  have k := hub (-B) (by linarith) (by linarith)
  have BE : 0 < B + E := by
    by_contra! n
    linarith [hub E E0 n, H.EH_Xl, mul_nonpos_of_nonpos_of_nonneg n h1.le]
  have low : ∀ {U}, Y 6 + E * X 6 < (B + E) * U → X 6 < U := fun {U} h => lt_of_mul_lt_mul_left (a := B + E) (by linarith) BE.le
  exact ⟨H.AM_Cm, H.AM_Dm, h5, h1, low H.EH_Cm, low H.EH_Dm, low H.EH_DL, low H.EH_Xl, H.XL_Cm, H.XL_Dm, H.XL_DL, H.XL_Xl, H.EH_Cm, H.EH_Dm, H.EH_DL, H.EH_Xl, hl⟩

/-- The first coordinate of the velocity. -/
noncomputable def mX (x : Fin 7 → ℝ³) (y θ : ℝ) (j : Fin 7) : ℝ := θ * ⟪y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0), x j - x 0⟫ - ⟪x 3 - x 0, x j - x 0⟫

/-- The second coordinate of the velocity. -/
noncomputable def mY (x : Fin 7 → ℝ³) (y c : ℝ) (j : Fin 7) : ℝ := ⟪x 2 - x 0, x j - x 0⟫ + c * ⟪y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0), x j - x 0⟫

theorem inner_ray' (y : ℝ) (m : ℝ³) : ⟪y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0), m⟫ = y * ⟪x 2 - x 0, m⟫ + ⟪x 3 - x 0, m⟫ - ⟪x 1 - x 0, m⟫ := by
  simp only [inner_sub_left _ (x 1 - x 0), inner_add_left, real_inner_smul_left]

/-- What is always true for the motion, if the solid is not locally Rupert: the slope of `61`, the hub, and the corner `1`. -/
theorem always (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) {θ η y : ℝ}
    (hy : y = d 2 / (2 * b 2 1)) (θ0 : 0 < θ) (η0 : 0 ≤ η) :
    slopeB d b y 1 ≤ 0 ∧ (∀ s, 0 ≤ s → slopeB d b y 1 + s ≤ 0 → 0 ≤ mY x y (2 * b 2 1 / d 2 + η) 6 + s * mX x y θ 6) ∧
      (0 < η ∨ 1 < d 2 → 0 < mX x y θ 6 - mX x y θ 1 ∧ mY x y (2 * b 2 1 / d 2 + η) 1 - mY x y (2 * b 2 1 / d 2 + η) 6 < slopeB d b y 1 * (mX x y θ 1 - mX x y θ 6)) := by
  have S := shape_of hS F hN h12 h23 h3 ne
  obtain ⟨p, R⟩ := rows_of hS F hN h12 h23 h3 ne
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have V := flat_of_not hS F hN h12 h23 S.b1 h3.le h3.lt_or
  rw [← hy] at V
  have k1 := V.right61 F
  have ey : y = d 2 * (1 / b 2 1) / 2 := by rw [hy]; field_simp
  have hc : (2 * b 2 1 / d 2 + η) * (d 2 * (1 / b 2 1)) = 2 + η * (d 2 * (1 / b 2 1)) := by field_simp
  have hB : slopeB d b y 1 * (d 2 * (1 + D d b 2 1 3 / b 2 1)) = -2 * (d 2 - 1) := by
    have e1 : d 2 * (1 + D d b 2 1 3 / b 2 1) = 2 * (d 2 + (1 + b 2 3 - d 2) * y) := by rw [hy, D]; field_simp; ring
    rw [e1, slopeB]
    field_simp
    ring
  have B0 : slopeB d b y 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [S.b1]) k1.le
  have x6 : D d b 2 1 3 / b 2 1 * mX x y θ 6 = θ * (d 2 * (1 / b 2 1) / 2 * (D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫) + D d b 2 1 3 / b 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ - D d b 2 1 3 / b 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫) -
      D d b 2 1 3 / b 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ := by rw [mX, inner_ray', ey]; ring
  have y6 : D d b 2 1 3 / b 2 1 * mY x y (2 * b 2 1 / d 2 + η) 6 = D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫ + (2 * b 2 1 / d 2 + η) *
      (d 2 * (1 / b 2 1) / 2 * (D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫) + D d b 2 1 3 / b 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ - D d b 2 1 3 / b 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫) := by rw [mY, inner_ray', ey]; ring
  refine ⟨B0, fun s s0 hs => R.hub S θ0 η0 hc hB s0 hs x6 y6, fun hη => R.corner1 S θ0 η0 hη hc hB ?_ ?_ x6 y6⟩
  · rw [mX, inner_ray', ey, real_inner_comm (x 1 - x 0) (x 2 - x 0), real_inner_comm (x 1 - x 0) (x 3 - x 0)]
  · rw [mY, inner_ray', ey, real_inner_comm (x 1 - x 0) (x 2 - x 0), real_inner_comm (x 1 - x 0) (x 3 - x 0)]

/-- The upper bound `DL` is positive. -/
theorem upper5 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (hd : d 3 < 1 ∨ 1 ≤ d 1) (ne : b 1 3 < d 1 ∨ 1 < d 2) {θ η y : ℝ}
    (hy : y = d 2 / (2 * b 2 1)) (h1 : η ≤ slopeD d b y 1 * θ) (h2 : slopeD d b y 1 * θ ≤ η + 2 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1)) :
    0 < upperD (slopeB d b y 1) (slopeD d b y 1) (mX x y θ) (mY x y (2 * b 2 1 / d 2 + η)) 5 := by
  have S := shape_of hS F hN h12 h23 h3 ne
  obtain ⟨p, R⟩ := rows_of hS F hN h12 h23 h3 ne
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have V := flat_of_not hS F hN h12 h23 S.b1 h3.le h3.lt_or
  rw [← hy] at V
  have ey : y = d 2 * (1 / b 2 1) / 2 := by rw [hy]; field_simp
  have hc : (2 * b 2 1 / d 2 + η) * (d 2 * (1 / b 2 1)) = 2 + η * (d 2 * (1 / b 2 1)) := by field_simp
  refine div_pos (R.side25 S (inv_le hS F hN h12 h23 hd) (θ := θ) hc (LinearMotionInACell.slopeD_nonneg V) h1 ?_ ?_ ?_ ?_ ?_) (sub_pos.2 (slopeB_lt_slopeD F V S.b1 ne))
  · have k := mul_le_mul_of_nonneg_right (show slopeD d b y 1 * θ - η ≤ 2 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1) by linarith) S.u0.le
    refine k.trans_eq ?_
    field_simp
    ring
  all_goals
    first | rw [mX, inner_ray', ey] | rw [mY, inner_ray', ey]
    ring

/-- **Thirteen inequalities.** For every rotation with `0 < θ` and `0 ≤ η`, the lower bound `X 6` is not needed. -/
theorem isLocallyRupert_of_thirteen (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) {θ η y : ℝ}
    (hy : y = d 2 / (2 * b 2 1)) (θ0 : 0 < θ) (η0 : 0 ≤ η) (H : Ten (slopeB d b y 1) (slopeC y 1) (slopeD d b y 1) (slopeE d b y 1) (mX x y θ) (mY x y (2 * b 2 1 / d 2 + η)))
    (h5 : 0 < upperD (slopeB d b y 1) (slopeD d b y 1) (mX x y θ) (mY x y (2 * b 2 1 / d 2 + η)) 5) (h1 : 0 < mX x y θ 6 - mX x y θ 1)
    (hl : mY x y (2 * b 2 1 / d 2 + η) 1 - mY x y (2 * b 2 1 / d 2 + η) 6 < slopeB d b y 1 * (mX x y θ 1 - mX x y θ 6)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have S := shape_of hS F hN h12 h23 h3 ne
  have V := flat_of_not hS F hN h12 h23 S.b1 h3.le h3.lt_or
  rw [← hy] at V
  obtain ⟨B0, hub, -⟩ := always hS F hN h12 h23 h3 ne hy θ0 η0
  exact hN (isLocallyRupert_of_seventeen' hS F h12 h23 S.b1 h3.le h3.lt_or ne hy (H.seventeen B0 (slopeE_nonneg F V) hub h5 h1 hl))

/-- **Ten inequalities.** -/
theorem isLocallyRupert_of_ten (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (hd : d 3 < 1 ∨ 1 ≤ d 1) (ne : b 1 3 < d 1 ∨ 1 < d 2) {θ η y : ℝ}
    (hy : y = d 2 / (2 * b 2 1)) (θ0 : 0 < θ) (η0 : 0 ≤ η) (hη : 0 < η ∨ 1 < d 2) (h1 : η ≤ slopeD d b y 1 * θ) (h2 : slopeD d b y 1 * θ ≤ η + 2 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1))
    (H : Ten (slopeB d b y 1) (slopeC y 1) (slopeD d b y 1) (slopeE d b y 1) (mX x y θ) (mY x y (2 * b 2 1 / d 2 + η))) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨-, -, k⟩ := always hS F hN h12 h23 h3 ne hy θ0 η0
  obtain ⟨k1, k2⟩ := k hη
  exact hN (isLocallyRupert_of_thirteen hS F h12 h23 h3 ne hy θ0 η0 H (upper5 hS F hN h12 h23 h3 hd ne hy h1 h2) k1 k2)

/-- The inequality with the lower bound `X 6 - X 5` and the upper bound `DL`. -/
theorem lower5 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (hd : d 3 < 1 ∨ 1 ≤ d 1) (ne : b 1 3 < d 1 ∨ 1 < d 2) {θ η y : ℝ}
    (hy : y = d 2 / (2 * b 2 1)) (θ0 : 0 ≤ θ) (η0 : 0 ≤ η) (h1 : η ≤ 3 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1)) (h2 : slopeD d b y 1 * θ ≤ 5 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1)) :
    mX x y θ 6 - mX x y θ 5 < upperD (slopeB d b y 1) (slopeD d b y 1) (mX x y θ) (mY x y (2 * b 2 1 / d 2 + η)) 5 := by
  have S := shape_of hS F hN h12 h23 h3 ne
  obtain ⟨p, R⟩ := rows_of hS F hN h12 h23 h3 ne
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have V := flat_of_not hS F hN h12 h23 S.b1 h3.le h3.lt_or
  rw [← hy] at V
  have k1 := V.right61 F
  have ey : y = d 2 * (1 / b 2 1) / 2 := by rw [hy]; field_simp
  have hc : (2 * b 2 1 / d 2 + η) * (d 2 * (1 / b 2 1)) = 2 + η * (d 2 * (1 / b 2 1)) := by field_simp
  have hB : slopeB d b y 1 * (d 2 * (1 + D d b 2 1 3 / b 2 1)) = -2 * (d 2 - 1) := by
    have e1 : d 2 * (1 + D d b 2 1 3 / b 2 1) = 2 * (d 2 + (1 + b 2 3 - d 2) * y) := by rw [hy, D]; field_simp; ring
    rw [e1, slopeB]
    field_simp
    ring
  have es : 1 / d 1 - 1 + b 1 3 / d 1 = (1 + b 1 3 - d 1) / d 1 := by field_simp; ring
  have s0 := S.s0
  have u0 := S.u0
  have hD : slopeD d b y 1 * (1 / d 1 - 1 + b 1 3 / d 1 + y) = 1 - b 1 3 / d 1 := by
    have : 1 / d 1 - 1 + b 1 3 / d 1 + y = (1 + b 1 3 - d 1 + d 1 * y) / d 1 := by rw [es]; field_simp
    have σ : 0 < 1 + b 1 3 - d 1 + d 1 * y := by linarith [V.h13]
    rw [this, slopeD]
    field_simp
  have k := R.speed5 S (inv_le hS F hN h12 h23 hd) (θ := θ) (η := η) (E := b 2 3 / d 2 * (1 / d 1 - 1 + b 1 3 / d 1) * (4 * (d 2 * (1 / b 2 1)) + 5 * (1 / d 1 - 1 + b 1 3 / d 1))) (X5 := mX x y θ 5) (Y5 := mY x y (2 * b 2 1 / d 2 + η) 5)
    (X6 := mX x y θ 6) (Y6 := mY x y (2 * b 2 1 / d 2 + η) 6) θ0 η0 hc hB ?_ ?_ ?_ ?_ ?_ ?_
  · refine (lt_div_iff₀ (sub_pos.2 (slopeB_lt_slopeD F V S.b1 ne))).2 ?_
    linarith
  · have : b 2 3 / b 2 1 = b 2 3 / d 2 * (d 2 * (1 / b 2 1)) := by field_simp
    rw [this]; ring
  · rw [← es] at h1 h2
    have a1 := mul_le_mul_of_nonneg_left h1 (half_pos u0).le
    have a2 := mul_le_mul_of_nonneg_left h2 (add_pos s0 (half_pos u0)).le
    rw [← hD]
    generalize slopeD d b y 1 = D at *
    rw [ey]
    linarith
  all_goals
    first | rw [mX, inner_ray', ey] | rw [mY, inner_ray', ey]
    ring

/-- **The nine inequalities**, with the names of `LinearMotionInACell.Seventeen`. -/
structure Nine (B C D E : ℝ) (X Y : Fin 7 → ℝ) : Prop where
  AM_Cm : 0 < upperCm B C X Y
  AM_Dm : 0 < upperD B D X Y 2
  XL_Cm : X 6 - X 5 < upperCm B C X Y
  XL_Dm : X 6 - X 5 < upperD B D X Y 2
  XL_Xl : X 6 - X 5 < X 6 - X 1
  EH_Cm : Y 6 + E * X 6 < (B + E) * upperCm B C X Y
  EH_Dm : Y 6 + E * X 6 < (B + E) * upperD B D X Y 2
  EH_DL : Y 6 + E * X 6 < (B + E) * upperD B D X Y 5
  EH_Xl : Y 6 + E * X 6 < (B + E) * (X 6 - X 1)

/-- **Nine inequalities.** -/
theorem isLocallyRupert_of_nine (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (hd : d 3 < 1 ∨ 1 ≤ d 1) (ne : b 1 3 < d 1 ∨ 1 < d 2) {θ η y : ℝ}
    (hy : y = d 2 / (2 * b 2 1)) (θ0 : 0 < θ) (η0 : 0 ≤ η) (hη : 0 < η ∨ 1 < d 2) (h1 : η ≤ slopeD d b y 1 * θ) (h2 : slopeD d b y 1 * θ ≤ η + 2 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1))
    (h4 : η ≤ 3 * (b 2 3 / d 2) * ((1 + b 1 3 - d 1) / d 1))
    (H : Nine (slopeB d b y 1) (slopeC y 1) (slopeD d b y 1) (slopeE d b y 1) (mX x y θ) (mY x y (2 * b 2 1 / d 2 + η))) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact hN (isLocallyRupert_of_ten hS F h12 h23 h3 hd ne hy θ0 η0 hη h1 h2
    ⟨H.AM_Cm, H.AM_Dm, H.XL_Cm, H.XL_Dm, lower5 hS F hN h12 h23 h3 hd ne hy θ0.le η0 h4 (by linarith), H.XL_Xl, H.EH_Cm, H.EH_Dm, H.EH_DL, H.EH_Xl⟩)

/-- **One rotation for all shapes:** `θ = 5 (d₃ / b₃₁) / D` and `η = 3 d₃ / b₃₁`. -/
theorem isLocallyRupert_of_nine' (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (hd : d 3 < 1 ∨ 1 ≤ d 1) (ne : b 1 3 < d 1 ∨ 1 < d 2) {y : ℝ} (hy : y = d 2 / (2 * b 2 1))
    (H : Nine (slopeB d b y 1) (slopeC y 1) (slopeD d b y 1) (slopeE d b y 1) (mX x y (5 * (d 3 / b 3 1) / slopeD d b y 1)) (mY x y (2 * b 2 1 / d 2 + 3 * (d 3 / b 3 1)))) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have S := shape_of hS F hN h12 h23 h3 ne
  have V := flat_of_not hS F hN h12 h23 S.b1 h3.le h3.lt_or
  rw [← hy] at V
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have D0 : 0 < slopeD d b y 1 := div_pos (by linarith [(div_lt_one d1).1 S.al1]) (by linarith [V.h13])
  have z0 := S.z0
  have e5 : slopeD d b y 1 * (5 * (d 3 / b 3 1) / slopeD d b y 1) = 5 * (d 3 / b 3 1) := mul_div_cancel₀ _ D0.ne'
  have k : d 3 / b 3 1 ≤ b 2 3 / d 2 * ((1 + b 1 3 - d 1) / d 1) := by
    refine le_of_mul_le_mul_right (S.zs.trans_eq ?_) S.u0
    field_simp
    ring
  exact hN (isLocallyRupert_of_nine hS F h12 h23 h3 hd ne hy (by positivity) (by positivity) (Or.inl (by positivity)) (by rw [e5]; linarith) (by rw [e5]; linarith) (by linarith) H)

/-! ### The theorems -/

theorem _root_.MinimalityExtra.tricappedWithCapBehindAParallelPlaneIsLocallyRupert : TricappedWithCapBehindAParallelPlaneIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 ne h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_plane hS F h12 h23 h3 ne h

theorem _root_.MinimalityExtra.tricappedWithNineInequalitiesIsLocallyRupert : TricappedWithNineInequalitiesIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 ne θ η y B C D E v X Y Cm Dm DL Xl θ0 η0 hη k1 k2 k3 a1 a2 H q3
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have eB : slopeB d b y 1 = B := by simp only [slopeB, B]; congr 1; ring
  have eD : slopeD d b y 1 = D := by simp only [slopeD, D, mul_one]
  have eE : slopeE d b y 1 = E := by simp only [slopeE, E, mul_one]
  obtain ⟨p1, q1⟩ := H Cm (by simp)
  obtain ⟨p2, q2⟩ := H Dm (by simp)
  obtain ⟨p4, q4⟩ := H Xl (by simp)
  refine isLocallyRupert_of_nine hS F h12 h23 (h3.imp_right fun h => ⟨h.1, h.2.1, h.2.2.2⟩) (h3.imp_right fun h => h.2.2.1) ne (y := y) (θ := θ) (η := η) rfl θ0 η0 hη (by rw [eD]; exact k1) (by rw [eD]; exact k2) k3 ?_
  rw [eB, eD, eE]
  exact ⟨a1, a2, p1, p2, p4, q1, q2, q3, q4⟩

/-! ### Examples -/

/-- An example for `TricappedWithCapBehindAParallelPlaneIsLocallyRupert`. -/
noncomputable def exP : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[2 / 3, 2 / 9, -1 / 9], !₂[-5 / 7, 9 / 14, 9 / 14], !₂[9 / 13, -8 / 13, 6 / 13]]

theorem exP_solid : Solid exP := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exP j⟫ = ⟪!₂[a, c, e], exP i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], exP j⟫ < ⟪!₂[a, c, e], exP i⟫)) →
      ∃ m, IsOuterNormal exP t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-2) ?_
  on_goal 2 => refine key _ 0 (-3) (-4) ?_
  on_goal 3 => refine key _ (-1) 0 (-6) ?_
  on_goal 4 => refine key _ (-9) 0 (-10) ?_
  on_goal 5 => refine key _ (-9) (-10) 0 ?_
  on_goal 6 => refine key _ (-8) (-9) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-1) ?_
  on_goal 9 => refine key _ 4 1 4 ?_
  on_goal 10 => refine key _ 2 5 5 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exP, inner3] <;> norm_num)

theorem exP_numbers : IsCapWithNumbers exP 1 2 3 5 (5 / 3) (3 / 2) (3 / 2) ∧ IsCapWithNumbers exP 2 1 3 6 (4 / 3) (3 / 2) 1 ∧ IsCapWithNumbers exP 3 1 2 4 (1 / 2) 3 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exP]

theorem exP_isLocallyRupert : IsLocallyRupert (univ.image exP) := by
  obtain ⟨n1, n2, n3⟩ := exP_numbers
  exact tricappedWithCapBehindAParallelPlaneIsLocallyRupert exP _ _ _ _ _ _ _ _ _ exP_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (by norm_num)

open Minimality.LinearMotionInACell (exS exS_solid exS_numbers exS_vectors) in
/-- The example satisfies the nine inequalities with `θ = 15 / 32` and `η = 3 / 16`. -/
theorem exS_nine : IsLocallyRupert (univ.image exS) := by
  obtain ⟨n1, n2, n3⟩ := exS_numbers
  obtain ⟨l, m, w, L, M⟩ := exS_vectors
  refine tricappedWithNineInequalitiesIsLocallyRupert exS _ _ _ _ _ _ _ _ _ exS_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (15 / 32) (3 / 16) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, l, m, w, L, M, real_inner_smul_left, inner_sub_left, inner_add_left, inner3]
    norm_num

/-- An example for `TricappedWithCapBehindAParallelPlaneIsLocallyRupert` with `d 3 = 1`. -/
theorem exW_plane : IsLocallyRupert (univ.image exW) := by
  obtain ⟨n1, n2, n3⟩ := exW_numbers
  exact tricappedWithCapBehindAParallelPlaneIsLocallyRupert exW _ _ _ _ _ _ _ _ _ exW_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inl (by norm_num)) (by norm_num)

/-- This example satisfies also the nine inequalities, with `θ = 4` and `η = 1 / 2`. -/
theorem exW_nine : IsLocallyRupert (univ.image exW) := by
  obtain ⟨n1, n2, n3⟩ := exW_numbers
  obtain ⟨l, m, w, L, M⟩ : exW 1 - exW 0 = !₂[1, 0, -1] ∧ exW 2 - exW 0 = !₂[2, 3, -2] ∧ exW 3 - exW 0 = !₂[0, 0, 3] ∧ exW 5 - exW 0 = !₂[4 / 9, 2, 17 / 9] ∧ exW 6 - exW 0 = !₂[-1 / 4, -3 / 2, 1] := by
    simp [exW]
  refine tricappedWithNineInequalitiesIsLocallyRupert exW _ _ _ _ _ _ _ _ _ exW_solid n1 n2 n3 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inl (by norm_num)) 4 (1 / 2) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, l, m, w, L, M, real_inner_smul_left, inner_sub_left, inner_add_left, inner3]
    norm_num

end Solid

end Minimality.NineInequalities
