module

public import MinimalityExtra.EarlyWall
public import MinimalityExtra.PentagonOutline

/-!
# A bipyramid with a view in front of a vertex

Proof of `BipyramidWithAViewInFrontOfAVertexIsLocallyRupert` and `BipyramidWithAViewInFrontOfAVertexAndAHiddenFaceIsLocallyRupert`.

- `identity`: The sum of five products with weights is a multiple of one product, in every real inner product space and for all numbers `h` and `s`. `no_room`: So six comparisons of heights contradict each other.
- `Front`: The hypotheses for one solid. `Front.map`: They do not change under a linear bijection.
- `Front.pos`, `Front.b_pos`, `Front.slope`, `Front.v3n`, `Front.one_lt_a`, `Front.J_lt`, `Front.h_pos`, `Front.order`, `Front.side`, `Front.bJ`: What the signs of the faces say about the coordinates. No length and no angle occurs. These facts do not have to be hypotheses.
- `Front.heights`: The conclusions of `HeightsInTheViewsInAFacePlane`.
- `Front.rows_w`: `5` and `6` are at least as high as `3` in the view opposite to `front x b h m`. The outline is `5 3 6 1`.
- `outline5`, `outline_v`, `Front.row_v`: `0` is at least as high as `6` in the view along the side `23`. The outline is `0 4 5 2 6`.
- `Front.finish`: The theorem for one solid. `Front.exists_s`: The number `s` for the second statement.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.InFrontOfAVertex

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip outer_of left)
open TwoWalls (view near rows outline_b edge_54 orient)
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of)
open HeightsInAFacePlane (one_lt early_of view_eq all)
open EarlyWall (same_height lower)

/-! ### The identity -/

section Vectors
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Five products with weights. This is true for all `h` and `s`. The weights are chosen such that the products `⟪e, e⟫`, `⟪g, g⟫`, `⟪e, g⟫`, `⟪p, p⟫` and `⟪p, e⟫` cancel. -/
theorem identity {p e g A C : F} {a b m J c k : ℝ} (hC : p = a • C + b • e - m • g) (hA : A = J • p + c • e + k • g) (h s : ℝ) :
    c * h * a * ⟪e - A, C - p⟫ + (k * h - ((1 - J) * (1 - c) * h + J * c * (a - 1))) * a * ⟪C - p, g⟫ + c * (a - 1 + h) * (J * b - (1 - c) * h) * ⟪s • g - e, p⟫ +
      J * ((1 - c) * h - c * (a - 1)) * ⟪b • e - h • p - m • g, A - p⟫ + ((1 - J) * (1 - c) * h + J * c * (a - 1)) * ⟪b • e - h • p - m • g, A - g⟫ =
    -((a - 1 + h) * ((1 - c) * h * (J + k - 1 + c * s) - c * J * (a - 1 - m + s * b))) * ⟪p, g⟫ := by
  have e0 : a • (C - p) = (1 - a) • p - b • e + m • g := by
    have : a • C = p - b • e + m • g := by nth_rw 1 [hC]; module
    rw [smul_sub, this]; module
  have h1 : a * ⟪e - A, C - p⟫ = ⟪e - A, (1 - a) • p - b • e + m • g⟫ := by rw [← e0, real_inner_smul_right]
  have h2 : a * ⟪C - p, g⟫ = ⟪(1 - a) • p - b • e + m • g, g⟫ := by rw [← e0, real_inner_smul_left]
  clear hC e0
  subst hA
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at h1 h2 ⊢
  rw [real_inner_comm p e, real_inner_comm p g, real_inner_comm e g] at *
  linear_combination c * h * h1 + (k * h - ((1 - J) * (1 - c) * h + J * c * (a - 1))) * h2

/-- `p`, `e`, `g`, `A`, `C` are edges from one vertex. The six comparisons of heights are at the views `g`, `s • g - e`, `b • e - h • p - m • g` and `e - A`.
The hypotheses without the last one are possible: `p = (4, 1, 0)`, `e = (0, 2, 0)`, `g = (0, 0, 5)`, `A = (3, 1, 2)`, `C = (3, -2, 2)`: see `ex_front` for the numbers. -/
theorem no_room {p e g A C : F} {a b m J c k h s : ℝ} (hC : p = a • C + b • e - m • g) (hA : A = J • p + c • e + k • g)
    (a1 : 1 ≤ a) (J0 : 0 ≤ J) (J1 : J ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 < h) (bJ : (1 - c) * h ≤ J * b)
    (hx : 0 ≤ ⟪p, g⟫) (hz : 0 < ⟪C, g⟫) (hzx : 0 ≤ ⟪C - p, g⟫) (hT : 0 ≤ ⟪s • g - e, p⟫)
    (r1 : 0 ≤ ⟪b • e - h • p - m • g, A - p⟫) (r2 : 0 ≤ ⟪b • e - h • p - m • g, A - g⟫) (r3 : 0 ≤ ⟪e - A, C - p⟫)
    (hA' : c * (a - 1) ≤ (1 - c) * h) (hC' : c * J * (a - 1 - m + s * b) < (1 - c) * h * (J + k - 1 + c * s)) (hD : c * J * (a - 1) < h * (k - (1 - J) * (1 - c))) : False := by
  have I := identity hC hA h s
  have be := sub_nonneg.2 a1
  have a0 := one_pos.trans_le a1
  have l0 : 0 < k * h - ((1 - J) * (1 - c) * h + J * c * (a - 1)) := by linarith
  have t1 := mul_nonneg (mul_nonneg (mul_nonneg c0 h0.le) a0.le) r3
  have t3 := mul_nonneg (mul_nonneg (mul_nonneg c0 (add_nonneg be h0.le)) (sub_nonneg.2 bJ)) hT
  have t4 := mul_nonneg (mul_nonneg J0 (sub_nonneg.2 hA')) r1
  have t5 := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 J1) (sub_nonneg.2 c1)) h0.le) (mul_nonneg (mul_nonneg J0 c0) be)) r2
  have t2 := mul_nonneg (mul_pos l0 a0).le hzx
  have Y : 0 < (a - 1 + h) * ((1 - c) * h * (J + k - 1 + c * s) - c * J * (a - 1 - m + s * b)) := mul_pos (by linarith) (sub_pos.2 hC')
  rcases hx.eq_or_lt with x0 | x0
  · rw [show ⟪C - p, g⟫ = ⟪C, g⟫ by rw [inner_sub_left, ← x0, sub_zero], ← x0, mul_zero] at I
    linarith [mul_pos (mul_pos l0 a0) hz]
  · linarith [mul_pos Y x0]

end Vectors

/-! ### The hypotheses -/

variable {x : Fin 7 → ℝ³} {σ : ℝ} {U V : Fin 5 → ℝ³} {r a b m i d f J c k h s : ℝ}

/-- The view `b • (x 2 - x 1) - h • (x 6 - x 1) - m • (x 5 - x 1)`. -/
noncomputable def front (x : Fin 7 → ℝ³) (b h m : ℝ) : ℝ³ := b • (x 2 - x 1) - h • (x 6 - x 1) - m • (x 5 - x 1)

theorem inner_front (n : ℝ³) (b h m : ℝ) : ⟪n, front x b h m⟫ = b * ⟪n, x 2 - x 1⟫ - h * ⟪n, x 6 - x 1⟫ - m * ⟪n, x 5 - x 1⟫ := by
  simp only [front, inner_sub_right, real_inner_smul_right]

/-- The hypotheses of both statements. -/
structure Front (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f J c k h : ℝ) : Prop where
  a0 : IsOuterNormal x {0, 1, 5} (U 0)
  a1 : IsOuterNormal x {1, 2, 5} (U 1)
  a2 : IsOuterNormal x {2, 3, 5} (U 2)
  a3 : IsOuterNormal x {3, 4, 5} (U 3)
  a4 : IsOuterNormal x {0, 4, 5} (U 4)
  b0 : IsOuterNormal x {0, 1, 6} (V 0)
  b1 : IsOuterNormal x {1, 2, 6} (V 1)
  b2 : IsOuterNormal x {2, 3, 6} (V 2)
  b3 : IsOuterNormal x {3, 4, 6} (V 3)
  b4 : IsOuterNormal x {0, 4, 6} (V 4)
  hP : x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1)
  hB : x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1)
  hA : x 3 - x 1 = J • (x 6 - x 1) + c • (x 2 - x 1) + k • (x 5 - x 1)
  d0 : 0 < d
  c0 : 0 < c
  r0 : 0 < r
  v3r : ⟪V 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ = 0
  u3r : ⟪U 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ < 0
  u4r : 0 < ⟪U 4, r • (x 5 - x 1) - (x 2 - x 1)⟫
  v0r : 0 < ⟪V 0, r • (x 5 - x 1) - (x 2 - x 1)⟫
  v4n : ⟪V 4, x 1 - x 5⟫ < 0
  h1 : h ≤ 1
  v2w : 0 ≤ ⟪V 2, front x b h m⟫
  u2w : 0 ≤ ⟪U 2, front x b h m⟫
  u3w : ⟪U 3, front x b h m⟫ < 0
  v0v : 0 ≤ ⟪V 0, x 2 - x 3⟫
  u4v : 0 < ⟪U 4, x 2 - x 3⟫
  plane : 1 ≤ i - d + f
  pent : (a - 1) * (f - d - 1) ≤ i * (b - m)
  leA : c * (a - 1) ≤ (1 - c) * h
  ltD : c * J * (a - 1) < h * (k - (1 - J) * (1 - c))

theorem Front.map (W : Front x U V r a b m i d f J c k h) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Front (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) r a b m i d f J c k h := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  have hf : front (fun i => A (x i)) b h m = A (front x b h m) := by simp only [front, map_sub, map_smul]
  have w : ∀ (n : ℝ³) (r : ℝ), ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) n, r • (A (x 5) - A (x 1)) - (A (x 2) - A (x 1))⟫ = ⟪n, r • (x 5 - x 1) - (x 2 - x 1)⟫ := fun n r => by
    simp only [← map_sub, ← map_smul, adjoint_inner]
  exact { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
          hP := by simp only [← map_sub, ← map_smul, ← map_add]; rw [W.hP]
          hB := by simp only [← map_sub, ← map_smul, ← map_add]; rw [W.hB]
          hA := by simp only [← map_sub, ← map_smul, ← map_add]; rw [W.hA]
          d0 := W.d0, c0 := W.c0, r0 := W.r0
          v3r := by rw [w]; exact W.v3r
          u3r := by rw [w]; exact W.u3r
          u4r := by rw [w]; exact W.u4r
          v0r := by rw [w]; exact W.v0r
          v4n := by rw [← map_sub, adjoint_inner]; exact W.v4n
          h1 := W.h1
          v2w := by rw [hf, adjoint_inner]; exact W.v2w
          u2w := by rw [hf, adjoint_inner]; exact W.u2w
          u3w := by rw [hf, adjoint_inner]; exact W.u3w
          v0v := by rw [← map_sub, adjoint_inner]; exact W.v0v
          u4v := by rw [← map_sub, adjoint_inner]; exact W.u4v
          plane := W.plane, pent := W.pent, leA := W.leA, ltD := W.ltD }

/-! ### The numbers -/

theorem Front.bip (W : Front x U V r a b m i d f J c k h) : ∃ σ, Bip x σ 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

theorem Front.ev (W : Front x U V r a b m i d f J c k h) (n : ℝ³) :
    ⟪n, x 6 - x 1⟫ = a * ⟪n, x 0 - x 1⟫ + b * ⟪n, x 2 - x 1⟫ - m * ⟪n, x 5 - x 1⟫ ∧ ⟪n, x 4 - x 1⟫ = i * ⟪n, x 6 - x 1⟫ - d * ⟪n, x 2 - x 1⟫ + f * ⟪n, x 5 - x 1⟫ ∧
      ⟪n, x 3 - x 1⟫ = J * ⟪n, x 6 - x 1⟫ + c * ⟪n, x 2 - x 1⟫ + k * ⟪n, x 5 - x 1⟫ := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [W.hP]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  · conv_lhs => rw [W.hB]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  · conv_lhs => rw [W.hA]
    simp only [inner_add_right, real_inner_smul_right]

/-- The faces at the side `12` say that some coordinates are positive. -/
theorem Front.pos (W : Front x U V r a b m i d f J c k h) : 0 < a ∧ 0 < m ∧ 0 < i ∧ 0 < f ∧ 0 < J ∧ 0 < k := by
  obtain ⟨p1, p2, p3⟩ := W.ev (U 1)
  obtain ⟨q1, q2, q3⟩ := W.ev (V 1)
  simp only [on W.a1 2 1, on W.a1 5 1, mul_zero, add_zero, sub_zero] at p1 p2 p3
  simp only [on W.b1 2 1, on W.b1 6 1, mul_zero, add_zero, sub_zero, zero_add] at q1 q2 q3
  have n6 := off W.a1 6 1
  have n5 := off W.b1 5 1
  have a0 : 0 < a := pos_of_mul_neg_left (b := ⟪U 1, x 0 - x 1⟫) (p1 ▸ n6) (off W.a1 0 1).le
  exact ⟨a0, pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (by linarith [mul_neg_of_pos_of_neg a0 (off W.b1 0 1)]) n5.le,
    pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) (p2 ▸ off W.a1 4 1) n6.le, pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (q2 ▸ off W.b1 4 1) n5.le,
    pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) (p3 ▸ off W.a1 3 1) n6.le, pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (q3 ▸ off W.b1 3 1) n5.le⟩

/-- The face `015` says that `b` is positive. -/
theorem Front.b_pos (W : Front x U V r a b m i d f J c k h) : 0 < b := by
  have e := (W.ev (U 0)).1
  rw [on W.a0 0 1, on W.a0 5 1] at e
  exact pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by linarith [off W.a0 6 1]) (off W.a0 2 1).le

/-- `016` is visible at the wall of `346`. -/
theorem Front.slope (W : Front x U V r a b m i d f J c k h) : r * b < m := by
  have e := (W.ev (V 0)).1
  have w := W.v0r
  rw [on W.b0 6 1, on W.b0 0 1] at e
  rw [inner_sub_right, real_inner_smul_right] at w
  exact sub_pos.1 (pos_of_mul_neg_left (b := ⟪V 0, x 5 - x 1⟫) (by linarith [mul_pos W.b_pos w]) (off W.b0 5 1).le)

/-- `346` is hidden in the view along the edge `15`: The line `34` meets the plane of `1`, `5`, `6` in a point behind the plane of `046`. -/
theorem Front.v3n (W : Front x U V r a b m i d f J c k h) : ⟪V 3, x 1 - x 5⟫ < 0 := by
  obtain ⟨-, -, -, f0, -, k0⟩ := W.pos
  have g4 := W.v4n
  rw [← neg_sub, inner_neg_right, neg_lt_zero] at g4 ⊢
  obtain ⟨-, p2, p3⟩ := W.ev (V 4)
  obtain ⟨-, q2, q3⟩ := W.ev (V 3)
  rw [same_height W.b4 4 6] at p2
  rw [same_height W.b3 4 6] at q2
  rw [same_height W.b3 3 6] at q3
  have n4 := off' W.b4 6 1
  have n3 := off' W.b3 6 1
  have T : 0 < c * f + d * k := add_pos (mul_pos W.c0 f0) (mul_pos W.d0 k0)
  have k1 : (c * i + d * J) * ⟪V 4, x 6 - x 1⟫ < (c + d) * ⟪V 4, x 6 - x 1⟫ := by linarith [mul_pos T g4, mul_lt_mul_of_pos_left (lower W.b4 3 6) W.d0, congrArg (c * ·) p2, congrArg (d * ·) p3]
  have k2 := lt_of_mul_lt_mul_right k1 n4.le
  have k3 := mul_lt_mul_of_pos_right k2 n3
  exact pos_of_mul_pos_right (a := c * f + d * k) (by linarith [congrArg (c * ·) q2, congrArg (d * ·) q3]) T.le

theorem Front.one_lt_a (W : Front x U V r a b m i d f J c k h) : 1 < a := by
  obtain ⟨σ, H⟩ := W.bip
  exact one_lt (b := 1 - r) H W.pos.1 W.b_pos (m := m) (by rw [W.hP]; module) W.v3n (by rw [← view_eq]; exact W.v3r) (by rw [← view_eq]; exact W.v0r)

/-- The signs of `346` say that `J` is smaller than `1`. -/
theorem Front.J_lt (W : Front x U V r a b m i d f J c k h) : J < 1 := by
  obtain ⟨-, -, -, -, -, k0⟩ := W.pos
  have g3 := W.v3n
  have w := W.v3r
  rw [← neg_sub, inner_neg_right, neg_lt_zero] at g3
  rw [inner_sub_right, real_inner_smul_right] at w
  have e := (W.ev (V 3)).2.2
  rw [same_height W.b3 3 6] at e
  have := mul_pos (add_pos (mul_pos W.c0 W.r0) k0) g3
  exact sub_pos.1 (pos_of_mul_pos_left (b := ⟪V 3, x 6 - x 1⟫) (by linarith [congrArg (c * ·) w]) (off' W.b3 6 1).le)

/-- `h` is positive, and `c` is smaller than `1`. -/
theorem Front.h_pos (W : Front x U V r a b m i d f J c k h) : 0 < h ∧ c < 1 := by
  have be := sub_pos.2 W.one_lt_a
  have J1 := sub_pos.2 W.J_lt
  obtain ⟨-, -, -, -, J0, k0⟩ := W.pos
  have k1 := (mul_pos W.c0 be).trans_le W.leA
  have k2 := (mul_pos (mul_pos W.c0 J0) be).trans W.ltD
  have h0 : 0 < h := by
    by_contra! h0
    have c1 : 1 - c ≤ 0 := by
      by_contra! c1
      linarith [mul_nonneg c1.le (neg_nonneg.2 h0)]
    have := mul_nonneg (neg_nonneg.2 h0) (add_pos_of_pos_of_nonneg k0 (mul_nonneg J1.le (neg_nonneg.2 c1))).le
    linarith
  exact ⟨h0, sub_pos.1 (pos_of_mul_pos_left k1 h0.le)⟩

/-- `5` is behind the plane of `046`. -/
theorem Front.order (W : Front x U V r a b m i d f J c k h) : 0 < d * (a - 1 + b - m) + b * (i - d + f - 1) ∧ 0 < b * f - d * m := by
  obtain ⟨f1, f2, -⟩ := W.ev (V 4)
  rw [same_height W.b4 0 6] at f1
  rw [same_height W.b4 4 6] at f2
  have b0 := W.b_pos
  have n0 := off' W.b4 6 1
  have L0 : 0 < b * f - d * m := by
    obtain ⟨e1, e2, -⟩ := W.ev (V 0)
    rw [on W.b0 6 1, on W.b0 0 1] at e1
    rw [on W.b0 6 1] at e2
    refine pos_of_mul_neg_left (b := ⟪V 0, x 5 - x 1⟫) ?_ (off W.b0 5 1).le
    have : (b * f - d * m) * ⟪V 0, x 5 - x 1⟫ = b * ⟪V 0, x 4 - x 1⟫ := by linear_combination -b * e2 - d * e1
    rw [this]; exact mul_neg_of_pos_of_neg b0 (off W.b0 4 1)
  have e : (b * (1 - i) - d * (a - 1)) * ⟪V 4, x 6 - x 1⟫ = (b * f - d * m) * ⟪V 4, x 5 - x 1⟫ := by linear_combination b * f2 + d * f1
  have k1 := mul_lt_mul_of_pos_left (lower W.b4 5 6) L0
  rw [← e] at k1
  have := lt_of_mul_lt_mul_right k1 n0.le
  exact ⟨by linarith, L0⟩

/-- `0` and `1` are on the same side of the plane of `2`, `5`, `6`. -/
theorem Front.side (W : Front x U V r a b m i d f J c k h) : 0 < a - 1 + b - m := by
  obtain ⟨-, -, i0, -, -, -⟩ := W.pos
  by_contra! M
  have k1 : 0 < b * (i - d + f - 1) := by linarith [W.order.1, mul_nonneg W.d0.le (neg_nonneg.2 M)]
  have k2 := pos_of_mul_pos_right k1 W.b_pos.le
  linarith [mul_pos (sub_pos.2 W.one_lt_a) k2, W.pent, mul_nonneg i0.le (neg_nonneg.2 M)]

/-- `015` is visible in the view along the side `23`, because `045` is. -/
theorem Front.bJ (W : Front x U V r a b m i d f J c k h) : 1 - c < J * b := by
  obtain ⟨a0, -, -, -, J0, k0⟩ := W.pos
  obtain ⟨p1, -, p3⟩ := W.ev (U 4)
  obtain ⟨q1, -, q3⟩ := W.ev (U 2)
  rw [same_height W.a4 0 5] at p1
  rw [same_height W.a2 2 5] at q1 q3
  rw [same_height W.a2 3 5] at q3
  have v := W.u4v
  rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, inner_sub_right, p3] at v
  have n4 := off' W.a4 5 1
  have n2 := off' W.a2 5 1
  by_contra! X
  have X := sub_nonneg.2 X
  have k1 : (1 - c - J * b) * ⟪U 2, x 5 - x 1⟫ < (J * (a - m) + k) * ⟪U 2, x 5 - x 1⟫ := by
    linarith [mul_lt_mul_of_pos_left (lower W.a2 0 5) (mul_pos J0 a0), congrArg (J * ·) q1]
  have k2 := lt_of_mul_lt_mul_right k1 n2.le
  have k3 := mul_le_mul_of_nonneg_left (lower W.a4 2 5).le X
  have k4 := mul_lt_mul_of_pos_right k2 n4
  linarith [congrArg (J * ·) p1]

/-! ### The heights -/

/-- The conclusions of `HeightsInTheViewsInAFacePlane` that are used. -/
theorem Front.heights (W : Front x U V r a b m i d f J c k h) (H : Bip x σ 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) :
    (∃ t, FourWalls.Early x U V t (1 - r)) ∧ 0 < ⟪x 0 - x 1, x 5 - x 1⟫ ∧ 0 ≤ ⟪x 0 - x 6, x 5 - x 1⟫ ∧ 0 ≤ ⟪x 6 - x 1, x 5 - x 1⟫ ∧
      ∀ s : ℝ, 0 ≤ ⟪U 3, s • (x 5 - x 1) - (x 2 - x 1)⟫ ∨ ⟪V 0, s • (x 5 - x 1) - (x 2 - x 1)⟫ ≤ 0 → 0 ≤ ⟪s • (x 5 - x 1) - (x 2 - x 1), x 6 - x 1⟫ := by
  have o2 : det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) ≠ 0 := by
    intro e
    have o := orient H
    have : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) = -det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) := by simp only [det3, PiLp.sub_apply]; ring
    rw [this, e, neg_zero, mul_zero] at o
    exact lt_irrefl _ o
  have oo := mul_self_pos.2 o2
  have e3 : det3 (x 3 - x 1) (x 5 - x 1) (x 6 - x 1) = c * det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) := by
    rw [W.hA]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e4 : det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) = -d * det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) := by
    rw [W.hB]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨t, E⟩ := early_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4 (by rw [e3]; linarith [mul_pos W.c0 oo]) (by rw [e4]; linarith [mul_pos W.d0 oo]) W.r0
    (by rw [← view_eq]; exact W.v3r) (by rw [← view_eq]; exact W.u3r) (by rw [← view_eq]; exact W.u4r) (by rw [← view_eq]; exact W.v0r) W.v3n
  obtain ⟨-, -, K⟩ := all E hL
  obtain ⟨k1, k2, k3, k4⟩ := K W.v4n
  refine ⟨⟨t, E⟩, k1, k2, k3, fun s hs => ?_⟩
  rw [view_eq] at hs ⊢
  exact (k4 _ hs).2

/-! ### The quadrilateral `5 3 6 1` -/

/-- `5` and `6` are at least as high as `3` in the view opposite to `front x b h m`. -/
theorem Front.rows_w (W : Front x U V r a b m i d f J c k h) (H : Bip x σ 5 6 U V) {t : ℝ} (E : FourWalls.Early x U V t (1 - r)) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪front x b h m, x 3 - x 6⟫ ∧ 0 ≤ ⟪front x b h m, x 3 - x 5⟫ := by
  obtain ⟨-, m0, -, -, -, -⟩ := W.pos
  have b0 := W.b_pos
  obtain ⟨h0, -⟩ := W.h_pos
  have v0 : ⟪V 0, front x b h m⟫ = 0 := by
    have e := (W.ev (V 0)).1
    rw [on W.b0 6 1, on W.b0 0 1] at e
    rw [inner_front, on W.b0 6 1]; linarith
  have u0 : ⟪U 0, front x b h m⟫ ≤ 0 := by
    have e := (W.ev (U 0)).1
    rw [on W.a0 5 1, on W.a0 0 1] at e
    rw [inner_front, on W.a0 5 1, e]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 W.h1) b0.le) (neg_pos.2 (off W.a0 2 1)).le]
  have u1 : 0 < ⟪U 1, front x b h m⟫ := by
    rw [inner_front, on W.a1 2 1, on W.a1 5 1]; linarith [mul_pos h0 (neg_pos.2 (off W.a1 6 1))]
  have v1 : 0 < ⟪V 1, front x b h m⟫ := by
    rw [inner_front, on W.b1 2 1, on W.b1 6 1]; linarith [mul_pos m0 (neg_pos.2 (off W.b1 5 1))]
  have v3 : ⟪V 3, front x b h m⟫ < 0 := by
    have g3 := W.v3n
    have w := W.v3r
    rw [← neg_sub, inner_neg_right, neg_lt_zero] at g3
    rw [inner_sub_right, real_inner_smul_right] at w
    rw [inner_front]
    linarith [mul_pos (sub_pos.2 W.slope) g3, mul_pos h0 (off' W.b3 6 1), congrArg (b * ·) w]
  have N : ∀ {n y : ℝ³}, ⟪n, front x b h m⟫ < 0 ∨ ⟪n, front x b h m⟫ = 0 ∧ 0 < ⟪n, y⟫ → 0 < ⟪n, -front x b h m⟫ ∨ ⟪n, -front x b h m⟫ = 0 ∧ 0 < ⟪n, y⟫ := fun {n y} h => by
    simpa only [inner_neg_right, neg_pos, neg_eq_zero] using h
  have P : ∀ {n y : ℝ³}, 0 < ⟪n, front x b h m⟫ ∨ 0 = ⟪n, front x b h m⟫ ∧ ⟪n, y⟫ < 0 → 0 < ⟪-n, -front x b h m⟫ ∨ ⟪-n, -front x b h m⟫ = 0 ∧ 0 < ⟪-n, y⟫ := fun {n y} h => by
    rw [inner_neg_neg, inner_neg_left, neg_pos]; exact h.imp id fun e => ⟨e.1.symm, e.2⟩
  have c : -front x b h m ∈ closure {w | HasOutline x w ![5, 3, 6, 1] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5)} := by
    refine near ![U 0, -U 1, -U 2, U 3, V 0, -V 1, -V 2, V 3] _ (x 0 - x 2) ?_ fun w hw =>
      outline_b H E.h3 (hw 0) (TwoWalls.neg_side' (hw 1)) (TwoWalls.neg_side' (hw 2)) (hw 3) (hw 4) (TwoWalls.neg_side' (hw 5)) (TwoWalls.neg_side' (hw 6)) (hw 7)
    intro j
    fin_cases j
    exacts [N (u0.lt_or_eq.imp id fun e => ⟨e, off' W.a0 0 2⟩), P (.inl u1), P (W.u2w.lt_or_eq.imp id fun e => ⟨e, off W.a2 0 2⟩), N (.inl W.u3w),
      N (.inr ⟨v0, off' W.b0 0 2⟩), P (.inl v1), P (W.v2w.lt_or_eq.imp id fun e => ⟨e, off W.b2 0 2⟩), N (.inl v3)]
  have R := rows (r := ![5, 3, 6, 1]) hL (by decide) c
  have r1 := R 2 (by decide) 1 (by decide) 6 3 rfl rfl
  have r2 := R 0 (by decide) 1 (by decide) 5 3 rfl rfl
  rw [inner_neg_left, ← inner_neg_right, neg_sub] at r1 r2
  exact ⟨r1, r2⟩

/-! ### The pentagon `0 4 5 2 6` -/

/-- An outline with five corners. All sides go from `l` to `k` to `j` and so on. -/
theorem outline5 {w : ℝ³} (hx : Function.Injective x) (w0 : w ≠ 0) {i j k l m : Fin 7} (hr : Function.Injective ![i, j, k, l, m]) (e1 : Edge x σ w j i) (e2 : Edge x σ w k j) (e3 : Edge x σ w l k)
    (e4 : Edge x σ w m l) (e5 : Edge x σ w i m) : HasOutline x w ![i, j, k, l, m] := by
  have E : ∀ n : Fin 5, Edge x σ w ((![i, j, k, l, m] : Fin 5 → Fin 7) (n + 1)) ((![i, j, k, l, m] : Fin 5 → Fin 7) n) := by
    intro n; fin_cases n
    exacts [e1, e2, e3, e4, e5]
  have n : ∀ n : Fin 5, n + 1 ≠ n := by decide
  refine EdgeRow.outline_of_sign (σ := -σ) w0 fun p c c1 c2 => ?_
  refine lt_of_lt_of_eq (left hx (hr.ne (n p)) (E p) c c2 c1) ?_
  simp only [LeverPentagon.S, det3, det3_expand, PiLp.sub_apply]; ring

/-- The views with this outline, and the diagonal `02` is in front of `46`. -/
theorem outline_v (H : Bip x σ 5 6 U V) {w : ℝ³} (vol : 0 < σ * PentagonOutline.vol (x 0) (x 4) (x 2) (x 6)) (u0 : 0 < ⟪V 0, w⟫) (u1 : 0 < ⟪U 1, w⟫) (v1 : 0 < ⟪V 1, w⟫)
    (u2 : ⟪U 2, w⟫ < 0) (v2 : ⟪V 2, w⟫ < 0) (u3 : ⟪U 3, w⟫ < 0) (u4 : 0 < ⟪U 4, w⟫) (v4 : ⟪V 4, w⟫ < 0) :
    HasOutline x w ![0, 4, 5, 2, 6] ∧ ∃ y ∈ segment ℝ (x 0) (x 2), ∃ z ∈ segment ℝ (x 4) (x 6), ∃ t : ℝ, 0 < t ∧ y - z = t • w := by
  have e40 : Edge x σ w 4 0 := H.s4p.edge H.hx 6 H.a4 H.b4 u4 v4
  have e06 := H.edge_0q u0 v4
  have e62 := H.edge_q.2.1 v1 v2
  have O : HasOutline x w ![0, 4, 5, 2, 6] := outline5 H.hx (by rintro rfl; simp at u0) (by decide) e40 (edge_54 H u4 u3) (H.edge_p.2.1 u1 u2) e62 e06
  refine ⟨O, ?_⟩
  have E : ∀ p q r : ℝ³, Minimality.det3 p q r = det3 p q r := fun p q r => by simp only [det3_expand, det3]
  have k1 := left H.hx (by decide) e40 2 (by decide) (by decide)
  have k2 := left H.hx (by decide) e06 2 (by decide) (by decide)
  have k3 := left H.hx (by decide) e40 6 (by decide) (by decide)
  have k4 := left H.hx (by decide) e62 4 (by decide) (by decide)
  rw [E] at k1 k2 k3 k4
  refine PentagonOutline.crossing (s := -σ) (lt_of_lt_of_eq k1 ?_) (lt_of_lt_of_eq k2 ?_) (lt_of_lt_of_eq k3 ?_) (lt_of_lt_of_eq k4 ?_) (by linarith) <;> simp only [det3, PiLp.sub_apply] <;> ring

/-- `0` is at least as high as `6` in the view along the side `23`. -/
theorem Front.row_v (W : Front x U V r a b m i d f J c k h) (H : Bip x σ 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫ := by
  obtain ⟨a0, m0, i0, f0, J0, -⟩ := W.pos
  have b0 := W.b_pos
  have be := sub_pos.2 W.one_lt_a
  have M := W.side
  obtain ⟨N, L⟩ := W.order
  obtain ⟨-, c1⟩ := W.h_pos
  have sp : ∀ n : ℝ³, ⟪n, x 2 - x 3⟫ = ⟪n, x 2 - x 1⟫ - ⟪n, x 3 - x 1⟫ := fun n => by rw [← inner_sub_right]; congr 1; abel
  -- the signs
  have u0 : 0 < ⟪U 0, x 2 - x 3⟫ := by
    obtain ⟨e1, -, e3⟩ := W.ev (U 0)
    rw [on W.a0 5 1, on W.a0 0 1] at e1
    rw [on W.a0 5 1, e1] at e3
    rw [sp, e3]
    linarith [mul_pos (sub_pos.2 W.bJ) (neg_pos.2 (off W.a0 2 1))]
  have u1 : 0 < ⟪U 1, x 2 - x 3⟫ := off' W.a1 2 3
  have v1 : 0 < ⟪V 1, x 2 - x 3⟫ := off' W.b1 2 3
  have v4 : ⟪V 4, x 2 - x 3⟫ < 0 := by
    have g4 := W.v4n
    rw [← neg_sub, inner_neg_right, neg_lt_zero] at g4
    obtain ⟨e1, -, e3⟩ := W.ev (V 4)
    rw [same_height W.b4 0 6] at e1
    have w := W.v0v
    obtain ⟨p1, -, p3⟩ := W.ev (V 0)
    rw [on W.b0 6 1, on W.b0 0 1] at p1
    rw [on W.b0 6 1] at p3
    rw [sp, p3] at w
    have kb : 0 ≤ k * b - (1 - c) * m := by
      by_contra! h'
      linarith [mul_pos_of_neg_of_neg h' (off W.b0 5 1), mul_nonneg b0.le w, congrArg ((1 - c) * ·) p1]
    have n4 := off' W.b4 6 1
    rw [sp, e3]
    refine neg_of_mul_neg_right (a := b) ?_ b0.le
    linarith [mul_nonneg kb g4.le, mul_pos (mul_pos (sub_pos.2 c1) be) n4, mul_pos (mul_pos b0 J0) n4, congrArg ((1 - c) * ·) e1]
  -- the relation between the five corners
  obtain ⟨g, hg⟩ : ∃ g, g = b * (d * (a - 1 + b - m) + b * (i - d + f - 1)) := ⟨_, rfl⟩
  have g0 : 0 < g := hg ▸ mul_pos b0 N
  have key : (b * (f * (a - 1 + b) + m * (i - d - 1))) • x 5 + (b * (i * (a - 1 + b - m) + (i - d + f - 1))) • x 6 =
      (a * b * (i - d + f - 1)) • x 0 + (b * (a - 1 + b - m)) • x 4 + g • x 2 := by
    have e4 : x 4 = x 1 + (i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1)) := by rw [← W.hB]; abel
    have e0 : a • x 0 = a • x 1 + ((x 6 - x 1) - b • (x 2 - x 1) + m • (x 5 - x 1)) := by
      have e : a • (x 0 - x 1) = (x 6 - x 1) - b • (x 2 - x 1) + m • (x 5 - x 1) := by rw [W.hP]; module
      rw [← e]; module
    have e0' : (a * b * (i - d + f - 1)) • x 0 = (b * (i - d + f - 1)) • (a • x 0) := by rw [smul_smul]; congr 1; ring
    rw [e0', e0, e4, hg]; module
  have rel : (b * (f * (a - 1 + b) + m * (i - d - 1)) / g) • x 5 + (b * (i * (a - 1 + b - m) + (i - d + f - 1)) / g) • x 6 =
      (a * b * (i - d + f - 1) / g) • x 0 + (b * (a - 1 + b - m) / g) • x 4 + x 2 := by
    have := congrArg (fun y => g⁻¹ • y) key
    simp only [smul_add, smul_smul, inv_mul_cancel₀ g0.ne', one_smul] at this
    simpa only [div_eq_inv_mul] using this
  have pl := sub_nonneg.2 W.plane
  -- the volume
  have hv : 0 < σ * PentagonOutline.vol (x 0) (x 4) (x 2) (x 6) := by
    have T : 0 < f + a⁻¹ * (f * (b - 1) + m * (i - d - 1)) := by
      have k1 := mul_pos (inv_pos.2 a0) (add_pos_of_pos_of_nonneg (mul_pos f0 M) (mul_nonneg m0.le (show 0 ≤ i - d + f - 1 by linarith)))
      have e : a⁻¹ * a = 1 := inv_mul_cancel₀ a0.ne'
      linarith [congrArg (f * ·) e]
    have e4 : x 4 = x 1 + (i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1)) := by rw [← W.hB]; abel
    have e0 : x 0 = x 1 + a⁻¹ • ((x 6 - x 1) - b • (x 2 - x 1) + m • (x 5 - x 1)) := by
      have e : a • (x 0 - x 1) = (x 6 - x 1) - b • (x 2 - x 1) + m • (x 5 - x 1) := by rw [W.hP]; module
      rw [← e, smul_smul, inv_mul_cancel₀ a0.ne', one_smul]; abel
    have e : PentagonOutline.vol (x 0) (x 4) (x 2) (x 6) = (f + a⁻¹ * (f * (b - 1) + m * (i - d - 1))) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      rw [e0, e4]; simp only [PentagonOutline.vol, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; linarith [mul_pos T (orient H)]
  have c : x 2 - x 3 ∈ closure {w | HasOutline x w ![0, 4, 5, 2, 6] ∧ ∃ y ∈ segment ℝ (x 0) (x 2), ∃ z ∈ segment ℝ (x 4) (x 6), ∃ t : ℝ, 0 < t ∧ y - z = t • w} := by
    refine near ![V 0, U 1, V 1, -U 2, -V 2, -U 3, U 4, -V 4] _ (x 1 - x 2) ?_ fun w hw =>
      outline_v H hv (hw 0) (hw 1) (hw 2) (TwoWalls.neg_side' (hw 3)) (TwoWalls.neg_side' (hw 4)) (TwoWalls.neg_side' (hw 5)) (hw 6) (TwoWalls.neg_side' (hw 7))
    intro j
    fin_cases j
    exacts [W.v0v.lt_or_eq.imp id fun e => ⟨e.symm, off' W.b0 1 2⟩, .inl u1, .inl v1, TwoWalls.neg_side (.inr ⟨on W.a2 2 3, off W.a2 1 2⟩), TwoWalls.neg_side (.inr ⟨on W.b2 2 3, off W.b2 1 2⟩),
      TwoWalls.neg_side (.inl (off W.a3 2 3)), .inl W.u4v, TwoWalls.neg_side (.inl v4)]
  refine (pentagonalOutlineInequalities 7 x ![0, 4, 5, 2, 6] _ _ _ _ (by decide) (div_nonneg (mul_nonneg (mul_pos a0 b0).le (by linarith)) g0.le) (div_nonneg (mul_pos b0 M).le g0.le) ?_ rel hL _
    (.inr (.inr (.inl ⟨?_, rfl⟩)))).2 _ c
  · field_simp; rw [hg]; ring
  · rw [← sub_div]
    refine div_nonneg ?_ g0.le
    linarith [mul_nonneg b0.le (sub_nonneg.2 W.pent)]

/-! ### The theorem -/

theorem Front.finish (W : Front x U V r a b m i d f J c k h) (hs : 0 ≤ ⟪U 3, s • (x 5 - x 1) - (x 2 - x 1)⟫ ∨ ⟪V 0, s • (x 5 - x 1) - (x 2 - x 1)⟫ ≤ 0)
    (ltC : c * J * (a - 1 - m + s * b) < (1 - c) * h * (J + k - 1 + c * s)) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨σ, H⟩ := W.bip
  obtain ⟨⟨t, E⟩, z0, zx, x0, T⟩ := W.heights H hL
  obtain ⟨r1, r2⟩ := W.rows_w H E hL
  have r3 := W.row_v H hL
  obtain ⟨h0, c1⟩ := W.h_pos
  rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel] at r1
  rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel] at r2
  rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel] at r3
  rw [show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel] at zx
  exact no_room W.hP W.hA W.one_lt_a.le W.pos.2.2.2.2.1.le W.J_lt.le W.c0.le c1.le h0 (by linarith [W.bJ, mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 W.h1)]) x0 z0 zx (T s hs) r1 r2 r3 W.leA ltC W.ltD

theorem Front.isLocallyRupert (W : Front x U V r a b m i d f J c k h) (hs : 0 ≤ ⟪U 3, s • (x 5 - x 1) - (x 2 - x 1)⟫ ∨ ⟪V 0, s • (x 5 - x 1) - (x 2 - x 1)⟫ ≤ 0)
    (ltC : c * J * (a - 1 - m + s * b) < (1 - c) * h * (J + k - 1 + c * s)) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  refine (W.map A).finish (s := s) ?_ ltC
  simpa only [← map_sub, ← map_smul, adjoint_inner] using hs

/-- If `345` is not visible in the direction from `1` to `6`, then the view in which it is seen from the side is good enough. -/
theorem Front.exists_s (W : Front x U V r a b m i d f J c k h) (H : ⟪U 3, x 6 - x 1⟫ ≤ 0) :
    ∃ s : ℝ, ⟪U 3, s • (x 5 - x 1) - (x 2 - x 1)⟫ = 0 ∧ c * J * (a - 1 - m + s * b) < (1 - c) * h * (J + k - 1 + c * s) := by
  have q := off' W.a3 5 1
  obtain ⟨-, -, -, -, J0, -⟩ := W.pos
  obtain ⟨h0, c1⟩ := W.h_pos
  have e := (W.ev (U 3)).2.2
  rw [same_height W.a3 3 5] at e
  have w := W.u3w
  rw [inner_front] at w
  obtain ⟨s, hs⟩ : ∃ s, ⟪U 3, x 2 - x 1⟫ = s * ⟪U 3, x 5 - x 1⟫ := ⟨⟪U 3, x 2 - x 1⟫ / ⟪U 3, x 5 - x 1⟫, (div_mul_cancel₀ _ q.ne').symm⟩
  refine ⟨s, by rw [inner_sub_right, real_inner_smul_right, hs, sub_self], ?_⟩
  rw [hs] at e w
  refine lt_of_mul_lt_mul_right (a := ⟪U 3, x 5 - x 1⟫) ?_ q.le
  have cJ := mul_pos W.c0 J0
  have k1 := mul_lt_mul_of_pos_left w cJ
  have k2 := mul_nonneg (mul_nonneg J0.le (sub_nonneg.2 W.leA)) q.le
  have k3 := mul_nonneg (mul_nonneg J0.le h0.le) (neg_nonneg.2 H)
  linarith [congrArg ((1 - c) * h * ·) e]

theorem _root_.MinimalityExtra.bipyramidWithAViewInFrontOfAVertexIsLocallyRupert : BipyramidWithAViewInFrontOfAVertexIsLocallyRupert := by
  intro x U V r a b m i d f J c k h s a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hP hB hA c0 d0 w r0 v3r u3r u4r v0r v4n u h1 v2w u2w u3w v v0v u4v plane pent leA ltD hs ltC
  exact Front.isLocallyRupert ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hP, hB, hA, d0, c0, r0, v3r, u3r, u4r, v0r, v4n, h1, v2w, u2w, u3w, v0v, u4v, plane, pent, leA, ltD⟩ hs ltC

theorem _root_.MinimalityExtra.bipyramidWithAViewInFrontOfAVertexAndAHiddenFaceIsLocallyRupert : BipyramidWithAViewInFrontOfAVertexAndAHiddenFaceIsLocallyRupert := by
  intro x U V r a b m i d f J c k h a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hP hB hA c0 d0 w r0 v3r u3r u4r v0r v4n u h1 v2w u2w u3w v v0v u4v plane pent leA ltD H
  have W : Front x U V r a b m i d f J c k h := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hP, hB, hA, d0, c0, r0, v3r, u3r, u4r, v0r, v4n, h1, v2w, u2w, u3w, v0v, u4v, plane, pent, leA, ltD⟩
  obtain ⟨s, hs, ltC⟩ := W.exists_s H
  exact W.isLocallyRupert (.inl hs.ge) ltC

/-! ### Examples -/

/-- The example of `BipyramidWithAViewInFrontOfAVertexIsLocallyRupert`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[3, -2, 2], !₂[0, 0, 0], !₂[0, 2, 0], !₂[3, 1, 2], !₂[2, -1, 5], !₂[0, 0, 5], !₂[4, 0, 0]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[-2, -3, 0], !₂[-1, 0, 0], !₂[1, 15, 6], !₂[3, 6, 5], !₂[-3, -6, 1]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[0, -1, -1], !₂[0, 0, -1], !₂[2, 4, -1], !₂[7, 1, 3], !₂[8, -1, 3]]

/-- The example of `BipyramidWithAViewInFrontOfAVertexAndAHiddenFaceIsLocallyRupert`. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[3, -4, 2], !₂[0, 0, 0], !₂[0, 2, 0], !₂[4, 1, 1], !₂[3, -3, 2], !₂[0, 0, 1], !₂[6, 0, 0]]

noncomputable def exU' : Fin 5 → ℝ³ := ![!₂[-4, -3, 0], !₂[-1, 0, 0], !₂[-1, 4, 8], !₂[-1, 4, 15], !₂[-1, 0, 3]]

noncomputable def exV' : Fin 5 → ℝ³ := ![!₂[0, -1, -2], !₂[0, 0, -1], !₂[1, 3, -1], !₂[5, 1, 9], !₂[2, 0, 3]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, ex', exU', exV', PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))
local macro "sign" : tactic => `(tactic| (simp [ex, exU, exV, ex', exU', exV', front, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))
local macro "point" : tactic => `(tactic| (ext j; fin_cases j <;> simp [ex, ex'] <;> norm_num))

theorem ex_front : Front ex exU exV (2 / 15) (4 / 3) (4 / 3) (8 / 15) (1 / 2) (1 / 2) 1 (3 / 4) (1 / 2) (2 / 5) 1 where
  a0 := outer_of 0 (by face)
  a1 := outer_of 0 (by face)
  a2 := outer_of 30 (by face)
  a3 := outer_of 25 (by face)
  a4 := outer_of 5 (by face)
  b0 := outer_of 0 (by face)
  b1 := outer_of 0 (by face)
  b2 := outer_of 8 (by face)
  b3 := outer_of 28 (by face)
  b4 := outer_of 32 (by face)
  hP := by point
  hB := by point
  hA := by point
  d0 := by norm_num
  c0 := by norm_num
  r0 := by norm_num
  v3r := by sign
  u3r := by sign
  u4r := by sign
  v0r := by sign
  v4n := by sign
  h1 := by norm_num
  v2w := by sign
  u2w := by sign
  u3w := by sign
  v0v := by sign
  u4v := by sign
  plane := by norm_num
  pent := by norm_num
  leA := by norm_num
  ltD := by norm_num

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) :=
  ex_front.isLocallyRupert (s := 1 / 2) (.inl (by sign)) (by norm_num) A

/-- The other statement can't be used for this example with these names of the vertices. -/
theorem ex_visible : 0 < ⟪exU 3, ex 6 - ex 1⟫ := by sign

theorem ex'_front : Front ex' exU' exV' (2 / 9) 2 4 4 (1 / 2) (3 / 2) 2 (2 / 3) (1 / 2) 1 1 where
  a0 := outer_of 0 (by face)
  a1 := outer_of 0 (by face)
  a2 := outer_of 8 (by face)
  a3 := outer_of 15 (by face)
  a4 := outer_of 3 (by face)
  b0 := outer_of 0 (by face)
  b1 := outer_of 0 (by face)
  b2 := outer_of 6 (by face)
  b3 := outer_of 30 (by face)
  b4 := outer_of 12 (by face)
  hP := by point
  hB := by point
  hA := by point
  d0 := by norm_num
  c0 := by norm_num
  r0 := by norm_num
  v3r := by sign
  u3r := by sign
  u4r := by sign
  v0r := by sign
  v4n := by sign
  h1 := by norm_num
  v2w := by sign
  u2w := by sign
  u3w := by sign
  v0v := by sign
  u4v := by sign
  plane := by norm_num
  pent := by norm_num
  leA := by norm_num
  ltD := by norm_num

theorem ex'_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex' i)) := by
  obtain ⟨s, hs, ltC⟩ := ex'_front.exists_s (by sign)
  exact ex'_front.isLocallyRupert (.inl hs.ge) ltC A

end MinimalityExtra.InFrontOfAVertex
