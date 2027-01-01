module

public import MinimalityExtra.EdgeViewOfABipyramid
public import MinimalityExtra.TwoWalls
public import MinimalityExtra.PentagonalBipyramid.Statements1
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# The angles at a vertex of a bipyramid

Proofs of `TwoAnglesFromThreeProducts`, `TwoAnglesAtAVertexOfABipyramid`, `BipyramidWithTwoWallsLocally` and `BipyramidWithTwoWallsAndLowCornerLocally`.

- `two_angles`: The angles between three vectors.
- `Side`: The hypotheses about the views along `16`, `23` and `01`, with the names of the vertices of `EdgeViewOfABipyramid`: The pentagon is `0 4 3 2 1`, so the edges are `46`, `23` and `04`. `Side.map`: They do not change under a linear bijection.
- `Side.row`: The direction of the edge `46` has a positive product with the limits of views with the outline `5 0 6 2`.
- `Side.low`: `5` is at least as high as `0` in the view along the edge `46`.
- `Shadow`: The products of three vectors, in terms of their shadows along the third one. `third_angle`: The angle between the plane `156` and the face `126`. `Shadow.near`: What we know if it is not less than 90 degrees.
- `foot`: A point with a foot between `1` and `6`.
- `closed`: If all four angles are less than 90 degrees, then the solid is locally Rupert.
- `foot_view`: The view perpendicular to `16` in the plane of the face `016`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.AnglesOfABipyramid

open Minimality.TricappedViews (on off off')
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip exists_bip left outer_of)
open EdgeViewOfABipyramid (Quad Turns turn turn_of_edge strictRow quad_closure same unimodal_outline adjoint_inner rename)
open TwoWalls (Walls view inner_view)
open Minimality.SideWall (Edge cycle4 cycle5)

/-! ### Three vectors -/

section Vectors
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem lt_self {a p : F} (h : a ≠ p) (ap : ⟪a, a⟫ ≤ ⟪a, p⟫) : ⟪a, p⟫ < ⟪p, p⟫ := by
  have k := real_inner_self_pos.2 (sub_ne_zero.2 h)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a p] at k
  linarith

theorem two_angles {a p q : F} (h : a ≠ p) (h' : ∀ r : ℝ, a ≠ r • q) (ap : ⟪a, a⟫ ≤ ⟪a, p⟫) (aq : ⟪a, a⟫ ≤ ⟪a, q⟫) (pq : ⟪q, p⟫ ≤ ⟪a, q⟫) :
    0 < ⟪a, q⟫ * ⟪p, p⟫ - ⟪a, p⟫ * ⟪q, p⟫ ∧ 0 < ⟪a, p⟫ * ⟪q, q⟫ - ⟪a, q⟫ * ⟪q, p⟫ := by
  have aa : 0 < ⟪a, a⟫ := real_inner_self_pos.2 fun e => h' 0 (by rw [e, zero_smul])
  have pp := lt_self h ap
  have q0 : q ≠ 0 := by rintro rfl; rw [inner_zero_right] at aq; linarith
  have qq := real_inner_self_pos.2 q0
  constructor
  · have k1 := mul_nonneg (aa.le.trans ap) (sub_nonneg.2 pq)
    have k2 := mul_pos (aa.trans_le aq) (sub_pos.2 pp)
    linarith
  · -- the square of the distance of `a` from the line of `q`
    have k := real_inner_self_pos.2 (sub_ne_zero.2 (h' (⟪a, q⟫ / ⟪q, q⟫)))
    have e : ⟪a - (⟪a, q⟫ / ⟪q, q⟫) • q, a - (⟪a, q⟫ / ⟪q, q⟫) • q⟫ * ⟪q, q⟫ = ⟪a, a⟫ * ⟪q, q⟫ - ⟪a, q⟫ * ⟪a, q⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm a q]
      field_simp
      ring
    have k1 := mul_pos k qq
    rw [e] at k1
    have k2 := mul_nonneg (sub_nonneg.2 ap) qq.le
    have k3 := mul_nonneg (aa.le.trans aq) (sub_nonneg.2 pq)
    linarith

/-- The shadows along `q`. `r` and `m` are the feet of `a` and `p` on the line of `q`, and `α`, `j`, `ρ` are the products of the parts of `a` and `p` that are perpendicular to `q`. -/
structure Shadow (a p q : F) (r m α j ρ : ℝ) : Prop where
  K : 0 < ⟪q, q⟫
  er : ⟪a, q⟫ = r * ⟪q, q⟫
  em : ⟪q, p⟫ = m * ⟪q, q⟫
  hα : ⟪a, a⟫ = α + r * r * ⟪q, q⟫
  hj : ⟪a, p⟫ = j + r * m * ⟪q, q⟫
  hρ : ⟪p, p⟫ = ρ + m * m * ⟪q, q⟫
  r0 : 0 < r
  r1 : r < 1
  mr : m ≤ r
  α0 : 0 < α
  αr : α ≤ r * (1 - r) * ⟪q, q⟫
  αj : α + r * (r - m) * ⟪q, q⟫ ≤ j

theorem exists_shadow {a p q : F} (h' : ∀ r : ℝ, a ≠ r • q) (ap : ⟪a, a⟫ ≤ ⟪a, p⟫) (aq : ⟪a, a⟫ ≤ ⟪a, q⟫) (pq : ⟪q, p⟫ ≤ ⟪a, q⟫) : ∃ r m α j ρ, Shadow a p q r m α j ρ := by
  have aa : 0 < ⟪a, a⟫ := real_inner_self_pos.2 fun e => h' 0 (by rw [e, zero_smul])
  have q0 : q ≠ 0 := by rintro rfl; rw [inner_zero_right] at aq; linarith
  have K := real_inner_self_pos.2 q0
  have rr : ⟪a, q⟫ < ⟪q, q⟫ := lt_self (fun e => h' 1 (by rw [one_smul]; exact e)) aq
  set r := ⟪a, q⟫ / ⟪q, q⟫ with hr
  set m := ⟪q, p⟫ / ⟪q, q⟫ with hm
  have er : ⟪a, q⟫ = r * ⟪q, q⟫ := by rw [hr]; field_simp
  have em : ⟪q, p⟫ = m * ⟪q, q⟫ := by rw [hm]; field_simp
  refine ⟨r, m, ⟪a, a⟫ - r * r * ⟪q, q⟫, ⟪a, p⟫ - r * m * ⟪q, q⟫, ⟪p, p⟫ - m * m * ⟪q, q⟫, K, er, em, by ring, by ring, by ring, div_pos (aa.trans_le aq) K, by rw [hr, div_lt_one K]; exact rr,
    div_le_div_of_nonneg_right pq K.le, ?_, by linarith, by linarith⟩
  refine lt_of_lt_of_eq (real_inner_self_pos.2 (sub_ne_zero.2 (h' r))) ?_
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm a q, er]
  ring

variable {a p q : F} {r m α j ρ : ℝ}

/-- In the view `g • a + n • p - c2 • q`, the origin is at least as high as `q`, and `e0 • a + e1 • p + e2 • q` is at least as high as `p`. -/
theorem Shadow.wall (S : Shadow a p q r m α j ρ) {g c2 n e0 e1 e2 : ℝ} (wq : ⟪g • a + n • p - c2 • q, q⟫ ≤ 0) (we : ⟪g • a + n • p - c2 • q, p⟫ ≤ ⟪g • a + n • p - c2 • q, e0 • a + e1 • p + e2 • q⟫) :
    g * r + n * m - c2 ≤ 0 ∧ 0 ≤ g * e0 * α - (g * (1 - e1) - n * e0) * j - n * (1 - e1) * ρ + (g * r + n * m - c2) * (e0 * r + (e1 - 1) * m + e2) * ⟪q, q⟫ := by
  constructor
  · refine nonpos_of_mul_nonpos_left (b := ⟪q, q⟫) (le_of_eq_of_le ?_ wq) S.K
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_comm q p, S.er, S.em]
    ring
  · refine le_of_le_of_eq (sub_nonneg.2 we) ?_
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm q p, real_inner_comm a p, real_inner_comm a q, S.er, S.em, S.hα, S.hj, S.hρ]
    ring

theorem Shadow.height (S : Shadow a p q r m α j ρ) {e0 e1 e2 : ℝ} (h1 : e1 < 1) (h2 : 0 ≤ e2) (hs : 1 ≤ e0 + e1 + e2) : 0 ≤ e0 * r + (e1 - 1) * m + e2 := by
  have := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 S.mr)
  have := mul_nonneg S.r0.le (sub_nonneg.2 hs)
  have := mul_nonneg (sub_nonneg.2 S.r1.le) h2
  linarith

theorem Shadow.le (S : Shadow a p q r m α j ρ) : α ≤ j := by
  linarith [mul_nonneg (mul_nonneg S.r0.le (sub_nonneg.2 S.mr)) S.K.le, S.αj]

/-- The product that gives the angle at the line of `q` between `p` and `-g • a + c1 • p + c2 • q`. -/
theorem Shadow.angle (S : Shadow a p q r m α j ρ) (g c1 c2 : ℝ) :
    ⟪-g • a + c1 • p + c2 • q, p⟫ * ⟪q, q⟫ - ⟪-g • a + c1 • p + c2 • q, q⟫ * ⟪q, p⟫ = (c1 * ρ - g * j) * ⟪q, q⟫ := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm q p, S.er, S.em, S.hj, S.hρ]
  ring

/-- If the angle is not less than 90 degrees, then `r` and `m` satisfy two inequalities. (`k` and `e0 * c1 * g` are the numbers `k` and `q` in the statements.)
Example: `a = (1, 0, 0)`, `p = (1, 1, 0)`, `q = (1, 0, 1)`, `g = 1`, `c1 = 1`, `c2 = 1`, `n = -1 / 2`, `(e0, e1, e2) = (1, 0, 1)`. -/
theorem Shadow.near (S : Shadow a p q r m α j ρ) {g c1 c2 n e0 e1 e2 k : ℝ} (hc : 0 < c1) (hn : n ≤ 0) (h1 : e1 < 1) (hk : k = (1 - e1) * g * (c1 + n) - e0 * c1 * n) (k0 : 0 ≤ k)
    (w : 0 ≤ g * e0 * α - (g * (1 - e1) - n * e0) * j - n * (1 - e1) * ρ + (g * r + n * m - c2) * (e0 * r + (e1 - 1) * m + e2) * ⟪q, q⟫)
    (W0 : g * r + n * m - c2 ≤ 0) (G : 0 ≤ e0 * r + (e1 - 1) * m + e2) (bad : c1 * ρ ≤ g * j) :
    k * (r - m) ≤ (e0 * c1 * g - k) * (1 - r) ∧ c1 * -(g * r + n * m - c2) * (e0 * r + (e1 - 1) * m + e2) ≤ (e0 * c1 * g - k) * (r * (1 - r)) := by
  have k1 := mul_nonneg (mul_nonneg (neg_nonneg.2 hn) (sub_nonneg.2 h1.le)) (sub_nonneg.2 bad)
  have k2 := mul_nonneg hc.le w
  have k3 : c1 * -(g * r + n * m - c2) * (e0 * r + (e1 - 1) * m + e2) * ⟪q, q⟫ ≤ e0 * c1 * g * α - k * j := by rw [hk]; linarith
  have k4 := mul_nonneg (mul_nonneg (mul_nonneg hc.le (neg_nonneg.2 W0)) G) S.K.le
  have k5 := mul_le_mul_of_nonneg_left S.αj k0
  have k6 := mul_nonneg (mul_nonneg (mul_nonneg k0 S.r0.le) (sub_nonneg.2 S.mr)) S.K.le
  have q0 : 0 ≤ e0 * c1 * g - k := by
    by_contra! h
    linarith [mul_pos (neg_pos.2 h) S.α0]
  have k7 := mul_le_mul_of_nonneg_left S.αr q0
  constructor
  · refine le_of_mul_le_mul_right ?_ (mul_pos S.r0 S.K)
    linarith
  · refine le_of_mul_le_mul_right ?_ S.K
    linarith

/-- The angle between the plane of `p`, `q` and the plane of `c`, `q`, for `c = -g • a + c1 • p + c2 • q`.
Example: `a = (1, 0, 0)`, `p = (1, 1, 0)`, `q = (1, 0, 1)`, `g = 1`, `c1 = 1`, `c2 = 1`, `n = -1 / 2`, `(e0, e1, e2) = (1 / 2, 0, 1)`. -/
theorem third_angle {g c1 c2 n e0 e1 e2 : ℝ} (S : Shadow a p q r m α j ρ)
    (hg : 0 < g) (hc : 0 < c1) (hn : n ≤ 0) (h0 : 0 < e0) (h1 : e1 < 1) (h2 : 0 ≤ e2) (hs : 1 ≤ e0 + e1 + e2) (k : e0 * c1 * (g + n) < (1 - e1) * g * (c1 + n))
    (wq : ⟪g • a + n • p - c2 • q, q⟫ ≤ 0) (we : ⟪g • a + n • p - c2 • q, p⟫ ≤ ⟪g • a + n • p - c2 • q, e0 • a + e1 • p + e2 • q⟫) :
    0 < ⟪-g • a + c1 • p + c2 • q, p⟫ * ⟪q, q⟫ - ⟪-g • a + c1 • p + c2 • q, q⟫ * ⟪q, p⟫ := by
  rw [S.angle]
  refine mul_pos ?_ S.K
  by_contra! bad
  obtain ⟨W0, w⟩ := S.wall wq we
  have q0 := mul_pos (mul_pos h0 hc) hg
  have N := (S.near hc hn h1 rfl (by linarith) w W0 (S.height h1 h2 hs) (sub_nonpos.1 bad)).1
  have n1 := mul_nonneg (show 0 ≤ (1 - e1) * g * (c1 + n) - e0 * c1 * n by linarith) (sub_nonneg.2 S.mr)
  have n2 := mul_pos (sub_pos.2 k) (sub_pos.2 S.r1)
  linarith

/-- `d0 • a + d1 • p + d2 • q` is lower than the origin in the view `r • q - a`, if the product with `-c0 • a + (1 - c1) • p - c2 • q` is large enough. -/
theorem Shadow.low (S : Shadow a p q r m α j ρ) {c0 c1 c2 d0 d1 d2 : ℝ} (hc : 0 < c1) (c1' : c1 ≤ 1) (hd : 0 < d1) (bad : c1 * ρ ≤ -c0 * j)
    (row : 0 ≤ ⟪p - (c0 • a + c1 • p + c2 • q), (d0 • a + d1 • p + d2 • q) - q⟫) (h : 0 < (m - c0 * r - c1 * m - c2) * (1 - d0 * r - d1 * m - d2))
    (h' : (1 - c1) * (c1 * d0 - c0 * d1) * -d0 * (r * (1 - r)) < c1 * d1 * ((m - c0 * r - c1 * m - c2) * (1 - d0 * r - d1 * m - d2))) : 0 < d0 * α + d1 * j := by
  by_contra! high
  set P := (m - c0 * r - c1 * m - c2) * (1 - d0 * r - d1 * m - d2) with hP
  have K := S.K
  have j0 := S.α0.trans_le S.le
  have d0' : d0 < 0 := by
    by_contra! k
    linarith [mul_nonneg k S.α0.le, mul_pos hd j0]
  have R : 0 ≤ -c0 * d0 * α + (-c0 * d1 + (1 - c1) * d0) * j + (1 - c1) * d1 * ρ - P * ⟪q, q⟫ := by
    refine le_of_le_of_eq row ?_
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm q p, real_inner_comm a p, real_inner_comm a q, S.er, S.em, S.hα, S.hj, S.hρ, hP]
    ring
  have c0' : 0 ≤ -c0 := by
    by_contra! k
    have k1 := mul_neg_of_neg_of_pos k j0
    have k2 : ρ < 0 := by
      by_contra! k3; linarith [mul_nonneg hc.le k3]
    have k3 : 0 ≤ ρ * ⟪q, q⟫ := by
      have := real_inner_mul_inner_self_le p q
      rw [real_inner_comm q p, S.em, S.hρ] at this
      linarith
    linarith [mul_neg_of_neg_of_pos k2 K]
  have h1 := mul_nonneg hc.le R
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 c1') hd.le) (sub_nonneg.2 bad)
  have h3 := mul_nonneg (mul_nonneg hc.le c0') (sub_nonneg.2 high)
  have h4 : c1 * P * ⟪q, q⟫ ≤ (1 - c1) * (c1 * d0 - c0 * d1) * j := by linarith
  have T : 0 < (1 - c1) * (c1 * d0 - c0 * d1) := by
    refine pos_of_mul_pos_left (b := j) ?_ j0.le
    exact lt_of_lt_of_le (mul_pos (mul_pos hc h) K) h4
  have h5 := mul_le_mul_of_nonneg_left h4 hd.le
  have h6 := mul_nonneg T.le (sub_nonneg.2 high)
  have h7 := mul_nonneg (mul_nonneg T.le (neg_pos.2 d0').le) (sub_nonneg.2 S.αr)
  have h8 := mul_pos (sub_pos.2 h') K
  linarith

/-- The foot of `y` on the line of `q` is closer to the origin than `q`. Example: `a = (1, 0)`, `p = (1, 1)`, `q = (2, 0)`, `y = -a + p + q / 2`. -/
theorem foot {a p q : F} {y0 y1 y2 : ℝ} (aa : 0 < ⟪a, q⟫) (aq : ⟪a, q⟫ < ⟪q, q⟫) (pq : ⟪q, p⟫ ≤ ⟪a, q⟫) (h1 : 0 ≤ y1) (h2 : y2 ≤ 1) (hs : y0 + y1 + y2 < 1) :
    ⟪q, y0 • a + y1 • p + y2 • q⟫ < ⟪q, q⟫ := by
  simp only [inner_add_right, real_inner_smul_right, real_inner_comm a q]
  linarith [mul_nonneg h1 (sub_nonneg.2 pq), mul_pos aa (sub_pos.2 hs), mul_nonneg (sub_pos.2 aq).le (sub_nonneg.2 h2)]

end Vectors

theorem _root_.MinimalityExtra.twoAnglesFromThreeProducts : TwoAnglesFromThreeProducts := by
  intro F _ _ a p q h h' ap aq pq
  rw [inner_sub_right] at ap aq pq
  have := two_angles h h' (by linarith) (by linarith) (by rw [real_inner_comm q a]; linarith)
  rwa [real_inner_comm q p]

theorem cross_inner (a b c : ℝ³) : ⟪cross a b, cross c b⟫ = ⟪a, c⟫ * ⟪b, b⟫ - ⟪a, b⟫ * ⟪c, b⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-! ### The hypotheses -/

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-- The bipyramid, if the normals are given. -/
theorem bip_of (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1)) (a2 : IsOuterNormal x {2, 3, 5} (U 2)) (a3 : IsOuterNormal x {3, 4, 5} (U 3)) (a4 : IsOuterNormal x {0, 4, 5} (U 4))
    (b0 : IsOuterNormal x {0, 1, 6} (V 0)) (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2)) (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4)) :
    ∃ s, Bip x s 5 6 U V := by
  obtain ⟨s, A, B, H⟩ := exists_bip (x := x) (by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, a0⟩, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, b0⟩, ⟨_, b1⟩, ⟨_, b2⟩, ⟨_, b3⟩, _, b4⟩)
  exact ⟨s, { H with a0 := a0, a1 := a1, a2 := a2, a3 := a3, a4 := a4, b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4 }⟩

/-- A bipyramid with conditions on the views along the edges `46`, `23` and `04`. -/
structure Side (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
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
  w0 : 0 < ⟪U 0, x 6 - x 4⟫
  w1 : 0 < ⟪U 1, x 6 - x 4⟫
  w2 : ⟪U 2, x 6 - x 4⟫ < 0
  k0 : 0 < ⟪U 0, x 2 - x 3⟫
  l0 : 0 < ⟪V 0, x 2 - x 3⟫
  k4 : ⟪U 4, x 2 - x 3⟫ < 0
  l4 : ⟪V 4, x 2 - x 3⟫ < 0
  c1 : 0 ≤ ⟪U 1, x 0 - x 4⟫
  c1' : 0 ≤ ⟪V 1, x 0 - x 4⟫
  c2 : ⟪U 2, x 0 - x 4⟫ ≤ 0
  c2' : ⟪V 2, x 0 - x 4⟫ ≤ 0
  front : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0)

theorem Side.map (W : Side x U V) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Side (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have f := mul_pos (mul_self_pos.2 c0) W.front
  constructor
  iterate 10 first | exact n W.a0 | exact n W.a1 | exact n W.a2 | exact n W.a3 | exact n W.a4 | exact n W.b0 | exact n W.b1 | exact n W.b2 | exact n W.b3 | exact n W.b4
  all_goals simp only [← map_sub, adjoint_inner, hc]
  exacts [W.w0, W.w1, W.w2, W.k0, W.l0, W.k4, W.l4, W.c1, W.c1', W.c2, W.c2', by linarith]

theorem Side.bip (W : Side x U V) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-! ### The quadrilateral -/

/-- The turns of `5 0 6 2` in the projection along the edge `46`. The points `5 0 4 2` are corners of the pentagon that is the outline next to this view. -/
theorem Side.turns (W : Side x U V) (H : Bip x s 5 6 U V) : Turns x s (x 6 - x 4) := by
  have e50 := H.edge_p0 W.w0 (off W.a4 6 4)
  have e25 := H.edge_p.2.1 W.w1 W.w2
  refine ⟨?_, ?_, ?_, turn_of_edge H.hx e25⟩
  · refine lt_of_lt_of_eq (turn_of_edge (c := 4) H.hx e50) ?_
    simp only [turn, det3, PiLp.sub_apply]; ring
  · refine lt_of_lt_of_eq (H.s4q 2 (by decide)) ?_
    simp only [turn, det3, det3_expand, PiLp.sub_apply]; ring
  · refine lt_of_lt_of_eq (left H.hx (by decide) e25 4 (by decide) (by decide)) ?_
    simp only [turn, det3, det3_expand, PiLp.sub_apply]; ring

/-- A view with the outline `5 0 6 2`, next to the view along the edge `23`. -/
theorem Side.exists_quad (W : Side x U V) (H : Bip x s 5 6 U V) : ∃ v, Quad U V v := by
  obtain ⟨v, T⟩ := H.tilt (x 2 - x 3) (x 1 - x 2)
  exact ⟨v, T.Ap 0 (.inl W.k0), T.Ap 1 (.inl (off' W.a1 2 3)), T.An 2 (.inr ⟨on W.a2 2 3, off W.a2 1 2⟩), T.An 4 (.inl W.k4),
    T.Bp 0 (.inl W.l0), T.Bp 1 (.inl (off' W.b1 2 3)), T.Bn 2 (.inr ⟨on W.b2 2 3, off W.b2 1 2⟩), T.Bn 4 (.inl W.l4)⟩

theorem Side.row (W : Side x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (u0 : u ≠ 0) (hu : u ∈ closure {w | Quad U V w}) : 0 < ⟪u, x 6 - x 4⟫ :=
  CrossingOnASegment.row_pos (strictRow H u0 (sub_ne_zero.2 (H.hx.ne (by decide))) (W.turns H) hu) (LinearEquiv.refl ℝ ℝ³) hL

/-- The view along `23` is a limit of views with this outline. -/
theorem Side.mem23 (W : Side x U V) (H : Bip x s 5 6 U V) : x 2 - x 3 ∈ closure {w | Quad U V w} := by
  obtain ⟨v, Q⟩ := W.exists_quad H
  exact quad_closure Q W.k0.le (off' W.a1 2 3).le (on W.a2 2 3).le W.k4.le W.l0.le (off' W.b1 2 3).le (on W.b2 2 3).le W.l4.le

/-- The view along `04` is a limit of views with this outline. -/
theorem Side.mem04 (W : Side x U V) (H : Bip x s 5 6 U V) : x 0 - x 4 ∈ closure {w | Quad U V w} := by
  obtain ⟨v, Q⟩ := W.exists_quad H
  exact quad_closure Q (off' W.a0 0 4).le W.c1 W.c2 (on W.a4 0 4).le (off' W.b0 0 4).le W.c1' W.c2' (on W.b4 0 4).le

/-- The diagonal `56` is in front. -/
theorem Side.rows (W : Side x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 0 - x 4, x 5 - x 0⟫ ∧ 0 ≤ ⟪x 0 - x 4, x 6 - x 0⟫ := by
  have o : 0 < s * det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) := by
    refine lt_of_lt_of_eq (H.s4p.rot 6 (by decide)) ?_
    simp only [det3_expand, det3, PiLp.sub_apply]; ring
  have o' : 0 < s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) := TwoWalls.same' o W.front
  have sub : {w | Quad U V w} ⊆ {w | HasOutline x w ![5, 0, 6, 2] ∧ 0 ≤ det3 (x 0 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 0 - x 5) (x 2 - x 5)} := fun w Q => by
    refine ⟨Quad.outline H Q, same (c := s) ?_ ?_⟩
    · refine lt_of_lt_of_eq (Quad.turns H Q).t0 ?_
      simp only [turn, det3, PiLp.sub_apply]; ring
    · refine lt_of_lt_of_eq o' ?_
      simp only [det3, PiLp.sub_apply]; ring
  have R := TwoWalls.rows (r := ![5, 0, 6, 2]) hL (by decide) (closure_mono sub (W.mem04 H))
  exact ⟨R 0 (by decide) 1 (by decide) 5 0 rfl rfl, R 2 (by decide) 1 (by decide) 6 0 rfl rfl⟩

/-- `2` and `3` have different heights in the view along `46`. -/
theorem Side.pos23 (W : Side x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 < ⟪x 2 - x 3, x 6 - x 4⟫ :=
  W.row H hL (sub_ne_zero.2 (H.hx.ne (by decide))) (W.mem23 H)

theorem Side.pos04 (W : Side x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 < ⟪x 0 - x 4, x 6 - x 4⟫ :=
  W.row H hL (sub_ne_zero.2 (H.hx.ne (by decide))) (W.mem04 H)

/-! ### The pentagon -/

/-- In the view along the edge `46`, `5` and `0` are in the order that excludes unimodality. -/
theorem Side.low (W : Side x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : ⟪x 5 - x 0, x 6 - x 4⟫ ≤ 0 := by
  by_contra! h5
  obtain ⟨w, T⟩ := H.tilt (x 6 - x 4) (x 6 - x 5)
  exact hL (unimodal_outline H (T.Ap 0 (.inl W.w0)) (T.Ap 1 (.inl W.w1)) (T.An 2 (.inl W.w2)) (T.An 3 (.inl (off W.a3 6 4))) (T.An 4 (.inl (off W.a4 6 4))) (T.Bp 2 (.inl (off' W.b2 6 4)))
    (T.Bp 3 (.inr ⟨on W.b3 6 4, off' W.b3 6 5⟩)) (T.Bp 4 (.inr ⟨on W.b4 6 4, off' W.b4 6 5⟩)) T.x0 (T.xp 2 3 (.inl (W.pos23 H hL))) (.inl (T.xp 0 4 (.inl (W.pos04 H hL)))) (.inl (T.xp 5 0 (.inl h5))))

/-- `0` is not on the lines `45` and `46`. -/
theorem Side.off_line (W : Side x U V) : x 0 - x 4 ≠ x 5 - x 4 ∧ ∀ r : ℝ, x 0 - x 4 ≠ r • (x 6 - x 4) := by
  refine ⟨fun e => ?_, fun r e => ?_⟩
  · have := off W.a3 0 4
    rw [e, on W.a3 5 4] at this; exact lt_irrefl _ this
  · have := off W.b3 0 4
    rw [e, real_inner_smul_right, on W.b3 6 4, mul_zero] at this; exact lt_irrefl _ this

/-- The products, for the vectors from `4`. -/
theorem Side.products (W : Side x U V) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ⟪x 0 - x 4, x 0 - x 4⟫ ≤ ⟪x 0 - x 4, x 5 - x 4⟫ ∧ ⟪x 0 - x 4, x 0 - x 4⟫ ≤ ⟪x 0 - x 4, x 6 - x 4⟫ ∧ ⟪x 6 - x 4, x 5 - x 4⟫ ≤ ⟪x 0 - x 4, x 6 - x 4⟫ := by
  obtain ⟨r1, r2⟩ := W.rows H hL
  have r3 := W.low H hL
  rw [← sub_sub_sub_cancel_right (x 5) (x 0) (x 4), inner_sub_right] at r1
  rw [← sub_sub_sub_cancel_right (x 6) (x 0) (x 4), inner_sub_right] at r2
  rw [← sub_sub_sub_cancel_right (x 5) (x 0) (x 4), inner_sub_left, real_inner_comm] at r3
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The names of the vertices -/

/-- The names in the statements, and the names in `Side`. -/
def names : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 5, 6]

theorem image_names (y : Fin 7 → ℝ³) : (univ.image fun i => y (names i)) = univ.image y := by
  have : univ.image names = univ := by decide
  conv_rhs => rw [← this, image_image]
  rfl

theorem side_of (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1)) (a2 : IsOuterNormal x {2, 3, 5} (U 2)) (a3 : IsOuterNormal x {3, 4, 5} (U 3)) (a4 : IsOuterNormal x {0, 4, 5} (U 4))
    (b0 : IsOuterNormal x {0, 1, 6} (V 0)) (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2)) (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4))
    (w2 : 0 < ⟪U 2, x 1 - x 6⟫) (w3 : ⟪U 3, x 1 - x 6⟫ < 0) (w4 : ⟪U 4, x 1 - x 6⟫ < 0)
    (k4 : 0 < ⟪U 4, x 3 - x 2⟫) (l4 : 0 < ⟪V 4, x 3 - x 2⟫) (k0 : ⟪U 0, x 3 - x 2⟫ < 0) (l0 : ⟪V 0, x 3 - x 2⟫ < 0)
    (c3 : 0 ≤ ⟪U 3, x 0 - x 1⟫) (c3' : 0 ≤ ⟪V 3, x 0 - x 1⟫) (c2 : ⟪U 2, x 0 - x 1⟫ ≤ 0) (c2' : ⟪V 2, x 0 - x 1⟫ ≤ 0)
    (f : 0 < det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0)) :
    Side (fun i => x (names i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] := by
  have n : ∀ m : ℝ³, ⟪m, x 6 - x 1⟫ = -⟪m, x 1 - x 6⟫ := fun m => by rw [← inner_neg_right, neg_sub]
  exact ⟨rename a4 names (by decide), rename a3 names (by decide), rename a2 names (by decide), rename a1 names (by decide), rename a0 names (by decide),
    rename b4 names (by decide), rename b3 names (by decide), rename b2 names (by decide), rename b1 names (by decide), rename b0 names (by decide),
    lt_of_lt_of_eq (neg_pos.2 w4) (n _).symm, lt_of_lt_of_eq (neg_pos.2 w3) (n _).symm, lt_of_eq_of_lt (n _) (neg_neg_of_pos w2), k4, l4, k0, l0, c3, c3', c2, c2', f⟩

/-- All facts about an image that is not locally Rupert, for the vectors from `1`. -/
theorem facts {y : Fin 7 → ℝ³} {U' V' : Fin 5 → ℝ³} (W : Side (fun i => y (names i)) U' V') (hL : ¬ IsLocallyRupert (univ.image y)) :
    (⟪y 0 - y 1, y 0 - y 1⟫ ≤ ⟪y 0 - y 1, y 5 - y 1⟫ ∧ ⟪y 0 - y 1, y 0 - y 1⟫ ≤ ⟪y 0 - y 1, y 6 - y 1⟫ ∧ ⟪y 6 - y 1, y 5 - y 1⟫ ≤ ⟪y 0 - y 1, y 6 - y 1⟫) ∧ 0 < ⟪y 3 - y 2, y 6 - y 1⟫ ∧
      (y 0 - y 1 ≠ y 5 - y 1 ∧ ∀ r : ℝ, y 0 - y 1 ≠ r • (y 6 - y 1)) ∧
      0 < ⟪cross (y 0 - y 1) (y 5 - y 1), cross (y 6 - y 1) (y 5 - y 1)⟫ ∧ 0 < ⟪cross (y 0 - y 1) (y 6 - y 1), cross (y 5 - y 1) (y 6 - y 1)⟫ := by
  obtain ⟨s, H⟩ := W.bip
  have hL' : ¬ IsLocallyRupert (univ.image fun i => y (names i)) := by rwa [image_names]
  have P := W.products H hL'
  have O := W.off_line
  have p := W.pos23 H hL'
  change ⟪y 0 - y 1, y 0 - y 1⟫ ≤ ⟪y 0 - y 1, y 5 - y 1⟫ ∧ ⟪y 0 - y 1, y 0 - y 1⟫ ≤ ⟪y 0 - y 1, y 6 - y 1⟫ ∧ ⟪y 6 - y 1, y 5 - y 1⟫ ≤ ⟪y 0 - y 1, y 6 - y 1⟫ at P
  change y 0 - y 1 ≠ y 5 - y 1 ∧ ∀ r : ℝ, y 0 - y 1 ≠ r • (y 6 - y 1) at O
  have T := two_angles O.1 O.2 P.1 P.2.1 P.2.2
  rw [cross_inner, cross_inner, real_inner_comm (y 6 - y 1) (y 5 - y 1)]
  exact ⟨P, p, O, T⟩

theorem _root_.MinimalityExtra.twoAnglesAtAVertexOfABipyramid : TwoAnglesAtAVertexOfABipyramid := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w2 w3 w4 k4 l4 k0 l0 c3 c3' c2 c2' f A hL y
  obtain ⟨⟨p1, p2, p3⟩, h, -, t1, t2⟩ := facts (y := y) ((side_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w2 w3 w4 k4 l4 k0 l0 c3 c3' c2 c2' f).map A) hL
  refine ⟨?_, ?_, ?_, h, t1, t2⟩
  · rw [← sub_sub_sub_cancel_right (y 5) (y 0) (y 1), inner_sub_right]; linarith
  · rw [← sub_sub_sub_cancel_right (y 6) (y 0) (y 1), inner_sub_right]; linarith
  · rw [← sub_sub_sub_cancel_right (y 5) (y 0) (y 1), ← neg_sub (y 6), inner_neg_left, inner_sub_right, real_inner_comm (y 0 - y 1) (y 6 - y 1)]; linarith

/-! ### The theorem -/

/-- At the first wall, `4` is at least as high as `5`. (The other comparisons are in `Walls.rows_a`.) -/
theorem wall_45 {a b : ℝ} (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪view x a, x 4 - x 5⟫ := by
  have G := W.signs H W.hab.le le_rfl
  have c : view x a ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine TwoWalls.near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (x 6 - x 5) ?_ fun w hw =>
      TwoWalls.outline_a H W.h4 (hw 0) (TwoWalls.neg_side' (hw 1)) (TwoWalls.neg_side' (hw 2)) (hw 3) (hw 4) (TwoWalls.neg_side' (hw 5)) (TwoWalls.neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, TwoWalls.neg_side (.inr ⟨G.u1, off W.a1 6 5⟩), TwoWalls.neg_side (.inr ⟨W.u3a, off W.a3 6 5⟩), .inl G.u4, .inl G.v0, TwoWalls.neg_side (.inl G.v1), TwoWalls.neg_side (.inl W.v3a), .inl G.v4]
  exact TwoWalls.rows (r := ![1, 5, 4, 6]) hL (by decide) c 2 (by decide) 1 (by decide) 4 5 rfl rfl

/-- The point with the coordinates `p`. The origin is `1`. -/
noncomputable def point (x : Fin 7 → ℝ³) (p : Fin 3 → ℝ) : ℝ³ := p 0 • (x 0 - x 1) + p 1 • (x 5 - x 1) + p 2 • (x 6 - x 1)

theorem inner_point (m : ℝ³) (p : Fin 3 → ℝ) : ⟪m, point x p⟫ = p 0 * ⟪m, x 0 - x 1⟫ + p 1 * ⟪m, x 5 - x 1⟫ + p 2 * ⟪m, x 6 - x 1⟫ := by
  simp only [point, inner_add_right, real_inner_smul_right]

/-- The plane of `0`, `5`, `6` and the side of `1`. -/
theorem front_of (H : Bip x s 5 6 U V) {d : Fin 3 → ℝ} (h : x 3 - x 1 = point x d) (hd : d 0 + d 1 + d 2 < 1) :
    0 < det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) := by
  have o : det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) ≠ 0 := by
    intro e
    have := H.s0p 6 (by decide)
    have e' : -Minimality.det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) = -det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) := by simp only [det3_expand, det3]; ring
    rw [e', e, neg_zero, mul_zero] at this
    exact lt_irrefl _ this
  have e : det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) = (1 - (d 0 + d 1 + d 2)) * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) := by
    have h3 : x 3 - x 0 = point x d - (x 0 - x 1) := by rw [← h]; abel
    rw [h3]
    simp only [point, det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [e, mul_assoc]
  exact mul_pos (sub_pos.2 hd) (mul_self_pos.2 o)

theorem pos_of {p m : ℝ} (h : p * m < 0) (h' : m < 0) : 0 < p := by
  by_contra! k; linarith [mul_nonneg_of_nonpos_of_nonpos k h'.le]

/-- `i` is on the same side of the plane `016` as `5`, and on the same side of the plane `015` as `6`. -/
theorem coord_pos (H : Bip x s 5 6 U V) {i : Fin 7} (hi : i = 2 ∨ i = 3 ∨ i = 4) {p : Fin 3 → ℝ} (h : x i - x 1 = point x p) : 0 < p 1 ∧ 0 < p 2 := by
  constructor
  · have k : ⟪V 0, x i - x 1⟫ < 0 := by rcases hi with rfl | rfl | rfl <;> exact off H.b0 _ _
    rw [h, inner_point, on H.b0 0 1, on H.b0 6 1, mul_zero, mul_zero, zero_add, add_zero] at k
    exact pos_of k (off H.b0 5 1)
  · have k : ⟪U 0, x i - x 1⟫ < 0 := by rcases hi with rfl | rfl | rfl <;> exact off H.a0 _ _
    rw [h, inner_point, on H.a0 0 1, on H.a0 5 1, mul_zero, mul_zero, zero_add, zero_add] at k
    exact pos_of k (off H.a0 6 1)

/-- The side of the plane `156`. -/
theorem side_det {i : Fin 7} {p : Fin 3 → ℝ} (h : x i - x 1 = point x p) : det3 (x i - x 5) (x 1 - x 5) (x 6 - x 5) = p 0 * det3 (x 0 - x 5) (x 1 - x 5) (x 6 - x 5) := by
  have : x i - x 5 = point x p - (x 5 - x 1) := by rw [← h]; abel
  rw [this]
  simp only [point, det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- The signs of the coordinates of `2` and `4`. -/
theorem signs (H : Bip x s 5 6 U V) {c e : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) (he : x 4 - x 1 = point x e)
    (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0) : c 0 < 0 ∧ 0 < e 0 := by
  have c0 : c 0 < 0 := by
    have h := on H.b1 2 1
    rw [hc, inner_point, on H.b1 6 1, mul_zero, add_zero] at h
    have h' := mul_neg_of_pos_of_neg (coord_pos H (.inl rfl) hc).1 (off H.b1 5 1)
    by_contra! k
    linarith [mul_nonpos_of_nonneg_of_nonpos k (off H.b1 0 1).le]
  refine ⟨c0, ?_⟩
  rw [side_det he, side_det hc] at h4
  by_contra! k
  linarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos k c0.le) (mul_self_nonneg (det3 (x 0 - x 5) (x 1 - x 5) (x 6 - x 5)))]

/-- The normal of the face `045`: the products with the vectors from `1`. -/
theorem normal4 (H : Bip x s 5 6 U V) : ⟪U 4, x 0 - x 1⟫ = ⟪U 4, x 5 - x 1⟫ ∧ ⟪U 4, x 4 - x 1⟫ = ⟪U 4, x 5 - x 1⟫ ∧ ⟪U 4, x 6 - x 1⟫ < ⟪U 4, x 5 - x 1⟫ ∧ 0 < ⟪U 4, x 5 - x 1⟫ := by
  have t : ∀ i j k, x i - x k = (x i - x j) + (x j - x k) := fun i j k => by abel
  refine ⟨?_, ?_, ?_, off' H.a4 5 1⟩
  · rw [t 0 5 1, inner_add_right, on H.a4 0 5, zero_add]
  · rw [t 4 5 1, inner_add_right, on H.a4 4 5, zero_add]
  · rw [t 6 5 1, inner_add_right]; linarith [off H.a4 6 5]

/-- `4` is beyond the plane `056`. If `045` is hidden in the view along `16`, then `4` is closer to the plane `016` than `5`. -/
theorem coord4 (H : Bip x s 5 6 U V) {e : Fin 3 → ℝ} (he : x 4 - x 1 = point x e) (e0 : 0 < e 0) : 1 < e 0 + e 1 + e 2 ∧ (⟪U 4, x 1 - x 6⟫ < 0 → e 1 < 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := normal4 H
  have e2 := (coord_pos H (.inr (.inr rfl)) he).2
  rw [he, inner_point, h1] at h2
  refine ⟨?_, fun h => ?_⟩
  · by_contra! k
    linarith [mul_lt_mul_of_pos_left h3 e2, mul_nonneg (sub_nonneg.2 k) h4.le]
  · rw [← neg_sub, inner_neg_right, neg_neg_iff_pos] at h
    by_contra! k
    linarith [mul_pos e2 h, mul_pos e0 h4, mul_nonneg (sub_nonneg.2 k) h4.le]

/-- If `3` is not beyond the plane `056`, then the plane `156` separates it from `0`. -/
theorem coord3 (H : Bip x s 5 6 U V) {d : Fin 3 → ℝ} (hd : x 3 - x 1 = point x d) (ds : d 0 + d 1 + d 2 < 1) : d 0 < 0 := by
  have d2 := (coord_pos H (.inr (.inl rfl)) hd).2
  by_contra! k
  have t : ∀ i j k, x i - x k = (x i - x j) + (x j - x k) := fun i j k => by abel
  have h1 : ⟪U 2, x 3 - x 1⟫ = ⟪U 2, x 5 - x 1⟫ := by rw [t 3 5 1, inner_add_right, on H.a2 3 5, zero_add]
  have h2 : ⟪U 2, x 0 - x 1⟫ < ⟪U 2, x 5 - x 1⟫ := by rw [t 0 5 1, inner_add_right]; linarith [off H.a2 0 5]
  have h3 : ⟪U 2, x 6 - x 1⟫ < ⟪U 2, x 5 - x 1⟫ := by rw [t 6 5 1, inner_add_right]; linarith [off H.a2 6 5]
  have h4 := off' H.a2 5 1
  rw [hd, inner_point] at h1
  linarith [mul_le_mul_of_nonneg_left h2.le k, mul_lt_mul_of_pos_left h3 d2, mul_pos (sub_pos.2 ds) h4]

theorem view_point {c : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) (a : ℝ) : view x a = (-c 0) • (x 0 - x 1) + (1 - a - c 1) • (x 5 - x 1) - c 2 • (x 6 - x 1) := by
  have h1 : view x a = (1 - a) • (x 5 - x 1) - point x c := by rw [← hc, view]; module
  rw [h1, point]; module

/-- The wall `a` is before the edge. -/
theorem wall_lt (H : Bip x s 5 6 U V) {a : ℝ} {c e : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) (c0 : c 0 < 0) (e0 : 0 < e 0) (e1 : e 1 < 1) (h : 0 < ⟪U 4, view x a⟫) (h' : ⟪U 4, x 1 - x 6⟫ < 0)
    (k : e 0 * c 1 * (1 - a - c 0 - c 1) < (1 - e 1) * -c 0 * (1 - a)) : a < 1 := by
  obtain ⟨h1, -, -, h4⟩ := normal4 H
  obtain ⟨c1, c2⟩ := coord_pos H (.inl rfl) hc
  rw [← neg_sub, inner_neg_right, neg_neg_iff_pos] at h'
  rw [view_point hc, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, h1] at h
  have g : 0 < 1 - a - c 0 - c 1 := by
    by_contra! k
    linarith [mul_nonneg (neg_nonneg.2 k) h4.le, mul_pos c2 h']
  by_contra! a1
  linarith [mul_pos (mul_pos e0 c1) g, mul_nonneg (mul_nonneg (sub_pos.2 e1).le (neg_pos.2 c0).le) (sub_nonneg.2 a1)]

/-- The view of the wall `a` in the plane of the face `016`. -/
theorem wall_sign {a b : ℝ} (W : Walls x U V a b) (H : Bip x s 5 6 U V) {c : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) : 1 - a - c 1 < 0 := by
  have h := (W.signs H W.hab.le le_rfl).v0
  rw [view_point hc, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, on W.b0 0 1, on W.b0 6 1, mul_zero, mul_zero, zero_add, sub_zero] at h
  by_contra! k
  linarith [mul_nonpos_of_nonneg_of_nonpos k (off W.b0 5 1).le]

theorem map_point (A : ℝ³ ≃ₗ[ℝ] ℝ³) {i : Fin 7} {p : Fin 3 → ℝ} (h : x i - x 1 = point x p) : A (x i) - A (x 1) = point (fun i => A (x i)) p := by
  rw [← map_sub, h]; simp only [point, map_add, map_smul, map_sub]

/-- If the angle with the face `126` is less than 90 degrees, too, then the solid is locally Rupert. -/
theorem closed {a b t : ℝ} {d e : Fin 3 → ℝ} {U' V' : Fin 5 → ℝ³} (W : Walls x U V a b) (S : Side (fun i => x (names i)) U' V') (hd : x 3 - x 1 = point x d) (he : x 4 - x 1 = point x e)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (ts : (1 - t) * (d 0 + d 1 + d 2) + t * (e 0 + e 1 + e 2) < 1) (t2 : (1 - t) * d 2 + t * e 2 ≤ 1) (hL : ¬ IsLocallyRupert (univ.image x))
    (g4 : 0 < ⟪cross (x 2 - x 1) (x 6 - x 1), cross (x 5 - x 1) (x 6 - x 1)⟫) : False := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨⟨p1, p2, p3⟩, p4, ⟨n5, n6⟩, g1, g2⟩ := facts S hL
  obtain ⟨e1', -⟩ := coord_pos H (.inr (.inr rfl)) he
  obtain ⟨d1, -⟩ := coord_pos H (.inr (.inl rfl)) hd
  have aa := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (show (0 : Fin 7) ≠ 1 by decide)))
  -- the angle with the face `125`
  have g3 : 0 < ⟪cross (x 2 - x 1) (x 5 - x 1), cross (x 6 - x 1) (x 5 - x 1)⟫ := by
    refine lt_of_lt_of_eq (W.acute.resolve_left hL) ?_
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  -- the plane of `1`, `5`, `6`
  let σ : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 5, 6]
  have im : (univ.image fun i => x (σ i)) = univ.image x := by
    have : univ.image σ = univ := by decide
    conv_rhs => rw [← this, image_image]
    rfl
  refine hL (im ▸ planeThroughTwoEdgesAtSmallAnglesLocally (fun i => x (σ i)) ?_ ?_ ?_)
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, rename W.a1 σ (by decide)⟩, ⟨_, rename W.a2 σ (by decide)⟩, ⟨_, rename W.a3 σ (by decide)⟩, ⟨_, rename W.a4 σ (by decide)⟩, ⟨_, rename W.a0 σ (by decide)⟩,
      ⟨_, rename W.b1 σ (by decide)⟩, ⟨_, rename W.b2 σ (by decide)⟩, ⟨_, rename W.b3 σ (by decide)⟩, ⟨_, rename W.b4 σ (by decide)⟩, _, rename W.b0 σ (by decide)⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨g3, g4⟩, g1, g2⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨fun _ h => ?_, fun _ h => .inr ?_, fun h _ => .inl ?_⟩
    · -- the edge `23`
      change ⟪x 3 - x 2, x 6 - x 1⟫ = 0 at h
      exact absurd h p4.ne'
    · -- the edge `34`
      change ⟪x 4 - x 3, x 6 - x 1⟫ = 0 at h
      change 0 < ⟪x 1 - x 6, x 3 - x 6⟫
      have F := foot (y0 := (1 - t) * d 0 + t * e 0) (y1 := (1 - t) * d 1 + t * e 1) (y2 := (1 - t) * d 2 + t * e 2) (aa.trans_le p2) (lt_self (fun e => n6 1 (by rw [one_smul]; exact e)) p2) p3
        (add_nonneg (mul_nonneg (sub_nonneg.2 t1) d1.le) (mul_nonneg t0 e1'.le)) t2 (by linarith)
      have y : ((1 - t) * d 0 + t * e 0) • (x 0 - x 1) + ((1 - t) * d 1 + t * e 1) • (x 5 - x 1) + ((1 - t) * d 2 + t * e 2) • (x 6 - x 1) = (x 3 - x 1) + t • (x 4 - x 3) := by
        have h1 : x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) := by abel
        rw [h1, hd, he]; simp only [point]; module
      rw [y, inner_add_right, real_inner_smul_right, real_inner_comm (x 4 - x 3), h, mul_zero, add_zero] at F
      rw [← neg_sub (x 6), inner_neg_left, ← sub_sub_sub_cancel_right (x 3) (x 6) (x 1), inner_sub_right]
      linarith
    · -- the edge `04`
      change ⟪x 0 - x 4, x 5 - x 1⟫ = 0 at h
      change 0 < ⟪x 1 - x 5, x 4 - x 5⟫
      have F := lt_self n5 p1
      have h1 : x 4 - x 5 = (x 0 - x 1) - (x 5 - x 1) - (x 0 - x 4) := by abel
      rw [← neg_sub (x 5), inner_neg_left, h1, inner_sub_right, inner_sub_right, real_inner_comm (x 0 - x 4), h, real_inner_comm (x 0 - x 1)]
      linarith

/-- The two comparisons at the wall `a`, for the vectors from `1`. -/
theorem wall_rows {a b : ℝ} (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) {c e : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) (he : x 4 - x 1 = point x e) :
    ⟪(-c 0) • (x 0 - x 1) + (1 - a - c 1) • (x 5 - x 1) - c 2 • (x 6 - x 1), x 6 - x 1⟫ ≤ 0 ∧
      ⟪(-c 0) • (x 0 - x 1) + (1 - a - c 1) • (x 5 - x 1) - c 2 • (x 6 - x 1), x 5 - x 1⟫ ≤ ⟪(-c 0) • (x 0 - x 1) + (1 - a - c 1) • (x 5 - x 1) - c 2 • (x 6 - x 1), point x e⟫ := by
  have r1 := (W.rows_a H hL).2.1
  have r2 := wall_45 W H hL
  rw [← neg_sub (x 6), inner_neg_right] at r1
  rw [← sub_sub_sub_cancel_right (x 4) (x 5) (x 1), inner_sub_right, he] at r2
  rw [view_point hc] at r1 r2
  exact ⟨by linarith, sub_nonneg.1 r2⟩

theorem closed_of_lt {a b t : ℝ} {c d e : Fin 3 → ℝ} {U' V' : Fin 5 → ℝ³} (W : Walls x U V a b) (S : Side (fun i => x (names i)) U' V') (hc : x 2 - x 1 = point x c) (hd : x 3 - x 1 = point x d) (he : x 4 - x 1 = point x e)
    (e1 : e 1 < 1) (k : e 0 * c 1 * (1 - a - c 0 - c 1) < (1 - e 1) * -c 0 * (1 - a)) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ts : (1 - t) * (d 0 + d 1 + d 2) + t * (e 0 + e 1 + e 2) < 1) (t2 : (1 - t) * d 2 + t * e 2 ≤ 1) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨⟨p1, p2, p3⟩, -, ⟨-, n6⟩, -, -⟩ := facts S hL
  obtain ⟨c0', e0'⟩ := signs H hc he W.h4
  obtain ⟨r, m, α, j, ρ, Sh⟩ := exists_shadow n6 p1 p2 p3
  obtain ⟨r1, r2⟩ := wall_rows W H hL hc he
  have := third_angle (c1 := c 1) (c2 := c 2) Sh (neg_pos.2 c0') (coord_pos H (.inl rfl) hc).1 (wall_sign W H hc).le e0' e1 (coord_pos H (.inr (.inr rfl)) he).2.le (coord4 H he e0').1.le (by linarith) r1 r2
  refine closed W S hd he t0 t1 ts t2 hL ?_
  rw [neg_neg] at this
  rw [cross_inner, hc, real_inner_comm (x 6 - x 1) (x 5 - x 1)]
  exact this

/-! ### The view perpendicular to the edge `16` -/

theorem edge_52 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 2, w⟫) (h' : ⟪U 1, w⟫ < 0) : Edge x s w 5 2 := H.s2p.rot.rot.edge H.hx 1 H.a2 H.a1 h h'
theorem edge_51 (H : Bip x s 5 6 U V) (h : 0 < ⟪U 1, w⟫) (h' : ⟪U 0, w⟫ < 0) : Edge x s w 5 1 := H.s1p.rot.rot.edge H.hx 0 H.a1 H.a0 h h'
theorem edge_16 (H : Bip x s 5 6 U V) (h : 0 < ⟪V 1, w⟫) (h' : ⟪V 0, w⟫ < 0) : Edge x s w 1 6 := H.s1q.rot.edge H.hx 0 H.b1 H.b0 h h'

/-- The outline `3 5 2 1 6` or `3 5 1 6` is unimodal, if `1` is higher than `6`, `6` is higher than `3`, and `5` is lower than `1` and `2`. -/
theorem unimodal_outline' (H : Bip x s 5 6 U V) (u0 : ⟪U 0, w⟫ < 0) (u1 : ⟪U 1, w⟫ ≠ 0) (u2 : 0 < ⟪U 2, w⟫) (u3 : ⟪U 3, w⟫ < 0) (v0 : ⟪V 0, w⟫ < 0) (v1 : 0 < ⟪V 1, w⟫) (v2 : 0 < ⟪V 2, w⟫) (v3 : ⟪V 3, w⟫ < 0)
    (h12 : ⟪x 1, w⟫ ≠ ⟪x 2, w⟫) (h61 : ⟪x 6, w⟫ < ⟪x 1, w⟫) (h36 : ⟪x 3, w⟫ < ⟪x 6, w⟫) (h51 : ⟪x 5, w⟫ < ⟪x 1, w⟫) (h52 : ⟪x 5, w⟫ < ⟪x 2, w⟫) : IsLocallyRupert (univ.image x) := by
  have w0 : w ≠ 0 := by rintro rfl; simp at u0
  have e35 := H.edge_p.2.2.1 u2 u3
  have e63 := H.edge_q.2.2.1 v2 v3
  have e16 := edge_16 H v1 v0
  rcases lt_or_gt_of_ne u1 with k | k
  · have e52 := edge_52 H u2 k
    have e21 := H.edge_ring.1 v1 k
    rcases lt_or_gt_of_ne h12 with h | h
    · exact cycle5 H.hx H.s0 w0 e21 e16 e63 e35 e52 (.inl h) (.inl h61) (.inl h36) (.inr h52)
    · exact cycle5 H.hx H.s0 w0 e16 e63 e35 e52 e21 (.inl h61) (.inl h36) (.inr h52) (.inr h)
  · exact cycle4 H.hx H.s0 w0 e16 e63 e35 (edge_51 H k u0) (.inl h61) (.inl h36) (.inr h51)

/-- The view `r • (x 6 - x 1) - (x 0 - x 1)` for the foot `r`. -/
theorem foot_view (H : Bip x s 5 6 U V) {α j ρ r m : ℝ} (S : Shadow (x 0 - x 1) (x 5 - x 1) (x 6 - x 1) r m α j ρ) {c d : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) (hd : x 3 - x 1 = point x d) (c0 : c 0 < 0) (c1 : c 1 ≤ 1)
    (u2 : 0 < ⟪U 2, r • (x 6 - x 1) - (x 0 - x 1)⟫) (v2 : 0 < ⟪V 2, r • (x 6 - x 1) - (x 0 - x 1)⟫) (u3 : ⟪U 3, r • (x 6 - x 1) - (x 0 - x 1)⟫ < 0) (v3 : ⟪V 3, r • (x 6 - x 1) - (x 0 - x 1)⟫ < 0)
    (low : 0 < d 0 * α + d 1 * j) : IsLocallyRupert (univ.image x) := by
  have ev : ∀ n : ℝ³, ⟪n, r • (x 6 - x 1) - (x 0 - x 1)⟫ = r * ⟪n, x 6 - x 1⟫ - ⟪n, x 0 - x 1⟫ := fun n => by rw [inner_sub_right, real_inner_smul_right]
  have j0 := S.α0.trans_le S.le
  -- the heights
  have a6 : ⟪x 6 - x 1, r • (x 6 - x 1) - (x 0 - x 1)⟫ = 0 := by rw [ev, real_inner_comm (x 0 - x 1), S.er]; ring
  have a5 : ⟪x 5 - x 1, r • (x 6 - x 1) - (x 0 - x 1)⟫ = -j := by rw [ev, real_inner_comm (x 6 - x 1), real_inner_comm (x 0 - x 1), S.em, S.hj]; ring
  have a0 : ⟪x 0 - x 1, r • (x 6 - x 1) - (x 0 - x 1)⟫ = -α := by rw [ev, S.er, S.hα]; ring
  have ap : ∀ p : Fin 3 → ℝ, ⟪point x p, r • (x 6 - x 1) - (x 0 - x 1)⟫ = -(p 0 * α + p 1 * j) := fun p => by
    rw [real_inner_comm, inner_point, real_inner_comm (x 0 - x 1), real_inner_comm (x 5 - x 1), real_inner_comm (x 6 - x 1), a0, a5, a6]; ring
  have a2 := ap c
  have a3 := ap d
  rw [← hc] at a2
  rw [← hd] at a3
  have t : ∀ i k, ⟪x i - x k, r • (x 6 - x 1) - (x 0 - x 1)⟫ = ⟪x i - x 1, r • (x 6 - x 1) - (x 0 - x 1)⟫ - ⟪x k - x 1, r • (x 6 - x 1) - (x 0 - x 1)⟫ := fun i k => by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  -- the tilt
  obtain ⟨η, v1', -, v0'⟩ := LevelSideInAFacePlane.direction (m := V 0) (T := x 1 - x 6) (Q := x 5 - x 1) (sub_ne_zero.2 (H.hx.ne (by decide))) (on H.b0 1 6) (off H.b0 5 1)
  obtain ⟨w, T⟩ := H.tilt (r • (x 6 - x 1) - (x 0 - x 1)) (-V 0 + η • (x 1 - x 6))
  refine unimodal_outline' H (T.An 0 (.inl ?_)) (T.A0 1) (T.Ap 2 (.inl u2)) (T.An 3 (.inl u3)) (T.Bn 0 (.inr ⟨?_, v0'⟩)) (T.Bp 1 (.inl ?_)) (T.Bp 2 (.inl v2)) (T.Bn 3 (.inl v3)) (T.x0 1 2 (by decide))
    (T.xp 1 6 (.inr ⟨?_, v1'⟩)) (T.xp 6 3 (.inl ?_)) (T.xp 1 5 (.inl ?_)) (T.xp 2 5 (.inl ?_))
  · rw [ev, on H.a0 0 1, sub_zero]; exact mul_neg_of_pos_of_neg S.r0 (off H.a0 6 1)
  · rw [ev, on H.b0 0 1, on H.b0 6 1]; ring
  · rw [ev, on H.b1 6 1]; linarith [off H.b1 0 1]
  · rw [← neg_sub, inner_neg_left, a6, neg_zero]
  · rw [t, a6, a3]; linarith
  · rw [← neg_sub, inner_neg_left, a5]; linarith
  · rw [t, a2, a5]; linarith [mul_pos (neg_pos.2 c0) S.α0, mul_nonneg (sub_nonneg.2 c1) j0.le]

/-! ### The theorems -/

/-- The point given by `t` is not beyond the plane `056`, and `4` is. So `3` is not. -/
theorem sum_lt {t D E : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hE : 1 < E) (h : (1 - t) * D + t * E < 1) : D < 1 := by
  by_contra! k
  linarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 k), mul_nonneg t0 (sub_pos.2 hE).le]

/-- The plane `156` does not separate `2` from `3`. -/
theorem same_side (H : Bip x s 5 6 U V) {c d : Fin 3 → ℝ} (hc : x 2 - x 1 = point x c) (hd : x 3 - x 1 = point x d) (c0 : c 0 < 0) (ds : d 0 + d 1 + d 2 < 1)
    (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0) : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
  have o : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by intro o; rw [o, mul_zero] at h4; exact lt_irrefl _ h4
  rw [side_det hc] at o ⊢
  rw [side_det hd]
  have := mul_pos (mul_pos_of_neg_of_neg (coord3 H hd ds) c0) (mul_self_pos.2 (right_ne_zero_of_mul o))
  linarith

theorem _root_.MinimalityExtra.bipyramidWithTwoWallsLocally : BipyramidWithTwoWallsLocally := by
  intro x U V a b t c d e a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w hb hab u3a v3a u4a v4a v3b v0b v4b o h4 k w2 w3 w4 k4 l4 k0 l0 c3 c3' c2 c2' y hc hd he n t0 t1 ts t2 A
  obtain ⟨s, H⟩ := bip_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  obtain ⟨c0', e0'⟩ := signs H hc he h4
  obtain ⟨es, e1⟩ := coord4 H he e0'
  have e1 := e1 w4
  have ds := sum_lt t0 t1 es ts
  have W : Walls x U V a b := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hb, hab, wall_lt H hc c0' e0' e1 u4a w4 n, u3a, v3a, u4a, v4a, v3b, v0b, v4b, h4, same_side H hc hd c0' ds h4, k⟩
  exact closed_of_lt (W.map A) ((side_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w2 w3 w4 k4 l4 k0 l0 c3 c3' c2 c2' (front_of H hd ds)).map A) (map_point A hc) (map_point A hd) (map_point A he) e1 n t0 t1 ts t2

/-- `ProductsAtAnEdgeOfABipyramid` with the names of the apexes exchanged. -/
theorem row_25 (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1)) (a2 : IsOuterNormal x {2, 3, 5} (U 2)) (a3 : IsOuterNormal x {3, 4, 5} (U 3)) (a4 : IsOuterNormal x {0, 4, 5} (U 4))
    (b0 : IsOuterNormal x {0, 1, 6} (V 0)) (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2)) (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4))
    (r4 : 0 < ⟪V 4, x 5 - x 2⟫) (r3 : 0 < ⟪V 3, x 5 - x 2⟫) (r0 : ⟪V 0, x 5 - x 2⟫ < 0)
    (k4 : 0 < ⟪U 4, x 3 - x 2⟫) (l4 : 0 < ⟪V 4, x 3 - x 2⟫) (k0 : ⟪U 0, x 3 - x 2⟫ < 0) (l0 : ⟪V 0, x 3 - x 2⟫ < 0)
    (c3 : 0 ≤ ⟪U 3, x 0 - x 1⟫) (c3' : 0 ≤ ⟪V 3, x 0 - x 1⟫) (c2' : ⟪V 2, x 0 - x 1⟫ ≤ 0)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i))) : 0 ≤ ⟪A (x 2) - A (x 5), A (x 6) - A (x 3)⟫ := by
  let σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 6, 5]
  have im : (univ.image fun i => A (x (σ i))) = univ.image fun i => A (x i) := by
    have : univ.image σ = univ := by decide
    conv_rhs => rw [← this, image_image]
    rfl
  exact (productsAtAnEdgeOfABipyramid (fun i => x (σ i)) V U (rename b0 σ (by decide)) (rename b1 σ (by decide)) (rename b2 σ (by decide)) (rename b3 σ (by decide)) (rename b4 σ (by decide))
    (rename a0 σ (by decide)) (rename a1 σ (by decide)) (rename a2 σ (by decide)) (rename a3 σ (by decide)) (rename a4 σ (by decide)) r4 r3 r0 l4 k4 l0 k0 (.inl ⟨c3', c3, c2'⟩) A (by rw [im]; exact hL)).1

theorem _root_.MinimalityExtra.bipyramidWithTwoWallsAndLowCornerLocally : BipyramidWithTwoWallsAndLowCornerLocally := by
  intro x U V a b t c d e a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w hb hab ha u3a v3a u4a v4a v3b v0b v4b o h4 k' w2 w3 w4 k4 l4 k0 l0 c3 c3' c2 c2' y hc hd he hc1 t0 t1 ts t2 k q g near vis low A
  obtain ⟨s, H⟩ := bip_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  obtain ⟨c0', e0'⟩ := signs H hc he h4
  obtain ⟨es, e1⟩ := coord4 H he e0'
  have e1 := e1 w4
  have ds := sum_lt t0 t1 es ts
  obtain ⟨c1', -⟩ := coord_pos H (.inl rfl) hc
  obtain ⟨-, e2'⟩ := coord_pos H (.inr (.inr rfl)) he
  obtain ⟨d1', -⟩ := coord_pos H (.inr (.inl rfl)) hd
  have W : Walls x U V a b := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hb, hab, ha, u3a, v3a, u4a, v4a, v3b, v0b, v4b, h4, same_side H hc hd c0' ds h4, k'⟩
  have S := side_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w2 w3 w4 k4 l4 k0 l0 c3 c3' c2 c2' (front_of H hd ds)
  have n0 := wall_sign W H hc
  by_contra hL
  have W' := W.map A
  obtain ⟨s', H'⟩ := W'.bip
  have hc' := map_point A hc
  have hd' := map_point A hd
  obtain ⟨⟨p1, p2, p3⟩, -, ⟨-, n6⟩, -, -⟩ := facts (S.map A) hL
  obtain ⟨r, m, α, j, ρ, Sh⟩ := exists_shadow n6 p1 p2 p3
  obtain ⟨r1, r2⟩ := wall_rows W' H' hL hc' (map_point A he)
  obtain ⟨W0, wa⟩ := Sh.wall r1 r2
  refine closed W' (S.map A) hd' (map_point A he) t0 t1 ts t2 hL ?_
  by_contra! bad
  -- the angle in terms of the shadows
  have bad' : c 1 * ρ ≤ -c 0 * j := by
    rw [cross_inner, hc', real_inner_comm (A (x 6) - A (x 1)) (A (x 5) - A (x 1))] at bad
    have h := Sh.angle (-c 0) (c 1) (c 2)
    rw [neg_neg] at h
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_left (h ▸ bad) Sh.K)
  have kp : 0 ≤ k := by
    have h1 := mul_pos (mul_pos (sub_pos.2 e1) (neg_pos.2 c0')) (sub_pos.2 ha)
    have h2 := mul_pos (mul_pos e0' c1') (neg_pos.2 n0)
    simp only [k]; linarith
  have N := Sh.near (k := k) c1' n0.le e1 (by simp only [k]; ring) kp wa W0 (Sh.height e1 e2'.le es.le) bad'
  have hn : near r m := by
    refine ⟨Sh.r0, Sh.r1, Sh.mr, ?_, ?_, ?_⟩
    · exact N.1
    · simp only [g]; linarith
    · refine le_of_eq_of_le ?_ N.2
      simp only [g]; ring
  obtain ⟨z1, z2, z3, z4⟩ := vis r m hn
  have ev : r • (A (x 6) - A (x 1)) - (A (x 0) - A (x 1)) = A (r • (x 6 - x 1) - (x 0 - x 1)) := by simp only [map_sub, map_smul]
  refine hL (foot_view H' Sh hc' hd' c0' hc1 (by rw [ev, adjoint_inner]; exact z1) (by rw [ev, adjoint_inner]; exact z2) (by rw [ev, adjoint_inner]; exact z3) (by rw [ev, adjoint_inner]; exact z4) ?_)
  rcases low with low | ⟨q4, q3, q0, low⟩
  · have j0 := Sh.α0.trans_le Sh.le
    rcases le_or_gt 0 (d 0) with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h Sh.α0.le) (mul_pos d1' j0)
    · linarith [mul_nonneg (neg_pos.2 h).le (sub_nonneg.2 Sh.le), mul_pos low j0]
  · obtain ⟨h1, h2, h3⟩ := low r m hn
    have R := row_25 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 q4 q3 q0 k4 l4 k0 l0 c3 c3' c2' A hL
    refine Sh.low (c0 := c 0) (c1 := c 1) (c2 := c 2) (d0 := d 0) (d1 := d 1) (d2 := d 2) c1' hc1 d1' bad' ?_ (mul_pos h1 h2) h3
    refine le_of_le_of_eq R ?_
    change _ = ⟪A (x 5) - A (x 1) - point (fun i => A (x i)) c, point (fun i => A (x i)) d - (A (x 6) - A (x 1))⟫
    rw [← hc', ← hd', sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← neg_sub (A (x 5)), ← neg_sub (A (x 3)), inner_neg_neg]

/-! ### Examples -/

/-- A bipyramid that satisfies all hypotheses. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[0, 1, 2], !₂[0, 1, 0], !₂[1, 0, -2], !₂[1, -2, -1], !₂[0, -1, 2], !₂[2, 1, 0], !₂[-1, -2, 2]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[0, 1, 0], !₂[0, 2, -1], !₂[5, -1, -2], !₂[2, -1, 1], !₂[1, 0, 1]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[-3, 1, 0], !₂[-2, 0, -1], !₂[-3, -1, -2], !₂[3, -3, 2], !₂[0, 0, 1]]

/-- A bipyramid that satisfies the hypotheses of the last theorem, with the first case of the last condition. -/
noncomputable def ex₂ : Fin 7 → ℝ³ :=
  ![!₂[-1, 3, 2], !₂[-2, 1, 0], !₂[-1, -3, -2], !₂[1, -1, 1], !₂[1, 1, 2], !₂[0, 1, 3], !₂[3, -1, -2]]

/-- The outer normals of `ex₂` at the apex `5`. -/
noncomputable def ex₂U : Fin 5 → ℝ³ := ![!₂[-6, -1, 4], !₂[-12, -7, 8], !₂[-2, -7, 6], !₂[2, -1, 2], !₂[1, 1, 1]]

/-- The outer normals of `ex₂` at the apex `6`. -/
noncomputable def ex₂V : Fin 5 → ℝ³ := ![!₂[0, 1, -1], !₂[-2, 4, -9], !₂[3, -6, 2], !₂[3, -1, 2], !₂[1, 1, 0]]

/-- A bipyramid that satisfies the hypotheses of the last theorem, with the second case of the last condition. -/
noncomputable def ex₃ : Fin 7 → ℝ³ :=
  ![!₂[1, 1, 2], !₂[0, -1, 3], !₂[-3, -3, 1], !₂[-2, 0, -1], !₂[2, 0, -1], !₂[-2, 3, 0], !₂[3, -2, -1]]

/-- The outer normals of `ex₃` at the apex `5`. -/
noncomputable def ex₃U : Fin 5 → ℝ³ := ![!₂[-2, 5, 8], !₂[-14, 5, 16], !₂[-9, 1, -3], !₂[0, 1, -3], !₂[8, 11, -1]]

/-- The outer normals of `ex₃` at the apex `6`. -/
noncomputable def ex₃V : Fin 5 → ℝ³ := ![!₂[9, -1, 7], !₂[2, -6, 3], !₂[-4, -10, -17], !₂[0, 0, -1], !₂[6, 3, 1]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, exU, exV, ex₂, ex₂U, ex₂V, ex₃, ex₃U, ex₃V, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))
local macro "calc3" : tactic => `(tactic| (simp [ex, exU, exV, ex₂, ex₂U, ex₂V, ex₃, ex₃U, ex₃V, det3, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num))
local macro "vec" : tactic => `(tactic| (ext i; fin_cases i <;> simp [ex, ex₂, ex₃] <;> norm_num))

/-- All linear images of the example are locally Rupert. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := by
  refine bipyramidWithTwoWallsLocally ex exU exV (3 / 4) (2 / 3) 0 ![-4 / 3, 2 / 3, 1 / 3] ![-3 / 2, 1, 1] ![1 / 3, 1 / 3, 2 / 3]
    (outer_of 1 ?_) (outer_of 2 ?_) (outer_of 9 ?_) (outer_of 3 ?_) (outer_of 2 ?_) (outer_of 1 ?_) (outer_of 0 ?_) (outer_of 1 ?_) (outer_of 7 ?_) (outer_of 2 ?_)
    (by norm_num) (by norm_num) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (.inl (by calc3))
    (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3)
    (by vec) (by vec) (by vec) (by simp; norm_num) le_rfl zero_le_one (by simp; norm_num) (by simp) A
  all_goals face

theorem ex₂_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex₂ i)) := by
  refine bipyramidWithTwoWallsAndLowCornerLocally ex₂ ex₂U ex₂V (4 / 5) (3 / 4) 0 ![-31 / 18, 2 / 3, 5 / 18] ![-2 / 3, 1, 1 / 3] ![5 / 18, 2 / 3, 5 / 18]
    (outer_of 11 ?_) (outer_of 17 ?_) (outer_of 11 ?_) (outer_of 5 ?_) (outer_of 4 ?_) (outer_of 1 ?_) (outer_of 8 ?_) (outer_of 11 ?_) (outer_of 6 ?_) (outer_of 2 ?_)
    (by norm_num) (by norm_num) (by norm_num) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (.inl (by calc3))
    (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3)
    (by vec) (by vec) (by vec) (by simp; norm_num) le_rfl zero_le_one (by simp; norm_num) (by simp; norm_num) ?_ ?_ A
  iterate 10 face
  · rintro r m ⟨r0, r1, mr, -, g, -⟩
    simp at g
    have r2 : r < 1 / 4 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ex₂, ex₂U, ex₂V, PiLp.inner_apply, Fin.sum_univ_three] <;> linarith
  · left; simp; norm_num

theorem ex₃_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex₃ i)) := by
  refine bipyramidWithTwoWallsAndLowCornerLocally ex₃ ex₃U ex₃V (9 / 13) (1 / 3) 0 ![-111 / 43, 39 / 43, 20 / 43] ![-61 / 43, 47 / 43, 23 / 43] ![15 / 43, 11 / 43, 31 / 43]
    (outer_of 19 ?_) (outer_of 43 ?_) (outer_of 21 ?_) (outer_of 3 ?_) (outer_of 17 ?_) (outer_of 22 ?_) (outer_of 15 ?_) (outer_of 25 ?_) (outer_of 1 ?_) (outer_of 11 ?_)
    (by norm_num) (by norm_num) (by norm_num) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (.inl (by calc3))
    (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3) (by calc3)
    (by vec) (by vec) (by vec) (by simp; norm_num) le_rfl zero_le_one (by simp; norm_num) (by simp; norm_num) ?_ ?_ A
  iterate 10 face
  · rintro r m ⟨r0, r1, mr, -, g, -⟩
    simp at g
    have r2 : r < 6 / 25 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ex₃, ex₃U, ex₃V, PiLp.inner_apply, Fin.sum_univ_three] <;> linarith
  · refine .inr ⟨by calc3, by calc3, by calc3, ?_⟩
    rintro r m ⟨r0, r1, mr, n, g, n'⟩
    simp at g n n' ⊢
    have r2 : r < 6 / 25 := by linarith
    have G : 3 / 5 ≤ 15 / 43 * r + (11 / 43 - 1) * m + 31 / 43 := by linarith
    have R : r * (1 - r) ≤ 19 / 100 := by nlinarith
    have g' : -111 / 43 * r + (9 / 13 + 39 / 43 - 1) * m + 20 / 43 ≤ 1 / 50 := by nlinarith [mul_nonneg g (sub_nonneg.2 G)]
    have r3 : 21 / 100 ≤ r := by linarith
    have m3 : 17 / 100 ≤ m := by linarith
    have p1 : 9 / 100 ≤ m - -111 / 43 * r - 39 / 43 * m - 20 / 43 := by linarith
    have p2 : 1 / 2 ≤ 1 - -61 / 43 * r - 47 / 43 * m - 23 / 43 := by linarith
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 p2)]

end MinimalityExtra.AnglesOfABipyramid
