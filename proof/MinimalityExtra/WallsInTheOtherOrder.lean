module

public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A bipyramid with two walls in the other order

Proof of `BipyTwoWallsInOtherOrderHasLargeAngle`. The views are `TwoWalls.view x r`, as in `TwoWalls.lean`.

- `Walls`: The hypotheses. `Walls.map`: They do not change under a linear bijection.
- `Walls.signs`: The signs of the faces between the walls. Most of them are not hypotheses.
- `farther`, `Walls.direction_34`: The direction from `4` to `3`. The order of the walls says that `4` is closer to the face `125` than `3`.
- `Walls.row_a`, `Walls.row_b`: One comparison of heights at each wall. `Walls.between`: So the view perpendicular to `15` is between the walls.
- `unimodal`: The three outlines next to this view.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.WallsInTheOtherOrder

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge cycle4 cycle5)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip left outer_of)
open LevelSideInAFacePlane (direction)
open TwoWalls (view inner_view near rows outline_a outline_b edge_54 edge_46 edge_53 edge_36 fan orient coordinates neg_side neg_side')
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of cross_inner)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {v w : ℝ³} {a b r t : ℝ}

/-! ### The hypotheses -/

/-- A bipyramid with a wall at `a` and a wall at `b`, and `a < b`. -/
structure Walls (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ) : Prop where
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
  hab : a < b
  hb : b < 1
  u3a : ⟪U 3, view x a⟫ = 0
  v3a : 0 < ⟪V 3, view x a⟫
  v0a : 0 < ⟪V 0, view x a⟫
  v3b : ⟪V 3, view x b⟫ = 0
  u4b : 0 < ⟪U 4, view x b⟫
  h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0
  h3 : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)

theorem Walls.map (W : Walls x U V a b) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Walls (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  have hv : ∀ r, view (fun i => A (x i)) r = A (view x r) := fun r => by simp only [view, map_sub, map_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := hc (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have cc := mul_self_pos.2 c0
  have e : ∀ p q r p' q' r', det3 (A p) (A q) (A r) * det3 (A p') (A q') (A r') = c * c * (det3 p q r * det3 p' q' r') := fun p q r p' q' r' => by rw [hc, hc]; ring
  exact { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
          hab := W.hab, hb := W.hb
          u3a := by rw [hv, adjoint_inner]; exact W.u3a
          v3a := by rw [hv, adjoint_inner]; exact W.v3a
          v0a := by rw [hv, adjoint_inner]; exact W.v0a
          v3b := by rw [hv, adjoint_inner]; exact W.v3b
          u4b := by rw [hv, adjoint_inner]; exact W.u4b
          h4 := by simp only [← map_sub, e]; exact mul_neg_of_pos_of_neg cc W.h4
          h3 := by simp only [← map_sub, e]; exact mul_pos cc W.h3 }

theorem Walls.bip (W : Walls x U V a b) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-! ### The signs of the faces -/

theorem Walls.u3 (W : Walls x U V a b) (r : ℝ) : ⟪U 3, view x r⟫ = (r - a) * ⟪U 3, x 1 - x 5⟫ := by
  have h1 := W.u3a
  rw [inner_view] at h1 ⊢
  linear_combination h1

theorem Walls.v3 (W : Walls x U V a b) (r : ℝ) : ⟪V 3, view x r⟫ = (r - b) * ⟪V 3, x 1 - x 5⟫ := by
  have h1 := W.v3b
  rw [inner_view] at h1 ⊢
  linear_combination h1

theorem Walls.v3_neg (W : Walls x U V a b) : ⟪V 3, x 1 - x 5⟫ < 0 := by
  have h := W.v3a
  rw [W.v3] at h
  exact neg_of_mul_pos_right h (sub_neg.2 W.hab).le

/-- The first wall is at a positive number. -/
theorem Walls.a_pos (W : Walls x U V a b) : 0 < a := by
  have h := W.u3a
  rw [inner_view] at h
  exact pos_of_mul_neg_left (by linarith [off W.a3 2 5]) (off W.a3 1 5).le

/-- The signs of the faces between the walls, without `345`, `346` and `046`. -/
structure Signs (U V : Fin 5 → ℝ³) (u : ℝ³) : Prop where
  u0 : 0 < ⟪U 0, u⟫
  u1 : ⟪U 1, u⟫ = 0
  u2 : ⟪U 2, u⟫ < 0
  u4 : 0 < ⟪U 4, u⟫
  v0 : 0 < ⟪V 0, u⟫
  v1 : ⟪V 1, u⟫ < 0
  v2 : ⟪V 2, u⟫ < 0

theorem Walls.signs (W : Walls x U V a b) (H : Bip x s 5 6 U V) (ar : a ≤ r) (rb : r ≤ b) : Signs U V (view x r) := by
  have r0 : 0 < r := W.a_pos.trans_le ar
  have b0 : 0 < b := W.a_pos.trans W.hab
  have v0 : ∀ {r}, a ≤ r → 0 < ⟪V 0, view x r⟫ := fun {r} ar => by
    have h := W.v0a
    rw [inner_view] at h ⊢
    linarith [mul_le_mul_of_nonneg_right ar (off' W.b0 1 5).le]
  have v1 : ∀ {r}, r ≤ b → ⟪V 1, view x r⟫ < 0 := fun {r} rb => by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on W.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 (rb.trans_lt W.hb)) (off' W.b1 1 5)]
  refine ⟨?_, ?_, ?_, ?_, v0 ar, v1 rb, ?_⟩
  · rw [inner_view, on W.a0 1 5]; linarith [off W.a0 2 5]
  · rw [inner_view, on W.a1 1 5, on W.a1 2 5]; ring
  · rw [inner_view, on W.a2 2 5]; linarith [mul_neg_of_pos_of_neg r0 (off W.a2 1 5)]
  · have h := W.u4b
    rw [inner_view] at h ⊢
    linarith [mul_le_mul_of_nonpos_right rb (off W.a4 1 5).le]
  · have h := fan H (v0 W.hab.le) (v1 le_rfl) W.v3b.le
    rw [inner_view] at h ⊢
    have k1 := mul_neg_of_pos_of_neg r0 h
    have k2 := mul_nonneg (sub_nonneg.2 rb) (off' W.b2 2 5).le
    refine neg_of_mul_neg_right (a := b) ?_ b0.le
    linarith

/-- At the second wall, the face `046` is visible. Otherwise a tilt gives the sides `54` and `64` of the outline. -/
theorem Walls.v4 (W : Walls x U V a b) (H : Bip x s 5 6 U V) : 0 < ⟪V 4, view x b⟫ := by
  by_contra! h
  obtain ⟨w, T⟩ := H.tilt (view x b) (x 3 - x 0)
  have u3 : ⟪U 3, view x b⟫ < 0 := by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5)
  have e1 := edge_54 H (T.Ap 4 (.inl W.u4b)) (T.An 3 (.inl u3))
  have e2 := H.edge_q.2.2.2 (T.Bp 3 (.inr ⟨W.v3b, off' W.b3 3 0⟩)) (T.Bn 4 (h.lt_or_eq.imp id fun e => ⟨e, off W.b4 3 0⟩))
  have k1 := left H.hx (by decide) e1 6 (by decide) (by decide)
  have k2 := left H.hx (by decide) e2 5 (by decide) (by decide)
  have e : Minimality.det3 (x 4 - x 6) (x 5 - x 6) w = -Minimality.det3 (x 4 - x 5) (x 6 - x 5) w := by simp only [det3_expand, PiLp.sub_apply]; ring
  rw [e] at k2
  linarith

/-! ### The direction from `4` to `3` -/

/-- Two planes contain the direction `p • S + q • T + c • N`, one of them also `a • T - S`, and the other one `b • T - S`. Then `c` is positive.
Example: `p = 1`, `q = -1 / 2`, `c = 1`, `a = 0`, `b = 1`, `(n1, n6) = (-2, -1)`, `(m1, m6) = (-2, 1)`. -/
theorem farther {p q c n1 n6 m1 m6 : ℝ} (hab : a < b) (hp : 0 < p) (h1 : n1 < 0) (h6 : n6 < 0) (k1 : m1 < 0) (k6 : 0 < m6) (h : (p * a + q) * n1 + c * n6 = 0) (k : (p * b + q) * m1 + c * m6 = 0) : 0 < c := by
  by_contra! hc
  have g1 : 0 ≤ p * a + q := by
    by_contra! g; linarith [mul_pos_of_neg_of_neg g h1, mul_nonneg_of_nonpos_of_nonpos hc h6.le]
  have g2 : p * b + q ≤ 0 := by
    by_contra! g; linarith [mul_neg_of_pos_of_neg g k1, mul_nonpos_of_nonpos_of_nonneg hc k6.le]
  linarith [mul_pos hp (sub_pos.2 hab)]

theorem Walls.direction_34 (W : Walls x U V a b) (H : Bip x s 5 6 U V) : ∃ p q c : ℝ, 0 < p ∧ 0 < c ∧ x 3 - x 4 = p • (x 2 - x 5) + q • (x 1 - x 5) + c • (x 6 - x 5) := by
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; have := orient H; rw [e, mul_zero] at this; exact lt_irrefl _ this
  have hD := coordinates o0 (x 3 - x 4)
  have hp : 0 < det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
    have e : det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) = det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) - det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      simp only [det3, PiLp.sub_apply]; ring
    have k : 0 < det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      rw [e, sub_mul]; linarith [W.h3, W.h4]
    rw [← mul_div_mul_right _ _ o0]
    exact div_pos k (mul_self_pos.2 o0)
  refine ⟨_, _, _, hp, ?_, hD⟩
  have ex : ∀ {m : ℝ³} {p q r : ℝ}, ⟪m, p • (x 2 - x 5) + q • (x 1 - x 5) + r • (x 6 - x 5)⟫ = p * ⟪m, x 2 - x 5⟫ + q * ⟪m, x 1 - x 5⟫ + r * ⟪m, x 6 - x 5⟫ := fun {m p q r} => by
    simp only [inner_add_right, real_inner_smul_right]
  have f3 := on W.a3 3 4
  have g3 := on W.b3 3 4
  rw [hD, ex] at f3 g3
  have ha := W.u3a
  have hb := W.v3b
  rw [inner_view] at ha hb
  refine farther (q := det3 (x 2 - x 5) (x 3 - x 4) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)) W.hab hp (off W.a3 1 5) (off W.a3 6 5) W.v3_neg (off' W.b3 6 5) ?_ ?_
  · linear_combination f3 + det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) * ha
  · linear_combination g3 + det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) * hb

/-! ### The walls -/

/-- At the first wall, `5` is at least as high as `1`. -/
theorem Walls.row_a (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪view x a, x 5 - x 1⟫ := by
  have G := W.signs H le_rfl W.hab.le
  have c : view x a ∈ closure {w | HasOutline x w ![5, 3, 6, 1] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5)} := by
    refine near ![U 0, -U 1, -U 2, U 3, V 0, -V 1, -V 2, V 3] _ (x 3 - x 2) ?_ fun w hw =>
      outline_b H W.h3 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, neg_side (.inr ⟨G.u1, off W.a1 3 2⟩), neg_side (.inl G.u2), .inr ⟨W.u3a, off' W.a3 3 2⟩, .inl G.v0, neg_side (.inl G.v1), neg_side (.inl G.v2), .inl W.v3a]
  exact rows (r := ![5, 3, 6, 1]) hL (by decide) c 0 (by decide) 3 (by decide) 5 1 rfl rfl

/-- At the second wall, `1` is at least as high as `5`. -/
theorem Walls.row_b (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪view x b, x 1 - x 5⟫ := by
  have G := W.signs H W.hab.le le_rfl
  have u3 : ⟪U 3, view x b⟫ < 0 := by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5)
  -- the tilt
  have k1 : ⟪U 1, (x 1 - x 5) + (x 3 - x 4)⟫ < 0 := by
    obtain ⟨p, q, c, -, c0, e⟩ := W.direction_34 H
    rw [e]
    simp only [inner_add_right, real_inner_smul_right, on W.a1 1 5, on W.a1 2 5]
    linarith [mul_neg_of_pos_of_neg c0 (off W.a1 6 5)]
  have k2 : ⟪V 3, (x 1 - x 5) + (x 3 - x 4)⟫ < 0 := by
    rw [inner_add_right, on W.b3 3 4, add_zero]; exact W.v3_neg
  have c : view x b ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ ((x 1 - x 5) + (x 3 - x 4)) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, neg_side (.inr ⟨G.u1, k1⟩), neg_side (.inl u3), .inl G.u4, .inl G.v0, neg_side (.inl G.v1), neg_side (.inr ⟨W.v3b, k2⟩), .inl (W.v4 H)]
  exact rows (r := ![1, 5, 4, 6]) hL (by decide) c 0 (by decide) 1 (by decide) 1 5 rfl rfl

/-- The view perpendicular to the edge `15` is between the walls. -/
theorem Walls.between (W : Walls x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (ht : ⟪view x t, x 1 - x 5⟫ = 0) : a ≤ t ∧ t ≤ b := by
  have TT := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (1 : Fin 7) ≠ 5)))
  have h1 := W.row_a H hL
  have h2 := W.row_b H hL
  rw [← neg_sub (x 1), inner_neg_right] at h1
  have e : ∀ r, ⟪view x r, x 1 - x 5⟫ = (r - t) * ⟪x 1 - x 5, x 1 - x 5⟫ := fun r => by
    simp only [view, inner_sub_left (_ • _), real_inner_smul_left] at ht ⊢
    linear_combination ht
  rw [e] at h1 h2
  exact ⟨by by_contra! h; linarith [mul_pos (sub_pos.2 h) TT], sub_nonneg.1 (nonneg_of_mul_nonneg_left h2 TT)⟩

/-! ### Unimodality -/

/-- The three outlines next to the view perpendicular to `15`. Each of them is unimodal. -/
theorem unimodal (H : Bip x s 5 6 U V) (u0 : 0 < ⟪U 0, w⟫) (u1 : ⟪U 1, w⟫ < 0) (u2 : ⟪U 2, w⟫ < 0) (u4 : 0 < ⟪U 4, w⟫) (v0 : 0 < ⟪V 0, w⟫) (v1 : ⟪V 1, w⟫ < 0) (v2 : ⟪V 2, w⟫ < 0)
    (u3 : ⟪U 3, w⟫ ≠ 0) (v3 : ⟪V 3, w⟫ ≠ 0) (h : ⟪V 3, w⟫ < 0 → ⟪U 3, w⟫ < 0 ∧ 0 < ⟪V 4, w⟫) (h35 : ⟪x 3, w⟫ ≠ ⟪x 5, w⟫) (h45 : ⟪x 4, w⟫ ≠ ⟪x 5, w⟫)
    (h15 : ⟪x 1, w⟫ < ⟪x 5, w⟫) (h61 : ⟪x 6, w⟫ < ⟪x 1, w⟫) (h34 : ⟪x 3, w⟫ < ⟪x 4, w⟫) : IsLocallyRupert (univ.image x) := by
  have w0 : w ≠ 0 := by rintro rfl; simp at u0
  have e15 := H.edge_p.1 u0 u1
  have e61 := H.edge_q.1 v0 v1
  rcases lt_or_gt_of_ne v3 with v | v
  · obtain ⟨k, v4⟩ := h v
    have e46 := edge_46 H v4 v
    have e54 := edge_54 H u4 k
    rcases lt_or_gt_of_ne h45 with h | h
    · exact cycle4 H.hx H.s0 w0 e54 e46 e61 e15 (.inl h) (.inr h61) (.inr h15)
    · exact cycle4 H.hx H.s0 w0 e46 e61 e15 e54 (.inr h61) (.inr h15) (.inr h)
  · have e36 := edge_36 H v v2
    rcases lt_or_gt_of_ne u3 with k | k
    · have e54 := edge_54 H u4 k
      have e43 := H.edge_ring.2.2 v k
      rcases lt_or_gt_of_ne h45 with h | h
      · exact cycle5 H.hx H.s0 w0 e54 e43 e36 e61 e15 (.inl h) (.inl h34) (.inr h61) (.inr h15)
      · exact cycle5 H.hx H.s0 w0 e43 e36 e61 e15 e54 (.inl h34) (.inr h61) (.inr h15) (.inr h)
    · have e53 := edge_53 H k u2
      rcases lt_or_gt_of_ne h35 with h | h
      · exact cycle4 H.hx H.s0 w0 e53 e36 e61 e15 (.inl h) (.inr h61) (.inr h15)
      · exact cycle4 H.hx H.s0 w0 e36 e61 e15 e53 (.inr h61) (.inr h15) (.inr h)

/-- The theorem for one solid. -/
theorem Walls.large (W : Walls x U V a b) : IsLocallyRupert (univ.image x) ∨ ⟪cross (x 2 - x 5) (x 1 - x 5), cross (x 6 - x 5) (x 1 - x 5)⟫ ≤ 0 := by
  by_contra! hh
  obtain ⟨hL, h⟩ := hh
  obtain ⟨s, H⟩ := W.bip
  have TT := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (1 : Fin 7) ≠ 5)))
  obtain ⟨t, ht⟩ : ∃ t, ⟪view x t, x 1 - x 5⟫ = 0 := ⟨⟪x 2 - x 5, x 1 - x 5⟫ / ⟪x 1 - x 5, x 1 - x 5⟫, by
    rw [view, inner_sub_left (_ • _), real_inner_smul_left, div_mul_cancel₀ _ TT.ne', sub_self]⟩
  obtain ⟨at', tb⟩ := W.between H hL ht
  have G := W.signs H at' tb
  -- `6` is lower than `5`
  have l : ⟪view x t, x 6 - x 5⟫ < 0 := by
    have ht' := ht
    rw [view, inner_sub_left (_ • _), real_inner_smul_left] at ht' ⊢
    rw [cross_inner, real_inner_comm (x 1 - x 5) (x 6 - x 5)] at h
    refine neg_of_mul_neg_left (b := ⟪x 1 - x 5, x 1 - x 5⟫) (lt_of_eq_of_lt ?_ (neg_neg_of_pos h)) TT.le
    linear_combination ⟪x 1 - x 5, x 6 - x 5⟫ * ht'
  -- `2` is lower than `5`
  have l2 : ⟪view x t, x 2 - x 5⟫ < 0 := by
    have d0 : view x t ≠ 0 := by intro e; have := G.u0; rw [e, inner_zero_right] at this; exact lt_irrefl _ this
    have e : ⟪view x t, view x t⟫ = t * ⟪view x t, x 1 - x 5⟫ - ⟪view x t, x 2 - x 5⟫ := inner_view _ _
    have := real_inner_self_pos.2 d0
    rw [e, ht] at this; linarith
  -- `3` is lower than `4`
  have l3 : ⟪view x t, x 4 - x 3⟫ > 0 := by
    obtain ⟨p, q, c, p0, c0, e⟩ := W.direction_34 H
    rw [← neg_sub (x 3), inner_neg_right, e]
    simp only [inner_add_right, real_inner_smul_right, ht]
    linarith [mul_neg_of_pos_of_neg p0 l2, mul_neg_of_pos_of_neg c0 l]
  have l1 : 0 < ⟪view x t, x 1 - x 6⟫ := by
    have e : x 1 - x 6 = (x 1 - x 5) - (x 6 - x 5) := by abel
    rw [e, inner_sub_right, ht]; linarith
  obtain ⟨η, v1, -, v3⟩ := direction (m := U 1) (T := x 5 - x 1) (Q := x 6 - x 1) (sub_ne_zero.2 (H.hx.ne (by decide))) (on W.a1 5 1) (off W.a1 6 1)
  obtain ⟨w, T⟩ := H.tilt (view x t) (-U 1 + η • (x 5 - x 1))
  rw [real_inner_comm] at l1 l3
  refine hL (unimodal H (T.Ap 0 (.inl G.u0)) (T.An 1 (.inr ⟨G.u1, v3⟩)) (T.An 2 (.inl G.u2)) (T.Ap 4 (.inl G.u4)) (T.Bp 0 (.inl G.v0)) (T.Bn 1 (.inl G.v1)) (T.Bn 2 (.inl G.v2))
    (T.A0 3) (T.B0 3) (fun k => ?_) (T.x0 3 5 (by decide)) (T.x0 4 5 (by decide)) (T.xp 5 1 (.inr ⟨?_, v1⟩)) (T.xp 1 6 (.inl l1)) (T.xp 4 3 (.inl l3)))
  · rcases tb.lt_or_eq with e | rfl
    · exact absurd k (T.Bp 3 (.inl (by rw [W.v3]; exact mul_pos_of_neg_of_neg (sub_neg.2 e) W.v3_neg))).not_gt
    · exact ⟨T.An 3 (.inl (by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5))), T.Bp 4 (.inl (W.v4 H))⟩
  · rw [← neg_sub, inner_neg_left, real_inner_comm, ht, neg_zero]

theorem _root_.MinimalityExtra.bipyTwoWallsInOtherOrderHasLargeAngle : BipyTwoWallsInOtherOrderHasLargeAngle := by
  intro x U V a b a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w hab hb u3a v3a v0a v3b u4b o h4 h3 A
  have := (Walls.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hab, hb, u3a, v3a, v0a, v3b, u4b, h4, h3⟩ A).large
  simpa only [map_sub] using this

/-! ### An example -/

/-- A bipyramid with two walls in the other order. The angle at the edge `15` is less than 90 degrees. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 1, 0], !₂[-1, 2, 0], !₂[-2, 1, -2], !₂[0, 0, -2], !₂[1, 1, -1], !₂[1, 2, -2], !₂[0, -2, 1]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

theorem ex_walls : Walls ex ![!₂[1, 2, 1], !₂[-1, 3, -1], !₂[0, 0, -1], !₂[2, -1, -1], !₂[1, 0, 0]] ![!₂[1, 2, 7], !₂[-9, -1, 5], !₂[-3, -6, -4], !₂[5, -3, -2], !₂[3, -1, 0]] (5 / 6) (6 / 7) := by
  refine ⟨outer_of 3 ?_, outer_of 7 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 1 ?_, outer_of 3 ?_, outer_of 7 ?_, outer_of 8 ?_, outer_of 4 ?_, outer_of 2 ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 face
  all_goals simp [ex, view, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine ex_walls.large.resolve_right ?_
  simp [ex, cross, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

end MinimalityExtra.WallsInTheOtherOrder
