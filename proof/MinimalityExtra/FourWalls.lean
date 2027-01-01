module

public import MinimalityExtra.ThreeWalls
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A bipyramid with four walls

Proof of `BipyramidWithFourWallsLocally`. The views are `TwoWalls.view x r`, as in `TwoWalls.lean`.

- `Early`: The hypotheses of `BipyTwoWallsInOtherOrderHasLargeAngle`, but the face `016` has to be visible only at the second wall. `Early.foot`: The angle at the edge `15` is at least 90 degrees if `016` is visible in the view perpendicular to this edge. `large_of_walls`: The old theorem follows.
- `no_room`, `no_room_vectors`: The inequality at the end of the proof, for numbers and for vectors.
- `Walls4`: The hypotheses. `Walls4.map`: They do not change under a linear bijection.
- `Walls4.one_lt_p`, `Walls4.l_le_q`: From the walls it follows that `1 < p` and `l ≤ q`.
- `Walls4.row_c`, `Early.row_side`: Comparisons of heights in two quadrilaterals.
- `not_both_0`, `unimodal`: In the view along the edge `15` the view is unimodal if `0` is higher than `6`, or at least as high as `1`.
- `Walls4.finish`: The theorem for one solid. `room_of_le`: A simple inequality that is enough. `three_walls`: `BipyramidWithThreeWallsLocally` follows.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.FourWalls

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge cycle4 cycle5)
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip left outer_of)
open LevelSideInAFacePlane (direction)
open TwoWalls (view inner_view near rows outline4 outline_a outline_b edge_53 edge_36 fan orient coordinates neg_side neg_side' same)
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of cross_inner)
open WallsInTheOtherOrder (Walls Signs farther)
open ThreeWalls (turns not_both)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {w : ℝ³} {a b c p q l m k r t : ℝ}

/-! ### Two walls, and a face that is visible only at the second one -/

/-- A bipyramid with a wall at `a` and a wall at `b`, and `a < b`. The face `016` is visible at `b`. -/
structure Early (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ) : Prop where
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
  v3n : ⟪V 3, x 1 - x 5⟫ < 0
  v3b : ⟪V 3, view x b⟫ = 0
  v0b : 0 < ⟪V 0, view x b⟫
  u4b : 0 < ⟪U 4, view x b⟫
  h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0
  h3 : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)

/-- The hypotheses of the old theorem are stronger. -/
theorem early_of_walls (W : Walls x U V a b) : Early x U V a b :=
  { W with
    v3n := W.v3_neg
    v0b := by
      have h := W.v0a
      rw [inner_view] at h ⊢
      linarith [mul_pos (sub_pos.2 W.hab) (off' W.b0 1 5)] }

theorem Early.u3 (W : Early x U V a b) (r : ℝ) : ⟪U 3, view x r⟫ = (r - a) * ⟪U 3, x 1 - x 5⟫ := by
  have h1 := W.u3a
  rw [inner_view] at h1 ⊢
  linear_combination h1

theorem Early.v3 (W : Early x U V a b) (r : ℝ) : ⟪V 3, view x r⟫ = (r - b) * ⟪V 3, x 1 - x 5⟫ := by
  have h1 := W.v3b
  rw [inner_view] at h1 ⊢
  linear_combination h1

theorem Early.a_pos (W : Early x U V a b) : 0 < a := by
  have h := W.u3a
  rw [inner_view] at h
  exact pos_of_mul_neg_left (by linarith [off W.a3 2 5]) (off W.a3 1 5).le

theorem Early.signs (W : Early x U V a b) (H : Bip x s 5 6 U V) (ar : a ≤ r) (rb : r ≤ b) (vr : 0 < ⟪V 0, view x r⟫) : Signs U V (view x r) := by
  have r0 : 0 < r := W.a_pos.trans_le ar
  have b0 : 0 < b := W.a_pos.trans W.hab
  have v1 : ∀ {r}, r ≤ b → ⟪V 1, view x r⟫ < 0 := fun {r} rb => by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on W.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 (rb.trans_lt W.hb)) (off' W.b1 1 5)]
  refine ⟨?_, ?_, ?_, ?_, vr, v1 rb, ?_⟩
  · rw [inner_view, on W.a0 1 5]; linarith [off W.a0 2 5]
  · rw [inner_view, on W.a1 1 5, on W.a1 2 5]; ring
  · rw [inner_view, on W.a2 2 5]; linarith [mul_neg_of_pos_of_neg r0 (off W.a2 1 5)]
  · have h := W.u4b
    rw [inner_view] at h ⊢
    linarith [mul_le_mul_of_nonpos_right rb (off W.a4 1 5).le]
  · have h := fan H W.v0b (v1 le_rfl) W.v3b.le
    rw [inner_view] at h ⊢
    have k1 := mul_neg_of_pos_of_neg r0 h
    have k2 := mul_nonneg (sub_nonneg.2 rb) (off' W.b2 2 5).le
    refine neg_of_mul_neg_right (a := b) ?_ b0.le
    linarith

/-- At the second wall, the face `046` is visible. -/
theorem Early.v4 (W : Early x U V a b) (H : Bip x s 5 6 U V) : 0 < ⟪V 4, view x b⟫ := by
  by_contra! h
  obtain ⟨w, T⟩ := H.tilt (view x b) (x 3 - x 0)
  have u3 : ⟪U 3, view x b⟫ < 0 := by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5)
  have e1 := TwoWalls.edge_54 H (T.Ap 4 (.inl W.u4b)) (T.An 3 (.inl u3))
  have e2 := H.edge_q.2.2.2 (T.Bp 3 (.inr ⟨W.v3b, off' W.b3 3 0⟩)) (T.Bn 4 (h.lt_or_eq.imp id fun e => ⟨e, off W.b4 3 0⟩))
  have k1 := left H.hx (by decide) e1 6 (by decide) (by decide)
  have k2 := left H.hx (by decide) e2 5 (by decide) (by decide)
  have e : Minimality.det3 (x 4 - x 6) (x 5 - x 6) w = -Minimality.det3 (x 4 - x 5) (x 6 - x 5) w := by simp only [det3_expand, PiLp.sub_apply]; ring
  rw [e] at k2
  linarith

theorem Early.direction_34 (W : Early x U V a b) (H : Bip x s 5 6 U V) : ∃ p q c : ℝ, 0 < p ∧ 0 < c ∧ x 3 - x 4 = p • (x 2 - x 5) + q • (x 1 - x 5) + c • (x 6 - x 5) := by
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; have := orient H; rw [e, mul_zero] at this; exact lt_irrefl _ this
  have hp : 0 < det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
    have e : det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) = det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) - det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      simp only [det3, PiLp.sub_apply]; ring
    have k : 0 < det3 (x 3 - x 4) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) := by
      rw [e, sub_mul]; linarith [W.h3, W.h4]
    rw [← mul_div_mul_right _ _ o0]
    exact div_pos k (mul_self_pos.2 o0)
  obtain ⟨p, q, c, p0, hD⟩ : ∃ p q c : ℝ, 0 < p ∧ x 3 - x 4 = p • (x 2 - x 5) + q • (x 1 - x 5) + c • (x 6 - x 5) := ⟨_, _, _, hp, coordinates o0 (x 3 - x 4)⟩
  refine ⟨p, q, c, p0, ?_, hD⟩
  have f3 := on W.a3 3 4
  have g3 := on W.b3 3 4
  rw [hD] at f3 g3
  simp only [inner_add_right, real_inner_smul_right] at f3 g3
  have ha := W.u3a
  have hb := W.v3b
  rw [inner_view] at ha hb
  exact farther (q := q) W.hab p0 (off W.a3 1 5) (off W.a3 6 5) W.v3n (off' W.b3 6 5) (by linear_combination f3 + p * ha) (by linear_combination g3 + p * hb)

theorem along (ht : ⟪view x t, x 1 - x 5⟫ = 0) (r : ℝ) : ⟪view x r, x 1 - x 5⟫ = (r - t) * ⟪x 1 - x 5, x 1 - x 5⟫ := by
  simp only [view, inner_sub_left (_ • _), real_inner_smul_left] at ht ⊢
  linear_combination ht

/-- If `016` is visible at the first wall, then the view perpendicular to `15` is not before this wall. -/
theorem Early.after (W : Early x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (ht : ⟪view x t, x 1 - x 5⟫ = 0) (v0a : 0 < ⟪V 0, view x a⟫) : a ≤ t := by
  have G := W.signs H le_rfl W.hab.le v0a
  have v3a : 0 < ⟪V 3, view x a⟫ := by rw [W.v3]; exact mul_pos_of_neg_of_neg (sub_neg.2 W.hab) W.v3n
  have c : view x a ∈ closure {w | HasOutline x w ![5, 3, 6, 1] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5)} := by
    refine near ![U 0, -U 1, -U 2, U 3, V 0, -V 1, -V 2, V 3] _ (x 3 - x 2) ?_ fun w hw =>
      outline_b H W.h3 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, neg_side (.inr ⟨G.u1, off W.a1 3 2⟩), neg_side (.inl G.u2), .inr ⟨W.u3a, off' W.a3 3 2⟩, .inl G.v0, neg_side (.inl G.v1), neg_side (.inl G.v2), .inl v3a]
  have h := rows (r := ![5, 3, 6, 1]) hL (by decide) c 0 (by decide) 3 (by decide) 5 1 rfl rfl
  have TT := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (1 : Fin 7) ≠ 5)))
  rw [← neg_sub (x 1), inner_neg_right, along ht] at h
  by_contra! h'; linarith [mul_pos (sub_pos.2 h') TT]

/-- The view perpendicular to `15` is not after the second wall. -/
theorem Early.before (W : Early x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (ht : ⟪view x t, x 1 - x 5⟫ = 0) : t ≤ b := by
  have G := W.signs H W.hab.le le_rfl W.v0b
  have u3 : ⟪U 3, view x b⟫ < 0 := by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5)
  have k1 : ⟪U 1, (x 1 - x 5) + (x 3 - x 4)⟫ < 0 := by
    obtain ⟨p, q, c, -, c0, e⟩ := W.direction_34 H
    rw [e]
    simp only [inner_add_right, real_inner_smul_right, on W.a1 1 5, on W.a1 2 5]
    linarith [mul_neg_of_pos_of_neg c0 (off W.a1 6 5)]
  have k2 : ⟪V 3, (x 1 - x 5) + (x 3 - x 4)⟫ < 0 := by
    rw [inner_add_right, on W.b3 3 4, add_zero]; exact W.v3n
  have c : view x b ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ ((x 1 - x 5) + (x 3 - x 4)) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl G.u0, neg_side (.inr ⟨G.u1, k1⟩), neg_side (.inl u3), .inl G.u4, .inl G.v0, neg_side (.inl G.v1), neg_side (.inr ⟨W.v3b, k2⟩), .inl (W.v4 H)]
  have h := rows (r := ![1, 5, 4, 6]) hL (by decide) c 0 (by decide) 1 (by decide) 1 5 rfl rfl
  have TT := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (1 : Fin 7) ≠ 5)))
  rw [along ht] at h
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h TT)

/-- The view perpendicular to `15` is before the second wall. If `016` is visible there, then it is after the first wall, and the angle at `15` between the face `125` and the plane `156` is at least 90 degrees. -/
theorem Early.foot (W : Early x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (ht : ⟪view x t, x 1 - x 5⟫ = 0) :
    t ≤ b ∧ (0 < ⟪V 0, view x t⟫ → a ≤ t ∧ 0 ≤ ⟪view x t, x 6 - x 5⟫) := by
  have tb := W.before H hL ht
  refine ⟨tb, fun v0t => ?_⟩
  have at' : a ≤ t := by
    by_contra! h
    refine h.not_ge (W.after H hL ht ?_)
    rw [inner_view] at v0t ⊢
    linarith [mul_pos (sub_pos.2 h) (off' W.b0 1 5)]
  refine ⟨at', ?_⟩
  by_contra! l
  have G := W.signs H at' tb v0t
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
  refine hL (WallsInTheOtherOrder.unimodal H (T.Ap 0 (.inl G.u0)) (T.An 1 (.inr ⟨G.u1, v3⟩)) (T.An 2 (.inl G.u2)) (T.Ap 4 (.inl G.u4)) (T.Bp 0 (.inl G.v0)) (T.Bn 1 (.inl G.v1)) (T.Bn 2 (.inl G.v2))
    (T.A0 3) (T.B0 3) (fun k => ?_) (T.x0 3 5 (by decide)) (T.x0 4 5 (by decide)) (T.xp 5 1 (.inr ⟨?_, v1⟩)) (T.xp 1 6 (.inl l1)) (T.xp 4 3 (.inl l3)))
  · rcases tb.lt_or_eq with e | rfl
    · exact absurd k (T.Bp 3 (.inl (by rw [W.v3]; exact mul_pos_of_neg_of_neg (sub_neg.2 e) W.v3n))).not_gt
    · exact ⟨T.An 3 (.inl (by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5))), T.Bp 4 (.inl (W.v4 H))⟩
  · rw [← neg_sub, inner_neg_left, real_inner_comm, ht, neg_zero]

theorem exists_foot (hx : Function.Injective x) : ∃ t, ⟪view x t, x 1 - x 5⟫ = 0 := by
  have TT := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide : (1 : Fin 7) ≠ 5)))
  refine ⟨⟪x 2 - x 5, x 1 - x 5⟫ / ⟪x 1 - x 5, x 1 - x 5⟫, ?_⟩
  rw [view, inner_sub_left (_ • _), real_inner_smul_left, div_mul_cancel₀ _ TT.ne', sub_self]

/-- `WallsInTheOtherOrder.Walls.large` is a special case of `Early.foot`. -/
theorem large_of_walls (W : Walls x U V a b) : IsLocallyRupert (univ.image x) ∨ ⟪cross (x 2 - x 5) (x 1 - x 5), cross (x 6 - x 5) (x 1 - x 5)⟫ ≤ 0 := by
  by_contra! hh
  obtain ⟨hL, h⟩ := hh
  obtain ⟨s, H⟩ := W.bip
  have E := early_of_walls W
  obtain ⟨t, ht⟩ := exists_foot H.hx
  have at' := E.after H hL ht W.v0a
  have v0t : 0 < ⟪V 0, view x t⟫ := by
    have h := W.v0a
    rw [inner_view] at h ⊢
    linarith [mul_nonneg (sub_nonneg.2 at') (off' W.b0 1 5).le]
  have l := ((E.foot H hL ht).2 v0t).2
  have TT : 0 ≤ ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_nonneg
  rw [view, inner_sub_left (_ • _), real_inner_smul_left] at ht l
  rw [cross_inner, real_inner_comm (x 1 - x 5) (x 6 - x 5)] at h
  have e : (t * ⟪x 1 - x 5, x 6 - x 5⟫ - ⟪x 2 - x 5, x 6 - x 5⟫) * ⟪x 1 - x 5, x 1 - x 5⟫ = -(⟪x 2 - x 5, x 6 - x 5⟫ * ⟪x 1 - x 5, x 1 - x 5⟫ - ⟪x 2 - x 5, x 1 - x 5⟫ * ⟪x 1 - x 5, x 6 - x 5⟫) := by
    linear_combination ⟪x 1 - x 5, x 6 - x 5⟫ * ht
  linarith [mul_nonneg l TT]

/-! ### The inequality -/

/-- `X` is a product along the edge, `W` is a height in the view perpendicular to the edge. The row `h3` says that `W` is large, and the row `h4` says that it is small. So `size` is impossible.
The other hypotheses are possible: `G = p = q = 1`, `V = W = 1 / 4`, `X = l = τ = n = 1 / 4`, `r = 1`. -/
theorem no_room {G V W X τ n : ℝ} (hG : 0 < G) (hV : 0 < V) (p0 : 0 < p) (q0 : 0 < q) (l0 : 0 < l) (lq : l ≤ q) (τ0 : 0 < τ) (r0 : 0 ≤ r) (X0 : 0 < X) (h1 : q * V ≤ p * W)
    (hN : 0 ≤ n * G - (p - 1) * X) (hX : n * G ≤ p * X)
    (h3 : l * (V + τ ^ 2 * G) + τ * (n * G - (p - 1) * X) ≤ q * V - (p - 1) * W) (h4 : X ^ 2 * V + W ^ 2 * G < (X + r * (G - X)) * (G * V))
    (size : ∀ z, 0 < z → z < 1 → (p - 1) * z ≤ n → n ≤ p * z → p * (q - l * p) * ((1 - z) * (z + r)) ≤ q ^ 2 * (l * τ ^ 2 + τ * (n - (p - 1) * z))) : False := by
  have W0 : 0 < W := pos_of_mul_pos_right ((mul_pos q0 hV).trans_le h1) p0.le
  have Y0 : 0 < X + r * G := add_pos_of_pos_of_nonneg X0 (mul_nonneg r0 hG.le)
  have XG : X < G := by
    have : 0 < (V * (X + r * G)) * (G - X) := by linarith [mul_pos (pow_pos W0 2) hG]
    linarith [pos_of_mul_pos_right this (mul_pos hV Y0).le]
  -- `W` is small
  have small : q * W * G < p * ((G - X) * (X + r * G)) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 XG) Y0).le
    have := mul_lt_mul_of_pos_left h4 q0
    refine lt_of_mul_lt_mul_right ?_ W0.le
    linarith
  -- `W` is large
  have K0 : 0 < l * τ ^ 2 * G + τ * (n * G - (p - 1) * X) := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg τ0.le hN)
  have large : q * (l * τ ^ 2 * G + τ * (n * G - (p - 1) * X)) ≤ W * (q - l * p) := by
    have i2 := mul_le_mul_of_nonneg_left h3 q0.le
    have i3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 lq)
    linarith
  have M0 : 0 < q - l * p := pos_of_mul_pos_right ((mul_pos q0 K0).trans_le large) W0.le
  have i := size (X / G) (div_pos X0 hG) ((div_lt_one hG).2 XG) (by rw [← mul_div_assoc, div_le_iff₀ hG]; linarith) (by rw [← mul_div_assoc, le_div_iff₀ hG]; exact hX)
  have i' := mul_le_mul_of_nonneg_right i (mul_pos hG hG).le
  have e1 : p * (q - l * p) * ((1 - X / G) * (X / G + r)) * (G * G) = (q - l * p) * (p * ((G - X) * (X + r * G))) := by field_simp
  have e2 : q ^ 2 * (l * τ ^ 2 + τ * (n - (p - 1) * (X / G))) * (G * G) = q * G * (q * (l * τ ^ 2 * G + τ * (n * G - (p - 1) * X))) := by field_simp
  rw [e1, e2] at i'
  have j1 := mul_le_mul_of_nonneg_left large (mul_pos q0 hG).le
  have j2 := mul_lt_mul_of_pos_left small M0
  linarith

/-- `no_room` for vectors. `d` is the view perpendicular to the edge `T`. -/
theorem no_room_vectors {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T C P d : F} {τ n : ℝ} (T0 : T ≠ 0) (d0 : d ≠ 0) (dT : ⟪d, T⟫ = 0) (ind : ∀ α β : ℝ, C ≠ α • T + β • d) (hP : P = p • C - q • d + n • T)
    (p0 : 0 < p) (q0 : 0 < q) (l0 : 0 < l) (lq : l ≤ q) (τ0 : 0 < τ) (r0 : 0 ≤ r) (C0 : ⟪C, T⟫ < 0) (angle : 0 ≤ ⟪d, P⟫) (low : 0 ≤ ⟪T, P - C⟫) (row1 : ⟪d + τ • T, P⟫ ≤ 0)
    (row : ⟪d + τ • T, (P - C) + l • (d + τ • T)⟫ ≤ 0) (rowC : 0 ≤ ⟪C - r • T, -T - C⟫)
    (size : ∀ z, 0 < z → z < 1 → (p - 1) * z ≤ n → n ≤ p * z → p * (q - l * p) * ((1 - z) * (z + r)) ≤ q ^ 2 * (l * τ ^ 2 + τ * (n - (p - 1) * z))) : False := by
  have hG := real_inner_self_pos.2 T0
  have hV := real_inner_self_pos.2 d0
  have Td : ⟪T, d⟫ = 0 := by rw [real_inner_comm]; exact dT
  have CT := real_inner_comm C T
  have Cd := real_inner_comm C d
  have xP : ⟪T, P⟫ ≤ 0 := by
    rw [inner_add_left, real_inner_smul_left] at row1
    by_contra! h; linarith [mul_pos τ0 h]
  have bessel : 0 < ⟪C - (⟪C, T⟫ / ⟪T, T⟫) • T - (⟪C, d⟫ / ⟪d, d⟫) • d, C - (⟪C, T⟫ / ⟪T, T⟫) • T - (⟪C, d⟫ / ⟪d, d⟫) • d⟫ :=
    real_inner_self_pos.2 fun e => ind _ _ (by rwa [sub_sub, sub_eq_zero] at e)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, dT, Td, CT, Cd] at bessel
  subst hP
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right, dT, Td, CT, Cd] at angle low row rowC xP
  have h4 : ⟪C, T⟫ ^ 2 * ⟪d, d⟫ + ⟪C, d⟫ ^ 2 * ⟪T, T⟫ < ⟪C, C⟫ * (⟪T, T⟫ * ⟪d, d⟫) := by
    have := mul_pos bessel (mul_pos hG hV)
    field_simp at this
    linarith
  refine no_room (X := -⟪C, T⟫) (W := ⟪C, d⟫) (n := n) (r := r) hG hV p0 q0 l0 lq τ0 r0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ size
  have := mul_le_mul_of_nonneg_right (show ⟪C, C⟫ ≤ -⟪C, T⟫ + r * (⟪T, T⟫ - -⟪C, T⟫) by linarith) (mul_pos hG hV).le
  linarith

/-- The inequality of the theorem. `t` is the view perpendicular to `15`. -/
def Room (a b c p q m l r : ℝ) : Prop := ∀ t z, a ≤ t → t ≤ b → 0 < z → z < 1 → (p - 1) * z ≤ m - q * (1 - t) → m - q * (1 - t) ≤ p * z →
  p * (q - l * p) * ((1 - z) * (z + r)) ≤ q ^ 2 * (l * (c - t) ^ 2 + (c - t) * (m - q * (1 - t) - (p - 1) * z))

/-- A simple inequality that is enough. -/
theorem room_of_le (hbc : b < c) (l0 : 0 < l) (r0 : 0 ≤ r) (h : p * (q - l * p) * (1 + r) ^ 2 ≤ 4 * l * (q * (c - b)) ^ 2) : Room a b c p q m l r := by
  intro t z _ tb z0 z1 hN _
  have u := sub_pos.2 hbc
  have k1 : (c - b) ^ 2 ≤ (c - t) ^ 2 := pow_le_pow_left₀ u.le (by linarith) 2
  have k2 := mul_nonneg (sq_nonneg q) (mul_nonneg (show 0 ≤ c - t by linarith) (sub_nonneg.2 hN))
  have k3 := mul_le_mul_of_nonneg_left k1 (mul_nonneg (sq_nonneg q) l0.le)
  have k4 : 0 ≤ q ^ 2 * l * (c - b) ^ 2 := by positivity
  have zz := mul_pos (sub_pos.2 z1) (add_pos_of_pos_of_nonneg z0 r0)
  rcases le_or_gt (p * (q - l * p)) 0 with M | M
  · linarith [mul_nonneg (neg_nonneg.2 M) zz.le]
  · linarith [mul_nonneg M.le (sq_nonneg (1 - r - 2 * z))]

/-! ### The hypotheses -/

/-- The view along the side `01`, or a view next to it in the plane of the face `015`. -/
noncomputable def side (x : Fin 7 → ℝ³) (r : ℝ) : ℝ³ := (x 0 - x 1) + r • (x 5 - x 1)

/-- Next to the view `v` there is the outline `5 3 6 0` or `5 2 6 0`, and the diagonal `56` is in front. -/
def Cell (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (v : ℝ³) : Prop :=
  (⟪U 2, v⟫ < 0 ∧ ⟪V 2, v⟫ < 0 ∧ 0 ≤ ⟪U 3, v⟫ ∧ 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) ∨
  (0 ≤ ⟪U 2, v⟫ ∧ 0 ≤ ⟪V 2, v⟫ ∧ 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0))

/-- A bipyramid with walls at `a < b < c`, without the inequality. -/
structure Walls4 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b c p q m l k r : ℝ) : Prop where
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
  hbc : b < c
  hc : c < 1
  u3a : ⟪U 3, view x a⟫ = 0
  v3b : ⟪V 3, view x b⟫ = 0
  v0b : 0 < ⟪V 0, view x b⟫
  u4c : 0 < ⟪U 4, view x c⟫
  h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0
  h3 : 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
  hm : x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)
  l0 : 0 < l
  hl : x 0 - x 6 = l • view x c + k • (x 4 - x 6)
  r0 : 0 ≤ r
  cell : Cell x U V (side x r)

theorem Walls4.map (W : Walls4 x U V a b c p q m l k r) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Walls4 (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b c p q m l k r := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  have hv : ∀ r, view (fun i => A (x i)) r = A (view x r) := fun r => by simp only [view, map_sub, map_smul]
  have hs : side (fun i => A (x i)) r = A (side x r) := by simp only [side, map_sub, map_add, map_smul]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = d * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have d0 : d ≠ 0 := by
    rintro rfl
    have := hd (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
    simp [det3] at this
  have dd := mul_self_pos.2 d0
  have e : ∀ p q r p' q' r', det3 (A p) (A q) (A r) * det3 (A p') (A q') (A r') = d * d * (det3 p q r * det3 p' q' r') := fun p q r p' q' r' => by rw [hd, hd]; ring
  exact { a0 := n W.a0, a1 := n W.a1, a2 := n W.a2, a3 := n W.a3, a4 := n W.a4, b0 := n W.b0, b1 := n W.b1, b2 := n W.b2, b3 := n W.b3, b4 := n W.b4
          hab := W.hab, hbc := W.hbc, hc := W.hc
          u3a := by rw [hv, adjoint_inner]; exact W.u3a
          v3b := by rw [hv, adjoint_inner]; exact W.v3b
          v0b := by rw [hv, adjoint_inner]; exact W.v0b
          u4c := by rw [hv, adjoint_inner]; exact W.u4c
          h4 := by simp only [← map_sub, e]; exact mul_neg_of_pos_of_neg dd W.h4
          h3 := by simp only [← map_sub, e]; exact mul_pos dd W.h3
          hm := by simp only [← map_sub, ← map_smul, ← map_add]; exact congrArg A W.hm
          l0 := W.l0
          hl := by rw [hv]; simp only [← map_sub, ← map_smul, ← map_add]; exact congrArg A W.hl
          r0 := W.r0
          cell := by rw [hs]; simp only [Cell, ← map_sub, e, adjoint_inner, mul_pos_iff_of_pos_left dd]; exact W.cell }

theorem Walls4.bip (W : Walls4 x U V a b c p q m l k r) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-! ### Signs -/

theorem Walls4.p_pos (W : Walls4 x U V a b c p q m l k r) : 0 < p := by
  have h := congrArg (fun y => ⟪U 1, y⟫) W.hm
  simp only [inner_add_right, real_inner_smul_right, on W.a1 2 1, on W.a1 1 5] at h
  exact pos_of_mul_neg_left (b := ⟪U 1, x 0 - x 1⟫) (by linarith [off W.a1 6 1]) (off W.a1 0 1).le

theorem Walls4.q_pos (W : Walls4 x U V a b c p q m l k r) : 0 < q := by
  have h := congrArg (fun y => ⟪U 0, y⟫) W.hm
  simp only [inner_add_right, real_inner_smul_right, on W.a0 0 1, on W.a0 1 5] at h
  exact pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by linarith [off W.a0 6 1]) (off W.a0 2 1).le

theorem Walls4.v4c (W : Walls4 x U V a b c p q m l k r) : ⟪V 4, view x c⟫ = 0 := by
  have h := congrArg (fun y => ⟪V 4, y⟫) W.hl
  simp only [inner_add_right, real_inner_smul_right, on W.b4 0 6, on W.b4 4 6] at h
  exact (mul_eq_zero.1 (show l * ⟪V 4, view x c⟫ = 0 by linarith)).resolve_left W.l0.ne'

theorem Walls4.v3c (W : Walls4 x U V a b c p q m l k r) : ⟪V 3, view x c⟫ < 0 := by
  have h := congrArg (fun y => ⟪V 3, y⟫) W.hl
  simp only [inner_add_right, real_inner_smul_right, on W.b3 4 6] at h
  exact neg_of_mul_neg_right (a := l) (by linarith [off W.b3 0 6]) W.l0.le

theorem Walls4.v3n (W : Walls4 x U V a b c p q m l k r) : ⟪V 3, x 1 - x 5⟫ < 0 := by
  have h1 := W.v3b
  have h2 := W.v3c
  rw [inner_view] at h1 h2
  exact neg_of_mul_neg_right (a := c - b) (by linarith) (sub_pos.2 W.hbc).le

theorem Walls4.v0c (W : Walls4 x U V a b c p q m l k r) : 0 < ⟪V 0, view x c⟫ := by
  have h := W.v0b
  rw [inner_view] at h ⊢
  linarith [mul_pos (sub_pos.2 W.hbc) (off' W.b0 1 5)]

theorem Walls4.early (W : Walls4 x U V a b c p q m l k r) : Early x U V a b :=
  { W with
    hb := W.hbc.trans W.hc
    v3n := W.v3n
    u4b := by
      have h1 := W.u4c
      rw [inner_view] at h1 ⊢
      linarith [mul_neg_of_pos_of_neg (sub_pos.2 W.hbc) (off W.a4 1 5)] }

theorem Walls4.v4n (W : Walls4 x U V a b c p q m l k r) (H : Bip x s 5 6 U V) : ⟪V 4, x 1 - x 5⟫ < 0 := by
  have h1 := W.early.v4 H
  have h2 := W.v4c
  rw [inner_view] at h1 h2
  exact neg_of_mul_neg_right (a := c - b) (by linarith) (sub_pos.2 W.hbc).le

theorem Walls4.k_nonneg (W : Walls4 x U V a b c p q m l k r) : 0 ≤ k := by
  have h := congrArg (fun y => ⟪V 0, y⟫) W.hl
  simp only [inner_add_right, real_inner_smul_right, on W.b0 0 6] at h
  exact (pos_of_mul_neg_left (b := ⟪V 0, x 4 - x 6⟫) (by linarith [mul_pos W.l0 W.v0c]) (off W.b0 4 6).le).le

/-- The product with the normal of `016`, in coordinates. -/
theorem Walls4.v0_view (W : Walls4 x U V a b c p q m l k r) (t : ℝ) : q * ⟪V 0, view x t⟫ = (m - q * (1 - t)) * ⟪V 0, x 1 - x 5⟫ := by
  have h := congrArg (fun y => ⟪V 0, y⟫) W.hm
  simp only [inner_add_right, real_inner_smul_right, on W.b0 6 1, on W.b0 0 1] at h
  have e : ⟪V 0, x 2 - x 1⟫ = ⟪V 0, x 2 - x 5⟫ - ⟪V 0, x 1 - x 5⟫ := by simp only [inner_sub_right]; ring
  rw [e] at h
  rw [inner_view]; linear_combination h

/-- `6` is farther from the plane of the face `125` than `0`, because `016` is visible at the second wall. -/
theorem Walls4.one_lt_p (W : Walls4 x U V a b c p q m l k r) : 1 < p := by
  have n0 : 0 < m - q * (1 - b) := by
    have := mul_pos W.q_pos W.v0b
    rw [W.v0_view] at this
    exact pos_of_mul_pos_left this (off' W.b0 1 5).le
  have h := congrArg (fun y => ⟪V 3, y⟫) W.hm
  have hb := W.v3b
  have k1 := off' W.b3 6 1
  have k2 := off W.b3 0 6
  have e1 : ⟪V 3, x 2 - x 1⟫ = ⟪V 3, x 2 - x 5⟫ - ⟪V 3, x 1 - x 5⟫ := by simp only [inner_sub_right]; ring
  have e2 : ⟪V 3, x 0 - x 6⟫ = ⟪V 3, x 0 - x 1⟫ - ⟪V 3, x 6 - x 1⟫ := by simp only [inner_sub_right]; ring
  rw [inner_view] at hb
  simp only [inner_add_right, real_inner_smul_right, e1] at h
  rw [e2] at k2
  have k3 : ⟪V 3, x 6 - x 1⟫ < p * ⟪V 3, x 0 - x 1⟫ := by linarith [mul_neg_of_pos_of_neg n0 W.v3n, congrArg (fun y => q * y) hb]
  have k4 : 0 < ⟪V 3, x 0 - x 1⟫ := pos_of_mul_pos_right (k1.trans k3) W.p_pos.le
  exact sub_pos.1 (pos_of_mul_pos_left (b := ⟪V 3, x 0 - x 1⟫) (by linarith) k4.le)

/-- `4` is closer to the plane of the face `015` than `6`. This follows from the walls `b` and `c`. -/
theorem Walls4.closer (W : Walls4 x U V a b c p q m l k r) (H : Bip x s 5 6 U V) : 0 < ⟪U 0, x 4 - x 6⟫ := by
  have o1 := orient H
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; rw [e, mul_zero] at o1; exact lt_irrefl _ o1
  have hα : det3 (x 4 - x 6) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have e1 : det3 (x 4 - x 6) (x 1 - x 5) (x 6 - x 5) = det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) := by simp only [det3, PiLp.sub_apply]; ring
    rw [e1, ← mul_div_mul_right _ _ o0]
    exact div_neg_of_neg_of_pos W.h4 (mul_self_pos.2 o0)
  obtain ⟨α, β, γ, α0, hy⟩ : ∃ α β γ : ℝ, α < 0 ∧ x 4 - x 6 = α • (x 2 - x 5) + β • (x 1 - x 5) + γ • (x 6 - x 5) := ⟨_, _, _, hα, coordinates o0 _⟩
  have ex : ∀ n : ℝ³, ⟪n, x 4 - x 6⟫ = α * ⟪n, x 2 - x 5⟫ + β * ⟪n, x 1 - x 5⟫ + γ * ⟪n, x 6 - x 5⟫ := fun n => by
    rw [hy]; simp only [inner_add_right, real_inner_smul_right]
  have γ0 : γ ≤ 0 := by
    by_contra! γ0
    have h4 := ex (V 4)
    have h0 := ex (V 0)
    have wc := W.v4c
    have wb := W.v0b
    rw [inner_view] at wc wb
    rw [on W.b4 4 6] at h4
    have k1 : 0 < α * c + β := by
      refine pos_of_mul_neg_left (b := ⟪V 4, x 1 - x 5⟫) ?_ (W.v4n H).le
      have : (α * c + β) * ⟪V 4, x 1 - x 5⟫ = -(γ * ⟪V 4, x 6 - x 5⟫) := by linear_combination α * wc - h4
      rw [this]
      linarith [mul_pos γ0 (off' W.b4 6 5)]
    have e : ⟪V 0, x 6 - x 5⟫ = ⟪V 0, x 1 - x 5⟫ := by
      have := on W.b0 6 1
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [e] at h0
    have k2 : 0 < α * b + β + γ := by linarith [mul_pos_of_neg_of_neg α0 (sub_neg.2 W.hbc)]
    linarith [mul_pos k2 (off' W.b0 1 5), mul_neg_of_neg_of_pos α0 wb, off W.b0 4 6]
  rw [ex, on W.a0 1 5]
  linarith [mul_pos_of_neg_of_neg α0 (off W.a0 2 5), mul_nonneg_of_nonpos_of_nonpos γ0 (off W.a0 6 5).le]

theorem Walls4.l_le_q (W : Walls4 x U V a b c p q m l k r) (H : Bip x s 5 6 U V) : l ≤ q := by
  have h := congrArg (fun y => ⟪U 0, y⟫) W.hl
  have h1 := congrArg (fun y => ⟪U 0, y⟫) W.hm
  have h2 := off W.a0 2 5
  have k1 := on W.a0 0 1
  have k2 := on W.a0 1 5
  simp only [inner_add_right, real_inner_smul_right, inner_view, k1, k2] at h h1
  have k := mul_nonneg W.k_nonneg (W.closer H).le
  have e1 : ⟪U 0, x 2 - x 1⟫ = ⟪U 0, x 2 - x 5⟫ := by simp only [inner_sub_right] at k2 ⊢; linarith
  have e2 : ⟪U 0, x 0 - x 6⟫ = -⟪U 0, x 6 - x 1⟫ := by simp only [inner_sub_right] at k1 ⊢; linarith
  rw [e2, h1, e1] at h
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := -⟪U 0, x 2 - x 5⟫) ?_ (neg_pos.2 h2))
  linarith

/-! ### The quadrilaterals -/

/-- At the third wall, `1` and `4` are at least as high as `6`. -/
theorem Walls4.row_c (W : Walls4 x U V a b c p q m l k r) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪view x c, x 1 - x 6⟫ ∧ 0 ≤ ⟪view x c, x 4 - x 6⟫ := by
  have u0 : 0 < ⟪U 0, view x c⟫ := by rw [inner_view, on W.a0 1 5]; linarith [off W.a0 2 5]
  have u1 : ⟪U 1, view x c⟫ = 0 := by rw [inner_view, on W.a1 1 5, on W.a1 2 5]; ring
  have u3 : ⟪U 3, view x c⟫ < 0 := by rw [W.early.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 (W.hab.trans W.hbc)) (off W.a3 1 5)
  have v1 : ⟪V 1, view x c⟫ < 0 := by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on W.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 W.hc) (off' W.b1 1 5)]
  have k : view x c ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (x 6 - x 2) ?_ fun w hw =>
      outline_a H W.h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl u0, neg_side (.inr ⟨u1, off W.a1 6 2⟩), neg_side (.inl u3), .inl W.u4c, .inl W.v0c, neg_side (.inl v1), neg_side (.inl W.v3c), .inr ⟨W.v4c, off' W.b4 6 2⟩]
  exact ⟨rows (r := ![1, 5, 4, 6]) hL (by decide) k 0 (by decide) 3 (by decide) 1 6 rfl rfl, rows (r := ![1, 5, 4, 6]) hL (by decide) k 2 (by decide) 3 (by decide) 4 6 rfl rfl⟩

/-- The plane of `0`, `5`, `6`. -/
theorem turn_0 (H : Bip x s 5 6 U V) {i : Fin 7} (h : 0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x i - x 0) (x 5 - x 0) (x 6 - x 0)) : 0 < s * det3 (x i - x 5) (x 0 - x 5) (x 6 - x 5) := by
  have e : ∀ i, det3 (x i - x 0) (x 5 - x 0) (x 6 - x 0) = -det3 (x i - x 5) (x 0 - x 5) (x 6 - x 5) := fun i => by simp only [det3, PiLp.sub_apply]; ring
  rw [e, e, neg_mul_neg] at h
  have h1 := (turns H).1
  have : 0 < (s * det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5)) * (s * det3 (x i - x 5) (x 0 - x 5) (x 6 - x 5)) := by
    linarith [mul_pos (mul_self_pos.2 H.s0) h]
  exact pos_of_mul_pos_right this h1.le

theorem outline_53 (H : Bip x s 5 6 U V) (h : 0 < s * det3 (x 3 - x 5) (x 0 - x 5) (x 6 - x 5)) (w0 : ⟪U 0, w⟫ < 0) (w2 : ⟪U 2, w⟫ < 0) (w3 : 0 < ⟪U 3, w⟫) (w4 : 0 < ⟪U 4, w⟫)
    (z0 : ⟪V 0, w⟫ < 0) (z2 : ⟪V 2, w⟫ < 0) (z3 : 0 < ⟪V 3, w⟫) (z4 : 0 < ⟪V 4, w⟫) :
    HasOutline x w ![5, 3, 6, 0] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5) := by
  have e53 := edge_53 H w3 w2
  refine ⟨outline4 H.hx (by rintro rfl; simp at w0) (by decide) e53 (edge_36 H z3 z2) (H.s4q.rot.rot.edge H.hx 1 H.b4 H.b0 z4 z0) (H.s4p.rot.edge H.hx 1 H.a4 H.a0 w4 w0), ?_⟩
  have k := left H.hx (by decide) e53 6 (by decide) (by decide)
  have e : Minimality.det3 (x 3 - x 5) (x 6 - x 5) w = det3 (x 3 - x 5) (x 6 - x 5) w := by simp only [det3_expand, det3]
  rw [e] at k
  refine same k (lt_of_lt_of_eq h ?_)
  simp only [det3, PiLp.sub_apply]; ring

theorem outline_52 (H : Bip x s 5 6 U V) (h : 0 < s * det3 (x 2 - x 5) (x 0 - x 5) (x 6 - x 5)) (w0 : ⟪U 0, w⟫ < 0) (w1 : ⟪U 1, w⟫ < 0) (w2 : 0 < ⟪U 2, w⟫) (w4 : 0 < ⟪U 4, w⟫)
    (z0 : ⟪V 0, w⟫ < 0) (z1 : ⟪V 1, w⟫ < 0) (z2 : 0 < ⟪V 2, w⟫) (z4 : 0 < ⟪V 4, w⟫) :
    HasOutline x w ![5, 2, 6, 0] ∧ 0 ≤ det3 (x 2 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 2 - x 5) (x 0 - x 5) := by
  have e52 : Edge x s w 5 2 := H.s2p.rot.rot.edge H.hx 1 H.a2 H.a1 w2 w1
  refine ⟨outline4 H.hx (by rintro rfl; simp at w0) (by decide) e52 (H.s2q.rot.edge H.hx 1 H.b2 H.b1 z2 z1) (H.s4q.rot.rot.edge H.hx 1 H.b4 H.b0 z4 z0) (H.s4p.rot.edge H.hx 1 H.a4 H.a0 w4 w0), ?_⟩
  have k := left H.hx (by decide) e52 6 (by decide) (by decide)
  have e : Minimality.det3 (x 2 - x 5) (x 6 - x 5) w = det3 (x 2 - x 5) (x 6 - x 5) w := by simp only [det3_expand, det3]
  rw [e] at k
  refine same k (lt_of_lt_of_eq h ?_)
  simp only [det3, PiLp.sub_apply]; ring

/-- The face `346` is visible in the view `side x r`, if `345` is not hidden. -/
theorem Early.v3_side (W : Early x U V a b) (H : Bip x s 5 6 U V) (h : 0 ≤ ⟪U 3, side x r⟫) : 0 < ⟪V 3, side x r⟫ := by
  have o1 := orient H
  have o0 : det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) ≠ 0 := by
    intro e; rw [e, mul_zero] at o1; exact lt_irrefl _ o1
  obtain ⟨p', q', c', p0, c0, e⟩ := W.direction_34 H
  have hα : det3 (side x r) (x 1 - x 5) (x 6 - x 5) / det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 := by
    have e1 : det3 (side x r) (x 1 - x 5) (x 6 - x 5) = -det3 (x 1 - x 5) (x 0 - x 5) (x 6 - x 5) := by simp only [side, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e1, ← mul_div_mul_left _ _ H.s0]
    exact div_neg_of_neg_of_pos (by linarith [(turns H).1]) o1
  obtain ⟨α, β, γ, α0, hz⟩ : ∃ α β γ : ℝ, α < 0 ∧ side x r = α • (x 2 - x 5) + β • (x 1 - x 5) + γ • (x 6 - x 5) := ⟨_, _, _, hα, coordinates o0 _⟩
  have ex : ∀ n : ℝ³, ⟪n, side x r⟫ = α * ⟪n, x 2 - x 5⟫ + β * ⟪n, x 1 - x 5⟫ + γ * ⟪n, x 6 - x 5⟫ := fun n => by
    rw [hz]; simp only [inner_add_right, real_inner_smul_right]
  have ed : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = p' * ⟪n, x 2 - x 5⟫ + q' * ⟪n, x 1 - x 5⟫ + c' * ⟪n, x 6 - x 5⟫ := fun n => by
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have g0 : 0 < γ := by
    have h := ex (U 1)
    rw [on W.a1 2 5, on W.a1 1 5, side, inner_add_right, real_inner_smul_right, on W.a1 5 1] at h
    exact pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 5⟫) (by linarith [off W.a1 0 1]) (off W.a1 6 5).le
  have B0 : 0 < p' * γ - α * c' := by linarith [mul_pos p0 g0, mul_neg_of_neg_of_pos α0 c0]
  have k : ∀ n : ℝ³, ⟪n, x 3 - x 4⟫ = 0 → p' * ⟪n, side x r⟫ = (p' * β - α * q') * ⟪n, x 1 - x 5⟫ + (p' * γ - α * c') * ⟪n, x 6 - x 5⟫ := fun n hn => by
    rw [ed] at hn; rw [ex]; linear_combination α * hn
  have k1 := k _ (on W.a3 3 4)
  have k2 := k _ (on W.b3 3 4)
  have A0 : p' * β - α * q' < 0 := by
    refine neg_of_mul_pos_left (b := ⟪U 3, x 1 - x 5⟫) ?_ (off W.a3 1 5).le
    linarith [mul_nonneg p0.le h, mul_neg_of_pos_of_neg B0 (off W.a3 6 5)]
  refine pos_of_mul_pos_right (a := p') ?_ p0.le
  rw [k2]
  linarith [mul_pos_of_neg_of_neg A0 W.v3n, mul_pos B0 (off' W.b3 6 5)]

/-- In the view `side x r`, `5` and `6` are at least as high as `0`. -/
theorem Early.row_side (W : Early x U V a b) (H : Bip x s 5 6 U V) (v4n : ⟪V 4, x 1 - x 5⟫ < 0) (r0 : 0 ≤ r) (C : Cell x U V (side x r)) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪side x r, x 5 - x 0⟫ ∧ 0 ≤ ⟪side x r, x 6 - x 0⟫ := by
  have is : ∀ n : ℝ³, ⟪n, side x r⟫ = ⟪n, x 0 - x 1⟫ + r * ⟪n, x 5 - x 1⟫ := fun n => by rw [side, inner_add_right, real_inner_smul_right]
  have u0 : ⟪U 0, side x r⟫ = 0 := by rw [is, on W.a0 0 1, on W.a0 5 1]; ring
  have v0 : ∀ {z}, ⟪V 0, z⟫ < 0 → ⟪V 0, side x r⟫ < 0 ∨ ⟪V 0, side x r⟫ = 0 ∧ ⟪V 0, z⟫ < 0 := fun {z} hz => by
    rw [is, on W.b0 0 1, zero_add]
    rcases r0.lt_or_eq with h | h
    · exact .inl (mul_neg_of_pos_of_neg h (off W.b0 5 1))
    · exact .inr ⟨by rw [← h, zero_mul], hz⟩
  have u4 : 0 < ⟪U 4, side x r⟫ := by
    rw [is]; linarith [off' W.a4 0 1, mul_nonneg r0 (off' W.a4 5 1).le]
  have v4 : 0 < ⟪V 4, side x r⟫ := by
    have := v4n
    rw [← neg_sub, inner_neg_right] at this
    rw [is]; linarith [off' W.b4 0 1, mul_nonneg r0 (neg_neg_iff_pos.1 this).le]
  rcases C with ⟨c2, d2, c3, o⟩ | ⟨c2, d2, o⟩
  · have k : side x r ∈ closure {w | HasOutline x w ![5, 3, 6, 0] ∧ 0 ≤ det3 (x 3 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 3 - x 5) (x 0 - x 5)} := by
      refine near ![-U 0, -U 2, U 3, U 4, -V 0, -V 2, V 3, V 4] _ (x 3 - x 0) ?_ fun w hw =>
        outline_53 H (turn_0 H o) (neg_side' (hw 0)) (neg_side' (hw 1)) (hw 2) (hw 3) (neg_side' (hw 4)) (neg_side' (hw 5)) (hw 6) (hw 7)
      intro i
      fin_cases i
      exacts [neg_side (.inr ⟨u0, off W.a0 3 0⟩), neg_side (.inl c2), c3.lt_or_eq.imp id fun e => ⟨e.symm, off' W.a3 3 0⟩, .inl u4,
        neg_side (v0 (off W.b0 3 0)), neg_side (.inl d2), .inl (W.v3_side H c3), .inl v4]
    have R := rows (r := ![5, 3, 6, 0]) hL (by decide) k
    exact ⟨R 0 (by decide) 3 (by decide) 5 0 rfl rfl, R 2 (by decide) 3 (by decide) 6 0 rfl rfl⟩
  · have u1 : ⟪U 1, side x r⟫ < 0 := by rw [is, on W.a1 5 1]; linarith [off W.a1 0 1]
    have v1 : ⟪V 1, side x r⟫ < 0 := by rw [is]; linarith [off W.b1 0 1, mul_nonneg r0 (neg_pos.2 (off W.b1 5 1)).le]
    have k : side x r ∈ closure {w | HasOutline x w ![5, 2, 6, 0] ∧ 0 ≤ det3 (x 2 - x 5) (x 6 - x 5) w * det3 (x 6 - x 5) (x 2 - x 5) (x 0 - x 5)} := by
      refine near ![-U 0, -U 1, U 2, U 4, -V 0, -V 1, V 2, V 4] _ (x 2 - x 0) ?_ fun w hw =>
        outline_52 H (turn_0 H o) (neg_side' (hw 0)) (neg_side' (hw 1)) (hw 2) (hw 3) (neg_side' (hw 4)) (neg_side' (hw 5)) (hw 6) (hw 7)
      intro i
      fin_cases i
      exacts [neg_side (.inr ⟨u0, off W.a0 2 0⟩), neg_side (.inl u1), c2.lt_or_eq.imp id fun e => ⟨e.symm, off' W.a2 2 0⟩, .inl u4,
        neg_side (v0 (off W.b0 2 0)), neg_side (.inl v1), d2.lt_or_eq.imp id fun e => ⟨e.symm, off' W.b2 2 0⟩, .inl v4]
    have R := rows (r := ![5, 2, 6, 0]) hL (by decide) k
    exact ⟨R 0 (by decide) 3 (by decide) 5 0 rfl rfl, R 2 (by decide) 3 (by decide) 6 0 rfl rfl⟩

/-! ### The view along the edge `15` -/

/-- As `ThreeWalls.not_both`, with `0` in place of `1`: The edge `26` passes in front of the diagonal `03`. -/
theorem not_both_0 (H : Bip x s 5 6 U V) (e06 : Edge x s w 0 6) (v2 : 0 < ⟪V 2, w⟫) (u2 : ⟪U 2, w⟫ < 0) (v3 : ⟪V 3, w⟫ < 0) (h02 : ⟪x 2, w⟫ < ⟪x 0, w⟫) (h06 : ⟪x 6, w⟫ < ⟪x 0, w⟫) (h32 : ⟪x 2, w⟫ < ⟪x 3, w⟫) (h36 : ⟪x 6, w⟫ < ⟪x 3, w⟫) : False := by
  have o' : 0 < s * det3 (x 6 - x 2) (x 0 - x 2) (x 3 - x 2) := by
    refine lt_of_lt_of_eq (H.s2q 0 (by decide)) ?_
    simp only [det3_expand, det3, PiLp.sub_apply]; ring
  have o : det3 (x 6 - x 2) (x 0 - x 2) (x 3 - x 2) ≠ 0 := by
    intro e; rw [e, mul_zero] at o'; exact lt_irrefl _ o'
  have g' : det3 (x 6 - x 2) (x 0 - x 2) w / det3 (x 6 - x 2) (x 0 - x 2) (x 3 - x 2) < 0 := by
    have k := left H.hx (by decide) e06 2 (by decide) (by decide)
    have e : s * Minimality.det3 (x 6 - x 0) (x 2 - x 0) w = -(s * det3 (x 6 - x 2) (x 0 - x 2) w) := by simp only [det3_expand, det3, PiLp.sub_apply]; ring
    rw [e] at k
    rw [← mul_div_mul_left _ _ H.s0]
    exact div_neg_of_neg_of_pos (by linarith) o'
  obtain ⟨α, β, γ, g, hw⟩ : ∃ α β γ : ℝ, γ < 0 ∧ w = α • (x 6 - x 2) + β • (x 0 - x 2) + γ • (x 3 - x 2) := ⟨_, _, _, g', coordinates o w⟩
  have ex : ∀ n : ℝ³, ⟪n, w⟫ = α * ⟪n, x 6 - x 2⟫ + β * ⟪n, x 0 - x 2⟫ + γ * ⟪n, x 3 - x 2⟫ := fun n => by
    have := congrArg (fun y => ⟪n, y⟫) hw
    simpa only [inner_add_right, real_inner_smul_right] using this
  have f : β < 0 := by
    have h := ex (V 2)
    rw [on H.b2 6 2, on H.b2 3 2] at h
    exact neg_of_mul_pos_left (b := ⟪V 2, x 0 - x 2⟫) (by linarith) (off H.b2 0 2).le
  have d : 0 < α := by
    have h := ex (U 2)
    rw [on H.a2 3 2] at h
    exact pos_of_mul_neg_left (b := ⟪U 2, x 6 - x 2⟫) (by linarith [mul_pos_of_neg_of_neg f (off H.a2 0 2)]) (off H.a2 6 2).le
  have d' : 0 < -(α + β + γ) := by
    have h := ex (V 3)
    have k1 := off H.b3 2 6
    have k3 := on H.b3 3 6
    refine pos_of_mul_neg_left (b := ⟪V 3, x 2 - x 6⟫) ?_ k1.le
    have k4 := mul_pos_of_neg_of_neg f (off H.b3 0 6)
    have e : ⟪V 3, w⟫ = -(α + β + γ) * ⟪V 3, x 2 - x 6⟫ + β * ⟪V 3, x 0 - x 6⟫ + γ * ⟪V 3, x 3 - x 6⟫ := by
      rw [h]; simp only [inner_sub_right]; ring
    rw [k3] at e
    linarith
  have n := ex w
  have ww : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
  simp only [inner_sub_right] at n
  simp only [real_inner_comm w] at h02 h06 h32 h36
  rcases le_total ⟪w, x 0⟫ ⟪w, x 3⟫ with h | h
  · linarith [mul_pos d (sub_pos.2 h06), mul_pos d' (sub_pos.2 h02), mul_nonneg (neg_pos.2 g).le (sub_nonneg.2 h)]
  · linarith [mul_pos d (sub_pos.2 h36), mul_pos d' (sub_pos.2 h32), mul_nonneg (neg_pos.2 f).le (sub_nonneg.2 h)]

/-- The outline next to the view along the edge `15` is unimodal, if `0` is higher than `6`, or at least as high as `1`. Here `1` is higher than `2`. -/
theorem unimodal (H : Bip x s 5 6 U V) (v3n : ⟪V 3, x 1 - x 5⟫ < 0) (v4n : ⟪V 4, x 1 - x 5⟫ < 0) (h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫) (h : 0 < ⟪x 0 - x 6, x 1 - x 5⟫ ∨ 0 ≤ ⟪x 0 - x 1, x 1 - x 5⟫) : IsLocallyRupert (univ.image x) := by
  have CC := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (0 : Fin 7) ≠ 1)))
  -- a small number, so that `0` is higher than `1` after the tilt if they have the same height before
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 < ⟪x 0 - x 1, x 0 - x 1⟫ + δ * ⟪x 0 - x 1, x 2 - x 1⟫ := by
    have n := abs_nonneg ⟪x 0 - x 1, x 2 - x 1⟫
    have δ0 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ / (1 + |⟪x 0 - x 1, x 2 - x 1⟫|) := div_pos CC (by linarith)
    refine ⟨_, δ0, ?_⟩
    have e : ⟪x 0 - x 1, x 0 - x 1⟫ / (1 + |⟪x 0 - x 1, x 2 - x 1⟫|) * (1 + |⟪x 0 - x 1, x 2 - x 1⟫|) = ⟪x 0 - x 1, x 0 - x 1⟫ := div_mul_cancel₀ _ (by linarith)
    linarith [mul_le_mul_of_nonneg_left (neg_abs_le ⟪x 0 - x 1, x 2 - x 1⟫) δ0.le]
  obtain ⟨w, T⟩ := H.tilt (x 1 - x 5) ((x 0 - x 1) + δ • (x 2 - x 1))
  have u0 := T.An 0 (.inr ⟨on H.a0 1 5, by rw [inner_add_right, real_inner_smul_right, on H.a0 0 1]; linarith [mul_neg_of_pos_of_neg δ0 (off H.a0 2 1)]⟩)
  have u1 := T.An 1 (.inr ⟨on H.a1 1 5, by rw [inner_add_right, real_inner_smul_right, on H.a1 2 1]; linarith [off H.a1 0 1]⟩)
  have u2 := T.An 2 (.inl (off H.a2 1 5))
  have v0 := T.Bp 0 (.inl (off' H.b0 1 5))
  have v1 := T.Bp 1 (.inl (off' H.b1 1 5))
  have v3 := T.Bn 3 (.inl v3n)
  have v4 := T.Bn 4 (.inl v4n)
  have k12 := T.xp 1 2 (.inl h12)
  have k : ⟪x 6, w⟫ < ⟪x 0, w⟫ ∨ ⟪x 1, w⟫ < ⟪x 0, w⟫ := h.imp (fun h => T.xp 0 6 (.inl h)) fun h =>
    T.xp 0 1 (h.lt_or_eq.imp id fun e => ⟨e.symm, by rw [inner_add_right, real_inner_smul_right]; exact hδ⟩)
  have w0 : w ≠ 0 := by rintro rfl; simp at v0
  have e10 : Edge x s w 1 0 := H.s0q.edge H.hx 5 H.b0 H.a0 v0 u0
  have e06 := H.edge_0q v0 v4
  have e21 := H.edge_ring.1 v1 u1
  rcases lt_or_gt_of_ne (T.x0 0 1 (by decide)) with k10 | k01
  · have k06 := k.resolve_right k10.not_gt
    rcases lt_or_gt_of_ne (T.B0 2) with v2 | v2
    · exact cycle4 H.hx H.s0 w0 e10 e06 (H.edge_q.2.1 v1 v2) e21 (.inl k10) (.inl k06) (.inr k12)
    · refine cycle5 H.hx H.s0 w0 e10 e06 (H.edge_q.2.2.1 v2 v3) (H.edge_ring.2.1 v2 u2) e21 (.inl k10) (.inl k06) ?_ (.inr k12)
      rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
      · exact .inl h
      · rcases lt_or_gt_of_ne (T.x0 3 2 (by decide)) with h' | h'
        · exact .inr h'
        · exact (not_both H v1 v2 u2 v3 k12 (k06.trans k10) h' h).elim
  · rcases lt_or_gt_of_ne (T.x0 6 0 (by decide)) with k06 | k60 <;> rcases lt_or_gt_of_ne (T.B0 2) with v2 | v2
    · exact cycle4 H.hx H.s0 w0 e06 (H.edge_q.2.1 v1 v2) e21 e10 (.inl k06) (.inr k12) (.inr k01)
    · refine cycle5 H.hx H.s0 w0 e06 (H.edge_q.2.2.1 v2 v3) (H.edge_ring.2.1 v2 u2) e21 e10 (.inl k06) ?_ (.inr k12) (.inr k01)
      rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
      · exact .inl h
      · rcases lt_or_gt_of_ne (T.x0 3 2 (by decide)) with h' | h'
        · exact .inr h'
        · exact (not_both_0 H e06 v2 u2 v3 (k12.trans k01) k06 h' h).elim
    · exact cycle4 H.hx H.s0 w0 (H.edge_q.2.1 v1 v2) e21 e10 e06 (.inr k12) (.inr k01) (.inr k60)
    · have e63 := H.edge_q.2.2.1 v2 v3
      have e32 := H.edge_ring.2.1 v2 u2
      rcases lt_or_gt_of_ne (T.x0 3 6 (by decide)) with h | h
      · exact cycle5 H.hx H.s0 w0 e63 e32 e21 e10 e06 (.inl h) (.inr k12) (.inr k01) (.inr k60)
      · exact cycle5 H.hx H.s0 w0 e32 e21 e10 e06 e63 (.inr k12) (.inr k01) (.inr k60) (.inr h)

/-! ### The theorem -/

/-- The theorem for one solid. -/
theorem Walls4.finish (W : Walls4 x U V a b c p q m l k r) (R : Room a b c p q m l r) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨s, H⟩ := W.bip
  have T0 : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have TT := real_inner_self_pos.2 T0
  obtain ⟨t, ht⟩ := exists_foot H.hx
  obtain ⟨tb, F⟩ := W.early.foot H hL ht
  -- the view along the edge
  have h12 : 0 < ⟪x 1 - x 2, x 1 - x 5⟫ := by
    have e : x 1 - x 2 = view x t + (1 - t) • (x 1 - x 5) := by rw [view]; module
    rw [e, inner_add_left, ht, zero_add, real_inner_smul_left]
    exact mul_pos (by linarith [W.hbc, W.hc]) TT
  have h' := not_or.1 fun h => hL (unimodal H W.v3n (W.v4n H) h12 h)
  have z0 := not_le.1 h'.2
  have low : 0 ≤ ⟪x 6 - x 0, x 1 - x 5⟫ := by rw [← neg_sub, inner_neg_left]; linarith [not_lt.1 h'.1]
  have hP : x 6 - x 1 = p • (x 0 - x 1) - q • view x t + (m - q * (1 - t)) • (x 1 - x 5) := by rw [W.hm, view]; module
  have e6 : x 6 - x 1 - (x 0 - x 1) = x 6 - x 0 := by abel
  -- so `016` is visible in the view perpendicular to the edge
  have n0 : 0 < m - q * (1 - t) := by
    have hP' := congrArg (fun y => ⟪y, x 1 - x 5⟫) hP
    simp only [inner_add_left, inner_sub_left (_ • _), real_inner_smul_left, ht] at hP'
    have l' := low
    rw [← e6, inner_sub_left (x 6 - x 1)] at l'
    refine pos_of_mul_pos_left (b := ⟪x 1 - x 5, x 1 - x 5⟫) ?_ TT.le
    linarith [mul_neg_of_pos_of_neg (sub_pos.2 W.one_lt_p) z0]
  have v0t : 0 < ⟪V 0, view x t⟫ := by
    have := mul_pos n0 (off' W.b0 1 5)
    rw [← W.v0_view] at this
    exact pos_of_mul_pos_right this W.q_pos.le
  obtain ⟨at', angle⟩ := F v0t
  have d0 : view x t ≠ 0 := by
    intro e; rw [e, inner_zero_right] at v0t; exact lt_irrefl _ v0t
  have ind : ∀ α β : ℝ, x 0 - x 1 ≠ α • (x 1 - x 5) + β • view x t := fun α β e => by
    have h := congrArg (fun y => ⟪U 1, y⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_view, on W.a1 1 5, on W.a1 2 5] at h
    linarith [off W.a1 0 1]
  obtain ⟨r1, r4⟩ := W.row_c H hL
  have vc : view x c = view x t + (c - t) • (x 1 - x 5) := by simp only [view]; module
  have eC : x 5 - x 0 = -(x 1 - x 5) - (x 0 - x 1) := by abel
  have es : side x r = (x 0 - x 1) - r • (x 1 - x 5) := by rw [side]; module
  refine no_room_vectors (T := x 1 - x 5) (C := x 0 - x 1) (P := x 6 - x 1) (d := view x t) (τ := c - t) (n := m - q * (1 - t)) (r := r) T0 d0 ht ind hP W.p_pos W.q_pos W.l0 (W.l_le_q H) (by linarith [W.hbc]) W.r0 z0
    ?_ (by rw [e6, real_inner_comm]; exact low) ?_ ?_ (by rw [← eC, ← es]; exact (W.early.row_side H (W.v4n H) W.r0 W.cell hL).1) fun z z0 z1 h1 h2 => R t z at' tb z0 z1 h1 h2
  · have e : x 6 - x 1 = (x 6 - x 5) - (x 1 - x 5) := by abel
    rw [e, inner_sub_right, ht, sub_zero]; exact angle
  · rw [← vc, ← neg_sub, inner_neg_right]; linarith
  · have e : (x 6 - x 1 - (x 0 - x 1)) + l • view x c = -(k • (x 4 - x 6)) := by
      have e : x 6 - x 1 - (x 0 - x 1) = -(x 0 - x 6) := by abel
      rw [e, W.hl]; abel
    rw [← vc, e, inner_neg_right, real_inner_smul_right]
    linarith [mul_nonneg W.k_nonneg r4]

/-- The theorem for all linear images. -/
theorem Walls4.isLocallyRupert (W : Walls4 x U V a b c p q m l k r) (R : Room a b c p q m l r) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) :=
  (W.map A).finish R

theorem _root_.MinimalityExtra.bipyramidWithFourWallsLocally : BipyramidWithFourWallsLocally := by
  intro x U V a b c p q m l k r a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 w hab hbc hc u3a v3b v0b u4c o h4 h3 hm l0 hl v e r0 cell R A
  exact Walls4.isLocallyRupert ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hab, hbc, hc, u3a, v3b, v0b, u4c, h4, h3, hm, l0, hl, r0, cell⟩ R A

/-- The hypotheses of `BipyramidWithThreeWallsLocally` are stronger. -/
theorem walls4_of_walls3 (W : ThreeWalls.Walls3 x U V a b c p q l) : ∃ m k, Walls4 x U V a b c p q m l k 0 := by
  obtain ⟨s, H⟩ := W.bip
  obtain ⟨m, hm⟩ := W.position H
  obtain ⟨β, -, hβ⟩ := W.line H
  have O := early_of_walls (W.old H)
  exact ⟨m, -β, { W with
    v0b := O.v0b
    h3 := O.h3
    hm := hm
    l0 := W.l_pos
    hl := by rw [neg_smul, ← hβ]; abel
    r0 := le_rfl
    cell := .inl (by rw [side, zero_smul, add_zero]; exact ⟨W.u2, W.v2, W.u3, W.h0⟩) }⟩

/-- `BipyramidWithThreeWallsLocally` for one solid, from the theorem of this file. -/
theorem three_walls (W : ThreeWalls.Walls3 x U V a b c p q l) (h : p * (q - l * p) < 4 * l * (q * (c - b)) ^ 2) : IsLocallyRupert (univ.image x) := by
  obtain ⟨m, k, W'⟩ := walls4_of_walls3 W
  exact W'.finish (room_of_le W.hbc W'.l0 le_rfl (by linarith))

/-! ### Examples -/

/-- A bipyramid with four walls. The faces `235` and `236` are visible in the view along the side `01`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 1, -5], !₂[1, 0, 0], !₂[-5, 1, -1], !₂[-4, 1, -4], !₂[-2, -2, -5], !₂[-2, -3, -4], !₂[-2, 4, -5]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[19, -15, -3], !₂[-1, -3, 3], !₂[-6, -3, -2], !₂[-2, -1, -1], !₂[1, -1, -1]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[5, 5, 1], !₂[1, 27, 21], !₂[-9, 5, -3], !₂[-1, 0, -2], !₂[0, 0, -1]]

theorem ex_walls : Walls4 ex exU exV (1 / 13) (3 / 11) (3 / 4) (4 / 3) (17 / 21) (13 / 21) (4 / 7) (1 / 3) 0 := by
  refine ⟨outer_of (19) ?_, outer_of (-1) ?_, outer_of (29) ?_, outer_of (11) ?_, outer_of (5) ?_, outer_of (5) ?_, outer_of (1) ?_, outer_of (53) ?_, outer_of (12) ?_, outer_of (5) ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, .inr ⟨?_, ?_, ?_⟩⟩
  iterate 10 (intro j; fin_cases j <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num)
  iterate 6 (simp [ex, exU, exV, view, det3, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  iterate 2 (ext i; fin_cases i <;> simp [ex, view] <;> norm_num)
  all_goals simp [ex, exU, exV, side, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The example is locally Rupert for every choice of the lengths and angles. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) :=
  ex_walls.isLocallyRupert (room_of_le ex_walls.hbc ex_walls.l0 ex_walls.r0 (by norm_num)) A

/-- The face `016` is hidden at the first wall, so `ThreeWalls.Walls3` is false for these names of the vertices. -/
theorem ex_hidden : ⟪exV 0, view ex (1 / 13)⟫ < 0 := by
  simp [ex, exV, view, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- A bipyramid with four walls. In the view along the side `01`, `235` is hidden and `236` is visible. So a positive number `r` is needed. -/
noncomputable def ex2 : Fin 7 → ℝ³ :=
  ![!₂[2, 3, -6], !₂[0, 0, 0], !₂[-7, 1, -3], !₂[-6, 2, -7], !₂[-1, -2, -8], !₂[-1, -3, -7], !₂[-2, 7, -7]]

/-- The outer normals of `ex2` at the apex `5`. -/
noncomputable def ex2U : Fin 5 → ℝ³ := ![!₂[39, -20, 3], !₂[-8, -23, 11], !₂[-2, -2, -1], !₂[-1, -1, -1], !₂[7, -3, -3]]

/-- The outer normals of `ex2` at the apex `6`. -/
noncomputable def ex2V : Fin 5 → ℝ³ := ![!₂[21, 26, 20], !₂[-14, 43, 47], !₂[-20, 16, -1], !₂[-5, 4, -41], !₂[13, 5, -32]]

theorem ex2_walls : Walls4 ex2 ex2U ex2V (2 / 11) (59 / 140) (93 / 98) (222 / 151) (239 / 302) (181 / 302) (49 / 94) (71 / 188) (1 / 2) := by
  refine ⟨outer_of (0) ?_, outer_of (0) ?_, outer_of (15) ?_, outer_of (11) ?_, outer_of (23) ?_, outer_of (0) ?_, outer_of (0) ?_, outer_of (159) ?_, outer_of (325) ?_, outer_of (233) ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, .inr ⟨?_, ?_, ?_⟩⟩
  iterate 10 (intro j; fin_cases j <;> simp [ex2, ex2U, ex2V, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num)
  iterate 6 (simp [ex2, ex2U, ex2V, view, det3, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  iterate 2 (ext i; fin_cases i <;> simp [ex2, view] <;> norm_num)
  all_goals simp [ex2, ex2U, ex2V, side, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The second example is locally Rupert for every choice of the lengths and angles. -/
theorem ex2_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex2 i)) :=
  ex2_walls.isLocallyRupert (room_of_le ex2_walls.hbc ex2_walls.l0 ex2_walls.r0 (by norm_num)) A

/-- The face `016` is hidden at the first wall, so `ThreeWalls.Walls3` is false for these names of the vertices. -/
theorem ex2_hidden : ⟪ex2V 0, view ex2 (2 / 11)⟫ < 0 := by
  simp [ex2, ex2V, view, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- A bipyramid with four walls. The faces `235` and `236` are hidden in the view along the side `01`. -/
noncomputable def ex3 : Fin 7 → ℝ³ :=
  ![!₂[59, 2, -24], !₂[38, 11, 56], !₂[-35, 23, 47], !₂[-46, 14, -20], !₂[-7, -47, -13], !₂[-11, -53, -3], !₂[1, 50, -43]]

/-- The outer normals of `ex3` at the apex `5`. -/
noncomputable def ex3U : Fin 5 → ℝ³ := ![!₂[4589, -5159, 1785], !₂[-642, -1933, 2630], !₂[-2321, -1079, 526], !₂[-284, -209, -239], !₂[53, -77, -25]]

/-- The outer normals of `ex3` at the apex `6`. -/
noncomputable def ex3V : Fin 5 → ℝ³ := ![!₂[4011, 5039, 486], !₂[93, 766, 267], !₂[-97, 126, -1], !₂[-1151, -1226, -4271], !₂[403, -1892, -6010]]

theorem ex3_walls : Walls4 ex3 ex3U ex3V (21018 / 41393) (139551 / 193426) (64852 / 65133) (312003 / 206485) (547709 / 412970) (236709 / 412970) (65133 / 77582) (15074 / 38791) 0 := by
  refine ⟨outer_of (217593) ?_, outer_of (101621) ?_, outer_of (81140) ?_, outer_of (14918) ?_, outer_of (3573) ?_, outer_of (235063) ?_, outer_of (26912) ?_, outer_of (6246) ?_, outer_of (121202) ?_, outer_of (164233) ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, .inl ⟨?_, ?_, ?_, ?_⟩⟩
  iterate 10 (intro j; fin_cases j <;> simp [ex3, ex3U, ex3V, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num)
  iterate 6 (simp [ex3, ex3U, ex3V, view, det3, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  iterate 2 (ext i; fin_cases i <;> simp [ex3, view] <;> norm_num)
  all_goals simp [ex3, ex3U, ex3V, side, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The third example is locally Rupert for every choice of the lengths and angles. -/
theorem ex3_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex3 i)) :=
  ex3_walls.isLocallyRupert (room_of_le ex3_walls.hbc ex3_walls.l0 ex3_walls.r0 (by norm_num)) A

/-- The face `016` is hidden at the first wall, so `ThreeWalls.Walls3` is false for these names of the vertices. -/
theorem ex3_hidden : ⟪ex3V 0, view ex3 (21018 / 41393)⟫ < 0 := by
  simp [ex3, ex3V, view, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end MinimalityExtra.FourWalls
