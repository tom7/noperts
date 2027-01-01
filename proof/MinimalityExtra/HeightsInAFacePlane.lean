module

public import MinimalityExtra.FourWalls
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# Heights in the views in the plane of a face

Proof of `HeightsInTheViewAlongAnApexEdge` and `HeightsInTheViewsInAFacePlane`. The views are `TwoWalls.view x r`, as in `TwoWalls.lean`. In the statement, the view `w s` is `view x (1 - s)`, see `view_eq`.

- `row`: Next to a view after the wall of `346` there is the outline `1 5 4 6`, so `1` is at least as high as `5` and `6`. This does not need the position of `3`.
- `row_level`: The comparison of `1` and `5` if `345` is not hidden.
- `position`, `one_lt`: `6` is farther than `0` from the plane of the face `125`.
- `visible`: The face `016` is visible in the view perpendicular to the edge `15`.
- `nonneg_6`: The product of the edges `15` and `16`.
- `hidden_of_order`: A condition about distances instead of the last sign of the hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.HeightsInAFacePlane

open Minimality.TricappedViews (on off off')
open Minimality (det3_expand)
open PlaneThroughTwoEdges (Bip left outer_of)
open TwoWalls (view inner_view near rows outline_a outline_b edge_54 orient coordinates neg_side neg_side')
open EdgeViewOfABipyramid (adjoint_inner)
open AnglesOfABipyramid (bip_of)
open FourWalls (Early unimodal along exists_foot)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {a b p q m r t : ℝ}

/-! ### The quadrilateral `1 5 4 6` -/

/-- If `346` is seen from the side, `345` is hidden and `045` is visible, then `046` is visible. -/
theorem v4_pos (H : Bip x s 5 6 U V) {u : ℝ³} (u3 : ⟪U 3, u⟫ < 0) (u4 : 0 < ⟪U 4, u⟫) (v3 : ⟪V 3, u⟫ = 0) : 0 < ⟪V 4, u⟫ := by
  by_contra! h
  obtain ⟨w, T⟩ := H.tilt u (x 3 - x 0)
  have e1 := edge_54 H (T.Ap 4 (.inl u4)) (T.An 3 (.inl u3))
  have e2 := H.edge_q.2.2.2 (T.Bp 3 (.inr ⟨v3, off' H.b3 3 0⟩)) (T.Bn 4 (h.lt_or_eq.imp id fun e => ⟨e, off H.b4 3 0⟩))
  have k1 := left H.hx (by decide) e1 6 (by decide) (by decide)
  have k2 := left H.hx (by decide) e2 5 (by decide) (by decide)
  have e : Minimality.det3 (x 4 - x 6) (x 5 - x 6) w = -Minimality.det3 (x 4 - x 5) (x 6 - x 5) w := by simp only [det3_expand, PiLp.sub_apply]; ring
  rw [e] at k2
  linarith

/-- `1` is at least as high as `5` and `6`. -/
theorem row (H : Bip x s 5 6 U V) (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0) (hL : ¬ IsLocallyRupert (univ.image x)) (r1 : r < 1)
    (v3n : ⟪V 3, x 1 - x 5⟫ < 0) (v3 : ⟪V 3, view x r⟫ ≤ 0) (u3 : ⟪U 3, view x r⟫ < 0) (u4 : 0 < ⟪U 4, view x r⟫) (v0 : 0 < ⟪V 0, view x r⟫) (v4 : 0 < ⟪V 4, view x r⟫) :
    0 ≤ ⟪view x r, x 1 - x 5⟫ ∧ 0 ≤ ⟪view x r, x 1 - x 6⟫ := by
  have u0 : 0 < ⟪U 0, view x r⟫ := by rw [inner_view, on H.a0 1 5]; linarith [off H.a0 2 5]
  have u1 : ⟪U 1, view x r⟫ = 0 := by rw [inner_view, on H.a1 1 5, on H.a1 2 5]; ring
  have v1 : ⟪V 1, view x r⟫ < 0 := by
    have e : ⟪V 1, x 2 - x 5⟫ = ⟪V 1, x 1 - x 5⟫ := by
      have := on H.b1 1 2
      rw [inner_sub_right] at this ⊢; rw [inner_sub_right]; linarith
    rw [inner_view, e]
    linarith [mul_pos (sub_pos.2 r1) (off' H.b1 1 5)]
  -- the direction of the tilt
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M * ⟪V 3, x 1 - x 5⟫ + ⟪V 3, x 6 - x 5⟫ < 0 :=
    ⟨(1 + ⟪V 3, x 6 - x 5⟫) / -⟪V 3, x 1 - x 5⟫, by
      have : (1 + ⟪V 3, x 6 - x 5⟫) / -⟪V 3, x 1 - x 5⟫ * ⟪V 3, x 1 - x 5⟫ = -(1 + ⟪V 3, x 6 - x 5⟫) := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ v3n.ne]
      rw [this]; linarith⟩
  have c : view x r ∈ closure {w | HasOutline x w ![1, 5, 4, 6] ∧ 0 ≤ det3 (x 5 - x 1) (x 4 - x 1) w * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1)} := by
    refine near ![U 0, -U 1, -U 3, U 4, V 0, -V 1, -V 3, V 4] _ (M • (x 1 - x 5) + (x 6 - x 5)) ?_ fun w hw =>
      outline_a H h4 (hw 0) (neg_side' (hw 1)) (neg_side' (hw 2)) (hw 3) (hw 4) (neg_side' (hw 5)) (neg_side' (hw 6)) (hw 7)
    intro i
    fin_cases i
    exacts [.inl u0, neg_side (.inr ⟨u1, by rw [inner_add_right, real_inner_smul_right, on H.a1 1 5]; linarith [off H.a1 6 5]⟩), neg_side (.inl u3), .inl u4, .inl v0, neg_side (.inl v1),
      neg_side (v3.lt_or_eq.imp id fun e => ⟨e, by rw [inner_add_right, real_inner_smul_right]; exact hM⟩), .inl v4]
  have R := rows (r := ![1, 5, 4, 6]) hL (by decide) c
  exact ⟨R 0 (by decide) 1 (by decide) 1 5 rfl rfl, R 0 (by decide) 3 (by decide) 1 6 rfl rfl⟩

/-- `1` is at least as high as `5` at the wall of `346`. The position of `3` is not used. -/
theorem row_wall (H : Bip x s 5 6 U V) (h4 : det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0) (hL : ¬ IsLocallyRupert (univ.image x)) (b1 : b < 1)
    (v3n : ⟪V 3, x 1 - x 5⟫ < 0) (v3 : ⟪V 3, view x b⟫ = 0) (u3 : ⟪U 3, view x b⟫ < 0) (u4 : 0 < ⟪U 4, view x b⟫) (v0 : 0 < ⟪V 0, view x b⟫) : 0 ≤ ⟪view x b, x 1 - x 5⟫ :=
  (row H h4 hL b1 v3n v3.le u3 u4 v0 (v4_pos H u3 u4 v3)).1

/-! ### The view in which `345` is seen from the side -/

/-- If `345` is not hidden and `016` is visible, then `5` is at least as high as `1`. -/
theorem row_level (W : Early x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (u3 : 0 ≤ ⟪U 3, view x r⟫) (v0 : 0 < ⟪V 0, view x r⟫) : ⟪view x r, x 1 - x 5⟫ ≤ 0 := by
  obtain ⟨t, ht⟩ := exists_foot H.hx
  have TT : 0 ≤ ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_nonneg
  have ra : r ≤ a := by
    rw [W.u3] at u3
    by_contra! h; linarith [mul_neg_of_pos_of_neg (sub_pos.2 h) (off W.a3 1 5)]
  have at' : a ≤ t := by
    refine W.after H hL ht ?_
    rw [inner_view] at v0 ⊢
    linarith [mul_nonneg (sub_nonneg.2 ra) (off' W.b0 1 5).le]
  rw [along ht]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) TT

/-! ### The position of `6` -/

theorem position (H : Bip x s 5 6 U V) : ∃ p q m : ℝ, 0 < p ∧ 0 < q ∧ x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5) := by
  have o : det3 (x 0 - x 1) (x 2 - x 1) (x 1 - x 5) ≠ 0 := by
    intro e
    have h := H.s1p 0 (by decide)
    have e' : s * -Minimality.det3 (x 2 - x 1) (x 5 - x 1) (x 0 - x 1) = s * det3 (x 0 - x 1) (x 2 - x 1) (x 1 - x 5) := by
      simp only [det3_expand, det3, PiLp.sub_apply]; ring
    rw [e, mul_zero] at e'
    exact h.ne' e'
  obtain ⟨p, q, m, hy⟩ : ∃ p q m : ℝ, x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5) := ⟨_, _, _, coordinates o _⟩
  have h1 := congrArg (fun y => ⟪U 1, y⟫) hy
  have h0 := congrArg (fun y => ⟪U 0, y⟫) hy
  simp only [inner_add_right, real_inner_smul_right] at h1 h0
  rw [on H.a1 2 1, on H.a1 1 5] at h1
  rw [on H.a0 0 1, on H.a0 1 5] at h0
  exact ⟨p, q, m, pos_of_mul_neg_left (b := ⟪U 1, x 0 - x 1⟫) (by linarith [off H.a1 6 1]) (off H.a1 0 1).le,
    pos_of_mul_neg_left (b := ⟪U 0, x 2 - x 1⟫) (by linarith [off H.a0 6 1]) (off H.a0 2 1).le, hy⟩

/-- The product with the normal of `016`, in coordinates. -/
theorem v0_view (H : Bip x s 5 6 U V) (hm : x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)) (t : ℝ) : q * ⟪V 0, view x t⟫ = (m - q * (1 - t)) * ⟪V 0, x 1 - x 5⟫ := by
  have h := congrArg (fun y => ⟪V 0, y⟫) hm
  simp only [inner_add_right, real_inner_smul_right, on H.b0 6 1, on H.b0 0 1] at h
  have e : ⟪V 0, x 2 - x 1⟫ = ⟪V 0, x 2 - x 5⟫ - ⟪V 0, x 1 - x 5⟫ := by simp only [inner_sub_right]; ring
  rw [e] at h
  rw [inner_view]; linear_combination h

/-- `6` is farther from the plane of the face `125` than `0`, because `016` is visible at the wall of `346`. -/
theorem one_lt (H : Bip x s 5 6 U V) (p0 : 0 < p) (q0 : 0 < q) (hm : x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)) (v3n : ⟪V 3, x 1 - x 5⟫ < 0) (v3 : ⟪V 3, view x b⟫ = 0)
    (v0 : 0 < ⟪V 0, view x b⟫) : 1 < p := by
  have n0 : 0 < m - q * (1 - b) := by
    have := mul_pos q0 v0
    rw [v0_view H hm] at this
    exact pos_of_mul_pos_left this (off' H.b0 1 5).le
  have h := congrArg (fun y => ⟪V 3, y⟫) hm
  have k1 := off' H.b3 6 1
  have k2 := off H.b3 0 6
  have e1 : ⟪V 3, x 2 - x 1⟫ = ⟪V 3, x 2 - x 5⟫ - ⟪V 3, x 1 - x 5⟫ := by simp only [inner_sub_right]; ring
  have e2 : ⟪V 3, x 0 - x 6⟫ = ⟪V 3, x 0 - x 1⟫ - ⟪V 3, x 6 - x 1⟫ := by simp only [inner_sub_right]; ring
  rw [inner_view] at v3
  simp only [inner_add_right, real_inner_smul_right, e1] at h
  rw [e2] at k2
  have k3 : ⟪V 3, x 6 - x 1⟫ < p * ⟪V 3, x 0 - x 1⟫ := by linarith [mul_neg_of_pos_of_neg n0 v3n, congrArg (fun y => q * y) v3]
  have k4 : 0 < ⟪V 3, x 0 - x 1⟫ := pos_of_mul_pos_right (k1.trans k3) p0.le
  exact sub_pos.1 (pos_of_mul_pos_left (b := ⟪V 3, x 0 - x 1⟫) (by linarith) k4.le)

/-! ### The view along the edge, and the view perpendicular to it -/

/-- The heights of `0` in the view along the edge `15`. -/
theorem heights (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (v3n : ⟪V 3, x 1 - x 5⟫ < 0) (v4n : ⟪V 4, x 1 - x 5⟫ < 0) (h12 : 0 < ⟪x 2 - x 1, x 5 - x 1⟫) :
    0 < ⟪x 0 - x 1, x 5 - x 1⟫ ∧ 0 ≤ ⟪x 0 - x 6, x 5 - x 1⟫ := by
  have e : ∀ y : ℝ³, ⟪y, x 5 - x 1⟫ = -⟪y, x 1 - x 5⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have h12' : 0 < ⟪x 1 - x 2, x 1 - x 5⟫ := by rw [← neg_sub (x 2), ← neg_sub (x 5), inner_neg_neg]; exact h12
  have h' := not_or.1 fun h => hL (unimodal H v3n v4n h12' h)
  rw [e, e]
  exact ⟨by linarith [not_le.1 h'.2], by linarith [not_lt.1 h'.1]⟩

/-- The angle at `1` between `12` and `15`. -/
theorem acute (H : Bip x s 5 6 U V) (ht : ⟪view x t, x 1 - x 5⟫ = 0) (t1 : t < 1) : 0 < ⟪x 2 - x 1, x 5 - x 1⟫ := by
  have e : x 2 - x 1 = (1 - t) • (x 5 - x 1) - view x t := by rw [view]; module
  have e' : ⟪view x t, x 5 - x 1⟫ = 0 := by rw [← neg_sub, inner_neg_right, ht, neg_zero]
  rw [e, inner_sub_left, e', sub_zero, real_inner_smul_left]
  exact mul_pos (sub_pos.2 t1) (real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide))))

/-- The face `016` is visible in the view perpendicular to the edge. -/
theorem visible (W : Early x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (v4n : ⟪V 4, x 1 - x 5⟫ < 0) (ht : ⟪view x t, x 1 - x 5⟫ = 0) : 0 < ⟪V 0, view x t⟫ := by
  have TT := real_inner_self_pos.2 (sub_ne_zero.2 (H.hx.ne (by decide : (1 : Fin 7) ≠ 5)))
  obtain ⟨p, q, m, p0, q0, hm⟩ := position H
  have p1 := one_lt H p0 q0 hm W.v3n W.v3b W.v0b
  obtain ⟨z0, low⟩ := heights H hL W.v3n v4n (acute H ht ((W.before H hL ht).trans_lt W.hb))
  have hP : x 6 - x 1 = p • (x 0 - x 1) - q • view x t + (m - q * (1 - t)) • (x 1 - x 5) := by rw [hm, view]; module
  have e : ∀ y : ℝ³, ⟪y, x 5 - x 1⟫ = -⟪y, x 1 - x 5⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  have hP' := congrArg (fun y => ⟪y, x 1 - x 5⟫) hP
  simp only [inner_add_left, inner_sub_left (_ • _), real_inner_smul_left, ht] at hP'
  have e6 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  rw [e6, inner_sub_left (x 0 - x 1), e, e] at low
  rw [e] at z0
  have n0 : 0 < m - q * (1 - t) := by
    refine pos_of_mul_pos_left (b := ⟪x 1 - x 5, x 1 - x 5⟫) ?_ TT.le
    linarith [mul_pos (sub_pos.2 p1) z0]
  have := mul_pos n0 (off' H.b0 1 5)
  rw [← v0_view H hm] at this
  exact pos_of_mul_pos_right this q0.le

/-- A view a little after the wall of `346`, with the same signs. -/
theorem exists_after (W : Early x U V a b) (H : Bip x s 5 6 U V) : ∃ r, b < r ∧ r < 1 ∧ 0 < ⟪U 4, view x r⟫ ∧ 0 < ⟪V 4, view x r⟫ := by
  have c : ∀ n : ℝ³, Continuous fun r : ℝ => ⟪n, view x r⟫ := fun n => by simp only [inner_view]; fun_prop
  have h1 := ((c (U 4)).tendsto b).eventually (lt_mem_nhds W.u4b)
  have h2 := ((c (V 4)).tendsto b).eventually (lt_mem_nhds (W.v4 H))
  obtain ⟨r, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((h1.and h2).and (gt_mem_nhds W.hb)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi b))).exists
  exact ⟨r, k4, k3, k1, k2⟩

/-- The angle at `1` between `15` and `16` is at most 90 degrees. -/
theorem nonneg_6 (W : Early x U V a b) (H : Bip x s 5 6 U V) (hL : ¬ IsLocallyRupert (univ.image x)) (ht : ⟪view x t, x 1 - x 5⟫ = 0) (h6 : 0 ≤ ⟪view x t, x 6 - x 5⟫) : 0 ≤ ⟪x 6 - x 1, x 5 - x 1⟫ := by
  have tb := W.before H hL ht
  obtain ⟨r, br, r1, u4, v4⟩ := exists_after W H
  have h := (row H W.h4 hL r1 W.v3n (by rw [W.v3]; exact (mul_neg_of_pos_of_neg (sub_pos.2 br) W.v3n).le) (by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 (W.hab.trans br)) (off W.a3 1 5)) u4
    (by have := W.v0b; rw [inner_view] at this ⊢; linarith [mul_pos (sub_pos.2 br) (off' W.b0 1 5)]) v4).2
  have e : view x r = view x t - (r - t) • (x 5 - x 1) := by simp only [view]; module
  have e' : x 1 - x 6 = (x 1 - x 5) - (x 6 - x 5) := by abel
  have e2 : ⟪view x t, x 1 - x 6⟫ = -⟪view x t, x 6 - x 5⟫ := by rw [e', inner_sub_right, ht, zero_sub]
  have e3 : ⟪x 5 - x 1, x 1 - x 6⟫ = -⟪x 6 - x 1, x 5 - x 1⟫ := by rw [real_inner_comm, ← inner_neg_left, neg_sub]
  rw [e, inner_sub_left, real_inner_smul_left, e2, e3] at h
  exact nonneg_of_mul_nonneg_right (a := r - t) (by linarith) (by linarith)

/-! ### The theorems -/

theorem view_eq (x : Fin 7 → ℝ³) (s : ℝ) : s • (x 5 - x 1) - (x 2 - x 1) = view x (1 - s) := by rw [view]; module

/-- All inequalities for one solid. -/
theorem all (W : Early x U V a b) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ⟪view x b, x 5 - x 1⟫ ≤ 0 ∧ (∀ r, 0 ≤ ⟪U 3, view x r⟫ → 0 < ⟪V 0, view x r⟫ → 0 ≤ ⟪view x r, x 5 - x 1⟫) ∧
    (⟪V 4, x 1 - x 5⟫ < 0 → 0 < ⟪x 0 - x 1, x 5 - x 1⟫ ∧ 0 ≤ ⟪x 0 - x 6, x 5 - x 1⟫ ∧ 0 ≤ ⟪x 6 - x 1, x 5 - x 1⟫ ∧
      ∀ r, 0 ≤ ⟪U 3, view x r⟫ ∨ ⟪V 0, view x r⟫ ≤ 0 → 0 ≤ ⟪view x r, x 5 - x 1⟫ ∧ 0 ≤ ⟪view x r, x 6 - x 1⟫) := by
  obtain ⟨s, H⟩ := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  have e : ∀ y : ℝ³, ⟪y, x 5 - x 1⟫ = -⟪y, x 1 - x 5⟫ := fun y => by rw [← inner_neg_right, neg_sub]
  refine ⟨?_, fun r u3 v0 => ?_, fun v4n => ?_⟩
  · rw [e]
    linarith [row_wall H W.h4 hL W.hb W.v3n W.v3b (by rw [W.u3]; exact mul_neg_of_pos_of_neg (sub_pos.2 W.hab) (off W.a3 1 5)) W.u4b W.v0b]
  · rw [e]
    linarith [row_level W H hL u3 v0]
  · obtain ⟨t, ht⟩ := exists_foot H.hx
    obtain ⟨tb, F⟩ := W.foot H hL ht
    have v0t := visible W H hL v4n ht
    obtain ⟨at', h6⟩ := F v0t
    obtain ⟨z, zx⟩ := heights H hL W.v3n v4n (acute H ht (tb.trans_lt W.hb))
    have x0 := nonneg_6 W H hL ht h6
    refine ⟨z, zx, x0, fun r h => ?_⟩
    have rt : r ≤ t := by
      by_contra! k
      rcases h with h | h
      · rw [W.u3] at h; linarith [mul_neg_of_pos_of_neg (sub_pos.2 (at'.trans_lt k)) (off W.a3 1 5)]
      · rw [inner_view] at h v0t; linarith [mul_pos (sub_pos.2 k) (off' W.b0 1 5)]
    have er : view x r = view x t + (t - r) • (x 5 - x 1) := by simp only [view]; module
    have e1 : ⟪view x t, x 5 - x 1⟫ = 0 := by rw [e, ht, neg_zero]
    have e2 : ⟪view x t, x 6 - x 1⟫ = ⟪view x t, x 6 - x 5⟫ := by
      have : x 6 - x 1 = (x 6 - x 5) - (x 1 - x 5) := by abel
      rw [this, inner_sub_right, ht, sub_zero]
    rw [er, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, e1, e2, real_inner_comm (x 6 - x 1)]
    have := sub_nonneg.2 rt
    exact ⟨by linarith [mul_nonneg this (real_inner_self_nonneg (x := x 5 - x 1))], by linarith [mul_nonneg this x0]⟩

/-- `Early` does not change under a linear bijection. -/
theorem map (W : Early x U V a b) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Early (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) a b := by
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
          v3n := by rw [← map_sub, adjoint_inner]; exact W.v3n
          v3b := by rw [hv, adjoint_inner]; exact W.v3b
          v0b := by rw [hv, adjoint_inner]; exact W.v0b
          u4b := by rw [hv, adjoint_inner]; exact W.u4b
          h4 := by simp only [← map_sub, e]; exact mul_neg_of_pos_of_neg cc W.h4
          h3 := by simp only [← map_sub, e]; exact mul_pos cc W.h3 }

theorem _root_.MinimalityExtra.heightsInTheViewAlongAnApexEdge : HeightsInTheViewAlongAnApexEdge := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 v3n v4n A hL h12
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  obtain ⟨s, H⟩ := bip_of (x := fun i => A (x i)) (U := fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (V := fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i))
    (n a0) (n a1) (n a2) (n a3) (n a4) (n b0) (n b1) (n b2) (n b3) (n b4)
  have := heights H hL (by rw [← map_sub, adjoint_inner]; exact v3n) (by rw [← map_sub, adjoint_inner]; exact v4n) (by simpa only [map_sub] using h12)
  simpa only [map_sub] using this

/-- The hypotheses of the statement give two walls. -/
theorem early_of (a0 : IsOuterNormal x {0, 1, 5} (U 0)) (a1 : IsOuterNormal x {1, 2, 5} (U 1)) (a2 : IsOuterNormal x {2, 3, 5} (U 2)) (a3 : IsOuterNormal x {3, 4, 5} (U 3)) (a4 : IsOuterNormal x {0, 4, 5} (U 4))
    (b0 : IsOuterNormal x {0, 1, 6} (V 0)) (b1 : IsOuterNormal x {1, 2, 6} (V 1)) (b2 : IsOuterNormal x {2, 3, 6} (V 2)) (b3 : IsOuterNormal x {3, 4, 6} (V 3)) (b4 : IsOuterNormal x {0, 4, 6} (V 4))
    (h3 : 0 < det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 3 - x 1) (x 5 - x 1) (x 6 - x 1)) (h4 : det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) < 0)
    (r0 : 0 < r) (hv3 : ⟪V 3, view x (1 - r)⟫ = 0) (hu3 : ⟪U 3, view x (1 - r)⟫ < 0) (hu4 : 0 < ⟪U 4, view x (1 - r)⟫) (hv0 : 0 < ⟪V 0, view x (1 - r)⟫) (v3n : ⟪V 3, x 1 - x 5⟫ < 0) :
    ∃ a, Early x U V a (1 - r) := by
  have n := off a3 1 5
  have ha : ⟪U 3, view x (⟪U 3, x 2 - x 5⟫ / ⟪U 3, x 1 - x 5⟫)⟫ = 0 := by rw [inner_view, div_mul_cancel₀ _ n.ne, sub_self]
  have e : ∀ i, det3 (x i - x 1) (x 5 - x 1) (x 6 - x 1) = -det3 (x i - x 5) (x 1 - x 5) (x 6 - x 5) := fun i => by simp only [det3, PiLp.sub_apply]; ring
  rw [e, e, neg_mul_neg, mul_comm] at h3 h4
  refine ⟨_, ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, ?_, by linarith, ha, v3n, hv3, hv0, hu4, h4, h3⟩⟩
  rw [inner_view] at hu3
  rw [div_lt_iff_of_neg n]; linarith

theorem _root_.MinimalityExtra.heightsInTheViewsInAFacePlane : HeightsInTheViewsInAFacePlane := by
  intro x U V r a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h3 h4 w r0 hv3 hu3 hu4 hv0 v3n A hL
  have hw : ∀ s, w s = view x (1 - s) := view_eq x
  rw [hw] at hv3 hu3 hu4 hv0
  obtain ⟨a, W⟩ := early_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h3 h4 r0 hv3 hu3 hu4 hv0 v3n
  have hv : ∀ r, view (fun i => A (x i)) r = A (view x r) := fun r => by simp only [view, map_sub, map_smul]
  have K := all (map W A) hL
  simp only [hv, ← map_sub, adjoint_inner] at K
  obtain ⟨k1, k2, k3⟩ := K
  simp only [hw]
  refine ⟨k1, fun s => k2 (1 - s), fun h => ?_⟩
  obtain ⟨l1, l2, l3, l4⟩ := k3 h
  exact ⟨l1, l2, l3, fun s => l4 (1 - s)⟩

/-! ### The order of `3` and `4` -/

/-- The equations for the products of two normals with three basis vectors. The numbers `t` and `g` are the products of the first normal with the second and the third vector. -/
theorem neg_of_order {J c k i d f h g t h' g' t' r : ℝ} (J0 : 0 < J) (c0 : 0 < c) (k0 : 0 < k) (i0 : 0 < i) (d0 : 0 < d) (f0 : 0 < f) (hJi : i < J) (h0 : 0 < h) (h0' : 0 < h')
    (e1 : J * h + c * t + k * g = h) (e2 : i * h - d * t + f * g = h) (e1' : J * g' + c * t' + k * h' = h') (e2' : i * g' - d * t' + f * h' = h') (ht : t = r * g) (ht' : r * h' < t') : 0 < g := by
  by_contra! hg
  subst ht
  have S : 0 < c + d := add_pos c0 d0
  have ji := sub_pos.2 hJi
  have M : 0 < d * J + c * i := by positivity
  have N : 0 < d * k + c * f := by positivity
  -- the point between `3` and `4`
  have m1 : (d * J + c * i) * h + (d * k + c * f) * g = (c + d) * h := by linear_combination d * e1 + c * e2
  have m2 : (d * J + c * i) * g' + (d * k + c * f) * h' = (c + d) * h' := by linear_combination d * e1' + c * e2'
  -- the direction from `4` to `3`
  have n1 : (J - i) * h = ((c + d) * r + (k - f)) * -g := by linear_combination e1 - e2
  have n2 : (J - i) * -g' = (c + d) * t' + (k - f) * h' := by linear_combination e2' - e1'
  have K : 0 < (c + d) * r + (k - f) := pos_of_mul_pos_left (n1 ▸ mul_pos ji h0) (by linarith)
  have n2' : ((c + d) * r + (k - f)) * h' < (J - i) * -g' := by rw [n2]; linarith [mul_lt_mul_of_pos_left ht' S]
  have G : 0 < -g' := pos_of_mul_pos_right ((mul_pos K h0').trans n2') ji.le
  have g0 : 0 < -g := pos_of_mul_pos_right (n1 ▸ mul_pos ji h0) K.le
  -- two bounds for `g * g'`
  have q1 : h * h' < -g * -g' := by
    have := mul_lt_mul_of_pos_right n2' g0
    refine lt_of_mul_lt_mul_left (a := J - i) ?_ ji.le
    linarith [congrArg (· * h') n1]
  have q2 : -g * -g' < h * h' := by
    refine lt_of_mul_lt_mul_left (a := (d * J + c * i) * (d * k + c * f)) ?_ (mul_pos M N).le
    have a1 : (d * k + c * f) * -g < (d * J + c * i) * h := by linarith [mul_pos S h0]
    have a2 : (d * J + c * i) * -g' < (d * k + c * f) * h' := by linarith [mul_pos S h0']
    have := mul_lt_mul'' a1 a2 (mul_pos N g0).le (mul_pos M G).le
    linarith
  linarith

/-- If `3` has a larger distance than `4` from the plane of the face `125`, then `346` is hidden in the view along the edge `15`. -/
theorem hidden_of_order (H : Bip x s 5 6 U V) (h3 : 0 < det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 3 - x 1) (x 5 - x 1) (x 6 - x 1))
    (h4 : det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) * det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) < 0)
    (hv3 : ⟪V 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ = 0) (hu3 : ⟪U 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ < 0) (order : ⟪U 1, x 3 - x 4⟫ < 0) : ⟪V 3, x 1 - x 5⟫ < 0 := by
  have o0 : det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1) ≠ 0 := by intro e; rw [e, zero_mul] at h3; exact lt_irrefl _ h3
  have co : ∀ y : ℝ³, y = (det3 y (x 5 - x 1) (x 6 - x 1) / det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1)) • (x 2 - x 1) + (det3 (x 2 - x 1) y (x 6 - x 1) / det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1)) • (x 5 - x 1) +
      (det3 (x 2 - x 1) (x 5 - x 1) y / det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1)) • (x 6 - x 1) := coordinates o0
  obtain ⟨c, k, J, c0, hA⟩ : ∃ c k J : ℝ, 0 < c ∧ x 3 - x 1 = c • (x 2 - x 1) + k • (x 5 - x 1) + J • (x 6 - x 1) := ⟨_, _, _, by
    rw [← mul_div_mul_left _ _ o0]; exact div_pos h3 (mul_self_pos.2 o0), co _⟩
  obtain ⟨d, f, i, d0, hB⟩ : ∃ d f i : ℝ, 0 < d ∧ x 4 - x 1 = (-d) • (x 2 - x 1) + f • (x 5 - x 1) + i • (x 6 - x 1) := ⟨-(det3 (x 4 - x 1) (x 5 - x 1) (x 6 - x 1) / det3 (x 2 - x 1) (x 5 - x 1) (x 6 - x 1)), _, _, by
    rw [neg_pos, ← mul_div_mul_left _ _ o0]; exact div_neg_of_neg_of_pos h4 (mul_self_pos.2 o0), by rw [neg_neg]; exact co _⟩
  have eA : ∀ n : ℝ³, ⟪n, x 3 - x 1⟫ = c * ⟪n, x 2 - x 1⟫ + k * ⟪n, x 5 - x 1⟫ + J * ⟪n, x 6 - x 1⟫ := fun n => by rw [hA]; simp only [inner_add_right, real_inner_smul_right]
  have eB : ∀ n : ℝ³, ⟪n, x 4 - x 1⟫ = -d * ⟪n, x 2 - x 1⟫ + f * ⟪n, x 5 - x 1⟫ + i * ⟪n, x 6 - x 1⟫ := fun n => by rw [hB]; simp only [inner_add_right, real_inner_smul_right]
  have a1 := eA (U 1)
  have a2 := eB (U 1)
  have a3 := eA (V 1)
  have a4 := eB (V 1)
  rw [on H.a1 2 1, on H.a1 5 1] at a1 a2
  rw [on H.b1 2 1, on H.b1 6 1] at a3 a4
  have n6 := off H.a1 6 1
  have n5 := off H.b1 5 1
  have J0 : 0 < J := pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) (by linarith [off H.a1 3 1]) n6.le
  have i0 : 0 < i := pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) (by linarith [off H.a1 4 1]) n6.le
  have k0 : 0 < k := pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (by linarith [off H.b1 3 1]) n5.le
  have f0 : 0 < f := pos_of_mul_neg_left (b := ⟪V 1, x 5 - x 1⟫) (by linarith [off H.b1 4 1]) n5.le
  have ji : i < J := by
    have e : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by abel
    rw [e, inner_sub_right, a1, a2] at order
    exact sub_pos.1 (pos_of_mul_neg_left (b := ⟪U 1, x 6 - x 1⟫) (by linarith) n6.le)
  have same : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → ∀ j l, j ∈ t → l ∈ t → ⟪n, x j - x 1⟫ = ⟪n, x l - x 1⟫ := fun {t n} h j l hj hl => by
    have := on h j l hj hl
    simp only [inner_sub_right] at this ⊢; linarith
  have b1 := eA (V 3)
  have b2 := eB (V 3)
  have b3 := eA (U 3)
  have b4 := eB (U 3)
  rw [same H.b3 3 6 (by decide) (by decide)] at b1
  rw [same H.b3 4 6 (by decide) (by decide)] at b2
  rw [same H.a3 3 5 (by decide) (by decide)] at b3
  rw [same H.a3 4 5 (by decide) (by decide)] at b4
  rw [inner_sub_right, real_inner_smul_right] at hv3 hu3
  have := neg_of_order (r := r) (h := ⟪V 3, x 6 - x 1⟫) (t := ⟪V 3, x 2 - x 1⟫) (g := ⟪V 3, x 5 - x 1⟫) (h' := ⟪U 3, x 5 - x 1⟫) (g' := ⟪U 3, x 6 - x 1⟫) (t' := ⟪U 3, x 2 - x 1⟫) J0 c0 k0 i0 d0 f0 ji (off' H.b3 6 1) (off' H.a3 5 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← neg_sub, inner_neg_right]; linarith

/-! ### An example -/

/-- A bipyramid with all signs of the statements. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 1, 0], !₂[-1, 2, 0], !₂[-2, 1, -2], !₂[0, 0, -2], !₂[1, 1, -1], !₂[1, 2, -2], !₂[0, -2, 1]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[1, 2, 1], !₂[-1, 3, -1], !₂[0, 0, -1], !₂[2, -1, -1], !₂[1, 0, 0]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[1, 2, 7], !₂[-9, -1, 5], !₂[-3, -6, -4], !₂[5, -3, -2], !₂[3, -1, 0]]

theorem ex_early : Early ex exU exV (5 / 6) (6 / 7) := FourWalls.early_of_walls WallsInTheOtherOrder.ex_walls

theorem ex_v4 : ⟪exV 4, ex 1 - ex 5⟫ < 0 := by
  simp [ex, exV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The products of the edge `15` with `12`, `10` and `16`. -/
theorem ex_products : ⟪ex 2 - ex 1, ex 5 - ex 1⟫ = 2 ∧ ⟪ex 0 - ex 1, ex 5 - ex 1⟫ = 4 ∧ ⟪ex 6 - ex 1, ex 5 - ex 1⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- In the view in which `345` is seen from the side, `5` is lower than `1`. So the example is locally Rupert. -/
theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  by_contra hL
  have h := (all ex_early hL).2.1 (5 / 6) ex_early.u3a.ge (by simp [ex, exV, view, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  revert h
  simp [ex, view, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The image of `ex` under `(x, y, z) ↦ (x - 3 * y, y, z)`. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[-2, 1, 0], !₂[-7, 2, 0], !₂[-5, 1, -2], !₂[0, 0, -2], !₂[-2, 1, -1], !₂[-5, 2, -2], !₂[6, -2, 1]]

noncomputable def exU' : Fin 5 → ℝ³ := ![!₂[1, 5, 1], !₂[-1, 0, -1], !₂[0, 0, -1], !₂[2, 5, -1], !₂[1, 3, 0]]

noncomputable def exV' : Fin 5 → ℝ³ := ![!₂[1, 5, 7], !₂[-9, -28, 5], !₂[-3, -15, -4], !₂[5, 12, -2], !₂[3, 8, 0]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex', exU', exV', PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- In the view along the edge `15`, `0` is higher than `6`. So this image is locally Rupert. -/
theorem ex'_isLocallyRupert : IsLocallyRupert (univ.image ex') := by
  by_contra hL
  obtain ⟨s, H⟩ := bip_of (x := ex') (U := exU') (V := exV') (outer_of 3 (by face)) (outer_of 7 (by face)) (outer_of 2 (by face)) (outer_of 2 (by face)) (outer_of 1 (by face)) (outer_of 3 (by face)) (outer_of 7 (by face)) (outer_of 8 (by face))
    (outer_of 4 (by face)) (outer_of 2 (by face))
  have h := (heights H hL (by simp [ex', exV', PiLp.inner_apply, Fin.sum_univ_three]; norm_num) (by simp [ex', exV', PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
    (by simp [ex', PiLp.inner_apply, Fin.sum_univ_three]; norm_num)).2
  revert h
  simp [ex', PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end MinimalityExtra.HeightsInAFacePlane
