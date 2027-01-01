module

public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.PlaneThroughTwoEdges
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A level side in the plane of a face

Proofs of `LevelSideInAFacePlaneLocally` (any solid) and `BipyramidSeenAlongAFaceLocally`. `direction` gives the tilt.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LevelSideInAFacePlane

open Minimality.TricappedViews (on off off' gram)
open Minimality.SideWall (Turn Edge Low same_sign cycle5)
open PlaneThroughTwoEdges (tilt outer_of)

/-- The direction of the tilt: `-m`, and a little of `T`. -/
theorem direction {m T Q : ℝ³} (T0 : T ≠ 0) (mT : ⟪m, T⟫ = 0) (mQ : ⟪m, Q⟫ < 0) : ∃ η : ℝ, 0 < ⟪T, -m + η • T⟫ ∧ 0 < ⟪Q, -m + η • T⟫ ∧ ⟪m, -m + η • T⟫ < 0 := by
  have c : Continuous fun η : ℝ => ⟪Q, -m + η • T⟫ := by fun_prop
  have h0 : 0 < ⟪Q, -m + (0 : ℝ) • T⟫ := by rw [zero_smul, add_zero, inner_neg_right, real_inner_comm]; linarith
  obtain ⟨η, h, h'⟩ := (((c.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h0)).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have m0 : m ≠ 0 := by rintro rfl; simp at mQ
  refine ⟨η, ?_, h, ?_⟩
  · rw [inner_add_right, inner_neg_right, real_inner_comm, mT, real_inner_smul_right, neg_zero, zero_add]
    exact mul_pos h' (real_inner_self_pos.2 T0)
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, mT, mul_zero, add_zero]
    exact neg_neg_of_pos (real_inner_self_pos.2 m0)

theorem _root_.MinimalityExtra.levelSideInAFacePlaneLocally : LevelSideInAFacePlaneLocally := by
  intro n x r u m σ hr area h uT mT mQ h1 h4
  have T0 : x (r 3) - x (r 2) ≠ 0 := by
    intro e
    have := h 2 (r 0) (hr.ne (by decide)) (hr.ne (by decide))
    change 0 < σ * det3 (x (r 3) - x (r 2)) (x (r 0) - x (r 2)) u ∨ _ ∧ _ ∧ 0 < σ * det3 (x (r 3) - x (r 2)) (x (r 0) - x (r 2)) (-m) at this
    rw [e] at this
    simp [det3] at this
  obtain ⟨η, v1, v2, -⟩ := direction (Q := x (r 4) - x (r 3)) T0 mT (by rw [inner_sub_right] at mT mQ ⊢; linarith)
  set v := -m + η • (x (r 3) - x (r 2)) with hv
  have ic : ∀ a b c : ℝ³, ⟪cross a b, c⟫ = det3 a b c := fun a b c => by simp [cross, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring
  obtain ⟨w, hw⟩ := tilt (Sum.elim (fun i : Fin 5 × Fin n => σ • cross (x (r (i.1 + 1)) - x (r i.1)) (x i.2 - x (r i.1)))
    (fun i : Fin 4 => x (r (i.succ)) - x (r i.castSucc))) u v
  have ho : HasOutline x w r := by
    refine EdgeRow.outline_of_sign (σ := σ) ?_ fun i j j1 j2 => ?_
    · rintro rfl
      have := (hw (.inr 1)).2.1 (.inl ?_)
      · simp at this
      · change 0 < ⟪x (r 2) - x (r 1), u⟫
        rw [real_inner_comm, inner_sub_right]; linarith
    · have := (hw (.inl (i, j))).2.1 ?_
      · change 0 < ⟪σ • cross (x (r (i + 1)) - x (r i)) (x j - x (r i)), w⟫ at this
        rwa [real_inner_smul_left, ic] at this
      · change 0 < ⟪σ • cross (x (r (i + 1)) - x (r i)) (x j - x (r i)), u⟫ ∨ ⟪σ • cross (x (r (i + 1)) - x (r i)) (x j - x (r i)), u⟫ = 0 ∧
          0 < ⟪σ • cross (x (r (i + 1)) - x (r i)) (x j - x (r i)), v⟫
        simp only [real_inner_smul_left, ic]
        refine (h i j j1 j2).imp id fun ⟨i2, a, b⟩ => ⟨by rw [show det3 _ _ _ = 0 from a, mul_zero], lt_of_lt_of_eq b ?_⟩
        subst i2
        change σ * det3 (x (r 3) - x (r 2)) (x j - x (r 2)) (-m) = σ * det3 (x (r 3) - x (r 2)) (x j - x (r 2)) v
        rw [hv]
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k12 : ⟪x (r 1), w⟫ < ⟪x (r 2), w⟫ := by
    have : 0 < ⟪x (r 2) - x (r 1), w⟫ := (hw (.inr 1)).2.1 (.inl (by
      change 0 < ⟪x (r 2) - x (r 1), u⟫
      rw [real_inner_comm, inner_sub_right]; linarith))
    rwa [inner_sub_left, sub_pos] at this
  have k23 : ⟪x (r 2), w⟫ < ⟪x (r 3), w⟫ := by
    have : 0 < ⟪x (r 3) - x (r 2), w⟫ := (hw (.inr 2)).2.1 (.inr ⟨by rw [real_inner_comm]; exact uT, v1⟩)
    rwa [inner_sub_left, sub_pos] at this
  have k34 : ⟪x (r 3), w⟫ < ⟪x (r 4), w⟫ := by
    have : 0 < ⟪x (r 4) - x (r 3), w⟫ := (hw (.inr 3)).2.1 (by
      change 0 < ⟪x (r 4) - x (r 3), u⟫ ∨ ⟪x (r 4) - x (r 3), u⟫ = 0 ∧ 0 < ⟪x (r 4) - x (r 3), v⟫
      rw [real_inner_comm, inner_sub_right]
      exact h4.lt_or_eq.imp sub_pos.2 fun e => ⟨by rw [e, sub_self], v2⟩)
    rwa [inner_sub_left, sub_pos] at this
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) hr ho 4 fun i i1 i2 => ?_
  fin_cases i
  exacts [absurd rfl i2, .inr k12, .inr k23, .inr k34, absurd rfl i1]

theorem _root_.MinimalityExtra.bipyramidSeenAlongAFaceLocally : BipyramidSeenAlongAFaceLocally := by
  intro x d n015 n125 n235 n345 n016 n236 n346 n046 a0 a1 a2 a3 b0 b2 b3 b4 z235 zT v015 v345 v346 v046 v016 v125 v236 h15 h56
  have hx : Function.Injective x := by
    have key : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 1, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), i ∈ t ∧ j ∉ t := by
      decide
    have h : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 1, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m := by
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      exact ⟨⟨_, a0⟩, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, b0⟩, ⟨_, b2⟩, ⟨_, b3⟩, _, b4⟩
    intro i j e
    by_contra hij
    obtain ⟨t, ht, hi, hj⟩ := key i j hij
    obtain ⟨m, hm⟩ := h t ht
    have := (hm i hi j).2 hj
    rw [e] at this
    exact lt_irrefl _ this
  -- the orientation
  set s := -Minimality.det3 (x 5 - x 1) (x 0 - x 1) (x 6 - x 1) with hs
  have s0 : s ≠ 0 := by
    refine neg_ne_zero.2 fun h0 => ?_
    have g := gram n015 n016 n125 (x 5 - x 1) (x 0 - x 1) (x 6 - x 1)
    rw [h0, on a0 5 1, on a0 0 1, on b0 0 1] at g
    linarith [mul_neg_of_neg_of_pos (off a0 6 1) (mul_pos_of_neg_of_neg (off b0 5 1) (off a1 0 1))]
  have o150 : Turn x s 1 5 0 := fun d hd =>
    same_sign (on a0 5 1) (on a0 0 1) (off a0 6 1) (off a0 d 1 (by revert d; decide)) (mul_self_pos.2 s0)
  have o512 := o150.next 2 a1
  have o523 := o512.rot.rot.next 3 a2
  have o534 := o523.rot.rot.next 4 a3
  have o436 := o534.rot.next 6 b3
  have o106 := o150.rot.rot.next 6 b0
  have o604 := o106.rot.next 4 b4
  -- the tilt
  obtain ⟨η, v1, v2, v3⟩ := direction (m := n235) (T := x 3 - x 5) (Q := x 6 - x 3) (sub_ne_zero.2 (hx.ne (by decide))) (on a2 3 5) (off a2 6 3)
  set v := -n235 + η • (x 3 - x 5)
  obtain ⟨w, hw⟩ := tilt ![n015, n125, n235, n345, n016, n236, n346, n046, x 5 - x 1, x 3 - x 5, x 6 - x 3, x 0 - x 6] d v
  have w015 : 0 < ⟪n015, w⟫ := (hw 0).2.1 (.inl v015)
  have w125 : ⟪n125, w⟫ < 0 := (hw 1).2.2 (.inl v125)
  have w235 : ⟪n235, w⟫ < 0 := (hw 2).2.2 (.inr ⟨z235, v3⟩)
  have w345 : 0 < ⟪n345, w⟫ := (hw 3).2.1 (.inl v345)
  have w016 : ⟪n016, w⟫ < 0 := (hw 4).2.2 (.inl v016)
  have w236 : ⟪n236, w⟫ < 0 := (hw 5).2.2 (.inl v236)
  have w346 : 0 < ⟪n346, w⟫ := (hw 6).2.1 (.inl v346)
  have w046 : 0 < ⟪n046, w⟫ := (hw 7).2.1 (.inl v046)
  rw [inner_sub_left] at zT
  have k15 : 0 < ⟪x 5 - x 1, w⟫ := (hw 8).2.1 (.inl (by change 0 < ⟪x 5 - x 1, d⟫; rw [inner_sub_left]; linarith))
  have k53 : 0 < ⟪x 3 - x 5, w⟫ := (hw 9).2.1 (.inr ⟨by change ⟪x 3 - x 5, d⟫ = 0; rw [inner_sub_left]; linarith, v1⟩)
  have k36 : 0 < ⟪x 6 - x 3, w⟫ := (hw 10).2.1 (by
    change 0 < ⟪x 6 - x 3, d⟫ ∨ ⟪x 6 - x 3, d⟫ = 0 ∧ 0 < ⟪x 6 - x 3, v⟫
    rw [inner_sub_left]
    exact h56.lt_or_eq.imp (fun h => by linarith) fun h => ⟨by linarith, v2⟩)
  have k06 : ⟪x 0 - x 6, w⟫ ≠ 0 := (hw 11).1 (sub_ne_zero.2 (hx.ne (by decide)))
  rw [inner_sub_left] at k15 k53 k36 k06
  have w0 : w ≠ 0 := by rintro rfl; simp at w015
  have e01 := o150.rot.rot.edge hx 6 a0 b0 w015 w016
  have e15 := o150.edge hx 2 a0 a1 w015 w125
  have e53 := o534.edge hx 2 a3 a2 w345 w235
  have e36 := o436.rot.edge hx 2 b3 b2 w346 w236
  have e60 := o604.edge hx 1 b4 b0 w046 w016
  rcases lt_or_gt_of_ne k06 with k | k
  · exact cycle5 hx s0 w0 e60 e01 e15 e53 e36 (.inl (by linarith)) (.inr (by linarith)) (.inr (by linarith)) (.inr (by linarith))
  · exact cycle5 hx s0 w0 e01 e15 e53 e36 e60 (.inr (by linarith)) (.inr (by linarith)) (.inr (by linarith)) (.inr (by linarith))

/-! ### An example -/

/-- A bipyramid that satisfies the hypotheses. The angle is 90 degrees. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[-5, 3, 5], !₂[-3, -4, 5], !₂[0, -4, 2], !₂[0, 0, 0], !₂[-1, 2, 1], !₂[0, 0, 3], !₂[-5, 0, 1]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine bipyramidSeenAlongAFaceLocally ex !₂[0, 1, 0] !₂[14, 4, 29] !₂[4, -1, 4] !₂[1, 0, 0] !₂[2, 1, 0] !₂[-14, -4, 3] !₂[-2, -5, -10] !₂[-1, 2, -5] !₂[-2, 4, -3]
    (outer_of 87 ?_) (outer_of 12 ?_) (outer_of 0 ?_) (outer_of 0 ?_) (outer_of 73 ?_) (outer_of 0 ?_) (outer_of 0 ?_) (outer_of 7 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 8 face
  all_goals simp [ex, PiLp.inner_apply, Fin.sum_univ_three]

end MinimalityExtra.LevelSideInAFacePlane
