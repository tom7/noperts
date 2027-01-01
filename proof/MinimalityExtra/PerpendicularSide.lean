module

public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.CappedOctahedron.Statements2
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# A side of a bipyramid that is perpendicular to a plane

Proofs of `SideOfABipyramidIsPerpendicularToAPlane` and `PentagonNextToPerpSideHasTwoPeaks`.

- `Along`: The hypotheses about the view along the side `23`. `Along.map`: They do not change under a linear bijection. `Along.mirror`: They do not change if the pentagon is read in the other direction. This exchanges `2` and `3`, so it gives the opposite view.
- `Along.row`: In the view `x 2 - x 3`, `0` is at least as high as `5` and `6`.
- `one_top`: Numbers around a pentagon, where two neighbors were equal before a small change.
- `ring`: The pentagon as an outline, if `2` and `3` have the same height.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PerpendicularSide

open Minimality.TricappedViews (on off off')
open Minimality.SideWall (Edge Low cycle5)
open PlaneThroughTwoEdges (Bip left outer_of)
open TwoWalls (near rows outline4 neg_side neg_side')
open EdgeViewOfABipyramid (Quad Quad.edges turn turn_of_edge same adjoint_inner rename)
open AnglesOfABipyramid (bip_of)

variable {x : Fin 7 → ℝ³} {s : ℝ} {U V : Fin 5 → ℝ³} {u v w : ℝ³}

/-! ### The hypotheses -/

/-- A bipyramid with conditions on the view along the side `23`. -/
structure Along (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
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
  k0 : 0 < ⟪U 0, x 2 - x 3⟫
  l0 : 0 < ⟪V 0, x 2 - x 3⟫
  k4 : ⟪U 4, x 2 - x 3⟫ < 0
  l4 : ⟪V 4, x 2 - x 3⟫ < 0
  f : det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) ≤ 0

theorem Along.map (W : Along x U V) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    Along (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i)) := by
  have n : ∀ {t m}, IsOuterNormal x t m → IsOuterNormal (fun i => A (x i)) t (LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m) := fun h i hi j => by
    simpa only [adjoint_inner] using h i hi j
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p q r, det3 (A p) (A q) (A r) = c * det3 p q r := ⟨_, PairOfOutlines.det3_map (A : ℝ³ →ₗ[ℝ] ℝ³)⟩
  have f := mul_nonneg (mul_self_nonneg c) (neg_nonneg.2 W.f)
  constructor
  iterate 10 first | exact n W.a0 | exact n W.a1 | exact n W.a2 | exact n W.a3 | exact n W.a4 | exact n W.b0 | exact n W.b1 | exact n W.b2 | exact n W.b3 | exact n W.b4
  all_goals simp only [← map_sub, adjoint_inner, hc]
  exacts [W.k0, W.l0, W.k4, W.l4, by linarith]

theorem Along.bip (W : Along x U V) : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4

/-- The other direction of the pentagon. -/
def σ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 5, 6]

theorem Along.mirror (W : Along x U V) : Along (fun i => x (σ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] := by
  have n : ∀ m : ℝ³, ⟪m, x 3 - x 2⟫ = -⟪m, x 2 - x 3⟫ := fun m => by rw [← neg_sub, inner_neg_right]
  refine ⟨rename W.a4 σ (by decide), rename W.a3 σ (by decide), rename W.a2 σ (by decide), rename W.a1 σ (by decide), rename W.a0 σ (by decide),
    rename W.b4 σ (by decide), rename W.b3 σ (by decide), rename W.b2 σ (by decide), rename W.b1 σ (by decide), rename W.b0 σ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < ⟪U 4, x 3 - x 2⟫; rw [n]; linarith [W.k4]
  · change 0 < ⟪V 4, x 3 - x 2⟫; rw [n]; linarith [W.l4]
  · change ⟪U 0, x 3 - x 2⟫ < 0; rw [n]; linarith [W.k0]
  · change ⟪V 0, x 3 - x 2⟫ < 0; rw [n]; linarith [W.l0]
  · change det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) ≤ 0
    rw [mul_comm]; exact W.f

theorem image_mirror : (univ.image fun i => x (σ i)) = univ.image x := by
  have : univ.image σ = univ := by decide
  conv_rhs => rw [← this, image_image]
  rfl

/-! ### The view along the side -/

/-- `2` is on the side of the viewer of the plane of `0`, `5`, `6`, or in this plane. -/
theorem Along.side (W : Along x U V) (H : Bip x s 5 6 U V) : 0 ≤ s * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0) := by
  have t := turn_of_edge (c := 6) H.hx (H.edge_p0 W.k0 W.k4)
  have e1 : s * turn x 5 0 6 (x 2 - x 3) = s * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) - s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) := by
    simp only [turn, det3, PiLp.sub_apply]; ring
  have e2 : s * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0) = -(s * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)) := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e1] at t
  rw [e2]
  by_contra! h
  have h2 := neg_neg_iff_pos.1 h
  have h3 := mul_pos h2 (h2.trans (sub_pos.1 t))
  linarith [mul_nonneg (mul_self_nonneg s) (neg_nonneg.2 W.f)]

/-- In the view `x 2 - x 3`, `0` is at least as high as `5` and `6`. -/
theorem Along.row (W : Along x U V) (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 2 - x 3, x 0 - x 5⟫ ∧ 0 ≤ ⟪x 2 - x 3, x 0 - x 6⟫ := by
  obtain ⟨s, H⟩ := W.bip
  have c : x 2 - x 3 ∈ closure {w | HasOutline x w ![0, 6, 2, 5] ∧ 0 ≤ det3 (x 6 - x 0) (x 2 - x 0) w * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0)} := by
    refine near ![U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4] _ (x 1 - x 2) ?_ fun w hw => ?_
    · intro i
      fin_cases i
      exacts [.inl W.k0, .inl (off' W.a1 2 3), neg_side (.inr ⟨on W.a2 2 3, off W.a2 1 2⟩), neg_side (.inl W.k4), .inl W.l0, .inl (off' W.b1 2 3), neg_side (.inr ⟨on W.b2 2 3, off W.b2 1 2⟩), neg_side (.inl W.l4)]
    · have Q : Quad U V w := ⟨hw 0, hw 1, neg_side' (hw 2), neg_side' (hw 3), hw 4, hw 5, neg_side' (hw 6), neg_side' (hw 7)⟩
      obtain ⟨e1, e2, e3, e4⟩ := Q.edges H
      have w0 : w ≠ 0 := by rintro rfl; have := Q.u0; simp at this
      refine ⟨outline4 H.hx w0 (by decide) e2 e3 e4 e1, ?_⟩
      have t : 0 < s * det3 (x 6 - x 0) (x 2 - x 0) w := by
        refine lt_of_lt_of_eq (left H.hx (by decide) e2 2 (by decide) (by decide)) ?_
        simp only [det3, Minimality.det3_expand]
      have k : 0 ≤ (det3 (x 6 - x 0) (x 2 - x 0) w * det3 (x 2 - x 0) (x 6 - x 0) (x 5 - x 0)) * (s * s) := by linarith [mul_nonneg t.le (W.side H)]
      exact nonneg_of_mul_nonneg_left k (mul_self_pos.2 H.s0)
  have R := rows (r := ![0, 6, 2, 5]) hL (by decide) c
  exact ⟨R 0 (by decide) 3 (by decide) 0 5 rfl rfl, R 0 (by decide) 1 (by decide) 0 6 rfl rfl⟩

/-- The theorem for one solid. -/
theorem Along.perpendicular (W : Along x U V) (hL : ¬ IsLocallyRupert (univ.image x)) : ⟪x 2 - x 3, x 5 - x 0⟫ = 0 ∧ ⟪x 2 - x 3, x 6 - x 0⟫ = 0 := by
  obtain ⟨h1, h2⟩ := W.row hL
  obtain ⟨h3, h4⟩ : 0 ≤ ⟪x 3 - x 2, x 0 - x 5⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 0 - x 6⟫ := W.mirror.row (by rw [image_mirror]; exact hL)
  rw [← neg_sub (x 2), inner_neg_left] at h3 h4
  rw [← neg_sub (x 0) (x 5), ← neg_sub (x 0) (x 6), inner_neg_right, inner_neg_right]
  exact ⟨by linarith, by linarith⟩

theorem _root_.MinimalityExtra.sideOfABipyramidIsPerpendicularToAPlane : SideOfABipyramidIsPerpendicularToAPlane := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l0 k4 l4 f A
  refine or_iff_not_imp_left.2 fun hL => ?_
  simpa only [map_sub] using (Along.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, k0, l0, k4, l4, f⟩ A).perpendicular hL

/-! ### The pentagon as an outline -/

/-- `h` are the heights after a small tilt, and `H` the heights before it. `b` is not a top. -/
abbrev Below (h : Fin 5 → ℝ) (a b c : Fin 5) : Prop := h b < h a ∨ h b < h c

/-- If `2` and `3` had the same height, and the tilt is chosen well, then there is one top, or one of the two orders with two tops was there before the tilt.
Example: `H = (0, 1, 2, 2, 1)`, `h = (0, 1, 3, 2, 1)` has one top, and `H = (1, 0, 1, 1, 0)` has the first order. -/
theorem one_top {h H : Fin 5 → ℝ} (m : ∀ i j, h i < h j → H i ≤ H j) (d : ∀ i j, i ≠ j → h i ≠ h j) (z : H 2 = H 3) (c : h 3 < h 2 ∧ H 4 ≤ H 1 ∨ h 2 < h 3 ∧ H 1 ≤ H 4)
    (n1 : ¬ (H 1 ≤ H 0 ∧ H 4 ≤ H 0 ∧ H 1 ≤ H 2 ∧ H 4 ≤ H 2)) (n2 : ¬ (H 0 ≤ H 1 ∧ H 0 ≤ H 4 ∧ H 2 ≤ H 1 ∧ H 2 ≤ H 4)) :
    (Below h 0 1 2 ∧ Below h 1 2 3 ∧ Below h 2 3 4 ∧ Below h 3 4 0) ∨ (Below h 1 2 3 ∧ Below h 2 3 4 ∧ Below h 3 4 0 ∧ Below h 4 0 1) ∨ (Below h 2 3 4 ∧ Below h 3 4 0 ∧ Below h 4 0 1 ∧ Below h 0 1 2) ∨
      (Below h 3 4 0 ∧ Below h 4 0 1 ∧ Below h 0 1 2 ∧ Below h 1 2 3) ∨ (Below h 4 0 1 ∧ Below h 0 1 2 ∧ Below h 1 2 3 ∧ Below h 2 3 4) := by
  rcases lt_or_gt_of_ne (d 0 1 (by decide)) with p | p <;> rcases lt_or_gt_of_ne (d 1 2 (by decide)) with q | q <;> rcases lt_or_gt_of_ne (d 3 4 (by decide)) with r | r <;>
    rcases lt_or_gt_of_ne (d 4 0 (by decide)) with t | t <;> rcases c with ⟨c, o⟩ | ⟨c, o⟩ <;>
    first
    | exact .inl ⟨by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›⟩
    | exact .inr (.inl ⟨by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›⟩)
    | exact .inr (.inr (.inl ⟨by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›⟩))
    | exact .inr (.inr (.inr (.inl ⟨by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›⟩)))
    | exact .inr (.inr (.inr (.inr ⟨by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›, by first | exact .inl ‹_› | exact .inr ‹_›⟩)))
    | (have p' := m _ _ p; have q' := m _ _ q; have r' := m _ _ r; have t' := m _ _ t
       first
       | exact absurd ⟨by linarith, by linarith, by linarith, by linarith⟩ n1
       | exact absurd ⟨by linarith, by linarith, by linarith, by linarith⟩ n2)

/-- A tilt that makes `235` visible and `236` hidden, and `T` positive. -/
theorem exists_direction {m n y T : ℝ³} (T0 : T ≠ 0) (mT : ⟪m, T⟫ = 0) (nT : ⟪n, T⟫ = 0) (my : 0 < ⟪m, y⟫) (ny : ⟪n, y⟫ < 0) : ∃ v : ℝ³, 0 < ⟪m, v⟫ ∧ ⟪n, v⟫ < 0 ∧ 0 < ⟪T, v⟫ := by
  have TT := real_inner_self_pos.2 T0
  refine ⟨y + ((1 - ⟪T, y⟫) / ⟪T, T⟫) • T, ?_, ?_, ?_⟩ <;> rw [inner_add_right, real_inner_smul_right]
  · rw [mT]; linarith
  · rw [nT]; linarith
  · rw [div_mul_cancel₀ _ TT.ne']; linarith

/-- The outline next to the view `u` is the pentagon, and `2` and `3` have the same height. -/
theorem ring (H : Bip x s 5 6 U V) (hu : ∀ i, i ≠ 2 → 0 < ⟪U i, u⟫ ∧ ⟪V i, u⟫ < 0) (u2 : 0 ≤ ⟪U 2, u⟫) (v2 : ⟪V 2, u⟫ ≤ 0) (z : ⟪x 2 - x 3, u⟫ = 0) :
    IsLocallyRupert (univ.image x) ∨ (⟪x 1, u⟫ ≤ ⟪x 0, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 0, u⟫ ∧ ⟪x 1, u⟫ ≤ ⟪x 2, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 2, u⟫) ∨
      (⟪x 0, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 0, u⟫ ≤ ⟪x 4, u⟫ ∧ ⟪x 2, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 2, u⟫ ≤ ⟪x 4, u⟫) := by
  by_contra! hh
  obtain ⟨hL, n1, n2⟩ := hh
  obtain ⟨v, m1, m2, c⟩ : ∃ v : ℝ³, 0 < ⟪U 2, v⟫ ∧ ⟪V 2, v⟫ < 0 ∧ (0 < ⟪x 2 - x 3, v⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 1, u⟫ ∨ 0 < ⟪x 3 - x 2, v⟫ ∧ ⟪x 1, u⟫ ≤ ⟪x 4, u⟫) := by
    rcases le_total ⟪x 4, u⟫ ⟪x 1, u⟫ with h | h
    · obtain ⟨v, h1, h2, h3⟩ := exists_direction (sub_ne_zero.2 (H.hx.ne (by decide : (2 : Fin 7) ≠ 3))) (on H.a2 2 3) (on H.b2 2 3) (off' H.a2 5 6) (off H.b2 5 6)
      exact ⟨v, h1, h2, .inl ⟨h3, h⟩⟩
    · obtain ⟨v, h1, h2, h3⟩ := exists_direction (sub_ne_zero.2 (H.hx.ne (by decide : (3 : Fin 7) ≠ 2))) (on H.a2 3 2) (on H.b2 3 2) (off' H.a2 5 6) (off H.b2 5 6)
      exact ⟨v, h1, h2, .inr ⟨h3, h⟩⟩
  obtain ⟨w, T⟩ := H.tilt u v
  have z' : ⟪x 3 - x 2, u⟫ = 0 := by rw [← neg_sub, inner_neg_left, z, neg_zero]
  have hU : ∀ i, 0 < ⟪U i, w⟫ := fun i => by
    by_cases e : i = 2
    · subst e; exact T.Ap 2 (u2.lt_or_eq.imp id fun e => ⟨e.symm, m1⟩)
    · exact T.Ap i (.inl (hu i e).1)
  have hV : ∀ i, ⟪V i, w⟫ < 0 := fun i => by
    by_cases e : i = 2
    · subst e; exact T.Bn 2 (v2.lt_or_eq.imp id fun e => ⟨e, m2⟩)
    · exact T.Bn i (.inl (hu i e).2)
  have w0 : w ≠ 0 := by rintro rfl; have := hU 0; simp at this
  have e0 : Edge x s w 0 1 := H.s0p.edge H.hx 6 H.a0 H.b0 (hU 0) (hV 0)
  have e1 : Edge x s w 1 2 := H.s1p.edge H.hx 6 H.a1 H.b1 (hU 1) (hV 1)
  have e2 : Edge x s w 2 3 := H.s2p.edge H.hx 6 H.a2 H.b2 (hU 2) (hV 2)
  have e3 : Edge x s w 3 4 := H.s3p.edge H.hx 6 H.a3 H.b3 (hU 3) (hV 3)
  have e4 : Edge x s w 4 0 := H.s4p.edge H.hx 6 H.a4 H.b4 (hU 4) (hV 4)
  let j : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
  have ji : Function.Injective j := by decide
  have K := one_top (h := fun i => ⟪x (j i), w⟫) (H := fun i => ⟪x (j i), u⟫) (fun i k h => by
      by_contra! h'
      exact h.not_gt (T.xp (j i) (j k) (.inl (by rw [inner_sub_left]; exact sub_pos.2 h')))) (fun i k h => T.x0 _ _ (ji.ne h)) (by rw [inner_sub_left] at z; exact sub_eq_zero.1 z)
    (c.imp (fun c => ⟨T.xp 2 3 (.inr ⟨z, c.1⟩), c.2⟩) fun c => ⟨T.xp 3 2 (.inr ⟨z', c.1⟩), c.2⟩)
    (fun h => (n1 h.1 h.2.1 h.2.2.1).not_ge h.2.2.2) (fun h => (n2 h.1 h.2.1 h.2.2.1).not_ge h.2.2.2)
  rcases K with ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩ | ⟨l1, l2, l3, l4⟩
  · exact hL (cycle5 H.hx H.s0 w0 e0 e1 e2 e3 e4 l1 l2 l3 l4)
  · exact hL (cycle5 H.hx H.s0 w0 e1 e2 e3 e4 e0 l1 l2 l3 l4)
  · exact hL (cycle5 H.hx H.s0 w0 e2 e3 e4 e0 e1 l1 l2 l3 l4)
  · exact hL (cycle5 H.hx H.s0 w0 e3 e4 e0 e1 e2 l1 l2 l3 l4)
  · exact hL (cycle5 H.hx H.s0 w0 e4 e0 e1 e2 e3 l1 l2 l3 l4)

theorem _root_.MinimalityExtra.pentagonNextToPerpSideHasTwoPeaks : PentagonNextToPerpSideHasTwoPeaks := by
  intro x U V α β a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 k0 l0 k4 l4 f u hu u2 v2 A h
  refine or_iff_not_imp_left.2 fun hL => ?_
  have W' := Along.map ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, k0, l0, k4, l4, f⟩ A
  obtain ⟨s, H⟩ := W'.bip
  obtain ⟨p, q⟩ := W'.perpendicular hL
  refine (ring (u := A u) H (fun i hi => ?_) ?_ ?_ ?_).resolve_left hL
  · rw [adjoint_inner, adjoint_inner]; exact hu i hi
  · rw [adjoint_inner]; exact u2
  · rw [adjoint_inner]; exact v2
  · have e : A u = α • (A (x 5) - A (x 0)) + β • (A (x 6) - A (x 0)) := by simp only [u, map_add, map_smul, map_sub]
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, p, q]; simp

/-! ### Examples -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A bipyramid that satisfies the hypotheses. The side `23` is not perpendicular to the plane of `0`, `5`, `6`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[-2, 1, -1], !₂[-1, -1, 1], !₂[1, -1, 1], !₂[1, 1, -2], !₂[-1, 2, -2], !₂[-1, -2, -2], !₂[-1, 2, 0]]

theorem ex_along : Along ex ![!₂[-8, -3, 1], !₂[0, -3, 1], !₂[9, -6, -4], !₂[0, 0, -1], !₂[-1, 0, -1]] ![!₂[-4, 1, 3], !₂[0, 1, 3], !₂[7, 6, 4], !₂[1, 2, 0], !₂[-1, 1, 0]] := by
  refine ⟨outer_of 12 ?_, outer_of 4 ?_, outer_of 11 ?_, outer_of 2 ?_, outer_of 3 ?_, outer_of 6 ?_, outer_of 2 ?_, outer_of 5 ?_, outer_of 3 ?_, outer_of 3 ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 face ex
  all_goals simp [ex, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  by_contra hL
  have := (ex_along.perpendicular hL).1
  simp [ex, PiLp.inner_apply, Fin.sum_univ_three] at this
  norm_num at this

/-- A bipyramid where the side `23` is perpendicular to the plane of `0`, `5`, `6`. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[0, -1, -2], !₂[-2, 0, 0], !₂[-1, 0, 1], !₂[0, -2, 1], !₂[1, -2, 0], !₂[2, 0, 1], !₂[-2, -2, 0]]

/-- The outer normals of `ex'` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[1, 10, -4], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, -1, 1], !₂[5, -1, -3]]

/-- The outer normals of `ex'` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[-1, 0, -1], !₂[-1, 0, 1], !₂[-2, -1, 4], !₂[0, -1, 0], !₂[0, -2, -1]]

theorem ex'_along : Along ex' exU exV := by
  refine ⟨outer_of (-2) ?_, outer_of 0 ?_, outer_of 1 ?_, outer_of 3 ?_, outer_of 7 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 6 ?_, outer_of 2 ?_, outer_of 4 ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 10 simp only [exU, exV]; face ex'
  all_goals simp [ex', exU, exV, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

theorem ex'_isLocallyRupert : IsLocallyRupert (univ.image ex') := by
  obtain ⟨s, H⟩ := ex'_along.bip
  refine (ring (u := !₂[10, 5, 0]) H (fun i hi => ?_) ?_ ?_ ?_).resolve_right ?_
  · fin_cases i
    · simp [exU, exV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
    · exact absurd rfl hi
    · simp [exU, exV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals simp [ex', exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.PerpendicularSide
