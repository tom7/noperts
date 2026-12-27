module

public import MinimalityExtra.TwoWideAngles

/-!
# Outlines around a side of the pentagon of a bipyramid

Proofs of the statements in the section `OutlineOverASide` of `MinimalityExtra`. The pentagon is `A B C D E`, the apexes are `P`, `Q`. The notation is that of `OneBalancedVertex` and `TwoWideAngles`.

- `Ring.reflect`, `Faces.neg`, `normalize`: One may assume that the normals are normalized and that the orientation is positive. The other orientation is that of the solid `-x`.
- `lines`: The view in the planes of the faces `BCP` and `EAP`. On the screen, `B`, `C` are on one side of the line `PQ`, and `E`, `A` are on the other side.
- `switch`: Conditions for this view to have the outline `A P B Q`, around the side `AB`. `wide_of`: They imply that the angle at `A` is at least 180 degrees.
- `turns`: The turns of the pentagon in this view. Those at `A`, `B`, `C`, `E` are to one side.
- `single`: This outline and the pentagon satisfy the conditions of `TwoOutlinesWithOppositeTurnsAreLocallyRupert`. `upper`, `both`: One of the two apexes gives such a view.
- `parallel_side`: Outlines around `A` and `B`, or around `A` and `E`, if `C` does not have an outline and `E` is on the wrong side of the plane through `PQ` parallel to `BC`.
- `spokes`: The outlines `A B C Q` and `B P D Q`, in views near `BP` and `CQ`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.OutlineOverASide

open Minimality.TricappedViews (Side side off off')
open EdgeViewOfABipyramid (near)
open PlaneThroughTwoEdges (outer_of)
open CentersOfABipyramid (Cen)
open OneBalancedVertex TwoWideAngles

/-! ### The projection along the line of the apexes -/

variable {A B C D E P Q a b c d e a' b' c' d' e' u : ℝ³} {kA kB kC kD kE sA sB sC sD sE s : ℝ}

/-- The image of the solid under `z ↦ -z`, with exchanged apexes. -/
theorem _root_.MinimalityExtra.OneBalancedVertex.Ring.reflect (R : Ring A B C D E P Q a b c d e a' b' c' d' e') :
    Ring (-A) (-B) (-C) (-D) (-E) (-Q) (-P) (-a') (-b') (-c') (-d') (-e') (-a) (-b) (-c) (-d) (-e) := by
  have o : ∀ X Y : ℝ³, br (-Q) (-P) (-X) (-Y - -P) = br P Q X (Y - Q) := fun X Y => by simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
  have j : ∀ {X a b : ℝ³}, Joint X P Q a b → Joint (-X) (-Q) (-P) (-a) (-b) := fun {X a b} ⟨c, c0, h⟩ => ⟨c, c0, fun z => by
    rw [inner_neg_left, inner_neg_left, h]; simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring⟩
  exact ⟨Step.reflect R.s1, Step.reflect R.s2, Step.reflect R.s3, Step.reflect R.s4, Step.reflect R.s5, by rw [o]; exact R.o1, by rw [o]; exact R.o2, by rw [o]; exact R.o3, by rw [o]; exact R.o4,
    by rw [o]; exact R.o5, j R.k1, j R.k2, j R.k3, j R.k4, j R.k5, j R.j1, j R.j2, j R.j3, j R.j4, j R.j5⟩

/-- `C` is not strictly between `E` and `A` in the projection. -/
theorem not_between (R : Ring A B C D E P Q a b c d e a' b' c' d' e') : br P Q E (C - Q) ≤ 0 ∨ 0 ≤ br P Q A (C - Q) := by
  by_contra! h
  have CA : 0 < br P Q C (A - Q) := by rw [br_anti]; linarith [h.2]
  have DA := R.wide CA.le
  have k := br_three (P := P) (Q := Q) E A C (D - Q)
  rw [br_anti C E, br_anti E D, br_anti A D] at k
  linarith [mul_pos R.o5 R.o3, mul_pos (neg_pos.2 h.2) R.o4, mul_pos h.1 DA]

/-- The view in which the planes of `b` and `e` are seen from the side. The vertices `B`, `C` are on one side of it, and `E`, `A` are on the other side. -/
theorem lines (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hb : ⟪b, u⟫ = 0) (he : ⟪e, u⟫ = 0) (ha : ⟪a, u⟫ < 0) :
    0 < br P Q B u ∧ br P Q A u < 0 ∧ 0 < br P Q C u ∧ br P Q E u < 0 ∧ br P Q A u * (1 - ⟪b, E - Q⟫) = br P Q E u * (1 - ⟪b, A - Q⟫) := by
  obtain ⟨m1, p1, j1⟩ := R.j1
  obtain ⟨m2, p2, j2⟩ := R.j2
  have hB : 0 < br P Q B u := by
    by_contra! k
    linarith [j2 u, mul_nonneg p2.le (neg_nonneg.2 k)]
  have hA : br P Q A u < 0 := by
    by_contra! k
    linarith [j1 u, mul_nonneg p1.le k]
  have k1 := br_inner (P := P) (Q := Q) (b - e) B C u
  have k2 := br_inner (P := P) (Q := Q) (b - e) E A u
  simp only [inner_sub_left, hb, he, R.s2.uA, R.s2.uB, R.s2.ug, R.s5.uA, R.s5.uB, R.s5.ug] at k1 k2
  have eq : br P Q A u * (1 - ⟪b, E - Q⟫) = br P Q E u * (1 - ⟪b, A - Q⟫) := by linear_combination -k2
  refine ⟨hB, hA, pos_of_mul_pos_left (b := 1 - ⟪e, B - Q⟫) ?_ (sub_pos.2 R.s5.uC).le, ?_, eq⟩
  · linarith [mul_pos hB (sub_pos.2 R.s5.uD)]
  · by_contra! k
    linarith [mul_nonneg k (sub_pos.2 R.s2.uE).le, mul_pos (neg_pos.2 hA) (sub_pos.2 R.s2.uD)]

/-- The angle at `A` is at least 180 degrees. -/
theorem wide_of (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hw : 0 ≤ ⟪b, E - Q⟫ + ⟪b', E - Q⟫) (h : ⟪b, A - Q⟫ + ⟪b', A - Q⟫ < ⟪b, E - Q⟫ + ⟪b', E - Q⟫) :
    0 ≤ br P Q B (E - Q) := by
  by_contra! t
  have k1 := br_inner (P := P) (Q := Q) (b + b') E B (A - Q)
  have k2 := br_inner (P := P) (Q := Q) (e + e') E B (A - Q)
  simp only [inner_add_left, R.s2.uA, R.s2.vA, R.s2.ug, R.s2.vg, R.s5.uA, R.s5.uB, R.s5.vA, R.s5.vB, R.s5.ug, R.s5.vg] at k1 k2
  rw [br_anti E B, br_anti B A] at k1 k2
  have w1 : ⟪b, E - Q⟫ + ⟪b', E - Q⟫ < 1 := by linarith [R.s2.uD, R.s2.vD]
  have w4 := mul_pos R.o5 (show 0 < 1 - (⟪e, B - Q⟫ + ⟪e', B - Q⟫) by linarith [R.s5.uC, R.s5.vC])
  generalize ⟪b, E - Q⟫ + ⟪b', E - Q⟫ = W at *
  have k3 := congrArg (· * W) k2
  linarith [mul_pos (neg_pos.2 t) (sub_pos.2 h), mul_nonneg hw w4.le, mul_pos R.o5 (sub_pos.2 w1)]

/-- The common direction of the planes of `b` and `e`. -/
theorem switch (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hw : 0 ≤ ⟪b, E - Q⟫ + ⟪b', E - Q⟫) (h1 : ⟪b, A - Q⟫ < ⟪b, E - Q⟫) (h2 : ⟪b', A - Q⟫ < ⟪b', E - Q⟫)
    (cb : 0 ≤ (1 - s) * ⟪b, A - Q⟫ + s) (ce : 0 ≤ (1 - s) + s * ⟪e, B - Q⟫) :
    ∃ u, ⟪b, u⟫ = 0 ∧ ⟪e, u⟫ = 0 ∧ ⟪a, u⟫ < 0 ∧ ⟪a', u⟫ ≤ 0 ∧ 0 < ⟪b', u⟫ ∧ 0 < ⟪e', u⟫ := by
  have t := wide_of R hw (by linarith)
  have m4 : 0 < 1 - ⟪e, B - Q⟫ := sub_pos.2 R.s5.uC
  have m1 : 0 < 1 - ⟪b, A - Q⟫ := sub_pos.2 R.s2.uE
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, ∀ n : ℝ³, ⟪n, u⟫ = -((1 - ⟪e, B - Q⟫) * ⟪n, A - Q⟫ + (1 - ⟪b, A - Q⟫) * ⟪n, B - Q⟫) + ((1 - ⟪e, B - Q⟫) * ⟪b, A - Q⟫ + (1 - ⟪b, A - Q⟫)) * ⟪n, P - Q⟫ :=
    ⟨-((1 - ⟪e, B - Q⟫) • (A - Q) + (1 - ⟪b, A - Q⟫) • (B - Q)) + ((1 - ⟪e, B - Q⟫) * ⟪b, A - Q⟫ + (1 - ⟪b, A - Q⟫)) • (P - Q), fun n => by
      simp only [inner_add_right, inner_neg_right, real_inner_smul_right]⟩
  have hb : ⟪b, u⟫ = 0 := by rw [hu, R.s2.uA, R.s2.ug]; ring
  have he : ⟪e, u⟫ = 0 := by rw [hu, R.s5.uB, R.s5.ug]; ring
  have ha : ⟪a, u⟫ < 0 := by rw [hu, R.s1.uA, R.s1.uB, R.s1.ug]; linarith [mul_pos m4 m1]
  have ha' : ⟪a', u⟫ ≤ 0 := by
    rw [hu, R.s1.vA, R.s1.vB, R.s1.vg]
    linarith [mul_nonneg m4.le cb, mul_nonneg m1.le ce]
  obtain ⟨uB, uA, uC, uE, eq⟩ := lines R hb he ha
  refine ⟨u, hb, he, ha, ha', ?_, ?_⟩
  · have k := br_inner (P := P) (Q := Q) (b + b') E B u
    simp only [inner_add_left, R.s2.uA, R.s2.vA, R.s2.ug, R.s2.vg, hb] at k
    rw [br_anti E B] at k
    refine pos_of_mul_pos_right (a := br P Q B (E - Q)) ?_ t
    linarith [mul_nonneg uB.le hw]
  · have k := side_w R.s5 u
    rw [he, zero_add] at k
    refine pos_of_mul_pos_right (a := br P Q E (A - Q)) ?_ R.o5.le
    rw [k]
    by_contra! l
    linarith [mul_nonneg (show 0 ≤ br P Q A u - br P Q E u by linarith) m1.le, mul_pos (neg_pos.2 uA) (sub_pos.2 h1)]

/-- The turns of the pentagon in the view of `lines`. The turn at `D` needs a condition. -/
theorem turns (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hA : Arm A P Q e a e' a' kA sA) (hB : Arm B P Q a b a' b' kB sB) (hC : Arm C P Q b c b' c' kC sC)
    (hD : Arm D P Q c d c' d' kD sD) (hE : Arm E P Q d e d' e' kE sE)
    (hb : ⟪b, u⟫ = 0) (he : ⟪e, u⟫ = 0) (ha : ⟪a, u⟫ < 0) (hb' : 0 < ⟪b', u⟫) (he' : 0 < ⟪e', u⟫) :
    (0 < ⟪c, u⟫ ∧ 0 < ⟪d, u⟫ ∧ 0 < ⟪c', u⟫ ∧ 0 < ⟪d', u⟫) ∧ (kA * ⟪a, u⟫ - (1 - kA) * ⟪a', u⟫ < 0 ∧ kB * ⟪b, u⟫ - (1 - kB) * ⟪b', u⟫ < 0 ∧
      kC * ⟪c, u⟫ - (1 - kC) * ⟪c', u⟫ < 0 ∧ kE * ⟪e, u⟫ - (1 - kE) * ⟪e', u⟫ < 0) ∧ (kD ≤ kC ∨ kD ≤ kE → kD * ⟪d, u⟫ - (1 - kD) * ⟪d', u⟫ < 0) := by
  obtain ⟨-, -, uC, uE, -⟩ := lines R hb he ha
  have p : ∀ {X n m n' m' : ℝ³} {k s : ℝ}, Arm X P Q n m n' m' k s → 0 < (1 - k) * s ∧ 0 < k * s := fun J => ⟨mul_pos (sub_pos.2 J.k1) J.s0, mul_pos J.k0 J.s0⟩
  have c0 : 0 < ⟪c, u⟫ := by rw [hC.u, hb, zero_add]; exact mul_pos (p hC).1 uC
  have c0' : 0 < ⟪c', u⟫ := by rw [hC.v]; linarith [mul_pos (p hC).2 uC]
  have d0 : 0 < ⟪d, u⟫ := by linarith [hE.u u, mul_pos (p hE).1 (neg_pos.2 uE)]
  have d0' : 0 < ⟪d', u⟫ := by linarith [hE.v u, mul_pos (p hE).2 (neg_pos.2 uE)]
  have tA : kA * ⟪a, u⟫ - (1 - kA) * ⟪a', u⟫ < 0 := by rw [hA.turn, he]; linarith [mul_pos (sub_pos.2 hA.k1) he']
  have tB : kB * ⟪b, u⟫ - (1 - kB) * ⟪b', u⟫ < 0 := by rw [hb]; linarith [mul_pos (sub_pos.2 hB.k1) hb']
  have tC : kC * ⟪c, u⟫ - (1 - kC) * ⟪c', u⟫ < 0 := by rw [hC.turn, hb]; linarith [mul_pos (sub_pos.2 hC.k1) hb']
  have tE : kE * ⟪e, u⟫ - (1 - kE) * ⟪e', u⟫ < 0 := by rw [he]; linarith [mul_pos (sub_pos.2 hE.k1) he']
  refine ⟨⟨c0, d0, c0', d0'⟩, ⟨tA, tB, tC, tE⟩, ?_⟩
  rintro (h | h)
  · rw [hD.turn]
    linarith [mul_nonneg (sub_nonneg.2 h) (add_pos c0 c0').le]
  · have := hE.turn u
    linarith [mul_nonneg (sub_nonneg.2 h) (add_pos d0 d0').le]

/-! ### The solid -/

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

theorem _root_.MinimalityExtra.OneBalancedVertex.Faces.neg (F : Faces x U V) : Faces (fun i => -x i) (fun i => -U i) (fun i => -V i) := by
  have h : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → IsOuterNormal (fun i => -x i) t (-n) := fun h i hi j => by
    simp only [inner_neg_neg]; exact h i hi j
  exact ⟨h F.a0, h F.a1, h F.a2, h F.a3, h F.a4, h F.b0, h F.b1, h F.b2, h F.b3, h F.b4⟩

theorem of_neg (L : ℝ³ ≃ₗ[ℝ] ℝ³) (h : ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (-x i))) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  simpa using h ((LinearEquiv.neg ℝ).trans L)

theorem nn (n X Y : ℝ³) : ⟪-n, -X - -Y⟫ = ⟪n, X - Y⟫ := by rw [← neg_sub', inner_neg_neg]

/-- The solid or its image under `z ↦ -z` has the positive orientation. -/
theorem good_or (F : Faces x U V) (g : ∀ i, ⟪U i, x 5 - x 6⟫ = 1) (g' : ∀ i, ⟪V i, x 5 - x 6⟫ = -1) : Good x U V ∨ Good (fun i => -x i) (fun i => -U i) (fun i => -V i) := by
  have r : ∀ {x : Fin 7 → ℝ³} {i j k : Fin 7} {n : ℝ³}, IsOuterNormal x {i, j, k} n → IsOuterNormal x {j, i, k} n := fun h => by rwa [Finset.insert_comm]
  have key : ∀ {x U V}, Faces x U V → (∀ i, ⟪U i, x 5 - x 6⟫ = 1) → (∀ i, ⟪V i, x 5 - x 6⟫ = -1) → br (x 5) (x 6) (x 0) (x 1 - x 6) ≠ 0 ∧ (0 < br (x 5) (x 6) (x 0) (x 1 - x 6) → Good x U V) := fun {x U V} F g g' => by
    have s1 : Step (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (U 0) (V 0) := step F.a0 F.b0 (g 0) (g' 0)
    have s2 : Step (x 1) (x 2) (x 3) (x 4) (x 0) (x 5) (x 6) (U 1) (V 1) := step F.a1 F.b1 (g 1) (g' 1)
    have s3 : Step (x 2) (x 3) (x 4) (x 0) (x 1) (x 5) (x 6) (U 2) (V 2) := step F.a2 F.b2 (g 2) (g' 2)
    have s4 : Step (x 3) (x 4) (x 0) (x 1) (x 2) (x 5) (x 6) (U 3) (V 3) := step F.a3 F.b3 (g 3) (g' 3)
    have s5 : Step (x 4) (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (U 4) (V 4) := step (r F.a4) (r F.b4) (g 4) (g' 4)
    exact ⟨s1.ne s5, ring_of s1 s2 s3 s4 s5⟩
  rcases lt_or_gt_of_ne (key F g g').1 with h | h
  · refine .inr ((key F.neg (fun i => by rw [nn]; exact g i) (fun i => by rw [nn]; exact g' i)).2 ?_)
    have : br (-x 5) (-x 6) (-x 0) (-x 1 - -x 6) = -br (x 5) (x 6) (x 0) (x 1 - x 6) := by simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    rw [this]; exact neg_pos.2 h
  · exact .inl ((key F g g').2 h)

theorem scale' {t : Finset (Fin 7)} {n : ℝ³} {m : ℝ} (m0 : 0 < m) (h : IsOuterNormal x t n) : IsOuterNormal x t (m⁻¹ • n) := scale (inv_pos.2 m0) h

/-- One may assume that the normals have the product `1` or `-1` with `x 5 - x 6`, and that the orientation is positive. -/
theorem normalize {H : (Fin 7 → ℝ³) → (Fin 5 → ℝ³) → (Fin 5 → ℝ³) → Prop}
    (scale : ∀ {x U V} {s t : Fin 5 → ℝ}, (∀ i, 0 < s i) → (∀ i, 0 < t i) → H x U V → H x (fun i => s i • U i) fun i => t i • V i)
    (neg : ∀ {x U V}, H x U V → H (fun i => -x i) (fun i => -U i) fun i => -V i)
    (key : ∀ {x U V}, Faces x U V → Good x U V → H x U V → ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i)))
    (F : Faces x U V) (h : H x U V) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have hU : ∀ i, 0 < ⟪U i, x 5 - x 6⟫ := fun i => by
    fin_cases i
    exacts [off' F.a0 5 6, off' F.a1 5 6, off' F.a2 5 6, off' F.a3 5 6, off' F.a4 5 6]
  have hV : ∀ i, 0 < -⟪V i, x 5 - x 6⟫ := fun i => by
    fin_cases i
    exacts [neg_pos.2 (off F.b0 5 6), neg_pos.2 (off F.b1 5 6), neg_pos.2 (off F.b2 5 6), neg_pos.2 (off F.b3 5 6), neg_pos.2 (off F.b4 5 6)]
  have F' : Faces x (fun i => (⟪U i, x 5 - x 6⟫)⁻¹ • U i) fun i => (-⟪V i, x 5 - x 6⟫)⁻¹ • V i :=
    ⟨scale' (hU 0) F.a0, scale' (hU 1) F.a1, scale' (hU 2) F.a2, scale' (hU 3) F.a3, scale' (hU 4) F.a4,
      scale' (hV 0) F.b0, scale' (hV 1) F.b1, scale' (hV 2) F.b2, scale' (hV 3) F.b3, scale' (hV 4) F.b4⟩
  have h' := scale (fun i => inv_pos.2 (hU i)) (fun i => inv_pos.2 (hV i)) h
  rcases good_or F' (fun i => by rw [real_inner_smul_left, inv_mul_cancel₀ (hU i).ne']) (fun i => by rw [real_inner_smul_left, inv_neg, neg_mul, inv_mul_cancel₀ (neg_pos.1 (hV i)).ne]) with G | G
  · exact key F' G h' L
  · exact of_neg L (key F'.neg G (neg h'))

/-- An edge between a visible and a hidden face is a side of the outline. -/
theorem sd {i j : Fin 7} {t t' : Finset (Fin 7)} {n n' z : ℝ³} (h : IsOuterNormal x t n) (h' : IsOuterNormal x t' n') (hz : ⟪n, z⟫ * ⟪n', z⟫ < 0)
    (ht : i ∈ t ∧ j ∈ t ∧ i ∈ t' ∧ j ∈ t' ∧ ∀ k ∈ t, k ∈ t' → k = i ∨ k = j := by decide) : Side x z i j := edge h h' ht z hz

theorem all4 {p : Fin 4 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (i : Fin 4) : p i := by fin_cases i <;> assumption

/-! ### The outline around the side `AB`, and the pentagon

The vertices `A`, `B`, `C`, `D`, `E` are `x 2`, `x 3`, `x 4`, `x 0`, `x 1`. -/

/-- The first outline is `2 5 3 6`, in a view near `u`. The second one is the pentagon, near the view from a point of the edge `23` to `x 5`. -/
theorem single (F : Faces x U V) (G : Good x U V) (hA : Arm (x 2) (x 5) (x 6) (U 1) (U 2) (V 1) (V 2) kA sA) (hB : Arm (x 3) (x 5) (x 6) (U 2) (U 3) (V 2) (V 3) kB sB)
    (hC : Arm (x 4) (x 5) (x 6) (U 3) (U 4) (V 3) (V 4) kC sC) (hD : Arm (x 0) (x 5) (x 6) (U 4) (U 0) (V 4) (V 0) kD sD) (hE : Arm (x 1) (x 5) (x 6) (U 0) (U 1) (V 0) (V 1) kE sE)
    (hb : ⟪U 3, u⟫ = 0) (he : ⟪U 1, u⟫ = 0) (ha : ⟪U 2, u⟫ < 0) (ha' : ⟪V 2, u⟫ ≤ 0) (hb' : 0 < ⟪V 3, u⟫) (he' : 0 < ⟪V 1, u⟫)
    (tD : kD * ⟪U 0, u⟫ - (1 - kD) * ⟪V 0, u⟫ < 0) (s0 : 0 ≤ s) (s1 : s ≤ 1) (ch : ∀ i, 0 ≤ ⟪V i, (1 - s) • x 2 + s • x 3 - x 5⟫) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G.rot.rot
  obtain ⟨⟨c0, d0, c0', d0'⟩, ⟨tA, tB, tC, tE⟩, -⟩ := turns R hA hB hC hD hE hb he ha hb' he'
  -- the first view
  obtain ⟨ε, ε0, H⟩ := small (ι := Fin 12) ![-⟪U 2, u⟫, ⟪V 3, u⟫, ⟪V 4, u⟫, ⟪V 0, u⟫, ⟪V 1, u⟫, -(kA * ⟪U 2, u⟫ - (1 - kA) * ⟪V 2, u⟫), -(kB * ⟪U 3, u⟫ - (1 - kB) * ⟪V 3, u⟫),
    -(kC * ⟪U 4, u⟫ - (1 - kC) * ⟪V 4, u⟫), -(kD * ⟪U 0, u⟫ - (1 - kD) * ⟪V 0, u⟫), -(kE * ⟪U 1, u⟫ - (1 - kE) * ⟪V 1, u⟫), 1, 1] ![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0] (fun i => by
      fin_cases i
      exacts [neg_pos.2 ha, hb', c0', d0', he', neg_pos.2 tA, neg_pos.2 tB, neg_pos.2 tC, neg_pos.2 tD, neg_pos.2 tE, one_pos, one_pos])
  have H0 : 0 < -⟪U 2, u⟫ + ε * -1 := H 0
  have H1 : 0 < ⟪V 3, u⟫ + ε * -1 := H 1
  have H2 : 0 < ⟪V 4, u⟫ + ε * -1 := H 2
  have H3 : 0 < ⟪V 0, u⟫ + ε * -1 := H 3
  have H4 : 0 < ⟪V 1, u⟫ + ε * -1 := H 4
  have H5 : 0 < -(kA * ⟪U 2, u⟫ - (1 - kA) * ⟪V 2, u⟫) + ε * -1 := H 5
  have H6 : 0 < -(kB * ⟪U 3, u⟫ - (1 - kB) * ⟪V 3, u⟫) + ε * -1 := H 6
  have H7 : 0 < -(kC * ⟪U 4, u⟫ - (1 - kC) * ⟪V 4, u⟫) + ε * -1 := H 7
  have H8 : 0 < -(kD * ⟪U 0, u⟫ - (1 - kD) * ⟪V 0, u⟫) + ε * -1 := H 8
  have H9 : 0 < -(kE * ⟪U 1, u⟫ - (1 - kE) * ⟪V 1, u⟫) + ε * -1 := H 9
  clear H
  obtain ⟨v, hv⟩ : ∃ v : ℝ³, v = u + ε • (x 5 - x 6) := ⟨_, rfl⟩
  have ev : ∀ n : ℝ³, ⟪n, v⟫ = ⟪n, u⟫ + ε * ⟪n, x 5 - x 6⟫ := fun n => by rw [hv, inner_add_right, real_inner_smul_right]
  have a1 : ⟪U 2, v⟫ < 0 := by rw [ev, R.s1.ug]; linarith
  have b1 : 0 < ⟪U 3, v⟫ := by rw [ev, R.s2.ug]; linarith
  have c1 : 0 < ⟪U 4, v⟫ := by rw [ev, R.s3.ug]; linarith
  have d1 : 0 < ⟪U 0, v⟫ := by rw [ev, R.s4.ug]; linarith
  have e1 : 0 < ⟪U 1, v⟫ := by rw [ev, R.s5.ug]; linarith
  have a1' : ⟪V 2, v⟫ < 0 := by rw [ev, R.s1.vg]; linarith
  have b1' : 0 < ⟪V 3, v⟫ := by rw [ev, R.s2.vg]; linarith
  have e1' : 0 < ⟪V 1, v⟫ := by rw [ev, R.s5.vg]; linarith
  have v0 : v ≠ 0 := by intro h; rw [h, inner_zero_right] at a1; exact a1.false
  have O : HasOutline x v ![2, 5, 3, 6] := ⟨v0, all4 (sd F.a1 F.a2 (mul_neg_of_pos_of_neg e1 a1)) (sd F.a2 F.a3 (mul_neg_of_neg_of_pos a1 b1))
    (sd F.b2 F.b3 (mul_neg_of_neg_of_pos a1' b1')) (sd F.b1 F.b2 (mul_neg_of_pos_of_neg e1' a1'))⟩
  -- the second view
  obtain ⟨w, hw⟩ : ∃ w : ℝ³, w = (1 - s) • (x 5 - x 2) + s • (x 5 - x 3) := ⟨_, rfl⟩
  have ew : ∀ n : ℝ³, ⟪n, w⟫ = (1 - s) * (⟪n, x 5 - x 6⟫ - ⟪n, x 2 - x 6⟫) + s * (⟪n, x 5 - x 6⟫ - ⟪n, x 3 - x 6⟫) := fun n => by
    rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← inner_sub_right, ← inner_sub_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have wp : ∀ n : ℝ³, ⟪n, x 5 - x 6⟫ = 1 → ⟪n, x 2 - x 6⟫ ≤ 1 → ⟪n, x 3 - x 6⟫ ≤ 1 → 0 ≤ ⟪n, w⟫ := fun n h h2 h3 => by
    rw [ew, h]; linarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h2), mul_nonneg s0 (sub_nonneg.2 h3)]
  have wn : ∀ i, 0 ≤ ⟪-V i, w⟫ := fun i => by
    have := ch i
    rwa [show (1 - s) • x 2 + s • x 3 - x 5 = -w by rw [hw]; module, inner_neg_right, ← inner_neg_left] at this
  have w0 : w ≠ 0 := by
    intro h
    have := ew (V 2)
    rw [h, inner_zero_right, R.s1.vg, R.s1.vA, R.s1.vB] at this
    linarith
  have inj5 : Function.Injective (![2, 3, 4, 0, 1] : Fin 5 → Fin 7) := by decide
  have inj4 : Function.Injective (![2, 5, 3, 6] : Fin 4 → Fin 7) := by decide
  obtain ⟨σ, hσ⟩ := PentagonOutline.turns_of_outline (k := 3) (by omega) inj4 O
  have pos := PairOfOutlines.turn_pos (k := 1) inj4 hσ
  have f3 : ∀ z, det3 (x 2 - x 6) (x 5 - x 2) z = -br (x 5) (x 6) (x 2) z := fun z => by simp only [br, det3, PiLp.sub_apply]; ring
  have f1 : ∀ z, det3 (x 3 - x 5) (x 6 - x 3) z = br (x 5) (x 6) (x 3) z := fun z => by simp only [br, det3, PiLp.sub_apply]; ring
  have f2 : ∀ z, det3 (x 6 - x 3) (x 2 - x 6) z = det3 (x 3 - x 5) (x 6 - x 3) z + det3 (x 2 - x 6) (x 5 - x 2) z - det3 (x 5 - x 2) (x 3 - x 5) z := fun z => by
    simp only [det3, PiLp.sub_apply]; ring
  have f0 : det3 (x 5 - x 2) (x 3 - x 5) w = 0 := by
    rw [hw]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have g : ∀ X, br (x 5) (x 6) X w = -((1 - s) * br (x 5) (x 6) X (x 2 - x 6)) - s * br (x 5) (x 6) X (x 3 - x 6) := fun X => by
    have := br_axis (P := x 5) (Q := x 6) X
    rw [hw, br_comb, br_sub, br_sub X _ (x 3), this]; ring
  have g3 : 0 ≤ det3 (x 2 - x 6) (x 5 - x 2) w := by
    rw [f3, g, br_self]; linarith [mul_nonneg s0 R.o1.le]
  have g1 : 0 ≤ det3 (x 3 - x 5) (x 6 - x 3) w := by
    rw [f1, g, br_self, br_anti (x 3) (x 2)]; linarith [mul_nonneg (sub_nonneg.2 s1) R.o1.le]
  have σ0 : 0 < σ := by
    have p1 : 0 < σ * det3 (x 3 - x 5) (x 6 - x 3) v := pos 1
    refine pos_of_mul_pos_left p1 (le_of_lt ?_)
    rw [f1]
    have := hB.u v
    by_contra! k
    linarith [mul_nonneg (mul_pos (sub_pos.2 hB.k1) hB.s0).le (neg_nonneg.2 k)]
  have key : ∀ i, 0 ≤ PairOfOutlines.turn x (k := 1) ![2, 5, 3, 6] i w := all4 f0.ge g1 (by
    change 0 ≤ det3 (x 6 - x 3) (x 2 - x 6) w
    rw [f2, f0]; linarith) g3
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 1 2 x ![2, 5, 3, 6] ![2, 3, 4, 0, 1] v w inj4 inj5 O
    (fun i => mul_nonneg (pos_of_mul_pos_right (pos i) σ0.le).le (key i)) w0 ?_ L
  refine near ![U 2, U 3, U 4, U 0, U 1, -V 2, -V 3, -V 4, -V 0, -V 1] w (x 5 - x 6) (fun i => ?_) fun w' h => ?_
  · have z : ∀ {t r : ℝ}, 0 ≤ t → 0 < r → 0 < t ∨ t = 0 ∧ 0 < r := fun h h' => h.lt_or_eq.imp id fun h => ⟨h.symm, h'⟩
    have m : ∀ n : ℝ³, ⟪n, x 5 - x 6⟫ = -1 → 0 < ⟪-n, x 5 - x 6⟫ := fun n h => by rw [inner_neg_left, h]; norm_num
    have m' : ∀ n : ℝ³, ⟪n, x 5 - x 6⟫ = 1 → 0 < ⟪n, x 5 - x 6⟫ := fun n h => by rw [h]; exact one_pos
    fin_cases i
    exacts [z (wp _ R.s1.ug R.s1.uA.le R.s1.uB.le) (m' _ R.s1.ug), z (wp _ R.s2.ug R.s2.uE.le R.s2.uA.le) (m' _ R.s2.ug),
      z (wp _ R.s3.ug R.s3.uD.le R.s3.uE.le) (m' _ R.s3.ug), z (wp _ R.s4.ug R.s4.uC.le R.s4.uD.le) (m' _ R.s4.ug),
      z (wp _ R.s5.ug R.s5.uB.le R.s5.uC.le) (m' _ R.s5.ug), z (wn 2) (m _ R.s1.vg), z (wn 3) (m _ R.s2.vg), z (wn 4) (m _ R.s3.vg), z (wn 0) (m _ R.s4.vg), z (wn 1) (m _ R.s5.vg)]
  · have n : ∀ {n : ℝ³}, 0 < ⟪-n, w'⟫ → ⟪n, w'⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
    have h0 : 0 < ⟪U 2, w'⟫ := h 0
    have h1 : 0 < ⟪U 3, w'⟫ := h 1
    have h2 : 0 < ⟪U 4, w'⟫ := h 2
    have h3 : 0 < ⟪U 0, w'⟫ := h 3
    have h4 : 0 < ⟪U 1, w'⟫ := h 4
    have h5 : ⟪V 2, w'⟫ < 0 := n (h 5)
    have h6 : ⟪V 3, w'⟫ < 0 := n (h 6)
    have h7 : ⟪V 4, w'⟫ < 0 := n (h 7)
    have h8 : ⟪V 0, w'⟫ < 0 := n (h 8)
    have h9 : ⟪V 1, w'⟫ < 0 := n (h 9)
    refine ⟨⟨by intro h; rw [h, inner_zero_right] at h0; exact h0.false, all5 (sd F.a2 F.b2 (mul_neg_of_pos_of_neg h0 h5)) (sd F.a3 F.b3 (mul_neg_of_pos_of_neg h1 h6)) (sd F.a4 F.b4 (mul_neg_of_pos_of_neg h2 h7))
      (sd F.a0 F.b0 (mul_neg_of_pos_of_neg h3 h8)) (sd F.a1 F.b1 (mul_neg_of_pos_of_neg h4 h9))⟩, ?_⟩
    have T : ∀ {A B C D E a b a' b' : ℝ³} {k s : ℝ}, Step A B C D E (x 5) (x 6) a a' → Step B C D E A (x 5) (x 6) b b' → Arm B (x 5) (x 6) a b a' b' k s → 0 < br (x 5) (x 6) B (C - x 6) →
        k * ⟪b, v⟫ - (1 - k) * ⟪b', v⟫ ≤ 0 → 0 < ⟪b, w'⟫ → ⟪b', w'⟫ < 0 → det3 (B - A) (C - B) v * det3 (B - A) (C - B) w' ≤ 0 := fun S T J o h h' h'' => by
      obtain ⟨κ, κ0, e⟩ := turn_eq S T J o
      rw [e, e]
      have := mul_pos J.k0 h'
      have := mul_pos (sub_pos.2 J.k1) (neg_pos.2 h'')
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos κ0.le h) (mul_nonneg κ0.le (by linarith))
    exact all5 (T R.s1 R.s2 hB R.o2 (by rw [ev, ev, R.s2.ug, R.s2.vg]; linarith) h1 h6) (T R.s2 R.s3 hC R.o3 (by rw [ev, ev, R.s3.ug, R.s3.vg]; linarith) h2 h7)
      (T R.s3 R.s4 hD R.o4 (by rw [ev, ev, R.s4.ug, R.s4.vg]; linarith) h3 h8) (T R.s4 R.s5 hE R.o5 (by rw [ev, ev, R.s5.ug, R.s5.vg]; linarith) h4 h9)
      (T R.s5 R.s1 hA R.o1 (by rw [ev, ev, R.s1.ug, R.s1.vg]; linarith) h0 h5)

/-- The view in the planes of the faces `345` and `125`, if the bends of the pentagon allow it. -/
theorem upper (F : Faces x U V) (G : Good x U V) (hA : Arm (x 2) (x 5) (x 6) (U 1) (U 2) (V 1) (V 2) kA sA) (hB : Arm (x 3) (x 5) (x 6) (U 2) (U 3) (V 2) (V 3) kB sB)
    (hC : Arm (x 4) (x 5) (x 6) (U 3) (U 4) (V 3) (V 4) kC sC) (hD : Arm (x 0) (x 5) (x 6) (U 4) (U 0) (V 4) (V 0) kD sD) (hE : Arm (x 1) (x 5) (x 6) (U 0) (U 1) (V 0) (V 1) kE sE)
    (hk : kD ≤ kC) (hw : 0 ≤ ⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫) (h1 : 0 < ⟪U 3, x 1 - x 2⟫) (h2 : 0 < ⟪V 3, x 1 - x 2⟫)
    (cU : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i, 0 ≤ ⟪U i, (1 - s) • x 2 + s • x 3 - x 6⟫) (cV : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i, 0 ≤ ⟪V i, (1 - s) • x 2 + s • x 3 - x 5⟫) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G.rot.rot
  obtain ⟨s, -, -, c⟩ := cU
  obtain ⟨t, t0, t1, ch⟩ := cV
  have e : ∀ n : ℝ³, ⟪n, (1 - s) • x 2 + s • x 3 - x 6⟫ = (1 - s) * ⟪n, x 2 - x 6⟫ + s * ⟪n, x 3 - x 6⟫ := fun n => by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]; congr 1; module
  have sp : ∀ n : ℝ³, ⟪n, x 1 - x 2⟫ = ⟪n, x 1 - x 6⟫ - ⟪n, x 2 - x 6⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have cb := c 3
  have ce := c 1
  rw [e, R.s2.uA, mul_one] at cb
  rw [e, R.s5.uB, mul_one] at ce
  rw [sp] at h1 h2
  obtain ⟨u, hb, he, ha, ha', hb', he'⟩ := switch R hw (sub_pos.1 h1) (sub_pos.1 h2) cb ce
  exact single F G hA hB hC hD hE hb he ha ha' hb' he' ((turns R hA hB hC hD hE hb he ha hb' he').2.2 (.inl hk)) t0 t1 ch L

/-- One of the two views in the planes of two faces at an apex. -/
theorem both (F : Faces x U V) (G : Good x U V) (hw : 0 ≤ ⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫) (h1 : 0 < ⟪U 3, x 1 - x 2⟫) (h2 : 0 < ⟪V 3, x 1 - x 2⟫)
    (cU : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i, 0 ≤ ⟪U i, (1 - s) • x 2 + s • x 3 - x 6⟫) (cV : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i, 0 ≤ ⟪V i, (1 - s) • x 2 + s • x 3 - x 5⟫) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G.rot.rot
  obtain ⟨kA, sA, hA⟩ := arm_of R.j1 R.k1
  obtain ⟨kB, sB, hB⟩ := arm_of R.j2 R.k2
  obtain ⟨kC, sC, hC⟩ := arm_of R.j3 R.k3
  obtain ⟨kD, sD, hD⟩ := arm_of R.j4 R.k4
  obtain ⟨kE, sE, hE⟩ := arm_of R.j5 R.k5
  rcases le_total kD kC with hk | hk
  · exact upper F G hA hB hC hD hE hk hw h1 h2 cU cV L
  -- exchange the apexes
  let y : Fin 7 → ℝ³ := fun i => -x (CentersOfABipyramid.τ i)
  have m : ∀ {n X : ℝ³} {s : ℝ}, 0 ≤ ⟪n, (1 - s) • x 2 + s • x 3 - X⟫ → 0 ≤ ⟪-n, (1 - s) • -x 2 + s • -x 3 - -X⟫ := fun {n X s} h => by
    rwa [show (1 - s) • -x 2 + s • -x 3 - -X = -((1 - s) • x 2 + s • x 3 - X) by module, inner_neg_neg]
  have q : ∀ n : ℝ³, ⟪n, x 1 - x 5⟫ = ⟪n, x 1 - x 6⟫ - ⟪n, x 5 - x 6⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  refine of_neg L fun L => of_swap (x := fun i => -x i) L ?_
  refine upper (x := y) (U := fun i => -V i) (V := fun i => -U i) F.swap.neg G.reflect hA.reflect hB.reflect hC.reflect hD.reflect hE.reflect (by linarith) ?_ ?_ ?_ ?_ ?_ L
  · change 0 ≤ ⟪-V 3, -x 1 - -x 5⟫ + ⟪-U 3, -x 1 - -x 5⟫
    rw [nn, nn, q, q, R.s2.ug, R.s2.vg]; linarith
  · change 0 < ⟪-V 3, -x 1 - -x 2⟫
    rwa [nn]
  · change 0 < ⟪-U 3, -x 1 - -x 2⟫
    rwa [nn]
  · obtain ⟨s, s0, s1, h⟩ := cV
    exact ⟨s, s0, s1, fun i => m (h i)⟩
  · obtain ⟨s, s0, s1, h⟩ := cU
    exact ⟨s, s0, s1, fun i => m (h i)⟩

/-! ### Two outlines around vertices, if `C` does not have one -/

/-- If the vertex `1` is on the wrong side of the plane through `x 5`, `x 6` parallel to `34`, then there are outlines around `2` and `3`, or around `2` and `1`, with a common diagonal. -/
theorem parallel_side (F : Faces x U V) (G : Good x U V) (q : 0 ≤ br (x 5) (x 6) (x 4) (x 2 - x 6)) (t : 0 ≤ br (x 5) (x 6) (x 3) (x 1 - x 6)) (nC : ¬ ∃ u, Cen x 3 0 5 6 u)
    (hw : ⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫ < 0) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G.rot.rot
  have DA := R.wide q
  obtain ⟨r, -, -, K⟩ := R.straight q (miss R q fun ⟨z, K⟩ => nC ⟨z, F.cen4 K⟩).2
  have z0 : ∀ X, br (x 5) (x 6) X (X - x 6) = 0 := fun X => br_self X
  have m : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos
  have CE : 0 < br (x 5) (x 6) (x 4) (x 1 - x 6) := by
    have k := side_w R.s2 (x 1 - x 6)
    linarith [mul_pos R.o2 (neg_pos.2 hw)]
  -- the order of the faces in the direction of `x 1`
  obtain ⟨m2, p2, j2⟩ := R.j2
  obtain ⟨m3, p3, j3⟩ := R.j3
  obtain ⟨m4, p4, j4⟩ := R.j4
  obtain ⟨n2, q2, k2⟩ := R.k2
  obtain ⟨n3, q3, k3⟩ := R.k3
  obtain ⟨n4, q4, k4⟩ := R.k4
  have ab := j2 (x 1 - x 6)
  have bc := j3 (x 1 - x 6)
  have cd := j4 (x 1 - x 6)
  have ab' := k2 (x 1 - x 6)
  have bc' := k3 (x 1 - x 6)
  have cd' := k4 (x 1 - x 6)
  have t2 := mul_nonneg p2.le t
  have t3 := mul_pos p3 CE
  have t4 := mul_pos p4 R.o4
  have t2' := mul_nonneg q2.le t
  have t3' := mul_pos q3 CE
  have t4' := mul_pos q4 R.o4
  have d1 := R.s4.uB
  have d1' := R.s4.vB
  have e1 := R.s5.uA
  have e1' := R.s5.vA
  rcases lt_or_ge (⟪U 4, x 1 - x 6⟫ + ⟪V 4, x 1 - x 6⟫) 0 with h | h
  · obtain ⟨r', h1, h2⟩ : ∃ r' : ℝ, max ⟪U 4, x 1 - x 6⟫ (-⟪V 0, x 1 - x 6⟫) < r' ∧ r' < min (-⟪V 4, x 1 - x 6⟫) ⟪U 0, x 1 - x 6⟫ :=
      exists_between (max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
    obtain ⟨h1, h1'⟩ := max_lt_iff.1 h1
    obtain ⟨h2, h2'⟩ := lt_min_iff.1 h2
    have K' : Cell (U 0) (U 1) (U 2) (U 3) (U 4) (V 0) (V 1) (V 2) (V 3) (V 4) (r' • (x 5 - x 6) - (x 1 - x 6)) := by
      constructor <;> rw [CentersOfABipyramid.view_inner]
      · rw [R.s4.ug]; linarith
      · rw [R.s5.ug]; linarith
      · rw [R.s1.ug]; linarith
      · rw [R.s2.ug]; linarith
      · rw [R.s3.ug]; linarith
      · rw [R.s4.vg]; linarith
      · rw [R.s5.vg]; linarith
      · rw [R.s1.vg]; linarith
      · rw [R.s2.vg]; linarith
      · rw [R.s3.vg]; linarith
    -- the outlines `1 5 3 6` and `0 5 2 6`
    refine isLocallyRupert_of (F.cen2 K) (F.cen1 K') (by decide) ?_ ?_ ?_ ?_ L <;> simp only [br_view]
    · rw [br_anti, br_anti (x 2) (x 0)]; exact m (neg_nonpos.2 R.o5.le) (neg_nonpos.2 DA.le)
    · rw [z0, mul_zero]
    · rw [br_anti, br_anti (x 1) (x 3)]; exact m (neg_nonpos.2 R.o4.le) (neg_nonpos.2 t)
    · rw [z0, mul_zero]
  · obtain ⟨r', h1, h2, h3, h4⟩ : ∃ r' : ℝ, ⟪U 3, x 1 - x 6⟫ < r' ∧ r' < -⟪V 3, x 1 - x 6⟫ ∧ -⟪V 4, x 1 - x 6⟫ ≤ r' ∧ r' ≤ ⟪U 4, x 1 - x 6⟫ := by
      rcases h.lt_or_eq with h | h
      · obtain ⟨r', h1, h2⟩ := exists_between (max_lt (lt_min (show ⟪U 3, x 1 - x 6⟫ < -⟪V 3, x 1 - x 6⟫ by linarith) (show ⟪U 3, x 1 - x 6⟫ < ⟪U 4, x 1 - x 6⟫ by linarith))
          (lt_min (show -⟪V 4, x 1 - x 6⟫ < -⟪V 3, x 1 - x 6⟫ by linarith) (show -⟪V 4, x 1 - x 6⟫ < ⟪U 4, x 1 - x 6⟫ by linarith)))
        obtain ⟨h1, h1'⟩ := max_lt_iff.1 h1
        obtain ⟨h2, h2'⟩ := lt_min_iff.1 h2
        exact ⟨r', h1, h2, h1'.le, h2'.le⟩
      · exact ⟨⟪U 4, x 1 - x 6⟫, by linarith, by linarith, by linarith, le_rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ³, y = (x 1 - x 6) - r' • (x 5 - x 6) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : ℝ³, g = (x 4 - x 6) - (1 / 2 : ℝ) • (x 5 - x 6) := ⟨_, rfl⟩
    have ey : ∀ n : ℝ³, ⟪n, y⟫ = ⟪n, x 1 - x 6⟫ - r' * ⟪n, x 5 - x 6⟫ := fun n => by rw [hy, inner_sub_right, real_inner_smul_right]
    have eg : ∀ n : ℝ³, ⟪n, g⟫ = ⟪n, x 4 - x 6⟫ - 1 / 2 * ⟪n, x 5 - x 6⟫ := fun n => by rw [hg, inner_sub_right, real_inner_smul_right]
    obtain ⟨δ, δ0, H⟩ := small ![-⟪U 2, y⟫, -⟪U 3, y⟫, ⟪U 0, y⟫, ⟪U 1, y⟫, -⟪V 2, y⟫, -⟪V 3, y⟫, ⟪V 0, y⟫, ⟪V 1, y⟫]
      ![-⟪U 2, g⟫, -⟪U 3, g⟫, ⟪U 0, g⟫, ⟪U 1, g⟫, -⟪V 2, g⟫, -⟪V 3, g⟫, ⟪V 0, g⟫, ⟪V 1, g⟫] (fun i => by
        fin_cases i
        · change 0 < -⟪U 2, y⟫; rw [ey, R.s1.ug]; linarith
        · change 0 < -⟪U 3, y⟫; rw [ey, R.s2.ug]; linarith
        · change 0 < ⟪U 0, y⟫; rw [ey, R.s4.ug]; linarith
        · change 0 < ⟪U 1, y⟫; rw [ey, R.s5.ug]; linarith
        · change 0 < -⟪V 2, y⟫; rw [ey, R.s1.vg]; linarith
        · change 0 < -⟪V 3, y⟫; rw [ey, R.s2.vg]; linarith
        · change 0 < ⟪V 0, y⟫; rw [ey, R.s4.vg]; linarith
        · change 0 < ⟪V 1, y⟫; rw [ey, R.s5.vg]; linarith)
    have ez : ∀ n : ℝ³, ⟪n, y + δ • g⟫ = ⟪n, y⟫ + δ * ⟪n, g⟫ := fun n => by rw [inner_add_right, real_inner_smul_right]
    have H0 : 0 < -⟪U 2, y⟫ + δ * -⟪U 2, g⟫ := H 0
    have H1 : 0 < -⟪U 3, y⟫ + δ * -⟪U 3, g⟫ := H 1
    have H2 : 0 < ⟪U 0, y⟫ + δ * ⟪U 0, g⟫ := H 2
    have H3 : 0 < ⟪U 1, y⟫ + δ * ⟪U 1, g⟫ := H 3
    have H4 : 0 < -⟪V 2, y⟫ + δ * -⟪V 2, g⟫ := H 4
    have H5 : 0 < -⟪V 3, y⟫ + δ * -⟪V 3, g⟫ := H 5
    have H6 : 0 < ⟪V 0, y⟫ + δ * ⟪V 0, g⟫ := H 6
    have H7 : 0 < ⟪V 1, y⟫ + δ * ⟪V 1, g⟫ := H 7
    have K' : Cell (U 2) (U 3) (U 4) (U 0) (U 1) (V 2) (V 3) (V 4) (V 0) (V 1) (y + δ • g) := by
      constructor <;> rw [ez]
      · linarith
      · linarith
      · rw [ey, eg, R.s3.ug, R.s3.uA]; linarith
      · exact H2
      · exact H3
      · linarith
      · linarith
      · rw [ey, eg, R.s3.vg, R.s3.vA]; linarith
      · exact H6
      · exact H7
    have bz : ∀ X, br (x 5) (x 6) X (y + δ • g) = br (x 5) (x 6) X (x 1 - x 6) + δ * br (x 5) (x 6) X (x 4 - x 6) := fun X => by
      rw [hy, hg]; simp only [br, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    -- the outlines `1 5 3 6` and `4 5 2 6`
    refine isLocallyRupert_of (F.cen2 K) (F.cen3 K').flip (by decide) ?_ ?_ ?_ ?_ L
    · rw [br_view, br_view, br_anti, br_anti (x 2) (x 4)]; exact m (neg_nonpos.2 R.o5.le) (neg_nonpos.2 q)
    · rw [br_view (x 2), z0, mul_zero]
    · rw [bz, bz, z0, mul_zero, add_zero]
      exact mul_nonneg CE.le (add_nonneg t (mul_pos δ0 R.o2).le)
    · rw [bz, bz, z0, zero_add, br_anti (x 1) (x 4), br_anti (x 2) (x 1), br_anti (x 2) (x 4)]
      exact m (by linarith [R.o5, mul_nonneg δ0.le q]) (by linarith [mul_pos δ0 CE])

/-- The view from `x 3` to the apexes, if the face `125` is hidden in one of them and `126` in the other one. -/
theorem from_corner (G : Good x U V) (t : 0 ≤ br (x 5) (x 6) (x 3) (x 1 - x 6)) :
    (0 ≤ ⟪U 1, x 3 - x 6⟫ → ∀ i, 0 ≤ ⟪U i, x 3 - x 6⟫) ∧ (0 ≤ ⟪V 1, x 3 - x 5⟫ → ∀ i, 0 ≤ ⟪V i, x 3 - x 5⟫) := by
  have R := G.rot.rot
  have BD : 0 < br (x 5) (x 6) (x 3) (x 0 - x 6) := by
    have := R.other.wide (by rwa [br_flip'])
    rwa [br_flip'] at this
  obtain ⟨m, p, j⟩ := R.j4
  obtain ⟨m', p', j'⟩ := R.j5
  obtain ⟨n, q, k⟩ := R.k4
  obtain ⟨n', q', k'⟩ := R.k5
  have e1 := j (x 3 - x 6)
  have e2 := j' (x 3 - x 6)
  have e3 := k (x 3 - x 6)
  have e4 := k' (x 3 - x 6)
  rw [br_anti] at e1 e2 e3 e4
  have sp : ∀ n : ℝ³, ⟪n, x 3 - x 5⟫ = ⟪n, x 3 - x 6⟫ - ⟪n, x 5 - x 6⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  constructor
  · intro h
    have h0 : 0 ≤ ⟪U 0, x 3 - x 6⟫ := by linarith [mul_nonneg p'.le t]
    exact all5 h0 h (by rw [R.s1.uB]; exact zero_le_one) (by rw [R.s2.uA]; exact zero_le_one) (by linarith [mul_pos p BD])
  · intro h
    rw [sp, R.s5.vg] at h
    have h0 : 0 ≤ ⟪V 0, x 3 - x 6⟫ + 1 := by linarith [mul_nonneg q'.le t]
    exact all5 (by rw [sp, R.s4.vg]; linarith) (by rw [sp, R.s5.vg]; exact h) (by rw [sp, R.s1.vg, R.s1.vB]; norm_num) (by rw [sp, R.s2.vg, R.s2.vA]; norm_num)
      (by rw [sp, R.s3.vg]; linarith [mul_pos q BD])

/-! ### The views from two neighboring vertices to the two apexes -/

/-- The outline `0 1 2 6` near the view from `x 1` to `x 5`, and the outline `1 5 3 6` near the view from `x 2` to `x 6`. -/
theorem spokes (F : Faces x U V) (G : Good x U V) (h : 0 ≤ br (x 5) (x 6) (x 1) (x 3 - x 6)) (c0 : ⟪U 0, x 2 - x 6⟫ ≤ 0) (c3 : ⟪U 3, x 2 - x 6⟫ ≤ 0)
    (b2 : ⟪V 2, x 1 - x 5⟫ < 0) (b4 : ⟪V 4, x 1 - x 5⟫ < 0) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G
  have c4 : ⟪U 4, x 2 - x 6⟫ ≤ 0 := by
    obtain ⟨m, p, j⟩ := R.j5
    obtain ⟨m', p', j'⟩ := R.j1
    rcases not_between R with k | k
    · linarith [j (x 2 - x 6), mul_nonneg p.le (neg_nonneg.2 k)]
    · linarith [j' (x 2 - x 6), mul_nonneg p'.le k]
  have b3 : ⟪V 3, x 1 - x 5⟫ < 0 := by
    have f : ∀ X, br (x 5) (x 6) X (x 1 - x 5) = br (x 5) (x 6) X (x 1 - x 6) := fun X => by simp only [br, det3, PiLp.sub_apply]; ring
    obtain ⟨m, p, j⟩ := R.k4
    obtain ⟨m', p', j'⟩ := R.k5
    rcases not_between R.rot.rot.rot.rot with k | k
    · linarith [j (x 1 - x 5), f (x 3), mul_nonneg p.le (neg_nonneg.2 k), congrArg (m * ·) (f (x 3))]
    · linarith [j' (x 1 - x 5), mul_nonneg p'.le k, congrArg (m' * ·) (f (x 4))]
  have sp : ∀ n X : ℝ³, ⟪n, X - x 5⟫ = ⟪n, X - x 6⟫ - ⟪n, x 5 - x 6⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [sp, R.s3.vg] at b2
  rw [sp, R.s4.vg] at b3
  rw [sp, R.s5.vg] at b4
  -- the first view
  obtain ⟨ε, ε0, H⟩ := small (ι := Fin 5) ![1, 1, -(⟪V 2, x 1 - x 6⟫ + 1), -(⟪V 3, x 1 - x 6⟫ + 1), -(⟪V 4, x 1 - x 6⟫ + 1)]
    ![1 + ⟪V 0, x 3 - x 6⟫, 1 + ⟪V 1, x 3 - x 6⟫, -1, -1, -(1 + ⟪V 4, x 3 - x 6⟫)] (fun i => by
      fin_cases i
      · exact one_pos
      · exact one_pos
      · change 0 < -(⟪V 2, x 1 - x 6⟫ + 1); linarith
      · change 0 < -(⟪V 3, x 1 - x 6⟫ + 1); linarith
      · change 0 < -(⟪V 4, x 1 - x 6⟫ + 1); linarith)
  have H0 : 0 < 1 + ε * (1 + ⟪V 0, x 3 - x 6⟫) := H 0
  have H1 : 0 < 1 + ε * (1 + ⟪V 1, x 3 - x 6⟫) := H 1
  have H2 : 0 < -(⟪V 2, x 1 - x 6⟫ + 1) + ε * -1 := H 2
  have H4 : 0 < -(⟪V 4, x 1 - x 6⟫ + 1) + ε * -(1 + ⟪V 4, x 3 - x 6⟫) := H 4
  clear H
  obtain ⟨v, hv⟩ : ∃ v : ℝ³, v = (x 5 - x 1) + ε • (x 5 - x 3) := ⟨_, rfl⟩
  have ev : ∀ n : ℝ³, ⟪n, v⟫ = (⟪n, x 5 - x 6⟫ - ⟪n, x 1 - x 6⟫) + ε * (⟪n, x 5 - x 6⟫ - ⟪n, x 3 - x 6⟫) := fun n => by
    rw [hv, inner_add_right, real_inner_smul_right, ← inner_sub_right, ← inner_sub_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have a0 : 0 < ⟪U 0, v⟫ := by rw [ev, R.s1.ug, R.s1.uB]; linarith [mul_pos ε0 (sub_pos.2 R.s1.uD)]
  have a1 : 0 < ⟪U 1, v⟫ := by rw [ev, R.s2.ug, R.s2.uA]; linarith [mul_pos ε0 (sub_pos.2 R.s2.uC)]
  have a0' : ⟪V 0, v⟫ < 0 := by rw [ev, R.s1.vg, R.s1.vB]; linarith
  have a1' : ⟪V 1, v⟫ < 0 := by rw [ev, R.s2.vg, R.s2.vA]; linarith
  have a2' : 0 < ⟪V 2, v⟫ := by rw [ev, R.s3.vg, R.s3.vB]; linarith
  have a4' : 0 < ⟪V 4, v⟫ := by rw [ev, R.s5.vg]; linarith
  have O : HasOutline x v ![0, 1, 2, 6] := ⟨by intro h; rw [h, inner_zero_right] at a0; exact a0.false,
    all4 (sd F.a0 F.b0 (mul_neg_of_pos_of_neg a0 a0')) (sd F.a1 F.b1 (mul_neg_of_pos_of_neg a1 a1')) (sd F.b1 F.b2 (mul_neg_of_neg_of_pos a1' a2'))
      (sd F.b4 F.b0 (mul_neg_of_pos_of_neg a4' a0'))⟩
  have inj : Function.Injective (![0, 1, 2, 6] : Fin 4 → Fin 7) := by decide
  have inj' : Function.Injective (![1, 5, 3, 6] : Fin 4 → Fin 7) := by decide
  -- the turns of the first outline
  obtain ⟨σ, hσ⟩ := PentagonOutline.turns_of_outline (k := 3) (by omega) inj O
  have pos := PairOfOutlines.turn_pos (k := 1) inj hσ
  have f : ∀ z, det3 (x 0 - x 6) (x 1 - x 0) z = -(br (x 5) (x 6) (x 0) (x 1 - x 6) * ⟪V 0, z⟫) := fun z => by
    have e : det3 (x 0 - x 6) (x 1 - x 0) z = det3 (x 0 - x 6) (x 1 - x 6) z := by simp only [det3, PiLp.sub_apply]; ring
    have k := br_inner (P := x 5) (Q := x 6) (V 0) (x 0) (x 1) z
    rw [R.s1.vA, R.s1.vB, R.s1.vg] at k
    rw [e]; linarith
  have w3 : 0 < det3 (x 0 - x 6) (x 1 - x 0) (x 2 - x 6) := by rw [f]; linarith [mul_pos R.o1 (neg_pos.2 R.s1.vC)]
  have σ0 : 0 < σ := by
    have p3 : 0 < σ * det3 (x 0 - x 6) (x 1 - x 0) v := pos 3
    refine pos_of_mul_pos_left p3 (le_of_lt ?_)
    rw [f]; linarith [mul_pos R.o1 (neg_pos.2 a0')]
  have key : ∀ i, 0 ≤ PairOfOutlines.turn x (k := 1) ![0, 1, 2, 6] i (x 2 - x 6) := all4
    (by change 0 ≤ det3 (x 1 - x 0) (x 2 - x 1) (x 2 - x 6)
        have : det3 (x 1 - x 0) (x 2 - x 1) (x 2 - x 6) = det3 (x 0 - x 6) (x 1 - x 0) (x 2 - x 6) := by simp only [det3, PiLp.sub_apply]; ring
        rw [this]; exact w3.le)
    (by change 0 ≤ det3 (x 2 - x 1) (x 6 - x 2) (x 2 - x 6)
        have : det3 (x 2 - x 1) (x 6 - x 2) (x 2 - x 6) = 0 := by simp only [det3, PiLp.sub_apply]; ring
        exact this.ge)
    (by change 0 ≤ det3 (x 6 - x 2) (x 0 - x 6) (x 2 - x 6)
        have : det3 (x 6 - x 2) (x 0 - x 6) (x 2 - x 6) = 0 := by simp only [det3, PiLp.sub_apply]; ring
        exact this.ge) w3.le
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 1 1 x ![0, 1, 2, 6] ![1, 5, 3, 6] v (x 2 - x 6) inj inj' O
    (fun i => mul_nonneg (pos_of_mul_pos_right (pos i) σ0.le).le (key i)) (by intro h; have := R.s3.uA; rw [h, inner_zero_right] at this; linarith) ?_ L
  -- the second view
  have g : ∀ n : ℝ³, ⟪n, x 6 - x 5⟫ = -⟪n, x 5 - x 6⟫ := fun n => by rw [← inner_neg_right, neg_sub]
  refine near ![-U 0, U 1, U 2, -U 3, -V 0, V 1, V 2, -V 3] (x 2 - x 6) (x 6 - x 5) (fun i => ?_) fun w' h' => ?_
  · have z : ∀ {n : ℝ³}, ⟪n, x 5 - x 6⟫ = 1 → ⟪n, x 2 - x 6⟫ ≤ 0 → 0 < ⟪-n, x 2 - x 6⟫ ∨ ⟪-n, x 2 - x 6⟫ = 0 ∧ 0 < ⟪-n, x 6 - x 5⟫ := fun h h' => by
      rw [inner_neg_left, inner_neg_left, g, h]
      rcases h'.lt_or_eq with h' | h'
      · exact .inl (by linarith)
      · exact .inr ⟨by rw [h', neg_zero], by norm_num⟩
    fin_cases i
    · exact z R.s1.ug c0
    · exact .inl (by change 0 < ⟪U 1, x 2 - x 6⟫; rw [R.s2.uB]; exact one_pos)
    · exact .inl (by change 0 < ⟪U 2, x 2 - x 6⟫; rw [R.s3.uA]; exact one_pos)
    · exact z R.s4.ug c3
    · exact .inl (by change 0 < ⟪-V 0, x 2 - x 6⟫; rw [inner_neg_left]; exact neg_pos.2 R.s1.vC)
    · exact .inr ⟨R.s2.vB, by change 0 < ⟪V 1, x 6 - x 5⟫; rw [g, R.s2.vg]; norm_num⟩
    · exact .inr ⟨R.s3.vA, by change 0 < ⟪V 2, x 6 - x 5⟫; rw [g, R.s3.vg]; norm_num⟩
    · exact .inl (by change 0 < ⟪-V 3, x 2 - x 6⟫; rw [inner_neg_left]; exact neg_pos.2 R.s4.vE)
  · have n : ∀ {n : ℝ³}, 0 < ⟪-n, w'⟫ → ⟪n, w'⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
    have h0 : ⟪U 0, w'⟫ < 0 := n (h' 0)
    have h1 : 0 < ⟪U 1, w'⟫ := h' 1
    have h2 : 0 < ⟪U 2, w'⟫ := h' 2
    have h3 : ⟪U 3, w'⟫ < 0 := n (h' 3)
    have h4 : ⟪V 0, w'⟫ < 0 := n (h' 4)
    have h5 : 0 < ⟪V 1, w'⟫ := h' 5
    have h6 : 0 < ⟪V 2, w'⟫ := h' 6
    have h7 : ⟪V 3, w'⟫ < 0 := n (h' 7)
    have O' : HasOutline x w' ![1, 5, 3, 6] := ⟨by intro h; rw [h, inner_zero_right] at h1; exact h1.false,
      all4 (sd F.a0 F.a1 (mul_neg_of_neg_of_pos h0 h1)) (sd F.a2 F.a3 (mul_neg_of_pos_of_neg h2 h3))
        (sd F.b2 F.b3 (mul_neg_of_pos_of_neg h6 h7)) (sd F.b0 F.b1 (mul_neg_of_neg_of_pos h4 h5))⟩
    refine ⟨O', ?_⟩
    obtain ⟨σ, hσ⟩ := PentagonOutline.turns_of_outline (k := 3) (by omega) inj' O'
    have pos := PairOfOutlines.turn_pos (k := 1) inj' hσ
    have f3 : ∀ z, det3 (x 1 - x 6) (x 5 - x 1) z = -br (x 5) (x 6) (x 1) z := fun z => by simp only [br, det3, PiLp.sub_apply]; ring
    have f1 : ∀ z, det3 (x 3 - x 5) (x 6 - x 3) z = br (x 5) (x 6) (x 3) z := fun z => by simp only [br, det3, PiLp.sub_apply]; ring
    have f2 : ∀ z, det3 (x 6 - x 3) (x 1 - x 6) z = det3 (x 3 - x 5) (x 6 - x 3) z + det3 (x 1 - x 6) (x 5 - x 1) z - det3 (x 5 - x 1) (x 3 - x 5) z := fun z => by
      simp only [det3, PiLp.sub_apply]; ring
    have f0 : det3 (x 5 - x 1) (x 3 - x 5) v = 0 := by
      rw [hv]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have gv : ∀ X, br (x 5) (x 6) X v = -br (x 5) (x 6) X (x 1 - x 6) - ε * br (x 5) (x 6) X (x 3 - x 6) := fun X => by
      rw [hv]; simp only [br, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have g3 : 0 ≤ det3 (x 1 - x 6) (x 5 - x 1) v := by
      rw [f3, gv, br_self]; linarith [mul_nonneg ε0.le h]
    have g1 : 0 ≤ det3 (x 3 - x 5) (x 6 - x 3) v := by
      rw [f1, gv, br_self, br_anti (x 3) (x 1)]; linarith
    have σ0 : σ < 0 := by
      have p3 : 0 < σ * det3 (x 1 - x 6) (x 5 - x 1) w' := pos 3
      refine neg_of_mul_pos_left p3 (le_of_lt ?_)
      rw [f3]
      obtain ⟨m, p, j⟩ := R.j2
      by_contra! k
      linarith [j w', mul_nonneg p.le (show 0 ≤ -br (x 5) (x 6) (x 1) w' by linarith)]
    have key : ∀ i, 0 ≤ PairOfOutlines.turn x (k := 1) ![1, 5, 3, 6] i v := all4 f0.ge g1 (by
      change 0 ≤ det3 (x 6 - x 3) (x 1 - x 6) v
      rw [f2, f0]; linarith) g3
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos (key i) (neg_of_mul_pos_right (pos i) σ0.le).le

/-! ### The theorems -/

theorem sm {n y : ℝ³} {r : ℝ} : ⟪r • n, y⟫ = r * ⟪n, y⟫ := real_inner_smul_left n y r

theorem pos_sm {n y : ℝ³} {r : ℝ} (h : 0 < r) (h' : 0 < ⟪n, y⟫) : 0 < ⟪r • n, y⟫ := by rw [sm]; exact mul_pos h h'

theorem nonneg_sm {n y : ℝ³} {r : ℝ} (h : 0 < r) (h' : 0 ≤ ⟪n, y⟫) : 0 ≤ ⟪r • n, y⟫ := by rw [sm]; exact mul_nonneg h.le h'

theorem O_neg (k i : Fin 7) : O (fun i => -x i) k i = -O x k i := by simp only [O, det3, PiLp.sub_apply, PiLp.neg_apply]; ring

theorem _root_.MinimalityExtra.bipyramidWithViewsToBothApexesIsLocallyRupert : BipyramidWithViewsToBothApexesIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h c0 c3 d2 d4 L
  refine normalize (H := fun x U V => 0 ≤ O x 1 2 * O x 1 3 ∧ (0 ≤ ⟪U 0, x 6 - x 2⟫ ∧ 0 ≤ ⟪U 3, x 6 - x 2⟫) ∧ 0 < ⟪V 2, x 5 - x 1⟫ ∧ 0 < ⟪V 4, x 5 - x 1⟫)
    (fun s0 t0 ⟨h, ⟨c0, c3⟩, d2, d4⟩ => ⟨h, ⟨nonneg_sm (s0 0) c0, nonneg_sm (s0 3) c3⟩, pos_sm (t0 2) d2, pos_sm (t0 4) d4⟩)
    (fun {x U V} ⟨h, ⟨c0, c3⟩, d2, d4⟩ => ⟨by rw [O_neg, O_neg, neg_mul_neg]; exact h, ⟨by rw [nn]; exact c0, by rw [nn]; exact c3⟩, by rw [nn]; exact d2, by rw [nn]; exact d4⟩)
    (fun {x U V} F G ⟨h, ⟨c0, c3⟩, d2, d4⟩ L => ?_) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨h, ⟨c0, c3⟩, d2, d4⟩ L
  have r : ∀ n X Y : ℝ³, ⟪n, X - Y⟫ = -⟪n, Y - X⟫ := fun n X Y => by rw [← inner_neg_right, neg_sub]
  refine spokes F G ?_ (by rw [r]; linarith) (by rw [r]; linarith) (by rw [r]; linarith) (by rw [r]; linarith) L
  rw [O, O, o_eq, o_eq, neg_mul_neg] at h
  exact nonneg_of_mul_nonneg_right h G.o2

/-- A point of the edge `23`. -/
theorem seg {W : Fin 5 → ℝ³} {X : ℝ³} (h : ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪W i, X - T⟫ ≤ 0) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i, 0 ≤ ⟪W i, (1 - s) • x 2 + s • x 3 - X⟫ := by
  obtain ⟨T, hT, h⟩ := h
  rw [segment_eq_image] at hT
  obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hT
  exact ⟨s, s0, s1, fun i => by have := h i; rw [← neg_sub, inner_neg_right] at this; exact neg_nonpos.1 this⟩

theorem seg_neg {W : Fin 5 → ℝ³} {X : ℝ³} (h : ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪W i, X - T⟫ ≤ 0) : ∃ T ∈ segment ℝ (-x 2) (-x 3), ∀ i, ⟪-W i, -X - T⟫ ≤ 0 := by
  obtain ⟨T, ⟨p, q, hp, hq, pq, rfl⟩, h⟩ := h
  exact ⟨-(p • x 2 + q • x 3), ⟨p, q, hp, hq, pq, by module⟩, fun i => by rw [nn]; exact h i⟩

theorem seg_smul {W : Fin 5 → ℝ³} {X : ℝ³} {t : Fin 5 → ℝ} (t0 : ∀ i, 0 < t i) (h : ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪W i, X - T⟫ ≤ 0) : ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪t i • W i, X - T⟫ ≤ 0 := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, hT, fun i => by rw [sm]; exact mul_nonpos_of_nonneg_of_nonpos (t0 i).le (h i)⟩

theorem _root_.MinimalityExtra.bipyramidWithAnOutlineAroundASideIsLocallyRupert : BipyramidWithAnOutlineAroundASideIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 u h1 h2 h3 h4 h5 h6 h7 h8 L
  refine normalize (H := fun x U V => ∃ u, (⟪U 3, u⟫ = 0 ∧ ⟪U 1, u⟫ = 0 ∧ ⟪U 2, u⟫ < 0 ∧ ⟪V 2, u⟫ ≤ 0 ∧ 0 < ⟪V 3, u⟫ ∧ 0 < ⟪V 1, u⟫) ∧
      0 < det3 (x 4 - x 3) (x 0 - x 4) u * det3 (x 0 - x 4) (x 1 - x 0) u ∧ ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪V i, x 5 - T⟫ ≤ 0)
    (fun s0 t0 ⟨u, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ => ⟨u, ⟨by rw [sm, h1, mul_zero], by rw [sm, h2, mul_zero], by rw [sm]; exact mul_neg_of_pos_of_neg (s0 2) h3,
      by rw [sm]; exact mul_nonpos_of_nonneg_of_nonpos (t0 2).le h4, pos_sm (t0 3) h5, pos_sm (t0 1) h6⟩, h7, seg_smul t0 h8⟩)
    (fun {x U V} ⟨u, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ => ⟨-u, ⟨by rwa [inner_neg_neg], by rwa [inner_neg_neg], by rwa [inner_neg_neg], by rwa [inner_neg_neg], by rwa [inner_neg_neg],
      by rwa [inner_neg_neg]⟩, by
        have e : ∀ X Y Z : ℝ³, det3 (-X - -Y) (-Z - -X) (-u) = -det3 (X - Y) (Z - X) u := fun X Y Z => by simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
        rw [e, e, neg_mul_neg]; exact h7, seg_neg h8⟩)
    (fun {x U V} F G ⟨u, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ L => ?_) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨u, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ L
  have R := G.rot.rot
  obtain ⟨s, s0, s1, ch⟩ := seg h8
  obtain ⟨kA, sA, hA⟩ := arm_of R.j1 R.k1
  obtain ⟨kB, sB, hB⟩ := arm_of R.j2 R.k2
  obtain ⟨kC, sC, hC⟩ := arm_of R.j3 R.k3
  obtain ⟨kD, sD, hD⟩ := arm_of R.j4 R.k4
  obtain ⟨kE, sE, hE⟩ := arm_of R.j5 R.k5
  refine single F G hA hB hC hD hE h1 h2 h3 h4 h5 h6 ?_ s0 s1 ch L
  obtain ⟨-, ⟨-, -, tC, -⟩, -⟩ := turns R hA hB hC hD hE h1 h2 h3 h5 h6
  obtain ⟨κ, κ0, e⟩ := turn_eq R.s2 R.s3 hC R.o3
  obtain ⟨μ, μ0, e'⟩ := turn_eq R.s3 R.s4 hD R.o4
  rw [e, e'] at h7
  exact neg_of_mul_neg_right (neg_of_mul_pos_right h7 (mul_neg_of_pos_of_neg κ0 tC).le) μ0.le

/-- The side of the plane parallel to the edge `34`. -/
theorem _root_.MinimalityExtra.OneBalancedVertex.Good.side_iff (G : Good x U V) :
    0 ≤ det3 (x 5 - x 6) (x 3 - x 4) (x 1 - x 6) * det3 (x 5 - x 6) (x 3 - x 4) (x 3 - x 6) ↔ 0 ≤ ⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫ := by
  have R := G.rot.rot
  have e : ∀ z, det3 (x 5 - x 6) (x 3 - x 4) z = br (x 5) (x 6) (x 3) (x 4 - x 6) * (⟪U 3, z⟫ + ⟪V 3, z⟫) := fun z => by
    rw [side_w R.s2]; simp only [br, det3, PiLp.sub_apply]; ring
  rw [e, e, R.s2.uA, R.s2.vA, add_zero, mul_one]
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h R.o2) R.o2
  · intro h
    exact mul_nonneg (mul_nonneg R.o2.le h) R.o2.le

theorem _root_.MinimalityExtra.bipyramidWithTwoOutlinesAroundASideIsLocallyRupert : BipyramidWithTwoOutlinesAroundASideIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hw h1 h2 cU cV L
  refine normalize (H := fun x U V => 0 ≤ det3 (x 5 - x 6) (x 3 - x 4) (x 1 - x 6) * det3 (x 5 - x 6) (x 3 - x 4) (x 3 - x 6) ∧ (0 < ⟪U 3, x 1 - x 2⟫ ∧ 0 < ⟪V 3, x 1 - x 2⟫) ∧
      (∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪U i, x 6 - T⟫ ≤ 0) ∧ ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪V i, x 5 - T⟫ ≤ 0)
    (fun s0 t0 ⟨hw, ⟨h1, h2⟩, cU, cV⟩ => ⟨hw, ⟨pos_sm (s0 3) h1, pos_sm (t0 3) h2⟩, seg_smul s0 cU, seg_smul t0 cV⟩)
    (fun {x U V} ⟨hw, ⟨h1, h2⟩, cU, cV⟩ => ⟨by
      have e : ∀ X : ℝ³, det3 (-x 5 - -x 6) (-x 3 - -x 4) (-X - -x 6) = -det3 (x 5 - x 6) (x 3 - x 4) (X - x 6) := fun X => by simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      rw [e, e, neg_mul_neg]; exact hw, ⟨by rw [nn]; exact h1, by rw [nn]; exact h2⟩, seg_neg cU, seg_neg cV⟩)
    (fun {x U V} F G ⟨hw, ⟨h1, h2⟩, cU, cV⟩ L => both F G (G.side_iff.1 hw) h1 h2 (seg cU) (seg cV) L) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨hw, ⟨h1, h2⟩, cU, cV⟩ L

theorem side_neg {v : ℝ³} {p q : Fin 7} (h : Side (fun i => -x i) v p q) : Side x v p q := by
  obtain ⟨m, h1, h2, h3⟩ := h
  have e : ∀ X Y : ℝ³, ⟪-m, X - Y⟫ = ⟪m, -X - -Y⟫ := fun X Y => by rw [← nn m (-X) (-Y), neg_neg, neg_neg]
  exact ⟨-m, by rw [inner_neg_left, h1, neg_zero], by rw [e]; exact h2, fun j a b => by rw [e]; exact h3 j a b⟩

theorem _root_.MinimalityExtra.bipyramidWithTwoWideAnglesAndOutlinesAroundASideIsLocallyRupert : BipyramidWithTwoWideAnglesAndOutlinesAroundASideIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o o1 o4 nC h1 h2 cU cV L
  refine normalize (H := fun x U V => (O x 1 2 * O x 1 3 ≤ 0 ∧ O x 4 3 * O x 4 2 ≤ 0 ∧ ¬ ∃ u, Cen x 3 0 5 6 u) ∧ (0 < ⟪U 3, x 1 - x 2⟫ ∧ 0 < ⟪V 3, x 1 - x 2⟫) ∧
      (∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪U i, x 6 - T⟫ ≤ 0) ∧ ∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪V i, x 5 - T⟫ ≤ 0)
    (fun s0 t0 ⟨hw, ⟨h1, h2⟩, cU, cV⟩ => ⟨hw, ⟨pos_sm (s0 3) h1, pos_sm (t0 3) h2⟩, seg_smul s0 cU, seg_smul t0 cV⟩)
    (fun {x U V} ⟨⟨o1, o4, nC⟩, ⟨h1, h2⟩, cU, cV⟩ => ⟨⟨by rw [O_neg, O_neg, neg_mul_neg]; exact o1, by rw [O_neg, O_neg, neg_mul_neg]; exact o4,
      fun ⟨u, C⟩ => nC ⟨u, C.u0, side_neg C.bp, side_neg C.dp, side_neg C.bq, side_neg C.dq⟩⟩, ⟨by rw [nn]; exact h1, by rw [nn]; exact h2⟩, seg_neg cU, seg_neg cV⟩)
    (fun {x U V} F G ⟨⟨o1, o4, nC⟩, ⟨h1, h2⟩, cU, cV⟩ L => ?_) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨⟨o1, o4, fun ⟨u, C⟩ => nC ⟨u, outline_of C⟩⟩, ⟨h1, h2⟩, cU, cV⟩ L
  rcases lt_or_ge (⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫) 0 with hw | hw
  · exact parallel_side F G (Good.bad G.o4 o4) (Good.bad' G.o2 o1) nC hw L
  · exact both F G hw h1 h2 (seg cU) (seg cV) L

theorem _root_.MinimalityExtra.bipyramidWithFourViewsFromASideToTheApexesIsLocallyRupert : BipyramidWithFourViewsFromASideToTheApexesIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o o1 o4 nC c1 d1 c3 d3 L
  refine normalize (H := fun x U V => (O x 1 2 * O x 1 3 ≤ 0 ∧ O x 4 3 * O x 4 2 ≤ 0 ∧ ¬ ∃ u, Cen x 3 0 5 6 u) ∧ (0 ≤ ⟪U 1, x 3 - x 6⟫ ∧ 0 ≤ ⟪V 1, x 3 - x 5⟫) ∧ 0 ≤ ⟪U 3, x 6 - x 2⟫ ∧ 0 ≤ ⟪V 3, x 5 - x 2⟫)
    (fun s0 t0 ⟨h, ⟨c1, d1⟩, c3, d3⟩ => ⟨h, ⟨nonneg_sm (s0 1) c1, nonneg_sm (t0 1) d1⟩, nonneg_sm (s0 3) c3, nonneg_sm (t0 3) d3⟩)
    (fun {x U V} ⟨⟨o1, o4, nC⟩, ⟨c1, d1⟩, c3, d3⟩ => ⟨⟨by rw [O_neg, O_neg, neg_mul_neg]; exact o1, by rw [O_neg, O_neg, neg_mul_neg]; exact o4,
      fun ⟨u, C⟩ => nC ⟨u, C.u0, side_neg C.bp, side_neg C.dp, side_neg C.bq, side_neg C.dq⟩⟩, ⟨by rw [nn]; exact c1, by rw [nn]; exact d1⟩, by rw [nn]; exact c3, by rw [nn]; exact d3⟩)
    (fun {x U V} F G ⟨⟨o1, o4, nC⟩, ⟨c1, d1⟩, c3, d3⟩ L => ?_) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
    ⟨⟨o1, o4, fun ⟨u, C⟩ => nC ⟨u, outline_of C⟩⟩, ⟨by rw [← neg_sub, inner_neg_right]; exact neg_nonneg.2 c1, by rw [← neg_sub, inner_neg_right]; exact neg_nonneg.2 d1⟩, c3, d3⟩ L
  have R := G.rot.rot
  have t := Good.bad' G.o2 o1
  rcases lt_or_ge (⟪U 3, x 1 - x 6⟫ + ⟪V 3, x 1 - x 6⟫) 0 with hw | hw
  · exact parallel_side F G (Good.bad G.o4 o4) t nC hw L
  have sp : ∀ n X Y : ℝ³, ⟪n, X - Y⟫ = ⟪n, X - x 6⟫ - ⟪n, Y - x 6⟫ := fun n X Y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [sp, sub_self, inner_zero_right] at c3
  rw [sp, R.s2.vg] at d3
  obtain ⟨hU, hV⟩ := from_corner G t
  have e : ∀ X : ℝ³, (1 - (1 : ℝ)) • x 2 + (1 : ℝ) • x 3 - X = x 3 - X := fun X => by module
  exact both F G hw (by rw [sp]; linarith [R.s2.vD]) (by rw [sp]; linarith [R.s2.uD]) ⟨1, zero_le_one, le_rfl, fun i => by rw [e]; exact hU c1 i⟩
    ⟨1, zero_le_one, le_rfl, fun i => by rw [e]; exact hV d1 i⟩ L

theorem _root_.MinimalityExtra.bipyramidWithTwoWideAnglesIsLocallyRupert : BipyramidWithTwoWideAnglesIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 hn h L
  have F : Faces x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
  have c : ∀ {p q : Fin 7}, (∃ u, Cen x p q 5 6 u) ↔ ∃ u, HasOutline x u ![p, 5, q, 6] := ⟨fun ⟨u, C⟩ => ⟨u, outline_of C⟩, fun ⟨u, C⟩ => ⟨u, CentersOfABipyramid.cen_of C⟩⟩
  simp only [← c] at hn h
  rcases h with h | h | h | h
  on_goal 4 => exact isLocallyRupert_of_missing F h1 h4 h.1 h.2 L
  all_goals
    by_cases n4 : ∃ u, Cen x 3 0 5 6 u
    · have n1 : ¬ ∃ u, Cen x 0 2 5 6 u := fun k => hn ⟨k, n4⟩
      have b : ∀ {p q : Fin 7}, (∃ u, Cen (fun i => x (CentersOfABipyramid.ρ i)) p q 5 6 u) → ∃ u, Cen x (CentersOfABipyramid.ρ q) (CentersOfABipyramid.ρ p) 5 6 u := fun ⟨u, C⟩ => ⟨u, (back ρρ ρρ C).flip⟩
      refine of_mirror L (F.mirror.finish h4 h1 (fun h => n1 (b h)) ?_ L)
      first
        | exact .inl (h.imp fun u C => Cen.comp (σ := CentersOfABipyramid.ρ) (b := 4) (d := 1) (p := 5) (q := 6) CentersOfABipyramid.ρ_inj C.flip)
        | exact .inr (.inr fun k => h (b k))
        | exact .inr (.inl fun k => h (b k))
    · refine F.finish h1 h4 n4 ?_ L
      first
        | exact .inl h
        | exact .inr (.inl h)
        | exact .inr (.inr h)

/-! ### Examples -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- The hypotheses of `BipyramidWithViewsToBothApexesIsLocallyRupert` hold for this solid. -/
noncomputable def exS : Fin 7 → ℝ³ :=
  ![!₂[-1, -2, 1], !₂[2, -1, 2], !₂[1, 1, -2], !₂[-2, 2, -1], !₂[-2, 0, 0], !₂[0, 0, 2], !₂[0, 0, -2]]

/-- The outer normals of `exS` at the apex `5`. -/
noncomputable def exSU : Fin 5 → ℝ³ := ![!₂[-1, -2, 5], !₂[4, 8, 3], !₂[5, 11, 4], !₂[-2, 1, 2], !₂[-1, 0, 1]]

/-- The outer normals of `exS` at the apex `6`. -/
noncomputable def exSV : Fin 5 → ℝ³ := ![!₂[1, -2, -1], !₂[4, -4, -3], !₂[-1, 1, -4], !₂[-2, -1, -2], !₂[-1, -1, -1]]

theorem exS_faces : Faces exS exSU exSV := by
  refine ⟨outer_of 10 ?_, outer_of 6 ?_, outer_of 8 ?_, outer_of 4 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 6 ?_, outer_of 8 ?_, outer_of 4 ?_, outer_of 2 ?_⟩ <;> simp only [exSU, exSV] <;> face exS

theorem exS_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exS i)) := by
  have F := exS_faces
  refine bipyramidWithViewsToBothApexesIsLocallyRupert exS exSU exSV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ ?_ ?_ ?_ L <;>
    simp [exS, exSU, exSV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The hypotheses of `BipyramidWithAnOutlineAroundASideIsLocallyRupert` hold for this solid. -/
noncomputable def exO : Fin 7 → ℝ³ :=
  ![!₂[-1, 2, 1], !₂[-2, 0, 2], !₂[-2, -1, 2], !₂[2, 0, -2], !₂[0, 2, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- The outer normals of `exO` at the apex `5`. -/
noncomputable def exOU : Fin 5 → ℝ³ := ![!₂[2, 1, 4], !₂[1, 0, 2], !₂[3, -4, 2], !₂[3, 1, 2], !₂[2, 1, 2]]

/-- The outer normals of `exO` at the apex `6`. -/
noncomputable def exOV : Fin 5 → ℝ³ := ![!₂[-6, 1, -4], !₂[-3, 0, -2], !₂[-1, -4, -2], !₂[-1, 1, -2], !₂[-2, 1, -2]]

theorem exO_faces : Faces exO exOU exOV := by
  refine ⟨outer_of 4 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 4 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_⟩ <;> simp only [exOU, exOV] <;> face exO

theorem exO_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exO i)) := by
  have F := exO_faces
  refine bipyramidWithAnOutlineAroundASideIsLocallyRupert exO exOU exOV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 !₂[-2, 4, 1] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨exO 3, right_mem_segment ℝ _ _, fun i => ?_⟩ L
  on_goal 8 => fin_cases i
  all_goals simp [exO, exOU, exOV, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The hypotheses of `BipyramidWithTwoOutlinesAroundASideIsLocallyRupert`, `BipyramidWithTwoWideAnglesAndOutlinesAroundASideIsLocallyRupert` and `BipyramidWithFourViewsFromASideToTheApexesIsLocallyRupert` hold for this solid. -/
noncomputable def exW : Fin 7 → ℝ³ :=
  ![!₂[2, 1, 0], !₂[2, 2, -1], !₂[-1, 2, -1], !₂[0, -2, 1], !₂[1, -1, 1], !₂[0, 0, 2], !₂[0, 0, -2]]

/-- The outer normals of `exW` at the apex `5`. -/
noncomputable def exWU : Fin 5 → ℝ³ := ![!₂[1, 2, 2], !₂[0, 3, 2], !₂[-8, -1, 2], !₂[1, -1, 2], !₂[1, 0, 1]]

/-- The outer normals of `exW` at the apex `6`. -/
noncomputable def exWV : Fin 5 → ℝ³ := ![!₂[3, -2, -2], !₂[0, 1, -2], !₂[-8, -3, -2], !₂[3, -3, -2], !₂[5, -4, -3]]

theorem exW_faces : Faces exW exWU exWV := by
  refine ⟨outer_of 4 ?_, outer_of 4 ?_, outer_of 4 ?_, outer_of 4 ?_, outer_of 2 ?_, outer_of 4 ?_, outer_of 4 ?_, outer_of 4 ?_, outer_of 4 ?_, outer_of 6 ?_⟩ <;> simp only [exWU, exWV] <;> face exW

theorem exW_no4 : ¬ ∃ u, HasOutline exW u ![3, 5, 0, 6] := fun ⟨_, C⟩ => by
  obtain ⟨v, K⟩ := exW_faces.cell4 (CentersOfABipyramid.cen_of C)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K
  simp [exWU, exWV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linarith

theorem exW_pointU : ∃ T ∈ segment ℝ (exW 2) (exW 3), ∀ i, ⟪exWU i, exW 6 - T⟫ ≤ 0 :=
  ⟨exW 3, right_mem_segment ℝ _ _, fun i => by fin_cases i <;> simp [exW, exWU, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩

theorem exW_pointV : ∃ T ∈ segment ℝ (exW 2) (exW 3), ∀ i, ⟪exWV i, exW 5 - T⟫ ≤ 0 :=
  ⟨exW 3, right_mem_segment ℝ _ _, fun i => by fin_cases i <;> simp [exW, exWV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩

theorem exW_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exW i)) := by
  have F := exW_faces
  refine bipyramidWithTwoOutlinesAroundASideIsLocallyRupert exW exWU exWV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ ?_ exW_pointU exW_pointV L <;>
    simp [exW, exWU, exWV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exW_isLocallyRupert' (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exW i)) := by
  have F := exW_faces
  refine bipyramidWithTwoWideAnglesAndOutlinesAroundASideIsLocallyRupert exW exWU exWV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ exW_no4 ?_ ?_ exW_pointU exW_pointV L <;>
    simp [exW, exWU, exWV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exW_isLocallyRupert'' (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exW i)) := by
  have F := exW_faces
  refine bipyramidWithFourViewsFromASideToTheApexesIsLocallyRupert exW exWU exWV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ exW_no4 ?_ ?_ ?_ ?_ L <;>
    simp [exW, exWU, exWV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The hypotheses of `BipyramidWithTwoWideAnglesIsLocallyRupert` hold for the example of `OneBalancedVertex`. -/
theorem ex_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (OneBalancedVertex.ex i)) := by
  have F := ex_faces
  exact bipyramidWithTwoWideAnglesIsLocallyRupert _ exU exV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ex_side1 ex_side4 (fun h => ex_no4 h.2) (.inl ⟨_, outline_of ex_cen0⟩) L

end MinimalityExtra.OutlineOverASide
