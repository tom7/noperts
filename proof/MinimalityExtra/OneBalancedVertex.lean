module

public import MinimalityExtra.CommonDiagonal
public import MinimalityExtra.CentersOfABipyramid

/-!
# Bipyramids over a pentagon with one balanced vertex

Proofs of `BipyramidHasAQuadrilateralOutlineNextToAWideAngle`, `BipyramidWithoutAQuadrilateralOutlineIsLocallyRupert` and `BipyramidWithOneBalancedVertexIsLocallyRupert`.

- `br`: The side of the plane through an edge parallel to `P - Q`. It is the determinant of two vectors in the projection along `P - Q`.
- `Ring`: A bipyramid over the pentagon `A B C D E` with the apexes `P`, `Q`. `a` is the normal of the face `ABP`, `a'` is the normal of `ABQ`, and so on. They are normalized such that the product with `P - Q` is `1` or `-1`. `Ring.rot`, `Ring.mirror`: The symmetries.
- `Cell`: The views in which the faces at one vertex of the pentagon are hidden, and all others are visible.
- `Ring.wide`: If the angle from `A` over `B` to `C` is at least 180 degrees, then the angle from `D` to `A` is less than 180 degrees.
- `Ring.straight`, `Ring.along`, `Ring.next`: A quadrilateral outline next to a wide angle.
- `Ring.turned`: From the outlines around `B` and `D`, a view with the outline around `B` such that `E` is not on the side of `B`.
- `Faces`: The hypotheses. `Faces.ring`: The normalized normals.
- `Faces.isLocallyRupert`: The outlines around `4` and `3`, or around `4` and `1`, satisfy the conditions of `TwoQuadrilateralsWithACommonDiagonalAreLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.OneBalancedVertex

open Minimality.TricappedViews (on off off' Side side gram)
open EdgeViewOfABipyramid (rename near)
open PlaneThroughTwoEdges (outer_of)
open CentersOfABipyramid (Cen cen_of view_inner agree opposite ρ τ ρ_inj τ_inj Bal Lab)

/-! ### The projection along the line of the apexes -/

/-- The determinant of `X - Q` and `z` in the projection along `P - Q`. -/
noncomputable def br (P Q X z : ℝ³) : ℝ := det3 (P - Q) (X - Q) z

section Projection
variable {P Q : ℝ³}

theorem br_comb (X y z : ℝ³) (s t : ℝ) : br P Q X (s • y + t • z) = s * br P Q X y + t * br P Q X z := by
  simp only [br, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem br_neg (X z : ℝ³) : br P Q X (-z) = -br P Q X z := by simp only [br, det3, PiLp.neg_apply]; ring

theorem br_view (X A : ℝ³) (s : ℝ) : br P Q X (s • (P - Q) - (A - Q)) = br P Q A (X - Q) := by
  simp only [br, det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem br_anti (X Y : ℝ³) : br P Q X (Y - Q) = -br P Q Y (X - Q) := by simp only [br, det3, PiLp.sub_apply]; ring

theorem br_flip (X z : ℝ³) : br Q P X z = -br P Q X z := by simp only [br, det3, PiLp.sub_apply]; ring

theorem br_flip' (X Y : ℝ³) : br Q P X (Y - P) = br P Q Y (X - Q) := by simp only [br, det3, PiLp.sub_apply]; ring

/-- Three vectors in the plane. -/
theorem br_three (X Y W z : ℝ³) : br P Q X (Y - Q) * br P Q W z + br P Q Y (W - Q) * br P Q X z + br P Q W (X - Q) * br P Q Y z = 0 := by
  simp only [br, det3, PiLp.sub_apply]; ring

/-- A linear function in the coordinates `P - Q`, `X - Q`, `Y - Q`. -/
theorem br_inner (n X Y z : ℝ³) : br P Q X (Y - Q) * ⟪n, z⟫ = br P Q X z * ⟪n, Y - Q⟫ - br P Q Y z * ⟪n, X - Q⟫ + det3 (X - Q) (Y - Q) z * ⟪n, P - Q⟫ := by
  simp only [br, det3, FacePlane.in3, PiLp.sub_apply]; ring

end Projection

/-! ### Bipyramids with normalized normals -/

/-- The faces at the side `AB`. -/
structure Step (A B C D E P Q a a' : ℝ³) : Prop where
  uA : ⟪a, A - Q⟫ = 1
  uB : ⟪a, B - Q⟫ = 1
  uC : ⟪a, C - Q⟫ < 1
  uD : ⟪a, D - Q⟫ < 1
  uE : ⟪a, E - Q⟫ < 1
  vA : ⟪a', A - Q⟫ = 0
  vB : ⟪a', B - Q⟫ = 0
  vC : ⟪a', C - Q⟫ < 0
  vD : ⟪a', D - Q⟫ < 0
  vE : ⟪a', E - Q⟫ < 0
  ug : ⟪a, P - Q⟫ = 1
  vg : ⟪a', P - Q⟫ = -1

/-- The normals `a`, `b` of two faces with the common edge from `X` to an apex. -/
def Joint (X P Q a b : ℝ³) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ z, ⟪b, z⟫ = ⟪a, z⟫ + c * br P Q X z

structure Ring (A B C D E P Q a b c d e a' b' c' d' e' : ℝ³) : Prop where
  s1 : Step A B C D E P Q a a'
  s2 : Step B C D E A P Q b b'
  s3 : Step C D E A B P Q c c'
  s4 : Step D E A B C P Q d d'
  s5 : Step E A B C D P Q e e'
  o1 : 0 < br P Q A (B - Q)
  o2 : 0 < br P Q B (C - Q)
  o3 : 0 < br P Q C (D - Q)
  o4 : 0 < br P Q D (E - Q)
  o5 : 0 < br P Q E (A - Q)
  j1 : Joint A P Q e a
  j2 : Joint B P Q a b
  j3 : Joint C P Q b c
  j4 : Joint D P Q c d
  j5 : Joint E P Q d e
  k1 : Joint A P Q e' a'
  k2 : Joint B P Q a' b'
  k3 : Joint C P Q b' c'
  k4 : Joint D P Q c' d'
  k5 : Joint E P Q d' e'

variable {A B C D E P Q a b c d e a' b' c' d' e' z : ℝ³}

theorem Step.flip (S : Step A B C D E P Q a a') : Step B A E D C Q P a' a := by
  have h : ∀ n X : ℝ³, ⟪n, X - P⟫ = ⟪n, X - Q⟫ - ⟪n, P - Q⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := S
  constructor <;> simp only [h, h11, h12, sub_self, inner_zero_right] <;> linarith

theorem Joint.flip {X : ℝ³} (J : Joint X P Q a b) : Joint X Q P b a := by
  obtain ⟨c, c0, h⟩ := J
  exact ⟨c, c0, fun z => by rw [h, br_flip]; ring⟩

theorem Ring.rot (R : Ring A B C D E P Q a b c d e a' b' c' d' e') : Ring B C D E A P Q b c d e a b' c' d' e' a' :=
  ⟨R.s2, R.s3, R.s4, R.s5, R.s1, R.o2, R.o3, R.o4, R.o5, R.o1, R.j2, R.j3, R.j4, R.j5, R.j1, R.k2, R.k3, R.k4, R.k5, R.k1⟩

/-- The mirror image with respect to `B`, and the apexes are exchanged. -/
theorem Ring.mirror (R : Ring A B C D E P Q a b c d e a' b' c' d' e') : Ring C B A E D Q P b' a' e' d' c' b a e d c := by
  have o : ∀ {X Y : ℝ³}, 0 < br P Q X (Y - Q) → 0 < br Q P Y (X - P) := fun h => by rwa [br_flip']
  exact ⟨R.s2.flip, R.s1.flip, R.s5.flip, R.s4.flip, R.s3.flip, o R.o2, o R.o1, o R.o5, o R.o4, o R.o3,
    R.k3.flip, R.k2.flip, R.k1.flip, R.k5.flip, R.k4.flip, R.j3.flip, R.j2.flip, R.j1.flip, R.j5.flip, R.j4.flip⟩

/-- `a`, `b` and `a'`, `b'` are the hidden faces. -/
structure Cell (a b c d e a' b' c' d' e' z : ℝ³) : Prop where
  a : ⟪a, z⟫ < 0
  b : ⟪b, z⟫ < 0
  c : 0 < ⟪c, z⟫
  d : 0 < ⟪d, z⟫
  e : 0 < ⟪e, z⟫
  a' : ⟪a', z⟫ < 0
  b' : ⟪b', z⟫ < 0
  c' : 0 < ⟪c', z⟫
  d' : 0 < ⟪d', z⟫
  e' : 0 < ⟪e', z⟫

theorem Cell.mirror (K : Cell a b c d e a' b' c' d' e' z) : Cell b' a' e' d' c' b a e d c z := ⟨K.b', K.a', K.e', K.d', K.c', K.b, K.a, K.e, K.d, K.c⟩

/-- The angle from `D` over `E` to `A` is less than 180 degrees. -/
theorem Ring.wide (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (h : 0 ≤ br P Q C (A - Q)) : 0 < br P Q D (A - Q) := by
  by_contra! h'
  have e1 := br_three (P := P) (Q := Q) A B C (D - Q)
  have e2 := br_three (P := P) (Q := Q) A B D (E - Q)
  have p1 := mul_pos R.o1 R.o3
  have p2 := mul_pos R.o1 R.o4
  rw [br_anti A D] at e1
  rw [br_anti A E] at e2
  have q1 := mul_nonneg R.o2.le (neg_nonneg.2 h')
  have BD : br P Q B (D - Q) < 0 := by
    by_contra! k
    linarith [mul_nonneg h k]
  have BE : 0 < br P Q B (E - Q) := by
    by_contra! k
    linarith [mul_nonneg_of_nonpos_of_nonpos h' k, mul_pos_of_neg_of_neg BD (neg_neg_of_pos R.o5)]
  -- the vertex `B` is on the wrong side of the side `DE`
  have w1 := br_inner (P := P) (Q := Q) (d + d') D E (B - Q)
  have w2 := br_inner (P := P) (Q := Q) (b + b') D E (B - Q)
  simp only [inner_add_left, R.s4.uA, R.s4.uB, R.s4.vA, R.s4.vB, R.s4.ug, R.s4.vg, R.s2.uA, R.s2.vA, R.s2.ug, R.s2.vg] at w1 w2
  rw [br_anti D B, br_anti E B] at w1 w2
  have k1 := mul_pos (neg_pos.2 BD) (show 0 < 1 - (⟪b, E - Q⟫ + ⟪b', E - Q⟫) by linarith [R.s2.uD, R.s2.vD])
  have k2 := mul_pos BE (show 0 < 1 - (⟪b, D - Q⟫ + ⟪b', D - Q⟫) by linarith [R.s2.uC, R.s2.vC])
  have k3 := mul_pos R.o4 (show 0 < 1 - (⟪d, B - Q⟫ + ⟪d', B - Q⟫) by linarith [R.s4.uD, R.s4.vD])
  linarith

/-! ### The outlines next to a wide angle -/

/-- A view in the plane of `A`, `P`, `Q`. -/
theorem Ring.straight (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (h : 0 ≤ br P Q C (A - Q)) (w : ⟪d, A - Q⟫ + ⟪d', A - Q⟫ < 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Cell e a b c d e' a' b' c' d' (s • (P - Q) - (A - Q)) := by
  obtain ⟨s, s1, s2⟩ : ∃ s : ℝ, max 0 ⟪d, A - Q⟫ < s ∧ s < min 1 (-⟪d', A - Q⟫) :=
    exists_between (max_lt (lt_min one_pos (neg_pos.2 R.s4.vC)) (lt_min R.s4.uC (by linarith)))
  obtain ⟨s0, sd⟩ := max_lt_iff.1 s1
  obtain ⟨s1, sd'⟩ := lt_min_iff.1 s2
  have h' := R.wide h
  obtain ⟨c3, p3, j3⟩ := R.j3
  obtain ⟨c4, p4, j4⟩ := R.j4
  obtain ⟨m3, q3, k3⟩ := R.k3
  obtain ⟨m4, q4, k4⟩ := R.k4
  have e3 := j3 (A - Q)
  have e4 := j4 (A - Q)
  have f3 := k3 (A - Q)
  have f4 := k4 (A - Q)
  have t1 := mul_nonneg p3.le h
  have t2 := mul_pos p4 h'
  have t3 := mul_nonneg q3.le h
  have t4 := mul_pos q4 h'
  refine ⟨s, s0, s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [view_inner]
  · rw [R.s5.ug, R.s5.uB]; linarith
  · rw [R.s1.ug, R.s1.uA]; linarith
  · rw [R.s2.ug]; linarith
  · rw [R.s3.ug]; linarith
  · rw [R.s4.ug]; linarith
  · rw [R.s5.vg, R.s5.vB]; linarith
  · rw [R.s1.vg, R.s1.vA]; linarith
  · rw [R.s2.vg]; linarith
  · rw [R.s3.vg]; linarith
  · rw [R.s4.vg]; linarith

/-- A view close to the view along `DE`. -/
theorem Ring.along (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hA : 0 ≤ ⟪d, A - Q⟫ + ⟪d', A - Q⟫) (hC : 0 ≤ ⟪d, C - Q⟫ + ⟪d', C - Q⟫) :
    ∃ z, Cell b c d e a b' c' d' e' a' z := by
  have w : ∀ X, br P Q D (E - Q) * (⟪d, X - Q⟫ + ⟪d', X - Q⟫) = br P Q X ((-1 : ℝ) • (D - Q) + (1 : ℝ) • (E - Q)) := fun X => by
    have := br_inner (P := P) (Q := Q) (d + d') D E (X - Q)
    simp only [inner_add_left, R.s4.uA, R.s4.uB, R.s4.vA, R.s4.vB, R.s4.ug, R.s4.vg] at this
    rw [br_anti D X, br_anti E X] at this
    rw [br_comb]; linarith
  have wA := mul_nonneg R.o4.le hA
  have wC := mul_nonneg R.o4.le hC
  rw [w] at wA wC
  have ev : ∀ n : ℝ³, ⟪n, (-1 : ℝ) • (D - Q) + (1 : ℝ) • (E - Q)⟫ = ⟪n, E - Q⟫ - ⟪n, D - Q⟫ := fun n => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have ev' : ∀ n : ℝ³, ⟪n, (2 : ℝ) • (D - Q) - (P - Q)⟫ = 2 * ⟪n, D - Q⟫ - ⟪n, P - Q⟫ := fun n => view_inner _ _ _ _
  set y := (-1 : ℝ) • (D - Q) + (1 : ℝ) • (E - Q)
  obtain ⟨m1, p1, j1⟩ := R.j1
  obtain ⟨m3, p3, j3⟩ := R.j3
  obtain ⟨n1, q1, k1⟩ := R.k1
  obtain ⟨n3, q3, k3⟩ := R.k3
  have hc : ⟪c, y⟫ < 0 := by rw [ev, R.s3.uB]; linarith [R.s3.uC]
  have hc' : ⟪c', y⟫ < 0 := by rw [ev, R.s3.vB]; linarith [R.s3.vC]
  have he : 0 < ⟪e, y⟫ := by rw [ev, R.s5.uA]; linarith [R.s5.uE]
  have he' : 0 < ⟪e', y⟫ := by rw [ev, R.s5.vA]; linarith [R.s5.vE]
  have hb : ⟪b, y⟫ < 0 := by linarith [j3 y, mul_nonneg p3.le wC]
  have hb' : ⟪b', y⟫ < 0 := by linarith [k3 y, mul_nonneg q3.le wC]
  have ha : 0 < ⟪a, y⟫ := by linarith [j1 y, mul_nonneg p1.le wA]
  have ha' : 0 < ⟪a', y⟫ := by linarith [k1 y, mul_nonneg q1.le wA]
  have n : ∀ {m z : ℝ³}, 0 < ⟪-m, z⟫ ↔ ⟪m, z⟫ < 0 := fun {m z} => by rw [inner_neg_left, neg_pos]
  refine closure_nonempty_iff (s := {z | Cell b c d e a b' c' d' e' a' z}).1 ⟨y, near ![-b, -c, d, e, a, -b', -c', d', e', a'] y ((2 : ℝ) • (D - Q) - (P - Q)) (fun i => ?_)
    fun z hz => ⟨n.1 (hz 0), n.1 (hz 1), hz 2, hz 3, hz 4, n.1 (hz 5), n.1 (hz 6), hz 7, hz 8, hz 9⟩⟩
  fin_cases i
  exacts [.inl (n.2 hb), .inl (n.2 hc), .inr ⟨by change ⟪d, y⟫ = 0; rw [ev, R.s4.uA, R.s4.uB, sub_self], by change 0 < ⟪d, _⟫; rw [ev', R.s4.uA, R.s4.ug]; norm_num⟩, .inl he, .inl ha,
    .inl (n.2 hb'), .inl (n.2 hc'), .inr ⟨by change ⟪d', y⟫ = 0; rw [ev, R.s4.vA, R.s4.vB, sub_self], by change 0 < ⟪d', _⟫; rw [ev', R.s4.vA, R.s4.vg]; norm_num⟩, .inl he', .inl ha']

/-- `C` is the center of a quadrilateral outline, or `A` is one, with a view in the plane of `A`, `P`, `Q`. -/
theorem Ring.next (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (h : 0 ≤ br P Q C (A - Q)) :
    (∃ z, Cell b c d e a b' c' d' e' a' z) ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Cell e a b c d e' a' b' c' d' (s • (P - Q) - (A - Q)) := by
  rcases lt_or_ge (⟪d, A - Q⟫ + ⟪d', A - Q⟫) 0 with hA | hA
  · exact .inr (R.straight h hA)
  rcases lt_or_ge (⟪d, C - Q⟫ + ⟪d', C - Q⟫) 0 with hC | hC
  · have f : ∀ n : ℝ³, ⟪n, C - P⟫ = ⟪n, C - Q⟫ - ⟪n, P - Q⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    obtain ⟨s, -, -, K⟩ := R.mirror.straight (by rwa [br_flip']) (by rw [f, f, R.s4.ug, R.s4.vg]; linarith)
    exact .inl ⟨_, K.mirror⟩
  · exact .inl (R.along hA hC)

/-- On the way from the outline around `B` to the opposite of the outline around `D`, only the faces at the side `EA` change. -/
theorem Ring.turned (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (h : 0 ≤ br P Q B (E - Q)) {y y' : ℝ³} (K : Cell a b c d e a' b' c' d' e' y) (K' : Cell c d e a b c' d' e' a' b' y') :
    ∃ z, Cell a b c d e a' b' c' d' e' z ∧ br P Q E z ≤ 0 ∧ 0 ≤ br P Q B z := by
  have side : ∀ {z}, Cell a b c d e a' b' c' d' e' z → br P Q E z ≤ 0 → 0 ≤ br P Q B z := fun {z} K hE => by
    obtain ⟨m, m0, j⟩ := R.j1
    have hA : br P Q A z < 0 := by
      by_contra! k
      linarith [j z, mul_nonneg m0.le k, K.a, K.e]
    have e := br_three (P := P) (Q := Q) A B E z
    refine nonneg_of_mul_nonneg_right (a := br P Q E (A - Q)) ?_ R.o5
    linarith [mul_nonneg R.o1.le (neg_nonneg.2 hE), mul_nonneg h (neg_pos.2 hA).le]
  rcases le_or_gt (br P Q E y) 0 with hy | hy
  · exact ⟨y, K, hy, side K hy⟩
  have hy' : 0 < br P Q E y' := by
    obtain ⟨m, m0, j⟩ := R.j5
    by_contra! k
    linarith [j y', mul_nonneg m0.le (neg_nonneg.2 k), K'.b, K'.c]
  have ev : ∀ n : ℝ³, ⟪n, br P Q E y' • y + (-br P Q E y) • y'⟫ = br P Q E y' * ⟪n, y⟫ - br P Q E y * ⟪n, y'⟫ := fun n => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have E0 : br P Q E (br P Q E y' • y + (-br P Q E y) • y') = 0 := by rw [br_comb]; ring
  have n : ∀ {n : ℝ³}, ⟪n, y⟫ < 0 → 0 < ⟪n, y'⟫ → ⟪n, br P Q E y' • y + (-br P Q E y) • y'⟫ < 0 := fun h h' => by
    rw [ev]; linarith [mul_pos hy' (neg_pos.2 h), mul_pos hy h']
  have p : ∀ {n : ℝ³}, 0 < ⟪n, y⟫ → ⟪n, y'⟫ < 0 → 0 < ⟪n, br P Q E y' • y + (-br P Q E y) • y'⟫ := fun h h' => by
    rw [ev]; linarith [mul_pos hy' h, mul_pos hy (neg_pos.2 h')]
  have hd := p K.d K'.b
  have hd' := p K.d' K'.b'
  have L : Cell a b c d e a' b' c' d' e' (br P Q E y' • y + (-br P Q E y) • y') := by
    obtain ⟨m, m0, j⟩ := R.j5
    obtain ⟨m', m0', j'⟩ := R.k5
    exact ⟨n K.a K'.d, n K.b K'.e, p K.c K'.a, hd, by rw [j, E0, mul_zero, add_zero]; exact hd,
      n K.a' K'.d', n K.b' K'.e', p K.c' K'.a', hd', by rw [j', E0, mul_zero, add_zero]; exact hd'⟩
  exact ⟨_, L, E0.le, side L E0.le⟩

/-! ### The hypotheses -/

/-- A bipyramid over the pentagon `0 1 2 3 4`. -/
structure Faces (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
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

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {u : ℝ³}

theorem Faces.mirror (F : Faces x U V) : Faces (fun i => x (ρ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] :=
  ⟨rename F.a4 ρ (by decide), rename F.a3 ρ (by decide), rename F.a2 ρ (by decide), rename F.a1 ρ (by decide), rename F.a0 ρ (by decide),
    rename F.b4 ρ (by decide), rename F.b3 ρ (by decide), rename F.b2 ρ (by decide), rename F.b1 ρ (by decide), rename F.b0 ρ (by decide)⟩

theorem Faces.swap (F : Faces x U V) : Faces (fun i => x (τ i)) V U :=
  ⟨rename F.b0 τ (by decide), rename F.b1 τ (by decide), rename F.b2 τ (by decide), rename F.b3 τ (by decide), rename F.b4 τ (by decide),
    rename F.a0 τ (by decide), rename F.a1 τ (by decide), rename F.a2 τ (by decide), rename F.a3 τ (by decide), rename F.a4 τ (by decide)⟩

theorem Faces.inj (F : Faces x U V) : Function.Injective x := by
  obtain ⟨s, H⟩ := AnglesOfABipyramid.bip_of F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4
  exact H.hx

theorem scale {t : Finset (Fin 7)} {n : ℝ³} {m : ℝ} (m0 : 0 < m) (h : IsOuterNormal x t n) : IsOuterNormal x t (m • n) := fun i hi j => by
  simp only [real_inner_smul_left]
  exact ⟨fun hj => by rw [(h i hi j).1 hj], fun hj => mul_lt_mul_of_pos_left ((h i hi j).2 hj) m0⟩

/-- The normals have the product `1` or `-1` with `x 5 - x 6`. -/
theorem Faces.scaled (F : Faces x U V) : ∃ U' V' : Fin 5 → ℝ³, Faces x U' V' ∧ (∀ i, ⟪U' i, x 5 - x 6⟫ = 1) ∧ ∀ i, ⟪V' i, x 5 - x 6⟫ = -1 := by
  have hU : ∀ i, 0 < ⟪U i, x 5 - x 6⟫ := fun i => by
    fin_cases i
    exacts [off' F.a0 5 6, off' F.a1 5 6, off' F.a2 5 6, off' F.a3 5 6, off' F.a4 5 6]
  have hV : ∀ i, 0 < -⟪V i, x 5 - x 6⟫ := fun i => by
    fin_cases i
    exacts [neg_pos.2 (off F.b0 5 6), neg_pos.2 (off F.b1 5 6), neg_pos.2 (off F.b2 5 6), neg_pos.2 (off F.b3 5 6), neg_pos.2 (off F.b4 5 6)]
  refine ⟨fun i => (⟪U i, x 5 - x 6⟫)⁻¹ • U i, fun i => (-⟪V i, x 5 - x 6⟫)⁻¹ • V i,
    ⟨scale (inv_pos.2 (hU 0)) F.a0, scale (inv_pos.2 (hU 1)) F.a1, scale (inv_pos.2 (hU 2)) F.a2, scale (inv_pos.2 (hU 3)) F.a3, scale (inv_pos.2 (hU 4)) F.a4,
      scale (inv_pos.2 (hV 0)) F.b0, scale (inv_pos.2 (hV 1)) F.b1, scale (inv_pos.2 (hV 2)) F.b2, scale (inv_pos.2 (hV 3)) F.b3, scale (inv_pos.2 (hV 4)) F.b4⟩, fun i => ?_, fun i => ?_⟩
  · rw [real_inner_smul_left, inv_mul_cancel₀ (hU i).ne']
  · rw [real_inner_smul_left, inv_neg, neg_mul, inv_mul_cancel₀ (neg_pos.1 (hV i)).ne]

/-- The faces at the side `ij`. -/
theorem step {i j k l m : Fin 7} {n n' : ℝ³} (h : IsOuterNormal x {i, j, 5} n) (h' : IsOuterNormal x {i, j, 6} n') (g : ⟪n, x 5 - x 6⟫ = 1) (g' : ⟪n', x 5 - x 6⟫ = -1)
    (hk : (k ≠ i ∧ k ≠ j ∧ k ≠ 5 ∧ k ≠ 6) ∧ (l ≠ i ∧ l ≠ j ∧ l ≠ 5 ∧ l ≠ 6) ∧ m ≠ i ∧ m ≠ j ∧ m ≠ 5 ∧ m ≠ 6 := by decide) : Step (x i) (x j) (x k) (x l) (x m) (x 5) (x 6) n n' := by
  have e : ∀ X : ℝ³, ⟪n, X - x 6⟫ = ⟪n, X - x 5⟫ + 1 := fun X => by rw [← g, ← inner_add_right, sub_add_sub_cancel]
  obtain ⟨⟨k1, k2, k3, k4⟩, ⟨l1, l2, l3, l4⟩, m1, m2, m3, m4⟩ := hk
  refine ⟨?_, ?_, ?_, ?_, ?_, on h' i 6 (by simp) (by simp), on h' j 6 (by simp) (by simp), off h' k 6 (by simp [*]) (by simp), off h' l 6 (by simp [*]) (by simp), off h' m 6 (by simp [*]) (by simp), g, g'⟩ <;> rw [e]
  · rw [on h i 5 (by simp) (by simp), zero_add]
  · rw [on h j 5 (by simp) (by simp), zero_add]
  · linarith [off h k 5 (by simp [*]) (by simp)]
  · linarith [off h l 5 (by simp [*]) (by simp)]
  · linarith [off h m 5 (by simp [*]) (by simp)]

/-- Two faces with a common edge. -/
theorem joint {X Y : ℝ³} (g : ⟪a, P - Q⟫ = ⟪b, P - Q⟫) (hX : ⟪a, X - Q⟫ = ⟪b, X - Q⟫) (hY : ⟪b, Y - Q⟫ < ⟪a, Y - Q⟫) (o : 0 < br P Q Y (X - Q)) : Joint X P Q a b := by
  refine ⟨(⟪a, Y - Q⟫ - ⟪b, Y - Q⟫) / br P Q Y (X - Q), div_pos (sub_pos.2 hY) o, fun z => ?_⟩
  have e := br_inner (P := P) (Q := Q) (b - a) Y X z
  simp only [inner_sub_left, g, hX] at e
  field_simp
  linarith

/-- The next angle is less than 180 degrees. -/
theorem Joint.pos {X Z : ℝ³} (J : Joint X P Q a b) (h : ⟪a, Z - Q⟫ < ⟪b, Z - Q⟫) : 0 < br P Q X (Z - Q) := by
  obtain ⟨c, c0, j⟩ := J
  have := j (Z - Q)
  exact pos_of_mul_pos_right (a := c) (by linarith) c0.le

theorem ring_of (S1 : Step A B C D E P Q a a') (S2 : Step B C D E A P Q b b') (S3 : Step C D E A B P Q c c') (S4 : Step D E A B C P Q d d') (S5 : Step E A B C D P Q e e')
    (o : 0 < br P Q A (B - Q)) : Ring A B C D E P Q a b c d e a' b' c' d' e' := by
  have key : ∀ {A B C D E a b a' b' : ℝ³}, Step A B C D E P Q a a' → Step B C D E A P Q b b' → 0 < br P Q A (B - Q) → Joint B P Q a b ∧ Joint B P Q a' b' ∧ 0 < br P Q B (C - Q) :=
    fun {A B C D E a b a' b'} S T o => by
      have J : Joint B P Q a b := joint (Y := A) (by rw [S.ug, T.ug]) (by rw [S.uB, T.uA]) (by rw [S.uA]; exact T.uE) o
      exact ⟨J, joint (Y := A) (by rw [S.vg, T.vg]) (by rw [S.vB, T.vA]) (by rw [S.vA]; exact T.vE) o, J.pos (by rw [T.uB]; exact S.uC)⟩
  obtain ⟨j2, k2, o2⟩ := key S1 S2 o
  obtain ⟨j3, k3, o3⟩ := key S2 S3 o2
  obtain ⟨j4, k4, o4⟩ := key S3 S4 o3
  obtain ⟨j5, k5, o5⟩ := key S4 S5 o4
  obtain ⟨j1, k1, -⟩ := key S5 S1 o5
  exact ⟨S1, S2, S3, S4, S5, o, o2, o3, o4, o5, j1, j2, j3, j4, j5, k1, k2, k3, k4, k5⟩

theorem Step.ne (S : Step A B C D E P Q a a') (T : Step E A B C D P Q e e') : br P Q A (B - Q) ≠ 0 := fun h => by
  have g := gram a a' e (P - Q) (A - Q) (B - Q)
  have k : Minimality.det3 (P - Q) (A - Q) (B - Q) = br P Q A (B - Q) := by simp only [br, det3, Minimality.det3_expand]
  rw [k, h, S.ug, S.vg, S.uA, S.uB, S.vA, S.vB, T.ug, T.uB] at g
  linarith [T.uC]

/-- The bipyramid with normalized normals. -/
abbrev Good (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := Ring (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (U 0) (U 1) (U 2) (U 3) (U 4) (V 0) (V 1) (V 2) (V 3) (V 4)

/-- One of the two orders of the apexes gives the positive orientation. -/
theorem Faces.ring (F : Faces x U V) : (∃ U' V', Faces x U' V' ∧ Good x U' V') ∨ ∃ U' V', Faces (fun i => x (τ i)) U' V' ∧ Good (fun i => x (τ i)) U' V' := by
  obtain ⟨U', V', G, g, g'⟩ := F.scaled
  have r : ∀ {i j k : Fin 7} {n : ℝ³}, IsOuterNormal x {i, j, k} n → IsOuterNormal x {j, i, k} n := fun h => by rwa [Finset.insert_comm]
  have s1 : Step (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (U' 0) (V' 0) := step G.a0 G.b0 (g 0) (g' 0)
  have s2 : Step (x 1) (x 2) (x 3) (x 4) (x 0) (x 5) (x 6) (U' 1) (V' 1) := step G.a1 G.b1 (g 1) (g' 1)
  have s3 : Step (x 2) (x 3) (x 4) (x 0) (x 1) (x 5) (x 6) (U' 2) (V' 2) := step G.a2 G.b2 (g 2) (g' 2)
  have s4 : Step (x 3) (x 4) (x 0) (x 1) (x 2) (x 5) (x 6) (U' 3) (V' 3) := step G.a3 G.b3 (g 3) (g' 3)
  have s5 : Step (x 4) (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (U' 4) (V' 4) := step (r G.a4) (r G.b4) (g 4) (g' 4)
  rcases lt_or_gt_of_ne (s1.ne s5) with h | h
  · refine .inr ⟨V', U', G.swap, ?_⟩
    have t : ∀ {A B C D E P Q a a' : ℝ³}, Step A B C D E P Q a a' → Step A B C D E Q P a' a := fun S => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := S.flip
      exact ⟨h2, h1, h5, h4, h3, h7, h6, h10, h9, h8, h11, h12⟩
    exact ring_of (t s1) (t s2) (t s3) (t s4) (t s5) (by rw [br_flip', br_anti]; exact neg_pos.2 h)
  · exact .inl ⟨U', V', G, ring_of s1 s2 s3 s4 s5 h⟩

/-! ### Outlines and visible faces -/

theorem outline_of {b d p q : Fin 7} (C : Cen x b d p q u) : HasOutline x u ![b, p, d, q] :=
  ⟨C.u0, fun i => by
    fin_cases i
    exacts [C.bp, C.dp.symm, C.dq, C.bq.symm]⟩

theorem Cell.ne {z : ℝ³} (K : Cell a b c d e a' b' c' d' e' z) : z ≠ 0 := by
  rintro rfl; have := K.a; simp at this

/-- The faces at the vertex between `b` and `d` are hidden. -/
theorem Faces.cen4 (F : Faces x U V) (K : Cell (U 3) (U 4) (U 0) (U 1) (U 2) (V 3) (V 4) (V 0) (V 1) (V 2) u) : Cen x 3 0 5 6 u :=
  ⟨K.ne, side F.a2 F.a3 K.e K.a 3 5, side F.a0 F.a4 K.c K.b 0 5, side F.b2 F.b3 K.e' K.a' 3 6, side F.b0 F.b4 K.c' K.b' 0 6⟩

theorem Faces.cen3 (F : Faces x U V) (K : Cell (U 2) (U 3) (U 4) (U 0) (U 1) (V 2) (V 3) (V 4) (V 0) (V 1) u) : Cen x 2 4 5 6 u :=
  ⟨K.ne, side F.a1 F.a2 K.e K.a 2 5, side F.a4 F.a3 K.c K.b 4 5, side F.b1 F.b2 K.e' K.a' 2 6, side F.b4 F.b3 K.c' K.b' 4 6⟩

theorem Faces.cen2 (F : Faces x U V) (K : Cell (U 1) (U 2) (U 3) (U 4) (U 0) (V 1) (V 2) (V 3) (V 4) (V 0) u) : Cen x 1 3 5 6 u :=
  ⟨K.ne, side F.a0 F.a1 K.e K.a 1 5, side F.a3 F.a2 K.c K.b 3 5, side F.b0 F.b1 K.e' K.a' 1 6, side F.b3 F.b2 K.c' K.b' 3 6⟩

theorem Faces.cen1 (F : Faces x U V) (K : Cell (U 0) (U 1) (U 2) (U 3) (U 4) (V 0) (V 1) (V 2) (V 3) (V 4) u) : Cen x 0 2 5 6 u :=
  ⟨K.ne, side F.a4 F.a0 K.e K.a 0 5, side F.a2 F.a1 K.c K.b 2 5, side F.b4 F.b0 K.e' K.a' 0 6, side F.b2 F.b1 K.c' K.b' 2 6⟩

theorem Faces.cen0 (F : Faces x U V) (K : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) u) : Cen x 4 1 5 6 u :=
  ⟨K.ne, side F.a3 F.a4 K.e K.a 4 5, side F.a1 F.a0 K.c K.b 1 5, side F.b3 F.b4 K.e' K.a' 4 6, side F.b1 F.b0 K.c' K.b' 1 6⟩

/-- The signs of all faces from those next to each other. -/
theorem cell_of (u0 : ∀ v, (v = u ∨ v = -u) → 0 < ⟪c, v⟫ → ⟪b, v⟫ < 0) (h1 : 0 < ⟪a, u⟫ * ⟪b, u⟫) (h2 : 0 < ⟪c, u⟫ * ⟪d, u⟫) (h3 : 0 < ⟪d, u⟫ * ⟪e, u⟫)
    (k1 : 0 < ⟪a, u⟫ * ⟪a', u⟫) (k2 : 0 < ⟪b, u⟫ * ⟪b', u⟫) (k3 : 0 < ⟪c, u⟫ * ⟪c', u⟫) (k4 : 0 < ⟪d, u⟫ * ⟪d', u⟫) (k5 : 0 < ⟪e, u⟫ * ⟪e', u⟫) :
    ∃ v, Cell a b c d e a' b' c' d' e' v := by
  have p : ∀ {a b : ℝ}, 0 < a * b → 0 < a → 0 < b := fun h ha => pos_of_mul_pos_right h ha.le
  have n : ∀ {a b : ℝ}, 0 < a * b → a < 0 → b < 0 := fun h ha => neg_of_mul_pos_right h ha.le
  have key : ∀ v, (v = u ∨ v = -u) → 0 < ⟪c, v⟫ → Cell a b c d e a' b' c' d' e' v := fun v hv hc => by
    have g : ∀ m m' : ℝ³, ⟪m, u⟫ * ⟪m', u⟫ = ⟪m, v⟫ * ⟪m', v⟫ := fun m m' => by
      rcases hv with rfl | rfl
      · rfl
      · rw [inner_neg_right, inner_neg_right, neg_mul_neg]
    rw [g] at h1 h2 h3 k1 k2 k3 k4 k5
    have hb := u0 v hv hc
    have ha := n (by rwa [mul_comm] at h1) hb
    have hd := p h2 hc
    have he := p h3 hd
    exact ⟨ha, hb, hc, hd, he, n k1 ha, n k2 hb, p k3 hc, p k4 hd, p k5 he⟩
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h2.ne') with h | h
  · exact ⟨-u, key _ (.inr rfl) (by rw [inner_neg_right]; linarith)⟩
  · exact ⟨u, key _ (.inl rfl) h⟩

theorem Faces.cell3 (F : Faces x U V) (C : Cen x 2 4 5 6 u) : ∃ v, Cell (U 2) (U 3) (U 4) (U 0) (U 1) (V 2) (V 3) (V 4) (V 0) (V 1) v := by
  refine cell_of (u := u) (fun v hv h => ?_) (agree C.u0 C.bp.symm C.dp.symm 3 F.a2 F.a3) (agree C.u0 C.bp.symm C.dp.symm 0 F.a4 F.a0) (agree C.u0 C.bp.symm C.dp.symm 1 F.a0 F.a1)
    (agree C.u0 C.bp C.bq 3 F.a2 F.b2) (agree C.u0 C.dp C.dq 3 F.a3 F.b3) (agree C.u0 C.dp C.dq 0 F.a4 F.b4) ?_ (agree C.u0 C.bp C.bq 1 F.a1 F.b1)
  · have C' : Cen x 2 4 5 6 v := by
      rcases hv with rfl | rfl
      exacts [C, C.neg]
    exact opposite F.inj C'.dp 0 3 F.a4 F.a3 (F0 := h)
  · have p1 := agree C.u0 C.bp.symm C.dp.symm 0 F.a4 F.a0
    have p2 := agree C.u0 C.dp C.dq 0 F.a4 F.b4
    have p3 := agree C.u0 C.bq.symm C.dq.symm 0 F.b4 F.b0
    refine pos_of_mul_pos_right (a := (⟪U 4, u⟫ * ⟪V 4, u⟫) * (⟪U 4, u⟫ * ⟪V 4, u⟫)) ?_ (mul_pos p2 p2).le
    linarith [mul_pos (mul_pos p1 p2) p3]

theorem Faces.cell0 (F : Faces x U V) (C : Cen x 4 1 5 6 u) : ∃ v, Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) v := by
  refine cell_of (u := u) (fun v hv h => ?_) (agree C.u0 C.bp.symm C.dp.symm 0 F.a4 F.a0) (agree C.u0 C.bp.symm C.dp.symm 2 F.a1 F.a2) (agree C.u0 C.bp.symm C.dp.symm 3 F.a2 F.a3)
    (agree C.u0 C.bp C.bq 0 F.a4 F.b4) (agree C.u0 C.dp C.dq 0 F.a0 F.b0) (agree C.u0 C.dp C.dq 2 F.a1 F.b1) ?_ (agree C.u0 C.bp C.bq 3 F.a3 F.b3)
  · have C' : Cen x 4 1 5 6 v := by
      rcases hv with rfl | rfl
      exacts [C, C.neg]
    exact opposite F.inj C'.dp 2 0 F.a1 F.a0 (F0 := h)
  · have p1 := agree C.u0 C.bp.symm C.dp.symm 2 F.a1 F.a2
    have p2 := agree C.u0 C.dp C.dq 2 F.a1 F.b1
    have p3 := agree C.u0 C.bq.symm C.dq.symm 2 F.b1 F.b2
    refine pos_of_mul_pos_right (a := (⟪U 1, u⟫ * ⟪V 1, u⟫) * (⟪U 1, u⟫ * ⟪V 1, u⟫)) ?_ (mul_pos p2 p2).le
    linarith [mul_pos (mul_pos p1 p2) p3]

/-! ### The theorems -/

/-- The conditions about the sides of the planes do not depend on the orientation. -/
theorem o_eq (p q k i : ℝ³) : det3 (p - k) (q - k) (i - k) = -br p q k (i - q) := by simp only [br, det3, PiLp.sub_apply]; ring

/-- The lemma for two quadrilaterals, with the signs of `br`. -/
theorem isLocallyRupert_of {a b c d : Fin 7} {v w : ℝ³} (hv : Cen x a b 5 6 v) (hw : Cen x c d 5 6 w) (hn : Function.Injective ![a, 5, b, 6] ∧ Function.Injective ![c, 5, d, 6])
    (h1 : 0 ≤ br (x 5) (x 6) (x a) v * br (x 5) (x 6) (x c) v) (h2 : 0 ≤ br (x 5) (x 6) (x b) v * br (x 5) (x 6) (x d) v)
    (h3 : 0 ≤ br (x 5) (x 6) (x c) w * br (x 5) (x 6) (x b) w) (h4 : 0 ≤ br (x 5) (x 6) (x d) w * br (x 5) (x 6) (x a) w) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have e : ∀ (i : Fin 7) (z : ℝ³), det3 (x 6 - x 5) (x i - x 5) z = -br (x 5) (x 6) (x i) z := fun i z => by simp only [br, det3, PiLp.sub_apply]; ring
  refine twoQuadrilateralsWithACommonDiagonalAreLocallyRupert 7 x a b c d 5 6 v w hn.1 hn.2 (outline_of hv) (outline_of hw) ?_ ?_ ?_ ?_ L <;> change 0 ≤ det3 (x 6 - x 5) _ _ * det3 (x 6 - x 5) _ _ <;> rw [e, e, neg_mul_neg]
  exacts [h1, h2, h3, h4]

theorem Good.isLocallyRupert (G : Good x U V) (F : Faces x U V) (bA : 0 ≤ br (x 5) (x 6) (x 3) (x 1 - x 6)) (bB : 0 ≤ br (x 5) (x 6) (x 4) (x 2 - x 6))
    (nC : ¬ ∃ u, Cen x 3 0 5 6 u) (h : (∃ u, Cen x 4 1 5 6 u) ∨ ¬ ∃ u, Cen x 2 4 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  -- `D E A B C` is `0 1 2 3 4`
  have R := G.rot.rot
  have DA := R.wide bB
  obtain ⟨z, hz⟩ | ⟨s, -, -, K⟩ := R.next bB
  · exact (nC ⟨z, F.cen4 hz⟩).elim
  have m : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos
  by_cases hB : ∃ u, Cen x 2 4 5 6 u
  · obtain ⟨u, hD⟩ := h.resolve_right (not_not.2 hB)
    obtain ⟨u', hB⟩ := hB
    obtain ⟨y, Y⟩ := F.cell3 hB
    obtain ⟨y', Y'⟩ := F.cell0 hD
    obtain ⟨w, W, w1, w2⟩ := R.turned bA Y Y'
    have wA : br (x 5) (x 6) (x 2) w ≤ 0 := by
      obtain ⟨m, m0, j⟩ := R.j1
      by_contra! k
      linarith [j w, mul_pos m0 k, W.a, W.e]
    have wC : 0 ≤ br (x 5) (x 6) (x 4) w := by
      obtain ⟨m, m0, j⟩ := R.j3
      by_contra! k
      linarith [j w, mul_pos m0 (neg_pos.2 k), W.b, W.c]
    -- the outlines `1 5 3 6` and `4 5 2 6`
    refine isLocallyRupert_of (F.cen2 K) (F.cen3 W).flip (by decide) ?_ ?_ (mul_nonneg wC w2) (m wA w1) L <;> simp only [br_view]
    · rw [br_anti, br_anti (x 2) (x 4)]; exact m (neg_nonpos.2 R.o5.le) (neg_nonpos.2 bB)
    · rw [br_anti (x 2) (x 2)]
      have : br (x 5) (x 6) (x 2) (x 2 - x 6) = 0 := by simp only [br, det3, PiLp.sub_apply]; ring
      rw [this]; simp
  · obtain ⟨z, hz⟩ | ⟨t, -, -, K'⟩ := R.rot.rot.rot.rot.next bA
    · exact (hB ⟨z, F.cen3 hz⟩).elim
    have z0 : ∀ X, br (x 5) (x 6) X (X - x 6) = 0 := fun X => by simp only [br, det3, PiLp.sub_apply]; ring
    -- the outlines `1 5 3 6` and `0 5 2 6`
    refine isLocallyRupert_of (F.cen2 K) (F.cen1 K') (by decide) ?_ ?_ ?_ ?_ L <;> simp only [br_view]
    · rw [br_anti, br_anti (x 2) (x 0)]; exact m (neg_nonpos.2 R.o5.le) (neg_nonpos.2 DA.le)
    · rw [z0, mul_zero]
    · rw [br_anti, br_anti (x 1) (x 3)]; exact m (neg_nonpos.2 R.o4.le) (neg_nonpos.2 bA)
    · rw [z0, mul_zero]

/-- Other names of the vertices. -/
theorem back {σ σ' : Fin 7 → Fin 7} (h : ∀ i, σ (σ' i) = i) (h' : ∀ i, σ' (σ i) = i) {i j p q : Fin 7} (C : Cen (fun i => x (σ i)) i j p q u) : Cen x (σ i) (σ j) (σ p) (σ q) u := by
  have t : (fun i => x (σ (σ' i))) = x := funext fun i => by rw [h]
  have := Cen.comp (x := fun i => x (σ i)) (σ := σ') (b := σ i) (d := σ j) (p := σ p) (q := σ q) (Function.LeftInverse.injective h) (by rw [h', h', h', h']; exact C)
  rwa [t] at this

/-- The two maps are their own inverses. -/
theorem ττ : ∀ i, τ (τ i) = i := by decide
theorem ρρ : ∀ i, ρ (ρ i) = i := by decide

/-- The solid with exchanged apexes. -/
theorem of_swap (L : ℝ³ ≃ₗ[ℝ] ℝ³) (h : IsLocallyRupert (univ.image fun i => L (x (τ i)))) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  convert h using 1
  ext y
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨τ i, by rw [ττ]; exact hi⟩, fun ⟨i, hi⟩ => ⟨τ i, hi⟩⟩

theorem of_mirror (L : ℝ³ ≃ₗ[ℝ] ℝ³) (h : IsLocallyRupert (univ.image fun i => L (x (ρ i)))) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  convert h using 1
  ext y
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨ρ i, by rw [ρρ]; exact hi⟩, fun ⟨i, hi⟩ => ⟨ρ i, hi⟩⟩

/-- `x k` has the determinant `o` with the two others. -/
noncomputable abbrev O (x : Fin 7 → ℝ³) (k i : Fin 7) : ℝ := det3 (x 5 - x k) (x 6 - x k) (x i - x k)

theorem O_swap (k i : Fin 7) (hk : τ k = k := by decide) (hi : τ i = i := by decide) : O (fun i => x (τ i)) k i = -O x k i := by
  simp only [O, hk, hi]
  change det3 (x 6 - x k) (x 5 - x k) (x i - x k) = _
  simp only [det3, PiLp.sub_apply]; ring

theorem cen_swap {p q : Fin 7} (hp : τ p = p) (hq : τ q = q) : (∃ u, Cen (fun i => x (τ i)) p q 5 6 u) ↔ ∃ u, Cen x p q 5 6 u := by
  constructor
  · rintro ⟨u, C⟩
    have := back ττ ττ C
    rw [hp, hq] at this
    exact ⟨u, this.swap⟩
  · rintro ⟨u, C⟩
    exact ⟨u, Cen.comp (σ := τ) (b := p) (d := q) (p := 5) (q := 6) τ_inj (by rw [hp, hq]; exact C.swap)⟩

/-- `k` is not on the side of `i`, and `j` is. -/
theorem Good.bad {k i j : ℝ³} {p q : ℝ³} (o : 0 < br p q i (k - q)) (h : det3 (p - k) (q - k) (i - k) * det3 (p - k) (q - k) (j - k) ≤ 0) : 0 ≤ br p q k (j - q) := by
  rw [o_eq, o_eq, neg_mul_neg, br_anti k i] at h
  by_contra! k
  linarith [mul_pos o (neg_pos.2 k)]

theorem Good.bad' {k i j : ℝ³} {p q : ℝ³} (o : 0 < br p q k (i - q)) (h : det3 (p - k) (q - k) (i - k) * det3 (p - k) (q - k) (j - k) ≤ 0) : 0 ≤ br p q j (k - q) := by
  rw [o_eq, o_eq, neg_mul_neg, br_anti k j] at h
  by_contra! k
  linarith [mul_pos o (neg_pos.2 k)]

theorem Faces.isLocallyRupert (F : Faces x U V) (h1 : O x 1 2 * O x 1 3 ≤ 0) (h4 : O x 4 3 * O x 4 2 ≤ 0)
    (nC : ¬ ∃ u, Cen x 3 0 5 6 u) (h : (∃ u, Cen x 4 1 5 6 u) ∨ ¬ ∃ u, Cen x 2 4 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  obtain ⟨U', V', F', G⟩ | ⟨U', V', F', G⟩ := F.ring
  · exact G.isLocallyRupert F' (Good.bad' G.o2 h1) (Good.bad G.o4 h4) nC h L
  · refine of_swap L (G.isLocallyRupert F' (Good.bad' G.o2 ?_) (Good.bad G.o4 ?_) ?_ ?_ L)
    · change O (fun i => x (τ i)) 1 2 * O (fun i => x (τ i)) 1 3 ≤ 0
      rwa [O_swap 1 2, O_swap 1 3, neg_mul_neg]
    · change O (fun i => x (τ i)) 4 3 * O (fun i => x (τ i)) 4 2 ≤ 0
      rwa [O_swap 4 3, O_swap 4 2, neg_mul_neg]
    · rwa [cen_swap (by decide) (by decide)]
    · rwa [cen_swap (by decide) (by decide), cen_swap (by decide) (by decide)]

/-- The wide angle is at `0`. -/
theorem Faces.next (F : Faces x U V) (h : O x 1 0 * O x 1 4 ≤ 0) : (∃ u, Cen x 0 2 5 6 u) ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Cen x 3 0 5 6 (s • (x 5 - x 6) - (x 4 - x 6)) := by
  obtain ⟨U', V', F', G⟩ | ⟨U', V', F', G⟩ := F.ring
  · obtain ⟨z, K⟩ | ⟨s, s0, s1, K⟩ := G.rot.rot.rot.rot.next (Good.bad G.o1 h)
    · exact .inl ⟨z, F'.cen1 K⟩
    · exact .inr ⟨s, s0, s1, F'.cen4 K⟩
  · obtain ⟨z, K⟩ | ⟨s, s0, s1, K⟩ := G.rot.rot.rot.rot.next (Good.bad G.o1 (by
      change O (fun i => x (τ i)) 1 0 * O (fun i => x (τ i)) 1 4 ≤ 0
      rwa [O_swap 1 0, O_swap 1 4, neg_mul_neg]))
    · exact .inl ((cen_swap (by decide) (by decide)).1 ⟨z, F'.cen1 K⟩)
    · have C := F'.cen4 K
      refine .inr ⟨1 - s, by linarith, by linarith, ?_⟩
      have C' := back ττ ττ C
      rw [show (1 - s) • (x 5 - x 6) - (x 4 - x 6) = s • (x 6 - x 5) - (x 4 - x 5) by module]
      exact C'.swap

theorem _root_.MinimalityExtra.bipyramidHasAQuadrilateralOutlineNextToAWideAngle : BipyramidHasAQuadrilateralOutlineNextToAWideAngle := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h
  obtain ⟨u, C⟩ | ⟨s, s0, s1, C⟩ := Faces.next ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ h
  · exact .inl ⟨u, outline_of C⟩
  · refine .inr ⟨s, s0, s1, ?_⟩
    have := outline_of C.neg
    convert this using 1
    module

theorem _root_.MinimalityExtra.bipyramidWithoutAQuadrilateralOutlineIsLocallyRupert : BipyramidWithoutAQuadrilateralOutlineIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 nC h
  exact Faces.isLocallyRupert ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ h1 h4 (fun ⟨u, C⟩ => nC ⟨u, outline_of C⟩)
    (h.imp (fun ⟨u, C⟩ => ⟨u, cen_of C⟩) fun h ⟨u, C⟩ => h ⟨u, outline_of C⟩)

/-- The vertex `0` is balanced. -/
theorem Faces.bal (F : Faces x U V) (h1 : O x 1 2 * O x 1 3 ≤ 0) (h4 : O x 4 3 * O x 4 2 ≤ 0) : Bal x U V := by
  have key : ∀ {x U V}, Good x U V → O x 1 2 * O x 1 3 ≤ 0 → O x 4 3 * O x 4 2 ≤ 0 → 0 < O x 0 1 * O x 0 2 ∧ 0 < O x 0 4 * O x 0 3 := fun {x U V} G h1 h4 => by
    have DA : 0 < br (x 5) (x 6) (x 0) (x 2 - x 6) := G.rot.rot.wide (Good.bad G.o4 h4)
    have BD : 0 < br (x 5) (x 6) (x 3) (x 0 - x 6) := by
      have := G.rot.mirror.wide (by rw [br_flip']; exact Good.bad' G.o2 h1)
      rwa [br_flip'] at this
    constructor
    · rw [O, O, o_eq, o_eq, neg_mul_neg]; exact mul_pos G.o1 DA
    · rw [O, O, o_eq, o_eq, neg_mul_neg, br_anti (x 0), br_anti (x 0) (x 3), neg_mul_neg]; exact mul_pos G.o5 BD
  have r : 0 < O x 0 1 * O x 0 2 ∧ 0 < O x 0 4 * O x 0 3 := by
    obtain ⟨U', V', -, G⟩ | ⟨U', V', -, G⟩ := F.ring
    · exact key G h1 h4
    · have := key G (by rwa [O_swap 1 2, O_swap 1 3, neg_mul_neg]) (by rwa [O_swap 4 3, O_swap 4 2, neg_mul_neg])
      rwa [O_swap 0 1, O_swap 0 2, O_swap 0 4, O_swap 0 3, neg_mul_neg, neg_mul_neg] at this
  exact ⟨F.a0, F.a1, F.a2, F.a3, F.a4, F.b0, F.b1, F.b2, F.b3, F.b4, r.1, r.2⟩

/-- The rotation of the pentagon by three steps. -/
def σ : Fin 7 → Fin 7 := ![3, 4, 0, 1, 2, 5, 6]

theorem Faces.rot (F : Faces x U V) : Faces (fun i => x (σ i)) ![U 3, U 4, U 0, U 1, U 2] ![V 3, V 4, V 0, V 1, V 2] :=
  ⟨rename F.a3 σ (by decide), rename F.a4 σ (by decide), rename F.a0 σ (by decide), rename F.a1 σ (by decide), rename F.a2 σ (by decide),
    rename F.b3 σ (by decide), rename F.b4 σ (by decide), rename F.b0 σ (by decide), rename F.b1 σ (by decide), rename F.b2 σ (by decide)⟩

/-- The outline around `4` does not occur. -/
theorem Faces.finish (F : Faces x U V) (h1 : O x 1 2 * O x 1 3 ≤ 0) (h4 : O x 4 3 * O x 4 2 ≤ 0) (nC : ¬ ∃ u, Cen x 3 0 5 6 u)
    (h : (∃ u, Cen x 4 1 5 6 u) ∨ (¬ ∃ u, Cen x 1 3 5 6 u) ∨ ¬ ∃ u, Cen x 2 4 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  refine F.isLocallyRupert h1 h4 nC ?_ L
  rcases h with h | h | h
  · exact .inl h
  · exfalso
    -- the wide angle is at `3`
    have W : (∃ u, Cen x 3 0 5 6 u) ∨ ∃ u, Cen x 1 3 5 6 u := by
      have b : ∀ {u i j}, Cen (fun i => x (σ i)) i j 5 6 u → Cen x (σ i) (σ j) 5 6 u := fun C => back (σ' := ![2, 3, 4, 0, 1, 5, 6]) (by decide) (by decide) C
      exact (F.rot.next h4).imp (fun ⟨u, C⟩ => ⟨u, b C⟩) fun ⟨_, _, _, C⟩ => ⟨_, b C⟩
    exact W.elim nC h
  · exact .inr h

theorem _root_.MinimalityExtra.bipyramidWithOneBalancedVertexIsLocallyRupert : BipyramidWithOneBalancedVertexIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 hw hn h L
  have F : Faces x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
  have W := F.bal h1 h4
  have h' : (∃ u, Cen x 4 1 5 6 u) ∨ (¬ ∃ u, Cen x 1 3 5 6 u) ∨ ¬ ∃ u, Cen x 2 4 5 6 u :=
    h.imp (fun ⟨u, C⟩ => ⟨u, cen_of C⟩) (Or.imp (fun h ⟨u, C⟩ => h ⟨u, outline_of C⟩) fun h ⟨u, C⟩ => h ⟨u, outline_of C⟩)
  by_cases nC : ∃ u, Cen x 3 0 5 6 u
  · obtain ⟨u, C⟩ := nC
    have nE : ¬ ∃ u, Cen x 0 2 5 6 u := fun ⟨u', C'⟩ => W.pair C C' hw (fun ⟨r, r0, h⟩ => (hn r r0).1 h) (fun ⟨r, r0, h⟩ => (hn r r0).2.1 h)
      (fun ⟨r, r0, h⟩ => (hn r r0).2.2.1 h) (fun ⟨r, r0, h⟩ => (hn r r0).2.2.2 h)
    have back : ∀ {p q : Fin 7}, (∃ u, Cen (fun i => x (ρ i)) p q 5 6 u) → ∃ u, Cen x (ρ q) (ρ p) 5 6 u := fun ⟨u, C⟩ => ⟨u, (back ρρ ρρ C).flip⟩
    refine of_mirror L (F.mirror.finish h4 h1 (fun h => nE (back h)) ?_ L)
    rcases h' with ⟨u, C⟩ | h | h
    · exact .inl ⟨u, Cen.comp (σ := ρ) (b := 4) (d := 1) (p := 5) (q := 6) ρ_inj C.flip⟩
    · exact .inr (.inr fun k => h (back k))
    · exact .inr (.inl fun k => h (back k))
  · exact F.finish h1 h4 nC h' L

/-! ### Examples -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A bipyramid with one balanced vertex. The outline around `4` does not occur, and those around the other four vertices of the pentagon do. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, -3, -1], !₂[-1, -2, 2], !₂[0, 1, 1], !₂[1, 2, 0], !₂[0, 0, 3], !₂[0, 0, -3]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[9, -4, 3], !₂[5, -4, 3], !₂[-5, 2, 1], !₂[-1, 2, 1], !₂[3, 0, 1]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[9, -2, -3], !₂[-11, -2, -3], !₂[-13, 4, -1], !₂[-5, 4, -1], !₂[3, 0, -1]]

local macro "signs" : tactic => `(tactic| (constructor <;> simp [exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem ex_faces : Faces ex exU exV := by
  refine ⟨outer_of 9 ?_, outer_of 9 ?_, outer_of 3 ?_, outer_of 3 ?_, outer_of 3 ?_, outer_of 9 ?_, outer_of 9 ?_, outer_of 3 ?_, outer_of 3 ?_, outer_of 3 ?_⟩ <;> simp only [exU, exV] <;> face ex

theorem ex_side1 : O ex 1 2 * O ex 1 3 ≤ 0 := by simp [O, ex, det3]

theorem ex_side4 : O ex 4 3 * O ex 4 2 ≤ 0 := by simp [O, ex, det3]; norm_num

/-- The outline around `0`. -/
theorem ex_cen0 : Cen ex 4 1 5 6 !₂[-1, 0, 2] := ex_faces.cen0 (by signs)

/-- The outline around `1`. -/
theorem ex_cen1 : Cen ex 0 2 5 6 !₂[1, 4, 1] := ex_faces.cen1 (by signs)

theorem ex_wrong : ⟪exV 0, ex 2 - ex 3⟫ < 0 ∨ ⟪exU 0, ex 2 - ex 3⟫ < 0 ∨ 0 < ⟪exV 4, ex 2 - ex 3⟫ ∨ 0 < ⟪exU 4, ex 2 - ex 3⟫ := by
  simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

theorem ex_noView (r : ℝ) (r0 : 0 < r) :
    let v := r • (ex 6 - ex 0) - (ex 1 - ex 0)
    let v' := r • (ex 5 - ex 0) - (ex 1 - ex 0)
    let w := r • (ex 6 - ex 0) - (ex 4 - ex 0)
    let w' := r • (ex 5 - ex 0) - (ex 4 - ex 0)
    ¬ (⟪exU 2, v⟫ = 0 ∧ ⟪exV 2, v⟫ < 0 ∧ 0 < ⟪exV 3, v⟫ ∧ 0 < ⟪exU 4, v⟫) ∧
    ¬ (⟪exV 2, v'⟫ = 0 ∧ ⟪exU 2, v'⟫ < 0 ∧ 0 < ⟪exU 3, v'⟫ ∧ 0 < ⟪exV 4, v'⟫) ∧
    ¬ (⟪exU 2, w⟫ = 0 ∧ ⟪exV 2, w⟫ < 0 ∧ 0 < ⟪exV 1, w⟫ ∧ 0 < ⟪exU 0, w⟫) ∧
    ¬ (⟪exV 2, w'⟫ = 0 ∧ ⟪exU 2, w'⟫ < 0 ∧ 0 < ⟪exU 1, w'⟫ ∧ 0 < ⟪exV 0, w'⟫) := by
  simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

/-- The hypotheses of `BipyramidWithOneBalancedVertexIsLocallyRupert` hold for `ex`. -/
theorem ex_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  have F := ex_faces
  exact bipyramidWithOneBalancedVertexIsLocallyRupert ex exU exV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ex_side1 ex_side4 ex_wrong ex_noView (.inl ⟨_, outline_of ex_cen0⟩) L

/-- The outline around `4` does not occur in `ex`. -/
theorem ex_no4 : ¬ ∃ u, HasOutline ex u ![3, 5, 0, 6] := fun ⟨_, C⟩ =>
  (ex_faces.bal ex_side1 ex_side4).pair (cen_of C) ex_cen1 ex_wrong (fun ⟨r, r0, h⟩ => (ex_noView r r0).1 h) (fun ⟨r, r0, h⟩ => (ex_noView r r0).2.1 h)
    (fun ⟨r, r0, h⟩ => (ex_noView r r0).2.2.1 h) (fun ⟨r, r0, h⟩ => (ex_noView r r0).2.2.2 h)

/-- The hypotheses of `BipyramidWithoutAQuadrilateralOutlineIsLocallyRupert` hold for `ex`. -/
theorem ex_isLocallyRupert' (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  have F := ex_faces
  exact bipyramidWithoutAQuadrilateralOutlineIsLocallyRupert ex exU exV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ex_side1 ex_side4 ex_no4 (.inl ⟨_, outline_of ex_cen0⟩) L

/-- The hypotheses of `TwoQuadrilateralsWithACommonDiagonalAreLocallyRupert` hold for `ex`, with the outlines `1 5 3 6` and `4 5 2 6`. -/
theorem ex_isLocallyRupert'' (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  refine twoQuadrilateralsWithACommonDiagonalAreLocallyRupert 7 ex 1 3 4 2 5 6 !₂[1, 2, 0] !₂[1, -3, -2] (by decide) (by decide)
    (outline_of (ex_faces.cen2 (by signs))) (outline_of (ex_faces.cen3 (by signs)).flip) ?_ ?_ ?_ ?_ L <;> simp [ex, det3] <;> norm_num

/-- A bipyramid with an angle of exactly 180 degrees at `0`: The vertices `1` and `4` are in a plane with `5` and `6`. -/
noncomputable def ex' : Fin 7 → ℝ³ :=
  ![!₂[1, 2, 0], !₂[1, 3, 0], !₂[0, 2, 0], !₂[-2, -2, 1], !₂[-1, -3, -2], !₂[0, 0, 2], !₂[0, 0, -2]]

/-- The outer normals of `ex'` at the apex `5`. -/
noncomputable def exU' : Fin 5 → ℝ³ := ![!₂[2, 0, 1], !₂[-1, 1, 1], !₂[-3, 2, 2], !₂[5, -7, 4], !₂[14, -6, 1]]

/-- The outer normals of `ex'` at the apex `6`. -/
noncomputable def exV' : Fin 5 → ℝ³ := ![!₂[2, 0, -1], !₂[-1, 1, -1], !₂[-5, 2, -2], !₂[-9, 3, -4], !₂[6, -2, -1]]

theorem ex'_outline : (∃ u, HasOutline ex' u ![0, 5, 2, 6]) ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ HasOutline ex' (ex' 4 - (s • ex' 5 + (1 - s) • ex' 6)) ![3, 5, 0, 6] := by
  refine bipyramidHasAQuadrilateralOutlineNextToAWideAngle ex' exU' exV' (outer_of 2 ?_) (outer_of 2 ?_) (outer_of 4 ?_) (outer_of 8 ?_) (outer_of 2 ?_)
    (outer_of 2 ?_) (outer_of 2 ?_) (outer_of 4 ?_) (outer_of 8 ?_) (outer_of 2 ?_) ?_
  iterate 10 simp only [exU', exV']; face ex'
  simp [ex', det3]; norm_num

end MinimalityExtra.OneBalancedVertex
