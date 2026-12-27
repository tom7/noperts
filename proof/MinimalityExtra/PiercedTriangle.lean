module

public import MinimalityExtra
public import Minimality.LexCell
public import Minimality.Type24SAT.Facets24

/-!
# The triangle of the neighbors of a vertex of degree 3, and two views of type 24

Proof of `SegmentFromVertexOfDegreeThreeMeetsTriangle` and `TwoViewsAlongAnEdgeOfType24` of `MinimalityExtra.lean`.

* A vertex `v` with only three neighbors is the tip of a cone with three faces. Another vertex `w` that is on none of these faces is
  strictly inside the cone, and it is beyond the triangle of the three neighbors. So the segment `vw` passes through this triangle
  (`exists_crossing`). `exists_crossing_of_faces` reads the hypotheses off the list of the faces of a type.
* In type 24 the vertices 1, 4 and 5 have degree 3. The segments 56 and 51 pass through the triangle 023 (`segment_56_meets_023`,
  `segment_51_meets_023`). This needs nothing but the faces.
* So at each view, 5 and 6 are not both higher and not both lower than the triangle 023. At the view along 23 this excludes one of the two
  ways in which the outlines 0536 and 0526 can have two peaks. `hasInwardMotion_of_outline_0536` and `hasInwardMotion_of_outline_0526` say
  when each of the two views is good, with the weakest conditions on the faces 016 and 046 that give the outline.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace PiercedTriangle

/-! ### The cone at a vertex of degree 3 -/

/-- **Coordinates from three planes.** The plane `ℓ i = 0` contains the vectors `e j` with `j ≠ i`, but not `e i`. Then the coordinate of a
vector `p` along `e i` is `ℓ i p / ℓ i (e i)`. -/
theorem eq_sum_of_planes {ℓ : Fin 3 → ℝ³ →ₗ[ℝ] ℝ} {e : Fin 3 → ℝ³} (hd : ∀ i, ℓ i (e i) ≠ 0) (h0 : ∀ i j, j ≠ i → ℓ i (e j) = 0) (p : ℝ³) :
    p = ∑ i, (ℓ i p / ℓ i (e i)) • e i := by
  have coord : ∀ (g : Fin 3 → ℝ) i, ℓ i (∑ j, g j • e j) = g i * ℓ i (e i) := by
    intro g i
    rw [map_sum, sum_eq_single i (fun j _ hj => by rw [map_smul, h0 i j hj, smul_zero]) (fun h => absurd (mem_univ i) h), map_smul, smul_eq_mul]
  have li : LinearIndependent ℝ e := Fintype.linearIndependent_iff.2 fun g hg i =>
    (mul_eq_zero.1 ((coord g i).symm.trans (by rw [hg, map_zero]))).resolve_right (hd i)
  have hp : p ∈ Submodule.span ℝ (Set.range e) := by
    rw [li.span_eq_top_of_card_eq_finrank (by simp)]
    trivial
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hp
  exact sum_congr rfl fun i _ => by rw [coord g i, mul_div_cancel_right₀ _ (hd i)]

/-- **A segment through the triangle at a tip.** The three planes `ℓ i = ℓ i v` go through `v`. The points `y i` are on the three edges of
the cone at `v`, and `w` is strictly inside the cone, but not in the tetrahedron `v`, `y 0`, `y 1`, `y 2`. Then the segment `vw` passes
through the interior of the triangle of the `y i`. -/
theorem exists_crossing {ℓ : Fin 3 → ℝ³ →ₗ[ℝ] ℝ} {v w : ℝ³} {y : Fin 3 → ℝ³} (hd : ∀ i, ℓ i (y i - v) < 0) (h0 : ∀ i j, j ≠ i → ℓ i (y j - v) = 0)
    (hin : ∀ i, ℓ i (w - v) < 0) (hw : w ∉ convexHull ℝ (insert v (Set.range y))) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • y i ∈ openSegment ℝ v w := by
  -- the coordinates of `w` along the three edges
  obtain ⟨c, hc, hwc⟩ : ∃ c : Fin 3 → ℝ, (∀ i, 0 < c i) ∧ w - v = ∑ i, c i • (y i - v) :=
    ⟨_, fun i => div_pos_of_neg_of_neg (hin i) (hd i), eq_sum_of_planes (fun i => (hd i).ne) h0 (w - v)⟩
  have hS : ∑ i, c i • y i = w - v + (∑ i, c i) • v := by
    rw [hwc, sum_smul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_sub, sub_add_cancel]
  -- the point `w` is beyond the triangle, or else it would be in the tetrahedron
  have h1 : 1 < ∑ i, c i := by
    by_contra! hle
    refine hw ?_
    have hy : ∀ i, y i ∈ convexHull ℝ (insert v (Set.range y)) := fun i => subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)
    have hv : v ∈ convexHull ℝ (insert v (Set.range y)) := subset_convexHull ℝ _ (Or.inl rfl)
    have hmem := (convex_convexHull ℝ (insert v (Set.range y))).sum_mem (t := univ) (w := fun o : Option (Fin 3) => o.elim (1 - ∑ i, c i) c)
      (z := fun o => o.elim v y) (by rintro (_ | i) -; exacts [sub_nonneg.2 hle, (hc i).le]) (by simp [Fintype.sum_option])
      (by rintro (_ | i) -; exacts [hv, hy i])
    rw [Fintype.sum_option] at hmem
    simp only [Option.elim_none, Option.elim_some] at hmem
    rw [hS] at hmem
    convert hmem using 1
    module
  have hs : 0 < ∑ i, c i := by linarith only [h1]
  refine ⟨fun i => (∑ i, c i)⁻¹ * c i, fun i => mul_pos (inv_pos.2 hs) (hc i), by rw [← mul_sum, inv_mul_cancel₀ hs.ne'],
    1 - (∑ i, c i)⁻¹, (∑ i, c i)⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ h1), inv_pos.2 hs, sub_add_cancel _ _, ?_⟩
  simp only [mul_smul]
  rw [← smul_sum, hS, smul_add, smul_smul, inv_mul_cancel₀ hs.ne']
  module

/-- **The same from a list of faces.** The faces `t 0`, `t 1`, `t 2` contain the vertex `v`, but not `w`, and each `y i` is on the two faces
`t j` with `j ≠ i`. The vertex `w` is the only one that is on all faces in the set `R`. For a given type, all of this can be decided. -/
theorem exists_crossing_of_faces {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : Minimality.H21.S0xFac m S x) {v w : Fin n} {y : Fin 3 → Fin n}
    {t : Fin 3 → Fin m} (R : Finset (Fin m)) (h : ∀ i, v ∈ S (t i) ∧ w ∉ S (t i) ∧ y i ∉ S (t i) ∧ ∀ j, j ≠ i → y j ∈ S (t i))
    (hw : ∀ r ∈ R, w ∈ S r) (hR : ∀ j, j ≠ w → ∃ r ∈ R, j ∉ S r) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • x (y i) ∈ openSegment ℝ (x v) (x w) := by
  have value : ∀ i k, innerₗ ℝ³ (F.N (t i)) (x k - x v) = F.f (t i) (x k) := fun i k => by
    rw [innerₗ_apply_apply, F.inner_sub, F.zero _ v (h i).1, sub_zero]
  refine exists_crossing (ℓ := fun i => innerₗ ℝ³ (F.N (t i))) (fun i => (value i _).trans_lt (F.neg _ _ (h i).2.2.1))
    (fun i j hj => (value i _).trans (F.zero _ _ ((h i).2.2.2 j hj))) (fun i => (value i _).trans_lt (F.neg _ _ (h i).2.1)) fun hmem => ?_
  -- the sum of the normals of the faces in `R` is an outer normal at `w` alone
  have low : ∀ j, j ≠ w → ⟪∑ r ∈ R, F.N r, x j⟫ < ⟪∑ r ∈ R, F.N r, x w⟫ := by
    intro j hj
    rw [← sub_neg, ← inner_sub_right, sum_inner, sum_congr rfl fun r hr => (F.inner_sub r j w).trans (by rw [F.zero r w (hw r hr), sub_zero])]
    obtain ⟨r, hr, hjr⟩ := hR j hj
    exact sum_neg' (fun r _ => F.le r j) ⟨r, hr, F.neg r j hjr⟩
  have hsub : insert (x v) (Set.range fun i => x (y i)) ⊆ {p | ⟪∑ r ∈ R, F.N r, p⟫ < ⟪∑ r ∈ R, F.N r, x w⟫} := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact low v fun e => (h 0).2.1 (e ▸ (h 0).1)
    · exact low (y i) fun e => (h (i + 1)).2.1 (e ▸ (h (i + 1)).2.2.2 i ((by decide : ∀ i : Fin 3, i ≠ i + 1) i))
  have hlt : ⟪∑ r ∈ R, F.N r, x w⟫ < ⟪∑ r ∈ R, F.N r, x w⟫ := convexHull_min hsub (convex_halfSpace_lt (innerₗ ℝ³ (∑ r ∈ R, F.N r)).isLinear _) hmem
  exact lt_irrefl _ hlt

/-! ### Type 24: the segments 56 and 51 pass through the triangle 023 -/

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell

variable {x : Fin 7 → ℝ³}

/-- **The segment 56 passes through the triangle 023** in every solid of type 24. The faces at the vertex 5 are 025, 0345 and 235. -/
theorem segment_56_meets_023 (F : S0xFac 9 s0x_S24 x) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ a • x 0 + b • x 2 + c • x 3 ∈ openSegment ℝ (x 5) (x 6) := by
  obtain ⟨a, ha, h1, h⟩ := exists_crossing_of_faces F (v := 5) (w := 6) (y := ![0, 2, 3]) (t := ![6, 3, 2]) {1, 7} (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three] at h1 h
  exact ⟨a 0, a 1, a 2, ha 0, ha 1, ha 2, h1, h⟩

/-- The segment 51 passes through the triangle 023, too. -/
theorem segment_51_meets_023 (F : S0xFac 9 s0x_S24 x) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ a • x 0 + b • x 2 + c • x 3 ∈ openSegment ℝ (x 5) (x 1) := by
  obtain ⟨a, ha, h1, h⟩ := exists_crossing_of_faces F (v := 5) (w := 1) (y := ![0, 2, 3]) (t := ![6, 3, 2]) {0, 1, 5} (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three] at h1 h
  exact ⟨a 0, a 1, a 2, ha 0, ha 1, ha 2, h1, h⟩

/-- **The heights of 5 and 6.** In a direction in which 2 is lower than 3, one of the vertices 5 and 6 is lower than 0 or 3, and one of them
is higher than 0 or 2. -/
theorem heights (F : S0xFac 9 s0x_S24 x) {u : ℝ³} (h : ⟪x 2, u⟫ < ⟪x 3, u⟫) :
    min ⟪x 5, u⟫ ⟪x 6, u⟫ < max ⟪x 0, u⟫ ⟪x 3, u⟫ ∧ min ⟪x 0, u⟫ ⟪x 2, u⟫ < max ⟪x 5, u⟫ ⟪x 6, u⟫ := by
  obtain ⟨a, b, c, ha, hb, hc, habc, s, t, hs, ht, hst, e⟩ := segment_56_meets_023 F
  -- the height of the point where they meet, computed twice
  have e' := congrArg (fun p => ⟪p, u⟫) e
  simp only [inner_add_left, real_inner_smul_left] at e'
  set z := fun i => ⟪x i, u⟫
  constructor
  · set m := min (z 5) (z 6)
    set M := max (z 0) (z 3)
    have low : m ≤ s * z 5 + t * z 6 := by
      linear_combination -m * hst + mul_le_mul_of_nonneg_left (min_le_left (z 5) (z 6)) hs.le + mul_le_mul_of_nonneg_left (min_le_right (z 5) (z 6)) ht.le
    have high : a * z 0 + b * z 2 + c * z 3 < M := by
      linear_combination M * habc + mul_le_mul_of_nonneg_left (le_max_left (z 0) (z 3)) ha.le +
        mul_lt_mul_of_pos_left (h.trans_le (le_max_right (z 0) (z 3))) hb + mul_le_mul_of_nonneg_left (le_max_right (z 0) (z 3)) hc.le
    linarith only [low, high, e']
  · set m := min (z 0) (z 2)
    set M := max (z 5) (z 6)
    have low : m < a * z 0 + b * z 2 + c * z 3 := by
      linear_combination -m * habc + mul_le_mul_of_nonneg_left (min_le_left (z 0) (z 2)) ha.le +
        mul_le_mul_of_nonneg_left (min_le_right (z 0) (z 2)) hb.le + mul_lt_mul_of_pos_left ((min_le_right (z 0) (z 2)).trans_lt h) hc
    have high : s * z 5 + t * z 6 ≤ M := by
      linear_combination M * hst + mul_le_mul_of_nonneg_left (le_max_left (z 5) (z 6)) hs.le + mul_le_mul_of_nonneg_left (le_max_right (z 5) (z 6)) ht.le
    linarith only [low, high, e']

/-! ### Type 24: the two views along the edge 23 -/

/-- The outline of the first view. -/
def rim0536 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

/-- The outline of the second view. -/
def rim0526 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

/-- From a vertex `s` on a face to a vertex `p` that is not on it, one goes against the outer normal. -/
theorem neg_inner_pos (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (p s : Fin 7) (hp : p ∉ s0x_S24 t) (hs : s ∈ s0x_S24 t) : 0 < -⟪F.N t, x p - x s⟫ := by
  rw [← inner_neg_right, neg_sub]
  exact off24 F t s p hs hp

/-- Along the edge 23, the vertex 3 is higher than the vertex 2. -/
theorem two_lt_three (F : S0xFac 9 s0x_S24 x) : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
  rw [← sub_pos, ← inner_sub_left, real_inner_self_pos, sub_ne_zero]
  exact (Minimality.H24.SAT.inj_of_fac F).ne (by decide)

/-- **The view along 23, tilted toward the vertex 0.** The outline is 0536. From this side, the faces 235 and 236 are hidden. The face 016
has to be hidden (`h016`). The face 046 has to be visible, or it may be seen as a line, since the tilt makes it visible (`h046`). The view
is good if 5 or 6 is higher than 0. The same height is enough if the angle at 0 between 2 and this vertex is obtuse. -/
theorem hasInwardMotion_of_outline_0536 (F : S0xFac 9 s0x_S24 x) (h016 : ⟪F.N 1, x 3 - x 2⟫ < 0) (h046 : 0 ≤ ⟪F.N 4, x 3 - x 2⟫)
    {j : Fin 7} (hj : j = 5 ∨ j = 6)
    (h : ⟪x 0, x 3 - x 2⟫ < ⟪x j, x 3 - x 2⟫ ∨ ⟪x 0, x 3 - x 2⟫ = ⟪x j, x 3 - x 2⟫ ∧ ⟪x j - x 0, x 2 - x 0⟫ < 0) :
    HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_lexCell (c := rim0536) (U := {3, 4, 8}) (Dn := {0, 1, 2, 5, 6, 7}) le_rfl F (Minimality.H24.SAT.inj_of_fac F) (by decide)
    (by decide) (x 3 - x 2) (x 0 - x 2) 0 ?_ ?_ (robUniLex_four_of_mixed ?_ ?_)
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨Or.inl (off24 F 3 3 2 (by decide) (by decide)), h046.lt_or_eq.imp_right fun e => ⟨e.symm, Or.inl (off24 F 4 0 2 (by decide) (by decide))⟩,
      Or.inl (off24 F 8 3 2 (by decide) (by decide))⟩
  · have edgeOn : ∀ t, 2 ∈ s0x_S24 t → 3 ∈ s0x_S24 t → 0 ∉ s0x_S24 t → LexPos3 (-⟪F.N t, x 3 - x 2⟫) (-⟪F.N t, x 0 - x 2⟫) (-⟪F.N t, (0 : ℝ³)⟫) :=
      fun t h2 h3 h0 => Or.inr ⟨by rw [perp24 F t 3 2 h3 h2, neg_zero], Or.inl (neg_inner_pos F t 0 2 h0 h2)⟩
    simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨Or.inl (neg_inner_pos F 0 3 2 (by decide) (by decide)), Or.inl (neg_pos.2 h016), Or.inl (neg_inner_pos F 2 3 2 (by decide) (by decide)),
      Or.inl (neg_inner_pos F 5 3 2 (by decide) (by decide)), edgeOn 6 (by decide) (by decide) (by decide), edgeOn 7 (by decide) (by decide) (by decide)⟩
  · -- 5 or 6 is higher than 0
    have hlex : LexLt3 (⟪x 0, x 3 - x 2⟫, ⟪x 0, x 0 - x 2⟫, ⟪x 0, (0 : ℝ³)⟫) (⟪x j, x 3 - x 2⟫, ⟪x j, x 0 - x 2⟫, ⟪x j, (0 : ℝ³)⟫) := by
      refine h.imp sub_pos.2 fun h => ⟨sub_eq_zero.2 h.1.symm, Or.inl ?_⟩
      rw [← inner_sub_left, ← neg_sub (x 2), inner_neg_right]
      exact neg_pos.2 h.2
    rcases hj with rfl | rfl
    exacts [⟨(0, 1), by decide, hlex⟩, ⟨(0, 3), by decide, hlex⟩]
  · -- 5 or 6 is lower than 0 or 3
    rcases min_lt_iff.1 (heights F (two_lt_three F)).1 with h | h <;> rcases lt_max_iff.1 h with h | h
    exacts [⟨(0, 1), by decide, Or.inl (sub_pos.2 h)⟩, ⟨(2, 1), by decide, Or.inl (sub_pos.2 h)⟩, ⟨(0, 3), by decide, Or.inl (sub_pos.2 h)⟩,
      ⟨(2, 3), by decide, Or.inl (sub_pos.2 h)⟩]

/-- **The view along 23, tilted away from the vertex 0.** The outline is 0526. From this side, the faces 235 and 236 are visible. The face
046 has to be visible (`h046`). The face 016 has to be hidden, or it may be seen as a line, since the tilt hides it (`h016`). The view is
good if 5 or 6 is lower than 0. -/
theorem hasInwardMotion_of_outline_0526 (F : S0xFac 9 s0x_S24 x) (h016 : ⟪F.N 1, x 3 - x 2⟫ ≤ 0) (h046 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    {j : Fin 7} (hj : j = 5 ∨ j = 6) (h : ⟪x j, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) : HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_lexCell (c := rim0526) (U := {3, 4, 6, 7, 8}) (Dn := {0, 1, 2, 5}) le_rfl F (Minimality.H24.SAT.inj_of_fac F) (by decide)
    (by decide) (x 3 - x 2) (x 2 - x 0) 0 ?_ ?_ (robUniLex_four_of_mixed ?_ ?_)
  · have edgeOn : ∀ t, 2 ∈ s0x_S24 t → 3 ∈ s0x_S24 t → 0 ∉ s0x_S24 t → LexPos3 ⟪F.N t, x 3 - x 2⟫ ⟪F.N t, x 2 - x 0⟫ ⟪F.N t, (0 : ℝ³)⟫ :=
      fun t h2 h3 h0 => Or.inr ⟨perp24 F t 3 2 h3 h2, Or.inl (off24 F t 2 0 h2 h0)⟩
    simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨Or.inl (off24 F 3 3 2 (by decide) (by decide)), Or.inl h046, edgeOn 6 (by decide) (by decide) (by decide),
      edgeOn 7 (by decide) (by decide) (by decide), Or.inl (off24 F 8 3 2 (by decide) (by decide))⟩
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨Or.inl (neg_inner_pos F 0 3 2 (by decide) (by decide)),
      (neg_nonneg.2 h016).lt_or_eq.imp_right fun e => ⟨e.symm, Or.inl (neg_inner_pos F 1 2 0 (by decide) (by decide))⟩,
      Or.inl (neg_inner_pos F 2 3 2 (by decide) (by decide)), Or.inl (neg_inner_pos F 5 3 2 (by decide) (by decide))⟩
  · -- 5 or 6 is higher than 0 or 2
    rcases lt_max_iff.1 (heights F (two_lt_three F)).2 with h | h <;> rcases min_lt_iff.1 h with h | h
    exacts [⟨(0, 1), by decide, Or.inl (sub_pos.2 h)⟩, ⟨(2, 1), by decide, Or.inl (sub_pos.2 h)⟩, ⟨(0, 3), by decide, Or.inl (sub_pos.2 h)⟩,
      ⟨(2, 3), by decide, Or.inl (sub_pos.2 h)⟩]
  · -- 5 or 6 is lower than 0
    rcases hj with rfl | rfl
    exacts [⟨(0, 1), by decide, Or.inl (sub_pos.2 h)⟩, ⟨(0, 3), by decide, Or.inl (sub_pos.2 h)⟩]

/-- **One of the two views is good**, except if 0, 5 and 6 have the same height along 23 and neither of the angles 205 and 206 is obtuse. -/
theorem hasInwardMotion_of_edge_23 (F : S0xFac 9 s0x_S24 x) (h016 : ⟪F.N 1, x 3 - x 2⟫ < 0) (h046 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    {j : Fin 7} (hj : j = 5 ∨ j = 6) (h : ⟪x j - x 0, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 2 - x 0, x j - x 0⟫ < 0) : HasInwardMotion (univ.image x) := by
  rw [inner_sub_left, sub_ne_zero, real_inner_comm (x j - x 0)] at h
  rcases lt_trichotomy ⟪x 0, x 3 - x 2⟫ ⟪x j, x 3 - x 2⟫ with h' | h' | h'
  · exact hasInwardMotion_of_outline_0536 F h016 h046.le hj (Or.inl h')
  · exact hasInwardMotion_of_outline_0536 F h016 h046.le hj (Or.inr ⟨h', h.resolve_left fun hne => hne h'.symm⟩)
  · exact hasInwardMotion_of_outline_0526 F h016.le h046 hj h'

end PiercedTriangle

open PiercedTriangle

/-- Proof of `SegmentFromVertexOfDegreeThreeMeetsTriangle`. -/
theorem segmentFromVertexOfDegreeThreeMeetsTriangle : SegmentFromVertexOfDegreeThreeMeetsTriangle := by
  intro V v w χ y hci hv hw hin
  have value : ∀ i p, (χ i).linear (p - v) = χ i p := fun i p => by
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, (hv.2 i).2.1, vsub_eq_sub, sub_zero]
  have on : ∀ i j, j ≠ i → χ i (y j) = 0 := by
    intro i j hj
    have hj' : i = j + 1 ∨ i = j + 2 := by revert i j; decide
    rcases hj' with rfl | rfl
    exacts [(hv.2 j).2.2.2.2.1, (hv.2 j).2.2.2.2.2]
  refine exists_crossing (ℓ := fun i => (χ i).linear) (fun i => (value i _).trans_lt (hv.2 i).2.2.2.1) (fun i j hj => (value i _).trans (on i j hj))
    (fun i => (value i w).trans_lt (hin i)) fun hmem => ?_
  -- the vertex `w` is not in the convex hull of the other vertices
  refine (convexIndependent_set_iff_notMem_convexHull_sdiff.1 hci w hw) (convexHull_mono ?_ hmem)
  rintro _ (rfl | ⟨(i : ZMod 3), rfl⟩)
  · exact ⟨hv.1, fun e => (hin 0).ne (by rw [← Set.mem_singleton_iff.1 e, (hv.2 0).2.1])⟩
  · exact ⟨(hv.2 i).2.2.1, fun e => (hin (i + 1)).ne (by rw [← Set.mem_singleton_iff.1 e, (hv.2 i).2.2.2.2.1])⟩

/-- Proof of `TwoViewsAlongAnEdgeOfType24`. -/
theorem twoViewsAlongAnEdgeOfType24 : TwoViewsAlongAnEdgeOfType24 := by
  intro x N S hN h016 h046 h
  -- the number `⟪N t, ·⟫` on the face `t`
  have hne : ∀ t : Fin 9, ∃ i, i ∈ Minimality.T24.SAT.s0x_S24 t := by decide
  choose q hq using hne
  let F : Minimality.H21.S0xFac 9 Minimality.T24.SAT.s0x_S24 x :=
    { f := fun t p => ⟪N t, p⟫ - ⟪N t, x (q t)⟫
      N := N
      hN := fun t y z => by rw [inner_sub_right, sub_sub_sub_cancel_right]
      zero := fun t i hi => sub_eq_zero.2 ((hN t (q t) (hq t) i).1 hi)
      neg := fun t i hi => sub_neg.2 ((hN t (q t) (hq t) i).2 hi) }
  have h1 : ⟪F.N 1, x 3 - x 2⟫ < 0 := by rw [inner_sub_right]; exact sub_neg.2 h016
  have h4 : 0 < ⟪F.N 4, x 3 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 h046
  rcases h with h | h | h | h
  exacts [(hasInwardMotion_of_edge_23 F h1 h4 (Or.inl rfl) (Or.inl h)).isLocallyRupert,
    (hasInwardMotion_of_edge_23 F h1 h4 (Or.inr rfl) (Or.inl h)).isLocallyRupert,
    (hasInwardMotion_of_edge_23 F h1 h4 (Or.inl rfl) (Or.inr h)).isLocallyRupert,
    (hasInwardMotion_of_edge_23 F h1 h4 (Or.inr rfl) (Or.inr h)).isLocallyRupert]

end MinimalityExtra
