module

public import Minimality.LexCell
public import Minimality.Type24SAT.Facets24
public import MinimalityLibrary.VertexOfDegreeThree

/-!
# Two views along an edge of type 24

A solid of type 24 has the faces 012, 016, 025, 0345, 046, 126, 235, 236, 346. The vertex 5 has only the neighbors 0, 2, 3, so the segments 56 and
51 pass through the triangle 023 (`VertexOfDegreeThree.lean`). This needs nothing but the faces.

Look along the edge 23. The faces 235 and 236 are seen as lines. Suppose that the vertex 3 is farther than 2 from the plane of the face 016, and
nearer than 2 to the plane of the face 046. The direction of the other five faces is clear, since each of them contains one end of the edge.
(Without the first condition, the vertex 1 is on the outline too, and without the second one, the vertex 4 is.) Tilt the view a little toward the
vertex 0, or away from it. The outline is then 0536 or 0526. Up is the direction from 2 to 3. The first outline has one peak if 5 and 6 are not both
higher than 0 and 3, and not both lower. The segment 56 excludes the case that both are higher than 0 and 3, since then they would be higher than 2,
too. So the first outline is good if 5 or 6 is higher than 0. In the same way, the second one is good if 5 or 6 is lower than 0. If 0, 5 and 6 have
the same height, the tilt decides, and an obtuse angle makes 5 or 6 higher than 0 in the first view.

The type has a symmetry that swaps 2 with 6, and 4 with 5. So the same is true for the edge 63, with the faces 012 and 025.

**When to use it.** For a new proof about type 24. The present one is a certificate for some of the solids with an obtuse corner, and a long case
analysis for the others. The conditions on the two faces exclude just the solids of the long part, so this file is only a start there: the segments
56 and 51 pass through the triangle 023 in these solids, too.

* `heights`: what the segment 56 says about the heights of 0, 2, 3, 5, 6 at any view.
* `hasInwardMotion_of_outline_0536`, `hasInwardMotion_of_outline_0526`: when each of the two views is good.
* `hasInwardMotion_of_edge_23`: one of the two views is good.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityLibrary.EdgeViewsOfType24

open VertexOfDegreeThree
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

end MinimalityLibrary.EdgeViewsOfType24
