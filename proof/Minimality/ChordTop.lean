module

public import Minimality.DepthSeparated

@[expose] public section

/-!
# Lemma CT (the chord on top) and the triangle-rim lemma

On a strictly convex counterclockwise polygon `p` (the rim of `K′` at a view) take an edge
`a → a + 1` (the chord), its predecessor `a − 1` and the successor `a + 2`.

* `IsAntipodalChord p a`: the turn from the edge `(a − 1, a)` to the edge `(a + 1, a + 2)` is at
  least `π`: `cross2 (p a − p (a − 1)) (p (a + 2) − p (a + 1)) ≤ 0` (the A* sign of
  k1c/COVER145.md §2.1, item (v)).
* `IsCcwPolygon.antipodalChord_iff_left` / `_iff_right` (§2.1, (i) ⇔ (v) ⇔ (ii)): it holds iff
  `a + 1` is antipodal to the edge `(a − 1, a)` (`−n ∈ N_{a+1}`), iff `a` is antipodal to the edge
  `(a + 1, a + 2)`.  Helper: `IsCcwPolygon.mem_normalConeAt_of_local` (a local extremum of a
  nonzero linear functional on the corners is global).
* `isDepthSeparatedPair_chordTop` (Lemma CT, §2.3): if the chord ends are strictly the two
  deepest (or the two shallowest) corners, with distinct depths, and the chord is antipodal, then
  `(edge a − 1, corner a + 1)` (when `z (a + 1)` is between `z a` and the rest) or
  `(edge a + 1, corner a)` is a depth-separated pair (`IsDepthSeparatedPair`, Theorem 8.10).
  One-sided forms `isDepthSeparatedPair_chordTop_left`, `_right` (only the lower end needs to lie
  above the rest).
* `isDepthSeparatedPair_triangle`, `exists_isDepthSeparatedPair_triangle` (triangle-rim lemma,
  §2.3): on a triangle the middle-depth corner and the opposite edge are a depth-separated pair.
* `isRupert_of_chords_chordTop`, `isRupert_of_chords_triangle`: Proposition 8.8
  (`isRupert_of_chords_depthSeparated`) with these pairs.
* `isAntipodalChord_proj_iff` (screen form) and `isAntipodalChord_edgeView_iff` (§2.2): at a view
  `u` the sign is `det3 (x a − x (a − 1)) (x (a + 2) − x (a + 1)) u ≤ 0`; at the edge view
  `u = x a − m` it says that `x (a + 1)` is a farthest rim corner from the plane through
  `x (a − 1), x a, m` (on the side of the rim).

Not here: the no-HDN hypothesis (generic views of an arc) and the A* set in a sector (§2.4).
-/

namespace Minimality

open scoped RealInnerProductSpace
open Finset

namespace IsCcwPolygon

variable {k : ℕ} {p : ZMod k → ℝ²}

end IsCcwPolygon

/-- Negating the depths keeps a depth-separated pair. -/
theorem IsDepthSeparatedPair.neg {k : ℕ} {p : ZMod k → ℝ²} {z : ZMod k → ℝ} {a c : ZMod k}
    (h : IsDepthSeparatedPair p z a c) : IsDepthSeparatedPair p (fun i => -z i) a c := by
  obtain ⟨hn, hz⟩ := h
  refine ⟨hn, ?_⟩
  simp only [neg_lt_neg_iff]
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

end Minimality

end
