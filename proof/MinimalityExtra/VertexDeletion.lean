module

public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Vertex-deletion redundancy and local-Rupert transfer (Task 27)

General lemmas supporting the single-deletion investigations (`7f/TASKS.md` #27):

1. `convexHull_erase_eq_of_mem`: If `v ∈ convexHull ℝ (V.erase v)`, then
   deleting `v` does not change the convex hull (`convexHull ℝ (V.erase v) = convexHull ℝ V`).
2. `isLocallyRupert_erase_iff_of_mem_hull`: When `v` is redundant
   (`v ∈ convexHull ℝ (V.erase v)`), `IsLocallyRupert (V.erase v) ↔ IsLocallyRupert V`.
3. `isLocallyRupert_of_subset_same_hull`: Adding any finite set of points in
   `convexHull ℝ W` to `W` preserves `IsLocallyRupert` identically.
4. `isLocallyRupert_of_deletion_witness`: If a deletion `W = V.erase v` (not
   necessarily redundant!) admits a strict inward motion at view `u` and its
   convex hull covers every shadow fiber of `V` along `u`, then `V` itself is
   locally Rupert (`IsLocallyRupert V`).
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace MinimalityExtra.VertexDeletion

/-- **Redundant vertex deletion preserves the convex hull (Task 27):** -/
theorem convexHull_erase_eq_of_mem [DecidableEq ℝ³] {V : Finset ℝ³} {v : ℝ³}
    (hmem : v ∈ convexHull ℝ (↑(V.erase v) : Set ℝ³)) :
    convexHull ℝ (↑(V.erase v) : Set ℝ³) = convexHull ℝ (V : Set ℝ³) := by
  apply Set.Subset.antisymm
  · exact convexHull_mono (by intro x hx; exact (Finset.mem_erase.mp hx).2)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    by_cases hxv : x = v
    · subst hxv; exact hmem
    · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)

/-- **Local-Rupert equivalence under redundant vertex deletion (Task 27):** -/
theorem isLocallyRupert_erase_iff_of_mem_hull [DecidableEq ℝ³] {V : Finset ℝ³} {v : ℝ³}
    (hmem : v ∈ convexHull ℝ (↑(V.erase v) : Set ℝ³)) :
    IsLocallyRupert (V.erase v) ↔ IsLocallyRupert V := by
  simp only [IsLocallyRupert, convexHull_erase_eq_of_mem hmem]

/-- **Adjoining points in the convex hull preserves `IsLocallyRupert` (Task 27):** -/
theorem isLocallyRupert_of_subset_same_hull {W V : Finset ℝ³}
    (hWV : W ⊆ V) (hVW : (V : Set ℝ³) ⊆ convexHull ℝ (W : Set ℝ³)) :
    IsLocallyRupert W ↔ IsLocallyRupert V := by
  have hhull : convexHull ℝ (W : Set ℝ³) = convexHull ℝ (V : Set ℝ³) :=
    Set.Subset.antisymm
      (convexHull_mono hWV)
      (convexHull_min hVW (convex_convexHull ℝ _))
  simp only [IsLocallyRupert, hhull]

/-- **Local Rupert transfer from a single-vertex deletion witness (Task 27):**
If `W = V.erase v` is nonempty, `FreeAt W u`, and `v` projects along `u` into
`convexHull ℝ W`, then `V` is locally Rupert (`IsLocallyRupert V`). -/
theorem isLocallyRupert_of_deletion_witness [DecidableEq ℝ³]
    {V : Finset ℝ³} {v u : ℝ³}
    (hWne : (V.erase v).Nonempty)
    (hproj : ∃ s : ℝ, v + s • u ∈ convexHull ℝ (↑(V.erase v) : Set ℝ³))
    (hfree : FreeAt (V.erase v) u) :
    IsLocallyRupert V := by
  have hsh : ∀ x ∈ V, ∃ s : ℝ, x + s • u ∈ convexHull ℝ (↑(V.erase v) : Set ℝ³) := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; exact hproj
    · exact ⟨0, by simpa using subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)⟩
  exact freeViewOfSomeVerticesIsEnough V (V.erase v) u
    (Finset.erase_subset v V) hWne hsh hfree

end MinimalityExtra.VertexDeletion
