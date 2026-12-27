module

public import Minimality
public import CompactSeptopert.Bridge
public import Nopert3D
public import Nopert4D
public import Nopert5D
public import NopertHighD

/-!
# The vertex count of the smallest possible nopert is seven.

This file brings together results from the rest of the repository,
proving the main theorems in MainTheorem.

See `BUILDING.md` for more details.

-/

@[expose] public section

local notation "E" k => EuclideanSpace ℝ (Fin k)

open Septopert

/-- Every nontrivial convex polyhedron with fewer than 7 vertices is Rupert. -/
theorem notExistsNonRupertPolyhedronBelowSizeSeven :
    NotExistsNonRupertPolyhedronBelowSizeSeven := by
  rintro ⟨V, hcard, hint, hnR⟩
  exact hnR (isRupert_of_card_le_six V (by omega)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mpr hint))

/-- The Septopert has at most 7 points.

    It actually has exactly 7, but this conveniently dodges having to prove
    uniqueness. -/
theorem card_septopert_le_seven : septopert.card ≤ 7 := by
  unfold septopert intVerts
  calc (Finset.univ.image fun i : Fin 7 => toR3 (intVertexQ i)).card
      ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
    _ = 7 := by simp

/-- **There is a nontrivial 7-vertex polyhedron that is not Rupert**: the
    Septopert. -/
theorem existsNonRupertPolyhedronSizeSeven :
  ExistsNonRupertPolyhedronSizeSeven :=
  ⟨septopert, card_septopert_le_seven,
    CompactSeptopert.isNopert_septopert_compact.interior_nonempty,
    CompactSeptopert.isNopert_septopert_compact.2⟩

/-- **Seven vertices is the smallest a nopert can be.** -/
theorem minimalNopert : MinimalNopert :=
  ⟨existsNonRupertPolyhedronSizeSeven,
    notExistsNonRupertPolyhedronBelowSizeSeven⟩

/-- The n-dimensional generalization of Nopert (Nypert)
    exists for n >= 3. -/
theorem nypertsIn3DPlus : NypertsIn3DPlus := by
  intro n hn
  obtain rfl | rfl | h5 : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  · use septopert
    exact isNopert_iff_isNopertND.mp CompactSeptopert.isNopert_septopert_compact
  · obtain ⟨V, _, hne, hnr⟩ := Nopert4D.ExistsNypertSizeSix
    have proper : affineSpan ℝ (V : Set (E 4)) = ⊤ :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hne
    exact ⟨V, proper, hnr⟩
  · obtain ⟨V, _, nopert⟩ := NopertHighD.ExistsNopertSimplex n h5
    exact ⟨V, nopert⟩

theorem existsNypertSimplex : ExistsNypertSimplex := by
  intro n hn
  exact NopertHighD.ExistsNopertSimplex n hn

end

/--
info: 'minimalNopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms minimalNopert
