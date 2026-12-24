module

public import MinimalityExtra.Simplicial.Nopert
public import MinimalityExtra.Simplicial.Chain

@[expose] public section

/-!
# The types of the noperts with seven vertices

The proofs of `SevenVertexNopertTypes` and `SevenVertexLocalNopertTypes`. A solid with at most seven
vertices and only triangular faces that is not locally Rupert has one of the types 30 to 34
(`IsLocalNopert.exists_simplicialType`). Types 31 and 32 are chains of tetrahedra, so they are
locally Rupert.
-/

open Finset Simplicial

namespace MinimalityExtra

/-- A solid of type `30 + k` has the faces in the list. -/
theorem _root_.Simplicial.HasType.hasFaces {k : Fin 5} {x : Fin 7 → ℝ³} (h : HasType k x)
    (hx : Function.Injective x) :
    HasFaces (univ.image x) ((faces k).map fun f => {f.1, f.2.1, f.2.2}) := by
  refine ⟨x, hx, rfl, fun s hs => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
  simpa only [mem_insert, mem_singleton] using h.exists_affine hf

/-- A solid with triangular faces that is not locally Rupert has one of three types. -/
theorem types_of_isLocalNopert {V : Finset ℝ³} (hN : IsLocalNopert V) (hT : TriangularFaces V)
    (hcard : V.card ≤ 7) :
    IsTricappedTetrahedron V ∨ IsPentagonalBipyramid V ∨ IsCappedOctahedron V := by
  obtain ⟨k, x, hx, rfl, hk⟩ := hN.exists_simplicialType hT hcard
  have hf := hk.hasFaces hx
  fin_cases k
  · exact Or.inl (by unfold IsTricappedTetrahedron; convert hf using 1; decide)
  · exact absurd (isLocallyRupert_type31 hk) hN.2
  · exact absurd (isLocallyRupert_type32 hk) hN.2
  · exact Or.inr (Or.inl (by unfold IsPentagonalBipyramid; convert hf using 1; decide))
  · exact Or.inr (Or.inr (by unfold IsCappedOctahedron; convert hf using 1; decide))

theorem sevenVertexNopertTypes : SevenVertexNopertTypes := fun V hcard hsol hR =>
  types_of_isLocalNopert ((isNopert_iff V).mpr ⟨hsol, hR⟩).isLocalNopert
    (anySevenVertexNopertIsSimplicial V hcard hsol hR) hcard

theorem sevenVertexLocalNopertTypes : SevenVertexLocalNopertTypes := by
  intro V hcard hsol hR
  by_cases hT : TriangularFaces V
  · rcases types_of_isLocalNopert ((isLocalNopert_iff V).mpr ⟨hsol, hR⟩) hT hcard with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · unfold TriangularFaces at hT
    push Not at hT
    obtain ⟨face, hface, hne⟩ := hT
    obtain ⟨x, hx, hV, h | h⟩ :=
      type24_or_type29_of_not_isLocallyRupert V hcard hsol hR face hface hne
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, hV, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, hV, h⟩)))

end MinimalityExtra

end
