module

public import MinimalityExtra

/-!
# Which types a Nopert with seven vertices can have

Both statements are superseded by `SevenVertexNopertIsACappedOctahedron` of `MinimalityExtra.lean`.

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* A cap that is not beyond the middle corner
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section SevenVertexTypes

/-! There are five types of solids with seven vertices and only triangular faces. Two of them are
chains of tetrahedra, so these solids are locally Rupert. The other three are defined here. The ten
listed triangles are all the faces, since each of their edges belongs to two of them. -/

/-- **A Nopert with seven vertices has one of three types.** A solid spanned by at most seven points
that is not Rupert is a tetrahedron with three caps, a bipyramid over a pentagon, or an octahedron
with one cap. This strengthens `AnySevenVertexNopertIsSimplicial`. The Septopert is an example of
the third type. There is none of the second type (`PentagonalBipyramidIsRupert`) and none of the first type
(`TricappedTetrahedronLocally`), so such a solid has the third type (`SevenVertexNopertIsACappedOctahedron`). -/
def SevenVertexNopertTypes : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → IsNopert vs →
    IsTricappedTetrahedron vs ∨ IsPentagonalBipyramid vs ∨ IsCappedOctahedron vs

end SevenVertexTypes

section EveryBipyramidOverAPentagonIsRupert

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

/-- **A Nopert with seven vertices has one of two types.** A solid spanned by at most seven points that is not Rupert is a tetrahedron with three caps or an
octahedron with one cap, the type of the Septopert. There are no Noperts of the first type (`SevenVertexNopertIsACappedOctahedron` strengthens this).

Why: `SevenVertexNopertTypes` leaves three types, and `PentagonalBipyramidIsRupert` excludes the bipyramid over a pentagon. -/
def SevenVertexNopertHasOneOfTwoTypes : Prop :=
  ∀ vs : Finset ℝ³, vs.card ≤ 7 → IsNopert vs →
    IsTricappedTetrahedron vs ∨ IsCappedOctahedron vs

end EveryBipyramidOverAPentagonIsRupert

end MinimalityExtra
