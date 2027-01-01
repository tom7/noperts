module

public import MinimalityExtra.TricappedInequalities.Assembly
public import MinimalityExtra.TricappedInequalities.CornerOne
public import MinimalityExtra.PentagonalBipyramid.EveryBipyramidIsRupert

/-!
# Every tetrahedron with three caps is locally Rupert
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

theorem tricappedTetrahedronLocally : TricappedTetrahedronLocally :=
  TricappedInequalities.isLocallyRupert_of_tricapped TricappedInnerShapeInequalities.cornerOne

theorem sevenVertexNopertIsACappedOctahedron : SevenVertexNopertIsACappedOctahedron := fun vs hc hN =>
  (sevenVertexNopertHasOneOfTwoTypes vs hc hN).resolve_left fun h => hN.2 (tricappedTetrahedronLocally vs h).isRupert

end MinimalityExtra
