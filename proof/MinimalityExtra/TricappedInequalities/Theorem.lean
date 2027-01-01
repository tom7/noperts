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

theorem tricappedTetrahedronIsLocallyRupert : TricappedTetrahedronIsLocallyRupert :=
  TricappedInequalities.isLocallyRupert_of_tricapped TricappedInnerShapeInequalities.cornerOne

theorem sevenVertexNopertIsACappedOctahedron : SevenVertexNopertIsACappedOctahedron := fun vs hc hi hn =>
  (sevenVertexNopertHasOneOfTwoTypes vs hc hi hn).resolve_left fun h => hn (tricappedTetrahedronIsLocallyRupert vs h).isRupert

end MinimalityExtra
