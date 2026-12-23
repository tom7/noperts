module

public import Minimality.Type29.ChamberResidual
public import Minimality.Type29.CellII42
public import Minimality.ArcEnvelope

@[expose] public section

open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S

namespace Minimality.H29

/-- The common four-rim facing pattern from the exact segment replay. -/
def capSegment1235Pattern : Fin 9 → Bool :=
  ![false,false,false,false,true,true,true,true,true]

/-- The 0143 pattern on the interior of the 023 facet circle. -/
def facet023Rim0143Pattern : Fin 9 → Bool :=
  ![true,false,true,false,true,false,true,false,false]

end Minimality.H29
