module

public import Minimality.SignSAT.Top
public import Minimality.Type08SAT.RuleData

@[expose] public section

/-!
# Type 08: the real data of a shape satisfy what the row checks need
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape Minimality.H08.SAT.ruleData Minimality.H08.SAT.tieData
namespace Minimality.H08.SAT
variable {x : Fin 7 → ℝ³}

/-- **The facts the rows need** about the real data of a type 08 shape of the chirality `0 < Bq 2 0 5 3`. -/
theorem geoOK_of (F : S0xFac 7 f08 x) (hchir : 0 < det3 (x 0 - x 2) (x 5 - x 2) (x 3 - x 2)) :
    GeoOK (geoF F) := by
  refine geoOK_of_ori F fun hF => oriOK_of_chir hF ?_
  show 0 < det3 (((geoF F).x 0) - (geoF F).x 2) ((geoF F).x 5 - (geoF F).x 2) ((geoF F).x 3 - (geoF F).x 2)
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  rw [e0, e2, e3, e5]
  exact hchir

end Minimality.H08.SAT
