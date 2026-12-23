module

public import Minimality.SignSAT.Top
public import Minimality.Type16SAT.RuleData

@[expose] public section

/-!
# Type 16: the real data of a shape satisfy what the row checks need
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16.SAT
variable {x : Fin 7 → ℝ³}

/-- **The facts the rows need** about the real data of a type 16 shape of the chirality `0 < Bq 3 0 5 6`. -/
theorem geoOK_of (F : S0xFac 8 V2.fIdx x) (hchir : 0 < det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3)) :
    GeoOK (geoF F) := by
  refine geoOK_of_ori F fun hF => oriOK_of_chir hF ?_
  show 0 < det3 (((geoF F).x 0) - (geoF F).x 3) ((geoF F).x 5 - (geoF F).x 3) ((geoF F).x 6 - (geoF F).x 3)
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  have e5 : (geoF F).x 5 = x 5 := geoF_x F 5
  have e6 : (geoF F).x 6 = x 6 := geoF_x F 6
  rw [e0, e3, e5, e6]
  exact hchir

end Minimality.H16.SAT
