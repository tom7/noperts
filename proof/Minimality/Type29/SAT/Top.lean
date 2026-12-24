module

public import Minimality.SignSAT.Top
public import Minimality.Type29.SAT.RuleData

@[expose] public section

/-!
# Type 29: the real data of a shape satisfy what the row checks need
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29.SAT
variable {x : Fin 7 → ℝ³}

/-- **The facts the rows need** about the real data of a type 29 shape of the chirality `0 < Bq 0 1 2 3`. -/
theorem geoOK_of (F : S0xFac 9 s0x_S29 x) (hchir : 0 < det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)) :
    GeoOK (geoF F) := by
  refine geoOK_of_ori F fun hF => oriOK_of_chir hF ?_
  show 0 < det3 (((geoF F).x 1) - (geoF F).x 0) ((geoF F).x 2 - (geoF F).x 0) ((geoF F).x 3 - (geoF F).x 0)
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 3 = x 3 := geoF_x F 3
  rw [e0, e1, e2, e3]
  exact hchir

end Minimality.H29.SAT
