module

public import Minimality.SignSAT.Top
public import Minimality.Type24SAT.RuleData

@[expose] public section

/-!
# Type 24: the real data of a shape satisfy what the row checks need
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.SignSAT
attribute [local instance] Minimality.H24.SAT.shape Minimality.H24.SAT.ruleData Minimality.H24.SAT.tieData
namespace Minimality.H24.SAT
open Minimality.T24.SAT (s0x_S24)
variable {x : Fin 7 → ℝ³}

/-- **The facts the rows need** about the real data of a type 24 shape of the chirality `Bq 0 1 2 6 < 0`. -/
theorem geoOK_of (F : S0xFac 9 s0x_S24 x) (hchir : det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) < 0) :
    GeoOK (geoF F) := by
  refine geoOK_of_ori F fun hF => oriOK_of_chir hF ?_
  show det3 (((geoF F).x 1) - (geoF F).x 0) ((geoF F).x 2 - (geoF F).x 0) ((geoF F).x 6 - (geoF F).x 0) < 0
  have e0 : (geoF F).x 0 = x 0 := geoF_x F 0
  have e1 : (geoF F).x 1 = x 1 := geoF_x F 1
  have e2 : (geoF F).x 2 = x 2 := geoF_x F 2
  have e3 : (geoF F).x 6 = x 6 := geoF_x F 6
  rw [e0, e1, e2, e3]
  exact hchir

end Minimality.H24.SAT
