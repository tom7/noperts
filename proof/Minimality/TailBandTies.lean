module

public import MathlibSubset
public import Minimality.TailClassALits
public import Minimality.TailK1aZ16Base
public import Minimality.TailK2Closed

@[expose] public section

/-!
# S522: band theorem with ties (hs1 = 0, hs2 = 0 allowed)
-/

namespace Minimality.TailBandTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24 Minimality.T24.TailCerts
  Minimality.T24.SAT Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner

/-! ### Band quantities and identities (S1) -/

/-- `hs1`. -/
noncomputable def b1 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3)
/-- `hs2`. -/
noncomputable def b2 (x : Fin 7 → ℝ³) : ℝ := det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3)
/-- `o5x = det3 (x4-x2, x6-x2, x0-x2)`. -/
noncomputable def o5 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 6 - x 2) (x 0 - x 2)
/-- `o3x = det3 (x4-x2, x0-x2, x3-x2)`. -/
noncomputable def o3 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 0 - x 2) (x 3 - x 2)

section ident
variable (x : Fin 7 → ℝ³)

theorem I1 : det3 (x 2 - x 0) (x 4 - x 6) (x 2 - x 3) = o5 x + b1 x := by
  simp only [det3_expand, PiLp.sub_apply, o5, b1]; ring
theorem I2 : det3 (x 2 - x 0) (x 4 - x 6) (x 4 - x 3) = b1 x := by
  simp only [det3_expand, PiLp.sub_apply, b1]; ring
theorem I3 : det3 (x 2 - x 0) (x 4 - x 3) (x 4 - x 6) = -b1 x := by
  simp only [det3_expand, PiLp.sub_apply, b1]; ring

-- general rewriting rules (valid for every third argument)
end ident

/-! ### frame to coordinates: signs of `o5x`, `o3x` against `R36x` -/

/-! ### eventual signs (S3) -/

section facts
variable (x : Fin 7 → ℝ³)

end facts

end Minimality.TailBandTies
