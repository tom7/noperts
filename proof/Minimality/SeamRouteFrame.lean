module

public import Minimality.SeamRouteLits
public import Minimality.TailFlipFacet
public import MathlibSubset
public import Minimality.K02General
public import Minimality.TailLam2Neg

@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute3

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly

  Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet

/-! ### Pure real algebra -/

/-! ### Frame glue -/

theorem gdet_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    gdet x = frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * (frameY x 1 0 2 6 3 1 - 1) := by
  have H := facts_of_fac F hs ht hx3
  unfold gdet
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  simp
  ring

end Minimality.SeamRoute3
