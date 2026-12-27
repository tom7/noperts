module

public import Minimality.TailK2Close
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace Minimality.TailK1aClose

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT Minimality.T24
  Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.T24.TailCerts Minimality.T24.M4
open Minimality.TailK2Close (Yf Gm Gm_symm)

theorem yf_obl {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hE := frameE_det_ne_of_fac F
  have := frameY_eq_obl hE v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, this]

end Minimality.TailK1aClose
