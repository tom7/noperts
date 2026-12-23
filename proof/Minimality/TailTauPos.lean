module

public import Minimality.TailFacetTieIds
public import Minimality.Chamber24
public import Minimality.OffBandShape
public import Minimality.HeadMirrorMid
public import Minimality.SeamT1Closed
public import Minimality.TailLam2Split
public import Minimality.TailK2Wire
public import Minimality.Type24Chamber

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailTauPos

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.Frame
  Minimality.MidAssembly

/-! ### Scalar layer -/
section Scalar
variable {a b c d e f m p q r s t u v w F4 o : ℝ}

end Scalar

/-! ### Frame layer -/
section Frame
variable {x : Fin 7 → ℝ³}

theorem frame_eqs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * frameY x 1 0 2 6 5 0 = frameY x 1 0 2 6 3 0 - 1
        - s * (frameY x 1 0 2 6 4 0 - 1) + t ∧
    t * frameY x 1 0 2 6 5 1 = frameY x 1 0 2 6 3 1 - s * frameY x 1 0 2 6 4 1 ∧
    t * frameY x 1 0 2 6 5 2 = frameY x 1 0 2 6 3 2 - s * frameY x 1 0 2 6 4 2 := by
  obtain ⟨c0, c1, c2⟩ := Minimality.TailFacetTieIds.frameCoords F hs ht hq
  exact ⟨by linarith, by linarith, by linarith⟩

end Frame
end Minimality.TailTauPos
