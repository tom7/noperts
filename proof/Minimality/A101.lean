module

public import MathlibSubset
public import Minimality.A101S6a

@[expose] public section

set_option autoImplicit false

/-!
# A101: the rim `1-2-5-0-4-6`

Base `16`, corner `4`, up facets `{3,5,6,7,8}`.
-/

namespace Minimality.A101

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell

def rim125046 : ZMod 6 → Fin 7 := ![1, 2, 5, 0, 4, 6]
theorem rim125046_inj : Function.Injective rim125046 := by decide
def pat125046 : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rim125046_ok : S0xCycOK s0x_S24 rim125046 pat125046 := by
  unfold S0xCycOK; decide +kernel

end Minimality.A101
