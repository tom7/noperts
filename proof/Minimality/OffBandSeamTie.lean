module

public import Minimality.OffBandWlog

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandSeamTie

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.MidAssembly Minimality.OffBandWlog Minimality.T24.Sym

/-- On the seam `g' = 0` the mirror is a middle point (`b3' > 1`, `g' ≥ 0`). -/
theorem offBandSeamTie_of (hS : OpenSeven.SeamT1GeNeg') : OffBandSeamTie := by
  intro x F s t hdom hT hr hL hC hLD hg
  rcases mirror_dom' hdom with hR | ⟨G, _, hd⟩
  · exact hR
  obtain ⟨_, hH, _, _, hs, ht, hx3, _⟩ := hd
  have hb : 1 < b3 (x ∘ pi24) :=
    TailWire.tail_b3_of_g G hH.1.1 hs ht hx3 (by
      have : gdet (x ∘ pi24) ≤ 0 := hg.le
      exact this)
  exact HeadMirrorMid.head_mirror_middle hS hdom hb hg.ge

end Minimality.OffBandSeamTie
