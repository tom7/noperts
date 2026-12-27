module

public import MathlibSubset
public import Minimality.TailK2Close
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1
public import Minimality.FaceCircle
public import Minimality.LeafB24b
public import Minimality.TailR0Cells
public import Minimality.CornerEQCert
public import Minimality.Chamber24
public import Minimality.Type24TailHinge
public import Minimality.G10Core3

/-!
# Type 24: the frame coordinates of the vertices as oblique coordinates
-/

@[expose] public section

namespace Minimality.A583

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### Fact 1, geometric form -/

theorem a583_yf_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hob := frameY_eq_obl (frameE_det_ne_of_fac F) v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, hob]

end Minimality.A583
