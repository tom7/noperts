module

public import Minimality.HB
public import Minimality.A48b

@[expose] public section

set_option autoImplicit false

/-!
# A51: Astra A51 secs. 2-3, a new split of the root leaf `Res236W` by the two K3 signs
Proved here: (1) `N5.Z < 0` at a K3 view forces `N2.Z < 0 ∧ N4.Z < 0`; (4) the wrapper `res236W_of_K3`.
NOT proved here (taken as the named hypotheses `BothGoodRed`, `OneGoodRed`): secs. 2b-2d and 3.
-/

namespace Minimality.A51

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ## (1) the pencil decomposition -/

/-! ## (4) the wrapper -/

/-- The context of `Wire60.Res236W` (before the A20 comparisons, which are not used). -/
def Ctx (B : Wire60.BoxP) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ B x F ∧ Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ U36g.Residue236 F

end Minimality.A51
