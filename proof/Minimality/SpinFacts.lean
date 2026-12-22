module

public import Minimality.SpinBridge
public import Minimality.A601

/-!
# SpinFacts: the scalar side facts of `SpinBridge`'s corollaries from Cell 1 (A14 sec. 1)

* `B = z6 > 0` and `u ≤ f` from the mirror's `A8.pkg2` (`h016(5) ≥ 1`), needing `q ≤ 1`;
* `K46 > 0` from `u ≤ f` and `CbarIn` (`m > 0`);
* `min P5 U5 < m6` from `f < 1` (`f < r ≤ 1`), `Z > 0`, `ω5 > 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.SpinFacts

open Minimality Minimality.Split Minimality.H21 Minimality.T24.SAT Minimality.PEFree
  Minimality.PinchS Minimality.SpinCuts Minimality.SpinBridgeA14 Minimality.T24 Minimality.T24.Sym
  Minimality.T24.TailCerts Minimality.TailK2Close Minimality.A590 Minimality.FootView012
  Minimality.FootView012b Minimality.T24.Corner Minimality.CoverOB1

/-! ### Pure algebra -/

/-! ### Coordinates and the mirror -/

/-! ### The facts, for any `y` with the pure data -/

theorem gpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) :
    0 < (inp x).g := by
  obtain ⟨-, hX, -, hal, -⟩ := SpinBridgeA14.gram_facts F hO
  have : 0 ≤ (inp x).i ^ 2 / (inp x).X := by positivity
  simp only [In.al] at hal; linarith

/-! ### Corollaries with the four scalar hypotheses discharged -/

/-! ### `Z`-free variants (`P0 < 0`, `A0 + C0 > 0` replace `Z > 0`) -/

section ZFree
open SpinBridgeA14

/-! ## Mirror orientation (`x ∘ pi24`; quad coefficient of the mirrored `x 4` is `t`) -/

end ZFree

end Minimality.SpinFacts
