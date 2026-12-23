module

public import Minimality.A583
public import Minimality.Cell2Tie

/-!
# A586: four of the five `OpenA583` conjuncts (Carbon A586, w727/A586.md), referee version

* `a586_n3_neg` (1a): `⟪N3, V025⟫ < 0` from `d ≤ 1`, `⟪N5, V025⟫ > 0`, OB1.
* `a586_n7_pos` (1b): `0 < ⟪N7, V025⟫` from `⟪N4, V025⟫ < 0`, `⟪N1, V025⟫ > 0`, `CbarIn`.
* `a586_not_double` (5): `¬ (h3 = 1 ∧ h6 = 1)`.
* `a586_tie46` (4): `h4 = h6` tie-break, from `PD`, `F1 > 0`, `α < 0`, `c > 1`, `B + δ > 0`.
-/

@[expose] public section

namespace Minimality.A586

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

/-! ### Geometry -/

theorem o5f (F : S0xFac 9 s0x_S24 x) : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hf := (yf52_pos F).ne'
  rw [o5_of]; field_simp

/-! ### Assembly -/

end Minimality.A586
