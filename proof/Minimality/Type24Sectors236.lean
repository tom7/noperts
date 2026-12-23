module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24
public import Minimality.Type24SAT.Geo.Top

/-!
# Type 24: the chord-23 and chord-36 4-rims `0.2.3.4` and `0.5.3.6` of circle `236`

Formalizes the closed-cell region lemmas (`(i)`) and Q4 leaves (`(ii)`) for the two 4-rim sectors
of circle `236` (`0 2 3 4` = chord-23 sector `s > 1`, `0 5 3 6` = chord-36 sector `s < 0`) in
`Minimality.T24.EI`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EI

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

variable {x : Fin 7 → ℝ³}

/-! ## Cells and cycles -/

/-- Rim cycle `0 2 3 4`. -/
def cA : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

/-- Up facets of the cell of rim `0 5 3 6`: `0345, 046, 346`. -/
def UB : Finset (Fin 9) := {3, 4, 8}
/-- Down facets of the cell of rim `0 5 3 6`: `012, 016, 025, 126, 235, 236`. -/
def DnB : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
/-- Rim cycle `0 5 3 6`. -/
def cB : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem injB : Function.Injective cB := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-! ## The pivot views and the endpoints -/

/-! ## Private affine helpers on `pivotView` -/

/-! ## (i) Region lemmas -/

/-! ## (i) assembled (proved from the region lemmas) -/

theorem n7_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
  rw [F.inner_sub, F.zero 7 2 (by decide)]
  have := F.neg 7 0 (by decide)
  linarith

/-! ## (ii) The leaves (proved from (i) and `isRupert_of_closedCell_q4`)

`hn` = "not D_A at both ends", `hp` = "not D_B at both ends" (Carbon Thm 2.1): for the 4-cycle `c`,
`D_A(g)` is `∀ p ∈ diagPairs, 0 ≤ ⟪x (c p.1) - x (c p.2), g⟫`, `D_B(g)` the same with `≤ 0`.  (This is
the criterion of the exact "iff": a robust leaf exists on the piece iff `hn` and `hp`; the implication
proved below is the direction a Lean certificate needs.) -/

end Minimality.T24.EI
