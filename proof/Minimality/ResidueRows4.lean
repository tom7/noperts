module

public import Minimality.ResidueRows
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Minimality.Farkas3D

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT132: Sibling Depth Facts (`z₄ - z₆` and `m₄₀`)

Proves `depthZ46B`, `depthZ46A`, and `depthM40` via `Type24CollarWire.rowOr` on the
respective 5-cycles, reducing strictness witnesses to `Facts` and explicit strict
shape inequalities.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-! ### 0. 5-Cycle Definitions and Volume Signs -/

def cB : ZMod 5 → Fin 7 := ![0, 4, 6, 3, 5]
def cA : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def cM : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem cM_inj : Function.Injective cM := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem zmod5_cases : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

/-! ### 1. `depthZ46B` (Cycle `0, 4, 6, 3, 5`) -/

/-! ### 2. `depthZ46A` (Cycle `0, 4, 3, 2, 5`) -/

/-! ### 3. `depthM40` (Cycle `0, 1, 2, 3, 4`) -/

end Minimality.T24.ResidueRows
