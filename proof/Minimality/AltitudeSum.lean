module

public import Minimality.Type24Kenobi

/-!
# AltitudeSum

Toolbox identity (Carbon A422).  For an affinely independent triangle `A, B, C` in `R^3` let
`mC = footVec A B C` (apex `C`, chord `AB`), `mA = footVec B C A` (apex `A`, chord `BC`),
`mB = footVec C A B` (apex `B`, chord `CA`).  Each `m` points from its apex to the foot on the opposite
side (`footVec A B C = foot - C`).  Then `mC/|mC|^2 + mA/|mA|^2 + mB/|mB|^2 = 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Kenobi

namespace Minimality.AltSum

/-- Non-degeneracy: `B - A`, `C - A` linearly independent. -/
def TriInd (A B C : ℝ³) : Prop :=
  ∀ a b : ℝ, a • (B - A) + b • (C - A) = 0 → a = 0 ∧ b = 0

theorem TriInd.cyc {A B C : ℝ³} (h : TriInd A B C) : TriInd B C A := by
  intro a b e
  have := h (-a - b) a (by linear_combination (norm := module) e)
  constructor <;> linarith [this.1, this.2]

/-- Instance: `A = 0, B = e1, C = e2` is non-degenerate. -/
example : TriInd (0 : ℝ³) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  intro a b e
  have h0 := congrFun (congrArg (fun v : ℝ³ => (v : Fin 3 → ℝ)) e) 0
  have h1 := congrFun (congrArg (fun v : ℝ³ => (v : Fin 3 → ℝ)) e) 1
  simp at h0 h1
  exact ⟨h0, h1⟩

end Minimality.AltSum
