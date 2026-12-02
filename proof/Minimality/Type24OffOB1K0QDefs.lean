module

public import Minimality.Type24OffOB1K0PR

/-!
# Type24OffOB1K0QDefs

Definitions for the Q view and the tie-stratum closers of the right-angle residue (Carbon A126 items 3-4, A126 CHECK 2 in nopert229 notes/RISK-OFFOB1-1201.md): qU = -(e_B/B + e_C/C), qL, qFr, qBG = beta_1 + gamma_1, tcU = C (x3 - x6).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Level-1 vector `-(e_B / B + e_C / C)` of the Q view `Q = lex(qU, +e_C, -e_A)` (A126 Section 3). -/
noncomputable def qU (x : Fin 7 → ℝ³) : ℝ³ := (-(1 / vmB x)) • (x 3 - x 4) + (-(1 / vmC x)) • (x 6 - x 4)
def qL : Fin 3 → Lev := ![.free, .pair 6 4, .pair 4 0]
noncomputable def qFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![qU x, 0, 0]
/-- `beta_1 + gamma_1` : coordinates of `x1 - x4` along `e_B`, `e_C` (A126 criterion `beta_1 + gamma_1 < 1`). -/
noncomputable def qBG (x : Fin 7 → ℝ³) : ℝ := ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x + ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x
/-- Level-1 vector `C e_B - (C/B) B e_C = C (x3 - x6)` of the tie-stratum closers (`C/B = beta_2/gamma_2`). -/
noncomputable def tcU (x : Fin 7 → ℝ³) : ℝ³ := vmC x • (x 3 - x 6)

end Minimality.T24.OSpec
