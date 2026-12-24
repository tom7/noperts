module

public import Minimality.SignSAT.ClassDec
public import Minimality.Type29.SAT.Top

@[expose] public section

/-!
# Type 29, class K2a on `Z1`, case B: the residue hypotheses

Case B on `Z1` is "`x1 - x4` is orthogonal to the plane of the facet `B = 015`", here in the form of the two inner
products of case A vanishing (`CaseB`).  The Slide leaf closes case B when the deep vertices `0, 2, 3` lie strictly on
one side of the end planes of the edge `15`; the residue left over is `CaseBRes`: some deep vertex overhangs the end `1`
and some deep vertex overhangs the end `5`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

open Minimality.SignSAT
attribute [local instance] Minimality.H29.SAT.shape Minimality.H29.SAT.ruleData Minimality.H29.SAT.tieData
namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H16T.SAT

variable {x : Fin 7 → ℝ³}

/-- **Case B**: the edge direction `x1 - x4` is orthogonal to both `x0 - x1` and `x0 - x5`. -/
def CaseB (y : Fin 7 → ℝ³) : Prop := ⟪y 1 - y 4, y 0 - y 1⟫ = 0 ∧ ⟪y 1 - y 4, y 0 - y 5⟫ = 0

/-- **The residue of the Slide leaf** (overhang at both ends of the edge `15`): some deep vertex `p ∈ {0, 2, 3}` has
`<x p - x1, x5 - x1> ≤ 0`, and some deep vertex `q ∈ {0, 2, 3}` has `<x q - x5, x1 - x5> ≤ 0`. -/
def CaseBRes (y : Fin 7 → ℝ³) : Prop :=
  (∃ p ∈ ({0, 2, 3} : Finset (Fin 7)), ⟪y p - y 1, y 5 - y 1⟫ ≤ 0) ∧
    (∃ q ∈ ({0, 2, 3} : Finset (Fin 7)), ⟪y q - y 5, y 1 - y 5⟫ ≤ 0)

end Minimality.H29K.SAT
