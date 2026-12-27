module

public import Minimality.Type24CornerOpen

@[expose] public section

/-!
# Type 24: no split view closes a solid of `CoreRestDomain`
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split
open Minimality.T24.SAT
open Minimality.T24 Minimality.LexCell
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner
open Minimality.T24.Sym
open Minimality.CoverOB1

namespace Minimality.A48b

variable {x : Fin 7 → ℝ³}

private theorem s24_sep :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

/-- `CoreRestDomain` (its `¬ FreeAny`) excludes `SplitAny`. -/
theorem noSplit_of_dom (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ¬ Gen.SplitAny F :=
  fun h => hCR.2.2.2.1 (Gen.freeAny_of_splitAny F (EdgeViewLink.inj_of_fac24 F) s24_sep h)

end Minimality.A48b
