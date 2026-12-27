module

public import Minimality.GenericCovector
public import Minimality.GenericOrthoFrame
public import Minimality.O38SubC
public import Minimality.Edge35
public import Minimality.A35

@[expose] public section

/-!
# Type 24: no split view closes a solid of `CoreRestDomain`
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split
open Minimality.T24.SAT
open Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17
open Minimality.ChainAssembly Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.O38Pencil
open Minimality.A35

namespace Minimality.A48b

variable {x : Fin 7 → ℝ³}

private theorem s24_sep :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

/-- `CoreRestDomain` (its `¬ FreeAny`) excludes `SplitAny`. -/
theorem noSplit_of_dom (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ¬ Gen.SplitAny F :=
  fun h => hCR.2.2.2.1 (Gen.freeAny_of_splitAny F (EdgeViewLink.inj_of_fac24 F) s24_sep h)

end Minimality.A48b
