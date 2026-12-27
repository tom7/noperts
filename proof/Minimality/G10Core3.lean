module

public import Minimality.G10DUWire

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the relabelling `pi24` is an involution
-/

namespace Minimality.G10Core3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close Minimality.FootView012 Minimality.FootView012b
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex
  Minimality.ViewP Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.G10DUWire Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3 Minimality.G13CornerProof
  Minimality.BoxV012Proof Minimality.G13Assembly2

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 2. The `pi24` mirror cell (second disjunct of `G10DUCore`) -/

theorem comp_pi24_pi24 (x : Fin 7 → ℝ³) : (x ∘ pi24) ∘ pi24 = x := by
  funext i; simp [Function.comp_apply]

end Minimality.G10Core3
