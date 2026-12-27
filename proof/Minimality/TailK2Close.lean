module

public import Minimality.Type24CoverOB1

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.TailK2Close

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1

/-! ### Bridge frame / x level -/

noncomputable abbrev Yf (x : Fin 7 → ℝ³) (i : Fin 7) : Fin 3 → ℝ := frameY x 1 0 2 6 i

noncomputable def Gm (x : Fin 7 → ℝ³) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (frameGram x 1 0 2 6)

theorem Gm_symm (x : Fin 7 → ℝ³) : (Gm x)ᵀ = Gm x := by
  ext i j; simp [Gm, frameGram_symm x 1 0 2 6 j i]

end Minimality.TailK2Close
