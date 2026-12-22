module

public import Minimality.TailLam2Split
public import Minimality.TailClassALits
public import Minimality.TailK1cTies

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# s580: R0 (`TailResidueRZeroCoreOpen`) at the edge view `u0 = x3 - x6` (Carbon A289 part 2)

On R0 (`Dcls = 0`, i.e. edge 1-2 parallel to facet 8 = (3,4,6)) the class-A closer of `TailClassA`
loses its instance `mkJ 3 2` (vertex 1 ties vertex 2 against edge 3-4, and every wedge tilt moves 1
farther).  Replacing it by the tie-tolerant instances `mkJ 3 1` (edge 3-4 vs vertex 1) and `mkJ 1 4`
(edge 1-2 vs vertex 4; vertices 3, 4 tie against edge 1-2 at `u0`), both with first-order tilt
`x1 - x6` (`close36'`, `p < a` gives the tie-breaking sign), plus `mkJ 4 2`, closes every refinement
with `z0 < z4`.  What is left is the closed wedge `z1 <= z0`, `z4 <= z0`, `z0 < z2 < z3` at `u0`
(`R0Wedge`).
-/

namespace Minimality.TailR0Wedge

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.TailK1cClose Minimality.T24.M4 Minimality.K02General Minimality.EdgeTieBridge
  Minimality.SeamRowK02 Minimality.TailClassA Minimality.TailClassALits
  Minimality.TailK1cTies Minimality.SeamT1Pos Minimality.TailLam2Split Minimality.T24.Corner

/-! ### 1. A289 identities (kill rule: each is a `ring` / `linear_combination` check) -/

section ident
variable (a b c p q r : ℝ)

end ident

/-! ### 2. Frame literals on `Dcls <= 0` / `Dcls = 0` -/

section lits
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

end lits

/-! ### 3. The depth facts of `u0 = x3 - x6` forced by `¬ IsRupert` (class-A rows, `Dcls <= 0`) -/

/-! ### 4. The cover `{mkJ 4 2, mkJ 1 4, mkJ 3 1}` on `z0 < z2`, `z1 < z2`, `z2 < z3`, `z0 < z4` -/

theorem lf14 (z : Fin 7 → ℝ) (h0 : z 0 < z 4) (h1 : z 1 < z 4) (h2 : z 4 < z 2) (h3 : z 4 < z 3) :
    DepthSepZ (fun i => z (cI60 i)) (1 : ZMod 5) 4 :=
  depthSepZ_of_shape (TailK1cClose.mkJ 1 4) shapeI4 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

/-! ### 5. The R0 closer off the wedge (`z0 < z4` at `u0`) -/

/-! ### 6. The named wedge and the reduction of R0 to it -/

end Minimality.TailR0Wedge
