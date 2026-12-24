module

public import Minimality.A54
public import Minimality.A80
public import Minimality.A79
public import Minimality.A85
public import Minimality.A88

@[expose] public section

set_option autoImplicit false

/-!
# A90: facet values at `W = -V236`

`fW`: the value of facet `k` on `W` from its values at `x2`, `x3`, `x6`.  `fCoord`: the value at `x3` from the
coordinates of `x3` in the frame at `x1`.
-/

namespace Minimality.A90

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

theorem fW (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, WallEdges.Wv x⟫ =
      (F.f k (x 3) - F.f k (x 2)) - WallEdges.lam x * (F.f k (x 6) - F.f k (x 2)) := by
  unfold WallEdges.Wv
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem fCoord (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    F.f k (x 3) - F.f k (x 1) = oblX0 x 3 * (F.f k (x 0) - F.f k (x 1)) +
      oblX2 x 3 * (F.f k (x 2) - F.f k (x 1)) + oblX6 x 3 * (F.f k (x 6) - F.f k (x 1)) := by
  have h := congrArg (fun w => ⟪F.N k, w⟫) (Minimality.Cell2LC.hrep x F 3)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  exact h

end Minimality.A90
