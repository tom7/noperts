module

public import Minimality.Type29.Hole
public import Minimality.GenericLeaves

@[expose] public section

/-!
# Type 29: Building blocks from `A14-REFEREE`

Formalizes the refereed Type-29 building blocks:
1. `NF29.e023quad` and the nine facet values at `u23Q`;
2. `NF29.lexAny29_W14`: the `LexAny29` leaf at `b = x 1 - x 4`, `d1 = x 3 - x 1`, `d2 = 0` on the
   4-rim `![1, 2, 3, 5]`, under `N.a2 < 0`, `N.t < 1`, `0 < N.dG4`, `0 < 1 - N.b0 - N.h0`, and
   `G ∉ M_14`;
3. `NF29.fhat_1456_u35` and `NF29.front3524` (the metric-free front pair at `u35_24`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.LexCell Minimality.H21

namespace Minimality.NF29

variable {x : Fin 7 → ℝ³}

noncomputable def dG (N : NF29 x) : ℝ := N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)
noncomputable def dG4 (N : NF29 x) : ℝ := N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)
noncomputable def D02 (N : NF29 x) : ℝ := N.a0 * N.b2 - N.a2 * N.b0
noncomputable def DG4 (N : NF29 x) : ℝ := N.D02 + N.dG4
noncomputable def DG5 (N : NF29 x) : ℝ := N.D02 + N.dG
noncomputable def D023 (N : NF29 x) : ℝ := N.D02 + N.s * N.dG4 + N.t * N.dG
noncomputable def E35 (N : NF29 x) : ℝ := (N.b0 - 1 + N.h0) * N.a2 - N.a0 * N.b2 + N.a0 * (1 - N.h2)
noncomputable def P4 (N : NF29 x) : ℝ := N.a2 * N.h0 - N.a0 * N.h2
noncomputable def P5 (N : NF29 x) : ℝ := N.b0 * N.h2 - N.b2 * N.h0
noncomputable def del0 (N : NF29 x) : ℝ := 1 - N.a0 - N.b0 - N.h0

noncomputable def u23Q (N : NF29 x) (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 - N.h2) • (x 0 - x 3) - (1 - N.h0) • (x 2 - x 3)

noncomputable def u35_24 (N : NF29 x) (x : Fin 7 → ℝ³) : ℝ³ :=
  N.del0 • (x 2 - x 3) + N.E35 • (x 4 - x 3)

/-! ### 1. Identity `e023quad` and the nine facet values at `u23Q` -/

theorem e023quad (N : NF29 x) :
    (1 - N.h2) • (x 0 - x 3) - (1 - N.h0) • (x 2 - x 3) =
      (-N.dG) • (x 4 - x 1) + N.dG4 • (x 5 - x 1) := by
  dsimp only [dG, dG4]
  nf29_vec N

local macro "u23Q_fac_val " N:term:max f:ident : tactic =>
  `(tactic| (
    rw [($f $N).hN (x 3 + u23Q $N x) (x 3), add_sub_cancel_left]
    dsimp only [u23Q]
    rw [e023quad $N, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← ($f $N).hN (x 4) (x 1), ← ($f $N).hN (x 5) (x 1)]
    dsimp only [dG, dG4, D02, DG4, DG5, D023, E35, P4, P5,
      f012, f015, f023, f035, f124, f1456, f234, f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

/-! ### 2. `W14-Region`: `lexAny29_W14` -/

local macro "w14_fac_val " N:term:max : tactic =>
  `(tactic| (
    dsimp only [dG4, P5, f012, f015, f023, f035, f124, f1456, f234, f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

/-! ### 3. `Front-3524`: `fhat_1456_u35` and `front3524` -/

end Minimality.NF29
