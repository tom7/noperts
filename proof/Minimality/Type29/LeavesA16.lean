module

public import Minimality.Type29Leaves

@[expose] public section

/-!
# Type 29: region leaves from `A16-REFEREE`

Formalizes the refereed A16 leaves (nopert229 out/bottleneck/p29/sat/k1c/A16-REFEREE.md, section 7) on the K1a
dominant cell, each a `LexAny29` leaf conditional on a linear region in the depths:
1. `NF29.lexAny29_U023Qp`: 5-rim `![0, 2, 4, 6, 5]` at `b = u23Q`, `d1 = x 3 - x 6`, for `1 ≤ h2`, in the two
   regimes `0 > z4 > z5` / `0 > z5 > z4` with their valley conditions;
2. `NF29.lexAny29_U3524`: 4-rim `![0, 1, 4, 3]` at `b = u35_24` (front pair `front3524`), outside `M_{35,24}`;
3. `NF29.u2346_eq`, `NF29.lexAny29_U2346`: the referee's U2346' (4-rim `![0, 1, 4, 3]` at `u2346`, front pair as a
   hypothesis), outside `M_{23,46}`;
4. `NF29.lexAny29_W14t1`: 5-rim `![1, 2, 3, 6, 5]` at `b = x 1 - x 4` for `t = 1`, under `z2 < z1`, `z3 < 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.LexCell Minimality.H21

namespace Minimality.NF29

variable {x : Fin 7 → ℝ³}

/-! ## U023Qp -/

/-- `D234` (positive by `d234`). -/
noncomputable def D234 (N : NF29 x) : ℝ := N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2

local macro "u023_fac_val " N:term:max : tactic =>
  `(tactic| (
    dsimp only [dG, dG4, D02, DG4, DG5, D023, E35, P4, P5, D234,
      f012, f015, f023, f035, f124, f1456, f234, f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

/-! ## U3524 -/
local macro "u35_fac_val " N:term:max : tactic =>
  `(tactic| (
    dsimp only [u35_24, del0, E35, DG4, D02, dG4, f012, f015, f023, f035, f124, f1456, f234,
      f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

/-! ## U2346 -/
noncomputable def p0346 (N : NF29 x) : ℝ := N.b0 * (N.s - 1) + (1 - N.a0 - N.h0) * N.t

local macro "u2346_fac_val " N:term:max : tactic =>
  `(tactic| (
    dsimp only [dG4, f012, f015, f023, f035, f124, f1456, f234, f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

/-! ## W14t1 -/
local macro "w14t1_fac_val " N:term:max : tactic =>
  `(tactic| (
    dsimp only [dG4, P5, f012, f015, f023, f035, f124, f1456, f234, f346, f356, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

end Minimality.NF29
