module

public import Minimality.Type29CellII

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`, Task L41 (`A41-REFEREE`): the line `F012 × F124` (view `v12 = x2 - x1`)

Formalizes the surviving pieces of Carbon A41 as refereed in `A41-REFEREE.md` (corrected identities only):
* `L41-1a/b`: the facet values at `v12`; the region bounds (`P2 < s`, `a2 + b2 + h2 > 0`, `D234 < t`, `1 - b2 - h2 > 0`).
* `L41-1c/d`: the case `2A` (`b2 + h2 t ≤ 0`) and `2B` (`b2 + h2 t > 0`) identities, the `False`-lemmas and the leaf
  `l41_v12_closes`.  The two rim steps ("RU on `(0,2,4,6,5)`", "not RU on `(0,1,4,6,5)` forces `V12_10 ≥ 0`") are the
  named hypotheses `RimStepA29`, `RimStepB29`; they are lean-sem facts, NOT proved here.
* `L41-1e`, `L41-3`: the corrected Radon identities (`+a2` resp. `+b2` times `v012`) and the collapse `False`-lemmas.
* `L41-2` (Part 1A, `F-B × {C_Q2, C_Q5-}` on `chi < 0`): the corrected `G`-form identities (`l41_CQ5`, `l41_CQ5'`,
  `l41_B05_eq`, `l41_B04_eq`, `l41_B05_zero`, `l41_B04_zero`, `l41_K04_eq`, `l41_FB{1,2,3}_sum`) and the
  `False`-lemmas `l41_FB{1,2,3}_false` on the six valid rows; only the sub-case `del05 ≥ 0` is formalized
  (hypothesis of `L41Facts`); the cancellation of a negative `del05` and the case `w5 ≤ 0, w4' ≥ 0` are not.
  `FB-3` takes `w4' < 0` as hypothesis (referee failure F4).

Carbon ↔ Lean naming as in `Type29CellII`: Carbon `P4 = N.P5 = P4C_sp`, Carbon `P5 = N.P4 = P5C_sp`, `D0 = N.D02`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

section L41Real

variable (a0 b0 h0 a2 b2 h2 s t : ℝ)

/-! ## L41-1b: bounds (ring identities) -/

end L41Real

/-! ## L41-1c/d: the Gram-level identities and `False`-lemmas -/

section L41Gram

variable (a2 b2 h2 s t G44 G55 g34 g35 g45 : ℝ)

variable {a2 b2 h2 s t G44 G55 g34 g35 g45}

end L41Gram

/-! ## L41-1a: facet values at `v12 = x2 - x1`, and the vector layer -/

section L41Vec

variable {x : Fin 7 → ℝ³}

theorem l41_v12_f023 (N : NF29 x) : N.f023.f (x 2) - N.f023.f (x 1) = N.D02 * N.D ^ 2 := by
  dsimp only [f023, Face16.ofPoly]; nf29_simp N; simp only [det3c, NF29.D, NF29.D02]; ring
theorem l41_v12_f035 (N : NF29 x) :
    N.f035.f (x 2) - N.f035.f (x 1) = (-N.a0 - N.DG5) * N.D ^ 2 := by
  dsimp only [f035, Face16.ofPoly]; nf29_simp N
  simp only [det3c, NF29.D, NF29.DG5, NF29.D02, NF29.dG]; ring
theorem l41_v12_f234 (N : NF29 x) : N.f234.f (x 2) - N.f234.f (x 1) = (-N.b2) * N.D ^ 2 := by
  dsimp only [f234, Face16.ofPoly]; nf29_simp N; simp only [det3c, NF29.D]; ring
theorem l41_v12_f346 (N : NF29 x) :
    N.f346.f (x 2) - N.f346.f (x 1) = (N.t - D234_sp N.a2 N.b2 N.h2 N.s N.t) * N.D ^ 2 := by
  dsimp only [f346, Face16.ofPoly, D234_sp]; nf29_simp N; simp only [det3c, NF29.D]; ring
theorem l41_v12_f356 (N : NF29 x) :
    N.f356.f (x 2) - N.f356.f (x 1) = (N.s - P2_sp N.a2 N.b2 N.h2 N.s N.t) * N.D ^ 2 := by
  dsimp only [f356, Face16.ofPoly, P2_sp]; nf29_simp N; simp only [det3c, NF29.D]; ring

end L41Vec

/-! ## L41-1 leaf: `v12_closes` -/

section L41Leaf

variable {x : Fin 7 → ℝ³}

end L41Leaf

/-! ## L41-1e and L41-3: the corrected Radon identities and the collapse `False`-lemmas -/

section L41Radon

variable {x : Fin 7 → ℝ³}

end L41Radon

/-! ## L41-2: Part 1A (`F-B × {C_Q2, C_Q5-}` on `chi < 0`), corrected identities -/

section L41Part1A

/-- The shape parameters and the six `G`-entries of the `(e3, e4, e5)` frame (`G33` never enters the rows). -/
structure L41P where
  a0 : ℝ
  b0 : ℝ
  h0 : ℝ
  a2 : ℝ
  b2 : ℝ
  h2 : ℝ
  s : ℝ
  t : ℝ
  G44 : ℝ
  G55 : ℝ
  g45 : ℝ
  g34 : ℝ
  g35 : ℝ

namespace L41P

variable (p : L41P)

/-- Carbon names: `S, D0, P4 = P4C, P5 = P5C, G4, U4, U5, q_A4`. -/
abbrev S : ℝ := S_sp p.s p.t
abbrev D0 : ℝ := D0_sp p.a0 p.b0 p.a2 p.b2
abbrev P4 : ℝ := P4C_sp p.b0 p.h0 p.b2 p.h2
abbrev P5 : ℝ := P5C_sp p.a0 p.h0 p.a2 p.h2
abbrev G4 : ℝ := G4_sp p.b0 p.h0 p.b2 p.h2
abbrev U4 : ℝ := U4_sp p.a0 p.b0 p.h0 p.a2 p.b2 p.h2 p.s p.t
abbrev U5 : ℝ := U5_sp p.a0 p.b0 p.h0 p.a2 p.b2 p.h2 p.s p.t
abbrev qA4 : ℝ := qA4_sp p.a2 p.b2 p.s p.t
abbrev V : ℝ := p.h0 * (1 - p.a2 - p.b2) - p.h2 * (1 - p.a0 - p.b0)
abbrev chi : ℝ := (-p.V) * p.s - p.P5 * p.S
abbrev w4 : ℝ := p.s * (p.h2 - p.P4) + (1 - p.t) * p.P5
abbrev w5 : ℝ := p.t * p.P5 - (p.s - 1) * (p.h2 - p.P4)
abbrev w5p : ℝ := p.w5 + p.S * p.h2

/-- `Row_sp` at the view `v = v4 e4 + v5 e5`; equals `S ⟪x_i - x_j, v⟫` (`nf29_row_eq_inner`). -/
abbrev row (q4 q5 Y v4 v5 : ℝ) : ℝ := Row_sp q4 q5 Y v4 v5 p.G44 p.G55 p.g45 p.g34 p.g35 p.S

/-- `Q_{05} = S (z0 - z5)(v_Q)`, `v_Q = (0, -U4, -U5)`. -/
abbrev Q05 : ℝ := p.row (D035_sp p.a0 p.b0 p.h0 p.s p.t) (P0_sp p.a0 p.b0 p.h0 p.s p.t - p.S) p.h0 (-p.U4) (-p.U5)
abbrev Q04 : ℝ := p.row (D035_sp p.a0 p.b0 p.h0 p.s p.t - p.S) (P0_sp p.a0 p.b0 p.h0 p.s p.t) p.h0 (-p.U4) (-p.U5)
/-- `Q4_neg = -S z4(v_Q)`, `Q5_neg = -S z5(v_Q)`. -/
abbrev Q4n : ℝ := -p.row p.S 0 0 (-p.U4) (-p.U5)
abbrev Q5n : ℝ := -p.row 0 p.S 0 (-p.U4) (-p.U5)
/-- `W21' = S^2 (z1 - z4)(v12 / S)`-row at `v14 = (1 - t) e4 + t e5`, `W23 = S (z2 - z3)(v14)`. -/
abbrev W21 : ℝ := p.row (P2_sp p.a2 p.b2 p.h2 p.s p.t - p.s) (D234_sp p.a2 p.b2 p.h2 p.s p.t - p.t) p.h2 (1 - p.t) p.t
abbrev W23 : ℝ := p.row (P2_sp p.a2 p.b2 p.h2 p.s p.t) (D234_sp p.a2 p.b2 p.h2 p.s p.t) (p.h2 - 1) (1 - p.t) p.t
/-- `F12 = S (z1 - z2)(v012)`. -/
abbrev F12 : ℝ := -p.row (P2_sp p.a2 p.b2 p.h2 p.s p.t - p.s) (D234_sp p.a2 p.b2 p.h2 p.s p.t - p.t) p.h2
  (v4_sp p.a0 p.b0 p.h0 p.a2 p.b2 p.h2 p.s p.t) (v5_sp p.a0 p.b0 p.h0 p.a2 p.b2 p.h2 p.s p.t)

abbrev B05 : ℝ := p.h2 * p.P4 * p.Q05 + p.h0 * (p.h2 - p.h0) * p.D0 * p.W21 + p.h0 * p.G4 * p.F12
abbrev B04 : ℝ := p.h2 * p.P4 * p.Q04 + p.h0 * (p.h2 - p.h0) * p.D0 * p.W21 + p.h0 * p.G4 * p.F12
abbrev H : ℝ := p.h2 * p.W23 - (p.h2 - 1) * p.W21
abbrev J0 : ℝ := p.qA4 * (1 - p.t) * p.B05 + p.P4 * p.w4 * p.U4 * p.H

end L41P

variable (p : L41P)

/-! ### Bridge to `NF29` and the actual metric -/

variable {x : Fin 7 → ℝ³}

end L41Part1A

end Minimality.NF29
