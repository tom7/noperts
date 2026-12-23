module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24
public import Minimality.Type24SAT.Geo.Top

/-!
# Type 24: the 4-rim pieces I and III of circle 236 in the hidden-cap cone

Formalizes the closed-cell region lemmas (`(i)`) and Q4 leaves (`(ii)`) for the two 4-rim pieces
of circle `236` (`0 5 2 6` = piece I, `0 2 6 4` = piece III) in `Minimality.T24.EG`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EG

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

variable {x : Fin 7 → ℝ³}

/-! ## Cells and cycles -/

/-! ## The shape-only end views -/

/-! ## Private algebraic helpers -/

/-! ## (i) Region lemmas

Nondegeneracy hypotheses of the edge cases (gate: necessary and sufficient on the pool):
* piece I: `h4 : 0 < ⟪F.N 4, x 3 - x 2⟫` (facet `046` faces front at `u_32`; in corner coordinates
  `a3 - ω4 (b3 - 1) + c3 > 0`, i.e. `s74 > 0`: `M74` comes after `u_32` on the pencil).  Automatic when
  `b3 ≤ 1` (`h4_of_b3_le`).  When it fails (`1 < b3`, `s74 ≤ 0`) the chord-26 sector has no piece I.
* piece III: `h2 : 0 < ⟪F.N 2, x 3 - x 6⟫` (facet `025` faces front at `u_36`; `a3 + b3 - ω5 (c3 - 1) > 0`,
  i.e. `s27 < 1`).  Automatic when `c3 ≤ 1` (`h2_of_c3_le`). -/

/-! ## (i) Region lemmas -/

/-! ## (i) assembled (proved from the region lemmas) -/

theorem n7_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
  rw [F.inner_sub, F.zero 7 2 (by decide)]
  have := F.neg 7 0 (by decide)
  linarith

/-! ## (ii) The leaves (proved from (i) and `isRupert_of_closedCell_q4`)

`hn` = "not D_A at both ends", `hp` = "not D_B at both ends" (Fable 1.4): for the 4-cycle `c`,
`D_A(g)` is `∀ p ∈ diagPairs, 0 ≤ ⟪x (c p.1) - x (c p.2), g⟫` (`min(z_c0, z_c2) ≥ max(z_c1, z_c3)`),
`D_B(g)` the same with `≤ 0`. -/

end Minimality.T24.EG
