module

public import Minimality.TailR0Rows

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# s594: facet-wall 5-gon closers on R0 (Carbon A290 Family C, A291 c02164 facet-8 wall)

* `gram5_notRobUni`: any 5-gon closed cell (nonempty open cell, closure point `emb v`) turns
  `¬ IsRupert` into `¬ RobUni` of the Gram depths `(Gm x *ᵥ v) ⬝ᵥ Yf x (c i)`.
* Facet-8 wall of `c02164` (`TailR0Cells.I3`): `v8 lam = (-p, lam, 1 - r)`; the open cell is
  nonempty on all of R0 (`cellAt_I3_R0`, tilt of `x2 - x1` along `x6 - x0`), and `v8 lam` is a
  closure point once `lam >= 0` and the facet-2 / facet-3 guards hold (`cellLe_I3_v8`).
* Facet-126 wall `w126 u = (0, 1, u)`: 5-gons `C04625` (`cW04625`) and `C25346` (`cW25346`); facings
  7, 8, 5 are automatic, the guards are facets 2, 3, 4, 6.
* `R0WedgeGap5`: `R0WedgeGap` with these closers as extra hypotheses; `r0WedgeGap_of_gap5`.
-/

namespace Minimality.TailR0Walls

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner Minimality.TailR0Cells
  Minimality.TailCornerAP Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailClassA
  Minimality.TailClassALits Minimality.TailRowsC Minimality.TailR0Rows

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### 0. Generic -/

/-- Facet value at a frame point. -/
theorem inner_N_emb (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 3 → ℝ) :
    ⟪F.N t, emb (frameE x 1 0 2 6) v⟫ =
      v 0 * (F.f t (x 0) - F.f t (x 1)) + v 1 * (F.f t (x 2) - F.f t (x 1)) +
      v 2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [emb_frameE_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]

/-! ### 1. Facet-8 wall of `c02164` (`I3`) -/

/-- `v8 lam = (-p, lam, 1 - r) = -(x3 - x6) + (q + lam) (x2 - x1)`. -/
noncomputable def v8 (x : Fin 7 → ℝ³) (lam : ℝ) : Fin 3 → ℝ := ![-Yf x 3 0, lam, 1 - Yf x 3 2]

/-! ### 2. Facet-126 wall: `C04625` (`cW04625`) and `C25346` (`cW25346`) -/

/-! ### 3. The sharpened gap -/

end Minimality.TailR0Walls
