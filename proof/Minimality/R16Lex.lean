module

public import Minimality.LC126Red
public import Minimality.Type24VVFree
public import Minimality.MonoCorner

/-!
# R16Lex: the `LC126Red` residues `R16` / `R15` on Cell 1 are closed by the lex view `a295a` (mirror)

`R16` (facet `346` down at `V126`) + `r ≤ 1` forces `f8(x2) < f8(x1) < f8(x0)` (Step A: metric-free once
`⟪N8, V126⟫ < 0` is given; `sigma8 = (1 - c)(p + q) - (a + b)(1 - r) > 0` is its shape form).  At the view
`b = x0 - x2` with tilt `x6 - x1` the facet word is `D U D U U D D D U` (facets `0 .. 8`; `012`, `025` edge-on,
decided by the tilt; `025` needs `ω5 > 0`), the rim is `0-1-6-3-5`, and its depths are `RobUni` from the two
strictly monotone corners `1`, `6` (`z0 > z1 > z6 > z3`: OB1, `h12 < h02`, first disjunct of `L3aDisj`).

Mirror (`R15`): view `x0 - x6`, tilt `x2 - x1`, rim `0-1-2-3-4`, `h12 < h01`, second disjunct of `L3aDisj`.
-/

@[expose] public section

namespace Minimality.R16Lex

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.FootView126
open Minimality.LexCell Minimality.LC126Red

variable {x : Fin 7 → ℝ³}

/-! ### Step A (pure core) -/

/-! ### Step A (geometric) -/

/-- Linearity of a facet functional along the oblique frame at `1`. -/
theorem fac_rep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    ⟪F.N t, x v - x 1⟫ = oblX0 x v * ⟪F.N t, x 0 - x 1⟫ + oblX2 x v * ⟪F.N t, x 2 - x 1⟫ +
      oblX6 x v * ⟪F.N t, x 6 - x 1⟫ := by
  have T := T24.M4.type24OfFac F
  have hrep : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [hrep, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]

/-! ### Step B: metric-free facet signs -/

/-- Facet `t` contains `i`, not `j`: `⟪N t, x i - x j⟫ > 0`. -/
theorem up_of_mem (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S24 t)
    (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; linarith [F.neg t j hj]

/-! ### Step C: the lex view -/

/-! ### Consumer forms on the `LC126Red` residues -/

end Minimality.R16Lex
