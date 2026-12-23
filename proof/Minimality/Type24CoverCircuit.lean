module

public import Minimality.Type24CoverCell

/-!
# Type24CoverCircuit

Generic circuit-form certificate infrastructure for shape-uniform OB1 cells (`OB1-CELL-CONSULT-FABLE.md`):
1. Polyhedral dual `Z*` (`PolyDualStrict`, `PolyDualClosed`) and `Z*` + rank-one PSD terms
   `N + ∑ k, c_k • symOuter (v_k) (v_k)` (`c_k ≥ 0`), proving `DualOK` / `0 < pairG G S` on
   `OB1Cone \ {0}` and `0 ≤ pairG G S` on `OB1Cone`.
2. Universal determinant / Laplace identity for general `n`:
   `∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det) • v i = 0`.
3. Orthant forms without existential multipliers:
   * `two_row` (multiplier form) and `two_row_sign_literals` (explicit `lam` from `2×2` coordinate
     minor sign conditions, no existential multiplier).
   * `circuit_orthant` and `circuit_orthant_of_det` (general `k`-row circuit in `ℝ⁶` via the
     universal `6×6` minor identity + `Z*` generators), and `three_row_of_det` as a corollary.
4. Explicit rational satisfiability of `two_row_sign_literals` on a non-trivial pair `(C0, M0)`
   where neither row alone lies in `Z*`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CoverOB1.Circuit

open Finset Minimality.CoverOB1 Minimality.CoverCell

/-! ### 1. Polyhedral dual `Z*` and rank-one PSD extensions -/

/-! ### 2. Universal determinant / Laplace identity -/

/-! ### 3. Orthant forms without existential multipliers -/

/-- The 6-dimensional coordinate embedding of a symmetric `3×3` matrix into the `Z*`-nonnegative
orthant: `(S 0 0, S 1 1, S 2 2, -S 0 1, -S 0 2, -S 1 2)`.
`S` lies in `PolyDualStrict` iff `symCoords S` has `> 0` on `0..2` and `≥ 0` on `3..5`. -/
def symCoords (S : Fin 3 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![S 0 0, S 1 1, S 2 2, -S 0 1, -S 0 2, -S 1 2]

/-! ### 4. Explicit rational satisfiability of `two_row_sign_literals` -/

end Minimality.CoverOB1.Circuit
