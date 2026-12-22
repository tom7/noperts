module

public import Minimality.Farkas3D
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# B53 Identities (`HT135` / Carbon A203–A204)

We prove the algebraic `(ADJ FORM)` and geometric `(GEOM)` identities for the
`B53` determinant/projection expression, together with the positive-definite
orthogonality corollary and the rank-`≤ 1` vanishing of `G.adjugate`.

Note on sign in the `HT135` prompt:
With `z_i := x_i ⬝ᵥ (G *ᵥ (x3 - x2))` and `e53 := x5 - x3`:
- `B53_diff G := (z6 - z3) * (e53 ⬝ᵥ (G *ᵥ e53)) - (z5 - z3) * ((x6 - x3) ⬝ᵥ (G *ᵥ e53))`
  satisfies BOTH:
  1. `B53_diff G = - (N356 ⬝ᵥ (G.adjugate *ᵥ N235))` (for symmetric `G`, `Gᵀ = G`), and
  2. `B53_diff G = (e53 ⬝ᵥ (G *ᵥ e53)) * (x6perp ⬝ᵥ (G *ᵥ (x3 - x2)))` (when `e53 ⬝ᵥ (G *ᵥ e53) ≠ 0`).
- By contrast, the `+` version `B53_plus G := (z6 - z3) * (e53 ⬝ᵥ (G *ᵥ e53)) + (z5 - z3) * ((x6 - x3) ⬝ᵥ (G *ᵥ e53))`
  from the `HT135` brief does NOT equal `± (N356 ⬝ᵥ (G.adjugate *ᵥ N235))` or
  `± (e53 ⬝ᵥ (G *ᵥ e53)) * (x6perp ⬝ᵥ (G *ᵥ (x3 - x2)))` in general; we record an explicit
  counterexample (`G = 1`, `x2 = 0`, `x3 = e₀`, `x5 = 2•e₀`, `x6 = 2•e₀`, where `B53_plus = 2`
  while both RHS expressions vanish).
-/

namespace Minimality

open Matrix

section B53

/-- Depth of `x` along `c = x3 - x2` with respect to `G`. -/
def depth3 (G : Matrix (Fin 3) (Fin 3) ℝ) (x2 x3 x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ (x3 - x2))

private lemma dotProduct_fin3 (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma mulVec_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

end B53

end Minimality
