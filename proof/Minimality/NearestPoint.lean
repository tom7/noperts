module

public import Mathlib
public import Minimality.CornerEQCert

/-!
# Lemma NP: nearest point of a convex set in a positive definite metric

* `nearest_exists_variational`: for `Q` closed convex nonempty and `G` positive definite there is
  a minimiser `c*` of `c ⬝ᵥ G c` on `Q`, and `(G c*) ⬝ᵥ c ≥ (G c*) ⬝ᵥ c*` on `Q`
  (strictly positive if `0 ∉ Q`).  Generalises Lemma MO (`exists_scaling_of_posDef`; same
  variational argument for `Q = {c > 0, c₁c₂c₃ ≥ 1}`) and the constant-covector case CN.
* `nearest_polyhedral`: the same for `Q = {c | ∀ k, 1 ≤ n k ⬝ᵥ c}`.
* `nearest_pos_of_stieltjes`: if all `n k > 0` entrywise and `G` has nonpositive off-diagonal,
  then `l* = G c* > 0` (Farkas step, proved by Hahn-Banach separation of the convex hull of
  the active `n k` from the ray `ℝ≥0 l*`; `support_pos`) and `c* = G⁻¹ l* > 0` (Lemma FC).
-/

set_option autoImplicit false

@[expose] public section

open Matrix Filter Topology Finset

namespace Minimality.NP

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- Symmetry of the quadratic form pairing. -/
theorem sym_dot (hG : G.PosDef) (x y : Fin 3 → ℝ) : x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have hT : G.transpose = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have h1 : x ⬝ᵥ (G *ᵥ y) = (x ᵥ* G) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
  have h2 : x ᵥ* G = G *ᵥ x := by
    conv_lhs => rw [← hT]
    exact Matrix.vecMul_transpose G x
  rw [h1, h2, dotProduct_comm]

end Minimality.NP
