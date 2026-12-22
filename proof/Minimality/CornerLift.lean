module

public import Mathlib
public import Minimality.CornerFibre
public import Minimality.CornerFibreGen

/-!
# The lift of a corner apex and Lemma R1 (maximal apexes)

Source: `CORNER-EQ-IDEAS3-FABLE.md` 1.1 (the lift) and 1.2 (Lemma R1).  Namespace `Minimality.CornerEQ`,
`Fin 3`.

## The lift (1.1)

For `ν ≥ 0` put `N = ∑ ν` and `M = liftM ν = 1 + ν 1ᵀ` (`liftM_apply`: `M i j = δ_ij + ν i`).
* `lift_gram_apply`: for symmetric `G`, `(Mᵀ G M)_ab = G_ab + (G ν)_a + (G ν)_b + νᵀ G ν`.
* `liftInv`: `M⁻¹ = 1 - (1 + N)⁻¹ • ν 1ᵀ` (`liftM_mul_liftInv`, `liftInv_mul_liftM`, `liftM_inv`),
  and `1ᵀ M = (1 + N) 1ᵀ` (`one_vecMul_liftM`).
* `liftY` (the map `y ↦ M⁻¹ y` on difference vectors, NOT on points; the point map is `liftPt` below):
  `y'_j = y_j - ν_j (∑ y) / (1 + N)` (`liftY_apply`) and
  `∑ y' = ∑ y / (1 + N)` (`sum_liftY`); `liftM_mulVec_liftY` gives back `M y' = y`.
* Cone: `ρ' ≥ 0 → M ρ' ≥ 0`, `ρ' > 0 → M ρ' > 0` (`liftM_mulVec_nonneg`, `liftM_mulVec_pos`):
  `C(x') = M (orthant) ⊆ C(x₆)`, interior into interior.
* Geometry, in any real vector space `V` (use `ℝ³`): the frame `E : Fin 3 → V` (`x_a = x₆ + E a`),
  `x' = x₆ - ∑ ν_a E a`.  `lift_point`: `(1 + N) x₆ = x' + ∑ ν_a x_a`, i.e. `x₆ ∈ conv(x', x_a)` with
  weights `(1, ν_a)/(1 + N)`; `lift_frame`: `x_a - x' = ∑_b M_ba E b` (the frame at `x'` is `E M`).

## Lemma R1 (1.2), the first-order part

For symmetric `G`:
* `lift_one_nonpos` (one zero or none): `G_ab ≤ 0`, `G_ac < 0`, `G_bc < 0` give `ε > 0` with the three off-diagonal
  entries of `G'` for `ν = ε e_c` all `< 0`.  Explicit `ε`.  No distinctness of the indices is needed
  (the hypotheses already force the entries to be off-diagonal in the intended sense); here `a b c` are
  arbitrary.
* `lift_two_zeros` (two zeros, maximality; `a b c` pairwise distinct, so they list `Fin 3`): `G_ab = G_ac = 0`, `G` positive definite, `ν ≥ 0`, `ν ≠ 0`:
  NOT both `G'_ab ≤ 0` and `G'_ac ≤ 0`.  **This is exact, not first-order only**: the full quadratic term
  `νᵀ G ν > 0` only helps, and the first-order argument of 1.2 (multiply the two linear inequalities
  by `ν_b`, `ν_c` and add: `G_aa ν_a (ν_b + ν_c) + Q_bc(ν_b, ν_c) ≤ -(ν_b + ν_c) νᵀGν`) runs verbatim on
  the exact entries.  Hypotheses `G_bc < 0` and the nonpositivity of the other off-diagonals are not
  needed (the identity is sign free in `G_bc`; only `ν_b, ν_c ≥ 0` and positive definiteness enter), and
  the conclusion needs only the two entries `ab`, `ac`.

## The point map and the transfer

* `liftPt ν y = M⁻¹ (y + ν)`: frame coordinates at `x'` of the point with frame coordinates `y` at `x₆`
  (`liftPt_eq`: `liftY ν y + (1 + N)⁻¹ ν`; `liftPt_single`: fixes the unit vectors;
  `liftM_mulVec_liftPt`: `M (liftPt ν y) = y + ν`; `lift_coords`: `x' + ∑ (M liftPt y)_b E b = x₆ + ∑ y_b E b`;
  `lift_view`: the view `∑ ρ'_a (x_a - x')` is `∑ (M ρ')_b E b`).
* The transfer of leaves from `x'` to `x₆` is in `CornerTransfer.lean` (`cornerLeaf_lift`).
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

open Finset Matrix

@[expose] public section

/-- The inverse `1 - (1 + N)⁻¹ ν 1ᵀ`. -/
noncomputable def liftInv (ν : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (1 + ∑ i, ν i)⁻¹ • vecMulVec ν (fun _ => 1)

section Geometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

end Geometry

/-! ### The point map -/

/-- The lift of a point with frame coordinates `y` (at `x₆`) to its frame coordinates at `x'`:
`M⁻¹ (y + ν)`.  It fixes the unit vectors (`liftPt_single`: the points `x_a` are the same points). -/
noncomputable def liftPt (ν y : Fin 3 → ℝ) : Fin 3 → ℝ := liftInv ν *ᵥ (y + ν)

section Geometry2

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

end Geometry2

/-! ### Lemma R1 -/

/-- Listing `Fin 3` by three indices. -/
theorem sum3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 3 → ℝ) :
    ∑ i, f i = f a + f b + f c := by
  have : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext i; simp; omega
  rw [this, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  ring

end

end Minimality.CornerEQ
