module

public import Mathlib
public import Minimality.CornerEQCert

/-!
# Lemma PIV-DC: a finite family of pivot triples, uniform over the OB1 metric cone

`isRupert_of_pivot_ob1`: triples `(ρ_t, σ_t, λ_t)`, `ρ_t` in the closed rim cell of a rim cycle
`y_t`, `σ_t` in the closed cone of `y_t`, `λ_t ≥ 0`, such that `M = -(∑ λ_t (ρ_t σ_tᵀ + σ_t ρ_tᵀ))/2`
has `M_aa ≥ 0`, some `M_aa > 0`, `M_ab ≤ 0` (`a ≠ b`): then every frame map `E` with `det E > 0` and
`EᵀE` having nonpositive off-diagonal entries gives a Rupert image.  Proof: `∑ λ_t ρ_tᵀ G σ_t =
-tr(G M) < 0`, so some `ρ_tᵀ G σ_t < 0`, and `isRupert_of_conv_pair_closure` applies directly
(no continuity step, the closure version of the pairing lemma is used).
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

open Finset Matrix
open Minimality.RimCell

@[expose] public section

/-- The dual-cone matrix `M_ab = -(∑_t λ_t (ρ_t a σ_t b + ρ_t b σ_t a)) / 2`. -/
noncomputable def pivM {ι : Type*} [Fintype ι] (lam : ι → ℝ) (ρ σ : ι → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  -(∑ t, lam t * (ρ t a * σ t b + ρ t b * σ t a)) / 2

end

end Minimality.CornerEQ
