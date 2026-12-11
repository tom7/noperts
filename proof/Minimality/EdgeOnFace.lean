module

public import Minimality.RimCellConv

@[expose] public section

set_option autoImplicit false
open Matrix
open scoped RealInnerProductSpace

namespace Minimality.RimCell

/-- Edge-on face lemma (EO): two rims `y1`, `y2` (any sizes), `ρ` in both closed cells,
`σ` in the closed cone of `y1`, `-σ` in the closed cone of `y2`: either Rupert or the
Gram pairing `((Eᵀ E) σ) ⬝ᵥ ρ` vanishes. -/
theorem isRupert_or_pair_eq_zero {k1 k2 : ℕ} [NeZero k1] [NeZero k2] (hk1 : 3 ≤ k1) (hk2 : 3 ≤ k2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (y1 : ZMod k1 → Fin 3 → ℝ) (hy1 : Function.Injective y1)
    (y2 : ZMod k2 → Fin 3 → ℝ) (hy2 : Function.Injective y2) (Y : Finset (Fin 3 → ℝ))
    (hy1Y : ∀ i, y1 i ∈ Y) (hy2Y : ∀ i, y2 i ∈ Y) {ρ σ : Fin 3 → ℝ}
    (hρ1 : ρ ∈ closure (cellSet Y y1)) (hρ2 : ρ ∈ closure (cellSet Y y2))
    (hσ1 : σ ∈ closure (convSet y1)) (hσ2 : -σ ∈ closure (convSet y2))
    (hR : ¬ IsRupert (Y.image (emb E))) :
    ((Eᵀ * E) *ᵥ σ) ⬝ᵥ ρ = 0 := by
  have h1 : 0 ≤ ((Eᵀ * E) *ᵥ σ) ⬝ᵥ ρ := by
    by_contra h
    exact hR (isRupert_of_conv_pair_closure hk1 E hE y1 hy1 Y hy1Y hρ1 hσ1 (not_le.mp h))
  have h2 : 0 ≤ ((Eᵀ * E) *ᵥ (-σ)) ⬝ᵥ ρ := by
    by_contra h
    exact hR (isRupert_of_conv_pair_closure hk2 E hE y2 hy2 Y hy2Y hρ2 hσ2 (not_le.mp h))
  rw [Matrix.mulVec_neg, neg_dotProduct] at h2
  linarith

end Minimality.RimCell

#print axioms Minimality.RimCell.isRupert_or_pair_eq_zero
