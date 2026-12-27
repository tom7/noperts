module

public import Minimality.RimCellStar
public import Minimality.ResidueRows

@[expose] public section

/-!
# Two views that flip a vector
* `hasInwardMotion_of_flip`: rank-1 two-view flip (`w = -α • ρ₁ + β • ρ₂` with `α, β > 0`,
   `w ≠ 0`, `w` in the cone of `PPRow`s at `ρ₁`, `-w` in the cone of `PPRow`s at `ρ₂`).
-/

namespace Minimality.ViewSOS

open Finset Matrix
open scoped RealInnerProductSpace
open Minimality Minimality.RimCell Minimality.T24.ResidueRows

/-- **Rank-1 two-view flip**:
if `w = -(α • ρ₁) + β • ρ₂` with `0 < α`, `0 < β`, `w ≠ 0`,
`w` is a nonnegative combination of `PPRow` vectors at `ρ₁`, and
`-w` is a nonnegative combination of `PPRow` vectors at `ρ₂`,
then `Y.image (emb E)` has an inward motion for every `E` with `0 < E.det`. -/
theorem hasInwardMotion_of_flip {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (a : ι₁ → Fin 3 → ℝ) (lam : ι₁ → ℝ)
    (s₂ : Finset ι₂) (b : ι₂ → Fin 3 → ℝ) (mu : ι₂ → ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) (Y : Finset (Fin 3 → ℝ))
    {ρ₁ ρ₂ w : Fin 3 → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hw : w ≠ 0)
    (hw_comb : w = -(α • ρ₁) + β • ρ₂)
    (hrow₁ : ∀ i ∈ s₁, PPRow Y ρ₁ (a i)) (hlam : ∀ i ∈ s₁, 0 ≤ lam i)
    (ha_sum : w = ∑ i ∈ s₁, lam i • a i)
    (hrow₂ : ∀ j ∈ s₂, PPRow Y ρ₂ (b j)) (hmu : ∀ j ∈ s₂, 0 ≤ mu j)
    (hb_sum : -w = ∑ j ∈ s₂, mu j • b j) :
    HasInwardMotion (Y.image (emb E)) := by
  by_contra hnot
  let G : Matrix (Fin 3) (Fin 3) ℝ := Eᵀ * E
  have hG : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hpair₁ : 0 ≤ (G *ᵥ w) ⬝ᵥ ρ₁ := by
    rw [ha_sum, row_sum]
    refine Finset.sum_nonneg fun i hi => mul_nonneg (hlam i hi) ?_
    by_contra hlt
    push Not at hlt
    exact hnot (hasInwardMotion_of_PPRow E hE Y (hrow₁ i hi) hlt)
  have hpair₂ : (G *ᵥ w) ⬝ᵥ ρ₂ ≤ 0 := by
    have hneg : 0 ≤ (G *ᵥ (-w)) ⬝ᵥ ρ₂ := by
      rw [hb_sum, row_sum]
      refine Finset.sum_nonneg fun j hj => mul_nonneg (hmu j hj) ?_
      by_contra hlt
      push Not at hlt
      exact hnot (hasInwardMotion_of_PPRow E hE Y (hrow₂ j hj) hlt)
    rw [Matrix.mulVec_neg, neg_dotProduct] at hneg
    linarith
  have hww_le : (G *ᵥ w) ⬝ᵥ w ≤ 0 := by
    conv_lhs => rhs; rw [hw_comb]
    rw [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hww_pos := pairing_pos E hE hw
  linarith

end Minimality.ViewSOS
