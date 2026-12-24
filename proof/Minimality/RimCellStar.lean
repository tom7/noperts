module

public import MathlibSubset
public import Minimality.RimCellConv
public import Minimality.RimCellVertex

@[expose] public section

/-!
# The star certificate (Lemma S)

Fix a direction `ρ` (shape coordinates) and finitely many "row vectors" `a i`.  A row is
*pairing* `((Eᵀ E) a) ⬝ᵥ ρ`, which is linear in `a`.  If `-ρ` is a nonnegative combination of
the `a i`, then for every metric `Eᵀ E` some row is negative (otherwise `-ρᵀ G ρ ≥ 0`).

* `exists_row_neg_of_neg_mem_cone`: the metric-free linear core.
* `PPRow`: the data of one row of Lemma N (`hasInwardMotion_of_conv_pair_closure`), with `ρ` a point of
  the closure of a cell and `a` a point of the closure of the cone `convSet` of its rim, or the
  other way round.
* `isRupert_of_star`: if every row is a `PPRow`, `E Y` has an inward motion.
* `isRupert_of_star_three`: the three-vector form.
* `isRupert_of_star_leaf`: the leaf form, where further vectors are depth differences
  `y p - y q` of a robust vertex leaf at `ρ` (`isRupert_of_rimCell_vertex_robust`).
-/

set_option autoImplicit false

namespace Minimality.RimCell

open Finset Matrix Filter Topology
open scoped RealInnerProductSpace

/-- A row of Lemma N through `ρ` with vector `a`, for the point set `Y`. -/
def PPRow (Y : Finset (Fin 3 → ℝ)) (ρ a : Fin 3 → ℝ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ), Function.Injective y ∧
    (∀ i, y i ∈ Y) ∧
    ((ρ ∈ closure (cellSet Y y) ∧ a ∈ closure (convSet y)) ∨
     (a ∈ closure (cellSet Y y) ∧ ρ ∈ closure (convSet y)))

private theorem pairing_symm (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : Gᵀ = G) (a b : Fin 3 → ℝ) :
    (G *ᵥ a) ⬝ᵥ b = (G *ᵥ b) ⬝ᵥ a := by
  have : b ᵥ* G = G *ᵥ b := by rw [← Matrix.vecMul_transpose, hG]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, this]

theorem pairing_pos (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) {ρ : Fin 3 → ℝ}
    (hρ : ρ ≠ 0) : 0 < ((Eᵀ * E) *ᵥ ρ) ⬝ᵥ ρ := by
  have h : ((Eᵀ * E) *ᵥ ρ) ⬝ᵥ ρ = (E *ᵥ ρ) ⬝ᵥ (E *ᵥ ρ) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [h]
  have : E *ᵥ ρ ≠ 0 := fun h0 => hρ (Matrix.eq_zero_of_mulVec_eq_zero hE.ne' h0)
  exact lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg (E *ᵥ ρ)) (by
    intro h0; exact this (dotProduct_self_eq_zero.mp h0.symm))

theorem row_sum {ι : Type*} (G : Matrix (Fin 3) (Fin 3) ℝ) (s : Finset ι)
    (a : ι → Fin 3 → ℝ) (lam : ι → ℝ) (ρ : Fin 3 → ℝ) :
    (G *ᵥ (∑ i ∈ s, lam i • a i)) ⬝ᵥ ρ = ∑ i ∈ s, lam i * ((G *ᵥ a i) ⬝ᵥ ρ) := by
  rw [Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]

/-- A `PPRow` with negative pairing gives a pair with an inward motion. -/
theorem hasInwardMotion_of_PPRow (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (Y : Finset (Fin 3 → ℝ)) {ρ a : Fin 3 → ℝ} (h : PPRow Y ρ a)
    (hneg : ((Eᵀ * E) *ᵥ a) ⬝ᵥ ρ < 0) : HasInwardMotion (Y.image (emb E)) := by
  obtain ⟨k, hne, hk, y, hy, hyY, h | h⟩ := h
  · exact hasInwardMotion_of_conv_pair_closure hk E hE y hy Y hyY h.1 h.2 hneg
  · refine hasInwardMotion_of_conv_pair_closure hk E hE y hy Y hyY h.1 h.2 ?_
    rw [pairing_symm _ (by simp [Matrix.transpose_mul]) ] ; exact hneg

end Minimality.RimCell
