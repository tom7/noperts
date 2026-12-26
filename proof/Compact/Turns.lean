module

public import Compact.Reduction

@[expose] public section

/-!
# The rotations of a group, given by quaternions

It is simplest to multiply quaternions, of any length: `Turns G q₀ u` says that the rotation with the quaternion `q₀ + u` is in the group `G`.
-/

namespace Compact

open scoped Matrix

/-- The rotation with the quaternion `q₀ + u` is in `G`. -/
def Turns (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := 0 < qsq q₀ u ∧ (qsq q₀ u)⁻¹ • turnMat q₀ u ∈ G

variable {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {p₀ q₀ : ℝ} {u v : Fin 3 → ℝ}

theorem turnMat_mul (p₀ q₀ : ℝ) (u v : Fin 3 → ℝ) : turnMat p₀ u * turnMat q₀ v = turnMat (p₀ * q₀ - u ⬝ᵥ v) (p₀ • v + q₀ • u + u ⨯₃ v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

theorem qsq_mul (p₀ q₀ : ℝ) (u v : Fin 3 → ℝ) : qsq (p₀ * q₀ - u ⬝ᵥ v) (p₀ • v + q₀ • u + u ⨯₃ v) = qsq p₀ u * qsq q₀ v := by
  simp [qsq, dotProduct, Fin.sum_univ_three, crossProduct]; ring

theorem Turns.mul (hG : IsFiniteGroup G) (h : Turns G p₀ u) (h' : Turns G q₀ v) : Turns G (p₀ * q₀ - u ⬝ᵥ v) (p₀ • v + q₀ • u + u ⨯₃ v) := by
  refine ⟨by rw [qsq_mul]; exact mul_pos h.1 h'.1, ?_⟩
  have := hG.mul _ h.2 _ h'.2
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, turnMat_mul, ← mul_inv, ← qsq_mul] at this

theorem Turns.inv (hG : IsFiniteGroup G) (h : Turns G q₀ u) : Turns G q₀ (-u) := by
  have e : qsq q₀ (-u) = qsq q₀ u := by simp [qsq]
  refine ⟨e ▸ h.1, ?_⟩
  have := hG.inv _ h.2
  rw [Matrix.transpose_smul] at this
  rw [e]
  convert this using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat] <;> ring

/-- Only the direction of the quaternion matters. -/
theorem Turns.of_smul {k : ℝ} (hk : k ≠ 0) (h : Turns G q₀ u) (e₀ : q₀ = k * p₀) (e : u = k • v) : Turns G p₀ v := by
  subst e₀ e
  have e1 : qsq (k * p₀) (k • v) = k ^ 2 * qsq p₀ v := by simp [qsq]; ring
  have e2 : turnMat (k * p₀) (k • v) = k ^ 2 • turnMat p₀ v := by ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat] <;> ring
  obtain ⟨h0, h⟩ := h
  rw [e1] at h0
  refine ⟨pos_of_mul_pos_right h0 (sq_nonneg k), ?_⟩
  rwa [e1, e2, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hk), one_mul] at h

theorem Turns.det (h : Turns G q₀ u) : ((qsq q₀ u)⁻¹ • turnMat q₀ u).det = 1 := by
  have e : q₀ ^ 2 + u ⬝ᵥ u = qsq q₀ u := rfl
  rw [Matrix.det_smul, det_turnMat, Fintype.card_fin, e, ← mul_pow, inv_mul_cancel₀ h.1.ne', one_pow]

/-- If no image of the view, with either sign, has a larger product with `c`, then the view is on the side of `c` of the mirror of each half-turn. -/
theorem Turns.mirror {m c r : Fin 3 → ℝ} (hr : Turns G 0 r) (h : ∀ g ∈ G, -(c ⬝ᵥ (g *ᵥ m)) ≤ c ⬝ᵥ m) (hc : 0 < c ⬝ᵥ r) : 0 ≤ r ⬝ᵥ m := by
  have h1 := h _ hr.2
  have e : qsq 0 r = r ⬝ᵥ r := by simp [qsq]
  have h0 : 0 < r ⬝ᵥ r := e ▸ hr.1
  rw [Matrix.smul_mulVec, turnMat_mulVec, dotProduct_smul, e, smul_eq_mul, ← mul_neg, inv_mul_le_iff₀ h0] at h1
  have e2 : c ⬝ᵥ turn 0 r m = -(r ⬝ᵥ r) * (c ⬝ᵥ m) + 2 * (r ⬝ᵥ m) * (c ⬝ᵥ r) := by simp [turn, dotProduct_add, dotProduct_smul]
  rw [e2] at h1
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (r ⬝ᵥ m) * (c ⬝ᵥ r)) hc

end Compact

end
