module

public import MathlibSubset

/-!
# OB1DualCone

OB1 dual cone (Lemma DC, OB1-ARCH-CONSULT-REPLY.md, sufficient directions): for a real symmetric PSD G on Fin n with nonpositive off-diagonal entries (the OB1 metric cone), tr(G M) >= 0 whenever M_aa >= 0 and sym(M)_ab <= sqrt(M_aa M_bb) (trace_nonneg); a depth row rho^T G w is >= 0 when rho_a w_a >= 0 and each cross pair is <= 0 or balanced (depth_row_nonneg).  Proof: tr(GM) >= r^T G r with r_a = sqrt(M_aa).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Lemma DC (sufficient directions): dual cone of the OB1 metric cone
(symmetric PSD, off-diagonal <= 0).  Any `n`. Mathlib-only. -/

open Finset

namespace OB1DualCone

variable {n : ℕ}

/-- (b<=) `tr (G M) = ∑ a b, G a b * M b a` is `≥ 0` when `G` is symmetric PSD with nonpositive
off-diagonal and `M a a ≥ 0`, `(M a b + M b a)/2 ≤ √(M a a * M b b)` for `a ≠ b`. -/
theorem trace_nonneg (G M : Fin n → Fin n → ℝ)
    (hsymm : ∀ a b, G a b = G b a)
    (hpsd : ∀ x : Fin n → ℝ, 0 ≤ ∑ a, ∑ b, x a * G a b * x b)
    (hoff : ∀ a b, a ≠ b → G a b ≤ 0)
    (hdiag : ∀ a, 0 ≤ M a a)
    (hpair : ∀ a b, a ≠ b → (M a b + M b a) / 2 ≤ Real.sqrt (M a a * M b b)) :
    0 ≤ ∑ a, ∑ b, G a b * M b a := by
  set r : Fin n → ℝ := fun a => Real.sqrt (M a a) with hr
  have key : ∀ a b, G a b * (r a * r b) ≤ G a b * ((M a b + M b a) / 2) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have : r a * r a = M a a := Real.mul_self_sqrt (hdiag a)
      rw [this]; apply le_of_eq; congr 1; ring
    · have h1 : (M a b + M b a) / 2 ≤ r a * r b := by
        have := hpair a b hab
        rwa [Real.sqrt_mul (hdiag a)] at this
      exact mul_le_mul_of_nonpos_left h1 (hoff a b hab)
  have e1 : ∑ a, ∑ b, G a b * M b a = ∑ a, ∑ b, G a b * ((M a b + M b a) / 2) := by
    have : ∑ a, ∑ b, G a b * M b a = ∑ a, ∑ b, G a b * M a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsymm a b]
    have h2 : ∑ a, ∑ b, G a b * ((M a b + M b a) / 2)
        = (∑ a, ∑ b, G a b * M a b + ∑ a, ∑ b, G a b * M b a) / 2 := by
      have : ∀ a b, G a b * ((M a b + M b a) / 2) = (G a b * M a b + G a b * M b a) / 2 := by
        intro a b; ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [h2, ← this]; ring
  rw [e1]
  calc (0:ℝ) ≤ ∑ a, ∑ b, r a * G a b * r b := hpsd r
    _ = ∑ a, ∑ b, G a b * (r a * r b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b

/-- (c<=) depth-row corollary: `rho^T G w = ∑ a b, rho a * G a b * w b ≥ 0`. -/
theorem depth_row_nonneg (G : Fin n → Fin n → ℝ) (rho w : Fin n → ℝ)
    (hsymm : ∀ a b, G a b = G b a)
    (hpsd : ∀ x : Fin n → ℝ, 0 ≤ ∑ a, ∑ b, x a * G a b * x b)
    (hoff : ∀ a b, a ≠ b → G a b ≤ 0)
    (hdiag : ∀ a, 0 ≤ rho a * w a)
    (hpair : ∀ a b, a ≠ b →
      (rho a * w b ≤ 0 ∧ rho b * w a ≤ 0) ∨ rho a * w b = rho b * w a) :
    0 ≤ ∑ a, ∑ b, rho a * G a b * w b := by
  have h := trace_nonneg G (fun a b => rho a * w b) hsymm hpsd hoff hdiag (by
    intro a b hab
    have hn : 0 ≤ (rho a * w a) * (rho b * w b) := mul_nonneg (hdiag a) (hdiag b)
    rcases hpair a b hab with ⟨h1, h2⟩ | h
    · exact le_trans (by linarith) (Real.sqrt_nonneg _)
    · apply Real.le_sqrt_of_sq_le
      have : (rho a * w b + rho b * w a) / 2 = rho a * w b := by rw [← h]; ring
      rw [this]
      have e : (rho a * w b) ^ 2 = (rho a * w b) * (rho b * w a) := by rw [← h]; ring
      rw [e]; nlinarith)
  refine le_of_le_of_eq h ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsymm b a]; ring

/-- Satisfiability: G = identity (3x3), rho = w = (1,-1,0). -/
example : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3,
    (![1, -1, 0] : Fin 3 → ℝ) a * (if a = b then (1:ℝ) else 0) * (![1, -1, 0] : Fin 3 → ℝ) b := by
  refine depth_row_nonneg (fun a b => if a = b then (1:ℝ) else 0) _ _ ?_ ?_ ?_ ?_ ?_
  · intro a b; simp [eq_comm]
  · intro x; simp [Fin.sum_univ_three]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · intro a b h; simp [h]
  · intro a; fin_cases a <;> simp
  · intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢

end OB1DualCone
