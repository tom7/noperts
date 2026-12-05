module

public import Mathlib
public import Minimality.CornerKite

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

/-- Strict trace inequality: only `G a a > 0`, `G a b ≤ 0`, `M a a ≥ 0`, `M a b ≤ 0`. -/
theorem trace_pos_of_diag (G M : Fin 3 → Fin 3 → ℝ) (hGd : ∀ a, 0 < G a a)
    (hGo : ∀ a b, a ≠ b → G a b ≤ 0) (h1 : ∀ a, 0 ≤ M a a) (h2 : ∃ a, 0 < M a a)
    (h3 : ∀ a b, a ≠ b → M a b ≤ 0) : 0 < ∑ a, ∑ b, G a b * M a b := by
  have hrow : ∀ a, G a a * M a a ≤ ∑ b, G a b * M a b := fun a => by
    refine Finset.single_le_sum (f := fun b => G a b * M a b) (fun b _ => ?_) (mem_univ a)
    by_cases hab : a = b
    · subst hab; exact mul_nonneg (hGd a).le (h1 a)
    · exact mul_nonneg_of_nonpos_of_nonpos (hGo a b hab) (h3 a b hab)
  obtain ⟨a0, ha0⟩ := h2
  calc (0:ℝ) < G a0 a0 * M a0 a0 := mul_pos (hGd a0) ha0
    _ ≤ ∑ b, G a0 b * M a0 b := hrow a0
    _ ≤ ∑ a, ∑ b, G a b * M a b :=
      Finset.single_le_sum (f := fun a => ∑ b, G a b * M a b) (fun a _ =>
        Finset.sum_nonneg fun b _ => by
          by_cases hab : a = b
          · subst hab; exact mul_nonneg (hGd a).le (h1 a)
          · exact mul_nonneg_of_nonpos_of_nonpos (hGo a b hab) (h3 a b hab)) (mem_univ a0)

theorem sum_pivot_eq {ι : Type*} [Fintype ι] (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ∀ a b, G a b = G b a) (lam : ι → ℝ) (ρ σ : ι → Fin 3 → ℝ) :
    ∑ t, lam t * ((G *ᵥ σ t) ⬝ᵥ ρ t) = - ∑ a, ∑ b, G a b * pivM lam ρ σ a b := by
  have e1 : ∀ t, (G *ᵥ σ t) ⬝ᵥ ρ t = ∑ a, ∑ b, G a b * (ρ t a * σ t b) := fun t => by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have e3 : ∀ a b, G a b * pivM lam ρ σ a b = ∑ t, (-(lam t) / 2) *
      (G a b * (ρ t a * σ t b) + G a b * (ρ t b * σ t a)) := fun a b => by
    simp only [pivM]
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have e4 : ∀ t, ∑ a, ∑ b, G a b * (ρ t b * σ t a) = ∑ a, ∑ b, G a b * (ρ t a * σ t b) := fun t => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hG b a]
  simp only [e3]
  have e5 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ t, (-(lam t) / 2) *
      (G a b * (ρ t a * σ t b) + G a b * (ρ t b * σ t a)) = ∑ t, (-(lam t) / 2) *
      ∑ a, ∑ b, (G a b * (ρ t a * σ t b) + G a b * (ρ t b * σ t a)) := by
    have h : ∀ a : Fin 3, ∑ b : Fin 3, ∑ t, (-(lam t) / 2) *
        (G a b * (ρ t a * σ t b) + G a b * (ρ t b * σ t a)) = ∑ t, ∑ b : Fin 3, (-(lam t) / 2) *
        (G a b * (ρ t a * σ t b) + G a b * (ρ t b * σ t a)) := fun a => Finset.sum_comm
    simp_rw [h]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [e5, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_add_distrib, e4, e1]
  ring

theorem isRupert_of_pivot_ob1 {ι : Type*} [Fintype ι]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (ρ σ : ι → Fin 3 → ℝ) (lam : ι → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (H1 : ∀ a, 0 ≤ pivM lam ρ σ a a) (H2 : ∃ a, 0 < pivM lam ρ σ a a)
    (H3 : ∀ a b, a ≠ b → pivM lam ρ σ a b ≤ 0) :
    IsRupert (Y.image (emb E)) := by
  set G := Eᵀ * E with hGdef
  have hGs : ∀ a b, G a b = G b a := fun a b => by
    simp [hGdef, Matrix.mul_apply, mul_comm]
  have hGd : ∀ a, 0 < G a a := fun a => by
    have h := gram_pos E hE (x := Pi.single a 1) (by
      intro h; have := congrFun h a; simp at this)
    simpa [mulVec, dotProduct, Pi.single_apply] using h
  have hpos := trace_pos_of_diag G _ hGd hGo H1 H2 H3
  have hsum := sum_pivot_eq G hGs lam ρ σ
  have : ∃ t, lam t * ((G *ᵥ σ t) ⬝ᵥ ρ t) < 0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonneg (fun t (_ : t ∈ univ) => hcon t)
    linarith
  obtain ⟨t, ht⟩ := this
  have hneg : (G *ᵥ σ t) ⬝ᵥ ρ t < 0 := by
    by_contra h
    push Not at h
    exact absurd ht (not_lt.2 (mul_nonneg (hlam t) h))
  obtain ⟨k, hk0, hk, y, hy, hyY, hρ, hσ⟩ := htrip t
  exact isRupert_of_conv_pair_closure hk E hE y hy Y hyY hρ hσ hneg

end

end Minimality.CornerEQ
