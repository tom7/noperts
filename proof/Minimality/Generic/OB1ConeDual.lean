module

public import Minimality.Type24CoverCell
public import Minimality.Stieltjes

@[expose] public section

/-!
# The OB1 cone of `3 x 3` metrics and its dual

OB1 metrics: symmetric PSD `G` with `G a b ≤ 0` for `a ≠ b`.  Dual cone: `ClosedOK R`
(`R a a ≥ 0`, `(R a b + R b a)/2 ≤ sqrt (R a a * R b b)`).
* `pairG_nonneg_of_closedOK` : `ClosedOK R` gives `0 ≤ ⟨G, R⟩` on the OB1 cone (direct proof,
  `⟨G,R⟩ ≥ s^T G s` with `s a = sqrt (R a a)`).
* `closedOK_of_sqfree` : square-free form.
* `closedOK_of_pairG_nonneg` : converse, tested on the needle metrics `g gᵀ`, `g = p e_a - q e_b`.
* `ob1_needle_decomp` : every PD OB1 metric is a positive combination of the three diagonal
  rank-ones and three needle arcs (Stieltjes decomposition, function form).
-/

namespace Minimality.CoverOB1

open Finset Matrix Minimality.CoverCell

/-- square-free form of `ClosedOK` -/
theorem closedOK_of_sqfree (R : Fin 3 → Fin 3 → ℝ) (h1 : ∀ a, 0 ≤ R a a)
    (h3 : ∀ a b, a ≠ b → (R a b + R b a) / 2 ≤ 0 ∨ ((R a b + R b a) / 2) ^ 2 ≤ R a a * R b b) :
    ClosedOK R := by
  refine ⟨h1, fun a b hab => ?_⟩
  rcases h3 a b hab with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le h

/-- **Dual cone.**  `ClosedOK R` (square-free consequence below) makes `⟨G, R⟩ ≥ 0` on every
symmetric PSD `G` with nonpositive off-diagonals. -/
theorem pairG_nonneg_of_closedOK (G R : Fin 3 → Fin 3 → ℝ) (hsymm : ∀ a b, G a b = G b a)
    (hquad : ∀ r : Fin 3 → ℝ, 0 ≤ ∑ a, ∑ b, r a * G a b * r b)
    (hGo : ∀ a b, a ≠ b → G a b ≤ 0) (hR : ClosedOK R) : 0 ≤ pairG G R := by
  obtain ⟨hd, ho⟩ := hR
  set s : Fin 3 → ℝ := fun a => Real.sqrt (R a a) with hs
  have hss : ∀ a, s a * s a = R a a := fun a => Real.mul_self_sqrt (hd a)
  have hs0 : ∀ a, 0 ≤ s a := fun a => Real.sqrt_nonneg _
  have hpair : ∀ a b, a ≠ b → (R a b + R b a) / 2 ≤ s a * s b := fun a b hab => by
    have := ho a b hab
    rw [Real.sqrt_mul (hd a)] at this
    exact this
  have hq := hquad s
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  have g01 := hGo 0 1 (by decide)
  have g02 := hGo 0 2 (by decide)
  have g12 := hGo 1 2 (by decide)
  have e1 := hsymm 1 0
  have e2 := hsymm 2 0
  have e3 := hsymm 2 1
  have k0 := hss 0
  have k1 := hss 1
  have k2 := hss 2
  simp only [pairG, Fin.sum_univ_three] at hq ⊢
  rw [e1, e2, e3] at hq ⊢
  have m01 := mul_le_mul_of_nonpos_left h01 g01
  have m02 := mul_le_mul_of_nonpos_left h02 g02
  have m12 := mul_le_mul_of_nonpos_left h12 g12
  rw [← k0, ← k1, ← k2]
  nlinarith [m01, m02, m12, hq]

/-- the needle metric `g gᵀ`, `g = p e_a - q e_b` -/
def needle (a b : Fin 3) (p q : ℝ) (i j : Fin 3) : ℝ :=
  (if i = a then p else if i = b then -q else 0) * (if j = a then p else if j = b then -q else 0)

theorem needle_pairG (a b : Fin 3) (hab : a ≠ b) (p q : ℝ) (R : Fin 3 → Fin 3 → ℝ) :
    pairG (needle a b p q) R = p ^ 2 * R a a - p * q * (R a b + R b a) + q ^ 2 * R b b := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | (simp [pairG, needle, Fin.sum_univ_three]; ring)

theorem needle_symm (a b : Fin 3) (p q : ℝ) (i j : Fin 3) : needle a b p q i j = needle a b p q j i := by
  simp only [needle]; ring

theorem needle_nonpos (a b : Fin 3) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (i j : Fin 3)
    (hij : i ≠ j) : needle a b p q i j ≤ 0 := by
  unfold needle
  split_ifs <;> first | (exfalso; apply hij; simp_all; done) | nlinarith [mul_nonneg hp hq]

theorem needle_quad (a b : Fin 3) (p q : ℝ) (r : Fin 3 → ℝ) :
    ∑ i, ∑ j, r i * needle a b p q i j * r j =
      (∑ i, r i * (if i = a then p else if i = b then -q else 0)) ^ 2 := by
  simp only [needle, Fin.sum_univ_three]; ring

/-- **Converse.**  If `⟨G, R⟩ ≥ 0` on all needle metrics then `R` is in the dual cone
(square-free form). -/
theorem closedOK_of_pairG_nonneg (R : Fin 3 → Fin 3 → ℝ)
    (h : ∀ a b p q, a ≠ b → 0 ≤ p → 0 ≤ q → 0 ≤ pairG (needle a b p q) R) : ClosedOK R := by
  have hq : ∀ a b, a ≠ b → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      0 ≤ p ^ 2 * R a a - p * q * (R a b + R b a) + q ^ 2 * R b b := fun a b hab p q hp hq => by
    have := h a b p q hab hp hq
    rwa [needle_pairG a b hab] at this
  have hd : ∀ a, 0 ≤ R a a := fun a => by
    obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
      fin_cases a
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have := hq a b hb.symm 1 0 (by norm_num) le_rfl
    simpa using this
  refine closedOK_of_sqfree R hd fun a b hab => ?_
  set S := (R a b + R b a) / 2 with hS
  have hq' : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ p ^ 2 * R a a - 2 * p * q * S + q ^ 2 * R b b :=
    fun p q hp hq0 => by have := hq a b hab p q hp hq0; rw [hS]; linarith
  by_cases hS0 : S ≤ 0
  · exact Or.inl hS0
  right
  push Not at hS0
  have da := hd a
  have db := hd b
  rcases da.lt_or_eq with ha | ha
  · have := hq' S (R a a) hS0.le da
    have h2 : 0 ≤ R a a * (R a a * R b b - S ^ 2) := by nlinarith
    have := nonneg_of_mul_nonneg_right h2 ha
    linarith
  rcases db.lt_or_eq with hb | hb
  · have := hq' (R b b) S db hS0.le
    have h2 : 0 ≤ R b b * (R a a * R b b - S ^ 2) := by nlinarith
    have := nonneg_of_mul_nonneg_right h2 hb
    linarith
  · have := hq' 1 1 (by norm_num) (by norm_num)
    rw [← ha, ← hb] at this
    nlinarith

/-- **Needle decomposition (function form).**  A PD symmetric `G` with nonpositive off-diagonals
has, with `ξ > 0`, `μ > 0`, `lam ≥ 0`:
`G a b = [a = b] μ a + ∑_{i<j} lam i j * (ξ i e_i - ξ j e_j)_a (ξ i e_i - ξ j e_j)_b`. -/
theorem ob1_needle_decomp (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef)
    (hoff : ∀ i j : Fin 3, i ≠ j → G i j ≤ 0) :
    ∃ (μ ξ : Fin 3 → ℝ) (l01 l02 l12 : ℝ), (∀ k, 0 < μ k) ∧ (∀ k, 0 < ξ k) ∧ 0 ≤ l01 ∧ 0 ≤ l02 ∧
      0 ≤ l12 ∧ ∀ a b, G a b = (if a = b then μ a else 0) + l01 * needle 0 1 (ξ 0) (ξ 1) a b +
        l02 * needle 0 2 (ξ 0) (ξ 2) a b + l12 * needle 1 2 (ξ 1) (ξ 2) a b := by
  obtain ⟨-, hd, hμ, hlam, hE⟩ := Minimality.Stieltjes.stieltjes_decomp_fin3 G hG hoff
  generalize G⁻¹ *ᵥ (fun _ => (1 : ℝ)) = d at hd hμ hlam hE
  simp only at hμ hlam hE
  have h0 := (hd 0).ne'
  have h1 := (hd 1).ne'
  have h2 := (hd 2).ne'
  refine ⟨_, fun k => 1 / d k, _, _, _, hμ, fun k => by have := hd k; positivity,
    hlam 0 1 (by decide), hlam 0 2 (by decide), hlam 1 2 (by decide), ?_⟩
  intro a b
  have := congrFun (congrFun hE a) b
  rw [this]
  simp only [Matrix.add_apply, Matrix.sum_apply, Finset.sum_filter, Fin.sum_univ_three,
    vecMulVec_apply, Matrix.smul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [needle, Pi.single_apply, Matrix.vecMulVec_apply] <;> field_simp <;> ring
