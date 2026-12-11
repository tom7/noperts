module

public import Minimality.TailRowsE
public import Minimality.RimCellStar

@[expose] public section

/-!
# View-Certificate SOS and Two-View Flip (`ViewSOS.lean`, HT164)

Formalizes Sections 3 and 4 of `fable213_REPORT213.md`:
1. `isRupert_of_views_sos`: general multi-view SOS certificate over `PPRow` rows.
2. `isRupert_of_flip`: rank-1 two-view flip (`w = -α • ρ₁ + β • ρ₂` with `α, β > 0`,
   `w ≠ 0`, `w` in the cone of `PPRow`s at `ρ₁`, `-w` in the cone of `PPRow`s at `ρ₂`).
3. `tail_lam_neg_flip`: the tail `Lam < 0` two-view flip instance on `w = Y 3 - Y 0`
   with `(Y 6 - Y 0) + (Y 3 - Y 6) = w` at `ρ₁` and `(Y 0 - Y 6) + (Y 6 - Y 3) = -w` at `ρ₂`.
-/

namespace Minimality.ViewSOS

open Finset Matrix
open scoped RealInnerProductSpace
open Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

private def trG (G M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ p : Fin 3, ∑ q : Fin 3, G p q * M p q

private lemma trG_add (G M N : Matrix (Fin 3) (Fin 3) ℝ) :
    trG G (M + N) = trG G M + trG G N := by
  simp only [trG, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma trG_smul (G : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    trG G (c • M) = c * trG G M := by
  simp only [trG, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma trG_sum {ι : Type*} (G : Matrix (Fin 3) (Fin 3) ℝ) (s : Finset ι)
    (f : ι → Matrix (Fin 3) (Fin 3) ℝ) :
    trG G (∑ i ∈ s, f i) = ∑ i ∈ s, trG G (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [trG]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, trG_add, ih]

private lemma trG_vecMulVec (G : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    trG G (Matrix.vecMulVec u v) = (G *ᵥ v) ⬝ᵥ u := by
  simp only [trG, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- **Multi-view SOS certificate** (`fable213_REPORT213.md`, §4):
if `∑ i ∈ s, lam i • (vecMulVec (ρ i) (a i) + vecMulVec (a i) (ρ i)) = -(2 : ℝ) • ∑ j ∈ t, vecMulVec (w j) (w j)`
with `PPRow Y (ρ i) (a i)`, `0 ≤ lam i`, and some `w j ≠ 0` (`j ∈ t`),
then `Y.image (emb E)` is Rupert for every `E` with `0 < E.det`. -/
theorem isRupert_of_views_sos {ι κ : Type*} (s : Finset ι) (ρ a : ι → Fin 3 → ℝ)
    (lam : ι → ℝ) (t : Finset κ) (w : κ → Fin 3 → ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) (Y : Finset (Fin 3 → ℝ))
    (hrow : ∀ i ∈ s, PPRow Y (ρ i) (a i))
    (hlam : ∀ i ∈ s, 0 ≤ lam i)
    (hsos : ∑ i ∈ s, lam i • (Matrix.vecMulVec (ρ i) (a i) + Matrix.vecMulVec (a i) (ρ i)) =
      -(2 : ℝ) • ∑ j ∈ t, Matrix.vecMulVec (w j) (w j))
    (hw : ∃ j ∈ t, w j ≠ 0) : IsRupert (Y.image (emb E)) := by
  by_contra hnot
  let G : Matrix (Fin 3) (Fin 3) ℝ := Eᵀ * E
  have hG : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hlhs_nonneg : 0 ≤ trG G (∑ i ∈ s, lam i •
      (Matrix.vecMulVec (ρ i) (a i) + Matrix.vecMulVec (a i) (ρ i))) := by
    rw [trG_sum]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [trG_smul, trG_add, trG_vecMulVec, trG_vecMulVec, pairing_symm G hG (ρ i) (a i)]
    have hpair : 0 ≤ (G *ᵥ a i) ⬝ᵥ ρ i := by
      by_contra hlt
      push Not at hlt
      exact hnot (isRupert_of_PPRow E hE Y (hrow i hi) hlt)
    exact mul_nonneg (hlam i hi) (by linarith)
  have hrhs_neg : trG G (-(2 : ℝ) • ∑ j ∈ t, Matrix.vecMulVec (w j) (w j)) < 0 := by
    rw [trG_smul, trG_sum]
    have hsum_pos : 0 < ∑ j ∈ t, trG G (Matrix.vecMulVec (w j) (w j)) := by
      obtain ⟨j₀, hj₀, hw₀⟩ := hw
      refine Finset.sum_pos' ?_ ⟨j₀, hj₀, ?_⟩
      · intro j _
        rw [trG_vecMulVec]
        by_cases hj : w j = 0
        · simp [hj]
        · exact (pairing_pos E hE hj).le
      · rw [trG_vecMulVec]
        exact pairing_pos E hE hw₀
    linarith
  rw [hsos] at hlhs_nonneg
  linarith

/-- **Rank-1 two-view flip** (`fable213_REPORT213.md`, §3–4):
if `w = -(α • ρ₁) + β • ρ₂` with `0 < α`, `0 < β`, `w ≠ 0`,
`w` is a nonnegative combination of `PPRow` vectors at `ρ₁`, and
`-w` is a nonnegative combination of `PPRow` vectors at `ρ₂`,
then `Y.image (emb E)` is Rupert for every `E` with `0 < E.det`. -/
theorem isRupert_of_flip {ι₁ ι₂ : Type*}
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
    IsRupert (Y.image (emb E)) := by
  by_contra hnot
  let G : Matrix (Fin 3) (Fin 3) ℝ := Eᵀ * E
  have hG : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hpair₁ : 0 ≤ (G *ᵥ w) ⬝ᵥ ρ₁ := by
    rw [ha_sum, row_sum]
    refine Finset.sum_nonneg fun i hi => mul_nonneg (hlam i hi) ?_
    by_contra hlt
    push Not at hlt
    exact hnot (isRupert_of_PPRow E hE Y (hrow₁ i hi) hlt)
  have hpair₂ : (G *ᵥ w) ⬝ᵥ ρ₂ ≤ 0 := by
    have hneg : 0 ≤ (G *ᵥ (-w)) ⬝ᵥ ρ₂ := by
      rw [hb_sum, row_sum]
      refine Finset.sum_nonneg fun j hj => mul_nonneg (hmu j hj) ?_
      by_contra hlt
      push Not at hlt
      exact hnot (isRupert_of_PPRow E hE Y (hrow₂ j hj) hlt)
    rw [Matrix.mulVec_neg, neg_dotProduct] at hneg
    linarith
  have hww_le : (G *ᵥ w) ⬝ᵥ w ≤ 0 := by
    conv_lhs => rhs; rw [hw_comb]
    rw [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hww_pos := pairing_pos E hE hw
  linarith

/-- **Tail `Lam < 0` two-view flip instance** (`fable213_REPORT213.md`, §3):
with `w = Y 3 - Y 0 = -(α • ρ₁) + β • ρ₂` (`α, β > 0`), `PPRow`s at `ρ₁` for
`Y 6 - Y 0` and `Y 3 - Y 6`, and `PPRow`s at `ρ₂` for `Y 0 - Y 6` and `Y 6 - Y 3`,
concludes `IsRupert ((Finset.univ.image Y).image (emb E))`. -/
theorem tail_lam_neg_flip {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    {ρ₁ ρ₂ : Fin 3 → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hw_comb : Y 3 - Y 0 = -(α • ρ₁) + β • ρ₂)
    (h1a : PPRow (Finset.univ.image Y) ρ₁ (Y 6 - Y 0))
    (h1b : PPRow (Finset.univ.image Y) ρ₁ (Y 3 - Y 6))
    (h2a : PPRow (Finset.univ.image Y) ρ₂ (Y 0 - Y 6))
    (h2b : PPRow (Finset.univ.image Y) ρ₂ (Y 6 - Y 3)) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  have hw_ne : Y 3 - Y 0 ≠ 0 := sub_ne_zero.mpr (ne_all H 3 0 (by decide))
  refine isRupert_of_flip (Finset.univ : Finset (Fin 2)) ![Y 6 - Y 0, Y 3 - Y 6] ![1, 1]
    (Finset.univ : Finset (Fin 2)) ![Y 0 - Y 6, Y 6 - Y 3] ![1, 1]
    E hE (Finset.univ.image Y) hα hβ hw_ne hw_comb
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _; fin_cases i <;> assumption
  · intro i _; fin_cases i <;> exact zero_le_one
  · simp [Fin.sum_univ_two]
  · intro j _; fin_cases j <;> assumption
  · intro j _; fin_cases j <;> exact zero_le_one
  · simp [Fin.sum_univ_two]

end Minimality.ViewSOS
