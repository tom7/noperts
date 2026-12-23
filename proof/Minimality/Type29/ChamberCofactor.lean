module

public import Minimality.Type29.ChamberSector

@[expose] public section

/-! A shape-level three-row certificate for the two-view chamber. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

def chamberCornerVector (x : Fin 7 → ℝ³) (a : Fin 3 → ℝ) : ℝ³ :=
  a 0 • (x 3 - x 6) + a 1 • (x 4 - x 6) + a 2 • (x 5 - x 6)

private noncomputable def cornerGram (x : Fin 7 → ℝ³) : Fin 6 → ℝ :=
  ![⟪x 3 - x 6, x 3 - x 6⟫, ⟪x 4 - x 6, x 4 - x 6⟫, ⟪x 5 - x 6, x 5 - x 6⟫,
    ⟪x 3 - x 6, x 4 - x 6⟫, ⟪x 3 - x 6, x 5 - x 6⟫, ⟪x 4 - x 6, x 5 - x 6⟫]

/-- Coefficients of an inner product in the order 33, 44, 55, 34, 35, 45. -/
def chamberGramRow (a b : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![a 0 * b 0, a 1 * b 1, a 2 * b 2,
    a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 2 * b 0, a 1 * b 2 + a 2 * b 1]

private theorem chamberGramRow_eval (a b : Fin 3 → ℝ) :
    ⟪chamberCornerVector x a, chamberCornerVector x b⟫ = ∑ j, chamberGramRow a b j * cornerGram x j := by
  simp only [chamberCornerVector, chamberGramRow, cornerGram, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm (x 4 - x 6) (x 3 - x 6), ← real_inner_comm (x 5 - x 6) (x 3 - x 6),
    ← real_inner_comm (x 5 - x 6) (x 4 - x 6)]
  ring

/-- Cofactor weights that cancel the 34 and 45 columns. -/
def chamberCofactors (r : Fin 3 → Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![r 1 3 * r 2 5 - r 2 3 * r 1 5, r 2 3 * r 0 5 - r 0 3 * r 2 5,
    r 0 3 * r 1 5 - r 1 3 * r 0 5]

def chamberCombined (r : Fin 3 → Fin 6 → ℝ) (ε : ℝ) (j : Fin 6) : ℝ :=
  ∑ i, (ε * chamberCofactors r i) * r i j

private theorem combined_cancel (r : Fin 3 → Fin 6 → ℝ) (ε : ℝ) :
    chamberCombined r ε 3 = 0 ∧ chamberCombined r ε 5 = 0 := by
  simp only [chamberCombined, chamberCofactors, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  constructor <;>
    rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
      show (0 : Fin 1).succ.succ = (2 : Fin 3) from rfl] <;> ring

/-- One orientation of the cofactor weights gives a negative combination
on the entire weak obtuse Gram cone. -/
def ChamberCofactorSigns (r : Fin 3 → Fin 6 → ℝ) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ i, 0 ≤ ε * chamberCofactors r i) ∧
    (∀ j ∈ ({0, 1, 2} : Finset (Fin 6)), chamberCombined r ε j ≤ 0) ∧
    (∃ j ∈ ({0, 1, 2} : Finset (Fin 6)), chamberCombined r ε j < 0) ∧ 0 ≤ chamberCombined r ε 4

private theorem not_all_gramRows (N : NF29 x) (hOB : OB6 x) (r : Fin 3 → Fin 6 → ℝ)
    (h : ChamberCofactorSigns r) (hr : ∀ i, 0 ≤ ∑ j, r i j * cornerGram x j) : False := by
  obtain ⟨ε, _, hw, hdiag, ⟨k, hk, hstrict⟩, h35⟩ := h
  have hid : (∑ i, (ε * chamberCofactors r i) * (∑ j, r i j * cornerGram x j)) =
      ∑ j, chamberCombined r ε j * cornerGram x j := by
    simp only [chamberCombined, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hnonneg : 0 ≤ ∑ j, chamberCombined r ε j * cornerGram x j := by
    rw [← hid]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hr i)
  have hpositive (j : Fin 6) (hj : j ∈ ({0, 1, 2} : Finset (Fin 6))) :
      0 < cornerGram x j := by
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    all_goals
      exact real_inner_self_pos.mpr (sub_ne_zero.mpr (fun he => absurd (N.inj he) (by decide)))
  obtain ⟨hz3,hz5⟩ := combined_cancel r ε
  have hneg : (∑ j, chamberCombined r ε j * cornerGram x j) < 0 := by
    apply Finset.sum_neg'
    · intro j _
      fin_cases j
      · exact mul_nonpos_of_nonpos_of_nonneg (hdiag 0 (by decide)) (hpositive 0 (by decide)).le
      · exact mul_nonpos_of_nonpos_of_nonneg (hdiag 1 (by decide)) (hpositive 1 (by decide)).le
      · exact mul_nonpos_of_nonpos_of_nonneg (hdiag 2 (by decide)) (hpositive 2 (by decide)).le
      · change chamberCombined r ε 3 * cornerGram x 3 ≤ 0
        rw [hz3, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos h35 hOB.2.1
      · change chamberCombined r ε 5 * cornerGram x 5 ≤ 0
        rw [hz5, zero_mul]
    · exact ⟨k, mem_univ _, mul_neg_of_neg_of_pos hstrict (hpositive k hk)⟩
  exact (not_lt_of_ge hnonneg) hneg

/-- Shape-level certificate for the rows 1−0 and 2−0 at the first view,
and 2−3 at the Q view. -/
def ChamberCofactorCover (N : NF29 x) : Prop :=
  ∃ a b u v d : Fin 3 → ℝ,
    x 1 - x 0 = chamberCornerVector x a ∧ x 2 - x 0 = chamberCornerVector x b ∧
    N.u015_023 x = chamberCornerVector x u ∧ chamberQView N = chamberCornerVector x v ∧
    x 2 - x 3 = chamberCornerVector x d ∧
    ChamberCofactorSigns ![chamberGramRow a u, chamberGramRow b u, chamberGramRow v d]

theorem lexAny_of_chamberCofactorCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQCell N) (h : ChamberCofactorCover N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨a,b,u,v,d,ha,hb,hu,hv,hd,hs⟩ := h
  by_contra hn
  have h1 : 0 ≤ ⟪x 1 - x 0, N.u015_023 x⟫ := by
    rw [inner_sub_left, sub_nonneg]
    exact (cone015023_of_not_lexAny N hc hf hn).1
  have h2 : 0 ≤ ⟪x 2 - x 0, N.u015_023 x⟫ := by
    rw [inner_sub_left, sub_nonneg]
    exact (cone015023_of_not_lexAny N hc hf hn).2.1
  have h3 := chamberQ_row_of_not_lexAny N hq hn
  rw [ha, hu, chamberGramRow_eval] at h1
  rw [hb, hu, chamberGramRow_eval] at h2
  rw [hv, hd, chamberGramRow_eval] at h3
  apply not_all_gramRows N hOB _ hs
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- In addition to the sector cut, exclude the shape-level cofactor cover. -/
def Hole29R15 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R14 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberQCell N → ¬ ChamberCofactorCover N)

theorem type29_rupert_or_holeR15 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R15 x N :=
  (type29_rupert_or_holeR14 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf hq hw =>
    (hole29_of_hole29R7 h.1.1.1.1).2.2.2.2.2.1 (lexAny_of_chamberCofactorCover N hOB hc hf hq hw)⟩)

end Minimality.H29
