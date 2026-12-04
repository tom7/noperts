module

public import Minimality.Type24KenobiEdgeView

/-!
# Type24KenobiEdgeView2

Edge split views for kenobi, second batch: views 2:501:+++ (cycle 0 1 6 3 5, split edge 0-1, antipode x3), 3:642:+-- (cycle 0 1 2 3 4, split edge 3-4, antipode x2), 0:541:++- (cycle 0 4 6 2 5, split edge 6-2, antipode x5); facets containing the view edge discharged by incidence.  Rows: nopert229 notes/OB1-EVS-ROWS.md.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# KenobiEdgeView2: three more edge split-view letter instances (scratch)

Pattern of `Minimality.T24.A8.splitAny_ev0_461`.  Notes: nopert229/notes/OB1-EVS-ROWS.md.
* `splitAny_ev2_501` : view 2:501:+++, cycle `cyc501` = 0 1 6 3 5, split edge a = 0 (edge 0-1), antipode cc = 3.
  Facets 025 (t=2), 235 (t=6) contain x2, x5: first lex coordinate 0 discharged by incidence; hypotheses
  `hfac2` give the remaining lex condition (second coordinate, else third).
* `splitAny_ev3_642` : view 3:642:+--, cycle `cyc642` = 0 1 2 3 4, split edge a = 3 (edge 3-4), antipode cc = 2.
  Facets 236 (t=7), 346 (t=8) contain x3, x6.
* `splitAny_ev0_541` : view 0:541:++-, cycle `cyc541` = 0 4 6 2 5, split edge a = 2 (edge 6-2), antipode cc = 4 (x5).
  Facets 025 (t=2), 0345 (t=3) contain x0, x5.  Level-1 rise rows vanish identically (not an issue: hypotheses are
  stated through LexPos3 of the generic wrapper).
Not discharged: the facet rows of the other facets (they depend on `pat`), the hrows; signs +-1 are written out
(`-I` for s = -1).  pat and sigma are parameters.
-/

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.A8

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym

theorem inner_zero_of_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (p q : Fin 7)
    (hp : p ∈ s0x_S24 t) (hq : q ∈ s0x_S24 t) : ⟪F.N t, x p - x q⟫ = 0 := by
  rw [F.inner_sub, F.zero t p hp, F.zero t q hq]; simp

theorem ite_zero_of_inner {P : Prop} [Decidable P] {I : ℝ} (h : I = 0) :
    (if P then I else -I) = 0 := by split_ifs <;> simp [h]

/-! ## 2:501:+++ -/

def cyc501 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

theorem splitAny_ev2_501 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 cyc501 pat)
    (hfac : ∀ t : Fin 9, t ≠ 2 → t ≠ 6 →
      LexPos3 (if pat t then ⟪F.N t, x 5 - x 2⟫ else -⟪F.N t, x 5 - x 2⟫)
              (if pat t then ⟪F.N t, x 0 - x 2⟫ else -⟪F.N t, x 0 - x 2⟫)
              (if pat t then ⟪F.N t, x 1 - x 2⟫ else -⟪F.N t, x 1 - x 2⟫))
    (hfac2 : ∀ t : Fin 9, (t = 2 ∨ t = 6) →
      (0 < (if pat t then ⟪F.N t, x 0 - x 2⟫ else -⟪F.N t, x 0 - x 2⟫)) ∨
      ((if pat t then ⟪F.N t, x 0 - x 2⟫ else -⟪F.N t, x 0 - x 2⟫) = 0 ∧
        0 < (if pat t then ⟪F.N t, x 1 - x 2⟫ else -⟪F.N t, x 1 - x 2⟫)))
    (σ : ℝ)
    (hrows : ∀ i : ZMod 5, i ≠ 0 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 3 →
      ∃ s : ℝ,
        LexPos3 (s * ⟪x (cyc501 j) - x 3, x 5 - x 2⟫)
                (s * ⟪x (cyc501 j) - x 3, x 0 - x 2⟫)
                (s * ⟪x (cyc501 j) - x 3, x 1 - x 2⟫) ∧
        LexPos3 (σ * s * det3 (x (cyc501 (i + 1)) - x (cyc501 i)) (x 1 - x 0) (x 5 - x 2))
                (σ * s * det3 (x (cyc501 (i + 1)) - x (cyc501 i)) (x 1 - x 0) (x 0 - x 2))
                (σ * s * det3 (x (cyc501 (i + 1)) - x (cyc501 i)) (x 1 - x 0) (x 1 - x 2))) :
    Gen.SplitAny F := by
  have h0 : ∀ t : Fin 9, (t = 2 ∨ t = 6) →
      (if pat t then ⟪F.N t, x 5 - x 2⟫ else -⟪F.N t, x 5 - x 2⟫) = 0 := by
    intro t ht
    refine ite_zero_of_inner (inner_zero_of_mem F t 5 2 ?_ ?_) <;>
      rcases ht with rfl | rfl <;> decide
  refine splitAny_of_edgeView F 2 5 0 1 1 1 1 (by norm_num) cyc501 ?_ pat hcyc ?_
    0 3 (by decide) (by decide) σ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro t
    simp only [one_mul]
    by_cases ht : t = 2 ∨ t = 6
    · rw [h0 t ht]; exact lexPos3_of_zero_first (hfac2 t ht)
    · push Not at ht; exact hfac t ht.1 ht.2
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    exact ⟨s, by simp only [one_mul]; exact h1, by simp only [one_mul]; exact h2⟩

/-! ## 3:642:+-- -/

def cyc642 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem splitAny_ev3_642 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 cyc642 pat)
    (hfac : ∀ t : Fin 9, t ≠ 7 → t ≠ 8 →
      LexPos3 (if pat t then ⟪F.N t, x 6 - x 3⟫ else -⟪F.N t, x 6 - x 3⟫)
              (if pat t then -⟪F.N t, x 4 - x 3⟫ else ⟪F.N t, x 4 - x 3⟫)
              (if pat t then -⟪F.N t, x 2 - x 3⟫ else ⟪F.N t, x 2 - x 3⟫))
    (hfac2 : ∀ t : Fin 9, (t = 7 ∨ t = 8) →
      (0 < (if pat t then -⟪F.N t, x 4 - x 3⟫ else ⟪F.N t, x 4 - x 3⟫)) ∨
      ((if pat t then -⟪F.N t, x 4 - x 3⟫ else ⟪F.N t, x 4 - x 3⟫) = 0 ∧
        0 < (if pat t then -⟪F.N t, x 2 - x 3⟫ else ⟪F.N t, x 2 - x 3⟫)))
    (σ : ℝ)
    (hrows : ∀ i : ZMod 5, i ≠ 3 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 2 →
      ∃ s : ℝ,
        LexPos3 (s * ⟪x (cyc642 j) - x 2, x 6 - x 3⟫)
                (s * -⟪x (cyc642 j) - x 2, x 4 - x 3⟫)
                (s * -⟪x (cyc642 j) - x 2, x 2 - x 3⟫) ∧
        LexPos3 (σ * s * det3 (x (cyc642 (i + 1)) - x (cyc642 i)) (x 4 - x 3) (x 6 - x 3))
                (σ * s * -det3 (x (cyc642 (i + 1)) - x (cyc642 i)) (x 4 - x 3) (x 4 - x 3))
                (σ * s * -det3 (x (cyc642 (i + 1)) - x (cyc642 i)) (x 4 - x 3) (x 2 - x 3))) :
    Gen.SplitAny F := by
  have h0 : ∀ t : Fin 9, (t = 7 ∨ t = 8) →
      (if pat t then ⟪F.N t, x 6 - x 3⟫ else -⟪F.N t, x 6 - x 3⟫) = 0 := by
    intro t ht
    refine ite_zero_of_inner (inner_zero_of_mem F t 6 3 ?_ ?_) <;>
      rcases ht with rfl | rfl <;> decide
  refine splitAny_of_edgeView F 3 6 4 2 1 (-1) (-1) (by norm_num) cyc642 ?_ pat hcyc ?_
    3 2 (by decide) (by decide) σ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro t
    simp only [one_mul, neg_one_mul, neg_neg]
    by_cases ht : t = 7 ∨ t = 8
    · rw [h0 t ht]; exact lexPos3_of_zero_first (hfac2 t ht)
    · push Not at ht; exact hfac t ht.1 ht.2
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    refine ⟨s, ?_, ?_⟩
    · simp only [one_mul, neg_one_mul, mul_neg] at h1 ⊢; exact h1
    · simp only [one_mul, neg_one_mul, mul_neg] at h2 ⊢; exact h2

/-! ## 0:541:++- -/

def cyc541 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem splitAny_ev0_541 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 cyc541 pat)
    (hfac : ∀ t : Fin 9, t ≠ 2 → t ≠ 3 →
      LexPos3 (if pat t then ⟪F.N t, x 5 - x 0⟫ else -⟪F.N t, x 5 - x 0⟫)
              (if pat t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)
              (if pat t then -⟪F.N t, x 1 - x 0⟫ else ⟪F.N t, x 1 - x 0⟫))
    (hfac2 : ∀ t : Fin 9, (t = 2 ∨ t = 3) →
      (0 < (if pat t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)) ∨
      ((if pat t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫) = 0 ∧
        0 < (if pat t then -⟪F.N t, x 1 - x 0⟫ else ⟪F.N t, x 1 - x 0⟫)))
    (σ : ℝ)
    (hrows : ∀ i : ZMod 5, i ≠ 2 → ∀ j : ZMod 5, (j = i ∨ j = i + 1) → j ≠ 4 →
      ∃ s : ℝ,
        LexPos3 (s * ⟪x (cyc541 j) - x 5, x 5 - x 0⟫)
                (s * ⟪x (cyc541 j) - x 5, x 4 - x 0⟫)
                (s * -⟪x (cyc541 j) - x 5, x 1 - x 0⟫) ∧
        LexPos3 (σ * s * det3 (x (cyc541 (i + 1)) - x (cyc541 i)) (x 2 - x 6) (x 5 - x 0))
                (σ * s * det3 (x (cyc541 (i + 1)) - x (cyc541 i)) (x 2 - x 6) (x 4 - x 0))
                (σ * s * -det3 (x (cyc541 (i + 1)) - x (cyc541 i)) (x 2 - x 6) (x 1 - x 0))) :
    Gen.SplitAny F := by
  have h0 : ∀ t : Fin 9, (t = 2 ∨ t = 3) →
      (if pat t then ⟪F.N t, x 5 - x 0⟫ else -⟪F.N t, x 5 - x 0⟫) = 0 := by
    intro t ht
    refine ite_zero_of_inner (inner_zero_of_mem F t 5 0 ?_ ?_) <;>
      rcases ht with rfl | rfl <;> decide
  refine splitAny_of_edgeView F 0 5 4 1 1 1 (-1) (by norm_num) cyc541 ?_ pat hcyc ?_
    2 4 (by decide) (by decide) σ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro t
    simp only [one_mul, neg_one_mul, neg_neg]
    by_cases ht : t = 2 ∨ t = 3
    · rw [h0 t ht]; exact lexPos3_of_zero_first (hfac2 t ht)
    · push Not at ht; exact hfac t ht.1 ht.2
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    refine ⟨s, ?_, ?_⟩
    · simp only [one_mul, neg_one_mul, mul_neg] at h1 ⊢; exact h1
    · simp only [one_mul, neg_one_mul, mul_neg] at h2 ⊢; exact h2

#print axioms splitAny_ev2_501
#print axioms splitAny_ev3_642
#print axioms splitAny_ev0_541

end Minimality.T24.A8
