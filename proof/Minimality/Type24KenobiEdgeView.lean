module

public import Minimality.M4cType24

/-!
# Type24KenobiEdgeView

Edge split views for kenobi (OB1 of type 24): splitAny_of_edgeView instantiates splitAny24_of_lex3' at the edge lex view (s1 (x a - x v), s2 (x b - x v), s3 (x c - x v)); splitAny_ev0_461 is the main view 0:461:+++ (cycle 1 2 5 3 4 6, split edge 6-1, antipode x5), facets 0345 and 046 discharged by incidence.  Design: nopert229 notes/OB1-CLOSURE-DESIGN.md.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Kenobi edge-view wrapper (Job 3, generic part)

`splitAny_of_edgeView`: `splitAny24_of_lex3'` at the lex view
  (b, d1, d2) = (s1 (x a - x v), s2 (x b - x v), s3 (x c - x v)),
rows stated by inner products / det3 with the signs as explicit factors.
Conclusion `Gen.SplitAny F` (= `SplitAny24 F`).  Hypotheses are exactly those of splitAny24_of_lex3'
(S0xCycOK, injectivity of the cycle, pattern, facet LexPos3 rows, split rows); no extra ones.
Signs are arbitrary reals (no hypothesis needed).
`splitAny_ev0_461`: v=0, (a,b,c)=(4,6,1), +++, cycle 1 2 5 3 4 6 (k=6), split edge 6-1 (index a=5),
antipode 5 (index cc=2).  The cycle pattern `pat` is a parameter (hypothesis `S0xCycOK`), because the
incidence only fixes it up to A=B, F=notA, C=D=E, G=I=notC and facet H free.
Facets D (3) and E (4) contain x0 and x4: their first lex coordinate is 0 and is discharged inside.
-/


open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.A8

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym

theorem det3_smul_third (u v w : ℝ³) (s : ℝ) : det3 u v (s • w) = s * det3 u v w := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

theorem inner_smul_third (u w : ℝ³) (s : ℝ) : ⟪u, s • w⟫ = s * ⟪u, w⟫ := inner_smul_right _ _ _

theorem splitAny_of_edgeView {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (v a' b' c' : Fin 7) (s1 s2 s3 : ℝ)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin 7) (hc : Function.Injective c)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 c pat)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then s1 * ⟪F.N t, x a' - x v⟫ else -(s1 * ⟪F.N t, x a' - x v⟫))
              (if pat t then s2 * ⟪F.N t, x b' - x v⟫ else -(s2 * ⟪F.N t, x b' - x v⟫))
              (if pat t then s3 * ⟪F.N t, x c' - x v⟫ else -(s3 * ⟪F.N t, x c' - x v⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * (s1 * ⟪x (c j) - x (c cc), x a' - x v⟫))
                (s * (s2 * ⟪x (c j) - x (c cc), x b' - x v⟫))
                (s * (s3 * ⟪x (c j) - x (c cc), x c' - x v⟫)) ∧
        LexPos3 (σ * s * (s1 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x a' - x v)))
                (σ * s * (s2 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x b' - x v)))
                (σ * s * (s3 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x c' - x v)))) :
    Gen.SplitAny F := by
  refine splitAny24_of_lex3' F hk c hc pat hcyc
    (s1 • (x a' - x v)) (s2 • (x b' - x v)) (s3 • (x c' - x v)) ?_ a cc hca hca1 σ ?_
  · intro t
    simpa only [inner_smul_third] using hfac t
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    exact ⟨s, by simpa only [inner_smul_third] using h1, by simpa only [det3_smul_third] using h2⟩

/-- Facet row at a facet containing `x v` and `x a'`: the first lex coordinate vanishes. -/
theorem lexPos3_of_zero_first {B C : ℝ} (h : 0 < B ∨ (B = 0 ∧ 0 < C)) : LexPos3 0 B C :=
  Or.inr ⟨rfl, h⟩

/-- Silhouette cycle `1 2 5 3 4 6` of the view `0:461`. -/
def cyc461 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

/-- The instance `0:461:+++`. -/
theorem splitAny_ev0_461 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 cyc461 pat)
    (hfac : ∀ t : Fin 9, t ≠ 3 → t ≠ 4 →
      LexPos3 (if pat t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)
              (if pat t then ⟪F.N t, x 6 - x 0⟫ else -⟪F.N t, x 6 - x 0⟫)
              (if pat t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫))
    (hfac3 : ∀ t : Fin 9, (t = 3 ∨ t = 4) →
      (0 < (if pat t then ⟪F.N t, x 6 - x 0⟫ else -⟪F.N t, x 6 - x 0⟫)) ∨
      ((if pat t then ⟪F.N t, x 6 - x 0⟫ else -⟪F.N t, x 6 - x 0⟫) = 0 ∧
        0 < (if pat t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)))
    (σ : ℝ)
    (hrows : ∀ i : ZMod 6, i ≠ 5 → ∀ j : ZMod 6, (j = i ∨ j = i + 1) → j ≠ 2 →
      ∃ s : ℝ,
        LexPos3 (s * ⟪x (cyc461 j) - x 5, x 4 - x 0⟫)
                (s * ⟪x (cyc461 j) - x 5, x 6 - x 0⟫)
                (s * ⟪x (cyc461 j) - x 5, x 1 - x 0⟫) ∧
        LexPos3 (σ * s * det3 (x (cyc461 (i + 1)) - x (cyc461 i))
                    (x 1 - x 6) (x 4 - x 0))
                (σ * s * det3 (x (cyc461 (i + 1)) - x (cyc461 i))
                    (x 1 - x 6) (x 6 - x 0))
                (σ * s * det3 (x (cyc461 (i + 1)) - x (cyc461 i))
                    (x 1 - x 6) (x 1 - x 0))) :
    Gen.SplitAny F := by
  have h0 : ∀ t : Fin 9, (t = 3 ∨ t = 4) →
      (if pat t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫) = 0 := by
    intro t ht
    have hz : ⟪F.N t, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub]
      have h4 : (4 : Fin 7) ∈ s0x_S24 t := by rcases ht with rfl | rfl <;> decide
      have h0' : (0 : Fin 7) ∈ s0x_S24 t := by rcases ht with rfl | rfl <;> decide
      rw [F.zero t 4 h4, F.zero t 0 h0']; simp
    split_ifs <;> simp [hz]
  refine splitAny_of_edgeView F 0 4 6 1 1 1 1 (by norm_num) cyc461 ?_ pat hcyc ?_
    5 2 (by decide) (by decide) σ ?_
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro t
    simp only [one_mul]
    by_cases ht : t = 3 ∨ t = 4
    · have := h0 t ht
      rw [this]; exact lexPos3_of_zero_first (hfac3 t ht)
    · push Not at ht; exact hfac t ht.1 ht.2
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    exact ⟨s, by simp only [one_mul]; exact h1, by simp only [one_mul]; exact h2⟩

#print axioms splitAny_of_edgeView
#print axioms splitAny_ev0_461
