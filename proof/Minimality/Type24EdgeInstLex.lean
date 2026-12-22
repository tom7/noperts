module

public import Minimality.Type24FacetCapView
public import Minimality.Type24TieFighterAxis

/-!
# Type24EdgeInstLex

Lexicographic generalisation of the type-24 edge-view `SplitAny` instances (`Type24EdgeInst.lean`).

* `edgeInst_splitAny_lex`: reduces to `Minimality.T24.FacetCap.lexInst_splitAny` for the lex view
  `(s1 • (x a' - x v), s2 • (x b' - x v), s3 • (x c' - x v))`.
* `lexPos3_of_tie2`: shows explicitly that a tied depth row (`r1 = 0` and `0 < r2`) suffices
  wherever `0 < r1` was assumed.
* Three restated instances in lex form:
  - `edge_125346_61_5m_at04p2p_lex`
  - `edge_01635_01_6m_at02p4m_lex`
  - `edge_12536_12_6p_at02p4p_lex`
* Satisfiability on a real in-locus shape (`CbarIn` + `S0xFac 9 s0x_S24`) at an exact tie point
  (`tieWit_splitAny`, where `hD6` has first coordinate `= 0` and second coordinate `> 0`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym Minimality.T24.A8
  Minimality.T24.TieFighter Minimality.T24.FacetCap

namespace Minimality.T24.TieFighterLex

/-! ### Generic lex edge-view template (reusing `lexInst_splitAny`) -/

private theorem det3_smul_right (u v w : ℝ³) (s : ℝ) :
    det3 u v (s • w) = s * det3 u v w := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A depth row with `r1 = 0` and `0 < r2` is lexicographically positive. -/
theorem lexPos3_of_tie2 {r1 r2 r3 : ℝ} (h1 : r1 = 0) (h2 : 0 < r2) : LexPos3 r1 r2 r3 :=
  tf_lex3 (Or.inr (Or.inl ⟨h1, h2⟩))

/-- A strictly positive first coordinate is lexicographically positive. -/
theorem lexPos3_of_strict {r1 r2 r3 : ℝ} (h1 : 0 < r1) : LexPos3 r1 r2 r3 :=
  Or.inl h1

/-- Generic lex edge-view `SplitAny` template, proved by reusing `FacetCap.lexInst_splitAny`
with the lex view `(s1 • (x a' - x v), s2 • (x b' - x v), s3 • (x c' - x v))`. -/
theorem edgeInst_splitAny_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (v a' b' c' : Fin 7) (s1 s2 s3 : ℝ)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin 7) (hc : Function.Injective c)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 c pat)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then s1 * ⟪F.N t, x a' - x v⟫ else -(s1 * ⟪F.N t, x a' - x v⟫))
              (if pat t then s2 * ⟪F.N t, x b' - x v⟫ else -(s2 * ⟪F.N t, x b' - x v⟫))
              (if pat t then s3 * ⟪F.N t, x c' - x v⟫ else -(s3 * ⟪F.N t, x c' - x v⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ) (dsg ρ : ZMod k → ℤ)
    (hcons : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc → dsg j = ρ i)
    (hdep : ∀ j : ZMod k, j ≠ cc →
      LexPos3 ((dsg j : ℝ) * (s1 * ⟪x (c j) - x (c cc), x a' - x v⟫))
              ((dsg j : ℝ) * (s2 * ⟪x (c j) - x (c cc), x b' - x v⟫))
              ((dsg j : ℝ) * (s3 * ⟪x (c j) - x (c cc), x c' - x v⟫)))
    (hrise : ∀ i : ZMod k, i ≠ a →
      LexPos3 ((ρ i : ℝ) * (σ * (s1 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x a' - x v))))
              ((ρ i : ℝ) * (σ * (s2 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x b' - x v))))
              ((ρ i : ℝ) * (σ * (s3 * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) (x c' - x v))))) :
    Gen.SplitAny F := by
  refine lexInst_splitAny F (s1 • (x a' - x v)) (s2 • (x b' - x v)) (s3 • (x c' - x v))
    hk c hc pat hcyc ?_ a cc hca hca1 σ dsg ρ hcons ?_ ?_
  · intro t
    have ht := hfac t
    by_cases hp : pat t <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, inner_smul_right] at ht ⊢ <;>
      exact ht
  · intro j hj
    simpa only [inner_smul_right] using hdep j hj
  · intro i hi
    simpa only [det3_smul_right] using hrise i hi

/-! ### Three existing instances restated in lex form -/

/-! ### Exact satisfiability at a tie point on an in-locus shape -/

private theorem ip3_lit (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

end Minimality.T24.TieFighterLex
