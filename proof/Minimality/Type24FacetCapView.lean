module

public import Minimality.Type24TieFighterAxis
public import Minimality.Sym24Transport

/-!
# Type24FacetCapView

Type-24 `LexAny` / `SplitAny` leaves at lex views whose base is a FACET-INTERSECTION direction (two
non-adjacent facets, here `012 ∩ 0345` and its `π₂₄` mirror `016 ∩ 0345`), not a polytope edge
(Carbon A162 RANK 1, refereed in nopert229 notes/OB1-A162-REFEREE.md).

* Generic templates: `lexInst_splitAny` (`splitAny24_of_lex3'` with sign tables at an ARBITRARY lex view
  `(b, d1, d2)`; `edgeInst_splitAny` is the case `b = s1 (x a' - x v)`, ...), `lexAny_four` (4-rim
  `LexAny` from the facet rows and two mixed lex depth comparisons).
* `lexAny_rim0164`: any base `b` weakly up on `012` and `0345`, strictly down on `016`, `046`, strictly
  up on `126`, `346`, with `⟪x 0 - x 1, b⟫ < 0` and `⟪x 4 - x 6, b⟫ < 0` gives `LexAny` on the rim
  `0 1 6 4` (tie-break `x 0 - x 6`).
* V1: `capB x F = -nQ1 (x 0 - x 1) + nQ0 (x 2 - x 1)` (`nQi = ⟪N_0345, frame vector i⟫`, frame
  `x 0 - x 1, x 2 - x 1, x 6 - x 1`; Carbon's `b_1 = (-nQ1, nQ0, 0)`), spanning `012 ∩ 0345`.
  `lexAny_V1` (Carbon's theorem: metric rows (a), (c) only) and `splitAny_V1` (label `0164/01/6-`).
* V2: `capB2`, the mirror (`016 ∩ 0345`, rim `0 1 2 5`, label `0125/01/2+`): `lexAny_V2`,
  `splitAny_V2`, derived from V1 by `Sym.sym24`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.A8 Minimality.T24.TieFighter

namespace Minimality.T24.FacetCap

/-! ### Generic templates -/

/-- `splitAny24_of_lex3'` with sign tables (`dsg` per depth vertex, `ρ` per rise edge) at an arbitrary
lex view `(b, d1, d2)`.  `edgeInst_splitAny` is the special case of an edge-based view. -/
theorem lexInst_splitAny {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin 7) (hc : Function.Injective c)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 c pat)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ) (dsg ρ : ZMod k → ℤ)
    (hcons : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc → dsg j = ρ i)
    (hdep : ∀ j : ZMod k, j ≠ cc →
      LexPos3 ((dsg j : ℝ) * ⟪x (c j) - x (c cc), b⟫) ((dsg j : ℝ) * ⟪x (c j) - x (c cc), d1⟫)
              ((dsg j : ℝ) * ⟪x (c j) - x (c cc), d2⟫))
    (hrise : ∀ i : ZMod k, i ≠ a →
      LexPos3 ((ρ i : ℝ) * (σ * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) b))
              ((ρ i : ℝ) * (σ * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d1))
              ((ρ i : ℝ) * (σ * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d2))) :
    Gen.SplitAny F := by
  refine splitAny24_of_lex3' F hk c hc pat hcyc b d1 d2 hfac a cc hca hca1 σ ?_
  intro i hi j hj hjc
  refine ⟨(dsg j : ℝ), hdep j hjc, ?_⟩
  have hr := hrise i hi
  have e : ∀ X : ℝ, σ * (dsg j : ℝ) * X = (ρ i : ℝ) * (σ * X) := by
    intro X; rw [hcons i hi j hj hjc]; ring
  simp only [e]
  exact hr

/-! ### Algebra -/

private theorem ip3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Cauchy-Binet in `ℝ³`: `det E * det P = det [⟪p_i, e_j⟫]`. -/
theorem det3_mul_det3_inner (p q r e0 e1 e2 : ℝ³) :
    det3 e0 e1 e2 * det3 p q r =
      ⟪p, e0⟫ * (⟪q, e1⟫ * ⟪r, e2⟫ - ⟪q, e2⟫ * ⟪r, e1⟫)
      - ⟪p, e1⟫ * (⟪q, e0⟫ * ⟪r, e2⟫ - ⟪q, e2⟫ * ⟪r, e0⟫)
      + ⟪p, e2⟫ * (⟪q, e0⟫ * ⟪r, e1⟫ - ⟪q, e1⟫ * ⟪r, e0⟫) := by
  simp only [det3_expand, ip3]; ring

/-- The frame `x 0 - x 1, x 2 - x 1, x 6 - x 1` is a basis (facets `012`, `016`, `126`). -/
theorem frameJ_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
  have h := det3_mul_det3_inner (F.N 0) (F.N 1) (F.N 5) (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  have a00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
  have a01 : ⟪F.N 0, x 2 - x 1⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
  have a02 : ⟪F.N 0, x 6 - x 1⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
  have a10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := tf_N_zero F 1 (by decide) (by decide)
  have a11 : ⟪F.N 1, x 2 - x 1⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
  have a12 : ⟪F.N 1, x 6 - x 1⟫ = 0 := tf_N_zero F 1 (by decide) (by decide)
  have a20 : ⟪F.N 5, x 0 - x 1⟫ < 0 := tf_N_neg F 5 (by decide) (by decide)
  have a21 : ⟪F.N 5, x 2 - x 1⟫ = 0 := tf_N_zero F 5 (by decide) (by decide)
  have a22 : ⟪F.N 5, x 6 - x 1⟫ = 0 := tf_N_zero F 5 (by decide) (by decide)
  rw [a00, a01, a10, a12, a21, a22] at h
  intro hJ
  rw [hJ] at h
  have h1 : 0 < ⟪F.N 0, x 6 - x 1⟫ * ⟪F.N 1, x 2 - x 1⟫ := mul_pos_of_neg_of_neg a02 a11
  nlinarith [mul_neg_of_pos_of_neg h1 a20]

/-! ### The rim `0 1 6 4` at any base on `012 ∩ 0345` (closed cell form) -/

/-! ### V1: base `012 ∩ 0345` -/

/-! ### V2: the `π₂₄` mirror, base `016 ∩ 0345` -/

end Minimality.T24.FacetCap
