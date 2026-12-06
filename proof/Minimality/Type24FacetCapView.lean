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

/-- Generic 4-rim `LexAny`: facet rows on the up / down facets of the rim, and two mixed lex depth
comparisons (one of `{c 0, c 2}` below one of `{c 1, c 3}`, and one of `{c 1, c 3}` below one of
`{c 0, c 2}`). -/
theorem lexAny_four {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    (c : ZMod 4 → Fin n) (hc : Function.Injective c) (U Dn : Finset (Fin m))
    (hcyc : S0xCycUD S c U Dn) (b d1 d2 : ℝ³)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (p q : ZMod 4 × ZMod 4) (hp : p ∈ Minimality.RimCell.diagPairs)
    (hq : q ∈ Minimality.RimCell.diagPairs)
    (hlo : LexPos3 ⟪x (c p.2) - x (c p.1), b⟫ ⟪x (c p.2) - x (c p.1), d1⟫
      ⟪x (c p.2) - x (c p.1), d2⟫)
    (hhi : LexPos3 ⟪x (c q.1) - x (c q.2), b⟫ ⟪x (c q.1) - x (c q.2), d1⟫
      ⟪x (c q.1) - x (c q.2), d2⟫) :
    Gen.LexAny F := by
  refine ⟨4, inferInstance, c, U, Dn, b, d1, d2, le_refl _, hc, hcyc, hU, hD, ?_⟩
  refine robUniLex_four_of_mixed ⟨p, hp, ?_⟩ ⟨q, hq, ?_⟩
  · simpa only [LexLt3, inner_sub_left] using hlo
  · simpa only [LexLt3, inner_sub_left] using hhi

/-! ### Algebra -/

private theorem ip3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Cramer: `det (e0, e1, e2) ⟪N, v⟫` expanded along the frame. -/
theorem det3_mul_inner_cramer (N e0 e1 e2 v : ℝ³) :
    det3 e0 e1 e2 * ⟪N, v⟫ = ⟪N, e0⟫ * det3 v e1 e2 + ⟪N, e1⟫ * det3 e0 v e2 +
      ⟪N, e2⟫ * det3 e0 e1 v := by
  simp only [det3_expand, ip3]; ring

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

/-- Rim `0 1 6 4` of type 24. -/
def cyc0164 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]

/-- **Rim 0164 lemma.**  Any base `b` with `012`, `0345` weakly up, `016`, `046` down, `126`, `346`
up, and the two metric depth rows `⟪x 0 - x 1, b⟫ < 0`, `⟪x 4 - x 6, b⟫ < 0` (Carbon's (a), (c)):
`LexAny` on the rim `0 1 6 4`, lex view `(b, x 0 - x 6, 0)`. -/
theorem lexAny_rim0164 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (b : ℝ³)
    (h0 : 0 ≤ ⟪F.N 0, b⟫) (h3 : 0 ≤ ⟪F.N 3, b⟫)
    (h1 : ⟪F.N 1, b⟫ < 0) (h4 : ⟪F.N 4, b⟫ < 0) (h5 : 0 < ⟪F.N 5, b⟫) (h8 : 0 < ⟪F.N 8, b⟫)
    (ha : ⟪x 0 - x 1, b⟫ < 0) (hc : ⟪x 4 - x 6, b⟫ < 0) :
    Gen.LexAny F := by
  have hinj : Function.Injective cyc0164 := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycUD s0x_S24 cyc0164 {0, 3, 5, 8} {1, 4} := by decide
  have g0 : 0 < ⟪F.N 0, x 0 - x 6⟫ := tf_N_pos F 0 (by decide) (by decide)
  have g3 : 0 < ⟪F.N 3, x 0 - x 6⟫ := tf_N_pos F 3 (by decide) (by decide)
  refine lexAny_four F cyc0164 hinj {0, 3, 5, 8} {1, 4} hcyc b (x 0 - x 6) 0 ?_ ?_
    (0, 1) (2, 3) (by decide) (by decide) ?_ ?_
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rcases h0.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, Or.inl g0⟩
    · rcases h3.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, Or.inl g3⟩
    · exact Or.inl h5
    · exact Or.inl h8
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
  · show LexPos3 ⟪x 1 - x 0, b⟫ _ _
    have e : ⟪x 1 - x 0, b⟫ = -⟪x 0 - x 1, b⟫ := by
      rw [← inner_neg_left, neg_sub]
    exact Or.inl (by linarith)
  · show LexPos3 ⟪x 6 - x 4, b⟫ _ _
    have e : ⟪x 6 - x 4, b⟫ = -⟪x 4 - x 6, b⟫ := by
      rw [← inner_neg_left, neg_sub]
    exact Or.inl (by linarith)

/-! ### V1: base `012 ∩ 0345` -/

/-- Carbon's `b_1 = (-nQ1, nQ0, 0)` in the frame `x 0 - x 1, x 2 - x 1, x 6 - x 1`, with
`nQi = ⟪N_0345, frame vector i⟫` (metric-free): spans the line `012 ∩ 0345`. -/
noncomputable def capB (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-⟪F.N 3, x 2 - x 1⟫) • (x 0 - x 1) + ⟪F.N 3, x 0 - x 1⟫ • (x 2 - x 1)

theorem inner_capB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : ℝ³) :
    ⟪w, capB x F⟫ = -⟪F.N 3, x 2 - x 1⟫ * ⟪w, x 0 - x 1⟫ + ⟪F.N 3, x 0 - x 1⟫ * ⟪w, x 2 - x 1⟫ := by
  simp only [capB, inner_add_right, inner_smul_right]

/-- Automatic facet rows of `capB`: on `012` and `0345`, `016` down, `126` up when `nQ1 > 0`. -/
theorem capB_facets {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hn1 : 0 < ⟪F.N 3, x 2 - x 1⟫) :
    ⟪F.N 0, capB x F⟫ = 0 ∧ ⟪F.N 3, capB x F⟫ = 0 ∧ ⟪F.N 1, capB x F⟫ < 0 ∧
      0 < ⟪F.N 5, capB x F⟫ := by
  have n0 : 0 < ⟪F.N 3, x 0 - x 1⟫ := tf_N_pos F 3 (by decide) (by decide)
  have a00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
  have a01 : ⟪F.N 0, x 2 - x 1⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
  have a10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := tf_N_zero F 1 (by decide) (by decide)
  have a11 : ⟪F.N 1, x 2 - x 1⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
  have a50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := tf_N_neg F 5 (by decide) (by decide)
  have a51 : ⟪F.N 5, x 2 - x 1⟫ = 0 := tf_N_zero F 5 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_capB, a00, a01]; ring
  · rw [inner_capB]; ring
  · rw [inner_capB, a10]; nlinarith
  · rw [inner_capB, a51]; nlinarith

/-- **V1, LexAny** (Carbon A162 RANK 1, two-sided OB1 lemma): metric-free shape signs `nQ1 > 0`,
`046` down and `346` up at `capB`, and the two metric rows (a) `⟪x 0 - x 1, capB⟫ < 0`,
(c) `L1 = ⟪x 4 - x 6, capB⟫ < 0` give `LexAny` on the rim `0 1 6 4`. -/
theorem lexAny_V1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hn1 : 0 < ⟪F.N 3, x 2 - x 1⟫)
    (h046 : ⟪F.N 4, capB x F⟫ < 0) (h346 : 0 < ⟪F.N 8, capB x F⟫)
    (ha : ⟪x 0 - x 1, capB x F⟫ < 0) (hc : ⟪x 4 - x 6, capB x F⟫ < 0) :
    Gen.LexAny F := by
  obtain ⟨f0, f3, f1, f5⟩ := capB_facets F hn1
  exact lexAny_rim0164 F (capB x F) f0.ge f3.ge f1 h046 f5 h346 ha hc

/-- Rise rows of the split edge `0 → 1` at `capB` (frame determinant `J`, `K = det (e0, e1, x 4 - x 1)`). -/
theorem capB_rise {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    det3 (x 6 - x 1) (x 1 - x 0) (capB x F) =
        -⟪F.N 3, x 0 - x 1⟫ * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ∧
    det3 (x 4 - x 6) (x 1 - x 0) (capB x F) =
        -⟪F.N 3, x 0 - x 1⟫ * (det3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) -
          det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ∧
    det3 (x 0 - x 4) (x 1 - x 0) (capB x F) =
        ⟪F.N 3, x 0 - x 1⟫ * det3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [capB, det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

/-- Pattern of V1: `012+ 016- 025+ 0345+ 046- 126+ 235+ 236+ 346+`. -/
def patV1 : Fin 9 → Bool := ![true, false, true, true, false, true, true, true, true]
def dsgV1 : ZMod 4 → ℤ := ![-1, 1, 0, -1]
def rhoV1 : ZMod 4 → ℤ := ![0, 1, -1, -1]

/-- **V1, SplitAny**, label `0164/01/6-` (split edge `0 → 1`, antipode `6`), lex view
`(capB, x 0 - x 6, 0)`: metric-free shape signs (facets `025, 235, 236, 346` up and `046` down at
`capB`, `nQ1 > 0`, rise row `⟪N_012, x 4 - x 6⟫ > 0`) and the depth rows against `x 6`. -/
theorem splitAny_V1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hn1 : 0 < ⟪F.N 3, x 2 - x 1⟫)
    (h025 : 0 < ⟪F.N 2, capB x F⟫) (h046 : ⟪F.N 4, capB x F⟫ < 0)
    (h235 : 0 < ⟪F.N 6, capB x F⟫) (h236 : 0 < ⟪F.N 7, capB x F⟫)
    (h346 : 0 < ⟪F.N 8, capB x F⟫)
    (hr : 0 < ⟪F.N 0, x 4 - x 6⟫)
    (hd0 : ⟪x 0 - x 6, capB x F⟫ < 0)
    (hd1 : 0 < ⟪x 1 - x 6, capB x F⟫ ∨
      (⟪x 1 - x 6, capB x F⟫ = 0 ∧ 0 < ⟪x 1 - x 6, x 0 - x 6⟫))
    (hd4 : ⟪x 4 - x 6, capB x F⟫ < 0) :
    Gen.SplitAny F := by
  obtain ⟨f0, f3, f1, f5⟩ := capB_facets F hn1
  have g0 : 0 < ⟪F.N 0, x 0 - x 6⟫ := tf_N_pos F 0 (by decide) (by decide)
  have g3 : 0 < ⟪F.N 3, x 0 - x 6⟫ := tf_N_pos F 3 (by decide) (by decide)
  have n0 : 0 < ⟪F.N 3, x 0 - x 1⟫ := tf_N_pos F 3 (by decide) (by decide)
  have hJ := frameJ_ne F
  obtain ⟨r1, r2, r3⟩ := capB_rise F
  have hcr := det3_mul_inner_cramer (F.N 0) (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 4 - x 1)
  have a00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
  have a01 : ⟪F.N 0, x 2 - x 1⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
  have a02 : ⟪F.N 0, x 6 - x 1⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
  have a04 : ⟪F.N 0, x 4 - x 1⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
  have e46 : ⟪F.N 0, x 4 - x 6⟫ = ⟪F.N 0, x 4 - x 1⟫ - ⟪F.N 0, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [a00, a01, zero_mul, zero_mul, zero_add, zero_add] at hcr
  set J := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hJdef
  set K := det3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1) with hKdef
  set φ := ⟪F.N 0, x 6 - x 1⟫ with hφ
  set ψ := ⟪F.N 0, x 4 - x 1⟫ with hψ
  set n := ⟪F.N 3, x 0 - x 1⟫ with hn
  have hJ2 : 0 < J * J := mul_self_pos.mpr hJ
  -- φ (J K) = J² ψ
  have hJK : φ * (J * K) = J * J * ψ := by linear_combination (-J) * hcr
  have hJK_pos : 0 < J * K := by
    by_contra hneg; push Not at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a02.le hneg, mul_pos hJ2 (neg_pos.mpr a04)]
  have hJJK : 0 < J * J - J * K := by
    by_contra hneg; push Not at hneg
    have hφψ : φ - ψ < 0 := by linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a02.le hneg, mul_neg_of_pos_of_neg hJ2 hφψ]
  have hinj : Function.Injective cyc0164 := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 cyc0164 patV1 := by decide
  refine lexInst_splitAny F (capB x F) (x 0 - x 6) 0 (by norm_num) cyc0164 hinj patV1 hcyc ?_
    0 2 (by decide) (by decide) (-J) dsgV1 rhoV1 (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [patV1]; exact tf_lex3 (Or.inr (Or.inl ⟨f0, g0⟩))
    · simp [patV1]; exact tf_lex3 (Or.inl (by linarith))
    · simp [patV1]; exact tf_lex3 (Or.inl h025)
    · simp [patV1]; exact tf_lex3 (Or.inr (Or.inl ⟨f3, g3⟩))
    · simp [patV1]; exact tf_lex3 (Or.inl (by linarith))
    · simp [patV1]; exact tf_lex3 (Or.inl f5)
    · simp [patV1]; exact tf_lex3 (Or.inl h235)
    · simp [patV1]; exact tf_lex3 (Or.inl h236)
    · simp [patV1]; exact tf_lex3 (Or.inl h346)
  · intro j hj
    fin_cases j
    · show LexPos3 (((-1 : ℤ) : ℝ) * ⟪x 0 - x 6, capB x F⟫) _ _
      exact tf_lex3 (Or.inl (by push_cast; linarith))
    · show LexPos3 (((1 : ℤ) : ℝ) * ⟪x 1 - x 6, capB x F⟫)
        (((1 : ℤ) : ℝ) * ⟪x 1 - x 6, x 0 - x 6⟫) _
      push_cast; simp only [one_mul]
      rcases hd1 with h | ⟨h, h'⟩
      · exact tf_lex3 (Or.inl h)
      · exact tf_lex3 (Or.inr (Or.inl ⟨h, h'⟩))
    · exact absurd rfl hj
    · show LexPos3 (((-1 : ℤ) : ℝ) * ⟪x 4 - x 6, capB x F⟫) _ _
      exact tf_lex3 (Or.inl (by push_cast; linarith))
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · show LexPos3 (((1 : ℤ) : ℝ) * (-J * det3 (x 6 - x 1) (x 1 - x 0) (capB x F))) _ _
      rw [r1]
      exact tf_lex3 (Or.inl (by push_cast; nlinarith [mul_pos n0 hJ2]))
    · show LexPos3 (((-1 : ℤ) : ℝ) * (-J * det3 (x 4 - x 6) (x 1 - x 0) (capB x F))) _ _
      rw [r2]
      exact tf_lex3 (Or.inl (by push_cast; nlinarith [mul_pos n0 hJJK]))
    · show LexPos3 (((-1 : ℤ) : ℝ) * (-J * det3 (x 0 - x 4) (x 1 - x 0) (capB x F))) _ _
      rw [r3]
      have h3 : 0 < ((-1 : ℤ) : ℝ) * (-J * (n * K)) := by
        have e : ((-1 : ℤ) : ℝ) * (-J * (n * K)) = n * (J * K) := by push_cast; ring
        rw [e]; exact mul_pos n0 hJK_pos
      exact tf_lex3 (Or.inl h3)

/-! ### V2: the `π₂₄` mirror, base `016 ∩ 0345` -/

/-- Carbon's `b_2 = (-nQ2, 0, nQ0)`: spans `016 ∩ 0345`; equal to `capB` of the mirror solid. -/
noncomputable def capB2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-⟪F.N 3, x 6 - x 1⟫) • (x 0 - x 1) + ⟪F.N 3, x 0 - x 1⟫ • (x 6 - x 1)

theorem capB_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    capB (x ∘ Sym.pi24) (Sym.sym24 F) = capB2 x F := rfl

/-- **V2, LexAny** (mirror of `lexAny_V1`): rim `0 1 2 5`; shape signs `nQ2 > 0`, `025` down and
`235` up at `capB2`; metric rows (a') `⟪x 0 - x 1, capB2⟫ < 0`, (c') `L2 = ⟪x 5 - x 2, capB2⟫ < 0`. -/
theorem lexAny_V2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hn2 : 0 < ⟪F.N 3, x 6 - x 1⟫)
    (h025 : ⟪F.N 2, capB2 x F⟫ < 0) (h235 : 0 < ⟪F.N 6, capB2 x F⟫)
    (ha : ⟪x 0 - x 1, capB2 x F⟫ < 0) (hc : ⟪x 5 - x 2, capB2 x F⟫ < 0) :
    Gen.LexAny F :=
  Sym.lexAny_sym F (lexAny_V1 (Sym.sym24 F) hn2 h025 h235 ha hc)

/-- **V2, SplitAny** (mirror of `splitAny_V1`), label `0125/01/2+`, lex view `(capB2, x 0 - x 2, 0)`. -/
theorem splitAny_V2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hn2 : 0 < ⟪F.N 3, x 6 - x 1⟫)
    (h046 : 0 < ⟪F.N 4, capB2 x F⟫) (h025 : ⟪F.N 2, capB2 x F⟫ < 0)
    (h346 : 0 < ⟪F.N 8, capB2 x F⟫) (h236 : 0 < ⟪F.N 7, capB2 x F⟫)
    (h235 : 0 < ⟪F.N 6, capB2 x F⟫)
    (hr : 0 < ⟪F.N 1, x 5 - x 2⟫)
    (hd0 : ⟪x 0 - x 2, capB2 x F⟫ < 0)
    (hd1 : 0 < ⟪x 1 - x 2, capB2 x F⟫ ∨
      (⟪x 1 - x 2, capB2 x F⟫ = 0 ∧ 0 < ⟪x 1 - x 2, x 0 - x 2⟫))
    (hd5 : ⟪x 5 - x 2, capB2 x F⟫ < 0) :
    Gen.SplitAny F :=
  Sym.splitAny24_sym F
    (splitAny_V1 (Sym.sym24 F) hn2 h046 h025 h346 h236 h235 hr hd0 hd1 hd5)

end Minimality.T24.FacetCap

#print axioms Minimality.T24.FacetCap.lexAny_V1
#print axioms Minimality.T24.FacetCap.splitAny_V1
#print axioms Minimality.T24.FacetCap.lexAny_V2
#print axioms Minimality.T24.FacetCap.splitAny_V2
