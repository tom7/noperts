module

public import Minimality.Type24FacetCapView
public import Minimality.Type24TieFighterAxis
public import Minimality.Type24EdgeInst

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

/-- Lex generalisation of `edge_125346_61_5m_at04p2p`: each depth row may be decided at
coordinate 2 (`⟪·, x 2 - x 0⟫`) when coordinate 1 (`⟪·, x 4 - x 0⟫`) vanishes. -/
theorem edge_125346_61_5m_at04p2p_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hF5 : 0 < ⟪F.N 5, x 4 - x 0⟫)
    (hF6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 4 - x 0⟫)
    (hR0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (x 4 - x 0))
    (hR1 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0))
    (hR2 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0))
    (hR3 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0))
    (hR4 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0))
    (hD1 : LexPos3 (-⟪x 1 - x 5, x 4 - x 0⟫) (-⟪x 1 - x 5, x 2 - x 0⟫) 0)
    (hD2 : LexPos3 (-⟪x 2 - x 5, x 4 - x 0⟫) (-⟪x 2 - x 5, x 2 - x 0⟫) 0)
    (hD3 : LexPos3 ⟪x 3 - x 5, x 4 - x 0⟫ ⟪x 3 - x 5, x 2 - x 0⟫ 0)
    (hD4 : LexPos3 ⟪x 4 - x 5, x 4 - x 0⟫ ⟪x 4 - x 5, x 2 - x 0⟫ 0)
    (hD6 : LexPos3 ⟪x 6 - x 5, x 4 - x 0⟫ ⟪x 6 - x 5, x 2 - x 0⟫ 0)
    : Gen.SplitAny F := by
  have hinj : Function.Injective tfC_edge_125346_61_5m_at04p2p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_125346_61_5m_at04p2p tfP_edge_125346_61_5m_at04p2p := by decide
  refine edgeInst_splitAny_lex F 0 4 2 0 1 1 0 (by norm_num) tfC_edge_125346_61_5m_at04p2p hinj
    tfP_edge_125346_61_5m_at04p2p hcyc ?_ 5 2 (by decide) (by decide)
    ((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_125346_61_5m_at04p2p tfR_edge_125346_61_5m_at04p2p (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [tfP_edge_125346_61_5m_at04p2p]
      have c0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      have c0 : ⟪F.N 1, x 4 - x 0⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      have c0 : ⟪F.N 2, x 4 - x 0⟫ < 0 := tf_N_neg F 2 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      have c0 : ⟪F.N 3, x 4 - x 0⟫ = 0 := tf_N_zero F 3 (by decide) (by decide)
      have c1 : ⟪F.N 3, x 2 - x 0⟫ < 0 := tf_N_neg F 3 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      have c0 : ⟪F.N 4, x 4 - x 0⟫ = 0 := tf_N_zero F 4 (by decide) (by decide)
      have c1 : ⟪F.N 4, x 2 - x 0⟫ < 0 := tf_N_neg F 4 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      exact tf_lex3 (Or.inl (by linarith [hF5]))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      exact tf_lex3 (Or.inl (by linarith [hF6]))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      exact tf_lex3 (Or.inl (by linarith [hF7]))
    · simp [tfP_edge_125346_61_5m_at04p2p]
      have c0 : 0 < ⟪F.N 8, x 4 - x 0⟫ := tf_N_pos F 8 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
  · intro j hj
    fin_cases j
    · simpa [tfC_edge_125346_61_5m_at04p2p, tfD_edge_125346_61_5m_at04p2p] using hD1
    · simpa [tfC_edge_125346_61_5m_at04p2p, tfD_edge_125346_61_5m_at04p2p] using hD2
    · exact absurd rfl hj
    · simpa [tfC_edge_125346_61_5m_at04p2p, tfD_edge_125346_61_5m_at04p2p] using hD3
    · simpa [tfC_edge_125346_61_5m_at04p2p, tfD_edge_125346_61_5m_at04p2p] using hD4
    · simpa [tfC_edge_125346_61_5m_at04p2p, tfD_edge_125346_61_5m_at04p2p] using hD6
  · intro i hi
    fin_cases i
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 2 - x 1) (x 1 - x 6) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 2 - x 1) (x 1 - x 6) (x 2 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 2 - x 1) (x 1 - x 6) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR0]))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 1 - x 6) (x 2 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 5 - x 2) (x 1 - x 6) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR1]))
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 3 - x 5) (x 1 - x 6) (x 2 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 3 - x 5) (x 1 - x 6) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR2]))
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 4 - x 3) (x 1 - x 6) (x 2 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 4 - x 3) (x 1 - x 6) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR3]))
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 4) (x 1 - x 6) (x 2 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 6 - x 4) (x 1 - x 6) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR4]))
    · exact absurd rfl hi

/-- Lex generalisation of `edge_01635_01_6m_at02p4m`. -/
theorem edge_01635_01_6m_at02p4m_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hF8 : 0 > ⟪F.N 8, x 2 - x 0⟫)
    (hR1 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 1) (x 1 - x 0) (x 2 - x 0))
    (hR2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 6) (x 1 - x 0) (x 2 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 3) (x 1 - x 0) (x 2 - x 0))
    (hR4 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 5) (x 1 - x 0) (x 2 - x 0))
    (hD0 : LexPos3 (-⟪x 0 - x 6, x 2 - x 0⟫) ⟪x 0 - x 6, x 4 - x 0⟫ 0)
    (hD1 : 0 > ⟪x 1 - x 6, x 4 - x 0⟫)
    (hD3 : LexPos3 (-⟪x 3 - x 6, x 2 - x 0⟫) ⟪x 3 - x 6, x 4 - x 0⟫ 0)
    (hD5 : LexPos3 (-⟪x 5 - x 6, x 2 - x 0⟫) ⟪x 5 - x 6, x 4 - x 0⟫ 0)
    : Gen.SplitAny F := by
  have hinj : Function.Injective tfC_edge_01635_01_6m_at02p4m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_01635_01_6m_at02p4m tfP_edge_01635_01_6m_at02p4m := by decide
  refine edgeInst_splitAny_lex F 0 2 4 0 1 (-1) 0 (by norm_num) tfC_edge_01635_01_6m_at02p4m hinj
    tfP_edge_01635_01_6m_at02p4m hcyc ?_ 0 2 (by decide) (by decide)
    ((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_01635_01_6m_at02p4m tfR_edge_01635_01_6m_at02p4m (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
      have c1 : ⟪F.N 0, x 4 - x 0⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : ⟪F.N 1, x 2 - x 0⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : ⟪F.N 2, x 2 - x 0⟫ = 0 := tf_N_zero F 2 (by decide) (by decide)
      have c1 : ⟪F.N 2, x 4 - x 0⟫ < 0 := tf_N_neg F 2 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : ⟪F.N 3, x 2 - x 0⟫ < 0 := tf_N_neg F 3 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : ⟪F.N 4, x 2 - x 0⟫ < 0 := tf_N_neg F 4 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : 0 < ⟪F.N 5, x 2 - x 0⟫ := tf_N_pos F 5 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : 0 < ⟪F.N 6, x 2 - x 0⟫ := tf_N_pos F 6 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      have c0 : 0 < ⟪F.N 7, x 2 - x 0⟫ := tf_N_pos F 7 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_01635_01_6m_at02p4m]
      exact tf_lex3 (Or.inl (by linarith [hF8]))
  · intro j hj
    fin_cases j
    · simpa [tfC_edge_01635_01_6m_at02p4m, tfD_edge_01635_01_6m_at02p4m] using hD0
    · have ht : ⟪x 1 - x 6, x 2 - x 0⟫ = 0 := by
        simp only [inner_sub_left, inner_sub_right, real_inner_comm] at h02 h12 ⊢; linarith
      simp [tfC_edge_01635_01_6m_at02p4m, tfD_edge_01635_01_6m_at02p4m]
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [ht], by linarith [hD1]⟩))
    · exact absurd rfl hj
    · simpa [tfC_edge_01635_01_6m_at02p4m, tfD_edge_01635_01_6m_at02p4m] using hD3
    · simpa [tfC_edge_01635_01_6m_at02p4m, tfD_edge_01635_01_6m_at02p4m] using hD5
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 1) (x 1 - x 0) (x 2 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 6 - x 1) (x 1 - x 0) (x 4 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 6 - x 1) (x 1 - x 0) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR1]))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 3 - x 6) (x 1 - x 0) (x 2 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 3 - x 6) (x 1 - x 0) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 3 - x 6) (x 1 - x 0) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR2]))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 3) (x 1 - x 0) (x 2 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 5 - x 3) (x 1 - x 0) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 5 - x 3) (x 1 - x 0) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR3]))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 0 - x 5) (x 1 - x 0) (x 2 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 0 - x 5) (x 1 - x 0) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 0 - x 5) (x 1 - x 0) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR4]))

/-- Lex generalisation of `edge_12536_12_6p_at02p4p`. -/
theorem edge_12536_12_6p_at02p4p_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hF8 : 0 > ⟪F.N 8, x 2 - x 0⟫)
    (hR1 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 2 - x 1) (x 2 - x 0))
    (hR2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) (x 2 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (x 2 - x 0))
    (hR4 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 1 - x 6) (x 2 - x 1) (x 2 - x 0))
    (hD1 : 0 > ⟪x 1 - x 6, x 4 - x 0⟫)
    (hD2 : LexPos3 ⟪x 2 - x 6, x 2 - x 0⟫ ⟪x 2 - x 6, x 4 - x 0⟫ 0)
    (hD3 : LexPos3 ⟪x 3 - x 6, x 2 - x 0⟫ ⟪x 3 - x 6, x 4 - x 0⟫ 0)
    (hD5 : LexPos3 ⟪x 5 - x 6, x 2 - x 0⟫ ⟪x 5 - x 6, x 4 - x 0⟫ 0)
    : Gen.SplitAny F := by
  have hinj : Function.Injective tfC_edge_12536_12_6p_at02p4p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_12536_12_6p_at02p4p tfP_edge_12536_12_6p_at02p4p := by decide
  refine edgeInst_splitAny_lex F 0 2 4 0 1 1 0 (by norm_num) tfC_edge_12536_12_6p_at02p4p hinj
    tfP_edge_12536_12_6p_at02p4p hcyc ?_ 0 4 (by decide) (by decide)
    (1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_12536_12_6p_at02p4p tfR_edge_12536_12_6p_at02p4p (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := tf_N_zero F 0 (by decide) (by decide)
      have c1 : ⟪F.N 0, x 4 - x 0⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : ⟪F.N 1, x 2 - x 0⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : ⟪F.N 2, x 2 - x 0⟫ = 0 := tf_N_zero F 2 (by decide) (by decide)
      have c1 : ⟪F.N 2, x 4 - x 0⟫ < 0 := tf_N_neg F 2 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : ⟪F.N 3, x 2 - x 0⟫ < 0 := tf_N_neg F 3 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : ⟪F.N 4, x 2 - x 0⟫ < 0 := tf_N_neg F 4 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : 0 < ⟪F.N 5, x 2 - x 0⟫ := tf_N_pos F 5 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : 0 < ⟪F.N 6, x 2 - x 0⟫ := tf_N_pos F 6 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      have c0 : 0 < ⟪F.N 7, x 2 - x 0⟫ := tf_N_pos F 7 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_12536_12_6p_at02p4p]
      exact tf_lex3 (Or.inl (by linarith [hF8]))
  · intro j hj
    fin_cases j
    · have ht : ⟪x 1 - x 6, x 2 - x 0⟫ = 0 := by
        simp only [inner_sub_left, inner_sub_right, real_inner_comm] at h02 h12 ⊢; linarith
      simp [tfC_edge_12536_12_6p_at02p4p, tfD_edge_12536_12_6p_at02p4p]
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [ht]; ring, by linarith [hD1]⟩))
    · simpa [tfC_edge_12536_12_6p_at02p4p, tfD_edge_12536_12_6p_at02p4p] using hD2
    · simpa [tfC_edge_12536_12_6p_at02p4p, tfD_edge_12536_12_6p_at02p4p] using hD5
    · simpa [tfC_edge_12536_12_6p_at02p4p, tfD_edge_12536_12_6p_at02p4p] using hD3
    · exact absurd rfl hj
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · show LexPos3 (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 2 - x 1) (x 2 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 2 - x 1) (x 4 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 5 - x 2) (x 2 - x 1) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR1]))
    · show LexPos3 (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 3 - x 5) (x 2 - x 1) (x 2 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 3 - x 5) (x 2 - x 1) (x 4 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 3 - x 5) (x 2 - x 1) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR2]))
    · show LexPos3 (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 3) (x 2 - x 1) (x 2 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 3) (x 2 - x 1) (x 4 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 6 - x 3) (x 2 - x 1) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR3]))
    · show LexPos3 (((-1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 1 - x 6) (x 2 - x 1) (x 2 - x 0)))) (((-1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 1 - x 6) (x 2 - x 1) (x 4 - x 0)))) (((-1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 1 - x 6) (x 2 - x 1) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR4]))

/-! ### Exact satisfiability at a tie point on an in-locus shape -/

/-- Exact rational in-locus type-24 shape (scaled by diagonal metric `diag(1, 1, (7/20)^2)`). -/
noncomputable def tieWitX : Fin 7 → ℝ³ :=
  ![ !₂[1, 0, 0]
   , !₂[0, 0, 0]
   , !₂[0, 1, 0]
   , !₂[21171 / 20000, 8989 / 10000, 11667449 / 32900000]
   , !₂[199 / 200, 11 / 100, 329 / 1000]
   , !₂[107 / 100, 89 / 100, 113 / 1645]
   , !₂[0, 0, 7 / 20] ]

noncomputable def tieWitN : Fin 9 → ℝ³ :=
  ![ !₂[0, 0, -1]
   , !₂[0, -7 / 20, 0]
   , !₂[113 / 1645, 113 / 1645, -24 / 25]
   , !₂[84463641 / 329000000, -6920883 / 329000000, 2187 / 200000]
   , !₂[77 / 2000, -1309 / 4000, 11 / 100]
   , !₂[-7 / 20, 0, 0]
   , !₂[15070477 / 470000000, 144169249 / 470000000, -16527 / 2000000]
   , !₂[-4201313 / 13160000, 148197 / 400000, 21171 / 20000]
   , !₂[3189097 / 164500000, -17660779 / 658000000, 155593 / 200000] ]

private theorem ip3_lit (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- `tieWitX` realises the type-24 facet lattice `S0xFac 9 s0x_S24`. -/
noncomputable def tieWitF : S0xFac 9 s0x_S24 tieWitX where
  f t y := ⟪tieWitN t, y - tieWitX (![0, 0, 0, 0, 0, 1, 2, 2, 3] t)⟫
  N := tieWitN
  hN t y z := by simp only [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;>
      first
      | (exfalso; revert hi; decide)
      | (norm_num [tieWitN, tieWitX, ip3_lit])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;>
      first
      | (exfalso; apply hi; decide)
      | (norm_num [tieWitN, tieWitX, ip3_lit])

/-- `tieWitX` satisfies the `CbarIn` chamber inequalities (`om3, om4, om5 > 0`, `Delta24 ≥ 0`). -/
theorem tieWit_cbar :
    let a3 : ℝ := 21171 / 20000
    let b3 : ℝ := 8989 / 10000
    let c3 : ℝ := (11667449 / 32900000) / (7 / 20)
    let a4 : ℝ := 199 / 200
    let b4 : ℝ := 11 / 100
    let c4 : ℝ := (329 / 1000) / (7 / 20)
    let a5 : ℝ := 107 / 100
    let b5 : ℝ := 89 / 100
    let c5 : ℝ := (113 / 1645) / (7 / 20)
    let om3 := (b3 + c3 - 1) / a3
    let om4 := (a4 + c4 - 1) / b4
    let om5 := (a5 + b5 - 1) / c5
    0 < om3 ∧ 0 < om4 ∧ 0 < om5 ∧ 0 ≤ om3 * om4 * om5 - om3 - om4 - om5 - 2 := by
  norm_num

/-- At `tieWitX`, depth row `hD6` has first coordinate `= 0` and second coordinate `> 0`. -/
theorem tieWit_D6_tie :
    ⟪tieWitX 6 - tieWitX 5, tieWitX 4 - tieWitX 0⟫ = 0 ∧
      0 < ⟪tieWitX 6 - tieWitX 5, tieWitX 2 - tieWitX 0⟫ := by
  simp only [tieWitX, ip3_lit, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- `edge_125346_61_5m_at04p2p_lex` applies to `tieWitF` at the tie point `tieWitX`
(where `edge_125346_61_5m_at04p2p` fails because `⟪x 6 - x 5, x 4 - x 0⟫ = 0`). -/
theorem tieWit_splitAny : Gen.SplitAny tieWitF := by
  refine edge_125346_61_5m_at04p2p_lex tieWitF ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    try (simp only [tieWitF, tieWitN, tieWitX, det3_expand, ip3_lit, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num; done)
  · exact lexPos3_of_strict (by simp only [tieWitX, ip3_lit, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  · exact lexPos3_of_strict (by simp only [tieWitX, ip3_lit, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  · exact lexPos3_of_strict (by simp only [tieWitX, ip3_lit, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  · exact lexPos3_of_strict (by simp only [tieWitX, ip3_lit, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  · exact lexPos3_of_tie2 tieWit_D6_tie.1 tieWit_D6_tie.2

end Minimality.T24.TieFighterLex
