module

public import Minimality.Type24CoverK632Cert
public import Minimality.Type24CoverLeaves
public import Minimality.Type24EdgeInstLex

/-!
# Type24CoverK632

Second closed per-shape OB1 cover theorem: at the type-24 tie core shape
`k00632_r0.02_13_Fm0m1m_0`, every solid `x` whose corner frame `(1, 0, 2, 6)` has frame
coordinates `Yd` (of `Type24CoverK632Cert`) and nonpositive off-diagonal frame Gram entries
(OB1) is Rupert (`k632_rupert`).

Pieces:
* `Minimality.CoverCell.ob1_frame_cover_lex` (`Type24CoverCell`),
* three lex edge-view leaves via `edgeInst_splitAny_lex` (`25346/34/2-@05-1-` padded to 3 levels,
  `04625/62/5+@05-3-1+`, `04625/50/2-@05+4+6-`),
* 16 pivot triples (`pivLeaf_poly` + `decide +kernel` on `ℚ`),
* `K632.hcert` (`Type24CoverK632Cert`, all 4,096 `(e, dd)` obligations),
* joint satisfiability at `x0 = toLp (Yd i)` (`k632_hyps`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CornerEQ Minimality.CoverOB1
  Minimality.CoverCell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell

namespace Minimality.CoverOB1.K632

/-! ### Lex helpers -/

private theorem lexPos3_of_lexPosL3 {a b c : ℝ} (h : LexPosL ![a, b, c]) : LexPos3 a b c := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact tf_lex3 (Or.inl hlpos)
  · exact tf_lex3 (Or.inr (Or.inl ⟨by simpa using hl0 0 (by decide), hlpos⟩))
  · exact tf_lex3 (Or.inr (Or.inr ⟨by simpa using hl0 0 (by decide),
      by simpa using hl0 1 (by decide), hlpos⟩))

private theorem lexPos3_of_lexPosL2_pad {a b : ℝ} (h : LexPosL ![a, b, (0 : ℝ)]) : LexPos3 a b 0 :=
  lexPos3_of_lexPosL3 h

private theorem lexRow_of_pairG {x : Fin 7 → ℝ³} (v p q r : Fin 7) (hE : (frameE x v p q r).det ≠ 0)
    (s0 s1 s2 : ℝ) (jv cc a' b' c' vv : Fin 7)
    (h : LexPosL (fun l : Fin 3 => pairG (frameGram x v p q r)
      (symOuter (fun k => (![s0, s1, s2] l) * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r (![a', b', c'] l) k - frameY x v p q r vv k)))) :
    LexPos3 (s0 * ⟪x jv - x cc, x a' - x vv⟫)
            (s1 * ⟪x jv - x cc, x b' - x vv⟫)
            (s2 * ⟪x jv - x cc, x c' - x vv⟫) := by
  have h0 : pairG (frameGram x v p q r)
      (symOuter (fun k => s0 * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r a' k - frameY x v p q r vv k)) =
      s0 * ⟪x jv - x cc, x a' - x vv⟫ := by
    rw [pairG_symOuter _ _ _ (frameGram_symm x v p q r)]
    have he := inner_frameGram x v p q r hE jv cc a' vv
    simp only [pairG, outerM, Fin.sum_univ_three, Pi.sub_apply] at he ⊢
    rw [he]
    ring
  have h1 : pairG (frameGram x v p q r)
      (symOuter (fun k => s1 * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r b' k - frameY x v p q r vv k)) =
      s1 * ⟪x jv - x cc, x b' - x vv⟫ := by
    rw [pairG_symOuter _ _ _ (frameGram_symm x v p q r)]
    have he := inner_frameGram x v p q r hE jv cc b' vv
    simp only [pairG, outerM, Fin.sum_univ_three, Pi.sub_apply] at he ⊢
    rw [he]
    ring
  have h2 : pairG (frameGram x v p q r)
      (symOuter (fun k => s2 * (frameY x v p q r jv k - frameY x v p q r cc k))
                (fun k => frameY x v p q r c' k - frameY x v p q r vv k)) =
      s2 * ⟪x jv - x cc, x c' - x vv⟫ := by
    rw [pairG_symOuter _ _ _ (frameGram_symm x v p q r)]
    have he := inner_frameGram x v p q r hE jv cc c' vv
    simp only [pairG, outerM, Fin.sum_univ_three, Pi.sub_apply] at he ⊢
    rw [he]
    ring
  have hL : LexPosL ![s0 * ⟪x jv - x cc, x a' - x vv⟫, s1 * ⟪x jv - x cc, x b' - x vv⟫,
      s2 * ⟪x jv - x cc, x c' - x vv⟫] := by
    obtain ⟨l, hl0, hlpos⟩ := h
    refine ⟨l, fun l' hl' => ?_, ?_⟩
    · have := hl0 l' hl'
      fin_cases l' <;> simp_all
    · fin_cases l <;> simp_all
  exact lexPos3_of_lexPosL3 hL

/-! ### Three lex edge-view instances & cover leaves -/

-- Instance 0: 25346/34/2-@05-1- (2 levels, padded to 3)
def tfC_edge_25346_34_2m_at05m1m : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def tfP_edge_25346_34_2m_at05m1m : Fin 9 → Bool :=
  ![true, true, true, true, true, true, false, false, false]
def tfD_edge_25346_34_2m_at05m1m : ZMod 5 → ℤ := ![1, -1, -1, 1, 1]
def tfR_edge_25346_34_2m_at05m1m : ZMod 5 → ℤ := ![-1, -1, 1, 1, 1]

theorem edge_25346_34_2m_at05m1m_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫)
    (hF6 : 0 < ⟪F.N 6, x 5 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hR0 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 4 - x 3) (x 5 - x 0))
    (hR1_0 : det3 (x 3 - x 5) (x 4 - x 3) (x 5 - x 0) = 0)
    (hR1_1 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 4 - x 3) (x 1 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 4 - x 3) (x 5 - x 0))
    (hR4 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 6) (x 4 - x 3) (x 5 - x 0))
    (hD5 : LexPos3 ⟪x 5 - x 2, x 5 - x 0⟫ ⟪x 5 - x 2, x 1 - x 0⟫ 0)
    (hD3 : LexPos3 ⟪x 3 - x 2, x 5 - x 0⟫ ⟪x 3 - x 2, x 1 - x 0⟫ 0)
    (hD4 : LexPos3 (-⟪x 4 - x 2, x 5 - x 0⟫) (-⟪x 4 - x 2, x 1 - x 0⟫) 0)
    (hD6 : LexPos3 (-⟪x 6 - x 2, x 5 - x 0⟫) (-⟪x 6 - x 2, x 1 - x 0⟫) 0) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfC_edge_25346_34_2m_at05m1m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_25346_34_2m_at05m1m tfP_edge_25346_34_2m_at05m1m := by decide
  refine edgeInst_splitAny_lex F 0 5 1 0 (-1) (-1) 0 (by norm_num) tfC_edge_25346_34_2m_at05m1m hinj
    tfP_edge_25346_34_2m_at05m1m hcyc ?_ 2 0 (by decide) (by decide)
    ((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_25346_34_2m_at05m1m tfR_edge_25346_34_2m_at05m1m (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [tfP_edge_25346_34_2m_at05m1m]
      have c0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      have c0 : ⟪F.N 1, x 5 - x 0⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      have c0 : ⟪F.N 2, x 5 - x 0⟫ = 0 := tf_N_zero F 2 (by decide) (by decide)
      have c1 : ⟪F.N 2, x 1 - x 0⟫ < 0 := tf_N_neg F 2 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      have c0 : ⟪F.N 3, x 5 - x 0⟫ = 0 := tf_N_zero F 3 (by decide) (by decide)
      have c1 : ⟪F.N 3, x 1 - x 0⟫ < 0 := tf_N_neg F 3 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      have c0 : ⟪F.N 4, x 5 - x 0⟫ < 0 := tf_N_neg F 4 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      exact tf_lex3 (Or.inl (by linarith [hF5]))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      exact tf_lex3 (Or.inl (by linarith [hF6]))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      exact tf_lex3 (Or.inl (by linarith [hF7]))
    · simp [tfP_edge_25346_34_2m_at05m1m]
      exact tf_lex3 (Or.inl (by linarith [hF8]))
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simpa [tfC_edge_25346_34_2m_at05m1m, tfD_edge_25346_34_2m_at05m1m] using hD5
    · simpa [tfC_edge_25346_34_2m_at05m1m, tfD_edge_25346_34_2m_at05m1m] using hD3
    · simpa [tfC_edge_25346_34_2m_at05m1m, tfD_edge_25346_34_2m_at05m1m] using hD4
    · simpa [tfC_edge_25346_34_2m_at05m1m, tfD_edge_25346_34_2m_at05m1m] using hD6
  · intro i hi
    fin_cases i
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 5 - x 2) (x 4 - x 3) (x 5 - x 0))))
        (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 5 - x 2) (x 4 - x 3) (x 1 - x 0))))
        (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 5 - x 2) (x 4 - x 3) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR0]))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 3 - x 5) (x 4 - x 3) (x 5 - x 0))))
        (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 3 - x 5) (x 4 - x 3) (x 1 - x 0))))
        (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 3 - x 5) (x 4 - x 3) (x 0 - x 0))))
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [hR1_0]; ring, (by push_cast; linarith [hR1_1])⟩))
    · exact absurd rfl hi
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 6 - x 4) (x 4 - x 3) (x 5 - x 0))))
        (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 6 - x 4) (x 4 - x 3) (x 1 - x 0))))
        (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 6 - x 4) (x 4 - x 3) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR3]))
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 2 - x 6) (x 4 - x 3) (x 5 - x 0))))
        (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 2 - x 6) (x 4 - x 3) (x 1 - x 0))))
        (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (0 * det3 (x 2 - x 6) (x 4 - x 3) (x 0 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR4]))

theorem edgeLeaf_25346_34_2m_at05m1m_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v p q r : Fin 7)
    (hE : (frameE x v p q r).det ≠ 0)
    (hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫)
    (hF6 : 0 < ⟪F.N 6, x 5 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hR0 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 4 - x 3) (x 5 - x 0))
    (hR1_0 : det3 (x 3 - x 5) (x 4 - x 3) (x 5 - x 0) = 0)
    (hR1_1 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 4 - x 3) (x 1 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 4 - x 3) (x 5 - x 0))
    (hR4 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 6) (x 4 - x 3) (x 5 - x 0))
    (h : ∀ o : Fin 4, LexPosL (fun l : Fin 3 => pairG (frameGram x v p q r)
      (symOuter (fun k => ((rowS 0 o * lvG 0 l : ℤ) : ℝ) * (frameY x v p q r (rowJ 0 o) k - frameY x v p q r (rowC 0 o) k))
                (fun k => frameY x v p q r (lvB 0 l) k - frameY x v p q r 0 k)))) :
    IsRupert (univ.image x) := by
  have d5 := lexRow_of_pairG v p q r hE 1 1 0 5 2 5 1 0 0 (by
    convert h 0 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d3 := lexRow_of_pairG v p q r hE 1 1 0 3 2 5 1 0 0 (by
    convert h 1 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d4 := lexRow_of_pairG v p q r hE (-1) (-1) 0 4 2 5 1 0 0 (by
    convert h 2 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d6 := lexRow_of_pairG v p q r hE (-1) (-1) 0 6 2 5 1 0 0 (by
    convert h 3 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  simp only [one_mul, neg_mul, zero_mul] at d5 d3 d4 d6
  exact Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j h => T24.ViewGen.s24_sep i j (Ne.symm h))
    (edge_25346_34_2m_at05m1m_lex F hF5 hF6 hF7 hF8 hR0 hR1_0 hR1_1 hR3 hR4 d5 d3 d4 d6)

-- Instance 1: 04625/62/5+@05-3-1+ (3 levels)
theorem edge_04625_62_5p_at05m3m1p_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hR0 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0))
    (hR1 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0))
    (hR4 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 5) (x 2 - x 6) (x 3 - x 0))
    (hD0 : LexPos3 (-⟪x 0 - x 5, x 5 - x 0⟫) (-⟪x 0 - x 5, x 3 - x 0⟫) ⟪x 0 - x 5, x 1 - x 0⟫)
    (hD4 : LexPos3 (-⟪x 4 - x 5, x 5 - x 0⟫) (-⟪x 4 - x 5, x 3 - x 0⟫) ⟪x 4 - x 5, x 1 - x 0⟫)
    (hD6 : LexPos3 (-⟪x 6 - x 5, x 5 - x 0⟫) (-⟪x 6 - x 5, x 3 - x 0⟫) ⟪x 6 - x 5, x 1 - x 0⟫)
    (hD2 : LexPos3 ⟪x 2 - x 5, x 5 - x 0⟫ ⟪x 2 - x 5, x 3 - x 0⟫ (-⟪x 2 - x 5, x 1 - x 0⟫)) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfC_edge_04625_62_5p_at05m3m1p := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_04625_62_5p_at05m3m1p tfP_edge_04625_62_5p_at05m3m1p := by decide
  refine edgeInst_splitAny_lex F 0 5 3 1 (-1) (-1) 1 (by norm_num) tfC_edge_04625_62_5p_at05m3m1p hinj
    tfP_edge_04625_62_5p_at05m3m1p hcyc ?_ 2 4 (by decide) (by decide)
    (1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_04625_62_5p_at05m3m1p tfR_edge_04625_62_5p_at05m3m1p (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      have c0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      have c0 : ⟪F.N 1, x 5 - x 0⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      have c0 : ⟪F.N 2, x 5 - x 0⟫ = 0 := tf_N_zero F 2 (by decide) (by decide)
      have c1 : ⟪F.N 2, x 3 - x 0⟫ < 0 := tf_N_neg F 2 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      have c0 : ⟪F.N 3, x 5 - x 0⟫ = 0 := tf_N_zero F 3 (by decide) (by decide)
      have c1 : ⟪F.N 3, x 3 - x 0⟫ = 0 := tf_N_zero F 3 (by decide) (by decide)
      have c2 : ⟪F.N 3, x 1 - x 0⟫ < 0 := tf_N_neg F 3 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, (by linarith)⟩))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      have c0 : ⟪F.N 4, x 5 - x 0⟫ < 0 := tf_N_neg F 4 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      exact tf_lex3 (Or.inl (by linarith [hF5]))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      have c0 : 0 < ⟪F.N 6, x 5 - x 0⟫ := tf_N_pos F 6 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      exact tf_lex3 (Or.inl (by linarith [hF7]))
    · simp [tfP_edge_04625_62_5p_at05m3m1p]
      exact tf_lex3 (Or.inl (by linarith [hF8]))
  · intro j hj
    fin_cases j
    · simpa [tfC_edge_04625_62_5p_at05m3m1p, tfD_edge_04625_62_5p_at05m3m1p] using hD0
    · simpa [tfC_edge_04625_62_5p_at05m3m1p, tfD_edge_04625_62_5p_at05m3m1p] using hD4
    · simpa [tfC_edge_04625_62_5p_at05m3m1p, tfD_edge_04625_62_5p_at05m3m1p] using hD6
    · simpa [tfC_edge_04625_62_5p_at05m3m1p, tfD_edge_04625_62_5p_at05m3m1p] using hD2
    · exact absurd rfl hj
  · intro i hi
    fin_cases i
    · show LexPos3 (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 4 - x 0) (x 2 - x 6) (x 3 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 4 - x 0) (x 2 - x 6) (x 1 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR0]))
    · show LexPos3 (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 6 - x 4) (x 2 - x 6) (x 3 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 4) (x 2 - x 6) (x 1 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR1]))
    · exact absurd rfl hi
    · show LexPos3 (((-1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0)))) (((-1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 5 - x 2) (x 2 - x 6) (x 3 - x 0)))) (((-1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 2 - x 6) (x 1 - x 0))))
      exact tf_lex3 (Or.inl (by push_cast; linarith [hR3]))
    · show LexPos3 (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 0 - x 5) (x 2 - x 6) (x 5 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 0 - x 5) (x 2 - x 6) (x 3 - x 0)))) (((1:ℤ):ℝ) * ((1 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 0 - x 5) (x 2 - x 6) (x 1 - x 0))))
      have hz0 : det3 (x 0 - x 5) (x 2 - x 6) (x 5 - x 0) = 0 := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [hz0]; ring, (by push_cast; linarith [hR4])⟩))

theorem edgeLeaf_04625_62_5p_at05m3m1p_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v p q r : Fin 7)
    (hE : (frameE x v p q r).det ≠ 0)
    (hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hR0 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0))
    (hR1 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0))
    (hR4 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 5) (x 2 - x 6) (x 3 - x 0))
    (h : ∀ o : Fin 4, LexPosL (fun l : Fin 3 => pairG (frameGram x v p q r)
      (symOuter (fun k => ((rowS 1 o * lvG 1 l : ℤ) : ℝ) * (frameY x v p q r (rowJ 1 o) k - frameY x v p q r (rowC 1 o) k))
                (fun k => frameY x v p q r (lvB 1 l) k - frameY x v p q r 0 k)))) :
    IsRupert (univ.image x) := by
  have d0 := lexRow_of_pairG v p q r hE (-1) (-1) 1 0 5 5 3 1 0 (by
    convert h 0 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d4 := lexRow_of_pairG v p q r hE (-1) (-1) 1 4 5 5 3 1 0 (by
    convert h 1 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d6 := lexRow_of_pairG v p q r hE (-1) (-1) 1 6 5 5 3 1 0 (by
    convert h 2 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d2 := lexRow_of_pairG v p q r hE 1 1 (-1) 2 5 5 3 1 0 (by
    convert h 3 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  simp only [one_mul, neg_mul] at d0 d4 d6 d2
  exact Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j h => T24.ViewGen.s24_sep i j (Ne.symm h))
    (edge_04625_62_5p_at05m3m1p_lex F hF5 hF7 hF8 hR0 hR1 hR3 hR4 d0 d4 d6 d2)

-- Instance 2: 04625/50/2-@05+4+6- (3 levels)
theorem edge_04625_50_2m_at05p4p6m_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hR0 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 0 - x 5) (x 6 - x 0))
    (hR1 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 0 - x 5) (x 4 - x 0))
    (hR2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 0))
    (hR3 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 0 - x 5) (x 4 - x 0))
    (hD0 : LexPos3 (-⟪x 0 - x 2, x 5 - x 0⟫) (-⟪x 0 - x 2, x 4 - x 0⟫) ⟪x 0 - x 2, x 6 - x 0⟫)
    (hD4 : LexPos3 (-⟪x 4 - x 2, x 5 - x 0⟫) (-⟪x 4 - x 2, x 4 - x 0⟫) ⟪x 4 - x 2, x 6 - x 0⟫)
    (hD6 : LexPos3 (-⟪x 6 - x 2, x 5 - x 0⟫) (-⟪x 6 - x 2, x 4 - x 0⟫) ⟪x 6 - x 2, x 6 - x 0⟫)
    (hD5 : LexPos3 ⟪x 5 - x 2, x 5 - x 0⟫ ⟪x 5 - x 2, x 4 - x 0⟫ (-⟪x 5 - x 2, x 6 - x 0⟫)) :
    Gen.SplitAny F := by
  have hinj : Function.Injective tfC_edge_04625_50_2m_at05p4p6m := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have hcyc : S0xCycOK s0x_S24 tfC_edge_04625_50_2m_at05p4p6m tfP_edge_04625_50_2m_at05p4p6m := by decide
  refine edgeInst_splitAny_lex F 0 5 4 6 1 1 (-1) (by norm_num) tfC_edge_04625_50_2m_at05p4p6m hinj
    tfP_edge_04625_50_2m_at05p4p6m hcyc ?_ 4 3 (by decide) (by decide)
    ((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    tfD_edge_04625_50_2m_at05p4p6m tfR_edge_04625_50_2m_at05p4p6m (by decide) ?_ ?_
  · intro t
    fin_cases t
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      have c0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := tf_N_neg F 0 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      have c0 : ⟪F.N 1, x 5 - x 0⟫ < 0 := tf_N_neg F 1 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      have c0 : ⟪F.N 2, x 5 - x 0⟫ = 0 := tf_N_zero F 2 (by decide) (by decide)
      have c1 : ⟪F.N 2, x 4 - x 0⟫ < 0 := tf_N_neg F 2 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inl ⟨by linarith, (by linarith)⟩))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      have c0 : ⟪F.N 3, x 5 - x 0⟫ = 0 := tf_N_zero F 3 (by decide) (by decide)
      have c1 : ⟪F.N 3, x 4 - x 0⟫ = 0 := tf_N_zero F 3 (by decide) (by decide)
      have c2 : ⟪F.N 3, x 6 - x 0⟫ < 0 := tf_N_neg F 3 (by decide) (by decide)
      exact tf_lex3 (Or.inr (Or.inr ⟨by linarith, by linarith, (by linarith)⟩))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      have c0 : ⟪F.N 4, x 5 - x 0⟫ < 0 := tf_N_neg F 4 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      exact tf_lex3 (Or.inl (by linarith [hF5]))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      have c0 : 0 < ⟪F.N 6, x 5 - x 0⟫ := tf_N_pos F 6 (by decide) (by decide)
      exact tf_lex3 (Or.inl (by linarith))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      exact tf_lex3 (Or.inl (by linarith [hF7]))
    · simp [tfP_edge_04625_50_2m_at05p4p6m]
      exact tf_lex3 (Or.inl (by linarith [hF8]))
  · intro j hj
    fin_cases j
    · simpa [tfC_edge_04625_50_2m_at05p4p6m, tfD_edge_04625_50_2m_at05p4p6m] using hD0
    · simpa [tfC_edge_04625_50_2m_at05p4p6m, tfD_edge_04625_50_2m_at05p4p6m] using hD4
    · simpa [tfC_edge_04625_50_2m_at05p4p6m, tfD_edge_04625_50_2m_at05p4p6m] using hD6
    · exact absurd rfl hj
    · simpa [tfC_edge_04625_50_2m_at05p4p6m, tfD_edge_04625_50_2m_at05p4p6m] using hD5
  · intro i hi
    fin_cases i
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 4 - x 0) (x 0 - x 5) (x 5 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 4 - x 0) (x 0 - x 5) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 4 - x 0) (x 0 - x 5) (x 6 - x 0))))
      have hz0 : det3 (x 4 - x 0) (x 0 - x 5) (x 5 - x 0) = 0 := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      have hz1 : det3 (x 4 - x 0) (x 0 - x 5) (x 4 - x 0) = 0 := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      exact tf_lex3 (Or.inr (Or.inr ⟨by rw [hz0]; ring, by rw [hz1]; ring, (by push_cast; linarith [hR0])⟩))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 4) (x 0 - x 5) (x 5 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 6 - x 4) (x 0 - x 5) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 6 - x 4) (x 0 - x 5) (x 6 - x 0))))
      have hz0 : det3 (x 6 - x 4) (x 0 - x 5) (x 5 - x 0) = 0 := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [hz0]; ring, (by push_cast; linarith [hR1])⟩))
    · show LexPos3 (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 2 - x 6) (x 0 - x 5) (x 5 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 0)))) (((-1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 2 - x 6) (x 0 - x 5) (x 6 - x 0))))
      have hz0 : det3 (x 2 - x 6) (x 0 - x 5) (x 5 - x 0) = 0 := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [hz0]; ring, (by push_cast; linarith [hR2])⟩))
    · show LexPos3 (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 0 - x 5) (x 5 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * (1 * det3 (x 5 - x 2) (x 0 - x 5) (x 4 - x 0)))) (((1:ℤ):ℝ) * (((-1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) * ((-1) * det3 (x 5 - x 2) (x 0 - x 5) (x 6 - x 0))))
      have hz0 : det3 (x 5 - x 2) (x 0 - x 5) (x 5 - x 0) = 0 := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      exact tf_lex3 (Or.inr (Or.inl ⟨by rw [hz0]; ring, (by push_cast; linarith [hR3])⟩))
    · exact absurd rfl hi

theorem edgeLeaf_04625_50_2m_at05p4p6m_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v p q r : Fin 7)
    (hE : (frameE x v p q r).det ≠ 0)
    (hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫)
    (hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫)
    (hR0 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 0 - x 5) (x 6 - x 0))
    (hR1 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 0 - x 5) (x 4 - x 0))
    (hR2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 0))
    (hR3 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 0 - x 5) (x 4 - x 0))
    (h : ∀ o : Fin 4, LexPosL (fun l : Fin 3 => pairG (frameGram x v p q r)
      (symOuter (fun k => ((rowS 2 o * lvG 2 l : ℤ) : ℝ) * (frameY x v p q r (rowJ 2 o) k - frameY x v p q r (rowC 2 o) k))
                (fun k => frameY x v p q r (lvB 2 l) k - frameY x v p q r 0 k)))) :
    IsRupert (univ.image x) := by
  have d0 := lexRow_of_pairG v p q r hE (-1) (-1) 1 0 2 5 4 6 0 (by
    convert h 0 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d4 := lexRow_of_pairG v p q r hE (-1) (-1) 1 4 2 5 4 6 0 (by
    convert h 1 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d6 := lexRow_of_pairG v p q r hE (-1) (-1) 1 6 2 5 4 6 0 (by
    convert h 2 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  have d5 := lexRow_of_pairG v p q r hE 1 1 (-1) 5 2 5 4 6 0 (by
    convert h 3 using 1; ext l; fin_cases l <;> simp [rowS, rowJ, rowC, lvB, lvG])
  simp only [one_mul, neg_mul] at d0 d4 d6 d5
  exact Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j h => T24.ViewGen.s24_sep i j (Ne.symm h))
    (edge_04625_50_2m_at05p4p6m_lex F hF5 hF7 hF8 hR0 hR1 hR2 hR3 d0 d4 d6 d5)

/-! ### Shape geometry at k00632 (`Yd`) -/

def detQ (u v w : Fin 3 → ℚ) : ℚ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

private theorem detQ_cast (u v w : Fin 3 → ℚ) :
    (Matrix.of ![(fun c => (u c : ℝ)), (fun c => (v c : ℝ)), (fun c => (w c : ℝ))]).det =
      (detQ u v w : ℝ) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, detQ]
  push_cast
  ring

section frame
variable {x : Fin 7 → ℝ³}

theorem det_ne (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : (frameE x 1 0 2 6).det ≠ 0 := by
  intro h
  have h0 := hY 0
  have : (frameE x 1 0 2 6)⁻¹ = 0 := by
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h)]
  rw [frameY, this, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 0
  norm_num [Yd, YQ] at h1

theorem sub_emb (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) (i j : Fin 7) :
    x i - x j = emb (frameE x 1 0 2 6) (Yd i - Yd j) := by
  rw [← hY i, ← hY j]
  rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
  simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub]
  abel

theorem det3_Yd (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i)
    (a b c d e f : Fin 7) :
    Minimality.det3 (x a - x b) (x c - x d) (x e - x f) =
      (frameE x 1 0 2 6).det *
        (detQ (fun k => YQ a k - YQ b k) (fun k => YQ c k - YQ d k) (fun k => YQ e k - YQ f k) : ℝ) := by
  rw [sub_emb hE hY a b, sub_emb hE hY c d, sub_emb hE hY e f, det3_emb]
  congr 1
  have hu : Yd a - Yd b = fun k => ((YQ a k - YQ b k : ℚ) : ℝ) := by
    ext k; simp [Yd]
  have hv : Yd c - Yd d = fun k => ((YQ c k - YQ d k : ℚ) : ℝ) := by
    ext k; simp [Yd]
  have hw : Yd e - Yd f = fun k => ((YQ e k - YQ f k : ℚ) : ℝ) := by
    ext k; simp [Yd]
  rw [hu, hv, hw, detQ_cast]

theorem aff (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) = F.f t (x 1) + Yd i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yd i 1 * (F.f t (x 2) - F.f t (x 1)) + Yd i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have e1 : x i - x 1 = (Yd i 0) • (x 0 - x 1) + (Yd i 1) • (x 2 - x 1) + (Yd i 2) • (x 6 - x 1) := by
    have := sub_emb hE hY i 1
    rw [this]
    have h1 : Yd 1 = 0 := by ext c; fin_cases c <;> simp [Yd, YQ]
    ext c
    simp [emb, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE]
    ring
  have key : F.f t (x i) - F.f t (x 1) = ⟪F.N t, x i - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k0 : F.f t (x 0) - F.f t (x 1) = ⟪F.N t, x 0 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k2 : F.f t (x 2) - F.f t (x 1) = ⟪F.N t, x 2 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k6 : F.f t (x 6) - F.f t (x 1) = ⟪F.N t, x 6 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  rw [e1] at key
  simp only [inner_add_right, inner_smul_right] at key
  rw [← k0, ← k2, ← k6] at key
  linarith

theorem fz (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) : F.f t (x i) = 0 :=
  F.zero t i h
theorem fn (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S24 t) : F.f t (x i) < 0 :=
  F.neg t i h

theorem sgn5 (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 > ⟪F.N 5, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have a5 := aff F hE hY 5 5
  have z1 := fz F 5 1 (by decide); have z2 := fz F 5 2 (by decide); have z6 := fz F 5 6 (by decide)
  have n0 := fn F 5 0 (by decide)
  have hy0 : (1 : ℝ) < Yd 5 0 := by simp only [Yd]; exact_mod_cast (by decide +kernel : (1 : ℚ) < YQ 5 0)
  simp only [z1, z2, z6, sub_zero, zero_add, mul_zero, add_zero] at a5
  nlinarith

theorem sgn6 (F : S0xFac 9 s0x_S24 x) (_hE : (frameE x 1 0 2 6).det ≠ 0)
    (_hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have z2 := fz F 6 2 (by decide); have z5 := fz F 6 5 (by decide); have n0 := fn F 6 0 (by decide)
  linarith

theorem sgn7 (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have a5 := aff F hE hY 7 5
  have a3 := aff F hE hY 7 3
  have z2 := fz F 7 2 (by decide); have z6 := fz F 7 6 (by decide); have z3 := fz F 7 3 (by decide)
  have n0 := fn F 7 0 (by decide); have n1 := fn F 7 1 (by decide)
  set c3 : ℝ := 1 - Yd 3 0 - Yd 3 1 - Yd 3 2
  set c5 : ℝ := 1 - Yd 5 0 - Yd 5 1 - Yd 5 2
  have hc3 : c3 < 0 := by
    simp only [c3, Yd]; exact_mod_cast (by decide +kernel : 1 - YQ 3 0 - YQ 3 1 - YQ 3 2 < (0 : ℚ))
  have hcoef : (0 : ℝ) < c3 * (Yd 5 0 - 1) - c5 * Yd 3 0 := by
    simp only [c3, c5, Yd]; exact_mod_cast (by decide +kernel :
      (0 : ℚ) < (1 - YQ 3 0 - YQ 3 1 - YQ 3 2) * (YQ 5 0 - 1) -
        (1 - YQ 5 0 - YQ 5 1 - YQ 5 2) * YQ 3 0)
  simp only [z2, z6] at a3 a5
  simp only [z3] at a3
  have h1 : c3 * F.f 7 (x 1) = -Yd 3 0 * F.f 7 (x 0) := by simp only [c3]; linarith
  have h2 : c3 * (F.f 7 (x 5) - F.f 7 (x 0)) = (c3 * (Yd 5 0 - 1) - c5 * Yd 3 0) * F.f 7 (x 0) := by
    calc c3 * (F.f 7 (x 5) - F.f 7 (x 0))
        = c5 * (c3 * F.f 7 (x 1)) + c3 * (Yd 5 0 - 1) * F.f 7 (x 0) := by
            simp only [c5]; rw [a5]; ring
      _ = _ := by rw [h1]; ring
  nlinarith

theorem sgn8 (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have a5 := aff F hE hY 8 5
  have a3 := aff F hE hY 8 3
  have a4 := aff F hE hY 8 4
  have z3 := fz F 8 3 (by decide); have z4 := fz F 8 4 (by decide); have z6 := fz F 8 6 (by decide)
  have n0 := fn F 8 0 (by decide); have n1 := fn F 8 1 (by decide); have n2 := fn F 8 2 (by decide)
  -- Express `F.f 8 (x 5)` as a linear combination of `F.f 8 (x 0)`, `F.f 8 (x 1)`, `F.f 8 (x 2)`
  -- by `aff` for `t = 8` at `i = 3, 4, 5` (since `f(x 6) = 0`):
  -- Use `c0, c1, c2` weights from `YQ`? Better: `det3` / linear algebra on `F.f 8` directly!
  -- Actually `F.f 8 (x 5) - F.f 8 (x 0)` has `0 < ⟪F.N 8, x 5 - x 0⟫`:
  -- In `YQ`, let's check the affine coefficients of `x 5 - x 0` in terms of `x 3 - x 6, x 4 - x 6, x 1 - x 6`!
  -- Even simpler: `x 5 - x 0` has `x 5` on `0345`,Wait: `x 5 - x 0 = al (x 3 - x 0) + be (x 4 - x 0)`? NO! `x 0` is NOT in facet 8 (`{3, 4, 6}`)!
  -- Rather, `aff` at `3, 4, 5`:
  -- `0 = (1 - a3 - b3 - c3) f1 + a3 f0 + b3 f2`
  -- `0 = (1 - a4 - b4 - c4) f1 + a4 f0 + b4 f2`
  -- `f5 = (1 - a5 - b5 - c5) f1 + a5 f0 + b5 f2`
  -- Eliminate `f1` and `f2` (using `a3, a4`): `d = b3 * (1 - a4 - b4 - c4) - b4 * (1 - a3 - b3 - c3)`!
  simp only [z6] at a3 a4 a5
  simp only [z3] at a3
  simp only [z4] at a4
  set c3 : ℝ := 1 - Yd 3 0 - Yd 3 1 - Yd 3 2
  set c4 : ℝ := 1 - Yd 4 0 - Yd 4 1 - Yd 4 2
  set c5 : ℝ := 1 - Yd 5 0 - Yd 5 1 - Yd 5 2
  have e3 : c3 * F.f 8 (x 1) + Yd 3 0 * F.f 8 (x 0) + Yd 3 1 * F.f 8 (x 2) = 0 := by
    simp only [c3]; linarith
  have e4 : c4 * F.f 8 (x 1) + Yd 4 0 * F.f 8 (x 0) + Yd 4 1 * F.f 8 (x 2) = 0 := by
    simp only [c4]; linarith
  have e5 : F.f 8 (x 5) = c5 * F.f 8 (x 1) + Yd 5 0 * F.f 8 (x 0) + Yd 5 1 * F.f 8 (x 2) := by
    simp only [c5]; linarith
  -- Solve `e3, e4` for `D * F.f 8 (x 1)` and `D * F.f 8 (x 2)` where `D = c3 * Yd 4 1 - c4 * Yd 3 1`
  set D : ℝ := c3 * Yd 4 1 - c4 * Yd 3 1
  have hD : 0 < D := by
    simp only [D, c3, c4, Yd]
    exact_mod_cast (by decide +kernel :
      (0 : ℚ) < (1 - YQ 3 0 - YQ 3 1 - YQ 3 2) * YQ 4 1 - (1 - YQ 4 0 - YQ 4 1 - YQ 4 2) * YQ 3 1)
  have hf1 : D * F.f 8 (x 1) = (Yd 4 0 * Yd 3 1 - Yd 3 0 * Yd 4 1) * F.f 8 (x 0) := by
    have := congr_arg (· * Yd 4 1) e3
    have := congr_arg (· * Yd 3 1) e4
    linarith
  have hf2 : D * F.f 8 (x 2) = (c4 * Yd 3 0 - c3 * Yd 4 0) * F.f 8 (x 0) := by
    have := congr_arg (· * c4) e3
    have := congr_arg (· * c3) e4
    linarith
  have hK : D * (F.f 8 (x 5) - F.f 8 (x 0)) =
      (c5 * (Yd 4 0 * Yd 3 1 - Yd 3 0 * Yd 4 1) + Yd 5 1 * (c4 * Yd 3 0 - c3 * Yd 4 0) +
        (Yd 5 0 - 1) * D) * F.f 8 (x 0) := by
    calc D * (F.f 8 (x 5) - F.f 8 (x 0))
        = c5 * (D * F.f 8 (x 1)) + Yd 5 1 * (D * F.f 8 (x 2)) + (Yd 5 0 - 1) * D * F.f 8 (x 0) := by
            rw [e5]; ring
      _ = _ := by rw [hf1, hf2]; ring
  have hcoef : c5 * (Yd 4 0 * Yd 3 1 - Yd 3 0 * Yd 4 1) +
      Yd 5 1 * (c4 * Yd 3 0 - c3 * Yd 4 0) + (Yd 5 0 - 1) * D < 0 := by
    simp only [D, c3, c4, c5, Yd]
    exact_mod_cast (by decide +kernel :
      (1 - YQ 5 0 - YQ 5 1 - YQ 5 2) * (YQ 4 0 * YQ 3 1 - YQ 3 0 * YQ 4 1) +
        YQ 5 1 * ((1 - YQ 4 0 - YQ 4 1 - YQ 4 2) * YQ 3 0 - (1 - YQ 3 0 - YQ 3 1 - YQ 3 2) * YQ 4 0) +
        (YQ 5 0 - 1) * ((1 - YQ 3 0 - YQ 3 1 - YQ 3 2) * YQ 4 1 - (1 - YQ 4 0 - YQ 4 1 - YQ 4 2) * YQ 3 1) < (0 : ℚ))
  -- `0 < D`, `hcoef < 0`, `F.f 8 (x 0) < 0` => `0 < D * (F.f 8 (x 5) - F.f 8 (x 0))` => `0 < F.f 8 (x 5) - F.f 8 (x 0)`
  nlinarith

theorem sgnR0 (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) :
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 4 - x 3) (x 5 - x 0)) ∧
    (det3 (x 3 - x 5) (x 4 - x 3) (x 5 - x 0) = 0) ∧
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 4 - x 3) (x 1 - x 0)) ∧
    (0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 4 - x 3) (x 5 - x 0)) ∧
    (0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 6) (x 4 - x 3) (x 5 - x 0)) := by
  have hd2 : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  have hJ : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = (frameE x 1 0 2 6).det := by
    rw [det3_Yd hE hY]; have : detQ (fun k => YQ 0 k - YQ 1 k) (fun k => YQ 2 k - YQ 1 k)
      (fun k => YQ 6 k - YQ 1 k) = 1 := by decide +kernel
    rw [this]; simp
  rw [hJ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 5 k - YQ 2 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 5 k - YQ 2 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 3 k - YQ 5 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) = 0 := by decide +kernel
    rw [hq]; simp
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 3 k - YQ 5 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 1 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 3 k - YQ 5 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 1 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : 0 < detQ (fun k => YQ 6 k - YQ 4 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) := by decide +kernel
    have hr : (0 : ℝ) < detQ (fun k => YQ 6 k - YQ 4 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : 0 < detQ (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) := by decide +kernel
    have hr : (0 : ℝ) < detQ (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 4 k - YQ 3 k) (fun k => YQ 5 k - YQ 0 k) := by exact_mod_cast hq
    nlinarith

theorem sgnR1 (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) :
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0)) ∧
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0)) ∧
    (0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0)) ∧
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 5) (x 2 - x 6) (x 3 - x 0)) := by
  have hd2 : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  have hJ : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = (frameE x 1 0 2 6).det := by
    rw [det3_Yd hE hY]; have : detQ (fun k => YQ 0 k - YQ 1 k) (fun k => YQ 2 k - YQ 1 k)
      (fun k => YQ 6 k - YQ 1 k) = 1 := by decide +kernel
    rw [this]; simp
  rw [hJ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 4 k - YQ 0 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 5 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 4 k - YQ 0 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 5 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 6 k - YQ 4 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 5 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 6 k - YQ 4 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 5 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : 0 < detQ (fun k => YQ 5 k - YQ 2 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 5 k - YQ 0 k) := by decide +kernel
    have hr : (0 : ℝ) < detQ (fun k => YQ 5 k - YQ 2 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 5 k - YQ 0 k) := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 3 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 3 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith

theorem sgnR2 (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) :
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 0 - x 5) (x 6 - x 0)) ∧
    (0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 0 - x 5) (x 4 - x 0)) ∧
    (0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 0)) ∧
    (0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 0 - x 5) (x 4 - x 0)) := by
  have hd2 : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  have hJ : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = (frameE x 1 0 2 6).det := by
    rw [det3_Yd hE hY]; have : detQ (fun k => YQ 0 k - YQ 1 k) (fun k => YQ 2 k - YQ 1 k)
      (fun k => YQ 6 k - YQ 1 k) = 1 := by decide +kernel
    rw [this]; simp
  rw [hJ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 4 k - YQ 0 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 6 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 4 k - YQ 0 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 6 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : 0 < detQ (fun k => YQ 6 k - YQ 4 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 4 k - YQ 0 k) := by decide +kernel
    have hr : (0 : ℝ) < detQ (fun k => YQ 6 k - YQ 4 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 4 k - YQ 0 k) := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : 0 < detQ (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 4 k - YQ 0 k) := by decide +kernel
    have hr : (0 : ℝ) < detQ (fun k => YQ 2 k - YQ 6 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 4 k - YQ 0 k) := by exact_mod_cast hq
    nlinarith
  · rw [det3_Yd hE hY]
    have hq : detQ (fun k => YQ 5 k - YQ 2 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 4 k - YQ 0 k) < 0 := by decide +kernel
    have hr : (detQ (fun k => YQ 5 k - YQ 2 k) (fun k => YQ 0 k - YQ 5 k) (fun k => YQ 4 k - YQ 0 k) : ℝ) < 0 := by exact_mod_cast hq
    nlinarith

end frame

/-! ### 16 Pivot leaves via kernel-Q checker -/

def cA : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem cA_inj : Function.Injective cA := by decide
def qA : Fin 3 → ℚ := ![302364232118283860672154316631258146879894754503123045261876015242485,
  297041838570114799063975811303345250684725421691617362222711360382905,
  -11205675369205515402895040845721407877434899462810310190070711062176128]

def cB : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem cB_inj : Function.Injective cB := by decide
def qB : Fin 3 → ℚ := ![-89322059630436328587368530487853387269893375950560458944570,
  79952704497386003504881323426301010023391363779548081039581,
  -85414222186301115660135483968844201406826716920626602834968]

def cC : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
theorem cC_inj : Function.Injective cC := by decide
def qC : Fin 3 → ℚ := ![891085034343743325328307503716825902169146680,
  101864063063944360749783931828958650240221861,
  6920233403349910255997792689861628456294712]

def cD : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
theorem cD_inj : Function.Injective cD := by decide
def qD : Fin 3 → ℚ := ![5776091820558423640589814844059622742529476645317763781320,
  9848921527968611146731465974311334829517553259300148603739,
  462835151048363256935603590520865003722556427433357260488]

def cE : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
theorem cE_inj : Function.Injective cE := by decide
def qE : Fin 3 → ℚ := ![4157576397590895699909549121394395370140869565278227935454848470895960,
  19801796837589517409634664240672034876388227699660360542158645381617,
  260505039982429282585852684628550778628954716140725819525783096658264]

def cF : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
theorem cF_inj : Function.Injective cF := by decide
def qF : Fin 3 → ℚ := ![-225671668388941721479518920571978362305669914209019785927045412687880,
  -12303531513816503351357892097773205856272384903105826535188975936144851,
  -939762473256029704845238589138682219848387321373860476577349289974792]

def PivQOK (k : ℕ) [NeZero k] (cyc : ZMod k → Fin 7) (ρ σ q0 : Fin 3 → ℚ) : Prop :=
  (∀ i : ZMod k, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
    0 ≤ detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ w c - YQ (cyc i) c) ρ ∧
    0 < detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ w c - YQ (cyc i) c) q0) ∧
  (∀ i : ZMod k,
    0 ≤ detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ (cyc (i + 2)) c - YQ (cyc i) c) σ ∧
    0 < detQ (fun c => YQ (cyc (i + 1)) c - YQ (cyc i) c) (fun c => YQ (cyc (i + 2)) c - YQ (cyc i) c) q0)

instance (k : ℕ) [NeZero k] (cyc : ZMod k → Fin 7) (ρ σ q0 : Fin 3 → ℚ) :
    Decidable (PivQOK k cyc ρ σ q0) := by
  unfold PivQOK; infer_instance

private theorem piv_of_Q {x : Fin 7 → ℝ³} (hinj : Function.Injective x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : frameY x 1 0 2 6 = Yd) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7)
    (hcyc : Function.Injective cyc) (t : Fin 16) (q0 : Fin 3 → ℚ)
    (hQ : PivQOK k cyc (rhoQ t) (sigQ t) q0)
    (h : 0 < pairG (frameGram x 1 0 2 6) (Cm t)) : IsRupert (univ.image x) := by
  refine pivLeaf_poly x 1 0 2 6 hE hinj hk cyc hcyc (rho t) (sig t) (fun c => (q0 c : ℝ)) (fun c => (q0 c : ℝ))
    (fun i w h1 h2 => ?_) (fun i w h1 h2 => ?_) (fun i => ?_) (fun i => ?_) h
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [hYd, hYd]
    have : rho t = fun c => (rhoQ t c : ℝ) := rfl
    rw [this, detQ_cast]
    exact_mod_cast (hQ.1 i w h1 h2).1
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [hYd, hYd, detQ_cast]
    exact_mod_cast (hQ.1 i w h1 h2).2
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [omega, hYd, hYd]
    have : sig t = fun c => (sigQ t c : ℝ) := rfl
    rw [this, detQ_cast]
    exact_mod_cast (hQ.2 i).1
  · rw [hY]
    have hYd : ∀ a b, Yd a - Yd b = fun c => ((YQ a c - YQ b c : ℚ) : ℝ) := fun a b => by
      ext c; simp [Yd]
    rw [omega, hYd, hYd, detQ_cast]
    exact_mod_cast (hQ.2 i).2

theorem pivQ_0 : PivQOK 4 cA (rhoQ 0) (sigQ 0) qA := by decide +kernel
theorem pivQ_1 : PivQOK 5 cB (rhoQ 1) (sigQ 1) qB := by decide +kernel
theorem pivQ_2 : PivQOK 5 cB (rhoQ 2) (sigQ 2) qB := by decide +kernel
theorem pivQ_3 : PivQOK 5 cB (rhoQ 3) (sigQ 3) qB := by decide +kernel
theorem pivQ_4 : PivQOK 4 cC (rhoQ 4) (sigQ 4) qC := by decide +kernel
theorem pivQ_5 : PivQOK 4 cD (rhoQ 5) (sigQ 5) qD := by decide +kernel
theorem pivQ_6 : PivQOK 4 cD (rhoQ 6) (sigQ 6) qD := by decide +kernel
theorem pivQ_7 : PivQOK 4 cD (rhoQ 7) (sigQ 7) qD := by decide +kernel
theorem pivQ_8 : PivQOK 4 cD (rhoQ 8) (sigQ 8) qD := by decide +kernel
theorem pivQ_9 : PivQOK 4 cD (rhoQ 9) (sigQ 9) qD := by decide +kernel
theorem pivQ_10 : PivQOK 4 cD (rhoQ 10) (sigQ 10) qD := by decide +kernel
theorem pivQ_11 : PivQOK 4 cE (rhoQ 11) (sigQ 11) qE := by decide +kernel
theorem pivQ_12 : PivQOK 4 cE (rhoQ 12) (sigQ 12) qE := by decide +kernel
theorem pivQ_13 : PivQOK 4 cE (rhoQ 13) (sigQ 13) qE := by decide +kernel
theorem pivQ_14 : PivQOK 5 cF (rhoQ 14) (sigQ 14) qF := by decide +kernel
theorem pivQ_15 : PivQOK 5 cF (rhoQ 15) (sigQ 15) qF := by decide +kernel

/-! ### The closed per-shape theorem -/

/-- **Closed per-shape theorem (type 24, OB1 tie core shape k00632).**  Every solid `x` of
type-24 facet structure whose corner frame `(1, 0, 2, 6)` has frame coordinates `Yd` and
nonpositive off-diagonal frame Gram entries (an OB1 metric) is Rupert. -/
theorem k632_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) : IsRupert (univ.image x) := by
  have hE := det_ne hY
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hYf : frameY x 1 0 2 6 = Yd := funext hY
  have hF5 := sgn5 F hE hY
  have hF6 := sgn6 F hE hY
  have hF7 := sgn7 F hE hY
  have hF8 := sgn8 F hE hY
  have hpiv : ∀ t : Fin 16, 0 < pairG (frameGram x 1 0 2 6) (Cm t) → IsRupert (univ.image x) := by
    intro t
    fin_cases t
    · exact piv_of_Q hinj hE hYf (by norm_num) cA cA_inj 0 qA pivQ_0
    · exact piv_of_Q hinj hE hYf (by norm_num) cB cB_inj 1 qB pivQ_1
    · exact piv_of_Q hinj hE hYf (by norm_num) cB cB_inj 2 qB pivQ_2
    · exact piv_of_Q hinj hE hYf (by norm_num) cB cB_inj 3 qB pivQ_3
    · exact piv_of_Q hinj hE hYf (by norm_num) cC cC_inj 4 qC pivQ_4
    · exact piv_of_Q hinj hE hYf (by norm_num) cD cD_inj 5 qD pivQ_5
    · exact piv_of_Q hinj hE hYf (by norm_num) cD cD_inj 6 qD pivQ_6
    · exact piv_of_Q hinj hE hYf (by norm_num) cD cD_inj 7 qD pivQ_7
    · exact piv_of_Q hinj hE hYf (by norm_num) cD cD_inj 8 qD pivQ_8
    · exact piv_of_Q hinj hE hYf (by norm_num) cD cD_inj 9 qD pivQ_9
    · exact piv_of_Q hinj hE hYf (by norm_num) cD cD_inj 10 qD pivQ_10
    · exact piv_of_Q hinj hE hYf (by norm_num) cE cE_inj 11 qE pivQ_11
    · exact piv_of_Q hinj hE hYf (by norm_num) cE cE_inj 12 qE pivQ_12
    · exact piv_of_Q hinj hE hYf (by norm_num) cE cE_inj 13 qE pivQ_13
    · exact piv_of_Q hinj hE hYf (by norm_num) cF cF_inj 14 qF pivQ_14
    · exact piv_of_Q hinj hE hYf (by norm_num) cF cF_inj 15 qF pivQ_15
  have hleaf : ∀ j : Fin 3, (∀ o : Fin 4, LexPosL fun l : Fin 3 =>
      pairG (frameGram x 1 0 2 6) (Mm j o l)) → IsRupert (univ.image x) := by
    intro j h
    fin_cases j
    · obtain ⟨r0, r10, r11, r3, r4⟩ := sgnR0 hE hY
      refine edgeLeaf_25346_34_2m_at05m1m_lex F 1 0 2 6 hE hF5 hF6 hF7 hF8 r0 r10 r11 r3 r4 fun o => ?_
      have h0 : LexPosL fun l => pairG (frameGram x 1 0 2 6) (Mm 0 o l) := h o
      convert h0 using 1; ext l
      simp only [Mm, uR, wR, hYf, CoverCell.symOuter, CoverOB1.symOuter, pairG]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    · obtain ⟨r0, r1, r3, r4⟩ := sgnR1 hE hY
      refine edgeLeaf_04625_62_5p_at05m3m1p_lex F 1 0 2 6 hE hF5 hF7 hF8 r0 r1 r3 r4 fun o => ?_
      have h0 : LexPosL fun l => pairG (frameGram x 1 0 2 6) (Mm 1 o l) := h o
      convert h0 using 1; ext l
      simp only [Mm, uR, wR, hYf, CoverCell.symOuter, CoverOB1.symOuter, pairG]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    · obtain ⟨r0, r1, r2, r3⟩ := sgnR2 hE hY
      refine edgeLeaf_04625_50_2m_at05p4p6m_lex F 1 0 2 6 hE hF5 hF7 hF8 r0 r1 r2 r3 fun o => ?_
      have h0 : LexPosL fun l => pairG (frameGram x 1 0 2 6) (Mm 2 o l) := h o
      convert h0 using 1; ext l
      simp only [Mm, uR, wR, hYf, CoverCell.symOuter, CoverOB1.symOuter, pairG]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
  exact ob1_frame_cover_lex (L := fun _ => 3) (IsRupert (univ.image x)) x 1 0 2 6 hE hGo
    (ν := Empty) (fun i => i.elim) (fun i => i.elim) (ι := Fin 16) Cm hpiv
    (κ := Fin 3) (fun _ => Fin 4) Mm hleaf K632.hcert

/-! ### Satisfiability at an explicit solid -/

section sat

noncomputable def x0 : Fin 7 → ℝ³ := fun i => WithLp.toLp 2 (Yd i)

def NNQ : Fin 9 → Fin 3 → ℚ :=
  ![ ![(0 : ℚ), (0 : ℚ), (-1 : ℚ)]
   , ![(0 : ℚ), (-1 : ℚ), (0 : ℚ)]
   , ![(217000166412336596237801247/3574340132913875000000000000 : ℚ), (217000166412336596237801247/3574340132913875000000000000 : ℚ), (-90034660724988627109102494479/85784163189933000000000000000 : ℚ)]
   , ![(54742790599751432874947031627/62500000000000000000000000000 : ℚ), (-461030810935561433459841283/12500000000000000000000000000 : ℚ), (4789834656140582096604579969/100000000000000000000000000000 : ℚ)]
   , ![(101802989492391/1000000000000000 : ℚ), (-60337676557597/62500000000000 : ℚ), (101802989492391/1000000000000000 : ℚ)]
   , ![(-1 : ℚ), (0 : ℚ), (0 : ℚ)]
   , ![(-22499539287767459111413140993351073101159/1787170066456937500000000000000000000000000 : ℚ), (344259430093572493136341308669713337693311/357434013291387500000000000000000000000000 : ℚ), (443500335383481676620084968650862128718081/8578416318993300000000000000000000000000000 : ℚ)]
   , ![(-944479098311897/1000000000000000 : ℚ), (98659278021843/100000000000000 : ℚ), (98659278021843/100000000000000 : ℚ)]
   , ![(-1102103482988807874947031627/62500000000000000000000000000 : ℚ), (390842432833286433459841283/12500000000000000000000000000 : ℚ), (81035264730679617903395420031/100000000000000000000000000000 : ℚ)] ]

def CCQ : Fin 9 → ℚ :=
  ![ (0 : ℚ), (0 : ℚ)
   , (217000166412336596237801247/3574340132913875000000000000 : ℚ)
   , (54742790599751432874947031627/62500000000000000000000000000 : ℚ)
   , (101802989492391/1000000000000000 : ℚ), (0 : ℚ)
   , (344259430093572493136341308669713337693311/357434013291387500000000000000000000000000 : ℚ)
   , (98659278021843/100000000000000 : ℚ)
   , (81035264730679617903395420031/100000000000000000000000000000 : ℚ) ]

private theorem facQ_zero :
    ∀ t : Fin 9, ∀ i ∈ s0x_S24 t, (∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t = 0 := by
  decide +kernel

private theorem facQ_neg :
    ∀ t : Fin 9, ∀ i ∉ s0x_S24 t, (∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t < 0 := by
  decide +kernel

noncomputable def F0 : S0xFac 9 s0x_S24 x0 where
  f t y := ⟪WithLp.toLp 2 (fun c => (NNQ t c : ℝ)), y⟫ - (CCQ t : ℝ)
  N t := WithLp.toLp 2 (fun c => (NNQ t c : ℝ))
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    have hq : ((∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t : ℚ) = 0 := facQ_zero t i hi
    have hr : (∑ c : Fin 3, (NNQ t c : ℝ) * Yd i c) - (CCQ t : ℝ) = 0 := by
      simp only [Yd]; exact_mod_cast hq
    simpa [x0, PiLp.inner_apply, mul_comm] using hr
  neg t i hi := by
    have hq : ((∑ c : Fin 3, NNQ t c * YQ i c) - CCQ t : ℚ) < 0 := facQ_neg t i hi
    have hr : (∑ c : Fin 3, (NNQ t c : ℝ) * Yd i c) - (CCQ t : ℝ) < 0 := by
      simp only [Yd]; exact_mod_cast hq
    simpa [x0, PiLp.inner_apply, mul_comm] using hr

theorem frameE_x0 : frameE x0 1 0 2 6 = 1 := by
  ext i c; fin_cases i <;> fin_cases c <;> simp [frameE, x0, Yd, YQ]

/-- The hypotheses of `k632_rupert` hold for the standard-basis solid `x0` (Gram matrix = identity). -/
theorem k632_hyps : (∀ i, frameY x0 1 0 2 6 i = Yd i) ∧
    (∀ a b : Fin 3, a ≠ b → frameGram x0 1 0 2 6 a b ≤ 0) := by
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · rw [frameY, frameE_x0]
    ext c; fin_cases i <;> fin_cases c <;> simp [x0, Yd, YQ]
  · fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp [frameGram, x0, Yd, YQ, PiLp.inner_apply, Fin.sum_univ_three]

end sat

end Minimality.CoverOB1.K632
