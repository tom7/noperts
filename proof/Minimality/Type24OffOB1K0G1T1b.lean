module

public import Minimality.Type24OffOB1K0G1T1
public import Minimality.Type24OffOB1K0TieWrap

/-!
# Type24OffOB1K0G1T1b

K0 G1 g = 1 stratum T1 (P01 = 0, B b1 < C c1): edge-view letters e32bT, L50a, L36, L35 (le / gt), L06, L06b and the wrapper k0G1_T1, whose hypothesis hres excludes the complement of the letter windows (sampled content: the open cell).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc
namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ### helper -/

theorem k0t1b_lex3 (a b d0 d1 d2 : ℝ³)
    (h : 0 < ⟪a - b, d0⟫ ∨ (⟪a - b, d0⟫ = 0 ∧ (0 < ⟪a - b, d1⟫ ∨ (⟪a - b, d1⟫ = 0 ∧ 0 < ⟪a - b, d2⟫)))) :
    LexLt3 (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) := by
  show LexPos3 (⟪a, d0⟫ - ⟪b, d0⟫) (⟪a, d1⟫ - ⟪b, d1⟫) (⟪a, d2⟫ - ⟪b, d2⟫)
  simp only [inner_sub_left] at h
  rcases h with h | ⟨h0, h | ⟨h1, h2⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, Or.inl h⟩
  · exact Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩

/-! ### e32bT -/

def k0t1b_c0536 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

theorem k0t1b_ok32bN : viewOK k0tl_L32b k0t1b_c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7}
    [(1, 0, .neg), (4, 0, .pos)] [[(0, 5, 0, .neg)], [(5, 3, 0, .neg)], [(0, 6, 0, .neg)]] []
    [[(3, 6), (6, 3)]] = true := by decide

theorem lexAny_of_e32bN (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) (r50 : ⟪x 0 - x 5, x 3 - x 2⟫ < 0) (r35 : ⟪x 5 - x 3, x 3 - x 2⟫ < 0)
    (r60 : ⟪x 0 - x 6, x 3 - x 2⟫ < 0)
    (r63 : ⟪x 3 - x 6, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 0 - x 2⟫ ≠ 0) : Gen.LexAny F :=
  lexAny_of_view F k0tl_L32b ![0, 0, 0] k0t1b_c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7}
    [(1, 0, .neg), (4, 0, .pos)] ⟨h1, h4⟩ [[(0, 5, 0, .neg)], [(5, 3, 0, .neg)], [(0, 6, 0, .neg)]]
    ⟨k0e36_negl _ _ _ r50, k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r60⟩ [] trivial
    [[(3, 6), (6, 3)]] (k0r4z_lexne _ _ (x 3 - x 2) (x 0 - x 2) 0 r63) k0t1b_ok32bN

/-- e32bT: levels `x3 - x2`, `x0 - x2`; window `⟪x0 - x5, x3 - x2⟫ < 0` and T1 strict. -/
theorem lexAny_of_e32bT (F : S0xFac 9 s0x_S24 x) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (t01 : ⟪x 1 - x 0, x 3 - x 2⟫ < 0) (s1p : 0 < ⟪x 6 - x 1, x 3 - x 2⟫)
    (r60 : ⟪x 0 - x 6, x 3 - x 2⟫ < 0)
    (r63 : ⟪x 3 - x 6, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 0 - x 2⟫ ≠ 0)
    (r35 : ⟪x 5 - x 3, x 3 - x 2⟫ < 0) (r50 : ⟪x 0 - x 5, x 3 - x 2⟫ < 0) : Gen.LexAny F := by
  rcases lt_trichotomy ⟪F.N 1, x 3 - x 2⟫ 0 with h | h | h
  · exact lexAny_of_e32bN F h h4 r50 r35 r60 r63
  · exact lexAny_of_e32b0 F h h4 (Or.inl t01) (Or.inl s1p.ne') r63 r35 r50 (Or.inl s1p)
  · exact lexAny_of_e32b F h h4 (Or.inl t01) (Or.inl s1p.ne') r63 r35 r50 (Or.inl s1p)

/-! ### L50a -/

def k0t1b_L50 : Fin 3 → Lev := ![.pair 5 0, .pair 1 0, .pair 0 3]
def k0t1b_c25346 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def k0t1b_c125346 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

theorem k0t1b_ok50a : viewOK k0t1b_L50 k0t1b_c25346 {6, 7, 8} {0, 1, 2, 3, 4, 5}
    [(7, 0, .pos), (5, 0, .neg)]
    [[(3, 5, 0, .neg)], [(4, 3, 0, .neg)], [(6, 4, 0, .zero)], [(6, 4, 1, .pos)], [(2, 6, 0, .pos)]]
    [(8, true)] [[(5, 2)]] = true := by decide

theorem k0t1b_ok50c : viewOK k0t1b_L50 k0t1b_c125346 {5, 6, 7, 8} {0, 1, 2, 3, 4}
    [(7, 0, .pos)]
    [[(1, 6, 0, .pos)], [(3, 5, 0, .neg)], [(4, 3, 0, .neg)], [(6, 4, 0, .zero)], [(6, 4, 1, .pos)],
      [(2, 6, 0, .pos)]]
    [(5, true), (8, true)] [[(5, 2)]] = true := by decide

theorem lexAny_of_L50a (F : S0xFac 9 s0x_S24 x) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫) (h8' : ⟪F.N 8, x 5 - x 0⟫ = 0 → 0 < ⟪F.N 8, x 1 - x 0⟫)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0 ∨ (0 ≤ ⟪F.N 5, x 5 - x 0⟫ ∧ 0 < ⟪x 1 - x 6, x 5 - x 0⟫))
    (r52 : 0 < ⟪x 2 - x 5, x 5 - x 0⟫ ∨ (⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ 0 < ⟪x 2 - x 5, x 1 - x 0⟫))
    (r35 : ⟪x 3 - x 5, x 5 - x 0⟫ < 0) (r43 : ⟪x 4 - x 3, x 5 - x 0⟫ < 0)
    (r64 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (r64' : 0 < ⟪x 6 - x 4, x 1 - x 0⟫)
    (r26 : 0 < ⟪x 2 - x 6, x 5 - x 0⟫) : Gen.LexAny F := by
  have f8 : FacLex F k0t1b_L50 ![0, 0, 0] 8 true := by
    show LexPos3 ⟪F.N 8, x 5 - x 0⟫ ⟪F.N 8, x 1 - x 0⟫ ⟪F.N 8, x 0 - x 3⟫
    rcases h8.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, Or.inl (h8' h.symm)⟩
  have hl : LexRimFacts F k0t1b_L50 ![0, 0, 0] [[(5, 2)]] :=
    k0t1b_lex3 (x 2) (x 5) (x 5 - x 0) (x 1 - x 0) (x 0 - x 3)
      (r52.imp id fun h => ⟨h.1, Or.inl h.2⟩)
  rcases h5 with h5 | ⟨h5, r61⟩
  · exact lexAny_of_view F k0t1b_L50 ![0, 0, 0] k0t1b_c25346 {6, 7, 8} {0, 1, 2, 3, 4, 5}
      [(7, 0, .pos), (5, 0, .neg)] ⟨h7, h5⟩
      [[(3, 5, 0, .neg)], [(4, 3, 0, .neg)], [(6, 4, 0, .zero)], [(6, 4, 1, .pos)], [(2, 6, 0, .pos)]]
      ⟨k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r43, k0r4z_zero _ _ _ r64, k0r4z_pos _ _ _ r64',
        k0r4z_pos _ _ _ r26⟩ [(8, true)] f8 [[(5, 2)]] hl k0t1b_ok50a
  · have f5 : FacLex F k0t1b_L50 ![0, 0, 0] 5 true := by
      show LexPos3 ⟪F.N 5, x 5 - x 0⟫ ⟪F.N 5, x 1 - x 0⟫ ⟪F.N 5, x 0 - x 3⟫
      rcases h5.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.symm, Or.inl ?_⟩
        rw [F.inner_sub, F.zero 5 1 (by decide)]
        linarith [F.neg 5 0 (by decide)]
    exact lexAny_of_view F k0t1b_L50 ![0, 0, 0] k0t1b_c125346 {5, 6, 7, 8} {0, 1, 2, 3, 4}
      [(7, 0, .pos)] h7
      [[(1, 6, 0, .pos)], [(3, 5, 0, .neg)], [(4, 3, 0, .neg)], [(6, 4, 0, .zero)], [(6, 4, 1, .pos)],
        [(2, 6, 0, .pos)]]
      ⟨k0r4z_pos _ _ _ r61, k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r43, k0r4z_zero _ _ _ r64,
        k0r4z_pos _ _ _ r64', k0r4z_pos _ _ _ r26⟩ [(5, true), (8, true)] ⟨f5, f8⟩ [[(5, 2)]] hl
      k0t1b_ok50c

/-! ### L36 -/

def k0t1b_L36 : Fin 3 → Lev := ![.pair 3 6, .pair 0 4, .pair 0 1]
def k0t1b_c0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

theorem k0t1b_ok36 : viewOK k0t1b_L36 k0t1b_c0234 {2, 3, 6} {0, 1, 4, 5, 7, 8}
    [(0, 0, .neg), (7, 1, .neg)] [[(2, 0, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .zero)]]
    [(2, true)] [] = true := by decide

theorem lexAny_of_L36 (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 3 - x 6⟫ < 0)
    (h7 : ⟪F.N 7, x 0 - x 4⟫ < 0) (h2 : 0 ≤ ⟪F.N 2, x 3 - x 6⟫)
    (r20 : 0 < ⟪x 2 - x 0, x 3 - x 6⟫) (r43 : ⟪x 4 - x 3, x 3 - x 6⟫ < 0)
    (r04 : ⟪x 0 - x 4, x 3 - x 6⟫ = 0) : Gen.LexAny F := by
  have f2 : FacLex F k0t1b_L36 ![0, 0, 0] 2 true := by
    show LexPos3 ⟪F.N 2, x 3 - x 6⟫ ⟪F.N 2, x 0 - x 4⟫ ⟪F.N 2, x 0 - x 1⟫
    rcases h2.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, Or.inl ?_⟩
      rw [F.inner_sub, F.zero 2 0 (by decide)]
      linarith [F.neg 2 4 (by decide)]
  exact lexAny_of_view F k0t1b_L36 ![0, 0, 0] k0t1b_c0234 {2, 3, 6} {0, 1, 4, 5, 7, 8}
    [(0, 0, .neg), (7, 1, .neg)] ⟨h0, h7⟩
    [[(2, 0, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .zero)]]
    ⟨k0r4z_pos _ _ _ r20, k0e36_negl _ _ _ r43, k0r4z_zero _ _ _ r04⟩ [(2, true)] f2 [] trivial
    k0t1b_ok36

/-! ### L35 -/

def k0t1b_L35 : Fin 3 → Lev := ![.pair 3 5, .pair 3 4, .pair 4 6]
def k0t1b_c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]

theorem k0t1b_ok35a : viewOK k0t1b_L35 k0tl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
    [(1, 0, .pos), (0, 0, .neg), (4, 0, .pos)]
    [[(1, 0, 0, .pos)], [(6, 1, 0, .pos)], [(2, 6, 0, .neg)], [(0, 5, 0, .pos)]]
    [(5, false)] [[(2, 5)]] = true := by decide

theorem k0t1b_ok35b : viewOK k0t1b_L35 k0t1b_c0125 {1, 3, 4, 5, 6, 7, 8} {0, 2}
    [(1, 0, .pos), (0, 0, .neg), (4, 0, .pos), (5, 0, .pos)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .neg)], [(0, 5, 0, .pos)]] [] [[(2, 5)]] = true := by decide

theorem k0t1b_ok35c : viewOK k0t1b_L35 k0t1b_c0125 {1, 3, 4, 5, 6, 7, 8} {0, 2}
    [(1, 0, .pos), (0, 0, .neg), (4, 0, .pos), (5, 0, .pos)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(0, 5, 0, .neg)]] [] [[(2, 5)]] = true := by decide

theorem lexAny_of_L35le (F : S0xFac 9 s0x_S24 x) (h1 : 0 < ⟪F.N 1, x 3 - x 5⟫)
    (h0 : ⟪F.N 0, x 3 - x 5⟫ < 0) (h4 : 0 < ⟪F.N 4, x 3 - x 5⟫) (h5 : ⟪F.N 5, x 3 - x 5⟫ ≤ 0)
    (h5' : ⟪F.N 5, x 3 - x 5⟫ = 0 → ⟪F.N 5, x 3 - x 4⟫ = 0)
    (r10 : 0 < ⟪x 1 - x 0, x 3 - x 5⟫) (r61 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫)
    (r26 : ⟪x 2 - x 6, x 3 - x 5⟫ < 0) (r05 : 0 < ⟪x 0 - x 5, x 3 - x 5⟫)
    (r52 : 0 < ⟪x 5 - x 2, x 3 - x 5⟫ ∨ (⟪x 5 - x 2, x 3 - x 5⟫ = 0 ∧
      (0 < ⟪x 5 - x 2, x 3 - x 4⟫ ∨ (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 4 - x 6⟫)))) :
    Gen.LexAny F := by
  have f5 : FacLex F k0t1b_L35 ![0, 0, 0] 5 false := by
    show LexPos3 (-⟪F.N 5, x 3 - x 5⟫) (-⟪F.N 5, x 3 - x 4⟫) (-⟪F.N 5, x 4 - x 6⟫)
    rcases h5.lt_or_eq with h | h
    · exact Or.inl (neg_pos.2 h)
    · refine Or.inr ⟨neg_eq_zero.2 h, Or.inr ⟨neg_eq_zero.2 (h5' h), ?_⟩⟩
      rw [F.inner_sub, F.zero 5 6 (by decide)]
      linarith [F.neg 5 4 (by decide)]
  exact lexAny_of_view F k0t1b_L35 ![0, 0, 0] k0tl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
    [(1, 0, .pos), (0, 0, .neg), (4, 0, .pos)] ⟨h1, h0, h4⟩
    [[(1, 0, 0, .pos)], [(6, 1, 0, .pos)], [(2, 6, 0, .neg)], [(0, 5, 0, .pos)]]
    ⟨k0r4z_pos _ _ _ r10, k0r4z_pos _ _ _ r61, k0e36_negl _ _ _ r26, k0r4z_pos _ _ _ r05⟩
    [(5, false)] f5 [[(2, 5)]] (k0t1b_lex3 (x 5) (x 2) (x 3 - x 5) (x 3 - x 4) (x 4 - x 6) r52)
    k0t1b_ok35a

theorem lexAny_of_L35gt (F : S0xFac 9 s0x_S24 x) (h1 : 0 < ⟪F.N 1, x 3 - x 5⟫)
    (h0 : ⟪F.N 0, x 3 - x 5⟫ < 0) (h4 : 0 < ⟪F.N 4, x 3 - x 5⟫) (h5 : 0 < ⟪F.N 5, x 3 - x 5⟫)
    (r10 : 0 < ⟪x 1 - x 0, x 3 - x 5⟫)
    (hw : (⟪x 2 - x 1, x 3 - x 5⟫ < 0 ∧ 0 < ⟪x 0 - x 5, x 3 - x 5⟫) ∨
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∧ ⟪x 0 - x 5, x 3 - x 5⟫ < 0))
    (r52 : 0 < ⟪x 5 - x 2, x 3 - x 5⟫ ∨ (⟪x 5 - x 2, x 3 - x 5⟫ = 0 ∧
      (0 < ⟪x 5 - x 2, x 3 - x 4⟫ ∨ (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 4 - x 6⟫)))) :
    Gen.LexAny F := by
  have hl := k0t1b_lex3 (x 5) (x 2) (x 3 - x 5) (x 3 - x 4) (x 4 - x 6) r52
  rcases hw with ⟨r21, r05⟩ | ⟨r21, r05⟩
  · exact lexAny_of_view F k0t1b_L35 ![0, 0, 0] k0t1b_c0125 {1, 3, 4, 5, 6, 7, 8} {0, 2}
      [(1, 0, .pos), (0, 0, .neg), (4, 0, .pos), (5, 0, .pos)] ⟨h1, h0, h4, h5⟩
      [[(1, 0, 0, .pos)], [(2, 1, 0, .neg)], [(0, 5, 0, .pos)]]
      ⟨k0r4z_pos _ _ _ r10, k0e36_negl _ _ _ r21, k0r4z_pos _ _ _ r05⟩ [] trivial [[(2, 5)]] hl
      k0t1b_ok35b
  · exact lexAny_of_view F k0t1b_L35 ![0, 0, 0] k0t1b_c0125 {1, 3, 4, 5, 6, 7, 8} {0, 2}
      [(1, 0, .pos), (0, 0, .neg), (4, 0, .pos), (5, 0, .pos)] ⟨h1, h0, h4, h5⟩
      [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(0, 5, 0, .neg)]]
      ⟨k0r4z_pos _ _ _ r10, k0r4z_pos _ _ _ r21, k0e36_negl _ _ _ r05⟩ [] trivial [[(2, 5)]] hl
      k0t1b_ok35c

/-! ### L06 / L06b -/

def k0t1b_L06 : Fin 3 → Lev := ![.pair 0 6, .pair 3 4, .pair 0 1]
def k0t1b_c012534 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]

theorem k0t1b_ok06 : viewOK k0t1b_L06 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
    [(1, 1, .neg)] [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(3, 2, 0, .neg)]] [(6, true)] [] = true := by
  decide

theorem k0t1b_ok06b : viewOK k0t1b_L06 k0t1b_c012534 {0, 2, 3} {1, 4, 5, 6, 7, 8}
    [(1, 1, .neg), (6, 0, .neg)]
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)]] [] [] = true := by
  decide

theorem lexAny_of_L06 (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, x 3 - x 4⟫ < 0)
    (h6 : 0 ≤ ⟪F.N 6, x 0 - x 6⟫) (r10 : ⟪x 1 - x 0, x 0 - x 6⟫ < 0)
    (r21 : ⟪x 2 - x 1, x 0 - x 6⟫ < 0) (r32 : ⟪x 3 - x 2, x 0 - x 6⟫ < 0) : Gen.LexAny F := by
  have f6 : FacLex F k0t1b_L06 ![0, 0, 0] 6 true := by
    show LexPos3 ⟪F.N 6, x 0 - x 6⟫ ⟪F.N 6, x 3 - x 4⟫ ⟪F.N 6, x 0 - x 1⟫
    rcases h6.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, Or.inl ?_⟩
      rw [F.inner_sub, F.zero 6 3 (by decide)]
      linarith [F.neg 6 4 (by decide)]
  exact lexAny_of_view F k0t1b_L06 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
    [(1, 1, .neg)] h1 [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(3, 2, 0, .neg)]]
    ⟨k0e36_negl _ _ _ r10, k0e36_negl _ _ _ r21, k0e36_negl _ _ _ r32⟩ [(6, true)] f6 [] trivial
    k0t1b_ok06

theorem lexAny_of_L06b (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, x 3 - x 4⟫ < 0)
    (h6 : ⟪F.N 6, x 0 - x 6⟫ < 0) (r10 : ⟪x 1 - x 0, x 0 - x 6⟫ < 0)
    (r21 : ⟪x 2 - x 1, x 0 - x 6⟫ < 0) (r52 : ⟪x 5 - x 2, x 0 - x 6⟫ < 0)
    (r35 : ⟪x 3 - x 5, x 0 - x 6⟫ < 0) : Gen.LexAny F :=
  lexAny_of_view F k0t1b_L06 ![0, 0, 0] k0t1b_c012534 {0, 2, 3} {1, 4, 5, 6, 7, 8}
    [(1, 1, .neg), (6, 0, .neg)] ⟨h1, h6⟩
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)]]
    ⟨k0e36_negl _ _ _ r10, k0e36_negl _ _ _ r21, k0e36_negl _ _ _ r52, k0e36_negl _ _ _ r35⟩ [] trivial
    [] trivial k0t1b_ok06b


/-! ### Facet closed forms (pure real lemmas, from the three vertex equations of a facet) -/

theorem k0t1b_p0a {f0 f3 f4 f6 a1 b1 c1 mu p q : ℝ} (e0 : f4 + 1*(f0 - f4) + 0*(f3 - f4) + 0*(f6 - f4) = 0) (e1 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e2 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) :
    (mu*q*c1 - b1) * (f3 - f6) = (-f4) * ((a1-1)*(1+mu*q)+(1-mu*p)*(b1+c1)) := by
  linear_combination (-1)*((0-0)*((b1*1-c1*(mu*q)))+(1-0)*(-(a1*1-c1*(mu*p)))+(0-1)*((a1*(mu*q)-b1*(mu*p))))*e0 + (-1)*((0-0)*(-(0*1-0*(mu*q)))+(1-0)*((1*1-0*(mu*p)))+(0-1)*(-(1*(mu*q)-0*(mu*p))))*e1 + (-1)*((0-0)*((0*c1-0*b1))+(1-0)*(-(1*c1-0*a1))+(0-1)*((1*b1-0*a1)))*e2

theorem k0t1b_p0b {f0 f3 f4 f6 a1 b1 c1 mu p q : ℝ} {f5 : ℝ} (h5 : f5 - f4 = p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) (e0 : f4 + 1*(f0 - f4) + 0*(f3 - f4) + 0*(f6 - f4) = 0) (e1 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e2 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) :
    (mu*q*c1 - b1) * (f3 - f5) = (-f4) * (-((q-1)*(a1+c1-1) - b1*p + c1*(mu*p))) := by
  have e5 : f5 = f4 + (p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) := by linarith
  subst e5
  linear_combination (-1)*((0-p)*((b1*1-c1*(mu*q)))+(1-q)*(-(a1*1-c1*(mu*p)))+(0-0)*((a1*(mu*q)-b1*(mu*p))))*e0 + (-1)*((0-p)*(-(0*1-0*(mu*q)))+(1-q)*((1*1-0*(mu*p)))+(0-0)*(-(1*(mu*q)-0*(mu*p))))*e1 + (-1)*((0-p)*((0*c1-0*b1))+(1-q)*(-(1*c1-0*a1))+(0-0)*((1*b1-0*a1)))*e2

theorem k0t1b_p1a {f0 f3 f4 f6 a1 b1 c1 : ℝ} (e0 : f4 + 1*(f0 - f4) + 0*(f3 - f4) + 0*(f6 - f4) = 0) (e1 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e2 : f4 + 0*(f0 - f4) + 0*(f3 - f4) + 1*(f6 - f4) = 0) :
    (b1) * (f3 - f4) = (-f4) * (1 - a1 - c1) := by
  linear_combination (1)*((0-0)*((b1*1-c1*0))+(1-0)*(-(a1*1-c1*0))+(0-0)*((a1*0-b1*0)))*e0 + (1)*((0-0)*(-(0*1-0*0))+(1-0)*((1*1-0*0))+(0-0)*(-(1*0-0*0)))*e1 + (1)*((0-0)*((0*c1-0*b1))+(1-0)*(-(1*c1-0*a1))+(0-0)*((1*b1-0*a1)))*e2

theorem k0t1b_p1b {f0 f3 f4 f6 a1 b1 c1 p q : ℝ} {f5 : ℝ} (h5 : f5 - f4 = p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) (e0 : f4 + 1*(f0 - f4) + 0*(f3 - f4) + 0*(f6 - f4) = 0) (e1 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e2 : f4 + 0*(f0 - f4) + 0*(f3 - f4) + 1*(f6 - f4) = 0) :
    (b1) * (f3 - f5) = (-f4) * ((q-1)*(a1+c1-1) - b1*p) := by
  have e5 : f5 = f4 + (p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) := by linarith
  subst e5
  linear_combination (1)*((0-p)*((b1*1-c1*0))+(1-q)*(-(a1*1-c1*0))+(0-0)*((a1*0-b1*0)))*e0 + (1)*((0-p)*(-(0*1-0*0))+(1-q)*((1*1-0*0))+(0-0)*(-(1*0-0*0)))*e1 + (1)*((0-p)*((0*c1-0*b1))+(1-q)*(-(1*c1-0*a1))+(0-0)*((1*b1-0*a1)))*e2

theorem k0t1b_p2 {f0 f3 f4 f6 mu p q : ℝ} (e0 : f4 + 1*(f0 - f4) + 0*(f3 - f4) + 0*(f6 - f4) = 0) (e1 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) (e2 : f4 + p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4) = 0) :
    (q) * (f3 - f6) = (-f4) * (mu*q + 1 - p - q) := by
  linear_combination (-1)*((0-0)*(((mu*q)*0-1*q))+(1-0)*(-((mu*p)*0-1*p))+(0-1)*(((mu*p)*q-(mu*q)*p)))*e0 + (-1)*((0-0)*(-(0*0-0*q))+(1-0)*((1*0-0*p))+(0-1)*(-(1*q-0*p)))*e1 + (-1)*((0-0)*((0*1-0*(mu*q)))+(1-0)*(-(1*1-0*(mu*p)))+(0-1)*((1*(mu*q)-0*(mu*p))))*e2

theorem k0t1b_p5a {f0 f3 f4 f6 a1 b1 c1 mu p q : ℝ} {f5 : ℝ} (h5 : f5 - f4 = p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) (e0 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e1 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) (e2 : f4 + 0*(f0 - f4) + 0*(f3 - f4) + 1*(f6 - f4) = 0) :
    (mu*(a1*q - b1*p)) * (f5 - f0) = (-f4) * ((c1-1)*(mu*q)) := by
  have e5 : f5 = f4 + (p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) := by linarith
  subst e5
  linear_combination (1)*((p-1)*(((mu*q)*1-1*0))+(q-0)*(-((mu*p)*1-1*0))+(0-0)*(((mu*p)*0-(mu*q)*0)))*e0 + (1)*((p-1)*(-(b1*1-c1*0))+(q-0)*((a1*1-c1*0))+(0-0)*(-(a1*0-b1*0)))*e1 + (1)*((p-1)*((b1*1-c1*(mu*q)))+(q-0)*(-(a1*1-c1*(mu*p)))+(0-0)*((a1*(mu*q)-b1*(mu*p))))*e2

theorem k0t1b_p5b {f0 f3 f4 f6 a1 b1 c1 mu p q : ℝ} {f5 : ℝ} (h5 : f5 - f4 = p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) (e0 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e1 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) (e2 : f4 + 0*(f0 - f4) + 0*(f3 - f4) + 1*(f6 - f4) = 0) :
    (mu*(a1*q - b1*p)) * (f3 - f5) = (-f4) * ((c1-1)*(mu*p)) := by
  have e5 : f5 = f4 + (p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4)) := by linarith
  subst e5
  linear_combination (1)*((0-p)*(((mu*q)*1-1*0))+(1-q)*(-((mu*p)*1-1*0))+(0-0)*(((mu*p)*0-(mu*q)*0)))*e0 + (1)*((0-p)*(-(b1*1-c1*0))+(1-q)*((a1*1-c1*0))+(0-0)*(-(a1*0-b1*0)))*e1 + (1)*((0-p)*((b1*1-c1*(mu*q)))+(1-q)*(-(a1*1-c1*(mu*p)))+(0-0)*((a1*(mu*q)-b1*(mu*p))))*e2

theorem k0t1b_p5c {f0 f3 f4 f6 a1 b1 c1 mu p q : ℝ} (e0 : f4 + a1*(f0 - f4) + b1*(f3 - f4) + c1*(f6 - f4) = 0) (e1 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) (e2 : f4 + 0*(f0 - f4) + 0*(f3 - f4) + 1*(f6 - f4) = 0) :
    (mu*(a1*q - b1*p)) * (f3 - f4) = (-f4) * ((c1-1)*(mu*p)) := by
  linear_combination (1)*((0-0)*(((mu*q)*1-1*0))+(1-0)*(-((mu*p)*1-1*0))+(0-0)*(((mu*p)*0-(mu*q)*0)))*e0 + (1)*((0-0)*(-(b1*1-c1*0))+(1-0)*((a1*1-c1*0))+(0-0)*(-(a1*0-b1*0)))*e1 + (1)*((0-0)*((b1*1-c1*(mu*q)))+(1-0)*(-(a1*1-c1*(mu*p)))+(0-0)*((a1*(mu*q)-b1*(mu*p))))*e2

theorem k0t1b_p6 {f0 f3 f4 f6 mu p q : ℝ} (e0 : f4 + (mu*p)*(f0 - f4) + (mu*q)*(f3 - f4) + 1*(f6 - f4) = 0) (e1 : f4 + 0*(f0 - f4) + 1*(f3 - f4) + 0*(f6 - f4) = 0) (e2 : f4 + p*(f0 - f4) + q*(f3 - f4) + 0*(f6 - f4) = 0) :
    (p) * (f0 - f6) = (-f4) * (mu*p + 1 - p - q) := by
  linear_combination (-1)*((1-0)*((1*0-0*q))+(0-0)*(-(0*0-0*p))+(0-1)*((0*q-1*p)))*e0 + (-1)*((1-0)*(-((mu*q)*0-1*q))+(0-0)*(((mu*p)*0-1*p))+(0-1)*(-((mu*p)*q-(mu*q)*p)))*e1 + (-1)*((1-0)*(((mu*q)*0-1*1))+(0-0)*(-((mu*p)*0-1*0))+(0-1)*(((mu*p)*1-(mu*q)*0)))*e2


theorem k0t1b_fv (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) (X Y Z : ℝ)
    (hv : x v - x 4 = X • (x 0 - x 4) + Y • (x 3 - x 4) + Z • (x 6 - x 4)) (hz : v ∈ s0x_S24 t) :
    F.f t (x 4) + X * (F.f t (x 0) - F.f t (x 4)) + Y * (F.f t (x 3) - F.f t (x 4)) +
      Z * (F.f t (x 6) - F.f t (x 4)) = 0 := by
  have := k0fc_f_lin F t v X Y Z hv
  rw [F.zero t v hz] at this
  linarith

theorem k0t1b_hv0 : x 0 - x 4 = (1 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
  simp
theorem k0t1b_hv3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
  simp
theorem k0t1b_hv6 : x 6 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
  simp

theorem k0t1b_neg {D u P d : ℝ} (hD : 0 < D) (hu : u < 0) (h : D * d = (-u) * P) (hP : P < 0) : d < 0 := by
  by_contra hd; push Not at hd
  nlinarith [mul_nonneg hD.le hd, mul_pos (neg_pos.2 hu) (neg_pos.2 hP)]
theorem k0t1b_pos {D u P d : ℝ} (hD : 0 < D) (hu : u < 0) (h : D * d = (-u) * P) (hP : 0 < P) : 0 < d := by
  by_contra hd; push Not at hd
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hD.le hd, mul_pos (neg_pos.2 hu) hP]
theorem k0t1b_nonneg {D u P d : ℝ} (hD : 0 < D) (hu : u < 0) (h : D * d = (-u) * P) (hP : 0 ≤ P) :
    0 ≤ d := by
  by_contra hd; push Not at hd
  nlinarith [mul_neg_of_pos_of_neg hD hd, mul_nonneg (neg_pos.2 hu).le hP]
theorem k0t1b_nonpos {D u P d : ℝ} (hD : 0 < D) (hu : u < 0) (h : D * d = (-u) * P) (hP : P ≤ 0) :
    d ≤ 0 := by
  by_contra hd; push Not at hd
  nlinarith [mul_pos hD hd, mul_nonpos_of_nonneg_of_nonpos (neg_pos.2 hu).le hP]
theorem k0t1b_zero {D u P d : ℝ} (hD : 0 < D) (h : D * d = (-u) * P) (hP : P = 0) : d = 0 := by
  have : D * d = 0 := by rw [h, hP, mul_zero]
  exact (mul_eq_zero.1 this).resolve_left hD.ne'

/-! ### The window predicates and the residual cell -/

def k0t1b_W50 (A B p q c1 a1 : ℝ) : Prop :=
  B * q < B * q ^ 2 - A * p * (1 - p) ∧ (c1 < 1 ∨ a1 < p)

def k0t1b_W36 (B C a1 b1 c1 a2 b2 : ℝ) : Prop :=
  (a1 - 1) * (1 + b2) + (1 - a2) * (b1 + c1) < 0 ∧ C < B * b2

def k0t1b_W35 (A B a1 b1 c1 a2 b2 p q : ℝ) : Prop :=
  0 < (q - 1) * (a1 + c1 - 1) - b1 * p ∧
    ((c1 ≤ 1 ∧ B * q < B * q ^ 2 - A * p * (1 - p)) ∨
     (1 < c1 ∧ ((B * q < B * q ^ 2 - A * p * (1 - p) ∧ A * p * (a1 - a2) + B * (q - 1) * (b1 - b2) < 0) ∨
       (B * q ^ 2 - A * p * (1 - p) < B * q ∧ 0 < A * p * (a1 - a2) + B * (q - 1) * (b1 - b2)))))

def k0t1b_W06 (A C a1 c1 a2 p q : ℝ) : Prop :=
  A * (a2 - a1) - C * (1 - c1) < 0 ∧ p + q ≤ a2 + 1

def k0t1b_W06b (A C a1 c1 a2 p q : ℝ) : Prop :=
  A * (a2 - a1) - C * (1 - c1) < 0 ∧ a2 + 1 < p + q ∧ C < A * (a2 - p)

/-- The T1 residual cell: no letter window applies (`Z = ⟪x 0 - x 5, x 3 - x 2⟫ ≥ 0`). -/
def k0t1b_cell (A B C a1 b1 c1 a2 b2 p q Z : ℝ) : Prop :=
  0 ≤ Z ∧ ¬ k0t1b_W50 A B p q c1 a1 ∧ ¬ k0t1b_W36 B C a1 b1 c1 a2 b2 ∧
    ¬ k0t1b_W35 A B a1 b1 c1 a2 b2 p q ∧ ¬ k0t1b_W06 A C a1 c1 a2 p q ∧ ¬ k0t1b_W06b A C a1 c1 a2 p q

set_option maxHeartbeats 4000000 in
theorem k0G1_T1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hwall : vmC x * wKap7 x ≤ vmA x) (hg : vmGa x = 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hP : vmA x * p * (1 - a1) - vmB x * b1 * q = 0) (hT : vmB x * b1 < vmC x * c1)
    (hres : ¬ k0t1b_cell (vmA x) (vmB x) (vmC x) a1 b1 c1 a2 b2 p q ⟪x 0 - x 5, x 3 - x 2⟫) :
    Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hg
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  have hmu' : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  have hx2' : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [hx2, ha2, hb2, hg1]
  have hDKe := k0_mu_DK F hmu'
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu0, hpq1, hK8, hKB, hH, n74, n70, n75, n7e, h7id⟩ :=
    k0g1f_facts F hx1 hx5 h2
  have hAl := k0g1t_vmAl F h3 a2 b2 g hx2
  have hk7 : wKap7 x = q / p := by
    unfold wKap7
    rw [hBe, hGa, hAl, hb2, ha2, hg1, div_eq_div_iff (by positivity) hp.ne']
    ring
  have hwall' : vmC x * q ≤ vmA x * p := by
    rw [hk7, ← mul_div_assoc, div_le_iff₀ hp] at hwall
    exact hwall
  have hmq : 1 < mu * q := by nlinarith
  have ha1' : a1 < 1 := by
    by_contra h; push Not at h
    simp only [vmA, vmB] at hP hAp hBp
    nlinarith [mul_nonneg (mul_pos hAp hp).le (sub_nonneg.2 h), mul_pos (mul_pos hBp pb1) hq]
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  -- facet 4 (level x3 - x2 and x3 - x5)
  have h4 : 0 < ⟪F.N 4, x 3 - x 2⟫ := by
    have L42 := k0fc_f_lin F 4 2 (mu * p) (mu * q) 1 hx2'
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at L42
    have n43 := F.neg 4 3 (by decide)
    rw [F.inner_sub]
    linarith only [L42, mul_pos (neg_pos.2 n43) (sub_pos.2 hmq)]
  have h4' : 0 < ⟪F.N 4, x 3 - x 5⟫ := by
    have L45 := k0fc_f_lin F 4 5 p q 0 hx5'
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at L45
    have n43 := F.neg 4 3 (by decide)
    rw [F.inner_sub]
    linarith only [L45, mul_pos (neg_pos.2 n43) (sub_pos.2 hq1)]
  -- facet 7
  have N7a : 0 < ⟪F.N 7, x 5 - x 0⟫ := by rw [F.inner_sub]; linarith only [n75, n70]
  have N7b : ⟪F.N 7, x 0 - x 4⟫ < 0 := by rw [F.inner_sub]; linarith only [n70]
  -- facet 8
  have N8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ ∧ 0 < ⟪F.N 8, x 1 - x 0⟫ := by
    have f85 := k0fc_f_lin F 8 5 p q 0 hx5'
    have f81 := k0fc_f_lin F 8 1 a1 b1 c1 hx1
    rw [F.zero 8 4 (by decide), F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at f85 f81
    have n80 := F.neg 8 0 (by decide)
    rw [F.inner_sub, F.inner_sub]
    constructor
    · linarith only [f85, mul_nonneg (sub_nonneg.2 hp1) (neg_pos.2 n80).le]
    · linarith only [f81, mul_pos (sub_pos.2 ha1') (neg_pos.2 n80)]
  -- facets 0, 1, 2, 5, 6 via the vertex equations
  have hD0 : 0 < mu * q * c1 - b1 := by
    have := (k0ws_fac F a1 b1 c1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5).1
    linarith only [this]
  have hD5 : 0 < mu * (a1 * q - b1 * p) := mul_pos hmu0 hKB
  have u0 := F.neg 0 4 (by decide)
  have u1 := F.neg 1 4 (by decide)
  have u2 := F.neg 2 4 (by decide)
  have u5 := F.neg 5 4 (by decide)
  have u6 := F.neg 6 4 (by decide)
  have e00 := k0t1b_fv F 0 0 1 0 0 k0t1b_hv0 (by decide)
  have e01 := k0t1b_fv F 0 1 a1 b1 c1 hx1 (by decide)
  have e02 := k0t1b_fv F 0 2 (mu * p) (mu * q) 1 hx2' (by decide)
  have h05 := k0fc_f_lin F 0 5 p q 0 hx5'
  have d0a := k0t1b_p0a (a1 := a1) (b1 := b1) (c1 := c1) (mu := mu) (p := p) (q := q) e00 e01 e02
  have d0b := k0t1b_p0b (a1 := a1) (b1 := b1) (c1 := c1) (mu := mu) (p := p) (q := q) h05 e00 e01 e02
  have e10 := k0t1b_fv F 1 0 1 0 0 k0t1b_hv0 (by decide)
  have e11 := k0t1b_fv F 1 1 a1 b1 c1 hx1 (by decide)
  have e16 := k0t1b_fv F 1 6 0 0 1 k0t1b_hv6 (by decide)
  have h15 := k0fc_f_lin F 1 5 p q 0 hx5'
  have d1a := k0t1b_p1a (a1 := a1) (b1 := b1) (c1 := c1) e10 e11 e16
  have d1b := k0t1b_p1b (a1 := a1) (b1 := b1) (c1 := c1) (p := p) (q := q) h15 e10 e11 e16
  have e20 := k0t1b_fv F 2 0 1 0 0 k0t1b_hv0 (by decide)
  have e22 := k0t1b_fv F 2 2 (mu * p) (mu * q) 1 hx2' (by decide)
  have e25 := k0t1b_fv F 2 5 p q 0 hx5' (by decide)
  have d2 := k0t1b_p2 (mu := mu) (p := p) (q := q) e20 e22 e25
  have e51 := k0t1b_fv F 5 1 a1 b1 c1 hx1 (by decide)
  have e52 := k0t1b_fv F 5 2 (mu * p) (mu * q) 1 hx2' (by decide)
  have e56 := k0t1b_fv F 5 6 0 0 1 k0t1b_hv6 (by decide)
  have h55 := k0fc_f_lin F 5 5 p q 0 hx5'
  have d5a := k0t1b_p5a (a1 := a1) (b1 := b1) (c1 := c1) (mu := mu) (p := p) (q := q) h55 e51 e52 e56
  have d5b := k0t1b_p5b (a1 := a1) (b1 := b1) (c1 := c1) (mu := mu) (p := p) (q := q) h55 e51 e52 e56
  have d5c := k0t1b_p5c (a1 := a1) (b1 := b1) (c1 := c1) (mu := mu) (p := p) (q := q) e51 e52 e56
  have e62 := k0t1b_fv F 6 2 (mu * p) (mu * q) 1 hx2' (by decide)
  have e63 := k0t1b_fv F 6 3 0 1 0 k0t1b_hv3 (by decide)
  have e65 := k0t1b_fv F 6 5 p q 0 hx5' (by decide)
  have d6 := k0t1b_p6 (mu := mu) (p := p) (q := q) e62 e63 e65
  have ip := k0wl_ip h3 a1 b1 c1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5
  unfold k0t1b_cell at hres
  rw [ha2, hb2] at hres
  simp only [vmA, vmB, vmC] at hP hT hwall' hAp hBp hCp hres
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hAp hP hwall' ip hres
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hBp hP hT ip hres
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hCp hT hwall' ip hres
  have hAC : C < A * (mu * p) := by
    linarith only [mul_pos hCp (sub_pos.2 hmq), mul_le_mul_of_nonneg_left hwall' hmu0.le]
  have hac : 0 < a1 + c1 - 1 := by
    by_contra h; push Not at h
    linarith only [hH, mul_nonpos_of_nonneg_of_nonpos hq.le h, mul_pos pb1 hp]
  -- values
  have vt01 : ⟪x 1 - x 0, x 3 - x 2⟫ = B * b1 - C * c1 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linear_combination mu * hP
  have vs1 : ⟪x 6 - x 1, x 3 - x 2⟫ = A * (mu * p) - C + (C * c1 - B * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linear_combination (-mu) * hP
  have vr60 : ⟪x 0 - x 6, x 3 - x 2⟫ = C - A * (mu * p) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have vr63a : ⟪x 3 - x 6, x 3 - x 2⟫ = B * (1 - mu * q) + C := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have vr63b : ⟪x 3 - x 6, x 0 - x 2⟫ = B * (-(mu * q)) + C := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have vr35 : ⟪x 5 - x 3, x 3 - x 2⟫ = A * p * (-(mu * p)) + B * (q - 1) * (1 - mu * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have vz : ⟪x 0 - x 5, x 3 - x 2⟫ = mu * (B * q ^ 2 - A * p * (1 - p)) - B * q := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50a : ⟪x 2 - x 5, x 5 - x 0⟫ = (mu - 1) * (B * q ^ 2 - A * p * (1 - p)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50b : ⟪x 2 - x 5, x 1 - x 0⟫ = (mu - 1) * (A * p * (a1 - 1) + B * q * b1) + C * c1 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50c : ⟪x 3 - x 5, x 5 - x 0⟫ = B * q - (B * q ^ 2 - A * p * (1 - p)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50d : ⟪x 4 - x 3, x 5 - x 0⟫ = -(B * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50e : ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have v50f : ⟪x 6 - x 4, x 1 - x 0⟫ = C * c1 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50g : ⟪x 2 - x 6, x 5 - x 0⟫ = mu * (B * q ^ 2 - A * p * (1 - p)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v50h : ⟪x 1 - x 6, x 5 - x 0⟫ = A * (p - a1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linear_combination (-1 : ℝ) * hP
  have v36a : ⟪x 2 - x 0, x 3 - x 6⟫ = B * (mu * q) - C := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v36b : ⟪x 4 - x 3, x 3 - x 6⟫ = -B := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have v36c : ⟪x 0 - x 4, x 3 - x 6⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have v35a : ⟪x 1 - x 0, x 3 - x 5⟫ = B * b1 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linear_combination hP
  have v35b : ⟪x 6 - x 1, x 3 - x 5⟫ = A * a1 * p + B * b1 * (q - 1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v35c : ⟪x 2 - x 6, x 3 - x 5⟫ = -(A * (mu * p) * p) - B * (mu * q) * (q - 1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v35d : ⟪x 5 - x 2, x 3 - x 5⟫ = (mu - 1) * (A * p ^ 2 + B * q * (q - 1)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v35e : ⟪x 5 - x 2, x 3 - x 4⟫ = B * q * (1 - mu) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v35f : ⟪x 5 - x 2, x 4 - x 6⟫ = C := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have v35g : ⟪x 0 - x 5, x 3 - x 5⟫ = B * q ^ 2 - A * p * (1 - p) - B * q := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v35h : ⟪x 2 - x 1, x 3 - x 5⟫ = A * p * (a1 - mu * p) + B * (q - 1) * (b1 - mu * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v06a : ⟪x 1 - x 0, x 0 - x 6⟫ = A * (a1 - 1) - C * c1 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v06b : ⟪x 2 - x 1, x 0 - x 6⟫ = A * (mu * p - a1) - C * (1 - c1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v06c : ⟪x 3 - x 2, x 0 - x 6⟫ = C - A * (mu * p) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v06d : ⟪x 5 - x 2, x 0 - x 6⟫ = A * p * (1 - mu) + C := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have v06e : ⟪x 3 - x 5, x 0 - x 6⟫ = -(A * p) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  -- case Z05 < 0: e32bT
  by_cases hZ : ⟪x 0 - x 5, x 3 - x 2⟫ < 0
  · have t01 : ⟪x 1 - x 0, x 3 - x 2⟫ < 0 := by rw [vt01]; linarith only [hT]
    have s1p : 0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by rw [vs1]; linarith only [hAC, hT]
    have r60 : ⟪x 0 - x 6, x 3 - x 2⟫ < 0 := by rw [vr60]; linarith only [hAC]
    have r63 : ⟪x 3 - x 6, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 0 - x 2⟫ ≠ 0 := by
      by_contra hh; push Not at hh
      obtain ⟨e1, e2⟩ := hh
      rw [vr63a] at e1; rw [vr63b] at e2
      linarith only [e1, e2, hBp]
    have r35 : ⟪x 5 - x 3, x 3 - x 2⟫ < 0 := by
      rw [vr35]
      linarith only [mul_pos (mul_pos hAp hp) (mul_pos hmu0 hp),
        mul_pos (mul_pos hBp (sub_pos.2 hq1)) (sub_pos.2 hmq)]
    exact lexAny_of_e32bT F h4 t01 s1p r60 r63 r35 hZ
  push Not at hZ
  -- case W50: L50a
  by_cases w50 : k0t1b_W50 A B p q c1 a1
  · obtain ⟨hK, hw2⟩ := w50
    have hKp : 0 < B * q ^ 2 - A * p * (1 - p) := by linarith only [hK, mul_pos hBp hq]
    have r52 : 0 < ⟪x 2 - x 5, x 5 - x 0⟫ ∨
        (⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ 0 < ⟪x 2 - x 5, x 1 - x 0⟫) := by
      rcases hmu1.eq_or_lt with h | h
      · right
        have hm : mu = 1 := h.symm
        refine ⟨by rw [v50a, hm]; ring, ?_⟩
        rw [v50b, hm]; linarith only [mul_pos hCp pc1]
      · left
        rw [v50a]; exact mul_pos (sub_pos.2 h) hKp
    have h5 : ⟪F.N 5, x 5 - x 0⟫ < 0 ∨ (0 ≤ ⟪F.N 5, x 5 - x 0⟫ ∧ 0 < ⟪x 1 - x 6, x 5 - x 0⟫) := by
      by_cases hc1' : c1 < 1
      · left
        rw [F.inner_sub]
        exact k0t1b_neg hD5 u5 d5a (mul_neg_of_neg_of_pos (sub_neg.2 hc1') (mul_pos hmu0 hq))
      · right
        have hap : a1 < p := hw2.resolve_left hc1'
        refine ⟨?_, ?_⟩
        · rw [F.inner_sub]
          exact k0t1b_nonneg hD5 u5 d5a
            (mul_nonneg (sub_nonneg.2 (not_lt.1 hc1')) (mul_pos hmu0 hq).le)
        · rw [v50h]; exact mul_pos hAp (sub_pos.2 hap)
    exact lexAny_of_L50a F N7a N8.1 (fun _ => N8.2) h5 r52 (by rw [v50c]; linarith only [hK])
      (by rw [v50d]; linarith only [mul_pos hBp hq]) v50e (by rw [v50f]; exact mul_pos hCp pc1)
      (by rw [v50g]; exact mul_pos hmu0 hKp)
  -- case W36: L36
  by_cases w36 : k0t1b_W36 B C a1 b1 c1 (mu * p) (mu * q)
  · obtain ⟨hF0, hC2⟩ := w36
    have h0 : ⟪F.N 0, x 3 - x 6⟫ < 0 := by rw [F.inner_sub]; exact k0t1b_neg hD0 u0 d0a hF0
    have h2' : 0 ≤ ⟪F.N 2, x 3 - x 6⟫ := by
      rw [F.inner_sub]
      exact k0t1b_nonneg hq u2 d2 (by linarith only [mul_nonneg (sub_nonneg.2 hmu1) hq.le, hp1])
    exact lexAny_of_L36 F h0 N7b h2' (by rw [v36a]; linarith only [hC2]) (by rw [v36b]; linarith only [hBp]) v36c
  -- case W35: L35
  by_cases w35 : k0t1b_W35 A B a1 b1 c1 (mu * p) (mu * q) p q
  · obtain ⟨hF35, hw⟩ := w35
    have h1 : 0 < ⟪F.N 1, x 3 - x 5⟫ := by rw [F.inner_sub]; exact k0t1b_pos pb1 u1 d1b hF35
    have h0 : ⟪F.N 0, x 3 - x 5⟫ < 0 := by
      rw [F.inner_sub]
      exact k0t1b_neg hD0 u0 d0b (by linarith only [hF35, mul_pos pc1 (mul_pos hmu0 hp)])
    have r10 : 0 < ⟪x 1 - x 0, x 3 - x 5⟫ := by rw [v35a]; exact mul_pos hBp pb1
    have r52 : 0 < ⟪x 5 - x 2, x 3 - x 5⟫ ∨ (⟪x 5 - x 2, x 3 - x 5⟫ = 0 ∧
        (0 < ⟪x 5 - x 2, x 3 - x 4⟫ ∨ (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 4 - x 6⟫))) := by
      rcases hmu1.eq_or_lt with h | h
      · right
        have hm : mu = 1 := h.symm
        refine ⟨by rw [v35d, hm]; ring, Or.inr ⟨by rw [v35e, hm]; ring, ?_⟩⟩
        rw [v35f]; exact hCp
      · left
        rw [v35d]
        exact mul_pos (sub_pos.2 h) (add_pos (mul_pos hAp (pow_pos hp 2))
          (mul_pos (mul_pos hBp hq) (sub_pos.2 hq1)))
    rcases hw with ⟨hc1', hKq⟩ | ⟨hc1', hw'⟩
    · have h5 : ⟪F.N 5, x 3 - x 5⟫ ≤ 0 := by
        rw [F.inner_sub]
        exact k0t1b_nonpos hD5 u5 d5b (by linarith only [mul_nonneg (sub_nonneg.2 hc1') (mul_pos hmu0 hp).le])
      have h5' : ⟪F.N 5, x 3 - x 5⟫ = 0 → ⟪F.N 5, x 3 - x 4⟫ = 0 := by
        intro h0'
        rw [F.inner_sub] at h0' ⊢
        have : (-F.f 5 (x 4)) * ((c1 - 1) * (mu * p)) = 0 := by rw [← d5b, h0', mul_zero]
        have hPz : (c1 - 1) * (mu * p) = 0 :=
          (mul_eq_zero.1 this).resolve_left (neg_pos.2 u5).ne'
        exact k0t1b_zero hD5 d5c hPz
      exact lexAny_of_L35le F h1 h0 h4' h5 h5' r10 (by rw [v35b]; exact add_pos (mul_pos (mul_pos hAp pa1) hp) (mul_pos (mul_pos hBp pb1) (sub_pos.2 hq1)))
        (by rw [v35c]; linarith only [mul_pos (mul_pos hAp (mul_pos hmu0 hp)) hp,
          mul_pos (mul_pos hBp (mul_pos hmu0 hq)) (sub_pos.2 hq1)])
        (by rw [v35g]; linarith only [hKq]) r52
    · have h5 : 0 < ⟪F.N 5, x 3 - x 5⟫ := by
        rw [F.inner_sub]
        exact k0t1b_pos hD5 u5 d5b (mul_pos (sub_pos.2 hc1') (mul_pos hmu0 hp))
      refine lexAny_of_L35gt F h1 h0 h4' h5 r10 ?_ r52
      rw [v35h, v35g]
      rcases hw' with ⟨hk, hs⟩ | ⟨hk, hs⟩
      · exact Or.inl ⟨hs, by linarith only [hk]⟩
      · exact Or.inr ⟨hs, by linarith only [hk]⟩
  -- case W06: L06
  by_cases w06 : k0t1b_W06 A C a1 c1 (mu * p) p q
  · obtain ⟨hs06, hpq'⟩ := w06
    have h1 : ⟪F.N 1, x 3 - x 4⟫ < 0 := by
      rw [F.inner_sub]; exact k0t1b_neg pb1 u1 d1a (by linarith only [hac])
    have h6 : 0 ≤ ⟪F.N 6, x 0 - x 6⟫ := by
      rw [F.inner_sub]; exact k0t1b_nonneg hp u6 d6 (by linarith only [hpq'])
    exact lexAny_of_L06 F h1 h6 (by rw [v06a]; linarith only [mul_pos hAp (sub_pos.2 ha1'), mul_pos hCp pc1])
      (by rw [v06b]; exact hs06) (by rw [v06c]; linarith only [hAC])
  -- case W06b: L06b
  by_cases w06b : k0t1b_W06b A C a1 c1 (mu * p) p q
  · obtain ⟨hs06, hpq', hCw⟩ := w06b
    have h1 : ⟪F.N 1, x 3 - x 4⟫ < 0 := by
      rw [F.inner_sub]; exact k0t1b_neg pb1 u1 d1a (by linarith only [hac])
    have h6 : ⟪F.N 6, x 0 - x 6⟫ < 0 := by
      rw [F.inner_sub]; exact k0t1b_neg hp u6 d6 (by linarith only [hpq'])
    exact lexAny_of_L06b F h1 h6 (by rw [v06a]; linarith only [mul_pos hAp (sub_pos.2 ha1'), mul_pos hCp pc1])
      (by rw [v06b]; exact hs06) (by rw [v06d]; linarith only [hCw]) (by rw [v06e]; linarith only [mul_pos hAp hp])
  exact absurd ⟨hZ, w50, w36, w35, w06, w06b⟩ hres

end Minimality.T24.K0fc
