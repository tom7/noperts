module

public import Minimality.Type24OffOB1Res45
public import Minimality.Type24OffOB1K0G1Tie
public import Minimality.Type24OffOB1K0G1Face7
public import Minimality.Type24OffOB1K0R4Window
public import Minimality.Type24OffOB1K0R4Edge
public import Minimality.Type24OffOB1K0R4E36

/-!
# Type24OffOB1K0TieLetters

Edge-view lex letters lexAny_of_e32a, e32b, e62, e54 for the type-24 K0 tie strata (metric-free: only facet-sign and rim-depth sign hypotheses). (The tie facts k0r47_T3c_empty, k0r47_T3_third, k0r47_T3a_sub_T2 were deleted with Res47, see TOOLBOX-LEAN.)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ## Letter e32a: view (x3 - x2, x1 - x0), cycle 0 1 6 2 5 -/

def k0tl_L32a : Fin 3 → Lev := ![.pair 3 2, .pair 1 0, .free]
def k0tl_c01625 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]

theorem k0tl_ok32a_z : viewOK k0tl_L32a k0tl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
    [(1, 0, .pos), (4, 0, .pos), (6, 1, .pos), (7, 1, .pos)]
    [[(1, 0, 0, .zero)], [(2, 6, 0, .neg)], [(5, 2, 0, .pos)], [(0, 5, 0, .pos)]] []
    [[(6, 1), (1, 6)]] = true := by decide

theorem k0tl_ok32a_p : viewOK k0tl_L32a k0tl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
    [(1, 0, .pos), (4, 0, .pos), (6, 1, .pos), (7, 1, .pos)]
    [[(1, 0, 0, .pos)], [(2, 6, 0, .neg)], [(5, 2, 0, .pos)], [(0, 5, 0, .pos)]] []
    [[(6, 1), (1, 6)]] = true := by decide

theorem lexAny_of_e32a (F : S0xFac 9 s0x_S24 x) (h1 : 0 < ⟪F.N 1, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (h6 : 0 < ⟪F.N 6, x 1 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 1 - x 0⟫) (t01 : 0 ≤ ⟪x 1 - x 0, x 3 - x 2⟫)
    (r16 : ⟪x 6 - x 1, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 6 - x 1, x 1 - x 0⟫ ≠ 0)
    (r62 : ⟪x 2 - x 6, x 3 - x 2⟫ < 0) (r25 : 0 < ⟪x 5 - x 2, x 3 - x 2⟫)
    (r50 : 0 < ⟪x 0 - x 5, x 3 - x 2⟫) : Gen.LexAny F := by
  have hlr : LexRimFacts F k0tl_L32a ![0, 0, 0] [[(6, 1), (1, 6)]] :=
    k0r4z_lexne _ _ (x 3 - x 2) (x 1 - x 0) 0 r16
  rcases t01.eq_or_lt with h | h
  · exact lexAny_of_view F k0tl_L32a ![0, 0, 0] k0tl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
      [(1, 0, .pos), (4, 0, .pos), (6, 1, .pos), (7, 1, .pos)] ⟨h1, h4, h6, h7⟩
      [[(1, 0, 0, .zero)], [(2, 6, 0, .neg)], [(5, 2, 0, .pos)], [(0, 5, 0, .pos)]]
      ⟨k0r4z_zero _ _ _ h.symm, k0e36_negl _ _ _ r62, k0r4z_pos _ _ _ r25, k0r4z_pos _ _ _ r50⟩
      [] trivial [[(6, 1), (1, 6)]] hlr k0tl_ok32a_z
  · exact lexAny_of_view F k0tl_L32a ![0, 0, 0] k0tl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
      [(1, 0, .pos), (4, 0, .pos), (6, 1, .pos), (7, 1, .pos)] ⟨h1, h4, h6, h7⟩
      [[(1, 0, 0, .pos)], [(2, 6, 0, .neg)], [(5, 2, 0, .pos)], [(0, 5, 0, .pos)]]
      ⟨k0r4z_pos _ _ _ h, k0e36_negl _ _ _ r62, k0r4z_pos _ _ _ r25, k0r4z_pos _ _ _ r50⟩
      [] trivial [[(6, 1), (1, 6)]] hlr k0tl_ok32a_p

/-! ## Letter e32b: view (x3 - x2, x0 - x2), cycle 0 1 6 3 5 -/

def k0tl_L32b : Fin 3 → Lev := ![.pair 3 2, .pair 0 2, .free]
def k0tl_c01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

theorem k0tl_ok32b_1a : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(1, 0, .pos), (4, 0, .pos)]
    [[(1, 0, 0, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(3, 6), (6, 3)]] = true := by decide

theorem k0tl_ok32b_1b : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(1, 0, .pos), (4, 0, .pos)]
    [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(3, 6), (6, 3)]] = true := by decide

theorem k0tl_ok32b_2a : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(1, 0, .pos), (4, 0, .pos)]
    [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(6, 1), (1, 6)]] = true := by decide

theorem k0tl_ok32b_2b : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(1, 0, .pos), (4, 0, .pos)]
    [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(6, 1), (1, 6)]] = true := by decide

theorem lexAny_of_e32b (F : S0xFac 9 s0x_S24 x) (h1 : 0 < ⟪F.N 1, x 3 - x 2⟫) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (t01 : ⟪x 1 - x 0, x 3 - x 2⟫ < 0 ∨ (⟪x 1 - x 0, x 3 - x 2⟫ = 0 ∧ ⟪x 1 - x 0, x 0 - x 2⟫ < 0))
    (r16 : ⟪x 6 - x 1, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 6 - x 1, x 0 - x 2⟫ ≠ 0)
    (r63 : ⟪x 3 - x 6, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 0 - x 2⟫ ≠ 0)
    (r35 : ⟪x 5 - x 3, x 3 - x 2⟫ < 0) (r50 : ⟪x 0 - x 5, x 3 - x 2⟫ < 0)
    (hpk : 0 < ⟪x 6 - x 1, x 3 - x 2⟫ ∨ 0 < ⟪x 3 - x 6, x 3 - x 2⟫) : Gen.LexAny F := by
  have hr1 : LexRimFacts F k0tl_L32b ![0, 0, 0] [[(6, 1), (1, 6)]] :=
    k0r4z_lexne _ _ (x 3 - x 2) (x 0 - x 2) 0 r16
  have hr3 : LexRimFacts F k0tl_L32b ![0, 0, 0] [[(3, 6), (6, 3)]] :=
    k0r4z_lexne _ _ (x 3 - x 2) (x 0 - x 2) 0 r63
  rcases hpk with hp | hp
  · rcases t01 with h | ⟨h, h'⟩
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(1, 0, .pos), (4, 0, .pos)] ⟨h1, h4⟩
        [[(1, 0, 0, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0e36_negl _ _ _ h, k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r50⟩
        [] trivial [[(3, 6), (6, 3)]] hr3 k0tl_ok32b_1a
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(1, 0, .pos), (4, 0, .pos)] ⟨h1, h4⟩
        [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0r4z_zero _ _ _ h, k0e36_negl _ _ _ h', k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35,
          k0e36_negl _ _ _ r50⟩
        [] trivial [[(3, 6), (6, 3)]] hr3 k0tl_ok32b_1b
  · rcases t01 with h | ⟨h, h'⟩
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(1, 0, .pos), (4, 0, .pos)] ⟨h1, h4⟩
        [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0e36_negl _ _ _ h, k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r50⟩
        [] trivial [[(6, 1), (1, 6)]] hr1 k0tl_ok32b_2a
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(1, 0, .pos), (4, 0, .pos)] ⟨h1, h4⟩
        [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0r4z_zero _ _ _ h, k0e36_negl _ _ _ h', k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35,
          k0e36_negl _ _ _ r50⟩
        [] trivial [[(6, 1), (1, 6)]] hr1 k0tl_ok32b_2b

/-! ## Letter e62: view (x6 - x2, x0 - x1), cycle 0 1 6 3 5, vertex 6 on top -/

def k0tl_L62 : Fin 3 → Lev := ![.pair 6 2, .pair 0 1, .free]

theorem k0tl_ok62_Alt : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(3, 0, .pos), (7, 1, .neg)]
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .neg)]] []
    [] = true := by decide

theorem k0tl_ok62_Aeq : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(3, 0, .pos), (7, 1, .neg)]
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .zero)]] []
    [] = true := by decide

theorem k0tl_ok62_Agt : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(3, 0, .pos), (7, 1, .neg)]
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .pos)]] []
    [] = true := by decide

theorem k0tl_ok62_B : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
    [(3, 0, .pos), (7, 1, .neg)]
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(0, 5, 0, .pos)], [(0, 1, 0, .neg)]] []
    [] = true := by decide

theorem lexAny_of_e62 (F : S0xFac 9 s0x_S24 x) (h3 : 0 < ⟪F.N 3, x 6 - x 2⟫) (h7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (r61 : 0 < ⟪x 6 - x 1, x 6 - x 2⟫) (r63 : 0 < ⟪x 6 - x 3, x 6 - x 2⟫)
    (hval : (⟪x 5 - x 3, x 6 - x 2⟫ < 0 ∧ ⟪x 0 - x 5, x 6 - x 2⟫ < 0) ∨
      (0 < ⟪x 0 - x 5, x 6 - x 2⟫ ∧ ⟪x 0 - x 1, x 6 - x 2⟫ < 0)) : Gen.LexAny F := by
  rcases hval with ⟨h35, h05⟩ | ⟨h05, h01⟩
  · rcases lt_trichotomy ⟪x 0 - x 1, x 6 - x 2⟫ 0 with h | h | h
    · exact lexAny_of_view F k0tl_L62 ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(3, 0, .pos), (7, 1, .neg)] ⟨h3, h7⟩
        [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .neg)]]
        ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0e36_negl _ _ _ h35, k0e36_negl _ _ _ h05,
          k0e36_negl _ _ _ h⟩
        [] trivial [] trivial k0tl_ok62_Alt
    · exact lexAny_of_view F k0tl_L62 ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(3, 0, .pos), (7, 1, .neg)] ⟨h3, h7⟩
        [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .zero)]]
        ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0e36_negl _ _ _ h35, k0e36_negl _ _ _ h05,
          k0r4z_zero _ _ _ h⟩
        [] trivial [] trivial k0tl_ok62_Aeq
    · exact lexAny_of_view F k0tl_L62 ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        [(3, 0, .pos), (7, 1, .neg)] ⟨h3, h7⟩
        [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .pos)]]
        ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0e36_negl _ _ _ h35, k0e36_negl _ _ _ h05,
          k0r4z_pos _ _ _ h⟩
        [] trivial [] trivial k0tl_ok62_Agt
  · exact lexAny_of_view F k0tl_L62 ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
      [(3, 0, .pos), (7, 1, .neg)] ⟨h3, h7⟩
      [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(0, 5, 0, .pos)], [(0, 1, 0, .neg)]]
      ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0r4z_pos _ _ _ h05, k0e36_negl _ _ _ h01⟩
      [] trivial [] trivial k0tl_ok62_B

/-! ## Letter e54: view (x5 - x4, x0 - x1), cycle 0 1 2 3 4 -/

def k0tl_L54 : Fin 3 → Lev := ![.pair 5 4, .pair 0 1, .free]
def k0tl_c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem k0tl_ok54_1 : viewOK k0tl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
    [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0tl_ok54_2 : viewOK k0tl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
    [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0tl_ok54_3 : viewOK k0tl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
    [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem lexAny_of_e54 (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 5 - x 4⟫) (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0)
    (h5 : ⟪F.N 5, x 5 - x 4⟫ < 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ < 0)
    (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0) (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 < ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0) ∨
      (⟪x 1 - x 0, x 5 - x 4⟫ < 0 ∧ ⟪x 2 - x 1, x 5 - x 4⟫ < 0 ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0)) :
    Gen.LexAny F := by
  rcases rim with ⟨e01, e12, e23⟩ | ⟨e01, e23⟩ | ⟨e01, e12, e23⟩
  · exact lexAny_of_view F k0tl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] ⟨h0, h1, h5, h7⟩
      [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]]
      ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_pos _ _ _ e23, k0e36_negl _ _ _ r34,
        k0r4z_pos _ _ _ r40⟩
      [] trivial [] trivial k0tl_ok54_1
  · exact lexAny_of_view F k0tl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] ⟨h0, h1, h5, h7⟩
      [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]]
      ⟨k0r4z_pos _ _ _ e01, k0e36_negl _ _ _ e23, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      [] trivial [] trivial k0tl_ok54_2
  · exact lexAny_of_view F k0tl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] ⟨h0, h1, h5, h7⟩
      [[(1, 0, 0, .neg)], [(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]]
      ⟨k0e36_negl _ _ _ e01, k0e36_negl _ _ _ e12, k0e36_negl _ _ _ e23, k0e36_negl _ _ _ r34,
        k0r4z_pos _ _ _ r40⟩
      [] trivial [] trivial k0tl_ok54_3

end Minimality.T24.K0fc
