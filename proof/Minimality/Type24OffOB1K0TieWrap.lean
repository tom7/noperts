module

public import Minimality.Type24OffOB1K0TieLetters
public import Minimality.Type24OffOB1K0G1Face7
public import Minimality.Type24OffOB1K0R4Split

/-!
# Type24OffOB1K0TieWrap

K0 tie wrappers: amended edge letters lexAny_of_e54x / e54g1 (e23 >= 0 via free level x3 - x2; g = 1 variant), e62' (facet 3 tie, level 1 by membership), e32ap / e32a0 / e32b0 (T1' views), and frame wrappers k0Q2_cornC, k0Q2_g_ge1, k0R4_Q2_rest (Q2 F0 >= 0 residue) and k0G1_T1p (G1 T1' tie, Z05 != 0, F1 >= 0).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

def k0wl_L54 : Fin 3 → Lev := ![.pair 5 4, .pair 0 1, .pair 3 2]

theorem k0wl_ok54A_1 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54A_1p : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54A_1n : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54A_10 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .zero)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54A_2 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54B_1 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54B_1p : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54B_1n : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54B_10 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .zero)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem k0wl_ok54B_2 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem lexAny_of_e54x (F : S0xFac 9 s0x_S24 x) (h5 : ⟪F.N 5, x 5 - x 4⟫ < 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ < 0)
    (h0 : 0 < ⟪F.N 0, x 5 - x 4⟫) (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0)
    (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0) (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0)) : Gen.LexAny F := by
  have go : ∀ (rf : List (List RimAtom)), viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] rf [] [] = true →
      RimFacts F k0wl_L54 ![0, 0, 0] rf → Gen.LexAny F :=
    fun rf hok hrf => lexAny_of_view F k0wl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] ⟨h0, h1, h5, h7⟩ rf hrf [] trivial [] trivial hok
  rcases rim with ⟨e01, e12, e23⟩ | ⟨e01, e23⟩
  · rcases e23.eq_or_lt with h | h
    · rcases lt_trichotomy ⟪x 3 - x 2, x 0 - x 1⟫ 0 with hl | hl | hl
      · exact go _ k0wl_ok54A_1n ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0e36_negl _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54A_10 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_zero _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54A_1p ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_pos _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    · exact go _ k0wl_ok54A_1 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_pos _ _ _ h,
        k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
  · exact go _ k0wl_ok54A_2 ⟨k0r4z_pos _ _ _ e01, k0e36_negl _ _ _ e23, k0e36_negl _ _ _ r34,
      k0r4z_pos _ _ _ r40⟩

theorem lexAny_of_e54g1 (F : S0xFac 9 s0x_S24 x) (h5 : ⟪F.N 5, x 5 - x 4⟫ = 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ = 0)
    (h7' : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (h0 : 0 < ⟪F.N 0, x 5 - x 4⟫) (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0)
    (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0) (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0)) : Gen.LexAny F := by
  have go : ∀ (rf : List (List RimAtom)), viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)] rf [] [] = true →
      RimFacts F k0wl_L54 ![0, 0, 0] rf → Gen.LexAny F :=
    fun rf hok hrf => lexAny_of_view F k0wl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)] ⟨h0, h1, h5, h7, h7'⟩ rf hrf [] trivial [] trivial hok
  rcases rim with ⟨e01, e12, e23⟩ | ⟨e01, e23⟩
  · rcases e23.eq_or_lt with h | h
    · rcases lt_trichotomy ⟪x 3 - x 2, x 0 - x 1⟫ 0 with hl | hl | hl
      · exact go _ k0wl_ok54B_1n ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0e36_negl _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54B_10 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_zero _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54B_1p ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_pos _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    · exact go _ k0wl_ok54B_1 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_pos _ _ _ h,
        k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
  · exact go _ k0wl_ok54B_2 ⟨k0r4z_pos _ _ _ e01, k0e36_negl _ _ _ e23, k0e36_negl _ _ _ r34,
      k0r4z_pos _ _ _ r40⟩
/-! ### e62' : facet 3 tie at level 0, level 1 positive by membership -/

def k0wl_ff62 : List FacFact := [(3, 0, .zero), (7, 1, .neg)]

theorem k0wl_ok62_Alt : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff62
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .neg)]] []
    [] = true := by decide
theorem k0wl_ok62_Aeq : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff62
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .zero)]] []
    [] = true := by decide
theorem k0wl_ok62_Agt : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff62
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)], [(0, 1, 0, .pos)]] []
    [] = true := by decide
theorem k0wl_ok62_B : viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff62
    [[(6, 1, 0, .pos)], [(6, 3, 0, .pos)], [(0, 5, 0, .pos)], [(0, 1, 0, .neg)]] []
    [] = true := by decide

theorem lexAny_of_e62' (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 6 - x 2⟫ = 0)
    (h7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (r61 : 0 < ⟪x 6 - x 1, x 6 - x 2⟫) (r63 : 0 < ⟪x 6 - x 3, x 6 - x 2⟫)
    (hval : (⟪x 5 - x 3, x 6 - x 2⟫ < 0 ∧ ⟪x 0 - x 5, x 6 - x 2⟫ < 0) ∨
      (0 < ⟪x 0 - x 5, x 6 - x 2⟫ ∧ ⟪x 0 - x 1, x 6 - x 2⟫ < 0)) : Gen.LexAny F := by
  have go : ∀ (rf : List (List RimAtom)), viewOK k0tl_L62 k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff62 rf [] [] = true →
      RimFacts F k0tl_L62 ![0, 0, 0] rf →
      Gen.LexAny F :=
    fun rf hok hrf => lexAny_of_view F k0tl_L62 ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
      k0wl_ff62 ⟨h3, h7⟩ rf hrf [] trivial [] trivial hok
  rcases hval with ⟨h35, h05⟩ | ⟨h05, h01⟩
  · rcases lt_trichotomy ⟪x 0 - x 1, x 6 - x 2⟫ 0 with h | h | h
    · exact go _ k0wl_ok62_Alt ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0e36_negl _ _ _ h35,
        k0e36_negl _ _ _ h05, k0e36_negl _ _ _ h⟩
    · exact go _ k0wl_ok62_Aeq ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0e36_negl _ _ _ h35,
        k0e36_negl _ _ _ h05, k0r4z_zero _ _ _ h⟩
    · exact go _ k0wl_ok62_Agt ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0e36_negl _ _ _ h35,
        k0e36_negl _ _ _ h05, k0r4z_pos _ _ _ h⟩
  · exact go _ k0wl_ok62_B ⟨k0r4z_pos _ _ _ r61, k0r4z_pos _ _ _ r63, k0r4z_pos _ _ _ h05,
      k0e36_negl _ _ _ h01⟩

/-! ### e32a' (levels x3 - x2, x3 - x6, x1 - x0) and e32b0 (facet 1 tie) -/

def k0wl_L32p : Fin 3 → Lev := ![.pair 3 2, .pair 3 6, .pair 1 0]
def k0wl_c01625 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]
def k0wl_c0526 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

theorem k0wl_ok32ap : viewOK k0wl_L32p k0wl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
    [(1, 0, .pos), (4, 0, .pos), (7, 2, .pos)]
    [[(1, 0, 0, .zero)], [(1, 0, 1, .zero)], [(6, 1, 0, .pos)], [(2, 6, 0, .neg)], [(5, 2, 0, .pos)],
      [(0, 5, 0, .pos)]] [] [] = true := by decide

theorem k0wl_ok32a0n : viewOK k0wl_L32p k0wl_c0526 {3, 4, 6, 7, 8} {0, 1, 2, 5}
    [(1, 0, .neg), (4, 0, .pos), (7, 2, .pos)]
    [[(1, 0, 0, .zero)], [(1, 0, 1, .zero)], [(0, 5, 0, .pos)], [(5, 2, 0, .pos)], [(2, 6, 0, .neg)],
      [(0, 6, 0, .neg)]] [] [] = true := by decide

theorem k0wl_ok32a0z : viewOK k0wl_L32p k0wl_c0526 {3, 4, 6, 7, 8} {0, 1, 2, 5}
    [(1, 0, .zero), (4, 0, .pos), (7, 2, .pos)]
    [[(1, 0, 0, .zero)], [(1, 0, 1, .zero)], [(0, 5, 0, .pos)], [(5, 2, 0, .pos)], [(2, 6, 0, .neg)],
      [(0, 6, 0, .neg)]] [] [] = true := by decide

theorem lexAny_of_e32ap (F : S0xFac 9 s0x_S24 x) (h1 : 0 < ⟪F.N 1, x 3 - x 2⟫)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) (h7 : 0 < ⟪F.N 7, x 1 - x 0⟫)
    (t01 : ⟪x 1 - x 0, x 3 - x 2⟫ = 0) (t01' : ⟪x 1 - x 0, x 3 - x 6⟫ = 0)
    (r16 : 0 < ⟪x 6 - x 1, x 3 - x 2⟫) (r62 : ⟪x 2 - x 6, x 3 - x 2⟫ < 0)
    (r25 : 0 < ⟪x 5 - x 2, x 3 - x 2⟫) (r50 : 0 < ⟪x 0 - x 5, x 3 - x 2⟫) : Gen.LexAny F :=
  lexAny_of_view F k0wl_L32p ![0, 0, 0] k0wl_c01625 {1, 3, 4, 6, 7, 8} {0, 2, 5}
    [(1, 0, .pos), (4, 0, .pos), (7, 2, .pos)] ⟨h1, h4, h7⟩
    [[(1, 0, 0, .zero)], [(1, 0, 1, .zero)], [(6, 1, 0, .pos)], [(2, 6, 0, .neg)], [(5, 2, 0, .pos)],
      [(0, 5, 0, .pos)]]
    ⟨k0r4z_zero _ _ _ t01, k0r4z_zero _ _ _ t01', k0r4z_pos _ _ _ r16, k0e36_negl _ _ _ r62,
      k0r4z_pos _ _ _ r25, k0r4z_pos _ _ _ r50⟩
    [] trivial [] trivial k0wl_ok32ap

theorem lexAny_of_e32a0 (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, x 3 - x 2⟫ ≤ 0)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫) (h7 : 0 < ⟪F.N 7, x 1 - x 0⟫)
    (t01 : ⟪x 1 - x 0, x 3 - x 2⟫ = 0) (t01' : ⟪x 1 - x 0, x 3 - x 6⟫ = 0)
    (r50 : 0 < ⟪x 0 - x 5, x 3 - x 2⟫) (r25 : 0 < ⟪x 5 - x 2, x 3 - x 2⟫)
    (r62 : ⟪x 2 - x 6, x 3 - x 2⟫ < 0) (r60 : ⟪x 0 - x 6, x 3 - x 2⟫ < 0) : Gen.LexAny F := by
  rcases h1.lt_or_eq with h | h
  · exact lexAny_of_view F k0wl_L32p ![0, 0, 0] k0wl_c0526 {3, 4, 6, 7, 8} {0, 1, 2, 5}
      [(1, 0, .neg), (4, 0, .pos), (7, 2, .pos)] ⟨h, h4, h7⟩
      [[(1, 0, 0, .zero)], [(1, 0, 1, .zero)], [(0, 5, 0, .pos)], [(5, 2, 0, .pos)],
        [(2, 6, 0, .neg)], [(0, 6, 0, .neg)]]
      ⟨k0r4z_zero _ _ _ t01, k0r4z_zero _ _ _ t01', k0r4z_pos _ _ _ r50, k0r4z_pos _ _ _ r25,
        k0e36_negl _ _ _ r62, k0e36_negl _ _ _ r60⟩
      [] trivial [] trivial k0wl_ok32a0n
  · exact lexAny_of_view F k0wl_L32p ![0, 0, 0] k0wl_c0526 {3, 4, 6, 7, 8} {0, 1, 2, 5}
      [(1, 0, .zero), (4, 0, .pos), (7, 2, .pos)] ⟨h, h4, h7⟩
      [[(1, 0, 0, .zero)], [(1, 0, 1, .zero)], [(0, 5, 0, .pos)], [(5, 2, 0, .pos)],
        [(2, 6, 0, .neg)], [(0, 6, 0, .neg)]]
      ⟨k0r4z_zero _ _ _ t01, k0r4z_zero _ _ _ t01', k0r4z_pos _ _ _ r50, k0r4z_pos _ _ _ r25,
        k0e36_negl _ _ _ r62, k0e36_negl _ _ _ r60⟩
      [] trivial [] trivial k0wl_ok32a0z

/-! e32b0: e32b with facet 1 tied at level 0 (level 1 `x0 - x2` is positive by membership). -/

def k0wl_ff32b0 : List FacFact := [(1, 0, .zero), (4, 0, .pos)]

theorem k0wl_ok32b0_1a : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff32b0
    [[(1, 0, 0, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(3, 6), (6, 3)]] = true := by decide
theorem k0wl_ok32b0_1b : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff32b0
    [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(3, 6), (6, 3)]] = true := by decide
theorem k0wl_ok32b0_2a : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff32b0
    [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(6, 1), (1, 6)]] = true := by decide
theorem k0wl_ok32b0_2b : viewOK k0tl_L32b k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7} k0wl_ff32b0
    [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]] []
    [[(6, 1), (1, 6)]] = true := by decide

theorem lexAny_of_e32b0 (F : S0xFac 9 s0x_S24 x) (h1 : ⟪F.N 1, x 3 - x 2⟫ = 0)
    (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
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
        k0wl_ff32b0 ⟨h1, h4⟩
        [[(1, 0, 0, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0e36_negl _ _ _ h, k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r50⟩
        [] trivial [[(3, 6), (6, 3)]] hr3 k0wl_ok32b0_1a
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        k0wl_ff32b0 ⟨h1, h4⟩
        [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(6, 1, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0r4z_zero _ _ _ h, k0e36_negl _ _ _ h', k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35,
          k0e36_negl _ _ _ r50⟩
        [] trivial [[(3, 6), (6, 3)]] hr3 k0wl_ok32b0_1b
  · rcases t01 with h | ⟨h, h'⟩
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        k0wl_ff32b0 ⟨h1, h4⟩
        [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0e36_negl _ _ _ h, k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35, k0e36_negl _ _ _ r50⟩
        [] trivial [[(6, 1), (1, 6)]] hr1 k0wl_ok32b0_2a
    · exact lexAny_of_view F k0tl_L32b ![0, 0, 0] k0tl_c01635 {1, 3, 4, 8} {0, 2, 5, 6, 7}
        k0wl_ff32b0 ⟨h1, h4⟩
        [[(1, 0, 0, .zero)], [(1, 0, 1, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .neg)], [(0, 5, 0, .neg)]]
        ⟨k0r4z_zero _ _ _ h, k0e36_negl _ _ _ h', k0r4z_pos _ _ _ hp, k0e36_negl _ _ _ r35,
          k0e36_negl _ _ _ r50⟩
        [] trivial [[(6, 1), (1, 6)]] hr1 k0wl_ok32b0_2b


theorem k0Q2_cornC (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha2 : 1 < a2) (hc1 : c1 < 1) (hg : g < 1) : K0CornC x := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi4 hi6 hi0
    rw [(I i).2.1]
    exact mul_pos (k0vb_cB_pos pb1 pb2 pq i hi4 hi0 hi6) hβ
  · intro i
    rw [(I i).2.2, (I i).1]
    have hA : 0 ≤ k0fc_cA a1 a2 p i := by
      fin_cases i <;> simp [k0fc_cA] <;> linarith
    exact ⟨mul_nonneg (k0vb_cC_nn pc1.le pg.le i) hγ.le, mul_nonneg hA hα.le⟩
  · intro i hi
    rw [(I i).2.2]
    have := k0vb_cC_lt hc1 hg i hi
    nlinarith
  · refine ⟨2, ?_⟩
    rw [(I 2).1]
    have : k0fc_cA a1 a2 p 2 = a2 := by simp [k0fc_cA]
    rw [this]; nlinarith

theorem k0Q2_g_ge1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hq1 : q < 1)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (ha2 : 1 < a2) (hC : ¬ K0CornC x) : 1 ≤ g := by
  by_contra hg; push Not at hg
  obtain ⟨pa1, pb1, pc1, -⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hb := k0r4x_b1c1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 hB2
  exact hC (k0Q2_cornC F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 ha2 (by linarith) hg)

theorem k0wl_ip (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (i j k l : Fin 7) :
    ⟪x i - x j, x k - x l⟫ =
      (k0fc_cA a1 a2 p i - k0fc_cA a1 a2 p j) * (k0fc_cA a1 a2 p k - k0fc_cA a1 a2 p l) * ⟪x 0 - x 4, x 0 - x 4⟫ +
      (k0fc_cB b1 b2 q i - k0fc_cB b1 b2 q j) * (k0fc_cB b1 b2 q k - k0fc_cB b1 b2 q l) * ⟪x 3 - x 4, x 3 - x 4⟫ +
      (k0fc_cC c1 g i - k0fc_cC c1 g j) * (k0fc_cC c1 g k - k0fc_cC c1 g l) * ⟪x 6 - x 4, x 6 - x 4⟫ :=
  k0e43_ipij h3 _ _ _ (k0fc_hv_all a1 b1 c1 a2 b2 g p q hx1 hx2 hx5) i j k l

set_option maxHeartbeats 2000000 in
theorem k0wl_Q2_facets (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 g mu q : ℝ}
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = mu • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4))
    (pb1 : 0 < b1) (pc1 : 0 < c1) (pq : 0 < q) (hmu : 1 < mu) (hg : 1 ≤ g) (hb2 : mu * q ≤ 1)
    (hF0 : (mu - 1) * (b1 + c1) ≤ (a1 - 1) * (mu * q + g)) (hD : 0 < mu * q * c1 - b1 * g) :
    0 < ⟪F.N 0, x 5 - x 4⟫ ∧ ⟪F.N 1, x 5 - x 4⟫ < 0 ∧
    mu * ⟪F.N 5, x 5 - x 4⟫ = (g - 1) * F.f 5 (x 4) ∧ mu * ⟪F.N 7, x 5 - x 4⟫ = (g - 1) * F.f 7 (x 4) ∧
    1 < a1 ∧ b1 < mu * q ∧ 0 < mu * (1 - b1) - a1 * (1 - mu * q) ∧
    (g = 1 → ⟪F.N 7, x 0 - x 1⟫ < 0) := by
  have hx5' : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have mu0 : 0 < mu := by linarith
  have g0 : 0 < g := by linarith
  have ha1 : 1 < a1 := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 hmu) (add_pos pb1 pc1),
      mul_nonneg (sub_nonneg.2 h) (add_pos (mul_pos mu0 pq) g0).le]
  -- facet 0
  have n04 := F.neg 0 4 (by decide)
  have n05 := F.neg 0 5 (by decide)
  have L01 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have L02 := k0fc_f_lin F 0 2 mu (mu * q) g hx2
  have L05 := k0fc_f_lin F 0 5 1 q 0 hx5'
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at L01
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at L02
  rw [F.zero 0 0 (by decide)] at L05
  have e6 : (mu * q * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 4)) =
      (-F.f 0 (x 4)) * ((mu * q) * (1 - a1) + b1 * (mu - 1)) := by
    linear_combination (-(mu * q)) * L01 + b1 * L02
  have e3 : (mu * q * c1 - b1 * g) * (F.f 0 (x 3) - F.f 0 (x 4)) =
      F.f 0 (x 4) * (g * (1 - a1) + c1 * (mu - 1)) := by
    linear_combination g * L01 - c1 * L02
  have key : (mu * q * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 3)) =
      F.f 0 (x 4) * ((a1 - 1) * (mu * q + g) - (mu - 1) * (b1 + c1)) := by
    linear_combination e6 - e3
  have hy63 : F.f 0 (x 6) ≤ F.f 0 (x 3) := by
    have : (mu * q * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 3)) ≤ 0 := by
      rw [key]; exact mul_nonpos_of_nonpos_of_nonneg n04.le (by linarith)
    by_contra h; push Not at h
    nlinarith [mul_pos hD (sub_pos.2 h)]
  have hy3 : F.f 0 (x 3) < F.f 0 (x 4) := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg pq.le (sub_nonneg.2 h)]
  have hv0 : mu * (F.f 0 (x 5) - F.f 0 (x 4)) = -F.f 0 (x 4) - g * (F.f 0 (x 6) - F.f 0 (x 4)) := by
    linear_combination mu * L05 - L02
  have o0 : 0 < ⟪F.N 0, x 5 - x 4⟫ := by
    rw [F.inner_sub]
    have : 0 < mu * (F.f 0 (x 5) - F.f 0 (x 4)) := by
      rw [hv0]; nlinarith [mul_pos g0 (sub_pos.2 (lt_of_le_of_lt hy63 hy3))]
    exact (pos_iff_pos_of_mul_pos this).1 mu0
  -- facet 1
  have n12 := F.neg 1 2 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have L12 := k0fc_f_lin F 1 2 mu (mu * q) g hx2
  have L15 := k0fc_f_lin F 1 5 1 q 0 hx5'
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at L12 L15
  have hv1 : mu * (F.f 1 (x 5) - F.f 1 (x 4)) = F.f 1 (x 2) + (g - 1) * F.f 1 (x 4) := by
    linear_combination mu * L15 - L12
  have o1 : ⟪F.N 1, x 5 - x 4⟫ < 0 := by
    rw [F.inner_sub]
    have : mu * (F.f 1 (x 5) - F.f 1 (x 4)) < 0 := by
      rw [hv1]; nlinarith [mul_nonneg (sub_nonneg.2 hg) (neg_nonneg.2 n14.le)]
    exact neg_of_mul_neg_right this mu0.le
  -- facets 5, 7
  have L52 := k0fc_f_lin F 5 2 mu (mu * q) g hx2
  have L55 := k0fc_f_lin F 5 5 1 q 0 hx5'
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at L52
  rw [F.zero 5 6 (by decide)] at L55
  have o5 : mu * ⟪F.N 5, x 5 - x 4⟫ = (g - 1) * F.f 5 (x 4) := by
    rw [F.inner_sub]; linear_combination mu * L55 - L52
  have L72 := k0fc_f_lin F 7 2 mu (mu * q) g hx2
  have L75 := k0fc_f_lin F 7 5 1 q 0 hx5'
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at L72
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at L75
  have o7 : mu * ⟪F.N 7, x 5 - x 4⟫ = (g - 1) * F.f 7 (x 4) := by
    rw [F.inner_sub]; linear_combination mu * L75 - L72
  -- facet 2
  have L21 := k0fc_f_lin F 2 1 a1 b1 c1 hx1
  have L22 := k0fc_f_lin F 2 2 mu (mu * q) g hx2
  have L25 := k0fc_f_lin F 2 5 1 q 0 hx5'
  rw [F.zero 2 0 (by decide)] at L21 L22 L25
  rw [F.zero 2 2 (by decide)] at L22
  rw [F.zero 2 5 (by decide)] at L25
  have hy3' : F.f 2 (x 3) = F.f 2 (x 4) := by
    have : q * (F.f 2 (x 3) - F.f 2 (x 4)) = 0 := by linear_combination -L25
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h pq.ne'
    · linarith
  rw [hy3'] at L21 L22
  have Wsig : 0 < g * (1 - a1) + c1 * (mu - 1) :=
    k0ws_key g0 (F.neg 2 1 (by decide)) (F.neg 2 4 (by decide)) (by linear_combination g * L21 - c1 * L22)
  -- facets 6, 7: the wedge
  have L61 := k0fc_f_lin F 6 1 a1 b1 c1 hx1
  have L62 := k0fc_f_lin F 6 2 mu (mu * q) g hx2
  have L65 := k0fc_f_lin F 6 5 1 q 0 hx5'
  rw [F.zero 6 3 (by decide)] at L61 L62
  rw [F.zero 6 2 (by decide)] at L62
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at L65
  have Br6 : 0 < g * (1 - b1 - a1 * (1 - q)) + c1 * (mu - 1) :=
    k0ws_key g0 (F.neg 6 1 (by decide)) (F.neg 6 4 (by decide))
      (by linear_combination g * L61 - (g * a1 - c1 * mu) * L65 - c1 * L62)
  have L71 := k0fc_f_lin F 7 1 a1 b1 c1 hx1
  rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at L71
  have Br7 : 0 < mu * (1 - b1 - c1) + a1 * (mu * q + g - 1) :=
    k0ws_key mu0 (F.neg 7 1 (by decide)) (F.neg 7 4 (by decide))
      (by linear_combination mu * L71 - a1 * L72)
  have hHs : 0 < mu * (1 - b1) - a1 * (1 - mu * q) := by
    have hM : 0 < mu + g - 1 := by linarith
    have : (mu * (1 - b1) - a1 * (1 - mu * q)) * (mu + g - 1) =
        mu * (g * (1 - b1 - a1 * (1 - q)) + c1 * (mu - 1)) +
          (mu - 1) * (mu * (1 - b1 - c1) + a1 * (mu * q + g - 1)) := by ring
    have h2 : 0 < (mu * (1 - b1) - a1 * (1 - mu * q)) * (mu + g - 1) := by
      rw [this]; have h5 := mul_pos mu0 Br6; have h6 := mul_pos (sub_pos.2 hmu) Br7; linarith
    exact (pos_iff_pos_of_mul_pos h2).2 hM
  have hb12 : b1 < mu * q := by
    rcases le_or_gt a1 mu with ha | ha
    · have hk : 0 < (a1 - 1) * (mu * q - b1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 ha) pb1.le]
      exact sub_pos.1 ((pos_iff_pos_of_mul_pos hk).1 (sub_pos.2 ha1))
    · have hk : 0 < mu * (mu * q - b1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hb2) (sub_nonneg.2 ha.le)]
      exact sub_pos.1 ((pos_iff_pos_of_mul_pos hk).1 mu0)
  refine ⟨o0, o1, o5, o7, ha1, hb12, hHs, ?_⟩
  intro hg1
  subst hg1
  have hmu0 : mu ≠ 0 := mu0.ne'
  have Y0 : F.f 7 (x 0) = (1 + q) * F.f 7 (x 4) := by
    apply mul_left_cancel₀ hmu0
    linear_combination (-1 : ℝ) * L72
  have Y1 : mu * F.f 7 (x 1) = (mu * (1 - b1 - c1) + a1 * (mu * q)) * F.f 7 (x 4) := by
    linear_combination mu * L71 - a1 * L72
  have W : 0 < q + b1 + c1 - a1 * q := by
    nlinarith [mul_pos pq Wsig, mul_nonneg pc1.le (sub_nonneg.2 hb2), mul_pos pq pc1]
  have n74 := F.neg 7 4 (by decide)
  rw [F.inner_sub]
  have : mu * (F.f 7 (x 0) - F.f 7 (x 1)) = mu * (F.f 7 (x 4) * (q + b1 + c1 - a1 * q)) := by
    linear_combination mu * Y0 - Y1
  have h2 := mul_left_cancel₀ hmu0 this
  rw [h2]
  exact mul_neg_of_neg_of_pos n74 W


set_option maxHeartbeats 2000000 in
theorem k0R4_Q2_rest (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s = 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hDK : k0DK x < 0)
    (hb2 : oblX0 x 4 ≤ t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4))
    (hC : ¬ K0CornC x)
    (hF0 : ∀ a1 b1 c1 a2 b2 g : ℝ,
      x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) →
      x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) →
      (a2 - 1) * (b1 + c1) ≤ (a1 - 1) * (b2 + g)) :
    Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hp1' : p = 1 := hpS hs1
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hDKe := k0_mu_DK F hmu
  have hmuB := k0vb_mu_B3 F hmu
  have hmu1 : 1 < mu := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hB3.le]
  have hmut : mu ≤ t := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  have ha2' : 1 < a2 := by rw [ha2, hp1']; linarith
  have hb2le : mu * q ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hmut hq0.le]
  have hF0' := hF0 a1 b1 c1 a2 b2 g hx1 hx2
  have hg1 := k0Q2_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 hB2 ha2' hC
  have hFD := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1
  have hx2' : x 2 - x 4 = mu • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, ha2, hb2', hp1']; simp only [mul_one]
  have hx5' : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) := by rw [hx5, hp1']
  have hmu0 : 0 < mu := by linarith
  rw [ha2, hb2', hp1', mul_one] at hF0'
  rw [hb2'] at hFD
  obtain ⟨o0, o1, o5, o7, ha1, hb12, hHs, o7'⟩ :=
    k0wl_Q2_facets F hx1 hx2' hx5' pb1 pc1 hq0 hmu1 hg1 hb2le hF0' hFD
  have ip := k0wl_ip h3 a1 b1 c1 mu (mu * q) g 1 q hx1 hx2' hx5'
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hα ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hβ ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at ip
  have e01v : ⟪x 1 - x 0, x 5 - x 4⟫ = A * (a1 - 1) + B * (q * b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have e12v : ⟪x 2 - x 1, x 5 - x 4⟫ = A * (mu - a1) + B * (q * (mu * q - b1)) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have e23v : ⟪x 3 - x 2, x 5 - x 4⟫ = B * (q * (1 - mu * q)) - A * mu := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have r34v : ⟪x 4 - x 3, x 5 - x 4⟫ = -(B * q) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have r40v : ⟪x 0 - x 4, x 5 - x 4⟫ = A := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have hAB : 0 < B * q := mul_pos hβ hq0
  have r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0 := by rw [r34v]; linarith
  have r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫ := by rw [r40v]; exact hα
  have e01p : 0 < ⟪x 1 - x 0, x 5 - x 4⟫ := by
    rw [e01v]; nlinarith [mul_pos hα (sub_pos.2 ha1), mul_pos hAB pb1]
  have rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0) := by
    rcases lt_or_ge ⟪x 3 - x 2, x 5 - x 4⟫ 0 with h | h
    · exact Or.inr ⟨e01p, h⟩
    · refine Or.inl ⟨e01p, ?_, h⟩
      rw [e23v] at h
      have h1b : 0 < 1 - mu * q := by
        by_contra h'; push Not at h'
        nlinarith [mul_nonneg hAB.le (neg_nonneg.2 h'), mul_pos hα hmu0]
      have hk : (1 - mu * q) * ⟪x 2 - x 1, x 5 - x 4⟫ =
          A * (mu * (1 - b1) - a1 * (1 - mu * q)) + (mu * q - b1) * ⟪x 3 - x 2, x 5 - x 4⟫ := by
        rw [e12v, e23v]; ring
      have hpos : 0 < (1 - mu * q) * ⟪x 2 - x 1, x 5 - x 4⟫ := by
        rw [hk]
        have h6 := mul_pos hα hHs
        have h7 : 0 ≤ (mu * q - b1) * ⟪x 3 - x 2, x 5 - x 4⟫ :=
          mul_nonneg (sub_pos.2 hb12).le (by rw [e23v]; exact h)
        nlinarith [h6, h7]
      exact (pos_iff_pos_of_mul_pos hpos).1 h1b
  rcases hg1.eq_or_lt with h | h
  · have h5 : ⟪F.N 5, x 5 - x 4⟫ = 0 := by
      have := o5; rw [← h, sub_self, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hmu0.ne'
    have h7 : ⟪F.N 7, x 5 - x 4⟫ = 0 := by
      have := o7; rw [← h, sub_self, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hmu0.ne'
    exact lexAny_of_e54g1 F h5 h7 (o7' h.symm) o0 o1 r34 r40 rim
  · have h5 : ⟪F.N 5, x 5 - x 4⟫ < 0 := by
      refine neg_of_mul_neg_right ?_ hmu0.le
      rw [o5]; exact mul_neg_of_pos_of_neg (sub_pos.2 h) (F.neg 5 4 (by decide))
    have h7 : ⟪F.N 7, x 5 - x 4⟫ < 0 := by
      refine neg_of_mul_neg_right ?_ hmu0.le
      rw [o7]; exact mul_neg_of_pos_of_neg (sub_pos.2 h) (F.neg 7 4 (by decide))
    exact lexAny_of_e54x F h5 h7 o0 o1 r34 r40 rim


set_option maxHeartbeats 2000000 in
theorem k0G1_T1p (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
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
    (hP : vmA x * p * (1 - a1) - vmB x * b1 * q = 0) (hQ : vmC x * c1 = vmB x * b1)
    (hZ : ⟪x 0 - x 5, x 3 - x 2⟫ ≠ 0) (hF1 : 0 ≤ ⟪F.N 1, x 3 - x 2⟫) : Gen.LexAny F := by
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
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu0, -, -, -, -, n74, -, -, -, h7id⟩ := k0g1f_facts F hx1 hx5 h2
  have hAl := k0g1t_vmAl F h3 a2 b2 g hx2
  have hk7 : wKap7 x = q / p := by
    unfold wKap7
    rw [hBe, hGa, hAl, hb2, ha2, hg1, div_eq_div_iff (by positivity) hp.ne']
    ring
  have hwall' : vmC x * q ≤ vmA x * p := by
    rw [hk7, ← mul_div_assoc, div_le_iff₀ hp] at hwall
    exact hwall
  have hmq : 1 < mu * q := by nlinarith
  -- facet 4 and facet 7 signs
  have h4 : 0 < ⟪F.N 4, x 3 - x 2⟫ := by
    have L42 := k0fc_f_lin F 4 2 (mu * p) (mu * q) 1 hx2'
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at L42
    have n43 := F.neg 4 3 (by decide)
    rw [F.inner_sub]
    nlinarith [mul_pos (neg_pos.2 n43) (sub_pos.2 hmq)]
  have ha1' : a1 < 1 := by
    by_contra h; push Not at h
    simp only [vmA, vmB] at hP hAp hBp
    nlinarith [mul_nonneg (mul_pos hAp hp).le (sub_nonneg.2 h), mul_pos (mul_pos hBp pb1) hq]
  have h7 : 0 < ⟪F.N 7, x 1 - x 0⟫ := by
    rw [F.inner_sub]
    have hw : 0 < p * (b1 + c1) + q * (1 - a1) := by
      nlinarith [mul_pos hp (add_pos pb1 pc1), mul_pos hq (sub_pos.2 ha1')]
    have : 0 < p * (F.f 7 (x 1) - F.f 7 (x 0)) := by
      rw [h7id]; nlinarith [mul_pos (neg_pos.2 n74) hw]
    exact (pos_iff_pos_of_mul_pos this).1 hp
  have ip := k0wl_ip h3 a1 b1 c1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5
  simp only [vmA, vmB, vmC] at hP hQ hwall' hAp hBp hCp
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hAp hP hwall' ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hBp hP hQ ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hCp hQ hwall' ip
  have t01 : ⟪x 1 - x 0, x 3 - x 2⟫ = 0 := by
    have v : ⟪x 1 - x 0, x 3 - x 2⟫ =
        A * (a1 - 1) * (-(mu * p)) + B * b1 * (1 - mu * q) + C * c1 * (-1) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]; linear_combination mu * hP - hQ
  have t01' : ⟪x 1 - x 0, x 3 - x 6⟫ = 0 := by
    have v : ⟪x 1 - x 0, x 3 - x 6⟫ = B * b1 - C * c1 := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]; linear_combination (-1 : ℝ) * hQ
  have lvl : ⟪x 1 - x 0, x 0 - x 2⟫ < 0 := by
    have v : ⟪x 1 - x 0, x 0 - x 2⟫ =
        A * (a1 - 1) * (1 - mu * p) + B * b1 * (-(mu * q)) + C * c1 * (-1) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    have : A * (a1 - 1) * (1 - mu * p) + B * b1 * (-(mu * q)) + C * c1 * (-1) =
        A * (a1 - 1) - B * b1 := by linear_combination mu * hP - hQ
    rw [v, this]
    nlinarith [mul_pos hAp (sub_pos.2 ha1'), mul_pos hBp pb1]
  have s1 : ⟪x 6 - x 1, x 3 - x 2⟫ = A * (mu * p) - C := by
    have v : ⟪x 6 - x 1, x 3 - x 2⟫ =
        A * (-a1) * (-(mu * p)) + B * (-b1) * (1 - mu * q) + C * (1 - c1) * (-1) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]; linear_combination (-mu) * hP + hQ
  have s1p : 0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by
    rw [s1]
    nlinarith [mul_pos hCp (sub_pos.2 hq1), mul_nonneg (mul_pos hAp hp).le (sub_nonneg.2 hmu1)]
  have r62 : ⟪x 2 - x 6, x 3 - x 2⟫ < 0 := by
    have v : ⟪x 2 - x 6, x 3 - x 2⟫ =
        A * (mu * p) * (-(mu * p)) + B * (mu * q) * (1 - mu * q) + C * (1 - 1) * (-1) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]
    nlinarith [mul_pos (mul_pos hAp (mul_pos hmu0 hp)) (mul_pos hmu0 hp),
      mul_pos (mul_pos hBp (mul_pos hmu0 hq)) (sub_pos.2 hmq)]
  have r25 : 0 < ⟪x 5 - x 2, x 3 - x 2⟫ := by
    have v : ⟪x 5 - x 2, x 3 - x 2⟫ =
        A * (p - mu * p) * (-(mu * p)) + B * (q - mu * q) * (1 - mu * q) + C * (0 - 1) * (-1) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]
    nlinarith [mul_nonneg (mul_pos (mul_pos hAp hmu0) (mul_pos hp hp)).le (sub_nonneg.2 hmu1),
      mul_nonneg (mul_pos hBp hq).le (mul_nonneg (sub_nonneg.2 hmu1) (sub_pos.2 hmq).le)]
  have r35 : ⟪x 5 - x 3, x 3 - x 2⟫ < 0 := by
    have v : ⟪x 5 - x 3, x 3 - x 2⟫ =
        A * p * (-(mu * p)) + B * (q - 1) * (1 - mu * q) + C * 0 * (-1) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]
    nlinarith [mul_pos (mul_pos hAp hp) (mul_pos hmu0 hp),
      mul_pos (mul_pos hBp (sub_pos.2 hq1)) (sub_pos.2 hmq)]
  have r60 : ⟪x 0 - x 6, x 3 - x 2⟫ < 0 := by
    have v : ⟪x 0 - x 6, x 3 - x 2⟫ = -⟪x 6 - x 1, x 3 - x 2⟫ - ⟪x 1 - x 0, x 3 - x 2⟫ := by
      rw [← inner_neg_left, ← inner_sub_left]
      congr 1; abel
    rw [v, t01]; linarith
  have r63 : ⟪x 3 - x 6, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 0 - x 2⟫ ≠ 0 := by
    have v1 : ⟪x 3 - x 6, x 3 - x 2⟫ = B * (1 - mu * q) + C := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    have v2 : ⟪x 3 - x 6, x 0 - x 2⟫ = B * (-(mu * q)) + C := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    by_contra hh; push Not at hh
    obtain ⟨e1, e2⟩ := hh
    rw [v1] at e1; rw [v2] at e2
    linarith
  rcases lt_or_gt_of_ne hZ with hz | hz
  · rcases hF1.eq_or_lt with h | h
    · exact lexAny_of_e32b0 F h.symm h4 (Or.inr ⟨t01, lvl⟩) (Or.inl s1p.ne') r63 r35 hz (Or.inl s1p)
    · exact lexAny_of_e32b F h h4 (Or.inr ⟨t01, lvl⟩) (Or.inl s1p.ne') r63 r35 hz (Or.inl s1p)
  · rcases hF1.eq_or_lt with h | h
    · exact lexAny_of_e32a0 F h.symm.le h4 h7 t01 t01' hz r25 r62 r60
    · exact lexAny_of_e32ap F h h4 h7 t01 t01' s1p r62 r25 hz


end Minimality.T24.K0fc
