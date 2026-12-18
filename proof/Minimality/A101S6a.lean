module

public import Minimality.A97
public import Minimality.A96

@[expose] public section

set_option autoImplicit false

namespace Minimality.A101q

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81
open Minimality.A85 Minimality.A91

variable {x : Fin 7 → ℝ³}

/-- lex version of `A91.robUniLex_four` -/
theorem robUniLex_four3_101q (z : ZMod 4 → ℝ × ℝ × ℝ) (h1 : LexLt3 (z 3) (z 0)) (h2 : LexLt3 (z 0) (z 1))
    (h3 : LexLt3 (z 3) (z 2)) : RobUniLex z := by
  have hK : ∀ i j, Kk4 i j → LexLt3 (z i) (z j) := by
    intro i j h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h2
    · exact lexLt3_trans h1 h2
    · exact h3
  intro B b c d' hb hbc hcd hd
  have := table4 B b (by omega) c (by omega) d' hd hb hbc hcd
  rcases this with h | h | h | h
  · exact Or.inl (hK _ _ h)
  · exact Or.inr (Or.inl (hK _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hK _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hK _ _ h)))

def rim6321_101q : ZMod 4 → Fin 7 := ![6, 3, 2, 1]
theorem rim6321_inj_101q : Function.Injective rim6321_101q := by decide

/-- Lex `LexAny` leaf on rim `6-3-2-1` (= `1-6-3-2` rotated, minimum `1`): lex levels `b, d1, d2`,
up `{5,7}`, down the rest; depths `1 < 6 < 3`, `1 < 2` lexicographically. -/
theorem lexAny6321_101q (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)
    (n5 : LexPos3 ⟪F.N 5, b⟫ ⟪F.N 5, d1⟫ ⟪F.N 5, d2⟫) (n7 : LexPos3 ⟪F.N 7, b⟫ ⟪F.N 7, d1⟫ ⟪F.N 7, d2⟫)
    (hD : ∀ t ∈ ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫))
    (d16 : LexLt3 (⟪x 1, b⟫, ⟪x 1, d1⟫, ⟪x 1, d2⟫) (⟪x 6, b⟫, ⟪x 6, d1⟫, ⟪x 6, d2⟫))
    (d63 : LexLt3 (⟪x 6, b⟫, ⟪x 6, d1⟫, ⟪x 6, d2⟫) (⟪x 3, b⟫, ⟪x 3, d1⟫, ⟪x 3, d2⟫))
    (d12 : LexLt3 (⟪x 1, b⟫, ⟪x 1, d1⟫, ⟪x 1, d2⟫) (⟪x 2, b⟫, ⟪x 2, d1⟫, ⟪x 2, d2⟫)) :
    Gen.LexAny F := by
  refine ⟨4, inferInstance, rim6321_101q, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, b, d1, d2, by norm_num,
    rim6321_inj_101q, by decide, ?_, hD, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact n5
    · exact n7
  · refine robUniLex_four3_101q _ ?_ ?_ ?_
    · exact d16
    · exact d63
    · exact d12



open Minimality.A86 in
/-- Three-level lex form of `A86.shiftSplitLex12536` (base `12`, corner `6`, rim `1-2-5-3-6`): levels `R, S, U`. -/
theorem split12536L3_101q (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) (S U : ℝ³)
    (n2 : LexPos3 (-⟪F.N 2, R⟫) (-⟪F.N 2, S⟫) (-⟪F.N 2, U⟫))
    (n3 : LexPos3 (-⟪F.N 3, R⟫) (-⟪F.N 3, S⟫) (-⟪F.N 3, U⟫))
    (n4 : LexPos3 (-⟪F.N 4, R⟫) (-⟪F.N 4, S⟫) (-⟪F.N 4, U⟫))
    (n6 : LexPos3 ⟪F.N 6, R⟫ ⟪F.N 6, S⟫ ⟪F.N 6, U⟫)
    (n8 : LexPos3 (-⟪F.N 8, R⟫) (-⟪F.N 8, S⟫) (-⟪F.N 8, U⟫))
    (g53 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) S)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) U))
    (g36 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) S)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) U))
    (z2 : LexPos3 ⟪x 2 - x 6, R⟫ ⟪x 2 - x 6, S⟫ ⟪x 2 - x 6, U⟫)
    (z5 : LexPos3 ⟪x 5 - x 6, R⟫ ⟪x 5 - x 6, S⟫ ⟪x 5 - x 6, U⟫)
    (z3 : LexPos3 ⟪x 3 - x 6, R⟫ ⟪x 3 - x 6, S⟫ ⟪x 3 - x 6, U⟫)
    (z1 : LexPos3 ⟪x 6 - x 1, R⟫ ⟪x 6 - x 1, S⟫ ⟪x 6 - x 1, U⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨d25, d61⟩ := auto_dets F hx hf hR
  have hfac : ∀ t : Fin 9,
      LexPos3 (if A79.patA79 t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if A79.patA79 t then ⟪F.N t, S⟫ else -⟪F.N t, S⟫)
        (if A79.patA79 t then ⟪F.N t, U⟫ else -⟪F.N t, U⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n2
    · simpa [A79.patA79] using n3
    · simpa [A79.patA79] using n4
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n6
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n8
  refine Gen.splitAny_of_lex3 F (by norm_num) A79.rimN12536 A79.rimN12536_inj A79.patA79
    (A79.rimN12536_ok _ (by decide) (by decide) (by decide) (by decide) (by decide)) R S U hfac
    0 4 (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  have e0 : A79.rimN12536 0 = 1 := by decide
  have e1 : A79.rimN12536 1 = 2 := by decide
  have e2 : A79.rimN12536 2 = 5 := by decide
  have e3 : A79.rimN12536 3 = 3 := by decide
  have e4 : A79.rimN12536 4 = 6 := by decide
  have a0 : (0:ZMod 5) + 1 = 1 := by decide
  have a1 : (1:ZMod 5) + 1 = 2 := by decide
  have a2 : (2:ZMod 5) + 1 = 3 := by decide
  have a3 : (3:ZMod 5) + 1 = 4 := by decide
  have a4 : (4:ZMod 5) + 1 = 0 := by decide
  intro i hi j hj hjc
  rcases A79.rows12536 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨1, lex_cong z2 (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, lex_cong z5 (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, lex_cong z5 (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]), lex_cong g53 (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring) (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring) (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring)⟩
  · exact ⟨1, lex_cong z3 (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]), lex_cong g53 (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring) (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring) (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring)⟩
  · exact ⟨1, lex_cong z3 (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]) (by simp [e0, e1, e2, e3, e4]), lex_cong g36 (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring) (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring) (by simp only [e0, e1, e2, e3, e4, a1, a2, a3, a4, a0]; ring)⟩
  · exact ⟨-1, lex_cong z1 (by simp [e0, e1, e2, e3, e4, inner_sub_left]) (by simp [e0, e1, e2, e3, e4, inner_sub_left]) (by simp [e0, e1, e2, e3, e4, inner_sub_left]), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩


end Minimality.A101q
