module

public import MathlibSubset
public import Minimality.A91

@[expose] public section

set_option autoImplicit false

namespace Minimality.A101q

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A80 Minimality.A81
open Minimality.A85 Minimality.A91

variable {x : Fin 7 → ℝ³}

/-- Split at a three-level lex view (base `12`, corner `6`, rim `1-2-5-3-6`): levels `R, S, U`. -/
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
  have s0 : A79.rimN12536 (0 + 1) = 2 := by decide
  have s2 : A79.rimN12536 (2 + 1) = 3 := by decide
  have s3 : A79.rimN12536 (3 + 1) = 6 := by decide
  intro i hi j hj hjc
  rcases A79.rows12536 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨1, (by simpa only [e1, e4, one_mul] using z2), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, (by simpa only [e2, e4, one_mul] using z5), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, (by simpa only [e2, e4, one_mul] using z5), (by simpa only [s2, e2, s0, e0, mul_one] using g53)⟩
  · exact ⟨1, (by simpa only [e3, e4, one_mul] using z3), (by simpa only [s2, e2, s0, e0, mul_one] using g53)⟩
  · exact ⟨1, (by simpa only [e3, e4, one_mul] using z3), (by simpa only [s3, e3, s0, e0, mul_one] using g36)⟩
  · exact ⟨-1, (by apply lex_cong z1 <;> simp only [e0, e4, inner_sub_left] <;> ring), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩

end Minimality.A101q
