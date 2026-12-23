module

public import MathlibSubset
public import Minimality.A581
public import Minimality.A72

@[expose] public section

set_option autoImplicit false

/-!
# A80: split 125346/16/5 at the lex view (M, -A), M = x4 - x0, A = x0 - x1
-/

namespace Minimality.A80

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72

variable {x : Fin 7 → ℝ³}

theorem lex_cong {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    LexPos3 a' b' c' := by subst ha hb hc; exact h

/-- Facets 3 and 4 vanish at `M = x4 - x0`. -/
theorem nM3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; simp
theorem nM4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; simp

theorem n3_tiltA (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 3 0 (by decide)]
  nlinarith [F.neg 3 1 (by decide)]

/-- Facet table at `M` with facets 3 and 4 tied at level 1 and decided by the tilt. -/
theorem facsM (F : S0xFac 9 s0x_S24 x) (R : ℝ³)
    (n0 : ⟪F.N 0, R⟫ < 0) (n1 : ⟪F.N 1, R⟫ < 0) (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ = 0)
    (n4 : ⟪F.N 4, R⟫ = 0) (n5 : 0 < ⟪F.N 5, R⟫) (n6 : 0 < ⟪F.N 6, R⟫) (n7 : 0 < ⟪F.N 7, R⟫)
    (n8 : 0 < ⟪F.N 8, R⟫) :
    ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if patU t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
  intro t
  have h4 := n4_tiltA F
  have h3 := n3_tiltA F
  fin_cases t
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inr ⟨by simp [patU, n3], Or.inl (by rw [inner_neg_right]; simp [patU]; linarith)⟩
  · exact Or.inr ⟨by simp [patU, n4], Or.inl (by rw [inner_neg_right]; simp [patU]; linarith)⟩
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)
  · exact Or.inl (by simp [patU]; linarith)

theorem det3_z (e u : ℝ³) : det3 e u 0 = 0 := by simp only [det3_expand, PiLp.zero_apply]; ring

theorem a80s0 : rim6 (0 + 1) = 2 := by decide
private theorem a80s1 : rim6 (1 + 1) = 5 := by decide
private theorem a80s2 : rim6 (2 + 1) = 3 := by decide
theorem a80s3 : rim6 (3 + 1) = 4 := by decide
private theorem a80s4 : rim6 (4 + 1) = 6 := by decide
private theorem a80s5 : rim6 (5 + 1) = 1 := by decide
theorem a80r0 : rim6 0 = 1 := by decide
private theorem a80r1 : rim6 1 = 2 := by decide
private theorem a80r2 : rim6 2 = 5 := by decide
theorem a80r3 : rim6 3 = 3 := by decide
private theorem a80r4 : rim6 4 = 4 := by decide
private theorem a80r5 : rim6 5 = 6 := by decide

/-- The rim row argument for a split with tilt direction `-(x 0 - x 1)` and base direction `R`. -/
theorem splitMA_of_lex (F : S0xFac 9 s0x_S24 x) (R : ℝ³)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if patU t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫))
    (d12 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (-(x 0 - x 1))) 0)
    (g25 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (-(x 0 - x 1))) 0)
    (g53 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) R))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (g34 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) R))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (g46 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) R))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (z1 : LexPos3 ⟪x 5 - x 1, R⟫ ⟪x 5 - x 1, -(x 0 - x 1)⟫ 0)
    (z2 : LexPos3 ⟪x 5 - x 2, R⟫ ⟪x 5 - x 2, -(x 0 - x 1)⟫ 0)
    (z3 : LexPos3 ⟪x 3 - x 5, R⟫ ⟪x 3 - x 5, -(x 0 - x 1)⟫ 0)
    (z4 : LexPos3 ⟪x 4 - x 5, R⟫ ⟪x 4 - x 5, -(x 0 - x 1)⟫ 0)
    (z6 : LexPos3 ⟪x 6 - x 5, R⟫ ⟪x 6 - x 5, -(x 0 - x 1)⟫ 0) : Gen.SplitAny F := by
  refine Gen.splitAny_of_lex3 F (by norm_num) rim6 rim6_inj patU rim6_patU R (-(x 0 - x 1)) 0 hfac
    5 2 (by decide) (by decide) (-det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rowsK5 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-1, lex_cong z1 ?_ ?_ ?_, lex_cong d12 ?_ ?_ ?_⟩ <;>
      simp only [a80r0, a80r2, a80r5, a80s0, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨-1, lex_cong z2 ?_ ?_ ?_, lex_cong d12 ?_ ?_ ?_⟩ <;>
      simp only [a80r0, a80r1, a80r2, a80r5, a80s0, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨-1, lex_cong z2 ?_ ?_ ?_, lex_cong g25 ?_ ?_ ?_⟩ <;>
      simp only [a80r1, a80r2, a80r5, a80s1, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨1, lex_cong z3 ?_ ?_ ?_, lex_cong g53 ?_ ?_ ?_⟩ <;>
      simp only [a80r2, a80r3, a80r5, a80s2, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨1, lex_cong z3 ?_ ?_ ?_, lex_cong g34 ?_ ?_ ?_⟩ <;>
      simp only [a80r2, a80r3, a80r5, a80s3, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨1, lex_cong z4 ?_ ?_ ?_, lex_cong g34 ?_ ?_ ?_⟩ <;>
      simp only [a80r2, a80r3, a80r4, a80r5, a80s3, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨1, lex_cong z4 ?_ ?_ ?_, lex_cong g46 ?_ ?_ ?_⟩ <;>
      simp only [a80r2, a80r4, a80r5, a80s4, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring
  · refine ⟨1, lex_cong z6 ?_ ?_ ?_, lex_cong g46 ?_ ?_ ?_⟩ <;>
      simp only [a80r2, a80r4, a80r5, a80s4, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> ring

theorem splitMA (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f)
    (hM : x 4 - x 0 = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, x 4 - x 0⟫ < 0) (n6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (n8 : 0 < ⟪F.N 8, x 4 - x 0⟫)
    (g25 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (-(x 0 - x 1))) 0)
    (g53 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (g34 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (g46 : LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (-(x 0 - x 1)))) 0)
    (z1 : LexPos3 ⟪x 5 - x 1, x 4 - x 0⟫ ⟪x 5 - x 1, -(x 0 - x 1)⟫ 0)
    (z2 : LexPos3 ⟪x 5 - x 2, x 4 - x 0⟫ ⟪x 5 - x 2, -(x 0 - x 1)⟫ 0)
    (z3 : LexPos3 ⟪x 3 - x 5, x 4 - x 0⟫ ⟪x 3 - x 5, -(x 0 - x 1)⟫ 0)
    (z4 : LexPos3 ⟪x 4 - x 5, x 4 - x 0⟫ ⟪x 4 - x 5, -(x 0 - x 1)⟫ 0)
    (z6 : LexPos3 ⟪x 6 - x 5, x 4 - x 0⟫ ⟪x 6 - x 5, -(x 0 - x 1)⟫ 0) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hM
  have d12 := auto_det12 F hx hM
  have hfac := facsM F (x 4 - x 0) n0 n1 n2 (nM3 F) (nM4 F) n5 n6 n7 n8
  have d12L : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) (-(x 0 - x 1))) 0 :=
    Or.inl d12
  exact splitMA_of_lex F (x 4 - x 0) hfac d12L g25 g53 g34 g46 z1 z2 z3 z4 z6

end Minimality.A80
