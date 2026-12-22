module

public import Minimality.A85
public import Minimality.A79

@[expose] public section

set_option autoImplicit false

namespace Minimality.A86

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81
open Minimality.A85

variable {x : Fin 7 → ℝ³}

/-- The lex-view shifted-edge split on rim `1-2-5-3-6` (base `12`, corner `6`): view `(R, -A)`, where
`n2`, `n8`, and the `36` determinant may tie at level 1. -/
theorem shiftSplitLex12536 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : LexPos3 (-⟪F.N 2, R⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0)
    (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ < 0)
    (n6 : 0 < ⟪F.N 6, R⟫)
    (n8 : LexPos3 (-⟪F.N 8, R⟫) (-⟪F.N 8, -(x 0 - x 1)⟫) 0)
    (g53 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) R)
    (g36 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0)
    (z2 : 0 < ⟪x 2 - x 6, R⟫) (z5 : 0 < ⟪x 5 - x 6, R⟫) (z3 : 0 < ⟪x 3 - x 6, R⟫)
    (z1 : 0 < ⟪x 6 - x 1, R⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨d25, d61⟩ := auto_dets F hx hf hR
  have hfac : ∀ t : Fin 9,
      LexPos3 (if A79.patA79 t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if A79.patA79 t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if A79.patA79 t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n2
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n8
  refine Gen.splitAny_of_lex3 F (by norm_num) A79.rimN12536 A79.rimN12536_inj A79.patA79
    (A79.rimN12536_ok _ (by decide) (by decide) (by decide) (by decide) (by decide)) R (-(x 0 - x 1)) 0 hfac
    0 4 (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases A79.rows12536 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z2 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z5 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z5 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z3 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · refine ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z3 ⊢; linarith), ?_⟩
    show LexPos3 (_ * 1 * det3 (x 6 - x 3) (x 2 - x 1) R)
      (_ * 1 * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1))) (_ * 1 * det3 (x 6 - x 3) (x 2 - x 1) 0)
    exact lex_cong g36 (by ring) (by ring) (by simp [det3_z])
  · exact ⟨-1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z1 ⊢; linarith),
      Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩

end Minimality.A86
