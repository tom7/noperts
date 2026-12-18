module

public import Minimality.LeafBUV10

@[expose] public section

set_option autoImplicit false

/-!
# LeafBE25: the edge-25 lex view excludes the single failure on one side of `J` (Astra A144 sec. 3b)

View `T = x5 - x2` (edge 25), secondary `x1 - x2` (= `-B`), rim `016435`, positive facets `{1, 3, 4}`.
-/

namespace Minimality.LeafB.E25

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.O38Pencil Minimality.A94 Minimality.A100
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70 Minimality.T24.Corner Minimality.LeafB Minimality.LeafBP3
  Minimality.LeafB.P4b Minimality.FootView012 Minimality.FootView012b Minimality.LeafB.UV10

variable {x : Fin 7 → ℝ³}

/-! ### the rim `0,1,6,4,3,5` -/

def rmE : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
theorem rmE_inj : Function.Injective rmE := by decide
theorem rmE_cyc : S0xCycUD s0x_S24 rmE ({1, 3, 4} : Finset (Fin 9)) {0, 2, 5, 6, 7, 8} := by decide +kernel
theorem rmE_ok : cnfRU 6 [[(1,2)], [(2,3)], [(3,4)], [(4,5)], [(5,0)]] = true := by decide +kernel

/-- rim `016435` (positive facets `{1,3,4}`), the depths strictly ordered `z1 < z6 < z4 < z3 < z5 < z0`. -/
theorem rimE_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (b d : ℝ³)
    (f1 : Q2a ⟪F.N 1, b⟫ ⟪F.N 1, d⟫) (f3 : Q2a ⟪F.N 3, b⟫ ⟪F.N 3, d⟫) (f4 : Q2a ⟪F.N 4, b⟫ ⟪F.N 4, d⟫)
    (g0 : Q2a (-⟪F.N 0, b⟫) (-⟪F.N 0, d⟫)) (g2 : Q2a (-⟪F.N 2, b⟫) (-⟪F.N 2, d⟫))
    (g5 : Q2a (-⟪F.N 5, b⟫) (-⟪F.N 5, d⟫)) (g6 : Q2a (-⟪F.N 6, b⟫) (-⟪F.N 6, d⟫))
    (g7 : Q2a (-⟪F.N 7, b⟫) (-⟪F.N 7, d⟫)) (g8 : Q2a (-⟪F.N 8, b⟫) (-⟪F.N 8, d⟫))
    (z16 : 0 < ⟪x 6 - x 1, b⟫) (z64 : 0 < ⟪x 4 - x 6, b⟫) (z43 : 0 < ⟪x 3 - x 4, b⟫)
    (z35 : 0 < ⟪x 5 - x 3, b⟫) (z50 : 0 < ⟪x 0 - x 5, b⟫) : False := by
  have hLex : ¬ Gen.LexAny F := cr.2.1.1.2.2.2.1
  obtain ⟨e, he, hxe⟩ := generic_e F
  apply hLex
  have hU : ∀ t ∈ ({1, 3, 4} : Finset (Fin 9)), LP F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [Q2a.lex _ f1, Q2a.lex _ f3, Q2a.lex _ f4]
  have hD : ∀ t ∈ ({0, 2, 5, 6, 7, 8} : Finset (Fin 9)), LN F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Q2a.lex _ g0, Q2a.lex _ g2, Q2a.lex _ g5, Q2a.lex _ g6, Q2a.lex _ g7, Q2a.lex _ g8]
  exact lexAny_core (k := 6) F b d e rmE (by norm_num) rmE_inj _ _ rmE_cyc hU hD
    [[(1,2)], [(2,3)], [(3,4)], [(4,5)], [(5,0)]]
    (by
      simp only [CnfP, AllP, AnyP]
      exact ⟨zl_of b d e z16, zl_of b d e z64, zl_of b d e z43, zl_of b d e z35, zl_of b d e z50⟩)
    rmE_ok

/-! ### facet signs at `T = x5 - x2`, secondary `x1 - x2` -/

theorem fTE (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (u v : Fin 7) :
    ⟪F.N t, x u - x v⟫ = F.f t (x u) - F.f t (x v) := by rw [F.inner_sub]

theorem eE_f1 (F : S0xFac 9 s0x_S24 x) (h1 : F.f 1 (x 2) ≤ F.f 1 (x 5)) :
    Q2a ⟪F.N 1, x 5 - x 2⟫ ⟪F.N 1, x 1 - x 2⟫ := by
  rw [fTE, fTE, F.zero 1 1 (by decide)]
  have hn := F.neg 1 2 (by decide)
  rcases h1.lt_or_eq with h | h
  · left; linarith
  · right; refine ⟨by linarith, by linarith⟩

theorem eE_f3 (F : S0xFac 9 s0x_S24 x) : Q2a ⟪F.N 3, x 5 - x 2⟫ ⟪F.N 3, x 1 - x 2⟫ := by
  left; rw [fTE, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]

theorem eE_f4 (F : S0xFac 9 s0x_S24 x) (h4 : F.f 4 (x 2) < F.f 4 (x 5)) :
    Q2a ⟪F.N 4, x 5 - x 2⟫ ⟪F.N 4, x 1 - x 2⟫ := by
  left; rw [fTE]; linarith

theorem eE_g0 (F : S0xFac 9 s0x_S24 x) : Q2a (-⟪F.N 0, x 5 - x 2⟫) (-⟪F.N 0, x 1 - x 2⟫) := by
  left; rw [fTE, F.zero 0 2 (by decide)]; linarith [F.neg 0 5 (by decide)]

theorem eE_g2 (F : S0xFac 9 s0x_S24 x) : Q2a (-⟪F.N 2, x 5 - x 2⟫) (-⟪F.N 2, x 1 - x 2⟫) := by
  right; rw [fTE, fTE, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]
  refine ⟨by ring, ?_⟩
  linarith [F.neg 2 1 (by decide)]

theorem eE_g5 (F : S0xFac 9 s0x_S24 x) : Q2a (-⟪F.N 5, x 5 - x 2⟫) (-⟪F.N 5, x 1 - x 2⟫) := by
  left; rw [fTE, F.zero 5 2 (by decide)]; linarith [F.neg 5 5 (by decide)]

theorem eE_g6 (F : S0xFac 9 s0x_S24 x) : Q2a (-⟪F.N 6, x 5 - x 2⟫) (-⟪F.N 6, x 1 - x 2⟫) := by
  right; rw [fTE, fTE, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
  refine ⟨by ring, ?_⟩
  linarith [F.neg 6 1 (by decide)]

theorem eE_g7 (F : S0xFac 9 s0x_S24 x) : Q2a (-⟪F.N 7, x 5 - x 2⟫) (-⟪F.N 7, x 1 - x 2⟫) := by
  left; rw [fTE, F.zero 7 2 (by decide)]; linarith [F.neg 7 5 (by decide)]

theorem eE_g8 (F : S0xFac 9 s0x_S24 x) (h8 : F.f 8 (x 5) < F.f 8 (x 2)) :
    Q2a (-⟪F.N 8, x 5 - x 2⟫) (-⟪F.N 8, x 1 - x 2⟫) := by
  left; rw [fTE]; linarith

/-! ### depth comparisons from the quad equation -/

theorem eE_depths (T : ℝ³) {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : s < 1) (hs0 : 0 < s) (hst : 1 < s + t) (ht : 0 < t)
    (hK : 0 < -⟪x 5 - x 0, T⟫) (hkey : t * (-⟪x 5 - x 0, T⟫) < (1 - s) * (-⟪x 4 - x 0, T⟫)) :
    0 < ⟪x 3 - x 4, T⟫ ∧ 0 < ⟪x 5 - x 3, T⟫ ∧ 0 < ⟪x 0 - x 5, T⟫ := by
  have e34 : ⟪x 3 - x 4, T⟫ = s * ⟪x 4 - x 0, T⟫ + t * ⟪x 5 - x 0, T⟫ - ⟪x 4 - x 0, T⟫ := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, inner_sub_left, hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e53 : ⟪x 5 - x 3, T⟫ = ⟪x 5 - x 0, T⟫ - (s * ⟪x 4 - x 0, T⟫ + t * ⟪x 5 - x 0, T⟫) := by
    have : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
    rw [this, inner_sub_left, hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e05 : ⟪x 0 - x 5, T⟫ = -⟪x 5 - x 0, T⟫ := by
    rw [← inner_neg_left]; congr 1; abel
  set D := -⟪x 4 - x 0, T⟫ with hD
  set K := -⟪x 5 - x 0, T⟫ with hKd
  have hMT : ⟪x 4 - x 0, T⟫ = -D := by rw [hD]; ring
  have hNT : ⟪x 5 - x 0, T⟫ = -K := by rw [hKd]; ring
  rw [hMT, hNT] at e34 e53
  refine ⟨by rw [e34]; nlinarith, ?_, by rw [e05]; exact hK⟩
  rw [e53]
  have hD0 : 0 < D := by nlinarith [mul_pos ht hK]
  have h1 : 0 < s * D - (1 - t) * K := by
    nlinarith [mul_pos hs0 (sub_pos.2 hs), mul_pos hK (sub_pos.2 hst), mul_pos hs0 hD0,
      mul_pos (sub_pos.2 hs) hD0]
  linarith

/-! ### the edge-25 exclusion -/

theorem edge25_false_cr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (cr : CoreRestDomain x F s t)
    (hs : s < 1) (hst : 1 < s + t)
    (h1 : F.f 1 (x 2) ≤ F.f 1 (x 5)) (h4 : F.f 4 (x 2) < F.f 4 (x 5)) (h8 : F.f 8 (x 5) < F.f 8 (x 2))
    (hK : 0 < -⟪x 5 - x 0, x 5 - x 2⟫)
    (hz6 : 0 < ⟪x 6 - x 1, x 5 - x 2⟫) (hz64 : ⟪x 6 - x 1, x 5 - x 2⟫ < ⟪x 4 - x 1, x 5 - x 2⟫)
    (hkey : t * (-⟪x 5 - x 0, x 5 - x 2⟫) < (1 - s) * (-⟪x 4 - x 0, x 5 - x 2⟫)) : False := by
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := cr.2.2.2.2.2.2.1
  have hs0 : 0 < s := cr.2.2.2.2.1
  have ht0 : 0 < t := cr.2.2.2.2.2.1
  obtain ⟨d43, d35, d50⟩ := eE_depths (x := x) (x 5 - x 2) hx3 hs hs0 hst ht0 hK hkey
  refine rimE_false F cr (x 5 - x 2) (x 1 - x 2) (eE_f1 F h1) (eE_f3 F) (eE_f4 F h4) (eE_g0 F) (eE_g2 F)
    (eE_g5 F) (eE_g6 F) (eE_g7 F) (eE_g8 F h8) hz6 ?_ d43 d35 d50
  have := dep10 (x := x) (x 5 - x 2) 4 6
  linarith

/-- the same at the `LH` level (the leaf context of Part 11 / `UVCtx`) -/
theorem edge25_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t)
    (hs : s < 1) (hst : 1 < s + t)
    (h1 : F.f 1 (x 2) ≤ F.f 1 (x 5)) (h4 : F.f 4 (x 2) < F.f 4 (x 5)) (h8 : F.f 8 (x 5) < F.f 8 (x 2))
    (hK : 0 < -⟪x 5 - x 0, x 5 - x 2⟫)
    (hz6 : 0 < ⟪x 6 - x 1, x 5 - x 2⟫) (hz64 : ⟪x 6 - x 1, x 5 - x 2⟫ < ⟪x 4 - x 1, x 5 - x 2⟫)
    (hkey : t * (-⟪x 5 - x 0, x 5 - x 2⟫) < (1 - s) * (-⟪x 4 - x 0, x 5 - x 2⟫)) : False :=
  edge25_false_cr hL.cr hs hst h1 h4 h8 hK hz6 hz64 hkey

end Minimality.LeafB.E25
