module

public import Minimality.Type24OffOB1J0LetB

/-!
# Type24OffOB1J0Wf6

J0 W letter generalized: j0r4_Wf6pos = a131_W_tlt1 with (t < 1, nC6 <= 0) replaced by wC = (t - 1) C ga + A nC6 < 0 (the facet-6 step via the t-free identity j0lb_f6key; t < 1 is used nowhere else); j0r4_Wf6pos_min drops the unused hs, h5; j0r4_W_tlt1_of_Wf6pos shows it is a strict generalization.  Covers regime IV / III W faces with t >= 1 (RISK-OFFOB1-1201 J0 REGIMES I III IV: DERIVED REGIONS).  TODO lint: j0r4_Wf6pos keeps hs, h5 (use _min).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem j0r4_f6_pos_of_hw (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hw : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0) : 0 < ⟪F.N 6, wV1 x⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc h3 hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  apply w_pos_of F
  have key := j0lb_f6key (A := vmA x) (C := vmC x) (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (s := s) (t := t) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
  have hneg' : (t - 1) * vmC x * vmGa x + vmA x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) < 0 := by
    have : (t - 1) * vmC x * vmGa x + vmA x * a131nC6 x s t < 0 := by linarith
    exact this
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hmg.le (neg_nonneg.2 hn), key, mul_pos hP (neg_pos.2 hneg')]

theorem j0r4_Wf6pos (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hs1 : s < 1)
    (hw : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hm : (s + t - 1) < t * (vmAl x + vmGa x)) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hRA' := hRA
  obtain ⟨h1, h2, h3⟩ := hRA'
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  obtain ⟨l60, hd52, -, -, -⟩ := j0lb_lex F hRA hd ht0 hm0 hs1
  have l25 : LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 5) := by
    show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have : 0 < t * (⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫) := by rw [hd52]; linarith
    have := (mul_pos_iff_of_pos_left ht0).1 this
    linarith
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  refine lexAny_of_view F wL (wFr x) wRim ({3, 4, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, j0r4_f6_pos_of_hw F hRA hd hm0 hw,
      w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
    [] trivial [(4, true)] ?_ [[(6, 0)], [(2, 5)]] ⟨l60, l25⟩ (by decide)
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

theorem j0r4_Wf6pos_min (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (hs1 : s < 1)
    (hw : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hm : (s + t - 1) < t * (vmAl x + vmGa x)) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hRA' := hRA
  obtain ⟨h1, h2, h3⟩ := hRA'
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  obtain ⟨l60, hd52, -, -, -⟩ := j0lb_lex F hRA hd ht0 hm0 hs1
  have l25 : LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 5) := by
    show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have : 0 < t * (⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫) := by rw [hd52]; linarith
    have := (mul_pos_iff_of_pos_left ht0).1 this
    linarith
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  refine lexAny_of_view F wL (wFr x) wRim ({3, 4, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, j0r4_f6_pos_of_hw F hRA hd hm0 hw,
      w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
    [] trivial [(4, true)] ?_ [[(6, 0)], [(2, 5)]] ⟨l60, l25⟩ (by decide)
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

theorem j0r4_hw_of_tlt1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t < 1)
    (h6 : a131nC6 x s t ≤ 0) : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  nlinarith [mul_pos (mul_pos (sub_pos.2 ht1) hC) hga, mul_nonneg hA.le (neg_nonneg.2 h6)]

/-- strict generalization: W_tlt1 follows. -/
theorem j0r4_W_tlt1_of_Wf6pos (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : s < 1) (ht1 : t < 1) (h6 : a131nC6 x s t ≤ 0)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hm : (s + t - 1) < t * (vmAl x + vmGa x)) : Gen.LexAny F :=
  j0r4_Wf6pos F hRA hd hs ht0 hst h4 h5 hs1 (j0r4_hw_of_tlt1 F hRA hd ht1 h6) hx0 hx2 hx7 hm

end Minimality.T24.OSpec
