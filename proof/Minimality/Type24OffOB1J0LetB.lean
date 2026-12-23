module

public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1SpineA5q

/-!
# Type24OffOB1J0LetB

Letters for the J0 right-angle pieces in the chord-64 frame (Carbon A131, exact-checked and corrected in nopert229 notes/RISK-OFFOB1-1201.md A131 CHECK: corrected a3, D15 with z2 > z0 or z2 > z6, strict D05): a131_W_tgt1 a131_W_tlt1 a131_D05 a131_D15 a131_VBCm_4rim. Shares the frame defs of Type24OffOB1J0LetA. (workflow lean-batch: haiku PARTIAL -> sonnet PROVED; verified and landed by hand.)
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







/-! ### W: general-metric facet lemmas -/

private theorem j0lb_f2key {A C P α β γ s t nB nC : ℝ}
    (e5 : t * P = nB + (s + t - 1) * P) (e2 : P = α * P + β * nB + γ * nC) :
    γ * (-(C * P) - A * nC) = -(P * (C * γ + A * (1 - α + (s - 1) * β))) := by
  have hB : nB = (1 - s) * P := by linarith
  have h : γ * nC = P * (1 - α + (s - 1) * β) := by linear_combination (-1) * e2 - β * hB
  linear_combination (-A) * h

theorem j0lb_f6key {A C P α β γ s t nA nC : ℝ}
    (e5 : t * P = P + (s + t - 1) * nA) (e2 : P = α * nA + β * P + γ * nC) :
    (s + t - 1) * γ * (-(C * nA) - A * nC) =
      -(P * ((t - 1) * C * γ + A * ((s + t - 1) * (1 - β) + (1 - t) * α))) := by
  have h1 : (s + t - 1) * nA = (t - 1) * P := by linarith
  have h2 : (s + t - 1) * (γ * nC) = P * ((s + t - 1) * (1 - β) + (1 - t) * α) := by
    linear_combination (-(s + t - 1)) * e2 + (-α) * h1
  linear_combination (-C * γ) * h1 - A * h2

theorem j0lb_f2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) : ⟪F.N 2, wV1 x⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have e5 := w_e5 F hd 2
  have e2 := w_e2 F hc h3 hd 2
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  apply w_neg_of F
  rw [F.zero 2 0 (by decide)]
  have key := j0lb_f2key (A := vmA x) (C := vmC x) (P := -F.f 2 (x 4)) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (s := s) (t := t) (nB := F.f 2 (x 3) - F.f 2 (x 4)) (nC := F.f 2 (x 6) - F.f 2 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
  have hpos : 0 < vmC x * vmGa x + vmA x * a131nC2 x s := by
    by_cases hn : a131nC2 x s < 0
    · have := hx2 hn; linarith only [this]
    · linarith only [mul_pos hC hga, mul_nonneg hA.le (not_lt.1 hn), hC, hga, hA, hn]
  have hpos' : 0 < vmC x * vmGa x + vmA x * (1 - vmAl x + (s - 1) * vmBe x) := hpos
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg hga.le hn, key, mul_pos hP hpos', hga, hn, hP, hpos']

private theorem j0lb_f6_neg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) (ht1 : 1 < t)
    (hx6 : a131nC6 x s t < 0 → -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x) :
    ⟪F.N 6, wV1 x⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc h3 hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  apply w_neg_of F
  have key := j0lb_f6key (A := vmA x) (C := vmC x) (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (s := s) (t := t) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
  have hpos : 0 < (t - 1) * vmC x * vmGa x + vmA x * a131nC6 x s t := by
    by_cases hn : a131nC6 x s t < 0
    · have := hx6 hn; linarith only [this]
    · linarith only [mul_pos (mul_pos (sub_pos.2 ht1) hC) hga, mul_nonneg hA.le (not_lt.1 hn), ht1, hC, hga, hA, hn]
  have hpos' : 0 < (t - 1) * vmC x * vmGa x + vmA x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) := hpos
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg hmg.le hn, key, mul_pos hP hpos', hmg, hn, hP, hpos']

private theorem j0lb_f6_pos (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) (ht1 : t < 1)
    (h6 : a131nC6 x s t ≤ 0) : 0 < ⟪F.N 6, wV1 x⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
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
  have hneg : (t - 1) * vmC x * vmGa x + vmA x * a131nC6 x s t < 0 := by
    linarith only [mul_pos (mul_pos (sub_pos.2 ht1) hC) hga, mul_nonneg hA.le (neg_nonneg.2 h6),
      ht1, hC, hga, hA, h6]
  have hneg' : (t - 1) * vmC x * vmGa x + vmA x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) < 0 := hneg
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg hmg.le (neg_nonneg.2 hn), key, mul_pos hP (neg_pos.2 hneg'), hmg, hn,
    hP, hneg']

theorem j0lb_f0 (F : S0xFac 9 s0x_S24 x) (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) :
    ⟪F.N 0, wV1 x⟫ < 0 :=
  w_f0 F (by nlinarith [hx0.2])

theorem j0lb_lex (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hm : 0 < s + t - 1) (hs1 : s < 1) :
    LexLt3 (lexZ F wL (wFr x) 6) (lexZ F wL (wFr x) 0) ∧
    (t * (⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫) = -(s + t - 1) + t * vmAl x + t * vmGa x) ∧
    ⟪x 5, wV1 x⟫ - ⟪x 3, wV1 x⟫ < 0 ∧ ⟪x 2, wV1 x⟫ - ⟪x 3, wV1 x⟫ < 0 ∧
    ⟪x 0, wV1 x⟫ - ⟪x 5, wV1 x⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc h3 hd
  have hal := vm_alpha_pos F hc h3 hd
  have hga := vm_gamma_pos F hc h3 hd
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have l1 : ⟪x 0, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = vmA x := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hA']
    rw [hCA]; ring
  have l0 : ⟪x 0, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 0 := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, vA, vC]; ring
  have d52 : ⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫ = ⟪x 5 - x 4, wV1 x⟫ - ⟪x 2 - x 4, wV1 x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel]
  have d53 : ⟪x 5, wV1 x⟫ - ⟪x 3, wV1 x⟫ = ⟪x 5 - x 4, wV1 x⟫ - ⟪x 3 - x 4, wV1 x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 5 - x 3 = (x 5 - x 4) - (x 3 - x 4) by abel]
  have d23 : ⟪x 2, wV1 x⟫ - ⟪x 3, wV1 x⟫ = ⟪x 2 - x 4, wV1 x⟫ - ⟪x 3 - x 4, wV1 x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel]
  have d05 : ⟪x 0, wV1 x⟫ - ⟪x 5, wV1 x⟫ = ⟪x 0 - x 4, wV1 x⟫ - ⟪x 5 - x 4, wV1 x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 0 - x 5 = (x 0 - x 4) - (x 5 - x 4) by abel]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 4 - x 3⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨l0, Or.inl (by linarith)⟩
  · rw [d52, mul_sub, v5, v2]; ring
  · rw [d53, vB]; nlinarith only [hm, v5, ht]
  · rw [d23, vB, v2]; linarith
  · rw [d05, vA]; nlinarith only [mul_pos ht (sub_pos.2 hs1), hs1, v5, ht]

/-! ### W_tlt1 -/

theorem a131_W_tlt1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4)
    (hs1 : s < 1) (ht1 : t < 1) (h6 : a131nC6 x s t ≤ 0)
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
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, j0lb_f6_pos F hRA hd hm0 ht1 h6,
      w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
    [] trivial [(4, true)] ?_ [[(6, 0)], [(2, 5)]] ⟨l60, l25⟩ (by decide)
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

/-! ### W_tgt1 -/

def j0lbRim5 : ZMod 5 → Fin 7 := ![0, 5, 3, 2, 6]

theorem a131_W_tgt1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (h4 : 1 ≤ oblX0 x 4)
    (hs1 : s < 1) (ht1 : 1 < t)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx6 : a131nC6 x s t < 0 → -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
 : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hRA' := hRA
  obtain ⟨h1, h2, h3⟩ := hRA'
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  have hga := vm_gamma_pos F hc h3 hd
  obtain ⟨l60, -, l53, l23, l05⟩ := j0lb_lex F hRA hd ht0 hm0 hs1
  have lt : ∀ a b : Fin 7, ⟪x a, wV1 x⟫ - ⟪x b, wV1 x⟫ < 0 → LexLt3 (lexZ F wL (wFr x) a) (lexZ F wL (wFr x) b) := by
    intro a b h
    show LexLt3 (⟪x a, wV1 x⟫, ⟪x a, x 0 - x 4⟫, ⟪x a, x 4 - x 3⟫) (⟪x b, wV1 x⟫, ⟪x b, x 0 - x 4⟫, ⟪x b, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  refine lexAny_of_view F wL (wFr x) j0lbRim5 ({3, 4, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, j0lb_f6_neg F hRA hd hm0 ht1 hx6,
      w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
    [] trivial [(4, true)] ?_ [[(5, 3)], [(0, 5)], [(6, 0)], [(2, 3)]]
    ⟨lt 5 3 l53, lt 0 5 l05, l60, lt 2 3 l23⟩ (by decide)
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

/-! ### D05 -/

private theorem j0lb_ip_sub (a b : Fin 7) (w : ℝ³) : ⟪x a, w⟫ - ⟪x b, w⟫ = ⟪x a - x b, w⟫ := (inner_sub_left _ _ _).symm

private theorem j0lb_d05_ip {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ³) :
    t * ⟪w, x 0 - x 5⟫ = (1 - s) * ⟪w, x 0 - x 4⟫ - ⟪w, x 3 - x 4⟫ := by
  have h := w_t5 hd
  have h2 : t • (x 0 - x 5) = (1 - s) • (x 0 - x 4) - (x 3 - x 4) := by
    have : t • (x 0 - x 5) = t • (x 0 - x 4) - t • (x 5 - x 4) := by rw [← smul_sub]; congr 1; abel
    rw [this, h]; module
  have := congrArg (fun v => ⟪w, v⟫) h2
  simpa only [real_inner_smul_right, inner_sub_right] using this

private theorem j0lb_d05_facets (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : s < 1)
    (h5 : 1 ≤ oblX0 x 5) (hn2 : a131nC2 x s < 0)
    (hn7 : (1 - s) * (1 - vmBe x - vmGa x) < vmAl x) :
    ⟪F.N 2, x 6 - x 4⟫ < 0 ∧ ⟪F.N 8, x 0 - x 5⟫ < 0 ∧ ⟪F.N 7, x 0 - x 5⟫ < 0 ∧
    LexPos3 ⟪F.N 5, x 0 - x 5⟫ ⟪F.N 5, x 6 - x 4⟫ ⟪F.N 5, x 0 - x 4⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  have hga := vm_gamma_pos F hc h3 hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    rw [F.inner_sub]
    have hB : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) < 0 := by rw [hh]; exact mul_neg_of_pos_of_neg hP hn2
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hga.le hn, this, hga, hn]
  · have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have e := j0lb_d05_ip hd (F.N 8)
    simp only [F.inner_sub] at e
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
    rw [F.inner_sub]
    have e5 := w_e5 F hd 8
    rw [F.zero 8 4 (by decide), F.zero 8 3 (by decide)] at e5
    have : t * (F.f 8 (x 0) - F.f 8 (x 5)) < 0 := by
      rw [e]; linarith only [mul_pos (sub_pos.2 hs1) (neg_pos.2 f0), hs1, f0]
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg ht0.le hn, this, ht0, hn]
  · have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    have e := j0lb_d05_ip hd (F.N 7)
    have e2 := w_e2 F hc h3 hd 7
    rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
    simp only [F.inner_sub] at e
    rw [F.zero 7 3 (by decide)] at e
    rw [F.inner_sub]
    have hP : 0 < -F.f 7 (x 4) := neg_pos.2 f4
    have key : vmAl x * (t * (F.f 7 (x 0) - F.f 7 (x 5))) =
        (-F.f 7 (x 4)) * ((1 - s) * (1 - vmBe x - vmGa x) - vmAl x) := by
      rw [e]; linear_combination (-(1 - s)) * e2
    have : vmAl x * (t * (F.f 7 (x 0) - F.f 7 (x 5))) < 0 := by
      rw [key]; exact mul_neg_of_pos_of_neg hP (by linarith)
    have h' : t * (F.f 7 (x 0) - F.f 7 (x 5)) < 0 := by
      by_contra hn; push Not at hn; linarith only [mul_nonneg hal.le hn, this, hal, hn]
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg ht0.le hn, h', ht0, hn]
  · have e5 := fac_eval F 5 5
    have e4 := fac_eval F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5 e4
    have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have ha4 := vm_a4_pos F
    rw [F.inner_sub, F.inner_sub, F.inner_sub]
    have hb : 0 < F.f 5 (x 6) - F.f 5 (x 4) := by
      rw [F.zero 5 6 (by decide), e4]; linarith only [mul_pos ha4 (neg_pos.2 f0), ha4, f0]
    have ha : 0 ≤ F.f 5 (x 0) - F.f 5 (x 5) := by
      rw [e5]; linarith only [mul_nonneg (sub_nonneg.2 h5) (neg_pos.2 f0).le, h5, f0]
    rcases ha.eq_or_lt with h | h
    · exact Or.inr ⟨h.symm, Or.inl hb⟩
    · exact Or.inl h

def j0lbRimD : ZMod 4 → Fin 7 := ![0, 4, 6, 2]

def j0lbL05 : Fin 3 → Lev := ![.pair 0 5, .pair 6 4, .pair 0 4]
noncomputable def j0lbFr0 (_ : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![0, 0, 0]

private theorem j0lb_d05_lex (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : s < 1)
    (hz : vmBe x * vmB x < (1 - s) * vmAl x * vmA x) :
    LexLt3 (lexZ F j0lbL05 (j0lbFr0 x) 4) (lexZ F j0lbL05 (j0lbFr0 x) 0) ∧
    LexLt3 (lexZ F j0lbL05 (j0lbFr0 x) 4) (lexZ F j0lbL05 (j0lbFr0 x) 6) ∧
    LexLt3 (lexZ F j0lbL05 (j0lbFr0 x) 6) (lexZ F j0lbL05 (j0lbFr0 x) 2) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have q0 : t * ⟪x 0 - x 4, x 0 - x 5⟫ = (1 - s) * vmA x := by
    rw [j0lb_d05_ip hd, hA', h3]; ring
  have q6 : t * ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    rw [j0lb_d05_ip hd, hCA, hCB]; ring
  have q2 : t * ⟪x 2 - x 4, x 0 - x 5⟫ = (1 - s) * (vmAl x * vmA x) - vmBe x * vmB x := by
    have e1 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
      have := (vm_ABC_pos F).1; unfold vmAl; field_simp
    have e2 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
      have := (vm_ABC_pos F).2.1; unfold vmBe; field_simp
    rw [j0lb_d05_ip hd, e1, e2]
  have p0 : 0 < ⟪x 0 - x 4, x 0 - x 5⟫ := by
    have : 0 < t * ⟪x 0 - x 4, x 0 - x 5⟫ := by rw [q0]; exact mul_pos (sub_pos.2 hs1) hA
    exact (mul_pos_iff_of_pos_left ht0).1 this
  have p6 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    rcases mul_eq_zero.1 q6 with h | h
    · exact absurd h ht0.ne'
    · exact h
  have p2 : 0 < ⟪x 2 - x 4, x 0 - x 5⟫ - ⟪x 6 - x 4, x 0 - x 5⟫ := by
    rw [p6]
    have : 0 < t * ⟪x 2 - x 4, x 0 - x 5⟫ := by rw [q2]; linarith only [hz]
    exact (mul_pos_iff_of_pos_left ht0).1 this |>.trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 4, x 0 - x 5⟫, ⟪x 4, x 6 - x 4⟫, ⟪x 4, x 0 - x 4⟫) (⟪x 0, x 0 - x 5⟫, ⟪x 0, x 6 - x 4⟫, ⟪x 0, x 0 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [j0lb_ip_sub]; exact p0
  · show LexLt3 (⟪x 4, x 0 - x 5⟫, ⟪x 4, x 6 - x 4⟫, ⟪x 4, x 0 - x 4⟫) (⟪x 6, x 0 - x 5⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 0 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    refine ⟨?_, Or.inl ?_⟩
    · rw [j0lb_ip_sub]; exact p6
    · rw [j0lb_ip_sub]; exact hC
  · show LexLt3 (⟪x 6, x 0 - x 5⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 0 - x 4⟫) (⟪x 2, x 0 - x 5⟫, ⟪x 2, x 6 - x 4⟫, ⟪x 2, x 0 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have a1 := j0lb_ip_sub (x := x) 2 4 (x 0 - x 5)
    have a2 := j0lb_ip_sub (x := x) 6 4 (x 0 - x 5)
    linarith

theorem a131_D05 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h5 : 1 ≤ oblX0 x 5)
    (hs1 : s < 1) (hn2 : a131nC2 x s < 0) (hn7 : (1 - s) * (1 - vmBe x - vmGa x) < vmAl x)
    (hz : vmBe x * vmB x < (1 - s) * vmAl x * vmA x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  obtain ⟨g2, g8, g7, g5⟩ := j0lb_d05_facets F hRA hd ht0 hs1 h5 hn2 hn7
  obtain ⟨c40, c46, c62⟩ := j0lb_d05_lex F hRA hd ht0 hs1 hz
  refine lexAny_of_view F j0lbL05 (j0lbFr0 x) j0lbRimD ({0, 1, 4, 5} : Finset (Fin 9))
    ({2, 3, 6, 7, 8} : Finset (Fin 9)) [(2, 1, .neg), (8, 0, .neg), (7, 0, .neg)]
    ⟨g2, g8, g7⟩ [] trivial [(5, true)] ?_ [[(4, 0)], [(4, 6)], [(6, 2)]] ⟨c40, c46, c62⟩ (by decide)
  exact g5

/-! ### D15 -/

def j0lbL15 : Fin 3 → Lev := ![.pair 1 5, .pair 0 4, .pair 3 4]

private theorem j0lb_d15_facets (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hb : t * a131Be1 x < 1) (ha : s + t - 1 < t * a131Al1 x) :
    0 < ⟪F.N 4, x 1 - x 5⟫ ∧ ⟪F.N 8, x 1 - x 5⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  constructor
  · have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    have ex := vm_expand F hc h3 hd 4 1
    have e5 := w_e5 F hd 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at ex
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at e5
    rw [F.inner_sub]
    have hx : F.f 4 (x 1) = a131Be1 x * F.f 4 (x 3) := by unfold a131Be1; linarith only [ex]
    have h5 : t * F.f 4 (x 5) = F.f 4 (x 3) := by linarith
    have : t * (F.f 4 (x 1) - F.f 4 (x 5)) = (-F.f 4 (x 3)) * (t * a131Be1 x - 1) * (-1) := by
      rw [mul_sub, h5, hx]; ring
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg ht0.le (neg_nonneg.2 hn), mul_pos (neg_pos.2 f3) (sub_pos.2 hb),
      this, ht0, hn, f3, hb]
  · have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have ex := vm_expand F hc h3 hd 8 1
    have e5 := w_e5 F hd 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ex
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e5
    rw [F.inner_sub]
    have hx : F.f 8 (x 1) = a131Al1 x * F.f 8 (x 0) := by unfold a131Al1; linarith
    have h5 : t * F.f 8 (x 5) = (s + t - 1) * F.f 8 (x 0) := by linarith
    have : t * (F.f 8 (x 1) - F.f 8 (x 5)) = (t * a131Al1 x - (s + t - 1)) * F.f 8 (x 0) := by
      rw [mul_sub, h5, hx]; ring
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg ht0.le hn, mul_pos (sub_pos.2 ha) (neg_pos.2 f0), this, ht0, hn, ha,
      f0]

theorem a131_D15 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hb : t * a131Be1 x < 1) (ha : s + t - 1 < t * a131Al1 x) (hn7 : ⟪F.N 7, x 1 - x 5⟫ < 0)
    (h40 : ⟪x 4, x 1 - x 5⟫ < ⟪x 0, x 1 - x 5⟫) (h46 : ⟪x 4, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫)
    (h42 : ⟪x 4, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫)
    (h2 : ⟪x 0, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∨ ⟪x 6, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  obtain ⟨g4, g8⟩ := j0lb_d15_facets F hRA hd ht0 hb ha
  have lt : ∀ a b : Fin 7, ⟪x a, x 1 - x 5⟫ < ⟪x b, x 1 - x 5⟫ →
      LexLt3 (lexZ F j0lbL15 (j0lbFr0 x) a) (lexZ F j0lbL15 (j0lbFr0 x) b) := by
    intro a b h
    show LexLt3 (⟪x a, x 1 - x 5⟫, ⟪x a, x 0 - x 4⟫, ⟪x a, x 3 - x 4⟫) (⟪x b, x 1 - x 5⟫, ⟪x b, x 0 - x 4⟫, ⟪x b, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  refine lexAny_of_view F j0lbL15 (j0lbFr0 x) j0lbRimD ({0, 1, 4, 5} : Finset (Fin 9))
    ({2, 3, 6, 7, 8} : Finset (Fin 9)) [(4, 0, .pos), (7, 0, .neg), (8, 0, .neg)]
    ⟨g4, hn7, g8⟩ [] trivial [] trivial [[(4, 0)], [(4, 6)], [(4, 2)], [(0, 2), (6, 2)]]
    ⟨lt 4 0 h40, lt 4 6 h46, lt 4 2 h42, h2.imp (lt 0 2) (lt 6 2)⟩ (by decide)

/-! ### V_BC^- 4-rim -/

noncomputable def j0lbV (x : Fin 7 → ℝ³) : ℝ³ := (1 / vmB x) • (x 3 - x 4) + (1 / vmC x) • (x 6 - x 4)
def j0lbLV : Fin 3 → Lev := ![.free, .pair 0 4, .pair 4 3]
noncomputable def j0lbFrV (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![j0lbV x, 0, 0]
def j0lbRimV : ZMod 4 → Fin 7 := ![5, 2, 6, 3]

private theorem j0lb_vpair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, j0lbV x⟫ * (vmB x * vmC x) =
      vmC x * (F.f k (x 3) - F.f k (x 4)) + vmB x * (F.f k (x 6) - F.f k (x 4)) := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  unfold j0lbV
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  field_simp

private theorem j0lb_vneg (F : S0xFac 9 s0x_S24 x) (k : Fin 9)
    (h : vmC x * (F.f k (x 3) - F.f k (x 4)) + vmB x * (F.f k (x 6) - F.f k (x 4)) < 0) :
    ⟪F.N k, j0lbV x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have e := j0lb_vpair F k
  by_contra hn
  linarith only [mul_nonneg (not_lt.1 hn) (mul_pos hB hC).le, h, e, hB, hC]

private theorem j0lb_vpos (F : S0xFac 9 s0x_S24 x) (k : Fin 9)
    (h : 0 < vmC x * (F.f k (x 3) - F.f k (x 4)) + vmB x * (F.f k (x 6) - F.f k (x 4))) :
    0 < ⟪F.N k, j0lbV x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have e := j0lb_vpair F k
  by_contra hn
  linarith only [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (mul_pos hB hC).le, h, e, hB, hC]

private theorem j0lb_f6nC {P α β γ s t nA nC : ℝ}
    (e5 : t * P = P + (s + t - 1) * nA) (e2 : P = α * nA + β * P + γ * nC) :
    (s + t - 1) * (γ * nC) = P * ((s + t - 1) * (1 - β) + (1 - t) * α) := by
  have h1 : (s + t - 1) * nA = (t - 1) * P := by linarith
  linear_combination (-(s + t - 1)) * e2 + (-α) * h1

set_option maxHeartbeats 4000000 in
theorem j0ld_vfacets (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) :
    ⟪F.N 0, j0lbV x⟫ < 0 ∧ ⟪F.N 1, j0lbV x⟫ < 0 ∧ ⟪F.N 2, j0lbV x⟫ < 0 ∧ ⟪F.N 3, j0lbV x⟫ < 0 ∧
    ⟪F.N 4, j0lbV x⟫ < 0 ∧ ⟪F.N 5, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 6, j0lbV x⟫ ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧
    ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have ha4 := vm_a4_pos F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- f0
    have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
      have e := fac_eval F 0 5
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 0
    rw [F.zero 0 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4) := by linarith only [hc0]
    have eq : vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
        F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4)) := by
      have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
        rw [c4]; linear_combination (-1) * e5
      rw [c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f1
    have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
      have e := fac_eval F 1 4
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
      have e := fac_eval F 1 5
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 1
    rw [F.zero 1 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4 := by linarith only [hb1]
    have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
        F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4) := by
      rw [F.zero 1 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f2
    have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    apply j0lb_vneg F
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB'
    have key : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
        (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
      linear_combination vmC x * vmGa x * hB' + vmB x * hh
    have : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) < 0 := by
      rw [key]
      exact mul_neg_of_pos_of_neg hP hf2
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hga.le hn, this, hga, hn]
  · -- f3
    have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    linarith only [mul_pos hB (neg_pos.2 g), hB, g]
  · -- f4
    have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    linarith only [mul_pos hC (neg_pos.2 g), hC, g]
  · -- f5
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
      have e := fac_eval F 5 5
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 5
    rw [c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4 := by linarith only [ha5]
    have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
        F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
        F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4) := by
      rw [F.zero 5 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f6
    have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    have e5 := w_e5 F hd 6
    have e2 := w_e2 F hc h3 hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    apply j0lb_vpos F
    have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
    have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
      (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
      (by linear_combination e5) (by linear_combination e2)
    have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
    have key : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
        (-F.f 6 (x 4)) * (vmC x * ((s + t - 1) * vmGa x) +
          vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x)) := by
      rw [F.zero 6 3 (by decide)]
      linear_combination vmB x * hn
    have hbr : 0 < vmC x * ((s + t - 1) * vmGa x) + vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) := by
      have h6' := hf6; unfold a131nC6 at h6'; linarith
    have : 0 < (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) := by
      rw [key]; exact mul_pos hP hbr
    exact (mul_pos_iff_of_pos_left hmg).1 this
  · -- f7
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    linarith only [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4), hB, f4, hC]
  · -- f8
    have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'

private theorem j0lb_vlex (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : 1 < t) (hbe : 1 ≤ t * vmBe x) :
    LexLt3 (lexZ F j0lbLV (j0lbFrV x) 5) (lexZ F j0lbLV (j0lbFrV x) 2) ∧
    LexLt3 (lexZ F j0lbLV (j0lbFrV x) 5) (lexZ F j0lbLV (j0lbFrV x) 3) ∧
    LexLt3 (lexZ F j0lbLV (j0lbFrV x) 3) (lexZ F j0lbLV (j0lbFrV x) 6) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hga := vm_gamma_pos F hc h3 hd
  have ht0 : 0 < t := by linarith
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hAB : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have v3 : ⟪x 3 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBB, hBC]; field_simp; ring
  have v6 : ⟪x 6 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hCB, hC']; field_simp; ring
  have v0 : ⟪x 0 - x 4, j0lbV x⟫ = 0 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h3, hAB]; ring
  have v2 : ⟪x 2 - x 4, j0lbV x⟫ = vmBe x + vmGa x := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
    have e2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
    rw [e1, e2]; field_simp
  have v5 : t * ⟪x 5 - x 4, j0lbV x⟫ = 1 := by
    have e := congrArg (fun w => ⟪w, j0lbV x⟫) (w_t5 hd)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [v3, v0] at e; linarith
  have d25 : ⟪x 2, j0lbV x⟫ - ⟪x 5, j0lbV x⟫ = ⟪x 2 - x 4, j0lbV x⟫ - ⟪x 5 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) by abel]
  have d35 : ⟪x 3, j0lbV x⟫ - ⟪x 5, j0lbV x⟫ = ⟪x 3 - x 4, j0lbV x⟫ - ⟪x 5 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel]
  have d63 : ⟪x 6, j0lbV x⟫ - ⟪x 3, j0lbV x⟫ = 0 := by
    rw [← inner_sub_left, show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, inner_sub_left, v6, v3]; ring
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h3
  have a63 : ⟪x 6, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫ = 0 := by
    rw [← inner_sub_left, show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, inner_sub_left, hCA, hBA]; ring
  have b63 : 0 < ⟪x 6, x 4 - x 3⟫ - ⟪x 3, x 4 - x 3⟫ := by
    rw [← inner_sub_left, show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel,
      show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_right, inner_sub_left, hCB, hBB]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 5, j0lbV x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫) (⟪x 2, j0lbV x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [d25, v2]
    nlinarith only [mul_pos ht0 hga, hbe, hga, v5, ht1]
  · show LexLt3 (⟪x 5, j0lbV x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫) (⟪x 3, j0lbV x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [d35, v3]
    nlinarith only [ht1, v5]
  · show LexLt3 (⟪x 3, j0lbV x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 4 - x 3⟫) (⟪x 6, j0lbV x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨d63, Or.inr ⟨a63, b63⟩⟩

theorem a131_VBCm_4rim (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : 1 < s) (ht1 : 1 < t) (hn2 : a131nC2 x s ≤ 0) (hbe : 1 ≤ t * vmBe x)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    j0ld_vfacets F hRA hd hm0 (by
      obtain ⟨_, hB, hC⟩ := vm_ABC_pos F
      have hga := vm_gamma_pos F ⟨hRA.1, hRA.2.1⟩ hRA.2.2 hd
      nlinarith only [mul_pos hC hga, mul_nonneg hB.le (neg_nonneg.2 hn2), hB, hn2, hs1, hC, hga]) hc0 hb1 ha5 hf6
  obtain ⟨l52, l53, l36⟩ := j0lb_vlex F hRA hd ht1 hbe
  refine lexAny_of_view F j0lbLV (j0lbFrV x) j0lbRimV ({6, 7} : Finset (Fin 9))
    ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero)]
    ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ [] trivial [] trivial [[(5, 2)], [(5, 3)], [(3, 6)]]
    ⟨l52, l53, l36⟩ (by decide)

end Minimality.T24.OSpec
