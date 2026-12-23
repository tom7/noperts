module

public import Minimality.FEndPg

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.H24K.SAT (OB1)
open Minimality.B17 Minimality.B17S9 Minimality.O38SubC Minimality.A42ge Minimality.A41f Minimality.A41f2
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17S8
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.CoverOB1 Minimality.B17Bridge Minimality.O38Pencil Minimality.A33Rows
open Minimality.H38 Minimality.H38b Minimality.A36b

namespace Minimality.SwOpen

variable {x : Fin 7 → ℝ³}

/-! ## pure algebra -/

theorem alg_e (gg gb gc bc YY w d1 e f : ℝ) (hw : 0 < w) (hgb : gb ≤ 0) (hbc : bc ≤ 0)
    (hcap : gg - gc ≤ w * (YY - gc)) (hPP : 0 ≤ gg + w * gb + w * gc + w ^ 2 * bc)
    (hPos : 0 < gg + 2 * w * gc + w ^ 2 * YY) (hd : 0 ≤ d1) (he : 0 < e) (hf : 0 < f)
    (hNP : d1 * (gg + w * gc) + e * (gb + w * bc) + f * (gc + w * YY) = 0) :
    w * (d1 + f) ≤ e := by
  have hB0 : 0 ≤ -(gb + w * bc) := by linarith only [mul_nonneg hw.le (neg_nonneg.2 hbc), hgb, hw, hbc]
  have hCA : gg + w * gc ≤ gc + w * YY := by linarith
  have hAB : w * (-(gb + w * bc)) ≤ gg + w * gc := by linarith only [hPP]
  have hA0 : 0 ≤ gg + w * gc := le_trans (mul_nonneg hw.le hB0) hAB
  have hC0 : 0 < gc + w * YY := by
    by_contra h; push Not at h
    nlinarith only [mul_nonneg hw.le (sub_nonneg.2 hCA), hcap, hPos, h, hw]
  have key : e * (-(gb + w * bc)) = d1 * (gg + w * gc) + f * (gc + w * YY) := by linarith
  have hBpos : 0 < -(gb + w * bc) := by
    by_contra h; push Not at h
    linarith only [mul_nonneg hd hA0, mul_pos hf hC0, mul_nonpos_of_nonneg_of_nonpos he.le h, hNP,
      hd, hA0, hf, hC0, he, h]
  have : w * (d1 + f) * (-(gb + w * bc)) ≤ e * (-(gb + w * bc)) := by
    rw [key]
    linarith only [mul_nonneg hd (sub_nonneg.2 (le_trans hAB (le_refl _))),
      mul_le_mul_of_nonneg_left hAB hd, mul_le_mul_of_nonneg_left (le_trans hAB hCA) hf.le, hd, hAB,
      hCA, hf]
  exact le_of_mul_le_mul_right this hBpos

private theorem gram_N (a b c n : ℝ³) (d' e f w : ℝ) (hn : n = d' • a + e • b + f • c) :
    ⟪n, a + w • c⟫ = d' * (⟪a, a⟫ + w * ⟪a, c⟫) + e * (⟪a, b⟫ + w * ⟪b, c⟫) + f * (⟪a, c⟫ + w * ⟪c, c⟫) ∧
    ⟪a, n⟫ = d' * ⟪a, a⟫ + e * ⟪a, b⟫ + f * ⟪a, c⟫ ∧
    ⟪c, n⟫ = d' * ⟪a, c⟫ + e * ⟪b, c⟫ + f * ⟪c, c⟫ ∧
    ⟪b, n⟫ = d' * ⟪a, b⟫ + e * ⟪b, b⟫ + f * ⟪b, c⟫ ∧
    ⟪n, n⟫ = d' * ⟪a, n⟫ + e * ⟪b, n⟫ + f * ⟪c, n⟫ := by
  subst hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b, real_inner_comm a c, real_inner_comm b c] <;> ring

private theorem gram_PP (a b c : ℝ³) (w : ℝ) :
    ⟪a + w • c, a + w • b⟫ = ⟪a, a⟫ + w * ⟪a, b⟫ + w * ⟪a, c⟫ + w ^ 2 * ⟪b, c⟫ ∧
    ⟪a + w • c, a + w • c⟫ = ⟪a, a⟫ + 2 * w * ⟪a, c⟫ + w ^ 2 * ⟪c, c⟫ := by
  refine ⟨?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a c, real_inner_comm b c] <;> ring

/-! ## data from `FCtx` -/

private theorem d_ge1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) : 1 ≤ Yf x 5 0 := by
  obtain ⟨C, hk, -, hE⟩ := C
  obtain ⟨hq1, ht1, he1, hNP, hK, hL, -⟩ := hE
  have hCR := C.1
  have hr : 1 < Yf x 3 2 := C.2.2.2.2.2.2.2.1
  have hN5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0 := A41f2.d_ge_one F hCR hr hq1 he1 (by linarith) hNP
  have hf5 := F.neg 5 0 (by decide)
  rw [n5_N F] at hN5
  by_contra h; push Not at h
  nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 h) hf5]

private theorem pdata (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) :
    x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) ∧
    ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
  obtain ⟨C, hk, -, hE⟩ := C
  obtain ⟨hq1, ht1, he1, hNP, hK, hL, -⟩ := hE
  have hp := p_pos F
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr_eq]; module
  refine ⟨hRP, ?_⟩
  rw [hRP, real_inner_smul_right] at hNP
  rcases mul_eq_zero.1 hNP with h | h
  · exact absurd h hp.ne'
  · exact h

theorem caps_e (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) :
    omega3 x * (Yf x 5 0 - 1 + Yf x 5 2) ≤ Yf x 5 1 := by
  have hd1 := d_ge1 F C
  obtain ⟨hRP, hNP0⟩ := pdata F C
  obtain ⟨C0, hk, -, hE⟩ := C
  obtain ⟨hq1, ht1, he1, hNP, hK, hL, -⟩ := hE
  have hCR := C0.1
  have hr : 1 < Yf x 3 2 := C0.2.2.2.2.2.2.2.1
  have hO : OB1 x := hCR.1
  have hw := w_pos hCR
  have hp := p_pos F
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨hmr, -⟩ := mirror_rows hCR hq1.le
  obtain ⟨-, -, -, hRH⟩ := crown_pack hCR hr
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hPP : 0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
    rw [hRP, real_inner_smul_left] at hRH
    exact (mul_nonneg_iff_of_pos_left hp).1 hRH
  have hP0 : (x 0 - x 1) + omega3 x • (x 6 - x 1) ≠ 0 := by
    intro h
    rw [h, smul_zero] at hRP
    have h32 : x 3 ≠ x 2 := hx.ne (by decide)
    exact h32 (sub_eq_zero.1 hRP)
  have hPos : 0 < ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ :=
    real_inner_self_pos.2 hP0
  obtain ⟨g1, g2⟩ := gram_PP (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (omega3 x)
  obtain ⟨n1, -⟩ := gram_N (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 5 - x 0) (Yf x 5 0 - 1) (Yf x 5 1)
    (Yf x 5 2) (omega3 x) (hN_eq' F)
  have hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := by
    exact hO.2.2
  rw [g1] at hPP
  rw [g2] at hPos
  rw [n1] at hNP0
  have := alg_e _ _ _ _ _ (omega3 x) (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) hw hO.1 hbc
    (by linarith [hmr]) hPP hPos (by linarith) he hf hNP0
  linarith

private theorem n7Pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) :
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have hc := caps_e F C
  have hd1 := d_ge1 F C
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hN : x 5 - x 0 = capView x (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) := by
    rw [hN_eq' F]; rfl
  rw [hN, Res236K.inner_cap7]
  have hk := F.neg 7 1 (by decide)
  have hw := w_pos C.1.1
  apply mul_pos (neg_pos.2 hk)
  nlinarith only [hc, hf, hw]

theorem b6_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) :
    ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ := by
  obtain ⟨hRP, hNP0⟩ := pdata F C
  obtain ⟨C0, hk, -, hE⟩ := C
  have hCR := C0.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hw := w_pos hCR
  have hRN := (A11.c2Ctx_facts C0).1
  have hB := Split16b.capB_pos F hCR.1 hRN hs ht hx3
  have e1 : ⟪x 2 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫ =
      ⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 6 - x 1, x 5 - x 0⟫ := by
    rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
  have e2 : ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), x 5 - x 0⟫ -
      ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), x 5 - x 0⟫ =
      omega3 x * (⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 6 - x 1, x 5 - x 0⟫) := by
    simp only [inner_add_left, real_inner_smul_left]; ring
  have e3 := real_inner_comm (x 5 - x 0) ((x 0 - x 1) + omega3 x • (x 6 - x 1))
  have : 0 < omega3 x * (⟪x 2 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫) := by
    rw [e1, ← e2]; linarith
  have := (mul_pos_iff_of_pos_left hw).1 this
  linarith

/-! ## the closers -/

theorem mmLong_closer2 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h62 : LL x b d e 6 2) (h25 : LL x b d e 2 5) (h35 : LL x b d e 3 5) (h43 : LL x b d e 4 3) :
    Gen.LexAny F := by
  refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc b d e ?_ ?_
    [(4, 0), (0, 1), (2, 1), (3, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h62
    · exact h25
    · exact h35
    · exact h43

/-! ## the sweep, `d > 1` -/

theorem sweep_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) (hd : 1 < Yf x 5 0) :
    0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
  have h7 := n7Pos F C
  have hB6 := b6_lt F C
  obtain ⟨C0, hk, -, hE⟩ := C
  obtain ⟨hq1, ht1, he1, hNP, hK, hL, -⟩ := hE
  have hCR := C0.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  by_contra hneg; push Not at hneg
  apply hnl
  have hB3 : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ := by
    have e : ⟪x 3 - x 2, x 5 - x 0⟫ = ⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 2 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have := real_inner_comm (x 5 - x 0) (x 3 - x 2)
    linarith
  have hlt : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have e : ⟪x 2 - x 5, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ - ⟪x 5 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hB5 := inner_F5_pos F
  have key : ∀ v w : Fin 7, ⟪x v - x 0, x 5 - x 0⟫ < ⟪x w - x 0, x 5 - x 0⟫ →
      ⟪x v, x 5 - x 0⟫ < ⟪x w, x 5 - x 0⟫ := by
    intro v w h
    rw [inner_sub_left, inner_sub_left] at h; linarith
  have g0 : FD F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 0 := by
    apply lp_neg
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have g4 : FD F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 4 := lp_neg (f5_n4 F)
  have g5 : FD F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 5 := by
    apply lp_neg
    rw [n5_N F]; exact mul_neg_of_pos_of_neg (sub_pos.2 hd) (F.neg 5 0 (by decide))
  have g2 : FD F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 2 := by
    refine fd_of (f5_n2 F).le (fun _ => ?_)
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
  have g3 : FD F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 3 := by
    refine fd_of (f5_n3 F).le (fun _ => ?_)
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have f6 : FU F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 6 := lp_pos (f5_n6 F)
  have f7 : FU F (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 7 := lp_pos h7
  have hc8 : 0 < ⟪F.N 8, x 3 - x 1⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 1 (by decide)]
  have h8 := class8 (a := ⟪F.N 8, x 5 - x 0⟫) (b := ⟪F.N 8, x 1 - x 0⟫) hc8
  have l25 : LL x (x 5 - x 0) (x 1 - x 0) (x 3 - x 1) 2 5 := ll_of_lt (key 2 5 hlt)
  rcases h8 with ⟨f8, h8a⟩ | g8
  · -- facet 8 up
    have e83 : ⟪F.N 8, x 3 - x 0⟫ = ⟪F.N 8, x 4 - x 0⟫ := by
      rw [F.inner_sub, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]
    have e8 : ⟪F.N 8, x 3 - x 0⟫ = s * ⟪F.N 8, x 4 - x 0⟫ + t * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hX := n8_F4_pos F
    have hs1 : s ≤ 1 := by
      by_contra h; push Not at h
      linarith only [mul_pos (sub_pos.2 h) hX, mul_nonneg ht.le h8a, e83, e8, h, hX, ht, h8a]
    have e3 : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
      rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hB4 : ⟪x 4 - x 0, x 5 - x 0⟫ < 0 := by
      by_contra h; push Not at h
      linarith only [mul_nonneg hs.le h, mul_nonneg (sub_nonneg.2 ht1) hB5.le, hB3, hlt, e3, hs, h,
        ht1, hB5]
    have h43 : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
      linarith only [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hB4.le), mul_pos ht hB5, e3, hs1,
        hB4, ht, hB5]
    exact mmLong_closer2 F _ _ _ f6 f7 f8 g2 g3 g4 g5 (ll_of_lt (key 6 2 hB6)) l25
      (ll_of_lt (key 3 5 (by rw [hB3]; exact hlt))) (ll_of_lt (key 4 3 h43))
  · -- facet 8 down
    exact mmShort_closer F _ _ _ f6 f7 g2 g3 g5 g8 l25 (ll_of_lt (key 6 3 (by rw [hB3]; exact hB6)))

/-! ## `d = 1` -/

theorem sweep_eq1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A41f2.FCtx x F s t) (hd : Yf x 5 0 = 1) :
    0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
  obtain ⟨hRP, hNP0⟩ := pdata F C
  obtain ⟨C0, hk, -, hE⟩ := C
  obtain ⟨hq1, ht1, he1, hNP, hK, hL, -⟩ := hE
  have hCR := C0.1
  have hr : 1 < Yf x 3 2 := C0.2.2.2.2.2.2.2.1
  have hO : OB1 x := hCR.1
  have hw := w_pos hCR
  obtain ⟨-, he, hf⟩ := yf_pos' F 5 (by decide)
  obtain ⟨hz6, hz0⟩ := PgAsm.zfacts_pge F hCR hr hq1 he1
  have hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := by
    exact hO.2.2
  obtain ⟨n1, n2, n3, n4, n5⟩ := gram_N (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 5 - x 0) (Yf x 5 0 - 1)
    (Yf x 5 1) (Yf x 5 2) (omega3 x) (hN_eq' F)
  have hz0e : ⟪x 0 - x 1, x 5 - x 0⟫ = 0 := by
    have h2 := n2
    rw [hd] at h2
    linarith only [mul_nonneg he.le (neg_nonneg.2 hO.1), mul_nonneg hf.le (neg_nonneg.2 hO.2.1),
      hz0, h2, he, hf]
  have hNP1 : ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ =
      ⟪x 0 - x 1, x 5 - x 0⟫ + omega3 x * ⟪x 6 - x 1, x 5 - x 0⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (x 5 - x 0) (x 0 - x 1),
      real_inner_comm (x 5 - x 0) (x 6 - x 1)]
  have hz6e : ⟪x 6 - x 1, x 5 - x 0⟫ = 0 := by
    rw [hNP1, hz0e] at hNP0
    rcases mul_eq_zero.1 (by linarith : omega3 x * ⟪x 6 - x 1, x 5 - x 0⟫ = 0) with h | h
    · exact absurd h hw.ne'
    · exact h
  have hNN : ⟪x 5 - x 0, x 5 - x 0⟫ = Yf x 5 1 * ⟪x 2 - x 1, x 5 - x 0⟫ := by
    rw [n5, hz0e, hz6e, hd]; ring
  have hB5 := inner_F5_pos F
  have hz2 : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
    by_contra h; push Not at h
    linarith only [mul_nonpos_of_nonneg_of_nonpos he.le h, hNN, hB5, he, h]
  have e : ⟪x 2 - x 5, x 5 - x 0⟫ = ⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ -
      ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← inner_sub_left, ← inner_sub_left]; congr 1; abel
  rw [e, hz0e, hNN]
  linarith only [mul_pos hz2 (sub_pos.2 he1), hz2, he1]

theorem swOpen38 : A41f2.SwOpen38 := by
  intro x F s t C
  rcases (d_ge1 F C).lt_or_eq with h | h
  · exact sweep_gt F C h
  · exact sweep_eq1 F C h.symm

theorem fEndEmpty_of_strata'
    (hS : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      (A41f2.FCtx x F s t ∧ (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x)) → False) : A38.FEndEmpty :=
  FEndPg.fEndEmpty_of_strata swOpen38 (fun x F s t C h => hS x F s t ⟨C, h⟩)

end Minimality.SwOpen
