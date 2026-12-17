module

public import Minimality.A42lt
public import Minimality.A38b

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j Minimality.A42lt Minimality.A38b Minimality.B2Pos

namespace Minimality.PltALt1

variable {x : Fin 7 → ℝ³}

/-- `n5(M) <= 0` for `a >= 1`, with equality at `a = 1`. -/
theorem mN5_le (F : S0xFac 9 s0x_S24 x) (ha : 1 ≤ Yf x 4 0) :
    ⟪F.N 5, x 4 - x 0⟫ ≤ 0 ∧ (Yf x 4 0 = 1 → ⟪F.N 5, x 4 - x 0⟫ = 0) := by
  have e := b17_frep F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 := F.neg 5 0 (by decide)
  rw [(yf_obl F 4).1] at ha
  refine ⟨?_, fun h1 => ?_⟩
  · rw [F.inner_sub]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (neg_nonneg.2 h0.le)]
  · rw [(yf_obl F 4).1] at h1
    rw [F.inner_sub]
    rw [h1] at e
    nlinarith

/-- the nine facet inputs of rim `0625` at `(M, A, e)`, version with `a >= 1`. -/
theorem rimM_close' (F : S0xFac 9 s0x_S24 x) (ha : 1 ≤ Yf x 4 0) (h6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (h7 : 0 < ⟪F.N 7, x 4 - x 0⟫) (e : ℝ³) (prs : List (ℕ × ℕ))
    (h : ∀ p ∈ prs, LL x (x 4 - x 0) (x 0 - x 1) e (A38.rimM0625 (p.1 : ℕ)) (A38.rimM0625 (p.2 : ℕ)))
    (hok : pairsRU 4 prs = true) : Gen.LexAny F := by
  have a3 : 0 < ⟪F.N 3, x 0 - x 1⟫ := by have := mA3 F; rw [inner_neg_right] at this; linarith
  have a4 : 0 < ⟪F.N 4, x 0 - x 1⟫ := by have := mA4 F; rw [inner_neg_right] at this; linarith
  have a5 : 0 < -⟪F.N 5, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; have := F.neg 5 0 (by decide); linarith
  refine A38.rimM0625_closer F (x 4 - x 0) (x 0 - x 1) e ?_ ?_ prs h hok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_tie (f4_n3 F) a3
    · exact lp_tie (mN4 F) a4
    · exact lp_pos h6
    · exact lp_pos h7
    · exact lp_pos (n8_F4_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (mN0 F)
    · exact lp_neg (mN1 F)
    · exact lp_neg (f4_n2 F)
    · obtain ⟨hle, heq⟩ := mN5_le F ha
      rcases hle.lt_or_eq with hl | hl
      · exact lp_neg hl
      · have := heq (by
          rcases ha.lt_or_eq with h1 | h1
          · exact absurd hl (mN5 F h1).ne
          · exact h1.symm)
        exact lp_tie (by rw [this]; ring) a5

theorem pltALt1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} : PltALt1 x F s t := by
  intro h hpd ht1
  by_contra ha
  push Not at ha
  have hF := h.1
  have hs := h38_hs hF
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  apply hnl
  have hyu : 0 < ⟪x 2 - x 5, x 3 - x 5⟫ := by
    obtain ⟨-, -, -, -, h1 | h1 | h1⟩ := h
    · rcases h1.1 with h2 | h2
      · linarith
      · linarith [h2.1]
    · exact h1.1.2.1
    · exact h1.1.2.1
  have hO := h.2.1
  have hyN : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := hO.1
    rw [show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_left] at this
    linarith
  have huN : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by rw [real_inner_comm]; exact hO.2
  have hNN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    apply real_inner_self_pos.2
    intro h0
    have := h38_hb2 hF
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have hM : s • (x 4 - x 0) = (x 3 - x 5) + (1 - t) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, h38_hx3 hF]; module
  have hv : ∀ v : ℝ³, s * ⟪v, x 4 - x 0⟫ = ⟪v, x 3 - x 5⟫ + (1 - t) * ⟪v, x 5 - x 0⟫ := by
    intro v
    have := congrArg (fun w => ⟪v, w⟫) hM
    simp only [inner_add_right, real_inner_smul_right] at this
    exact this
  have hb4 : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by
    have := hv (x 5 - x 0)
    have h1 : 0 < s * ⟪x 5 - x 0, x 4 - x 0⟫ := by
      rw [this]; nlinarith [mul_pos (sub_pos.2 ht1) hNN]
    exact pos_of_mul_pos_right h1 hs.le
  have hy4 : 0 < ⟪x 2 - x 5, x 4 - x 0⟫ := by
    have := hv (x 2 - x 5)
    have h1 : 0 < s * ⟪x 2 - x 5, x 4 - x 0⟫ := by
      rw [this]; nlinarith [mul_nonneg (sub_pos.2 ht1).le hyN]
    exact pos_of_mul_pos_right h1 hs.le
  have h6 := mN6 hCR ht1
  have h7 : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
    have := hv (F.N 7)
    have h1 : 0 < s * ⟪F.N 7, x 4 - x 0⟫ := by
      rw [this]
      have n5 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
        rw [F.inner_sub, F.zero 7 3 (by decide)]
        have := F.neg 7 5 (by decide)
        linarith
      nlinarith [mul_pos (sub_pos.2 ht1) (h38_h7 hF)]
    exact pos_of_mul_pos_right h1 hs.le
  refine rimM_close' F ha h6 h7 (x 6 - x 1) [(0, 3), (3, 2)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · refine ll_of_lt ?_
    rw [inner_sub_left] at hb4
    show ⟪x 0, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫
    linarith
  · refine ll_of_lt ?_
    rw [inner_sub_left] at hy4
    show ⟪x 5, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫
    linarith

end Minimality.PltALt1
