module

public import MathlibSubset
public import Minimality.A57
public import Minimality.A80

@[expose] public section

set_option autoImplicit false

/-!
# A82: the wall stratum with V > U and t < 1 closes by `A80.splitMA` (Astra A80 sec. 1-2, 4)

Stage 1: the facings and determinant rows at `M = x4 - x0` (`wallM_facings`, `wallM_dets`).
-/

namespace Minimality.A82

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `a < 1` and `D_N = b (d - 1) + (1 - a) e > 0` on the wall with `V > U` and `p <= y*`. -/
theorem a82_core (h : A54.N2Hyp x F s t) (hV : 0 < ⟪F.N 3, x 6 - x 2⟫) (hp : A54.pp x ≤ A54.ys F) :
    oblX0 x 4 < 1 ∧ 0 < oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 := by
  have W := A54.wd_of A54.psiPos h
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hK := WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hp0 : 0 < A54.pp x := T.X0_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have n3W := WallEdges.nW3 F W.H.hS
  have n3I := A57.en_a3 F
  have lam0 := W.H.lamp
  have lam1 := W.H.lam1
  have hr1 : A57.enR0 F 1 * ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by
    unfold A57.enR0; field_simp
  have hr1p := A57.enR0_pos W zero_le_one le_rfl
  have hθ := A54.th_lt W
  have hlt : A57.enR0 F 1 < A57.enR0 F (A54.th x) := by
    unfold A57.enR0
    apply div_lt_div_of_pos_right _ n3W
    nlinarith only [A54.th_pos W, hV, hθ]
  have hr0 := A57.en_r0θ W
  have hys := A54.ys_pos W
  have hpr : A54.pp x * A57.enR0 F 1 < 1 := by
    have := A57.enR0_pos W (A54.th_pos W).le hθ.le
    linarith only [mul_lt_mul_of_pos_left hlt hp0, mul_le_mul_of_nonneg_right hp this.le, hr0, hlt,
      hp0, hp, this]
  have hRa := A57.en_Ra W
  have hκ : 0 ≤ A57.enKa x := div_nonneg hK hF4.le
  have hvr : 1 ≤ A57.enV4 x * A57.enR0 F 1 := by
    have e : A57.enV4 x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) =
        ⟪F.N 3, WallEdges.Wv x⟫ + A57.enKa x * ⟪F.N 3, x 6 - x 2⟫ := by
      have : A57.enRR x = A57.enV4 x + A57.enKa x := rfl
      rw [this] at hRa; linarith
    have e2 : A57.enV4 x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) =
        A57.enV4 x * A57.enR0 F 1 * ⟪F.N 3, WallEdges.Wv x⟫ := by rw [← hr1]; ring
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hκ hV.le, mul_lt_mul_of_pos_right hc n3W, e, e2, hκ, hV, hc, n3W]
  have hpv : A54.pp x < A57.enV4 x := lt_of_mul_lt_mul_right (by linarith) hr1p.le
  have eV : WallEdges.F4 x * A57.enV4 x = 1 - WallEdges.L4 x := by
    unfold A57.enV4; field_simp
  have hA : oblX0 x 4 = WallEdges.L4 x + A54.pp x * WallEdges.F4 x := by
    unfold WallEdges.L4 A54.pp; ring
  have ha1 : 1 - oblX0 x 4 = WallEdges.F4 x * (A57.enV4 x - A54.pp x) := by
    rw [hA]; linear_combination -eV
  refine ⟨?_, ?_⟩
  · have := mul_pos hF4 (sub_pos.2 hpv); linarith
  · have hu : WallEdges.F5 x * A57.enU x = 1 - WallEdges.L5 x := by unfold A57.enU; field_simp
    have hκe : WallEdges.F4 x * A57.enKa x = WallEdges.K4 x := by unfold A57.enKa; field_simp
    have hd : oblX0 x 5 = WallEdges.L5 x + A54.pp x * WallEdges.F5 x := by
      unfold WallEdges.L5 A54.pp; ring
    have hw : A54.pp x + WallEdges.mm x = omega5 x * WallEdges.hh x := W.H.hwall
    have hFw : WallEdges.F5 x * (A54.pp x + WallEdges.mm x) = oblX0 x 5 + oblX2 x 5 - 1 := by
      rw [hw]; unfold WallEdges.F5 omega5; field_simp
    have he : oblX2 x 5 = 1 - WallEdges.L5 x + WallEdges.F5 x * WallEdges.mm x := by
      rw [hd] at hFw; linarith
    have hbb : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by
      unfold WallEdges.K4; ring
    have eL4 : WallEdges.L4 x = 1 - WallEdges.F4 x * A57.enV4 x := by linarith
    have eb : WallEdges.F4 x * (WallEdges.mm x - A57.enKa x) = oblX2 x 4 := by
      rw [hbb, ← hκe]; ring
    have hmk : 0 < WallEdges.mm x - A57.enKa x := by
      by_contra hc; push Not at hc; linarith only [mul_nonneg hF4.le (neg_nonneg.2 hc), hb, hκe, hbb, hF4, hc]
    have hB5 := WallEdges.B5_pos F W.H.hS W.H.hhp W.H.hwall
    have hu0 : 0 < A57.enU x := by
      by_contra hc; push Not at hc; linarith only [mul_nonneg hF5.le (neg_nonneg.2 hc), hu, hB5, hF5, hc]
    have hua := A57.en_ua W
    have hom := A57.en_om F
    have hu1 : A57.enU x < 1 := by
      by_contra hc; push Not at hc
      linarith [mul_pos lam0 hV, mul_le_mul_of_nonneg_right hc n3I.le]
    have hr1lt : A57.enR0 F 1 < 1 := by
      by_contra hc; push Not at hc
      linarith [mul_pos (sub_pos.2 lam1) hV, mul_le_mul_of_nonneg_right hc n3W.le]
    have hv1 : 1 < A57.enV4 x := by
      by_contra hc; push Not at hc
      linarith [mul_le_mul_of_nonneg_right hc hr1p.le]
    have key : oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5 =
        WallEdges.F4 x * WallEdges.F5 x * ((WallEdges.mm x - A57.enKa x) * (A57.enV4 x - A57.enU x) +
          (A57.enV4 x - A54.pp x) * (A57.enKa x + A57.enU x)) := by
      have eL5 : WallEdges.L5 x = 1 - WallEdges.F5 x * A57.enU x := by linarith
      have eK4 : WallEdges.K4 x = WallEdges.F4 x * A57.enKa x := hκe.symm
      rw [hd, he, hbb, hA, eL4, eL5, eK4]; ring
    rw [key]
    refine mul_pos (mul_pos hF4 hF5) ?_
    exact add_pos (mul_pos hmk (by linarith)) (mul_pos (sub_pos.2 hpv) (by linarith))

/-- the 012 cap: `a + b >= 1` -/
theorem a82_ab (h : A54.N2Hyp x F s t) : 1 ≤ oblX0 x 4 + oblX2 x 4 := by
  have W := A54.wd_of A54.psiPos h
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨hμ0, -, capR⟩ := A57.en_capR h
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hp0 : 0 < A54.pp x := T.X0_pos (v := 3) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hZ : 0 < A54.pp x + WallEdges.mm x + WallEdges.hh x := by linarith
  have hF4Z : WallEdges.F4 x * (A54.pp x + WallEdges.mm x + WallEdges.hh x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold WallEdges.F4 A54.pp; unfold A54.pp at hZ; field_simp
  have hR4 : WallEdges.F4 x * A57.enRR x =
      1 - (oblX0 x 4 - A54.pp x * WallEdges.F4 x) + (WallEdges.mm x * WallEdges.F4 x - oblX2 x 4) := by
    unfold A57.enRR A57.enV4 A57.enKa WallEdges.L4 WallEdges.K4 A54.pp; field_simp
  have capF : WallEdges.F4 x * (A54.pp x + WallEdges.mm x - A57.enRR x -
      mu012 x * (WallEdges.hh x + A57.enRR x)) = (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    linear_combination (-(1 + mu012 x)) * hR4 - mu012 x * hF4Z
  have hc0 : 0 ≤ A54.pp x + WallEdges.mm x - A57.enRR x - mu012 x * (WallEdges.hh x + A57.enRR x) := by
    linarith only [capR]
  have := mul_nonneg hF4.le hc0
  linarith only [mul_nonneg hc.le hμ0, capF, this, hc, hμ0]

/-- the wall coordinates of `M = x4 - x0` and `N = x5 - x0`. -/
theorem a82_repM (F : S0xFac 9 s0x_S24 x) :
    x 4 - x 0 = -(1 - oblX0 x 4) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hrep : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; abel
  calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    _ = _ := by rw [hrep]; module

theorem a82_repN (F : S0xFac 9 s0x_S24 x) :
    x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hrep : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; abel
  calc x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    _ = _ := by rw [hrep]; module

/-- **Stage 1a**: the facings at `M = x4 - x0` and the positivity of `xs = 1 - a, y = b, f = c`. -/
theorem wallM_facings (h : A54.N2Hyp x F s t) (hV : 0 < ⟪F.N 3, x 6 - x 2⟫)
    (hp : A54.pp x ≤ A54.ys F) (ht1 : t < 1) :
    0 < 1 - oblX0 x 4 ∧ 0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧ ⟪F.N 2, x 4 - x 0⟫ < 0 ∧
      0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨ha, -⟩ := a82_core h hV hp
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  refine ⟨by linarith, T.X2_pos (v := 4) (by decide), T.X6_pos (v := 4) (by decide), ?_, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn), e,
      hs, hc, ht1, hn]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

/-- the determinant height `K` over base 16 -/
theorem a82_key (F : S0xFac 9 s0x_S24 x) {α β γ : ℝ} {L : ℝ³}
    (hL : L = α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)) :
    det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 L (x 1 - x 6) (x 4 - x 0) =
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        (oblX2 x 4 * α + (1 - oblX0 x 4) * β) := by
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have hM := a82_repM F
  rw [det3_cc hL E61 hM]; ring

/-- **Stage 1b**: the four determinant rows `g25, g53, g34, g46` at `M`, in the form `splitMA` needs. -/
theorem wallM_dets (h : A54.N2Hyp x F s t) (hV : 0 < ⟪F.N 3, x 6 - x 2⟫)
    (hp : A54.pp x ≤ A54.ys F) (ht1 : t < 1) :
    LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (x 4 - x 0))
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) (-(x 0 - x 1))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) (-(x 0 - x 1)))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) (-(x 0 - x 1)))) 0 ∧
    LexPos3 (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (x 4 - x 0)))
      (-(det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) (-(x 0 - x 1)))) 0 := by
  obtain ⟨ha, hDN⟩ := a82_core h hV hp
  have hab := a82_ab h
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hCR := h.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hΔ : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hM := a82_repM F
  have hN := a82_repN F
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx5 : x 5 - x 2 = oblX0 x 5 • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    have T := Minimality.T24.M4.type24OfFac F
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, T.rep 5]; module
  have h35 : x 3 - x 5 = (s * -(1 - oblX0 x 4) + (t - 1) * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      (s * oblX2 x 4 + (t - 1) * oblX2 x 5) • (x 2 - x 1) + (s * oblX6 x 4 + (t - 1) * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3, hM, hN]; module
  have h43 : x 4 - x 3 = ((1 - s) * -(1 - oblX0 x 4) + (-t) * (oblX0 x 5 - 1)) • (x 0 - x 1) +
      ((1 - s) * oblX2 x 4 + (-t) * oblX2 x 5) • (x 2 - x 1) +
      ((1 - s) * oblX6 x 4 + (-t) * oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hx3, hM, hN]; module
  have h64 : x 6 - x 4 = (-(oblX0 x 4)) • (x 0 - x 1) + (-(oblX2 x 4)) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 0) - (x 0 - x 1) by abel, hM]; module
  refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · rw [a82_key F hx5]
    have e : oblX2 x 4 * oblX0 x 5 + (1 - oblX0 x 4) * (oblX2 x 5 - 1) =
        (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5) + (oblX0 x 4 + oblX2 x 4 - 1) := by ring
    rw [e]; exact mul_pos hΔ (by linarith)
  · rw [a82_key F h35]
    have e : oblX2 x 4 * (s * -(1 - oblX0 x 4) + (t - 1) * (oblX0 x 5 - 1)) +
        (1 - oblX0 x 4) * (s * oblX2 x 4 + (t - 1) * oblX2 x 5) =
        -((1 - t) * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5)) := by ring
    rw [e]; linarith only [mul_pos hΔ (mul_pos (sub_pos.2 ht1) hDN), hΔ, ht1, hDN]
  · rw [a82_key F h43]
    have e : oblX2 x 4 * ((1 - s) * -(1 - oblX0 x 4) + (-t) * (oblX0 x 5 - 1)) +
        (1 - oblX0 x 4) * ((1 - s) * oblX2 x 4 + (-t) * oblX2 x 5) =
        -(t * (oblX2 x 4 * (oblX0 x 5 - 1) + (1 - oblX0 x 4) * oblX2 x 5)) := by ring
    rw [e]; linarith only [mul_pos hΔ (mul_pos ht0 hDN), hΔ, ht0, hDN]
  · rw [a82_key F h64]
    have e : oblX2 x 4 * (-(oblX0 x 4)) + (1 - oblX0 x 4) * (-(oblX2 x 4)) = -oblX2 x 4 := by ring
    rw [e]; linarith only [mul_pos hΔ hb, hΔ, hb]

/-- **Stage 2**: on the wall with `V > U`, `p <= y*` and `t < 1`, the five depth rows at `M` (the plain view
`(M, -A)`, rows `z1 z2 z3 z4 z6` of `splitMA`) are the only remaining inputs for `A80.splitMA`. -/
theorem wall_split_st (h : A54.N2Hyp x F s t) (hV : 0 < ⟪F.N 3, x 6 - x 2⟫)
    (hp : A54.pp x ≤ A54.ys F) (ht1 : t < 1)
    (z1 : LexPos3 ⟪x 5 - x 1, x 4 - x 0⟫ ⟪x 5 - x 1, -(x 0 - x 1)⟫ 0)
    (z2 : LexPos3 ⟪x 5 - x 2, x 4 - x 0⟫ ⟪x 5 - x 2, -(x 0 - x 1)⟫ 0)
    (z3 : LexPos3 ⟪x 3 - x 5, x 4 - x 0⟫ ⟪x 3 - x 5, -(x 0 - x 1)⟫ 0)
    (z4 : LexPos3 ⟪x 4 - x 5, x 4 - x 0⟫ ⟪x 4 - x 5, -(x 0 - x 1)⟫ 0)
    (z6 : LexPos3 ⟪x 6 - x 5, x 4 - x 0⟫ ⟪x 6 - x 5, -(x 0 - x 1)⟫ 0) : Gen.SplitAny F := by
  obtain ⟨hx, hy, hf, n2, n6, n8⟩ := wallM_facings h hV hp ht1
  obtain ⟨g25, g53, g34, g46⟩ := wallM_dets h hV hp ht1
  exact A80.splitMA F h.1 hx hy hf (a82_repM F) n2 n6 n8 g25 g53 g34 g46 z1 z2 z3 z4 z6

end Minimality.A82
