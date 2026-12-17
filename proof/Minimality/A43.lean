module

public import Minimality.A42lt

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
open Minimality.A41j Minimality.A42lt
open Filter Topology

namespace Minimality.A43

variable {x : Fin 7 → ℝ³}


def a43C5 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
theorem a43C5_inj : Function.Injective a43C5 := by decide
theorem a43C5_cyc : S0xCycUD s0x_S24 a43C5 {5, 7, 8} {0, 1, 2, 3, 4, 6} := by decide +kernel
theorem a43C5_ok : pairsRU 5 [(1, 0), (0, 4), (4, 3), (1, 2)] = true := by decide

def a43C4 : ZMod 4 → Fin 7 := ![2, 6, 4, 3]
theorem a43C4_inj : Function.Injective a43C4 := by decide
theorem a43C4_cyc : S0xCycUD s0x_S24 a43C4 {7, 8} {0, 1, 2, 3, 4, 5, 6} := by decide +kernel
theorem a43C4_ok : pairsRU 4 [(1, 2), (0, 3)] = true := by decide

/-! ## 1. linear algebra at vertex 5 -/

theorem ip_u (F : S0xFac 9 s0x_S24 x) (i : Fin 9) :
    ⟪F.N i, x 3 - x 5⟫ = (Yf x 3 0 - Yf x 5 0) * (F.f i (x 0) - F.f i (x 1)) +
      (Yf x 3 1 - Yf x 5 1) * (F.f i (x 2) - F.f i (x 1)) +
      (Yf x 3 2 - Yf x 5 2) * (F.f i (x 6) - F.f i (x 1)) := by
  have e : x 3 - x 5 = (Yf x 3 0 - Yf x 5 0) • (x 0 - x 1) + (Yf x 3 1 - Yf x 5 1) • (x 2 - x 1) +
      (Yf x 3 2 - Yf x 5 2) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, hxY F 3, hxY F 5]; module
  rw [e]; simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

theorem ip_D (F : S0xFac 9 s0x_S24 x) (i : Fin 9) :
    ⟪F.N i, x 4 - x 6⟫ = Yf x 4 0 * (F.f i (x 0) - F.f i (x 1)) +
      Yf x 4 1 * (F.f i (x 2) - F.f i (x 1)) + (Yf x 4 2 - 1) * (F.f i (x 6) - F.f i (x 1)) := by
  have e : x 4 - x 6 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + (Yf x 4 2 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, hxY F 4]; module
  rw [e]; simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

theorem orth_basic (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F) :
    ⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ ⟪x 3 - x 5, x 5 - x 0⟫ = 0 ∧ ⟪x 2 - x 5, x 3 - x 5⟫ = 0 := by
  obtain ⟨h2, h3, hM, -, -⟩ := hOr
  have yN : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by
    rw [show x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) by abel, inner_sub_left, h2]; ring
  have uN : ⟪x 3 - x 5, x 5 - x 0⟫ = 0 := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, inner_sub_left, h3]; ring
  refine ⟨yN, uN, ?_⟩
  rw [u_decomp_h F hF, inner_add_right, real_inner_smul_right, real_inner_smul_right, hM, yN]; ring

theorem orth_ne (F : S0xFac 9 s0x_S24 x) : x 2 - x 5 ≠ 0 ∧ x 3 - x 5 ≠ 0 ∧ x 5 - x 0 ≠ 0 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  exact ⟨sub_ne_zero.2 (hinj.ne (by decide)), sub_ne_zero.2 (hinj.ne (by decide)),
    sub_ne_zero.2 (hinj.ne (by decide))⟩

/-- the orthogonal decomposition in the frame `y, N, u`. -/
theorem orth_dec (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F)
    (m q : ℝ³) :
    ⟪m, q⟫ = ⟪m, x 2 - x 5⟫ * ⟪q, x 2 - x 5⟫ / ⟪x 2 - x 5, x 2 - x 5⟫ +
      ⟪m, x 5 - x 0⟫ * ⟪q, x 5 - x 0⟫ / ⟪x 5 - x 0, x 5 - x 0⟫ +
      ⟪m, x 3 - x 5⟫ * ⟪q, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫ := by
  obtain ⟨yN, uN, yu⟩ := orth_basic F hF hOr
  obtain ⟨hy, hu, hN⟩ := orth_ne F
  exact orth3_inner (x 2 - x 5) (x 5 - x 0) (x 3 - x 5) m q hy hN hu yN yu (by rw [real_inner_comm]; exact uN)

theorem n2_key (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F)
    (q : ℝ³) : ⟪F.N 2, q⟫ * ⟪x 3 - x 5, x 3 - x 5⟫ = ⟪F.N 2, x 3 - x 5⟫ * ⟪q, x 3 - x 5⟫ := by
  have k := orth_dec F hF hOr (F.N 2) q
  obtain ⟨-, hu, -⟩ := orth_ne F
  have huu : ⟪x 3 - x 5, x 3 - x 5⟫ ≠ 0 := (real_inner_self_pos.2 hu).ne'
  have z1 : ⟪F.N 2, x 2 - x 5⟫ = 0 := by rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have z2 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  rw [k, z1, z2]
  simp only [zero_mul, zero_div, zero_add]
  rw [div_mul_cancel₀ _ huu]

theorem n2u_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 3 - x 5⟫ < 0 := by
  rw [F.inner_sub, F.zero 2 5 (by decide)]; have := F.neg 2 3 (by decide); linarith

theorem n2_sign (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F)
    (q : ℝ³) (hq : ⟪F.N 2, q⟫ < 0) : 0 < ⟪q, x 3 - x 5⟫ := by
  have k := n2_key F hF hOr q
  obtain ⟨-, hu, -⟩ := orth_ne F
  have huu := real_inner_self_pos.2 hu
  have hn := n2u_neg F
  by_contra hc; push Not at hc
  nlinarith [mul_pos (neg_pos.2 hq) huu, mul_nonneg (neg_nonneg.2 hn.le) (neg_nonneg.2 hc)]

/-- (3): `K6 < 1`, i.e. `(x6 - x3) . u < 0`. -/
theorem k6_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F) :
    ⟪x 6 - x 3, x 3 - x 5⟫ < 0 := by
  have k := n2_key F hF hOr (x 6 - x 3)
  obtain ⟨-, hu, -⟩ := orth_ne F
  have huu := real_inner_self_pos.2 hu
  have hn := n2u_neg F
  have h2 := hF.h2
  by_contra hc; push Not at hc
  nlinarith [mul_pos h2 huu, mul_nonneg (neg_nonneg.2 hn.le) hc]

theorem dep21 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F) :
    0 < ⟪x 1 - x 2, x 3 - x 5⟫ := by
  apply n2_sign F hF hOr
  rw [F.inner_sub, F.zero 2 2 (by decide)]; have := F.neg 2 1 (by decide); linarith

theorem c2_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) :
    F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
  have h5 : 0 < omega5 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain (h38_dom hF)).2.2.1
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  obtain ⟨o0, o1, o2⟩ := yf_obl F 5
  have hw : omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
    have hne : oblX6 x 5 ≠ 0 := by rw [← o2]; exact hf.ne'
    unfold omega5; rw [← o0, ← o1, ← o2]; field_simp
  have k := congrArg (fun v => ⟪F.N 2, v⟫) (hxY F 5)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at k
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at k
  have hρ : 0 < -F.f 2 (x 1) := by have := F.neg 2 1 (by decide); linarith
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hf.le hc, mul_pos (mul_pos hρ h5) hf]

theorem dep16 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hOr : A36b.Orth235 x F) :
    0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
  apply n2_sign F hF hOr
  rw [F.inner_sub]; exact c2_neg F hF

/-- `f <= r` (strictly) on `p <= d` (A42lt `f_lt_r_a42` with the weak hypothesis). -/
theorem f_lt_r_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hpd : Yf x 3 0 ≤ Yf x 5 0) : Yf x 5 2 < Yf x 3 2 := by
  obtain ⟨hβ, -, hγ⟩ := eq_fr F hF hO
  rcases (h38_hq hF).lt_or_eq with hq | hq
  · exact hγ hq
  rcases le_or_gt t 1 with ht | ht
  · have h4 := n4u_yf_h42 F hF ht
    have hl : 0 < omega4 x :=
      (Minimality.ChainTails3.cbarIn_of_coreRestDomain (h38_dom hF)).2.1
    nlinarith [mul_pos hl (sub_pos.2 hβ)]
  · have hs := h38_hs hF
    obtain ⟨-, -, c2⟩ := A38.coords_comb' F (h38_dom hF)
    obtain ⟨-, -, hc⟩ := yf_pos' F 4 (by decide)
    obtain ⟨-, -, hf⟩ := yf_pos' F 5 (by decide)
    nlinarith [mul_pos hs hc, mul_pos (sub_pos.2 ht) hf]

/-- `J >= I` from `p <= d`, `e < q`, `f <= r` (A42lt `j_ge_core`, weak `p <= d`). -/
theorem j_ge_core_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
    (hpd : Yf x 3 0 ≤ Yf x 5 0) (hβ : Yf x 5 1 < Yf x 3 1) (hγ : Yf x 5 2 ≤ Yf x 3 2) :
    0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  by_contra hJ
  push Not at hJ
  have hs : Wire60.Surv48 x F := surv48_h38 F hF
  have hO1 : OB1 x := (h38_dom hF).1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rcases hs with h | ⟨h1, h2⟩
  · exact absurd h (not_le.2 hJ)
  have hjk : 0 ≤ gJ x - gK x := by
    have e : ⟪x 6 - x 1, x 2 - x 0⟫ = gJ x - gK x := by
      have e1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      rw [e1, inner_sub_right]
      have c1 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
      have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
      simp only [gJ, gK]; linarith
    rw [← e, inner_sub_left]; linarith
  have hu : ⟪x 3 - x 5, x 2 - x 0⟫ = -(Yf x 3 0 - Yf x 5 0) * (gG x + gI x) +
      (Yf x 3 1 - Yf x 5 1) * (gX x + gI x) + (Yf x 3 2 - Yf x 5 2) * (gJ x - gK x) := by
    have hM : x 3 - x 5 = (Yf x 3 0 - Yf x 5 0) • (x 0 - x 1) + (Yf x 3 1 - Yf x 5 1) • (x 2 - x 1) +
        (Yf x 3 2 - Yf x 5 2) • (x 6 - x 1) := by
      have a3 := hxY F 3
      have a5 := hxY F 5
      rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, a3, a5]; module
    have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [hM, hE, me_expand]
    simp only [gG, gI, gJ, gX, gK]
    ring
  have hg : 0 < gG x := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hi := gI_nn hO1
  have hX := gX_pos F
  have hle : ⟪x 3 - x 5, x 2 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  rw [hu] at hle
  nlinarith [mul_nonneg (sub_nonneg.2 hpd) (show 0 ≤ gG x + gI x by linarith),
    mul_pos (sub_pos.2 hβ) (show 0 < gX x + gI x by linarith),
    mul_nonneg (sub_nonneg.2 hγ) hjk]

/-- on `Orth235`: `1 <= t`, `L > 0`, `N . D > 0` (`n6(D) > 0`, i.e. `n < L6`). -/
theorem hdata (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : A36b.Orth235 x F) : 1 ≤ t ∧ 0 < Lc F ∧ 0 < ⟪x 5 - x 0, x 4 - x 6⟫ := by
  obtain ⟨-, -, yu⟩ := orth_basic F hF hOr
  obtain ⟨c0, hc0, hN⟩ := hOr.2.2.2.1
  have hρ6 : 0 < -F.f 6 (x 1) := by have := F.neg 6 1 (by decide); linarith
  have hne6 : -F.f 6 (x 1) ≠ 0 := hρ6.ne'
  have hL : F.f 6 (x 0) - F.f 6 (x 1) = Lc F * (-F.f 6 (x 1)) := by unfold Lc; rw [div_mul_cancel₀ _ hne6]
  have hK : F.f 6 (x 6) - F.f 6 (x 1) = Kc F * (-F.f 6 (x 1)) := by unfold Kc; rw [div_mul_cancel₀ _ hne6]
  have hB : F.f 6 (x 2) - F.f 6 (x 1) = -F.f 6 (x 1) := by rw [F.zero 6 2 (by decide)]; ring
  have hND : ⟪x 5 - x 0, x 4 - x 6⟫ = c0 * ((-F.f 6 (x 1)) *
      (Yf x 4 0 * Lc F + Yf x 4 1 + (Yf x 4 2 - 1) * Kc F)) := by
    rw [hN, real_inner_smul_left, ip_D F 6, hL, hK, hB]; ring
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain (h38_dom hF)
  rcases high38_reduce_h38 hF hO with hm | hT | hQ
  · obtain ⟨-, -, -, -, -, -, -, -, hyu, -, -⟩ := hm
    rw [yu] at hyu; exact absurd hyu (lt_irrefl _)
  · obtain ⟨-, ht, -, -, -, -, hKL, hK0, -, -, -, -⟩ := hT
    have hw4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
      obtain ⟨o0, o1, o2⟩ := yf_obl F 4
      have hne : oblX2 x 4 ≠ 0 := by rw [← o1]; exact hb.ne'
      unfold omega4; rw [← o0, ← o1, ← o2]; field_simp
    have hl := hC.2.1
    refine ⟨ht, by linarith, ?_⟩
    rw [hND]
    refine mul_pos hc0 (mul_pos hρ6 ?_)
    nlinarith [mul_pos ha (sub_pos.2 hKL), mul_nonneg (mul_pos hl hb).le hK0]
  · obtain ⟨hq1, he1, hd1, -, hKn, hLp, -, hP, -, hTT⟩ := hQ
    have ht : 1 ≤ t := by
      by_contra hc'; push Not at hc'
      rcases hTT hc'.le with ⟨h, -, -⟩ | ⟨h, -⟩
      · exact absurd h hc'.ne
      · rw [yu] at h; exact lt_irrefl _ h
    refine ⟨ht, hLp, ?_⟩
    rw [hND]
    refine mul_pos hc0 (mul_pos hρ6 ?_)
    have hω := hC.1
    have hLK : Lc F = -(omega3 x) * Kc F := by
      rw [hN] at hP
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, F.inner_sub] at hP
      rw [hL, hK] at hP
      have hz : (Lc F - (-(omega3 x) * Kc F)) * (c0 * -F.f 6 (x 1)) = 0 := by linear_combination hP
      rcases mul_eq_zero.1 hz with h | h
      · linarith
      · exact absurd h (mul_pos hc0 hρ6).ne'
    have hρ7 : 0 < -F.f 7 (x 1) := by have := F.neg 7 1 (by decide); linarith
    have f7 := ip_D F 7
    rw [F.inner_sub, F.zero 7 6 (by decide), cA7_eq F, F.zero 7 2 (by decide)] at f7
    have h4 := F.neg 7 4 (by decide)
    have hineq : Yf x 4 1 + (Yf x 4 2 - 1) - Yf x 4 0 * omega3 x < 0 := by
      by_contra hge; push Not at hge
      nlinarith [mul_nonneg hρ7.le hge]
    have hmul : 0 < omega3 x * (Yf x 4 0 * Lc F + Yf x 4 1 + (Yf x 4 2 - 1) * Kc F) := by
      have e : omega3 x * (Yf x 4 0 * Lc F + Yf x 4 1 + (Yf x 4 2 - 1) * Kc F) =
          Lc F * (omega3 x * Yf x 4 0 - (Yf x 4 2 - 1)) + omega3 x * Yf x 4 1 := by
        rw [hLK]; ring
      rw [e]
      nlinarith [mul_pos hLp (show 0 < omega3 x * Yf x 4 0 - (Yf x 4 2 - 1) by nlinarith), mul_pos hω hb]
    exact pos_of_mul_pos_right hmul hω.le

/-- `f < r` from `1 <= t` (`r - f = s c + (t - 1) f`). -/
theorem f_lt_r_t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (ht : 1 ≤ t) :
    Yf x 5 2 < Yf x 3 2 := by
  have hs := h38_hs hF
  obtain ⟨-, -, c2⟩ := A38.coords_comb' F (h38_dom hF)
  obtain ⟨-, -, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, -, hf⟩ := yf_pos' F 5 (by decide)
  nlinarith [mul_pos hs hc, mul_nonneg (sub_nonneg.2 ht) hf.le]

/-! ## 2. the rim at the view `u` -/

theorem rim_u (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : A36b.Orth235 x F) (hpd : Yf x 3 0 ≤ Yf x 5 0 ∨ Yf x 5 0 < Yf x 3 0) :
    ⟪x 4 - x 6, x 3 - x 5⟫ ≤ 0 := by
  obtain ⟨ht1, hLp, -⟩ := hdata F hF hO hOr
  have hfr := f_lt_r_t F hF ht1
  have heq := (eq_fr F hF hO).1
  obtain ⟨yN, uN, yu⟩ := orth_basic F hF hOr
  obtain ⟨-, hu, -⟩ := orth_ne F
  have huu := real_inner_self_pos.2 hu
  by_contra hc; push Not at hc
  have hρ6 : 0 < -F.f 6 (x 1) := by have := F.neg 6 1 (by decide); linarith
  have hL : F.f 6 (x 0) - F.f 6 (x 1) = Lc F * (-F.f 6 (x 1)) := by
    unfold Lc; rw [div_mul_cancel₀ _ hρ6.ne']
  -- facet values at u
  have n0 : ⟪F.N 0, x 3 - x 5⟫ < 0 := by
    rw [ip_u F 0, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hfr) (neg_pos.2 (F.neg 0 6 (by decide)))]
  have n1 : ⟪F.N 1, x 3 - x 5⟫ < 0 := by
    rw [ip_u F 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [mul_pos (sub_pos.2 heq) (neg_pos.2 (F.neg 1 2 (by decide)))]
  have n2 := n2u_neg F
  have n3 : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  have n4 : ⟪F.N 4, x 3 - x 5⟫ = (t - 1) * F.f 4 (x 5) := by
    rw [u_decomp_h F hF, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 4 0, F.inner_sub 4 5 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have n5 : ⟪F.N 5, x 3 - x 5⟫ = (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) := by
    rw [ip_u F 5, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have hf50 := F.neg 5 0 (by decide)
  have n6 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have n7 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; have := F.neg 7 5 (by decide); linarith
  have n8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; have := F.neg 8 5 (by decide); linarith
  -- tilt values
  have d3 : ⟪F.N 3, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; have := F.neg 3 1 (by decide); linarith
  have d4 : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; have := F.neg 4 1 (by decide); linarith
  have d5 : 0 < ⟪F.N 5, x 1 - x 0⟫ := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; have := F.neg 5 0 (by decide); linarith
  have d6 : ⟪F.N 6, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub]; nlinarith [mul_pos hLp hρ6]
  have f7 : FU F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 7 := lp_pos n7
  have f8 : FU F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 8 := lp_pos n8
  have g0 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 0 := lp_neg n0
  have g1 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 1 := lp_neg n1
  have g2 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 2 := lp_neg n2
  have g3 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 3 := lp_tie (by rw [n3]; ring) (by linarith)
  have g4 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 4 := by
    have h5 := F.neg 4 5 (by decide)
    rcases ht1.lt_or_eq with h | h
    · exact lp_neg (by rw [n4]; nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 h5)])
    · exact lp_tie (by rw [n4, ← h]; ring) (by linarith)
  have g6 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 6 := lp_tie (by rw [n6]; ring) (by linarith)
  -- depths
  have l21 : LL x (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 2 1 := by
    have := dep21 F hF hOr; rw [inner_sub_left] at this; exact ll_of_lt (by linarith)
  have l16 : LL x (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 1 6 := by
    have := dep16 F hF hOr; rw [inner_sub_left] at this; exact ll_of_lt (by linarith)
  have l64 : LL x (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 6 4 := by
    rw [inner_sub_left] at hc; exact ll_of_lt (by linarith)
  have l23 : LL x (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 2 3 := by
    have : ⟪x 3 - x 2, x 3 - x 5⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ := by
      rw [show x 3 - x 2 = (x 3 - x 5) - (x 2 - x 5) by abel, inner_sub_left, real_inner_comm, yu]; ring
    rw [inner_sub_left] at this; exact ll_of_lt (by linarith)
  rcases hpd with hpd | hpd
  · have n5' : 0 ≤ ⟪F.N 5, x 3 - x 5⟫ := by
      rw [n5]; nlinarith [mul_nonneg (sub_nonneg.2 hpd) (neg_nonneg.2 hf50.le)]
    have f5 : FU F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 5 := by
      rcases n5'.lt_or_eq with h | h
      · exact lp_pos h
      · exact lp_tie h.symm d5
    refine h38_hnl hF (gen_closer F a43C5 (by norm_num) a43C5_inj _ _ a43C5_cyc (x 3 - x 5) (x 1 - x 0)
      (x 1 - x 0) ?_ ?_ [(1, 0), (0, 4), (4, 3), (1, 2)] ?_ a43C5_ok)
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [f5, f7, f8]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [g0, g1, g2, g3, g4, g6]
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [l21, l16, l64, l23]
  · have n5' : ⟪F.N 5, x 3 - x 5⟫ < 0 := by
      rw [n5]; nlinarith [mul_pos (sub_pos.2 hpd) (neg_pos.2 hf50)]
    have g5 : FD F (x 3 - x 5) (x 1 - x 0) (x 1 - x 0) 5 := lp_neg n5'
    refine h38_hnl hF (gen_closer F a43C4 (by norm_num) a43C4_inj _ _ a43C4_cyc (x 3 - x 5) (x 1 - x 0)
      (x 1 - x 0) ?_ ?_ [(1, 2), (0, 3)] ?_ a43C4_ok)
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      exacts [f7, f8]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [g0, g1, g2, g3, g4, g5, g6]
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      exacts [l64, l23]

/-! ## 3. `Orth235 ∧ p <= d` is empty -/

/-- (5): `s > 1` from the rim `h <= K6` and `K6 < 1`. -/
theorem orth_s_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : A36b.Orth235 x F) (hpd : Yf x 3 0 ≤ Yf x 5 0 ∨ Yf x 5 0 < Yf x 3 0) : 1 < s := by
  have hrim := rim_u F hF hO hOr hpd
  have hk6 := k6_lt F hF hOr
  obtain ⟨yN, uN, yu⟩ := orth_basic F hF hOr
  obtain ⟨-, hu, -⟩ := orth_ne F
  have huu := real_inner_self_pos.2 hu
  have hs := h38_hs hF
  have h := u_decomp_h F hF
  have e1 : ⟪x 3 - x 5, x 3 - x 5⟫ = s * ⟪x 4 - x 0, x 3 - x 5⟫ + (t - 1) * ⟪x 5 - x 0, x 3 - x 5⟫ := by
    calc ⟪x 3 - x 5, x 3 - x 5⟫ = ⟪s • (x 4 - x 0) + (t - 1) • (x 5 - x 0), x 3 - x 5⟫ := by rw [← h]
      _ = _ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hNu : ⟪x 5 - x 0, x 3 - x 5⟫ = 0 := by rw [real_inner_comm]; exact uN
  have e2 : ⟪x 4 - x 5, x 3 - x 5⟫ = ⟪x 4 - x 0, x 3 - x 5⟫ := by
    rw [show x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) by abel, inner_sub_left, hNu]; ring
  have e3 : ⟪x 4 - x 5, x 3 - x 5⟫ = ⟪x 4 - x 6, x 3 - x 5⟫ + (⟪x 6 - x 3, x 3 - x 5⟫ + ⟪x 3 - x 5, x 3 - x 5⟫) := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  rw [hNu] at e1
  by_contra hs1; push Not at hs1
  have hm : 0 < ⟪x 4 - x 0, x 3 - x 5⟫ := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hh)]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) hm.le]

/-- (5) `J < I` on `Orth235` (both sides of `p = d`). -/
theorem n8E_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : A36b.Orth235 x F) (hpd : Yf x 3 0 ≤ Yf x 5 0 ∨ Yf x 5 0 < Yf x 3 0) :
    ⟪F.N 8, x 2 - x 0⟫ < 0 := by
  obtain ⟨-, -, hND⟩ := hdata F hF hO hOr
  have hrim := rim_u F hF hO hOr hpd
  have hs1 := orth_s_gt_one F hF hO hOr hpd
  obtain ⟨yN, uN, yu⟩ := orth_basic F hF hOr
  obtain ⟨hy, hu, hN⟩ := orth_ne F
  have hyy := real_inner_self_pos.2 hy
  have huu := real_inner_self_pos.2 hu
  have hNN := real_inner_self_pos.2 hN
  have hs := h38_hs hF
  have ht := h38_ht hF
  obtain ⟨c3, hc3, hQ3⟩ := hOr.2.2.2.2
  -- n8(N) < 0
  have hn8N : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
    have k := congrArg (fun v => ⟪F.N 8, v⟫) (h38_hx3 hF)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at k
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at k
    have h0 := F.neg 8 0 (by decide)
    rw [F.inner_sub]
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg ht.le hh, mul_pos (sub_pos.2 hs1) (neg_pos.2 h0)]
  have hn8u : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; have := F.neg 8 5 (by decide); linarith
  have hn8D : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  -- D . y < 0
  have hDy : ⟪x 4 - x 6, x 2 - x 5⟫ < 0 := by
    have z : ⟪F.N 3, x 6 - x 5⟫ < 0 := by
      rw [F.inner_sub, F.zero 3 5 (by decide)]; have := F.neg 3 6 (by decide); linarith
    rw [hQ3, real_inner_smul_left] at z
    have z' : ⟪x 5 - x 2, x 6 - x 5⟫ < 0 := by
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg hc3.le hh]
    have hM := hOr.2.2.1
    have e : x 4 - x 6 = (x 4 - x 0) - (x 5 - x 0) - (x 6 - x 5) := by abel
    have e' : ⟪x 2 - x 5, x 6 - x 5⟫ = -⟪x 5 - x 2, x 6 - x 5⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    have e'' : ⟪x 2 - x 5, x 4 - x 6⟫ = ⟪x 2 - x 5, x 4 - x 0⟫ - ⟪x 2 - x 5, x 5 - x 0⟫ -
        ⟪x 2 - x 5, x 6 - x 5⟫ := by rw [e, inner_sub_right, inner_sub_right]
    have hc := real_inner_comm (x 2 - x 5) (x 4 - x 6)
    linarith
  have hDN : 0 < ⟪x 4 - x 6, x 5 - x 0⟫ := by rw [real_inner_comm]; exact hND
  have k := orth_dec F hF hOr (F.N 8) (x 4 - x 6)
  rw [hn8D] at k
  have hn8y : ⟪F.N 8, x 2 - x 5⟫ < 0 := by
    by_contra hh; push Not at hh
    have t1 : ⟪F.N 8, x 2 - x 5⟫ * ⟪x 4 - x 6, x 2 - x 5⟫ / ⟪x 2 - x 5, x 2 - x 5⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) hyy.le
    have t2 : ⟪F.N 8, x 5 - x 0⟫ * ⟪x 4 - x 6, x 5 - x 0⟫ / ⟪x 5 - x 0, x 5 - x 0⟫ < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) hNN
    have t3 : ⟪F.N 8, x 3 - x 5⟫ * ⟪x 4 - x 6, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) huu.le
    linarith
  have hE : ⟪F.N 8, x 2 - x 0⟫ = ⟪F.N 8, x 2 - x 5⟫ + ⟪F.N 8, x 5 - x 0⟫ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

/-- **(1)** `Orth235 ∧ p <= d` is empty on `H38Facts ∧ Open38`. -/
theorem orth235_ple_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : A36b.Orth235 x F) (hpd : Yf x 3 0 ≤ Yf x 5 0) : False := by
  obtain ⟨ht1, -, -⟩ := hdata F hF hO hOr
  have hfr := f_lt_r_t F hF ht1
  have hJ := j_ge_core_w F hF hpd (eq_fr F hF hO).1 hfr.le
  exact absurd hJ (not_le.2 (n8E_neg F hF hO hOr (Or.inl hpd)))

/-! ## 4. the surviving rows of `Orth235` -/

set_option maxHeartbeats 1600000 in
theorem orth235_rows (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : A36b.Orth235 x F) :
    Yf x 3 1 = 1 ∧ Yf x 5 0 < Yf x 3 0 ∧ 1 < Yf x 5 0 ∧ 1 < Yf x 4 0 ∧ 1 < s ∧
      ⟪F.N 8, x 2 - x 0⟫ < 0 ∧ gK x ≤ gJ x ∧ R5 x < 1 := by
  have hp : Yf x 5 0 < Yf x 3 0 := by
    by_contra hh; push Not at hh
    exact orth235_ple_false F hF hO hOr hh
  have hs1 := orth_s_gt_one F hF hO hOr (Or.inr hp)
  have hJ := n8E_neg F hF hO hOr (Or.inr hp)
  obtain ⟨ht1, hLp, -⟩ := hdata F hF hO hOr
  obtain ⟨yN, uN, yu⟩ := orth_basic F hF hOr
  obtain ⟨c0, hc0, hN⟩ := hOr.2.2.2.1
  have hO1 : OB1 x := (h38_dom hF).1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hρ6 : 0 < -F.f 6 (x 1) := by have := F.neg 6 1 (by decide); linarith
  have hL : F.f 6 (x 0) - F.f 6 (x 1) = Lc F * (-F.f 6 (x 1)) := by
    unfold Lc; rw [div_mul_cancel₀ _ hρ6.ne']
  have hK : F.f 6 (x 6) - F.f 6 (x 1) = Kc F * (-F.f 6 (x 1)) := by
    unfold Kc; rw [div_mul_cancel₀ _ hρ6.ne']
  have hg : 0 < gG x := gG_pos F
  have hX := gX_pos F
  have hY := gY_pos F
  have hS := gS_pos F
  have hi := gI_nn hO1
  have hj := gJ_nn hO1
  have hk := gK_nn hO1
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  -- q = 1 and the HighQ1 data
  have hQ : Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ Kc F < 0 := by
    rcases high38_reduce_h38 hF hO with hm | hT | hQ
    · obtain ⟨-, -, -, -, -, -, -, -, hyu, -, -⟩ := hm
      rw [yu] at hyu; exact absurd hyu (lt_irrefl _)
    · obtain ⟨-, -, hpd, -⟩ := hT
      exact absurd hp (not_lt.2 hpd.le)
    · obtain ⟨hq1, he1, -, -, hKn, -⟩ := hQ
      exact ⟨hq1, he1, hKn⟩
  obtain ⟨hq1, he1, hKn⟩ := hQ
  -- j >= k
  have hjk : gK x ≤ gJ x := by
    have hs : Wire60.Surv48 x F := surv48_h38 F hF
    rcases hs with h | ⟨h1, -⟩
    · exact absurd h (not_le.2 hJ)
    have e : ⟪x 6 - x 1, x 2 - x 0⟫ = gJ x - gK x := by
      have e1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      rw [e1, inner_sub_right]
      have c1 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
      have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
      simp only [gJ, gK]; linarith
    rw [inner_sub_left] at e
    linarith
  -- expansion of x5 - x0
  have hN5 : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module
  have z0 : ⟪x 5 - x 0, x 0 - x 1⟫ = (Yf x 5 0 - 1) * gG x - Yf x 5 1 * gI x - Yf x 5 2 * gJ x := by
    rw [hN5]; simp only [inner_add_left, real_inner_smul_left, gG, gI, gJ]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]; ring
  have z6 : ⟪x 5 - x 0, x 6 - x 1⟫ = -(Yf x 5 0 - 1) * gJ x - Yf x 5 1 * gK x + Yf x 5 2 * gY x := by
    rw [hN5]; simp only [inner_add_left, real_inner_smul_left, gY, gJ, gK]; ring
  have z0pos : 0 < ⟪x 5 - x 0, x 0 - x 1⟫ := by
    rw [hN, real_inner_smul_left, F.inner_sub, hL]; exact mul_pos hc0 (mul_pos hLp hρ6)
  have z6neg : ⟪x 5 - x 0, x 6 - x 1⟫ < 0 := by
    rw [hN, real_inner_smul_left, F.inner_sub, hK]
    nlinarith [mul_pos hc0 (mul_pos (neg_pos.2 hKn) hρ6)]
  -- d > 1
  have hd1 : 1 < Yf x 5 0 := by
    rw [z0] at z0pos
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg he.le hi, mul_nonneg hf.le hj, mul_nonneg (sub_nonneg.2 hh) hg.le]
  -- a > 1
  have ha1 : 1 < Yf x 4 0 := by
    have hM := hOr.2.2.1
    have hb3 := hOr.2.1
    have hMN : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
      have e : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
        rw [h38_hx3 hF, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hNN := real_inner_self_pos.2 (orth_ne F).2.2
      have hs := h38_hs hF
      by_contra hh; push Not at hh
      nlinarith [mul_pos hs hh, mul_nonneg (sub_nonneg.2 ht1) hNN.le]
    have hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0 := by
      have e : x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) := by abel
      rw [e, inner_add_right, real_inner_comm, hM]; linarith
    have hMd : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxY F 4]; module
    have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    have hME' : ⟪x 4 - x 0, x 2 - x 0⟫ = -(Yf x 4 0 - 1) * (gG x + gI x) + Yf x 4 1 * (gX x + gI x) +
        Yf x 4 2 * (gJ x - gK x) := by
      rw [hMd, hE, me_expand]
      simp only [gG, gI, gJ, gX, gK]
      ring
    rw [hME'] at hME
    by_contra hh; push Not at hh
    have p1 := mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ gG x + gI x by linarith)
    have p2 := mul_pos hb (show 0 < gX x + gI x by linarith)
    have p3 := mul_nonneg hc.le (sub_nonneg.2 hjk)
    linarith
  -- R5 < 1
  have hR : R5 x < 1 := by
    have hmu : gJ x / gY x ≤ muG x := by
      unfold muG
      rw [div_le_div_iff₀ hY hS]
      have : (gI x * (gY x + gK x) + gJ x * (gX x + gK x)) * gY x - gJ x * gS x =
          gI x * gY x * (gY x + gK x) + gJ x * gK x * gY x + gJ x * gK x ^ 2 := by unfold gS; ring
      nlinarith [mul_nonneg (mul_nonneg hi hY.le) (show 0 ≤ gY x + gK x by linarith),
        mul_nonneg (mul_nonneg hj hk) hY.le, mul_nonneg hj (sq_nonneg (gK x))]
    have hfY : Yf x 5 2 * gY x < Yf x 5 0 * gJ x := by
      rw [z6] at z6neg
      nlinarith [mul_nonneg (sub_nonneg.2 hjk) hk, mul_nonneg hk (sub_nonneg.2 he1.le),
        mul_nonneg hk (sub_nonneg.2 hjk), mul_nonneg (sub_nonneg.2 he1.le) hk]
    have hfmu : Yf x 5 2 < Yf x 5 0 * muG x := by
      have h1 : Yf x 5 0 * (gJ x / gY x) ≤ Yf x 5 0 * muG x := mul_le_mul_of_nonneg_left hmu hd.le
      have h2 : Yf x 5 2 < Yf x 5 0 * (gJ x / gY x) := by
        rw [mul_div_assoc', lt_div_iff₀ hY]; linarith
      linarith
    unfold R5; linarith
  exact ⟨hq1, hp, hd1, ha1, hs1, hJ, hjk, hR⟩

end Minimality.A43
