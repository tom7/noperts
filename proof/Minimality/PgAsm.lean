module

public import Minimality.PgRest
public import Minimality.PgDT
public import Minimality.A42lt

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j

open Minimality.A42ge Minimality.A42lt

namespace Minimality.PgAsm

variable {x : Fin 7 → ℝ³}

/-- (1) -/
theorem pgYu : A42ge.PgYu := PgYuP.pgYu_of PgRest.pgMT PgDT.pgDTTie PgRest.pgEq5

theorem zfacts_pge (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 < 1) :
    ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∧ 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hq : Yf x 3 1 ≤ 1 := hq1.le
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hwp := w_mul_p F
  have hr0 : 0 < Yf x 3 2 := by linarith
  have hx3 := hxY F 3
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR hr
  obtain ⟨hmr, hNP'⟩ := mirror_rows hCR hq
  obtain ⟨b3, b6⟩ := Minimality.A33Rows.rows hCR hr
  have e1 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1
  have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1
  have hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ := by
    rw [e3, e4]; linarith
  have hl := hl_of_fac F hCR
  -- z6 <= 0
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  have hz6 : ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 := by
    by_contra hz6; push Not at hz6
    have hr1 : 1 < omega3 x * Yf x 3 0 := by rw [← hr_eq]; exact hr
    have hx3' : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
        (omega3 x * Yf x 3 0) • (x 6 - x 1) := by
      rw [hxY F 3, hq1, hr_eq]
    have hrd : Yf x 3 0 * Yf x 5 2 < omega3 x * Yf x 3 0 * Yf x 5 0 := by
      have := A38.rd_pf_yf' F
      rw [hr_eq] at this; nlinarith [this]
    have b3' : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := b3
    exact hnl (Minimality.A34.pview_q1 F hO hinj hw hp hr1 hx3' (hxY F 5) he1.le hrd hRH hcap hNP' b3' b6 hz6
      (n2P_neg' F hCR) hl)
  -- N.P = 0
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr_eq]; module
  have hle : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 := by
    have c := real_inner_comm (x 5 - x 0) (x 3 - x 2)
    have e : ⟪x 3 - x 2, x 5 - x 0⟫ = ⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 2 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hge : 0 ≤ ⟪x 5 - x 0, x 3 - x 2⟫ := by
    rw [hRP, real_inner_smul_right]; exact mul_nonneg hp.le hNP'
  have hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := le_antisymm hle hge
  have hNP0 : ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
    rw [hRP, real_inner_smul_right] at hNP
    rcases mul_eq_zero.1 hNP with h | h
    · exact absurd h hp.ne'
    · exact h
  have hz0 : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hNP0
    have c1 := real_inner_comm (x 5 - x 0) (x 0 - x 1)
    have c2 := real_inner_comm (x 5 - x 0) (x 6 - x 1)
    nlinarith [mul_nonneg hw.le (neg_nonneg.2 hz6)]
  exact ⟨hz6, hz0⟩

theorem TN_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫) : 0 < ⟪x 2 - x 6, x 5 - x 0⟫ := by
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have he1 : Yf x 5 1 < 1 := lt_of_lt_of_le (eq_fr F C.hF C.hO).1 (h38_hq C.hF)
  obtain ⟨hz6, hz0⟩ := zfacts_pge F hCR hr C.hq1 he1
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have e : ⟪x 2 - x 6, x 5 - x 0⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ + ⟪x 0 - x 1, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫
      - ⟪x 6 - x 1, x 5 - x 0⟫ := by
    simp only [← inner_add_left, ← inner_sub_left]; congr 1; abel
  rw [e]; linarith

theorem orthNeg : PgRest.OrthNeg := by
  intro x F s t C hyN hyu
  have hL := h38_hnl C.hF
  have hTN := TN_pos F C hyN.ge
  set T := ⟪x 2 - x 6, x 3 - x 5⟫ with hT
  set h := (|T| + 1) / ⟪x 2 - x 6, x 5 - x 0⟫ with hh
  have hh0 : 0 < h := by positivity
  have hS := sweepSigns_pge F C hh0
  have hd := (sweep_depth F C.hNP hyN.ge hh0).1
  have hyV : ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ < 0 := by rw [inner_aff, hyN]; linarith
  have := (rule8 F hL _ hS hyV hd).2.2
  rw [inner_aff] at this
  have hm : ⟪x 2 - x 6, x 5 - x 0⟫ * h = |T| + 1 := by rw [hh]; field_simp
  linarith [neg_abs_le T]

theorem orthPos : PgRest.OrthPos := by
  intro x F s t C hyN hyu
  have hL := h38_hnl C.hF
  have e8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]
  obtain ⟨δ, hδ, hδ'⟩ := aff_pos_near ⟪F.N 8, x 3 - x 5⟫ ⟪F.N 8, x 5 - x 0⟫ e8
  have hT : 0 ≤ ⟪x 2 - x 6, x 3 - x 5⟫ := by
    refine aff_nonneg_of_small _ ⟪x 2 - x 6, x 5 - x 0⟫ δ hδ fun h hh hhδ => ?_
    have := (rule9 F hL _ (sweepSigns_pge F C hh) (by rw [inner_aff, hyN]; linarith)
      (by have := hδ' h hh hhδ; rw [inner_aff]; linarith) (sweep_depth F C.hNP hyN.ge hh).2).2
    rw [inner_aff] at this; linarith
  have ht : 1 < t := by
    rcases C.ht1.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := PgYuP.inner_u_t1 F C h.symm (x 2 - x 6)
      have hMT := PgRest.pgMT x F s t C
      have hs : 0 < s := (h38_dom C.hF).2.2.2.2.1
      rw [real_inner_comm] at hMT
      have := mul_neg_of_pos_of_neg hs hMT
      linarith
  rcases C.hu5.lt_or_eq with h5 | h5
  · exact hL (PgDT.pgDT_gen F C ht h5 hT)
  · have := PgRest.Tneg F C h5
    linarith

theorem pgOrth : A42ge.PgOrth := PgRest.pgOrth_of orthNeg orthPos

theorem pge_sweep' (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (C : PgCtx x F s t) : Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x := by
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := C.hO.1
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
  rcases hB.lt_or_eq with hpos | h0
  · right
    have hS := PgTieP.sweepFacts_pge' pgYu F C hpos
    obtain ⟨Z, hZ, h3, hy, hT', -, -, hor⟩ := sweep_endpoint F (h38_hnl C.hF) hS
    exact strata_of_Z F hZ h3 hy hT' hor
  · exact Or.inl (pgOrth x F s t C h0.symm)

theorem redC2_false' (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hF : H38Facts x F s t) (hO : Open38 x) (hC : RedC2 x F) : False := by
  have C := pgCtx_of_redC2 F hF hO hC
  have hH := Hh_lt_one_h F hF
  have hF6 : Fv F 6 (Hh x) ≤ 0 := hC.1.2.2.2.2
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := by
    have := hO.1
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, inner_neg_left]; linarith
  rcases hB.lt_or_eq with hpos | h0
  · have hS := PgTieP.sweepFacts_pge' pgYu F C hpos
    obtain ⟨h, hh, hN, -, hy, hT', -, -, -⟩ := sweep_endpoint_h F (h38_hnl hF) hS
    have := f6_pos_of_endpoint F hh hH hy hT' hN
    linarith
  · have := f6_pos_of_orth F hH (pgOrth x F s t C h0.symm)
    linarith


/-! ## (4) `PgCtxOf` -/

theorem pgCtxOf : A42ge.PgCtxOf := by
  intro x F s t h hpd hne
  have hF := h.1
  have hO := h.2.1
  have hQ : HighQ1 x F t := by
    rcases high38_reduce_h38 hF hO with h1 | h1 | h1
    · exact absurd h1.2.2.1 (not_lt.2 hpd)
    · exact absurd h1.2.2.1 (not_lt.2 hpd)
    · exact h1
  obtain ⟨hq1, he1, hd1, -, -, -, -, hNP0, -, htc⟩ := hQ
  have ht1 : 1 ≤ t := by
    by_contra hlt; push Not at hlt
    rcases htc hlt.le with h1 | h1
    · exact absurd h1.1 hlt.ne
    · exact absurd h1.2.1 (not_lt.2 hpd)
  have hp := p_pos F
  have hwp := w_mul_p F
  rw [hq1] at hwp
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    have : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, this]; module
  have hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
    rw [hRP, real_inner_smul_right, hNP0]; ring
  have hf5 := F.neg 5 0 (by decide)
  have hN5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0 := by
    rw [n5_N F]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hf5.le
  have hu5 : ⟪F.N 5, x 3 - x 5⟫ ≤ 0 := by
    rw [n5_u F]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hf5.le
  refine ⟨hF, hO, hq1, ht1, hNP, hN5, hu5, ?_⟩
  rcases hpd.lt_or_eq with h1 | h1
  · left; rw [n5_u F]; exact mul_neg_of_pos_of_neg (by linarith) hf5
  · right; rw [n5_N F]
    have h2 : 1 < Yf x 5 0 := by
      rcases hd1.lt_or_eq with h2 | h2
      · exact h2
      · exact absurd ⟨by rw [← h1, ← h2], h2.symm⟩ hne
    exact mul_neg_of_pos_of_neg (by linarith) hf5

theorem coords_h38 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) :
    0 < Yf x 4 1 ∧ 0 < Yf x 5 1 ∧ 0 < Yf x 5 2 ∧
    0 < Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1 ∧
    0 < Yf x 5 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2 - 1) := by
  have hCR := h38_dom hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  obtain ⟨-, hb4, -⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, he, hf⟩ := yf_pos' F 5 (by decide)
  refine ⟨hb4, he, hf, ?_, ?_⟩
  · have ha1 := H.a1
    simp only [H.hY0, H.hY1] at ha1
    rw [show (![0, 0, 0] : Fin 3 → ℝ) - ![1, 0, 0] = ![-1, 0, 0] from by
      ext i; fin_cases i <;> norm_num] at ha1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at ha1
    simp at ha1
    linarith
  · have hb5 := H.b5
    simp only [H.hY0, H.hY6] at hb5
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hb5
    simp at hb5
    nlinarith


theorem jge_pd (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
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



/-- `t >= 1` on `HighQ1` when `d <= p`. -/
theorem t1_highQ1 {F : S0xFac 9 s0x_S24 x} {t : ℝ} (hQ : HighQ1 x F t) (hpd : Yf x 5 0 ≤ Yf x 3 0) : 1 ≤ t := by
  by_contra hlt; push Not at hlt
  rcases hQ.2.2.2.2.2.2.2.2.2 hlt.le with h1 | h1
  · exact absurd h1.1 hlt.ne
  · exact absurd h1.2.1 (not_lt.2 hpd)

theorem pg2a : A42ge.Pg2a := by
  intro x F s t h hp1 hd1
  have hF := h.1
  have hO := h.2.1
  have hCR := h38_dom hF
  have hQ : HighQ1 x F t := by
    rcases high38_reduce_h38 hF hO with h1 | h1 | h1
    · exact absurd h1.2.2.1 (by rw [hp1, hd1]; exact lt_irrefl _)
    · exact absurd h1.2.2.1 (by rw [hp1, hd1]; exact lt_irrefl _)
    · exact h1
  have ht1 : 1 ≤ t := t1_highQ1 hQ (by rw [hp1, hd1])
  obtain ⟨hq1, he1, -, -, -, -, -, -, hd11, -⟩ := hQ
  obtain ⟨hi0, hj0, -⟩ := hd11 hd1
  have hs : 0 < s := h38_hs hF
  obtain ⟨c0, c1, c2⟩ := A38.coords_comb' F hCR
  obtain ⟨hb4, hc4, hcc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd5, he5, hf5⟩ := yf_pos' F 5 (by decide)
  have hA : Yf x 4 0 = 1 := by
    rw [hp1, hd1] at c0
    have : s * (Yf x 4 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hs.ne'
    · linarith
  have hq : Yf x 5 1 < Yf x 3 1 := by rw [hq1]; exact he1
  have hr : Yf x 5 2 ≤ Yf x 3 2 := by
    nlinarith [mul_pos hs hcc, mul_nonneg (sub_nonneg.2 ht1) hf5.le]
  have hJ := jge_pd F hF (by rw [hp1, hd1]) hq hr
  have hD4 := d4_gt_one F hF hO hJ
  have hdet := (coords_h38 F hF).2.2.2.1
  -- facet 3 is tangent to A
  have eq3 : ∀ v : Fin 7, (v = 4 ∨ v = 5) → F.f 3 (x v) = 0 := by
    intro v hv; rcases hv with rfl | rfl
    · exact F.zero 3 4 (by decide)
    · exact F.zero 3 5 (by decide)
  have rel : ∀ v : Fin 7, F.f 3 (x v) = 0 →
      F.f 3 (x v) - F.f 3 (x 1) = Yf x v 0 * (F.f 3 (x 0) - F.f 3 (x 1)) +
        Yf x v 1 * (F.f 3 (x 2) - F.f 3 (x 1)) + Yf x v 2 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    intro v _
    have := congrArg (fun w => ⟪F.N 3, w⟫) (hxY F v)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    exact this
  have r4 := rel 4 (eq3 4 (Or.inl rfl))
  have r5 := rel 5 (eq3 5 (Or.inr rfl))
  have h30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  rw [eq3 4 (Or.inl rfl), h30, hA] at r4
  rw [eq3 5 (Or.inr rfl), h30, hd1] at r5
  set β := F.f 3 (x 2) - F.f 3 (x 1) with hβ
  set γ := F.f 3 (x 6) - F.f 3 (x 1) with hγ
  have hβ0 : β = 0 := by
    have e1 : Yf x 4 1 * β + Yf x 4 2 * γ = 0 := by linarith
    have e2 : Yf x 5 1 * β + Yf x 5 2 * γ = 0 := by linarith
    have : (Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1) * β = 0 := by linear_combination Yf x 4 2 * e2 - Yf x 5 2 * e1
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hdet.ne'
    · exact h2
  have hγ0 : γ = 0 := by
    have e1 : Yf x 4 1 * β + Yf x 4 2 * γ = 0 := by linarith
    rw [hβ0] at e1
    have : Yf x 4 2 * γ = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hcc.ne'
    · exact h2
  have hg := gG_pos F
  have hF3 : Fv F 3 (Hh x) ≤ 0 := by
    rcases redAC2D4 F h with hA' | hC | hD
    · have hR5 : 1 ≤ R5 x := hA'
      have hmu : muG x = 0 := by simp [muG, hi0, hj0]
      have hH : Hh x ≤ 0 := by
        have : 0 ≤ Yf x 5 1 + Yf x 5 2 - 1 := by
          unfold R5 at hR5; rw [hmu, hd1] at hR5; linarith
        unfold Hh; rw [hd1]; linarith
      have hz := (gram_rows F (Hh x)).1
      rw [hi0, hj0] at hz
      have hz' : gG x * aZ x (Hh x) = Hh x := by linarith
      have ha : aZ x (Hh x) ≤ 0 := by
        by_contra hpos; push Not at hpos
        nlinarith [mul_pos hg hpos]
      rw [Fv_eq, h30, ← hβ, ← hγ, hβ0, hγ0]
      have h31 := F.neg 3 1 (by decide)
      nlinarith [mul_nonneg (neg_nonneg.2 h31.le) (neg_nonneg.2 ha)]
    · exact absurd hC.2.2 (by rw [hp1, hd1]; exact lt_irrefl _)
    · exact hD.1.2.1.le
  exact Or.inl (Minimality.Lem256.lem256_core F hF hO hA.le hD4 hF3)

theorem h38Res4_pge_final (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t)
    (hpd : Yf x 5 0 ≤ Yf x 3 0) : Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x := by
  by_cases h11 : Yf x 3 0 = 1 ∧ Yf x 5 0 = 1
  · exact pg2a x F s t h h11.1 h11.2
  · exact pge_sweep' F (pgCtxOf x F s t h hpd h11)

end Minimality.PgAsm
