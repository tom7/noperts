module

public import Minimality.A33CDE
public import Minimality.A34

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
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3

namespace Minimality.A37

variable {x : Fin 7 → ℝ³}

/-! ## (1) `R5 >= 1` is `H <= -mu`, and `-w < H` -/

theorem R5_sub_one (F : S0xFac 9 s0x_S24 x) :
    R5 x - 1 = -(Yf x 5 0) * (Hh x + muG x) := by
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hHe := Hh_eq hd
  unfold R5
  linear_combination hHe

theorem R5_ge_iff (F : S0xFac 9 s0x_S24 x) : 1 ≤ R5 x ↔ Hh x ≤ -muG x := by
  rw [← not_lt, R5_iff F, not_lt]

theorem neg_w_lt_H (F : S0xFac 9 s0x_S24 x) : -omega3 x < Hh x := neg_w_lt_Hh F

/-- `R5 >= 1` forces `mu < w`. -/
theorem mu_lt_w (F : S0xFac 9 s0x_S24 x) (h5 : 1 ≤ R5 x) : muG x < omega3 x := by
  have h1 := (R5_ge_iff F).1 h5
  have h2 := neg_w_lt_Hh F (x := x)
  linarith

/-! ## the named shape regions -/

def HighMix (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 < 1 ∧ t ≤ 1 ∧ Yf x 3 0 < Yf x 5 0 ∧ Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 ∧
  Kc F < Lc F ∧ 0 ≤ Kc F ∧ gI x ≤ gK x ∧
  0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∧
  (Yf x 5 0 - Yf x 3 0) + omega4 x * (Yf x 3 1 - Yf x 5 1) ≤ Yf x 3 2 - Yf x 5 2

def HighT (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 < 1 ∧ 1 ≤ t ∧ Yf x 3 0 < Yf x 5 0 ∧ Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 ∧
  Yf x 4 0 < 1 ∧ Kc F < Lc F ∧ 0 ≤ Kc F ∧ gI x ≤ gK x ∧
  Yf x 4 1 + Yf x 4 2 * Kc F ≤ (1 - Yf x 4 0) * Lc F ∧
  (1 < t → Yf x 4 1 + Yf x 4 2 * Kc F < (1 - Yf x 4 0) * Lc F) ∧
  (t = 1 → (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
    (0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫))

def HighQ1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ 1 ≤ Yf x 5 0 ∧ ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∧
  Kc F < 0 ∧ 0 < Lc F ∧ gI x ≤ gK x ∧
  ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 ∧
  (Yf x 5 0 = 1 → gI x = 0 ∧ gJ x = 0 ∧ Yf x 5 2 * gY x = Yf x 5 1 * gK x) ∧
  (t ≤ 1 → (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
    (0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ Yf x 3 0 < Yf x 5 0 ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫))

/-! ## common inputs -/

theorem vol3_self (a b : ℝ³) : vol3 a b a = 0 := by
  simp only [vol3]; ring

section common
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem obl6_zero : oblX6 x 0 = 0 := by
  unfold oblX6; rw [vol3_self]; simp

theorem coords_comb (hF : B17Facts x F s t) :
    Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hx3 := facts_hx3 hF
  have hs := facts_hs hF
  have ht := facts_ht hF
  have h : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hx3]; abel
  obtain ⟨m0, m2⟩ := Minimality.AxM.lemM F hs ht hx3
  have m6 := Minimality.Type24.oblX6_comb h
  rw [obl6_zero F] at m6
  obtain ⟨a3, a4, a5⟩ := (yf_obl F 3)
  obtain ⟨b3, b4, b5⟩ := (yf_obl F 4)
  obtain ⟨c3, c4, c5⟩ := (yf_obl F 5)
  refine ⟨?_, ?_, ?_⟩
  · rw [a3, b3, c3]; linarith
  · rw [a4, b4, c4]; exact m2
  · rw [a5, b5, c5]; linarith

theorem l_mul_b :
    omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
  obtain ⟨b3, b4, b5⟩ := (yf_obl F 4)
  have hb : 0 < oblX2 x 4 := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  rw [b3, b4, b5]; unfold omega4; field_simp

theorem l_pos (hF : B17Facts x F s t) : 0 < omega4 x :=
  (Minimality.ChainTails3.cbarIn_of_coreRestDomain (facts_dom hF)).2.1

/-- (n4 . u) in `Yf` form. -/
theorem n4u_yf (hF : B17Facts x F s t) (ht : t ≤ 1) :
    0 ≤ (Yf x 3 2 - Yf x 5 2) + omega4 x * (Yf x 5 1 - Yf x 3 1) - (Yf x 5 0 - Yf x 3 0) := by
  have h4 := n4u_nonneg F hF ht
  rw [Edge35.n4_expr F] at h4
  have := F.neg 4 1 (by decide)
  obtain ⟨a3, a4, a5⟩ := (yf_obl F 3)
  obtain ⟨c3, c4, c5⟩ := (yf_obl F 5)
  rw [a3, a4, a5, c3, c4, c5]
  by_contra hc; push Not at hc
  nlinarith [mul_pos (neg_pos.2 this) (neg_pos.2 hc)]

theorem K_nonneg (hF : B17Facts x F s t) (hq : Yf x 3 1 < 1) : 0 ≤ Kc F := by
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hm := mirror_cut F hF hq
  have hrd : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
    have := rd_pf_pos F
    rw [(yf_obl F 3).1, (yf_obl F 3).2.2, (yf_obl F 5).1, (yf_obl F 5).2.2]; exact this
  by_contra hK; push Not at hK
  have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
      Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
    linear_combination Yf x 5 0 * e1 - Yf x 3 0 * e2
  nlinarith [mul_neg_of_pos_of_neg hrd hK]

theorem ik_of_KL (hF : B17Facts x F s t) (hKL : Kc F ≤ Lc F) : gI x ≤ gK x := by
  by_contra hik; push Not at hik
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hr : 0 < Yf x 3 2 := by linarith [facts_hr hF]
  have hq := facts_hq hF
  have hwp := w_mul_p F
  have hx3 := hxY F 3
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR (facts_hr hF)
  have hmr := (mirror_rows hCR hq).1
  have e1 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ := by
    have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1
    have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1
    rw [e3, e4]; linarith
  have hK : F.f 6 (x 6) ≤ F.f 6 (x 0) := by
    have h6 := c6_pos F
    unfold Kc Lc at hKL
    rw [div_le_div_iff_of_pos_right h6] at hKL
    linarith
  have hl := hl_of_fac F hCR
  have hik' : 0 < ⟪x 2 - x 1, x 6 - x 0⟫ := by
    have := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    rw [e2, inner_sub_right]
    simp only [gI, gK] at hik
    linarith
  exact facts_hnl hF (Minimality.A34.ca_cut F hO hinj hw hp hr hq hwp hx3 hRH hcap hK hl hik')

theorem rd_pf_yf : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
  have := rd_pf_pos F
  rw [(yf_obl F 3).1, (yf_obl F 3).2.2, (yf_obl F 5).1, (yf_obl F 5).2.2]; exact this

theorem n2M :
    Yf x 5 2 * (Yf x 4 0 - 1 + Yf x 4 1) < (Yf x 5 0 + Yf x 5 1 - 1) * Yf x 4 2 := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have e4 := f_expand F 2 4
  have e5 := f_expand F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4 e5
  rw [F.zero 2 5 (by decide)] at e5
  have n4 := F.neg 2 4 (by decide)
  have n1 := F.neg 2 1 (by decide)
  have key : Yf x 5 2 * F.f 2 (x 4) = (-F.f 2 (x 1)) *
      (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    linear_combination Yf x 5 2 * e4 - Yf x 4 2 * e5
  have h1 : Yf x 5 2 * F.f 2 (x 4) < 0 := mul_neg_of_pos_of_neg hf n4
  rw [key] at h1
  have := neg_of_mul_neg_right h1 (neg_pos.2 n1).le
  linarith

theorem n2P_neg (hF : B17Facts x F s t) :
    ⟪F.N 2, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ < 0 := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hw := w_pos (facts_dom hF)
  have e5 := f_expand F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e5
  have n1 := F.neg 2 1 (by decide)
  have h35 := Minimality.ChainTails3.omega35_gt_one
    (Minimality.ChainTails3.cbarIn_of_coreRestDomain (facts_dom hF))
  have hf' : 0 < oblX6 x 5 := by rw [← (yf_obl F 5).2.2]; exact hf
  have hobl : omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [(yf_obl F 5).1, (yf_obl F 5).2.1, (yf_obl F 5).2.2]; unfold omega5; field_simp
  have hfw : Yf x 5 2 < omega3 x * (Yf x 5 0 + Yf x 5 1 - 1) := by
    rw [← hobl]; nlinarith [mul_lt_mul_of_pos_right h35 hf]
  have hX : Yf x 5 2 * ((F.f 2 (x 0) - F.f 2 (x 1)) + omega3 x * (F.f 2 (x 6) - F.f 2 (x 1))) =
      (-F.f 2 (x 1)) * (Yf x 5 2 - omega3 x * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    rw [F.zero 2 0 (by decide)]; linear_combination (-omega3 x) * e5
  have hneg : Yf x 5 2 * ((F.f 2 (x 0) - F.f 2 (x 1)) + omega3 x * (F.f 2 (x 6) - F.f 2 (x 1))) < 0 := by
    rw [hX]; nlinarith [mul_pos (neg_pos.2 n1) (sub_pos.2 hfw)]
  have := neg_of_mul_neg_right hneg hf.le
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
  exact this

theorem common_rows (hF : B17Facts x F s t) :
    0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ ∧
    ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ ∧
    0 ≤ ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ ∧
    ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
  have hCR := facts_dom hF
  have hq := facts_hq hF
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR (facts_hr hF)
  obtain ⟨hmr, hNP⟩ := mirror_rows hCR hq
  obtain ⟨b3, b6⟩ := Minimality.A33Rows.rows hCR (facts_hr hF)
  have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1; abel
  refine ⟨hRH, ?_, hNP, b3, b6⟩
  rw [e3, e4]; linarith

theorem hR_q1 (hq1 : Yf x 3 1 = 1) :
    x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr_eq]; module

theorem NP_zero (hF : B17Facts x F s t) (hq1 : Yf x 3 1 = 1) :
    ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
  obtain ⟨-, -, hNP, b3, -⟩ := common_rows F hF
  have h1 : ⟪x 3 - x 2, x 5 - x 0⟫ ≤ 0 := by
    rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, inner_sub_left]; linarith
  exact Minimality.A34.aux_NP0 (x 3 - x 2) _ (x 5 - x 0) (p_pos F) (hR_q1 F hq1) h1 hNP

theorem pview_close (hF : B17Facts x F s t) (hq1 : Yf x 3 1 = 1) (he : Yf x 5 1 ≤ 1)
    (hz6 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫) : False := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  have hr1 : 1 < omega3 x * Yf x 3 0 := by rw [← hr_eq]; exact facts_hr hF
  have hx3 : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
      (omega3 x * Yf x 3 0) • (x 6 - x 1) := by
    rw [hxY F 3, hq1, hr_eq]
  have hx5 := hxY F 5
  have hrd : Yf x 3 0 * Yf x 5 2 < omega3 x * Yf x 3 0 * Yf x 5 0 := by
    have := rd_pf_yf F
    rw [hr_eq] at this; nlinarith [this]
  obtain ⟨hRH, hcap, hNP, b3, b6⟩ := common_rows F hF
  exact facts_hnl hF (Minimality.A34.pview_q1 F hO hinj hw hp hr1 hx3 hx5 he hrd hRH hcap hNP b3 b6 hz6
    (n2P_neg F hF) (hl_of_fac F hCR))

theorem hN_eq : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
    Yf x 5 2 • (x 6 - x 1) := by
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module

theorem N_dot_A : ⟪x 5 - x 0, x 0 - x 1⟫ =
    (Yf x 5 0 - 1) * gG x - Yf x 5 1 * gI x - Yf x 5 2 * gJ x := by
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  rw [hN_eq F]
  simp only [inner_add_left, real_inner_smul_left, c1, c2, gG, gI, gJ]; ring

theorem N_dot_C : ⟪x 5 - x 0, x 6 - x 1⟫ =
    (Yf x 5 0 - 1) * (-gJ x) + Yf x 5 1 * (-gK x) + Yf x 5 2 * gY x := by
  rw [hN_eq F]
  simp only [inner_add_left, real_inner_smul_left, gY, gJ, gK]; ring

theorem q1_core (hF : B17Facts x F s t) (hq1 : Yf x 3 1 = 1) (he : Yf x 5 1 < 1) :
    Kc F < 0 ∧ 0 < Lc F ∧ gI x ≤ gK x ∧ ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∧ 1 ≤ Yf x 5 0 ∧
    ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 ∧
    (Yf x 5 0 = 1 → gI x = 0 ∧ gJ x = 0 ∧ Yf x 5 2 * gY x = Yf x 5 1 * gK x) := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  obtain ⟨E1, E2⟩ := Kc_eqs F
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  have hrd := rd_pf_yf F
  have hwd : 0 < omega3 x * Yf x 5 0 - Yf x 5 2 := by
    have : 0 < Yf x 3 0 * (omega3 x * Yf x 5 0 - Yf x 5 2) := by
      rw [hr_eq] at hrd; nlinarith [hrd]
    exact pos_of_mul_pos_right this hp.le
  have hLK : Lc F = -omega3 x * Kc F := by
    have : Yf x 3 0 * (Lc F - (-omega3 x * Kc F)) = 0 := by
      linear_combination E1 - Kc F * hr_eq - hq1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hKe : (omega3 x * Yf x 5 0 - Yf x 5 2) * Kc F = -(1 - Yf x 5 1) := by
    rw [hLK] at E2; linear_combination (-1) * E2
  have hK : Kc F < 0 := by
    have : (omega3 x * Yf x 5 0 - Yf x 5 2) * Kc F < 0 := by rw [hKe]; linarith
    exact neg_of_mul_neg_right this hwd.le
  have hL : 0 < Lc F := by rw [hLK]; nlinarith [mul_pos hw (neg_pos.2 hK)]
  have hik := ik_of_KL F hF (by linarith)
  have hNP := NP_zero F hF hq1
  have hz6 : ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 := by
    by_contra hz; push Not at hz
    exact pview_close F hF hq1 he.le hz
  have hz6' : ⟪x 5 - x 0, x 6 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hz6
  have hNP' : ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right] at hNP; exact hNP
  rw [N_dot_A F] at hNP'
  have hi := gI_nn hO
  have hj := gJ_nn hO
  have hg := gG_pos F
  have hd1 : 1 ≤ Yf x 5 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hg (sub_pos.2 hc), mul_nonneg he0.le hi, mul_nonneg hf.le hj,
      mul_nonneg hw.le (neg_nonneg.2 hz6')]
  refine ⟨hK, hL, hik, hz6, hd1, hNP, fun hd1' => ?_⟩
  have hsum : Yf x 5 1 * gI x + Yf x 5 2 * gJ x - omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [hd1'] at hNP'; linarith
  have hi0 : gI x = 0 := by
    nlinarith [mul_nonneg he0.le hi, mul_nonneg hf.le hj, mul_nonneg hw.le (neg_nonneg.2 hz6'),
      mul_pos he0 hf]
  have hj0 : gJ x = 0 := by
    nlinarith [mul_nonneg he0.le hi, mul_nonneg hf.le hj, mul_nonneg hw.le (neg_nonneg.2 hz6'),
      mul_pos he0 hf]
  have hz0 : ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [hi0, hj0] at hsum
    have : omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hw.ne'
  rw [N_dot_C F, hd1', hj0] at hz0
  exact ⟨hi0, hj0, by linarith⟩

theorem mix_close (hF : B17Facts x F s t) (ht : t ≤ 1) (hq : Yf x 3 1 < 1)
    (hpd : Yf x 3 0 < Yf x 5 0) (hqe : Yf x 5 1 < Yf x 3 1)
    (hy : 0 < ⟪x 2 - x 5, x 3 - x 5⟫) (hBu : 0 < ⟪x 2 - x 1, x 3 - x 5⟫) : HighMix x F t := by
  have hK0 := K_nonneg F hF hq
  have h4 := n4u_yf F hF ht
  have hl := l_pos F hF
  obtain ⟨E1, E2⟩ := Kc_eqs F
  have hα : 0 < Yf x 5 0 - Yf x 3 0 := sub_pos.2 hpd
  have hβ : 0 < Yf x 3 1 - Yf x 5 1 := sub_pos.2 hqe
  have hlb := mul_pos hl hβ
  have hγ : Yf x 5 0 - Yf x 3 0 + omega3 x * 0 < Yf x 3 2 - Yf x 5 2 := by nlinarith
  have hf : Yf x 5 2 < Yf x 3 2 := by linarith
  have hLeq : (Yf x 5 0 - Yf x 3 0) * Lc F =
      (Yf x 3 1 - Yf x 5 1) + (Yf x 3 2 - Yf x 5 2) * Kc F := by linear_combination E2 - E1
  have hLK : 0 < (Yf x 5 0 - Yf x 3 0) * (Lc F - Kc F) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hγ.le) hK0]
  have hKL : Kc F < Lc F := by
    have := pos_of_mul_pos_right hLK hα.le; linarith
  have hik := ik_of_KL F hF hKL.le
  refine ⟨hq, ht, hpd, hqe, hf, hKL, hK0, hik, hy, hBu, by linarith⟩


set_option maxHeartbeats 1000000 in
theorem highT_core (hF : B17Facts x F s t) (hq : Yf x 3 1 < 1) (ht1 : 1 ≤ t) :
    Yf x 3 0 < Yf x 5 0 ∧ Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 ∧ Yf x 4 0 < 1 ∧
    Kc F < Lc F ∧ 0 ≤ Kc F ∧ gI x ≤ gK x ∧
    Yf x 4 1 + Yf x 4 2 * Kc F ≤ (1 - Yf x 4 0) * Lc F ∧
    (1 < t → Yf x 4 1 + Yf x 4 2 * Kc F < (1 - Yf x 4 0) * Lc F) := by
  have hs := facts_hs hF
  obtain ⟨hp', hq', hr'⟩ := coords_comb F hF
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hp := p_pos F
  have hr0 : 0 < Yf x 3 2 := by linarith [facts_hr hF]
  have hK0 := K_nonneg F hF hq
  obtain ⟨E1, E2⟩ := Kc_eqs F
  have hLlt := Lc_lt F
  have hn2 := n2M F
  have hlb := l_mul_b F
  have hlp := l_pos F hF
  have hqe : Yf x 5 1 < Yf x 3 1 := by
    linarith only [hq', mul_pos hs hb, mul_nonneg (sub_nonneg.2 ht1) he.le]
  have hfr : Yf x 5 2 < Yf x 3 2 := by
    linarith only [hr', mul_pos hs hc, mul_nonneg (sub_nonneg.2 ht1) hf.le]
  have g4 : s * (Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F) = (1 - Lc F) * (1 - t) := by
    rw [hp', hq', hr'] at E1
    linear_combination E1 - t * E2
  have hle : Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F ≤ 0 := by
    have : s * (Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F) ≤ 0 := by
      rw [g4]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hLlt.le) (sub_nonpos.2 ht1)
    exact nonpos_of_mul_nonpos_right this hs
  have hte : t * Yf x 5 1 < 1 := by linarith only [hq, hq', mul_pos hs hb]
  have hineq : (Yf x 4 0 - 1) * Yf x 3 2 < Yf x 4 2 * Yf x 3 0 := by
    rw [hp', hr']
    linarith only [mul_pos (lt_of_lt_of_le one_pos ht1) (sub_pos.2 hn2), mul_pos hc (sub_pos.2 hte),
      mul_pos (mul_pos (lt_of_lt_of_le one_pos ht1) hb) hf]
  have hL0 : 0 < Lc F := by
    by_contra hL; push Not at hL
    have key : Yf x 3 2 * (Lc F * (Yf x 4 0 - 1) + Yf x 4 1 + Yf x 4 2 * Kc F) =
        Lc F * ((Yf x 4 0 - 1) * Yf x 3 2 - Yf x 4 2 * Yf x 3 0) + Yf x 4 1 * Yf x 3 2 +
          Yf x 4 2 * (1 - Yf x 3 1) := by
      linear_combination Yf x 4 2 * E1
    have h1 := mul_nonneg (neg_nonneg.2 hL) (sub_pos.2 hineq).le
    have h2 : Yf x 3 2 * (Lc F * (Yf x 4 0 - 1) + Yf x 4 1 + Yf x 4 2 * Kc F) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith only [hle])
    linarith only [key, h1, h2, mul_pos hb hr0, mul_pos hc (sub_pos.2 hq)]
  have hacc : Yf x 4 1 + Yf x 4 2 * Kc F ≤ (1 - Yf x 4 0) * Lc F := by linarith only [hle]
  have hpos : 0 < Yf x 4 1 + Yf x 4 2 * Kc F := add_pos_of_pos_of_nonneg hb (mul_nonneg hc.le hK0)
  have ha1 : Yf x 4 0 < 1 := by
    by_contra h; push Not at h
    linarith only [hacc, hpos, mul_nonneg (sub_nonneg.2 h) hL0.le]
  have hca : 1 - Yf x 4 0 < Yf x 4 2 := by linarith only [hlb, mul_pos hlp hb]
  have hLK : Kc F < Lc F := by
    have : 0 < (1 - Yf x 4 0) * (Lc F - Kc F) := by
      linarith only [hacc, hb, mul_nonneg (sub_nonneg.2 hca.le) hK0]
    exact sub_pos.1 (pos_of_mul_pos_right this (sub_pos.2 ha1).le)
  have hdp : Yf x 3 0 < Yf x 5 0 := by
    have hLeq : (Yf x 5 0 - Yf x 3 0) * Lc F =
        (Yf x 3 1 - Yf x 5 1) + (Yf x 3 2 - Yf x 5 2) * Kc F := by linear_combination E2 - E1
    have : 0 < (Yf x 5 0 - Yf x 3 0) * Lc F := by
      rw [hLeq]
      exact add_pos_of_pos_of_nonneg (sub_pos.2 hqe) (mul_nonneg (sub_pos.2 hfr).le hK0)
    exact sub_pos.1 (pos_of_mul_pos_left this hL0.le)
  refine ⟨hdp, hqe, hfr, ha1, hLK, hK0, ik_of_KL F hF hLK.le, hacc, fun ht2 => ?_⟩
  have : s * (Yf x 4 0 * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F - Lc F) < 0 := by
    rw [g4]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hLlt) (sub_neg.2 ht2)
  linarith only [neg_of_mul_neg_right this hs.le]

set_option maxHeartbeats 1000000 in
theorem exc_false (hF : B17Facts x F s t) (ht : t ≤ 1) (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 = 1)
    (hpd : Yf x 3 0 < Yf x 5 0)
    (hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)) :
    False := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  obtain ⟨E1, E2⟩ := Kc_eqs F
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  have hrd := rd_pf_yf F
  rw [hq1] at E1
  rw [he1] at E2
  have hL0 : Lc F = 0 := by
    have : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Lc F = 0 := by
      linear_combination Yf x 3 2 * E2 - Yf x 5 2 * E1
    exact (mul_eq_zero.1 this).resolve_left hrd.ne'
  have hK0 : Kc F = 0 := by
    have : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F = 0 := by
      linear_combination Yf x 5 0 * E1 - Yf x 3 0 * E2
    exact (mul_eq_zero.1 this).resolve_left hrd.ne'
  have hik := ik_of_KL F hF (by rw [hL0, hK0])
  have h4 := n4u_yf F hF ht
  rw [hq1, he1] at h4
  have h4' : Yf x 5 0 - Yf x 3 0 ≤ Yf x 3 2 - Yf x 5 2 := by linarith
  have hBu : ⟪x 2 - x 1, x 3 - x 5⟫ = (Yf x 3 0 - Yf x 5 0) * ⟪x 0 - x 1, x 2 - x 1⟫ +
      (Yf x 3 1 - Yf x 5 1) * ⟪x 2 - x 1, x 2 - x 1⟫ + (Yf x 3 2 - Yf x 5 2) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [Minimality.A33CDE.uB_eq F, ← (yf_obl F 3).1, ← (yf_obl F 3).2.1, ← (yf_obl F 3).2.2, ← (yf_obl F 5).1,
      ← (yf_obl F 5).2.1, ← (yf_obl F 5).2.2]
  have hk := gK_nn hO
  have hi := gI_nn hO
  have hik0 : gI x = 0 ∧ gK x = 0 := by
    rcases hres with h | ⟨h1, h2⟩
    · exfalso
      rw [hBu, hq1, he1] at h
      simp only [gI, gK] at hik hk
      linarith only [h, mul_nonneg (sub_nonneg.2 h4') hk,
        mul_nonneg (sub_pos.2 hpd).le (sub_nonneg.2 hik)]
    · exact ⟨by simp [gI, h1], by simp [gK, h2]⟩
  obtain ⟨hi0, hk0⟩ := hik0
  have hNP := NP_zero F hF hq1
  have hNP' : ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right] at hNP; exact hNP
  rw [N_dot_A F, N_dot_C F, hi0, hk0, he1] at hNP'
  -- crown row: g - w j >= 0
  obtain ⟨hRH, hcap, hNPP, b3, b6⟩ := common_rows F hF
  have hq' := facts_hq hF
  obtain ⟨hmr, -⟩ := mirror_rows hCR hq'
  have hRB : 0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := hRH
  rw [hR_q1 F hq1, real_inner_smul_left] at hRB
  have hg := gG_pos F
  have hexp : ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ =
      gG x - omega3 x * gI x - omega3 x * gJ x - omega3 x ^ 2 * gK x := by
    have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
    have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c2, c3,
      gG, gI, gJ, gK]; ring
  rw [hexp, hi0, hk0] at hRB
  have hgwj : 0 ≤ gG x - omega3 x * gJ x := by
    linarith only [nonneg_of_mul_nonneg_right hRB hp]
  -- wY - j > 0
  have hD := gD_pos F
  have hX := gX_pos F
  have hY := gY_pos F
  have hj := gJ_nn hO
  have hgY : gG x * gY x > gJ x ^ 2 := by
    simp only [gD, gS, hi0, hk0] at hD
    have h : 0 < gX x * (gG x * gY x - gJ x ^ 2) := by linarith only [hD]
    exact sub_pos.1 (pos_of_mul_pos_right h hX.le)
  have hmr' : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    simp only [gG, gJ, gY]; linarith
  have hwY : 0 < omega3 x * gY x - gJ x := by
    by_contra hc; push Not at hc
    linarith only [hgY, mul_nonneg (sub_nonneg.2 hc) hY.le, mul_nonneg (sub_nonneg.2 hc) hj,
      mul_nonneg (sub_nonneg.2 hmr') hY.le]
  have hd1 : Yf x 5 0 < 1 := by
    by_contra hc; push Not at hc
    linarith only [hNP', mul_nonneg (sub_nonneg.2 hc) hgwj, mul_pos hf hwY]
  have hz6 : 0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
    rw [real_inner_comm, N_dot_C F, hk0, he1]
    linarith only [mul_nonneg (sub_pos.2 hd1).le hj, mul_pos hf hY]
  exact pview_close F hF hq1 he1.le hz6

theorem high38_reduce (hF : B17Facts x F s t) (hO : Open38 x) :
    HighMix x F t ∨ HighT x F t ∨ HighQ1 x F t := by
  have hA33 := open38_a33 F hF hO
  have hs := facts_hs hF
  have ht0 := facts_ht hF
  obtain ⟨hp', hq', hr'⟩ := coords_comb F hF
  obtain ⟨ha, hb, hc4⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have yp3 := (yf_obl F 3)
  have yp5 := (yf_obl F 5)
  -- the A33 split with cases C, D(B.u <= 0) closed, and E sorted by B.u
  have hc : ((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
      (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫))) ∨
      (t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
        (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) := by
    rcases hA33 with h | h | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hq1, he1⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact absurd (Minimality.A33CDE.caseC_close F hF hO hy hpd hqe) (facts_hnl hF)
    · by_cases hB : ⟪x 2 - x 1, x 3 - x 5⟫ ≤ 0
      · exact absurd (Minimality.A33CDE.caseDE_close F hF ht hO hy hpd hqe.le hB
          (fun _ => Or.inl hqe)) (facts_hnl hF)
      · exact Or.inl (Or.inr (Or.inr ⟨ht, hy, hpd, hqe, not_le.1 hB⟩))
    · right
      refine ⟨ht, hy, hpd, hq1, he1, ?_⟩
      by_cases hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨
          (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
      · exact hres
      · push Not at hres
        exact absurd (Minimality.A33CDE.caseDE_close F hF ht hO hy hpd (by linarith) hres.1
          (fun _ => Or.inr (fun hh => by have := hres.2 hh.1; exact absurd hh.2 this)))
          (facts_hnl hF)
  rcases hc with hA | ⟨ht, hy, hpd, hq1, he1, hres⟩
  · rcases (facts_hq hF).lt_or_eq with hq | hq
    · -- q < 1
      rcases hA with h1 | ⟨h1, hMN, hME⟩ | ⟨ht, hy, hpd, hqe, hBu⟩
      · right; left
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := highT_core F hF hq h1.le
        exact ⟨hq, h1.le, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun h => absurd h h1.ne'⟩
      · right; left
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := highT_core F hF hq h1.ge
        exact ⟨hq, h1.ge, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun _ => Or.inl ⟨hMN, hME⟩⟩
      · left
        have hpd' : Yf x 3 0 < Yf x 5 0 := by rw [yp3.1, yp5.1]; exact hpd
        have hqe' : Yf x 5 1 < Yf x 3 1 := by rw [yp3.2.1, yp5.2.1]; exact hqe
        exact mix_close F hF ht hq hpd' hqe' hy hBu
    · -- q = 1
      right; right
      have hq1 : Yf x 3 1 = 1 := hq
      have hAe : Yf x 5 1 < 1 ∧ (t ≤ 1 → (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
          (0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ Yf x 3 0 < Yf x 5 0 ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫)) := by
        rcases hA with h1 | ⟨h1, hMN, hME⟩ | ⟨ht, hy, hpd, hqe, hBu⟩
        · refine ⟨?_, fun h => absurd h (not_le.2 h1)⟩
          nlinarith [mul_pos hs hb, mul_nonneg (sub_nonneg.2 h1.le) he.le]
        · refine ⟨?_, fun _ => Or.inl ⟨h1, hMN, hME⟩⟩
          subst h1
          nlinarith [mul_pos hs hb]
        · have hpd' : Yf x 3 0 < Yf x 5 0 := by rw [yp3.1, yp5.1]; exact hpd
          have hqe' : Yf x 5 1 < Yf x 3 1 := by rw [yp3.2.1, yp5.2.1]; exact hqe
          exact ⟨by linarith, fun _ => Or.inr ⟨hy, hpd', hBu⟩⟩
      obtain ⟨hKn, hLp, hik, hz6, hd1, hNP, hdeq⟩ := q1_core F hF hq1 hAe.1
      exact ⟨hq1, hAe.1, hd1, hz6, hKn, hLp, hik, hNP, hdeq, hAe.2⟩
  · exfalso
    have hq1' : Yf x 3 1 = 1 := by rw [yp3.2.1]; exact hq1
    have he1' : Yf x 5 1 = 1 := by rw [yp5.2.1]; exact he1
    have hpd' : Yf x 3 0 < Yf x 5 0 := by rw [yp3.1, yp5.1]; exact hpd
    exact exc_false F hF ht hq1' he1' hpd' hres


/-- the `R5 >= 1` form asked for (the hypothesis is not used: the reduction needs only `B17Facts`
and `Open38`). -/
theorem high38_reduce_R5 (hF : B17Facts x F s t) (hO : Open38 x) (_h5 : 1 ≤ R5 x) :
    HighMix x F t ∨ HighT x F t ∨ HighQ1 x F t := high38_reduce F hF hO

end common

end Minimality.A37
