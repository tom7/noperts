module

public import Minimality.A41j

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
open Minimality.A41j
open Filter Topology

namespace Minimality.A42lt

variable {x : Fin 7 → ℝ³}

/-- `D4(H) = a H + b + c`. -/
noncomputable def D4H (x : Fin 7 → ℝ³) : ℝ := Yf x 4 0 * Hh x + Yf x 4 1 + Yf x 4 2

/-- the target of the `p < d` part. -/
def PltRes (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Orth235 x F ∨ (RedA x ∧ Yf x 4 0 < 1 ∧ 0 ≤ ⟪F.N 8, x 2 - x 0⟫ ∧ 1 < D4H x ∧ 0 < Fv F 3 (Hh x))

/-- (4a) `p < d => a < 1` (Astra A42 1b). -/
def PltA (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Res4 x F s t → Yf x 3 0 < Yf x 5 0 → Yf x 4 0 < 1
/-- the one open part of (4a): `p < d`, `t < 1` (view `M` tilted by `A`, rim `0625`, A42 1b). -/
def PltALt1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Res4 x F s t → Yf x 3 0 < Yf x 5 0 → t < 1 → Yf x 4 0 < 1
/-- (4b) `p < d => J >= I`. -/
def PltJ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Res4 x F s t → Yf x 3 0 < Yf x 5 0 → 0 ≤ ⟪F.N 8, x 2 - x 0⟫
/-- (4c) `p < d => D4(H) > 1`. -/
def PltD4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Res4 x F s t → Yf x 3 0 < Yf x 5 0 → 1 < D4H x
/-- the common 256 lemma (Astra A42 1c). -/
def Lem256 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Facts x F s t → Open38 x → Yf x 4 0 ≤ 1 → 1 < D4H x → Fv F 3 (Hh x) ≤ 0 → Orth235 x F


/-- `a < 1` for `t >= 1` (A42 1b first two branches). -/
theorem a_lt_one_of_t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hpd : Yf x 3 0 < Yf x 5 0) (ht : 1 ≤ t) : Yf x 4 0 < 1 := by
  rcases (h38_hq hF).lt_or_eq with hq | hq
  · exact A41j.a_lt_one F (h38_dom hF) (h38_hr hF) hq ht
  · have hs : 0 < s := h38_hs hF
    obtain ⟨c0, -, -⟩ := A38.coords_comb' F (h38_dom hF)
    rcases high38_reduce_h38 hF hO with h | h | h
    · exact absurd hq h.1.ne
    · exact absurd hq h.1.ne
    · have hd1 : 1 ≤ Yf x 5 0 := h.2.2.1
      nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hd1)]

/-- `e <= q` and, off `HighQ1`, `f <= r` (A42 (1)). -/
theorem eq_fr (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    Yf x 5 1 < Yf x 3 1 ∧ (Yf x 3 1 < 1 ∨ HighQ1 x F t) ∧ (Yf x 3 1 < 1 → Yf x 5 2 < Yf x 3 2) := by
  rcases high38_reduce_h38 hF hO with h | h | h
  · exact ⟨h.2.2.2.1, Or.inl h.1, fun _ => h.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.1, Or.inl h.1, fun _ => h.2.2.2.2.1⟩
  · exact ⟨by rw [h.1]; exact h.2.1, Or.inr h, fun hq => absurd h.1 hq.ne⟩

/-- `J >= I` from `p < d`, `e <= q`, `f <= r` (A42 1b, the J row). -/
theorem j_ge_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
    (hpd : Yf x 3 0 < Yf x 5 0) (hβ : Yf x 5 1 ≤ Yf x 3 1) (hγ : Yf x 5 2 ≤ Yf x 3 2) :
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
  nlinarith [mul_pos (sub_pos.2 hpd) (show 0 < gG x + gI x by linarith),
    mul_nonneg (sub_nonneg.2 hβ) (show 0 ≤ gX x + gI x by linarith),
    mul_nonneg (sub_nonneg.2 hγ) hjk]


theorem n4u_yf_h42 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (ht : t ≤ 1) :
    0 ≤ (Yf x 3 2 - Yf x 5 2) + omega4 x * (Yf x 5 1 - Yf x 3 1) - (Yf x 5 0 - Yf x 3 0) := by
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, h38_hx3 hF]; module
  have h4 : 0 ≤ ⟪F.N 4, x 3 - x 5⟫ := by
    have hs := h38_hs hF
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, A33Sec3.nv' F 4 4 0,
      A33Sec3.nv' F 4 5 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
    nlinarith [F.neg 4 5 (by decide)]
  rw [Edge35.n4_expr F] at h4
  have := F.neg 4 1 (by decide)
  obtain ⟨a3, a4, a5⟩ := (yf_obl F 3)
  obtain ⟨c3, c4, c5⟩ := (yf_obl F 5)
  rw [a3, a4, a5, c3, c4, c5]
  by_contra hc; push Not at hc
  nlinarith [mul_pos (neg_pos.2 this) (neg_pos.2 hc)]

/-- `f < r` on `p < d` (A42 (1)). -/
theorem f_lt_r_a42 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hpd : Yf x 3 0 < Yf x 5 0) : Yf x 5 2 < Yf x 3 2 := by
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

theorem pltJ_proof (F : S0xFac 9 s0x_S24 x) {s t : ℝ} : PltJ x F s t := by
  intro h hpd
  have hF := h.1
  have hO := h.2.1
  exact j_ge_core F hF hpd (eq_fr F hF hO).1.le (f_lt_r_a42 F hF hO hpd).le


/-- `n8(x2 - x5) >= 0` from `n8(E) >= 0`. -/
theorem n8y_nonneg_h (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : 0 ≤ ⟪F.N 8, x 2 - x 5⟫ := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hfpos := yf52_pos' F
  have hws : 0 < ⟪F.N 3, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0 := ⟨hF.ws3, hF.ws⟩
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws.1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hnn : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 hN2ne
  have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (F.N 8) (x 2 - x 5) hEne hWne hN2ne hEW hEN2 hWN2
  have e1 : x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) := by abel
  have hyN2 : ⟪x 2 - x 5, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have hlt := b2_lt_EE F hO
  have hcm := real_inner_comm (x 2 - x 0) (x 5 - x 0)
  have hyE : 0 < ⟪x 2 - x 5, x 2 - x 0⟫ := by
    rw [e1, inner_sub_left]; linarith
  have hNW : ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * ⟪Wn x, Wn x⟫ := NW_eq F hO1
  have hyW : ⟪x 2 - x 5, Wn x⟫ = -(Yf x 5 2 * ⟪Wn x, Wn x⟫) := by
    rw [e1, inner_sub_left, hEW, hNW]; ring
  have t1 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ * ⟪x 2 - x 5, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ :=
    div_nonneg (mul_nonneg hJ hyE.le) hEE.le
  have t2 : 0 ≤ ⟪F.N 8, Wn x⟫ * ⟪x 2 - x 5, Wn x⟫ / ⟪Wn x, Wn x⟫ := by
    apply div_nonneg _ hWW.le
    rw [hyW]
    nlinarith [hws.2, mul_pos hfpos hWW]
  rw [hyN2] at key
  simp only [mul_zero, zero_div, add_zero] at key
  rw [key]
  linarith

/-- (4c) `D4(H) > 1` from `J >= I` (no `p < d` needed). -/
theorem d4_gt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : 1 < D4H x := by
  have hy := n8y_nonneg_h F hF hO hJ
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have he1 : Yf x 5 1 < 1 := lt_of_lt_of_le (eq_fr F hF hO).1 (h38_hq hF)
  have hT := Minimality.O38Pencil.tie8 F
  have hC : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; have := F.neg 8 1 (by decide); linarith
  have h46 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have a4 := hxY F 4
  have a5 := hxY F 5
  have e4 : ⟪F.N 8, x 4 - x 1⟫ = Yf x 4 0 * ⟪F.N 8, x 0 - x 1⟫ + Yf x 4 1 * ⟪F.N 8, x 2 - x 1⟫ +
      Yf x 4 2 * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [a4]; simp only [inner_add_right, real_inner_smul_right]
  have e5 : ⟪F.N 8, x 5 - x 1⟫ = Yf x 5 0 * ⟪F.N 8, x 0 - x 1⟫ + Yf x 5 1 * ⟪F.N 8, x 2 - x 1⟫ +
      Yf x 5 2 * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [a5]; simp only [inner_add_right, real_inner_smul_right]
  have s46 : ⟪F.N 8, x 4 - x 6⟫ = ⟪F.N 8, x 4 - x 1⟫ - ⟪F.N 8, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have sy : ⟪F.N 8, x 2 - x 5⟫ = ⟪F.N 8, x 2 - x 1⟫ - ⟪F.N 8, x 5 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have sT : ⟪F.N 8, x 2 - x 6⟫ = ⟪F.N 8, x 2 - x 1⟫ - ⟪F.N 8, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hK : (Yf x 4 0 * (1 - Yf x 5 1 - Yf x 5 2) + Yf x 5 0 * Yf x 4 1 + Yf x 5 0 * Yf x 4 2 - Yf x 5 0) *
      ⟪F.N 8, x 6 - x 1⟫ = Yf x 4 0 * ⟪F.N 8, x 2 - x 5⟫ +
      (Yf x 4 1 * Yf x 5 0 + Yf x 4 0 * (1 - Yf x 5 1)) * (-⟪F.N 8, x 2 - x 6⟫) := by
    rw [sy, sT]
    rw [s46, e4] at h46
    linear_combination (Yf x 5 0) * h46 + (Yf x 4 0) * e5
  have hcoef : 0 < Yf x 4 1 * Yf x 5 0 + Yf x 4 0 * (1 - Yf x 5 1) := by
    have := mul_pos hb hd; have := mul_pos ha (sub_pos.2 he1); linarith
  have hKpos : 0 < Yf x 4 0 * (1 - Yf x 5 1 - Yf x 5 2) + Yf x 5 0 * Yf x 4 1 + Yf x 5 0 * Yf x 4 2 - Yf x 5 0 := by
    have h1 : 0 < (Yf x 4 0 * (1 - Yf x 5 1 - Yf x 5 2) + Yf x 5 0 * Yf x 4 1 + Yf x 5 0 * Yf x 4 2 - Yf x 5 0) *
      ⟪F.N 8, x 6 - x 1⟫ := by
      rw [hK]; nlinarith [mul_nonneg ha.le hy, mul_pos hcoef (neg_pos.2 hT)]
    exact pos_of_mul_pos_left h1 hC.le
  have hdm : Yf x 5 0 * Hh x = 1 - Yf x 5 1 - Yf x 5 2 := by unfold Hh; field_simp
  have hid : Yf x 5 0 * (D4H x - 1) = Yf x 4 0 * (1 - Yf x 5 1 - Yf x 5 2) + Yf x 5 0 * Yf x 4 1 +
      Yf x 5 0 * Yf x 4 2 - Yf x 5 0 := by
    unfold D4H; linear_combination (Yf x 4 0) * hdm
  have : 0 < Yf x 5 0 * (D4H x - 1) := by rw [hid]; exact hKpos
  have := pos_of_mul_pos_right this hd.le
  linarith

private theorem pltA_proof (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PltALt1 x F s t) : PltA x F s t := by
  intro hr hpd
  rcases lt_or_ge t 1 with ht | ht
  · exact h hr hpd ht
  · exact a_lt_one_of_t F hr.1 hr.2.1 hpd ht

theorem pltD4_proof (F : S0xFac 9 s0x_S24 x) {s t : ℝ} : PltD4 x F s t := by
  intro h hpd
  exact d4_gt_one F h.1 h.2.1 (pltJ_proof F h hpd)

theorem redAC2D4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t) :
    RedA x ∨ RedC2 x F ∨ RedD4 x F t := by
  obtain ⟨-, -, -, -, h | h | h⟩ := h
  · exact h.2
  · rcases h.2 with h | h
    exacts [Or.inl h, Or.inr (Or.inr h)]
  · rcases h.2 with h | h
    exacts [Or.inl h, Or.inr (Or.inr h)]

theorem h38Res4_plt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hA : PltA x F s t) (hJ : PltJ x F s t)
    (hD : PltD4 x F s t) (hL : Lem256 x F s t) (h : H38Res4 x F s t) (hpd : Yf x 3 0 < Yf x 5 0) :
    PltRes x F := by
  have ha := hA h hpd
  have hj := hJ h hpd
  have hd4 := hD h hpd
  have hF := h.1
  have hO := h.2.1
  rcases redAC2D4 F h with h1 | h1 | h1
  · rcases le_or_gt (Fv F 3 (Hh x)) 0 with h3 | h3
    · exact Or.inl (hL hF hO ha.le hd4 h3)
    · exact Or.inr ⟨h1, ha, hj, hd4, h3⟩
  · exact absurd h1.2.2 (not_lt.2 hpd.le)
  · exact Or.inl (hL hF hO ha.le hd4 h1.1.2.1.le)

/-- **the `p < d` part of `H38Res4`**, modulo the two open items `PltALt1` and `Lem256`. -/
theorem h38Res4_plt' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hA : PltALt1 x F s t) (hL : Lem256 x F s t)
    (h : H38Res4 x F s t) (hpd : Yf x 3 0 < Yf x 5 0) : PltRes x F :=
  h38Res4_plt F (pltA_proof F hA) (pltJ_proof F) (pltD4_proof F) hL h hpd

end Minimality.A42lt
