module

public import Minimality.A34
public import Minimality.A35
public import Minimality.A31Red
public import Minimality.A33Rows
public import Minimality.B2Pos
public import Minimality.NSCrown2

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.TailK2Close Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.B17Bridge Minimality.ResS37 Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1
open Minimality.A35 Minimality.A35T Minimality.A35M Minimality.A31Red Minimality.A33Rows
open Minimality.NSCrown Minimality.NSCrown2 Minimality.B2Pos Minimality.A34

namespace Minimality.Crown38

variable {x : Fin 7 → ℝ³}

/-- the facts the `d <= 1` / `s = 1` closers of `A35`, `A31Red`, `ResS37` use, in the weakest form:
all of them hold on the crown (`RN7`, `r > 1`, `b2 > 0`) except possibly `s35`. -/
structure CrownFacts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  dom : CoreRestDomain x F s t
  hr : 1 < Yf x 3 2
  hq : Yf x 3 1 ≤ 1
  h2 : 0 < ⟪F.N 2, x 6 - x 3⟫
  b2p : 0 < ⟪x 5 - x 0, x 2 - x 0⟫
  h7 : 0 < ⟪F.N 7, x 5 - x 0⟫
  s35 : Wire60.Surv35 x
  ws3 : 0 < ⟪F.N 3, Wn x⟫
  ws : ⟪F.N 8, Wn x⟫ ≤ 0
  mW : ⟪x 4 - x 0, Wn x⟫ ≤ 0
  e52 : ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫

variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem cf_dom (h : CrownFacts x F s t) : CoreRestDomain x F s t := h.dom
theorem cf_hx3 (h : CrownFacts x F s t) : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := h.dom.2.2.2.2.2.2.1
theorem cf_hs (h : CrownFacts x F s t) : 0 < s := h.dom.2.2.2.2.1
theorem cf_ht (h : CrownFacts x F s t) : 0 < t := h.dom.2.2.2.2.2.1
theorem cf_hnl (h : CrownFacts x F s t) : ¬ Gen.LexAny F := h.dom.2.1.1.2.2.2.1
theorem cf_h7 (h : CrownFacts x F s t) : 0 < ⟪F.N 7, x 5 - x 0⟫ := h.h7
theorem cf_hb2 (h : CrownFacts x F s t) : 0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by
  rw [real_inner_comm]; exact h.b2p
theorem cf_b2p (h : CrownFacts x F s t) : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := h.b2p
theorem cf_hq (h : CrownFacts x F s t) : Yf x 3 1 ≤ 1 := h.hq
theorem cf_hr (h : CrownFacts x F s t) : 1 < Yf x 3 2 := h.hr
theorem cf_ws (h : CrownFacts x F s t) : ⟪F.N 8, Wn x⟫ ≤ 0 := h.ws
theorem cf_h2 (h : CrownFacts x F s t) : 0 < ⟪F.N 2, x 6 - x 3⟫ := h.h2
theorem cf_s35 (h : CrownFacts x F s t) : Wire60.Surv35 x := h.s35
theorem cf_ws3 (h : CrownFacts x F s t) : 0 < ⟪F.N 3, Wn x⟫ := h.ws3
theorem cf_mW (h : CrownFacts x F s t) : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := h.mW
theorem cf_e52 (h : CrownFacts x F s t) : ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := h.e52

/-! ## the copies (generated from `A35`, `A31Red`, `A33Rows`, `ResS37`, `B17Bridge`, `B17Facts -> CrownFacts`) -/

theorem b1_nonneg_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) :
    0 ≤ ⟪x 1 - x 0, x 5 - x 0⟫ := by
  have hO : OB1 x := (cf_dom hF).1
  have e : x 1 - x 0 = -(x 0 - x 1) := by abel
  have h5 : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  have he : 0 < Yf x 5 1 := by
    rw [(TailK1aClose.yf_obl F 5).2.1]; exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 5) (by decide)
  have hf : 0 < Yf x 5 2 := G11bN3Close.n3c_f5_pos F
  have hg : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  rw [e, h5]
  simp only [inner_neg_left, inner_add_right, real_inner_smul_right]
  nlinarith [mul_nonneg (sub_nonneg.2 hd) hg, mul_nonneg he.le (neg_nonneg.2 hO.1),
    mul_nonneg hf.le (neg_nonneg.2 hO.2.1)]

/-- `b1 <= b6` -/
theorem b16_of_b17_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) :
    ⟪x 1 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫ := by
  have hCR := cf_dom hF
  have hw := w_pos hCR
  obtain ⟨-, h5⟩ := mirror_rows hCR (cf_hq hF)
  have hb1 := b1_nonneg_c hF hd
  have q1 : ⟪x 1 - x 0, x 5 - x 0⟫ = -⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
  have q6 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel,
      inner_sub_left (x 6 - x 1) (x 0 - x 1) (x 5 - x 0)]
  simp only [inner_add_right, real_inner_smul_right] at h5
  rw [real_inner_comm (x 0 - x 1) (x 5 - x 0), real_inner_comm (x 6 - x 1) (x 5 - x 0)] at h5
  rw [q1] at hb1
  rw [q1, q6]
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hw (show 0 < -(⟪x 6 - x 1, x 5 - x 0⟫) by linarith)]

/-- `n8 . N >= 0` and the Wsign survivor `n8 . W <= 0` give `n8 . E >= 0`. -/
theorem n8E_nonneg_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t)
    (h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫) : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  have hws := cf_ws hF
  have hb2 := cf_b2p hF
  have hO : OB1 x := (cf_dom hF).1
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hg : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hne : F.f 8 (x 1) ≠ 0 := (F.neg 8 1 (by decide)).ne
  have hk := yf52_pos' F
  have hA0 : 0 < A025 x := by unfold A025; exact hA
  have hB0 : 0 < B025 x := by unfold B025; exact hB
  have hAB : 0 < A025 x + B025 x := by linarith
  have hinner : ⟪F.N 8, Wn x⟫ = (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (Yf x 5 2 * (-F.f 8 (x 1)) *
      ((A025 x * o5_of x + delta012 x) * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (B025 x * o5_of x - delta012 x) * ((F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (A025 x + B025 x))) := by
    rw [Wn, real_inner_smul_right, inner_neg_right, inner_N_V025 F 8, F.zero 8 6 (by decide)]
    have : F.f 8 (x 1) ≠ 0 := (F.neg 8 1 (by decide)).ne
    field_simp
    ring
  have hS : (A025 x * o5_of x + delta012 x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (B025 x * o5_of x - delta012 x) * (F.f 8 (x 2) - F.f 8 (x 1)) + (A025 x + B025 x) * (-F.f 8 (x 1)) ≤ 0 := by
    rw [hinner] at hws
    have hc : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (Yf x 5 2 * (-F.f 8 (x 1))) :=
      mul_pos (inv_pos.2 (mul_pos hk hAB)) (mul_pos hk hg)
    by_contra hn
    push Not at hn
    have hn' : 0 < ((A025 x * o5_of x + delta012 x) * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (B025 x * o5_of x - delta012 x) * ((F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (A025 x + B025 x)) := by
      have e : ((A025 x * o5_of x + delta012 x) * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (B025 x * o5_of x - delta012 x) * ((F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1))) +
        (A025 x + B025 x)) = ((A025 x * o5_of x + delta012 x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (B025 x * o5_of x - delta012 x) * (F.f 8 (x 2) - F.f 8 (x 1)) + (A025 x + B025 x) * (-F.f 8 (x 1))) /
        (-F.f 8 (x 1)) := by
        field_simp
        ring
      rw [e]; exact div_pos hn hg
    nlinarith [mul_pos hc hn']
  have e5 := b17_frep F 8 5
  rw [F.zero 8 6 (by decide)] at e5
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  rw [← y0, ← y1, ← y2] at e5
  have hn : ⟪F.N 8, x 5 - x 0⟫ = Yf x 5 0 * (F.f 8 (x 0) - F.f 8 (x 1)) + Yf x 5 1 * (F.f 8 (x 2) - F.f 8 (x 1)) +
      Yf x 5 2 * (-F.f 8 (x 1)) - (F.f 8 (x 0) - F.f 8 (x 1)) := by
    rw [F.inner_sub]; linear_combination e5
  have key := n8N_alg (A025 x) (B025 x) (delta012 x) (o5_of x) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) ⟪x 5 - x 0, x 2 - x 0⟫
    (F.f 8 (x 0) - F.f 8 (x 1)) (F.f 8 (x 2) - F.f 8 (x 1)) (-F.f 8 (x 1)) ⟪F.N 8, x 5 - x 0⟫ hn
    (yf52_mul_o5 F) (b2_frame F)
  have hn8E : ⟪F.N 8, x 2 - x 0⟫ = (F.f 8 (x 2) - F.f 8 (x 1)) - (F.f 8 (x 0) - F.f 8 (x 1)) := by
    rw [F.inner_sub]; ring
  rw [hn8E]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hb2 (neg_pos.2 hneg), mul_nonneg hAB.le h8, mul_nonneg hk.le (neg_nonneg.2 hS)]

theorem h0_reduce_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs : s ≤ 1)
    (h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫) (hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0) (hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0) :
    P9 x := by
  have hx3 := cf_hx3 hF
  have ht := cf_ht hF
  have hk := k_neg F hDM hDN
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hx3, sub_smul, one_smul]; abel
  have hDv : 0 < ⟪x 4 - x 6, x 3 - x 6⟫ := by
    have : x 3 - x 6 = (x 3 - x 4) + (x 4 - x 6) := by abel
    have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
    rw [this, inner_add_right, e34, inner_add_right, real_inner_smul_right, real_inner_smul_right, hDM, hDN]
    linarith
  have hMv0 : 0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rcases cf_s35 hF with h | h
    · exact h
    · exfalso
      have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
      rw [e, inner_sub_left] at hDv
      linarith
  refine ⟨hDM, hDN, ?_⟩
  rcases hMv0.lt_or_eq with h | h
  · exfalso
    have hO := (cf_dom hF).1
    obtain ⟨hc, hmc⟩ := c_m_of_n8E F (cf_hr hF) (Minimality.B17.m_r_gt F (cf_h2 hF)) (n8E_nonneg_c hF h8)
    exact cf_hnl hF (dview_lexAny F hx3 ht hs hDM hDN h hk hc hmc)
  · exact h.symm

/-- (2) the `s = 1` piece `P9h` of `resS1_reduce` is exactly `P9`. -/
theorem p9h_reduce_c {F : S0xFac 9 s0x_S24 x} {t : ℝ} (hF : CrownFacts x F 1 t) (hP : P9h x) : P9 x := by
  obtain ⟨h46, hh, -⟩ := hP
  have hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by
    have : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [this, inner_sub_left]; linarith
  have h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ :=
    ((n8_F5_sign F (cf_hx3 hF) (cf_ht hF)).2.2 rfl).ge
  exact h0_reduce_c hF le_rfl h8 hh hDN

theorem p9_x34_c (hF : CrownFacts x F s t) :
    x 3 - x 4 = t • ((x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0)) := by
  have ht := (cf_ht hF).ne'
  have h := cf_hx3 hF
  have e : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  have k : t • (((1 - s) / t) • (x 4 - x 0)) = (1 - s) • (x 4 - x 0) := by
    rw [smul_smul, mul_div_cancel₀ _ ht]
  rw [e, h, smul_sub t (x 5 - x 0), k]; module

theorem p9_v_c (hF : CrownFacts x F s t) :
    x 3 - x 6 = (x 4 - x 6) + (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
  have h := cf_hx3 hF
  have e : x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
  rw [e, h]; module

theorem p9_MN_c (hF : CrownFacts x F s t) (h9 : P9 x) :
    ⟪x 4 - x 0, x 5 - x 0⟫ = (1 - s) / t * ⟪x 4 - x 0, x 4 - x 0⟫ := by
  have ht := (cf_ht hF).ne'
  obtain ⟨hDM, -, hMv⟩ := h9
  rw [p9_v_c hF, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (x 4 - x 6) (x 4 - x 0), hDM] at hMv
  field_simp
  linarith

theorem p9_R_orth_c (hF : CrownFacts x F s t) (h9 : P9 x) :
    ⟪x 4 - x 0, (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0)⟫ = 0 ∧
    ⟪x 4 - x 6, (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0)⟫ = 0 := by
  obtain ⟨hDM, hDN, -⟩ := id h9
  constructor
  · rw [inner_sub_right, real_inner_smul_right, ← p9_MN_c hF h9]; ring
  · rw [inner_sub_right, real_inner_smul_right, hDN, hDM]; ring

theorem p9_ne_c (hF : CrownFacts x F s t) :
    x 4 - x 6 ≠ 0 ∧ x 4 - x 0 ≠ 0 ∧ (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0) ≠ 0 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have ht := (cf_ht hF).ne'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (hinj (sub_eq_zero.1 h)) (by decide)
  · exact absurd (hinj (sub_eq_zero.1 h)) (by decide)
  · have h34 := p9_x34_c hF
    rw [h, smul_zero] at h34
    exact absurd (hinj (sub_eq_zero.1 h34)) (by decide)

/-- **(18)**: the orthogonal frame `D, M, R` are positive/negative multiples of the physical normals of
facets 3, 8, 4, as exact identities. -/
theorem p9_18_c (hF : CrownFacts x F s t) (h9 : P9 x) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ T : ℝ³,
      ⟪x 4 - x 6, T⟫ = α * ⟪F.N 3, T⟫ ∧ ⟪x 4 - x 0, T⟫ = β * ⟪F.N 8, T⟫ ∧
      ⟪(x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0), T⟫ = -γ * ⟪F.N 4, T⟫ := by
  obtain ⟨hDne, hMne, hRne⟩ := p9_ne_c hF
  obtain ⟨hMR, hDR⟩ := p9_R_orth_c hF h9
  have hDM := h9.1
  set D := x 4 - x 6 with hD
  set M := x 4 - x 0 with hM
  set R := (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0) with hR
  have ht := (cf_ht hF).ne'
  have h34 : x 3 - x 4 = t • R := p9_x34_c hF
  -- facet inner products
  have i3M : ⟪F.N 3, M⟫ = 0 := by
    rw [hM, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have i3R : ⟪F.N 3, R⟫ = 0 := by
    have : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; ring
    rw [h34, real_inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht
    · exact h
  have i8D : ⟪F.N 8, D⟫ = 0 := by
    rw [hD, F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have i8R : ⟪F.N 8, R⟫ = 0 := by
    have : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
    rw [h34, real_inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht
    · exact h
  have i4D : ⟪F.N 4, D⟫ = 0 := by
    rw [hD, F.inner_sub, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have i4M : ⟪F.N 4, M⟫ = 0 := by
    rw [hM, F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hMR' : ⟪M, R⟫ = 0 := hMR
  have hDR' : ⟪D, R⟫ = 0 := hDR
  have hMD : ⟪M, D⟫ = 0 := by rw [real_inner_comm]; exact hDM
  have hRD : ⟪R, D⟫ = 0 := by rw [real_inner_comm]; exact hDR'
  have hRM : ⟪R, M⟫ = 0 := by rw [real_inner_comm]; exact hMR'
  have n3M : ⟪M, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact i3M
  have n3R : ⟪R, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact i3R
  have n8D : ⟪D, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact i8D
  have n8R : ⟪R, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact i8R
  have n4D : ⟪D, F.N 4⟫ = 0 := by rw [real_inner_comm]; exact i4D
  have n4M : ⟪M, F.N 4⟫ = 0 := by rw [real_inner_comm]; exact i4M
  have p3 : F.N 3 = (⟪D, F.N 3⟫ / ⟪D, D⟫) • D := p9_orth3 hMne hRne hDne hMR' hMD hRD n3M n3R
  have p8 : F.N 8 = (⟪M, F.N 8⟫ / ⟪M, M⟫) • M := p9_orth3 hDne hRne hMne hDR' hDM hRM n8D n8R
  have p4 : F.N 4 = (⟪R, F.N 4⟫ / ⟪R, R⟫) • R := p9_orth3 hDne hMne hRne hDM hDR' hMR' n4D n4M
  have DD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 hDne
  have MM : 0 < ⟪M, M⟫ := real_inner_self_pos.2 hMne
  have RR : 0 < ⟪R, R⟫ := real_inner_self_pos.2 hRne
  have s3 : 0 < ⟪D, F.N 3⟫ := by
    rw [real_inner_comm, hD, F.inner_sub, F.zero 3 4 (by decide)]
    have := F.neg 3 6 (by decide); linarith
  have s8 : 0 < ⟪M, F.N 8⟫ := by
    rw [real_inner_comm, hM, F.inner_sub, F.zero 8 4 (by decide)]
    have := F.neg 8 0 (by decide); linarith
  have s4 : ⟪R, F.N 4⟫ < 0 := by
    rw [real_inner_comm, hR, inner_sub_right, real_inner_smul_right, i4M]
    have := f5_n4 F
    linarith
  have key : ∀ (Z R' : ℝ³) (c : ℝ), Z = c • R' → c ≠ 0 → ∀ T : ℝ³, ⟪R', T⟫ = c⁻¹ * ⟪Z, T⟫ := by
    intro Z R' c h hc T
    rw [h, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have c3 : 0 < ⟪D, F.N 3⟫ / ⟪D, D⟫ := div_pos s3 DD
  have c8 : 0 < ⟪M, F.N 8⟫ / ⟪M, M⟫ := div_pos s8 MM
  have c4 : ⟪R, F.N 4⟫ / ⟪R, R⟫ < 0 := div_neg_of_neg_of_pos s4 RR
  refine ⟨(⟪D, F.N 3⟫ / ⟪D, D⟫)⁻¹, (⟪M, F.N 8⟫ / ⟪M, M⟫)⁻¹, -(⟪R, F.N 4⟫ / ⟪R, R⟫)⁻¹,
    inv_pos.2 c3, inv_pos.2 c8, ?_, fun T => ⟨key _ _ _ p3 c3.ne' T, key _ _ _ p8 c8.ne' T, ?_⟩⟩
  · exact neg_pos.2 (inv_lt_zero.2 c4)
  · rw [key _ _ _ p4 c4.ne T]; ring

/-- **(3a) the `s = 1` part of P9 is impossible** (mirror cap contradicts the sign of `n4`). -/
theorem p9_s1_false_c (hF : CrownFacts x F s t) (h9 : P9 x) (hs : s = 1) :
    False := by
  obtain ⟨α, β, γ, hα, hβ, hγ, H⟩ := p9_18_c hF h9
  have hw := w_pos (cf_dom hF)
  have hcap := (mirror_rows (cf_dom hF) (cf_hq hF)).2
  have T := (H ((x 0 - x 1) + omega3 x • (x 6 - x 1))).2.2
  rw [hs, sub_self, zero_div, zero_smul, sub_zero] at T
  have e : ⟪F.N 4, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = (1 + omega3 x) * (-F.f 4 (x 1)) := by
    rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 4 0 (by decide),
      F.zero 4 6 (by decide)]
    ring
  have hf := F.neg 4 1 (by decide)
  rw [e] at T
  have : 0 < (1 + omega3 x) * (-F.f 4 (x 1)) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem p8_false_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (h : P8 x) : False := by
  obtain ⟨-, -, h6, h5⟩ := h
  have := (eq_add (cf_dom hF) (cf_hr hF) (cf_hb2 hF) h6).1
  linarith

theorem p11_false_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (h : P11 x) : False := by
  obtain ⟨-, h6, h5, -⟩ := h
  have := (eq_add (cf_dom hF) (cf_hr hF) (cf_hb2 hF) h6).1
  linarith

theorem cm_facts_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs : s ≤ 1) :
    1 < Yf x 4 2 ∧ Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1) := by
  have h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ := by
    obtain ⟨-, h2, h3⟩ := n8_F5_sign F (cf_hx3 hF) (cf_ht hF)
    rcases hs.lt_or_eq with h | h
    · exact (h2 h).le
    · exact (h3 h).ge
  exact c_m_of_n8E F (cf_hr hF) (m_r_gt F (cf_h2 hF)) (n8E_nonneg_c hF h8)

/-- depth at `D` relation: b4 > 0 when `b4 = b6` (n = 0), `d <= 1` -/
theorem b4_pos_of_n0_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hn : ⟪x 5 - x 0, x 4 - x 6⟫ = 0) : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have hb1 := b1_nonneg_c hF hd
  have hb16 := b16_of_b17_c hF hd
  have hb2 := cf_hb2 hF
  have hxy : x 4 - x 1 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := hxY F 4
  have hb : 0 < Yf x 4 1 := by
    rw [(yf_obl F 4).2.1]; exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have e46 : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫ := by
    have : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hn
    rw [inner_sub_left] at this
    simp only [inner_sub_left] at *
    linarith
  -- z-coordinates at N
  set N := x 5 - x 0 with hN
  have c4 : ⟪x 4 - x 0, N⟫ = Yf x 4 0 * ⟪x 0 - x 1, N⟫ + Yf x 4 1 * ⟪x 2 - x 1, N⟫ + Yf x 4 2 * ⟪x 6 - x 1, N⟫
      - ⟪x 0 - x 1, N⟫ := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxy]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  have c1 : ⟪x 1 - x 0, N⟫ = -⟪x 0 - x 1, N⟫ := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
  have c6 : ⟪x 6 - x 0, N⟫ = ⟪x 6 - x 1, N⟫ - ⟪x 0 - x 1, N⟫ := by
    rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  have c2 : ⟪x 2 - x 0, N⟫ = ⟪x 2 - x 1, N⟫ - ⟪x 0 - x 1, N⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  have hb2' : 0 < ⟪x 2 - x 0, N⟫ := hb2
  by_contra hle
  push Not at hle
  -- zA = <A,N> <= 0, zC >= 0
  have zA : ⟪x 0 - x 1, N⟫ ≤ 0 := by linarith
  have zC : 0 ≤ ⟪x 6 - x 1, N⟫ := by linarith
  have h6 : ⟪x 6 - x 0, N⟫ ≤ 0 := by linarith
  have hzA : ⟪x 0 - x 1, N⟫ = 0 := by linarith
  have hzC : ⟪x 6 - x 1, N⟫ = 0 := by linarith
  have : 0 < ⟪x 4 - x 0, N⟫ := by
    rw [c4, hzA, hzC]
    have : 0 < ⟪x 2 - x 1, N⟫ := by linarith
    nlinarith
  linarith

theorem RD_pos_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs : s ≤ 1) :
    0 < ⟪x 3 - x 2, x 4 - x 6⟫ := by
  have hCR := cf_dom hF
  have hr := cf_hr hF
  obtain ⟨hq0, hq0', hp, hH⟩ := A33Rows.crown_pack hCR hr
  have hO : OB1 x := hCR.1
  have hx := hxY F 3
  have eR : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hx]; module
  have eD : x 4 - x 6 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + (Yf x 4 2 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, hxY F 4]; module
  have hC := A33Rows.z6_pos hCR hr
  have hq : Yf x 3 1 ≤ 1 := cf_hq hF
  obtain ⟨hc, -⟩ := cm_facts_c hF hs
  have ha : 0 < Yf x 4 0 := by
    rw [(yf_obl F 4).1]; exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 4) (by decide)
  have hb : Yf x 4 1 < omega3 x * Yf x 4 0 := by linarith [w7_x4 F]
  rw [eR] at hH hC ⊢
  rw [eD]
  exact RD_alg _ _ _ _ _ _ _ _ _ _ hq hp hr ha hO.1 hO.2.2 hH hC hb hc

/-- **A35 (3a)** the D view: `s < 1`, `F34 >= 0`, `h <= 0` -/
theorem dview_main_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs : s ≤ 1) (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) :
    s < 1 ∧ 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫ ∧ ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0 := by
  obtain ⟨hc, hmc⟩ := cm_facts_c hF hs
  have hx3 := cf_hx3 hF
  have ht := cf_ht hF
  have hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0 := by
    have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 4 - x 0) (x 5 - x 0), real_inner_comm (x 6 - x 0) (x 5 - x 0)]
    linarith
  have hF34 : ⟪x 3 - x 4, x 4 - x 6⟫ = (s - 1) * ⟪x 4 - x 0, x 4 - x 6⟫ + t * ⟪x 5 - x 0, x 4 - x 6⟫ := by
    rw [e34v hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hRD := RD_pos_c hF hs
  have key : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫ ∧ s ≠ 1 := by
    by_contra hcon
    have hcase : ⟪x 3 - x 4, x 4 - x 6⟫ < 0 ∨ s = 1 := by
      by_cases h1 : s = 1
      · exact Or.inr h1
      · left; by_contra h2; exact hcon ⟨not_lt.1 h2, h1⟩
    apply cf_hnl hF
    refine dclose F hc hmc ?_ ?_ ?_ ?_
    · -- 3 < 4
      rcases hcase with h | h1
      · exact ll_of_lt (by rw [ipv] at h; linarith [h])
      · by_cases hF0 : ⟪x 3 - x 4, x 4 - x 6⟫ < 0
        · exact ll_of_lt (by rw [ipv] at hF0; linarith)
        · have hF0' : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫ := not_lt.1 hF0
          have hn0 : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by
            subst h1
            nlinarith [mul_nonneg ht.le (neg_nonneg.2 hn)]
          have hb4 := b4_pos_of_n0_c hF hd hn0
          refine ll_of_eq_lt ?_ ?_
          · have : ⟪x 3 - x 4, x 4 - x 6⟫ = 0 := by subst h1; rw [hF34, hn0]; ring
            rw [ipv] at this; linarith
          · have e : ⟪x 3 - x 4, -(x 4 - x 0)⟫ = -(t * ⟪x 4 - x 0, x 5 - x 0⟫) := by
              subst h1
              rw [e34v hx3, inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
              rw [real_inner_comm (x 4 - x 0) (x 5 - x 0)]; ring
            rw [ipv] at e
            nlinarith [mul_pos ht hb4]
    · -- 2 < 3
      exact ll_of_lt (by rw [ipv] at hRD; linarith)
    · -- 5 < 0
      rcases hn.lt_or_eq with h | h
      · exact ll_of_lt (by rw [ipv] at h; linarith)
      · have hb4 := b4_pos_of_n0_c hF hd h
        refine ll_of_eq_lt (by rw [ipv] at h; linarith) ?_
        have e : ⟪x 5 - x 0, -(x 4 - x 0)⟫ = -⟪x 4 - x 0, x 5 - x 0⟫ := by
          rw [inner_neg_right, real_inner_comm]
        rw [ipv] at e; linarith
    · -- 4 vs 0
      rcases lt_trichotomy ⟪x 4 - x 0, x 4 - x 6⟫ 0 with h | h | h
      · exact Or.inl (ll_of_lt (by rw [ipv] at h; linarith))
      · refine Or.inl (ll_of_eq_lt (by rw [ipv] at h; linarith) ?_)
        have e : ⟪x 4 - x 0, -(x 4 - x 0)⟫ = -⟪x 4 - x 0, x 4 - x 0⟫ := inner_neg_right _ _
        rw [ipv] at e; linarith
      · exact Or.inr (ll_of_lt (by rw [ipv] at h; linarith))
  have hs1 : s < 1 := lt_of_le_of_ne hs key.2
  refine ⟨hs1, key.1, ?_⟩
  by_contra hh
  push Not at hh
  nlinarith [mul_pos (sub_pos.2 hs1) hh, mul_nonneg ht.le (neg_nonneg.2 hn), key.1]

/-- **A35 (12)**: from `Surv35`: `b4 > 0` and `t < 1` -/
theorem b4_t1_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs1 : s < 1)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫) :
    0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ t < 1 := by
  have hx3 := cf_hx3 hF
  have ht := cf_ht hF
  have hs0 := cf_hs hF
  have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hS := cf_s35 hF
  have hv : x 3 - x 6 = (x 3 - x 4) + (x 4 - x 6) := by abel
  have hMv : 0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rcases hS with h | h
    · exact h
    · exfalso
      have e : ⟪x 4 - x 0, x 3 - x 6⟫ - ⟪x 6 - x 0, x 3 - x 6⟫ = ⟪x 4 - x 6, x 3 - x 6⟫ := by
        rw [← inner_sub_left]; congr 1; abel
      have e2 : ⟪x 4 - x 6, x 3 - x 6⟫ = ⟪x 4 - x 6, x 3 - x 4⟫ + ⟪x 4 - x 6, x 4 - x 6⟫ := by
        rw [hv, inner_add_right]
      rw [real_inner_comm (x 3 - x 4) (x 4 - x 6)] at e2
      linarith
  have e3 : ⟪x 4 - x 0, x 3 - x 6⟫ = (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ +
      ⟪x 4 - x 0, x 4 - x 6⟫ := by
    rw [hv, inner_add_right, e34v hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 hs1) hMM, mul_nonneg ht.le (neg_nonneg.2 h)]
  refine ⟨hb4, ?_⟩
  have h3 := b3_eq hx3
  have h55 := inner_F5_pos F
  by_contra h
  push Not at h
  nlinarith [mul_pos hs0 hb4, mul_le_mul_of_nonneg_right h h55.le]

theorem final_closer_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs1 : s ≤ 1)
    (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hA : ⟪x 0 - x 1, Tstar x⟫ < 0) (hB : ⟪x 2 - x 1, Tstar x⟫ < 0) (hC : 0 < ⟪x 6 - x 1, Tstar x⟫)
    (hN0 : ⟪F.N 0, Tstar x⟫ < 0) : Gen.LexAny F := by
  obtain ⟨hc, hmc⟩ := cm_facts_c hF hs1
  obtain ⟨hf0, hf1, hf2, hf5, hf7, hf3, hf4D, hf8D, hf4M⟩ := dfac F hc hmc
  have hx3 := cf_hx3 hF
  have hs0 := cf_hs hF
  have h55 := inner_F5_pos F
  have hb3 := b3_eq hx3
  have hbb : s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← hb3]; exact hb53
  set T := Tstar x with hT
  set d : ℝ³ := -(x 5 - x 0) with hd
  set e : ℝ³ := x 4 - x 6 with he
  -- facet signs
  have f3 : FU F T d e 3 := by
    refine lp_tie2 ?_ ?_ hf3
    · rw [nTs, f4_n3 F, f5_n3 F]; ring
    · rw [hd, inner_neg_right, f5_n3 F, neg_zero]
  have f4 : FU F T d e 4 := by
    refine lp_pos ?_
    rw [nTs, hf4M]; nlinarith [mul_pos hb4 (neg_pos.2 (f5_n4 F))]
  have f6 : FU F T d e 6 := by
    refine lp_pos ?_
    rw [nTs]
    have h := lin3 F hx3 6
    have e1 : ⟪F.N 6, x 3 - x 0⟫ = ⟪F.N 6, x 5 - x 0⟫ := by
      rw [F.inner_sub, F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]
    rw [e1] at h
    exact pos_comb s t _ _ _ _ hs0 (f5_n6 F) h hbb
  have f7 : FU F T d e 7 := by
    refine lp_pos ?_
    rw [nTs]
    have h := lin3 F hx3 7
    have e1 : ⟪F.N 7, x 3 - x 0⟫ = -F.f 7 (x 0) := by
      rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
    have e2 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub 7 5 0
    have h5 := F.neg 7 5 (by decide)
    rw [e1] at h
    exact pos_comb7 s t _ _ _ _ _ hs0 (cf_h7 hF) (by rw [e2]; linarith) h55 h hbb
  have g2 : FD F T d e 2 := by
    refine lp_neg ?_
    rw [nTs, f5_n2 F]; nlinarith [mul_neg_of_pos_of_neg h55 (f4_n2 F)]
  have g0 : FD F T d e 0 := lp_neg hN0
  have hdl : ∀ k : Fin 9, ⟪F.N k, d⟫ = -⟪F.N k, x 5 - x 0⟫ := fun k => by rw [hd, inner_neg_right]
  -- depth rows
  have l50 : LL x T d e 5 0 := by
    refine ll_of_eq_lt ?_ ?_
    · have := N_T x; rw [ipv] at this; linarith
    · rw [hd, inner_neg_right, inner_neg_right]
      have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := h55
      rw [ipv] at this; linarith
  have l06 : LL x T d e 0 6 := ll_of_lt (by
    have e1 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
    have : 0 < ⟪x 6 - x 0, T⟫ := by rw [e1, inner_sub_left]; linarith
    rw [ipv] at this; linarith)
  have l01 : LL x T d e 0 1 := ll_of_lt (by
    have e1 : x 1 - x 0 = -(x 0 - x 1) := by abel
    have : 0 < ⟪x 1 - x 0, T⟫ := by rw [e1, inner_neg_left]; linarith
    rw [ipv] at this; linarith)
  have l16 : LL x T d e 1 6 := ll_of_lt (by rw [ipv] at hC; linarith)
  have l21 : LL x T d e 2 1 := ll_of_lt (by rw [ipv] at hB; linarith)
  have c1 : ∀ (c : ZMod 4 → Fin 7) (i : ℕ), c ((i : ℕ) : ZMod 4) = c ((i : ℕ) : ZMod 4) := fun _ _ => rfl
  have r10 : rimU1 ((0 : ℕ) : ZMod 4) = 0 := by decide
  have r11 : rimU1 ((1 : ℕ) : ZMod 4) = 6 := by decide
  have r13 : rimU1 ((3 : ℕ) : ZMod 4) = 5 := by decide
  have r40 : rimU4 ((0 : ℕ) : ZMod 4) = 0 := by decide
  have r41 : rimU4 ((1 : ℕ) : ZMod 4) = 1 := by decide
  have r43 : rimU4 ((3 : ℕ) : ZMod 4) = 5 := by decide
  have r20 : rimU2 ((0 : ℕ) : ZMod 5) = 0 := by decide
  have r21 : rimU2 ((1 : ℕ) : ZMod 5) = 6 := by decide
  have r22 : rimU2 ((2 : ℕ) : ZMod 5) = 1 := by decide
  have r23 : rimU2 ((3 : ℕ) : ZMod 5) = 2 := by decide
  have r24 : rimU2 ((4 : ℕ) : ZMod 5) = 5 := by decide
  have r30 : rimU3 ((0 : ℕ) : ZMod 5) = 0 := by decide
  have r31 : rimU3 ((1 : ℕ) : ZMod 5) = 1 := by decide
  have r32 : rimU3 ((2 : ℕ) : ZMod 5) = 6 := by decide
  have r34 : rimU3 ((4 : ℕ) : ZMod 5) = 5 := by decide
  have hnd1 : 0 < -⟪F.N 1, e⟫ := neg_pos.2 hf1
  have hnd5 : 0 < -⟪F.N 5, e⟫ := neg_pos.2 hf5
  have o1 := lp_or (a := -⟪F.N 1, T⟫) (b := -⟪F.N 1, d⟫) hnd1
  have o5 := lp_or (a := -⟪F.N 5, T⟫) (b := -⟪F.N 5, d⟫) hnd5
  simp only [neg_neg] at o1 o5
  rcases o1 with g1 | u1 <;> rcases o5 with g5 | u5
  · -- 1 down, 5 down : rim 0625
    refine gen_closer F rimU1 (by norm_num) rimU1_inj _ _ rimU1_cyc T d e ?_ ?_ [(3, 0), (0, 1)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · simp only [r13, r10]; exact l50
      · simp only [r10, r11]; exact l06
  · -- 1 down, 5 up : rim 06125
    refine gen_closer F rimU2 (by norm_num) rimU2_inj _ _ rimU2_cyc T d e ?_ ?_ [(4, 0), (0, 1), (2, 1), (3, 2)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [r24, r20]; exact l50
      · simp only [r20, r21]; exact l06
      · simp only [r22, r21]; exact l16
      · simp only [r23, r22]; exact l21
  · -- 1 up, 5 down : rim 01625
    refine gen_closer F rimU3 (by norm_num) rimU3_inj _ _ rimU3_cyc T d e ?_ ?_ [(4, 0), (0, 1), (1, 2)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [r34, r30]; exact l50
      · simp only [r30, r31]; exact l01
      · simp only [r31, r32]; exact l16
  · -- 1 up, 5 up : rim 0125
    refine gen_closer F rimU4 (by norm_num) rimU4_inj _ _ rimU4_cyc T d e ?_ ?_ [(3, 0), (0, 1)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · simp only [r43, r40]; exact l50
      · simp only [r40, r41]; exact l01

theorem T_all_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) (hs1 : s < 1)
    (ha1 : Yf x 4 0 < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0) (hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) :
    ⟪x 0 - x 1, Tv x⟫ < 0 ∧ ⟪x 2 - x 1, Tv x⟫ < 0 ∧ 0 < ⟪x 6 - x 1, Tv x⟫ ∧ ⟪x 5 - x 0, Tv x⟫ = 0 ∧
      0 < ⟪x 4 - x 0, Tv x⟫ ∧ ⟪F.N 0, Tv x⟫ < 0 := by
  have hCR := cf_dom hF
  have hO : OB1 x := hCR.1
  have hs := cf_hs hF
  have ht := cf_ht hF
  have hx3 := cf_hx3 hF
  have hr := cf_hr hF
  have hq := cf_hq hF
  have hst := B17.hst_of_fac F hx3 hs ht
  have hw := w_pos hCR
  obtain ⟨-, -, hp, hH⟩ := A33Rows.crown_pack hCR hr
  have hwp := w_mul_p F
  have hT := Minimality.T24.M4.type24OfFac F
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  obtain ⟨d0, d1, d2⟩ := yf_obl F 5
  have ha : 0 < Yf x 4 0 := by rw [a0]; exact hT.X0_pos (v := 4) (by decide)
  have hb0 : 0 < Yf x 4 1 := by rw [a1]; exact hT.X2_pos (v := 4) (by decide)
  have he : 0 < Yf x 5 1 := by rw [d1]; exact hT.X2_pos (v := 5) (by decide)
  have hf : 0 < Yf x 5 2 := by rw [d2]; exact hT.X6_pos (v := 5) (by decide)
  have h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ := ((n8_F5_sign F hx3 ht).2.1 hs1).le
  obtain ⟨hc, hm⟩ := c_m_of_n8E F hr (B17.m_r_gt F (cf_h2 hF)) (n8E_nonneg_c hF h8)
  have ho := yf52_mul_o5 F
  have hec : Yf x 4 1 * Yf x 5 2 < Yf x 5 1 * (Yf x 4 2 - 1) := by
    have h1 : Yf x 5 2 * (Yf x 4 0 + Yf x 4 1) < Yf x 5 2 * (o5_of x * (Yf x 4 2 - 1)) :=
      mul_lt_mul_of_pos_left hm hf
    have h2 : Yf x 5 2 * (o5_of x * (Yf x 4 2 - 1)) = (Yf x 5 0 + Yf x 5 1 - 1) * (Yf x 4 2 - 1) := by
      rw [← ho]; ring
    have h3 : (Yf x 5 0 + Yf x 5 1 - 1) * (Yf x 4 2 - 1) ≤ Yf x 5 1 * (Yf x 4 2 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [mul_pos ha hf]
  have hb7 := f7_support F
  have hFCF : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨-, hfr⟩ := C2Asm.nocell_bq_fr F hs ht hx3 hFCF
  have hrf : Yf x 5 2 ≤ Yf x 3 2 := by rw [d2, (yf_obl F 3).2.2]; exact hfr
  have hr3 : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have := (Minimality.TailTauPos.frame_eqs F hs ht hx3).2.2
    have e : t * Yf x 5 2 = Yf x 3 2 - s * Yf x 4 2 := this
    linarith
  have hb3 := b3_eq hx3
  have hb5 := inner_F5_pos F
  have hb : s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← hb3]; exact hb53
  have vM : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxY F 4]; module
  have vN : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module
  have vD : x 4 - x 6 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + (Yf x 4 2 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, hxY F 4]; module
  have vR : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3]; module
  have hxinj := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hxinj.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hxinj.ne (by decide)))
  have hmir := (mirror_rows hCR hq).1
  have hF34' : 0 ≤ (s - 1) * ⟪x 4 - x 0, x 4 - x 6⟫ + t * ⟪x 5 - x 0, x 4 - x 6⟫ := by
    have e : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      rw [this, hx3, sub_smul, one_smul]; abel
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hF34
    exact hF34
  have hT0 : Tv x ≠ 0 := by
    intro h0
    have h4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
    have e : ⟪F.N 4, Tv x⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪F.N 4, x 4 - x 0⟫ -
        ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪F.N 4, x 5 - x 0⟫ := by
      unfold Tv; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    rw [h0, inner_zero_right, h4M] at e
    nlinarith [mul_pos hb4 (neg_pos.2 (f5_n4 F))]
  have key := core (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 4 - x 0) (x 5 - x 0) (x 4 - x 6) (Tv x)
    (b4 := ⟪x 4 - x 0, x 5 - x 0⟫) (b5 := ⟪x 5 - x 0, x 5 - x 0⟫) (w := omega3 x) (r := Yf x 3 2)
    (p := Yf x 3 0) (q := Yf x 3 1) (s := s) (t := t)
    vM vN vD rfl rfl rfl ha ha1 hb0 hc hd he hf hec hb7 hw hs hs1 ht ht1 hst hrf hr3 hb4 hb5 hb hh hn hF34' hT0
    hO.1 hO.2.1 hO.2.2 hg hY hmir (by rw [← vR]; exact hH) hwp hq (by linarith)
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  refine ⟨k1, k2, k3, k4, k5, ?_⟩
  -- facet 0
  have hγ := algGam hs hb5 hf hb4 hb hrf hr3
  have e4 := b17_frep F 0 4
  have e5 := b17_frep F 0 5
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e4 e5
  rw [← a2] at e4
  rw [← d2] at e5
  have n0M : ⟪F.N 0, x 4 - x 0⟫ = Yf x 4 2 * F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith
  have n0N : ⟪F.N 0, x 5 - x 0⟫ = Yf x 5 2 * F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith
  have h6 := F.neg 0 6 (by decide)
  have : ⟪F.N 0, Tv x⟫ = (⟪x 5 - x 0, x 5 - x 0⟫ * Yf x 4 2 - ⟪x 4 - x 0, x 5 - x 0⟫ * Yf x 5 2) * F.f 0 (x 6) := by
    simp only [Tv, inner_sub_right, real_inner_smul_right, n0M, n0N]; ring
  rw [this]
  exact mul_neg_of_pos_of_neg hγ h6

theorem T_signs_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) (hs1 : s < 1)
    (ha1 : Yf x 4 0 < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0) (hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) :
    ⟪x 0 - x 1, Tv x⟫ < 0 ∧ ⟪x 2 - x 1, Tv x⟫ < 0 ∧ 0 < ⟪x 6 - x 1, Tv x⟫ ∧ ⟪x 5 - x 0, Tv x⟫ = 0 ∧
      0 < ⟪x 4 - x 0, Tv x⟫ := by
  obtain ⟨a, b, c, d, e, -⟩ := T_all_c hF hd hs1 ha1 hb4 ht1 hb53 hh hn hF34
  exact ⟨a, b, c, d, e⟩

theorem T_n0_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) (hs1 : s < 1)
    (ha1 : Yf x 4 0 < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0) (hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) : ⟪F.N 0, Tv x⟫ < 0 :=
  (T_all_c hF hd hs1 ha1 hb4 ht1 hb53 hh hn hF34).2.2.2.2.2

/-- `M . Wn <= 0` -/
theorem mWn_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) : ⟪x 4 - x 0, Wn x⟫ ≤ 0 :=
  cf_mW hF

/-- (14): `<x5 - x0, M> < <x2 - x0, M>` -/
theorem m52_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t)
    (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) :
    ⟪x 5 - x 0, x 4 - x 0⟫ < ⟪x 2 - x 0, x 4 - x 0⟫ := by
  have hCR := cf_dom hF
  have hO : OB1 x := hCR.1
  have hb2 := cf_hb2 hF
  have hr := cf_hr hF
  -- e_rows_strict data
  obtain ⟨hq, hk, h2, hA, hs⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hlt := cf_e52 hF
  have hEE : ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
    simp only [inner_sub_left] at hlt ⊢; linarith
  have hE0 : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  -- decomposition
  set lam : ℝ := ⟪x 2 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ with hlam
  have hl0 : 0 < lam := div_pos hb2 hE0
  have hl1 : lam < 1 := by
    rw [hlam, div_lt_one hE0, real_inner_comm]; exact hEE
  have hN2E : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hW2 : ⟪F.N 2, Wn x⟫ = 0 := by
    rw [Wn, real_inner_smul_right, n2_V025_zero F, mul_zero]
  have hWE : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [Wn, real_inner_smul_right, inner_neg_right, v025_perp_20', neg_zero, mul_zero]
  have hW3 := cf_ws3 hF
  have hWne : Wn x ≠ 0 := fun h => by rw [h, inner_zero_right] at hW3; exact lt_irrefl _ hW3
  have hN2ne : F.N 2 ≠ 0 := fun h => by
    have := nn24 F 2; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  have hEZ : ⟪x 2 - x 0, (x 5 - x 0) - lam • (x 2 - x 0)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hlam]; field_simp; ring
  have h2Z : ⟪F.N 2, (x 5 - x 0) - lam • (x 2 - x 0)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hN2E, f5_n2 F]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by rw [real_inner_comm]; exact hN2E
  have hZ := A31Red.p9_orth3 hEne hN2ne hWne hEN2 hWE hW2 hEZ h2Z
  set κ : ℝ := ⟪Wn x, (x 5 - x 0) - lam • (x 2 - x 0)⟫ / ⟪Wn x, Wn x⟫ with hκ
  have hn3 : ⟪F.N 3, (x 5 - x 0) - lam • (x 2 - x 0)⟫ = κ * ⟪F.N 3, Wn x⟫ := by
    conv_lhs => rw [hZ]
    rw [real_inner_smul_right]
  have hN3E : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hn3' : 0 < ⟪F.N 3, (x 5 - x 0) - lam • (x 2 - x 0)⟫ := by
    rw [inner_sub_right, real_inner_smul_right, f5_n3 F]; nlinarith
  have hκ0 : 0 < κ := by
    rw [hn3] at hn3'
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hW3.le]
  have hMZ : ⟪x 4 - x 0, x 5 - x 0⟫ = κ * ⟪x 4 - x 0, Wn x⟫ + lam * ⟪x 4 - x 0, x 2 - x 0⟫ := by
    have e : x 5 - x 0 = κ • Wn x + lam • (x 2 - x 0) := by
      have : (x 5 - x 0) - lam • (x 2 - x 0) = κ • Wn x := hZ
      rw [← this]; abel
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hM := mWn_c hF
  have hME : 0 < ⟪x 4 - x 0, x 2 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hκ0.le (neg_nonneg.2 hM), mul_nonneg hl0.le (neg_nonneg.2 hc)]
  have c1 := real_inner_comm (x 4 - x 0) (x 5 - x 0)
  have c2 := real_inner_comm (x 4 - x 0) (x 2 - x 0)
  nlinarith [mul_nonneg hκ0.le (neg_nonneg.2 hM), mul_pos (sub_pos.2 hl1) hME]

theorem m62_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (h9 : P9 x) :
    ⟪x 2 - x 0, x 4 - x 0⟫ < ⟪x 6 - x 0, x 4 - x 0⟫ := by
  obtain ⟨α, β, γ, hα, hβ, hγ, H⟩ := p9_18_c hF h9
  have e := (H (x 6 - x 2)).2.1
  have h8 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have e2 : ⟪x 6 - x 2, x 4 - x 0⟫ = ⟪x 6 - x 0, x 4 - x 0⟫ - ⟪x 2 - x 0, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [real_inner_comm] at e
  nlinarith [mul_pos hβ h8]

theorem a_lt_one_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs1 : s < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0) (hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) : Yf x 4 0 < 1 := by
  by_contra ha; push Not at ha
  have hx3 := cf_hx3 hF
  have hs := cf_hs hF
  have ht := cf_ht hF
  obtain ⟨hfU, hfD⟩ := M_view_facets F hx3 hs ht ht1 ha
  have c0 : rimN ((0 : ℕ) : ZMod 5) = 0 := by decide
  have c1 : rimN ((1 : ℕ) : ZMod 5) = 4 := by decide
  have c2 : rimN ((2 : ℕ) : ZMod 5) = 6 := by decide
  have c3 : rimN ((3 : ℕ) : ZMod 5) = 2 := by decide
  have c4 : rimN ((4 : ℕ) : ZMod 5) = 5 := by decide
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have h52 := m52_c hF hb4
  have hb4' : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by rw [real_inner_comm]; exact hb4
  have hx6 : x 6 - x 0 = (x 4 - x 0) - (x 4 - x 6) := by abel
  have hhc : ⟪x 4 - x 6, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 6⟫ := real_inner_comm _ _
  rcases hh.lt_or_eq with hlt | heq
  · refine cf_hnl hF (gen_closer F rimN (by norm_num) rimN_inj _ _ rimN_cyc (x 4 - x 0) (x 4 - x 6)
      (x 5 - x 0) hfU hfD [(0, 1), (1, 2), (4, 3), (0, 4)] ?_ (by decide))
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c0, c1]; exact llz hMM
    · simp only [c1, c2]; refine llb x ?_
      rw [hx6, inner_sub_left (x 4 - x 0) (x 4 - x 6)]; linarith
    · simp only [c4, c3]; exact llb x h52
    · simp only [c0, c4]; exact llz hb4'
  · -- h = 0
    have hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0 := by rw [hhc]; exact heq
    have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      rw [this, hx3, sub_smul, one_smul]; abel
    have hF34' : 0 ≤ t * ⟪x 5 - x 0, x 4 - x 6⟫ := by
      rw [e34, inner_add_left, real_inner_smul_left, real_inner_smul_left, heq] at hF34
      linarith
    have hn0 : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by
      by_contra hc
      have : ⟪x 5 - x 0, x 4 - x 6⟫ < 0 := lt_of_le_of_ne hn hc
      nlinarith [mul_pos ht (neg_pos.2 this)]
    have hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hn0
    have h9 := h0_reduce_c hF hs1.le ((n8_F5_sign F hx3 ht).2.1 hs1).le hDM hDN
    have h62 := m62_c hF h9
    refine cf_hnl hF (gen_closer F rimN (by norm_num) rimN_inj _ _ rimN_cyc (x 4 - x 0) (x 4 - x 6)
      (x 5 - x 0) hfU hfD [(0, 4), (4, 3), (3, 2), (2, 1)] ?_ (by decide))
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c0, c4]; exact llz hb4'
    · simp only [c4, c3]; exact llb x h52
    · simp only [c3, c2]; exact llb x h62
    · simp only [c2, c1]
      refine ll_tie2 ?_ ?_
      · rw [hx6, inner_sub_left (x 4 - x 0) (x 4 - x 6), hhc, heq]; ring
      · rw [hx6, inner_sub_left (x 4 - x 0) (x 4 - x 6)]; linarith

theorem d1res_open38_c {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs : s ≤ 1) (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) : Open38 x := by
  by_contra hO
  have hCR := cf_dom hF
  obtain ⟨r3, -⟩ := A33Rows.rows hCR (cf_hr hF)
  have hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra h
    have h' := not_lt.1 h
    exact hO (open38_of (le_trans h' r3) h')
  obtain ⟨hs1, hF34, hh⟩ := dview_main_c hF hd hs hb
  obtain ⟨hb4, ht1⟩ := b4_t1_c hF hs1 hF34 hh hb53
  have hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0 := by
    have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 4 - x 0) (x 5 - x 0), real_inner_comm (x 6 - x 0) (x 5 - x 0)]
    linarith
  have ha1 := a_lt_one_c hF hd hs1 hb4 ht1 hh hn hF34
  obtain ⟨hA, hB, hC, -, -⟩ := T_signs_c hF hd hs1 ha1 hb4 ht1 hb53 hh hn hF34
  have hN0 := T_n0_c hF hd hs1 ha1 hb4 ht1 hb53 hh hn hF34
  have eT : Tstar x = A35T.Tv x := rfl
  rw [← eT] at hA hB hC hN0
  exact cf_hnl hF (final_closer_c hF hs hb4 hb53 hA hB hC hN0)

/-! ## crown providers -/

theorem crownFacts_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (hS35 : Wire60.Surv35 x) : CrownFacts x F s t := by
  have hO : OB1 x := hCR.1
  obtain ⟨hq, -, h2, hA, -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hRB := rn7_B F hRN
  have hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1 := by
    unfold A025 B025 at hRB; linarith
  have hz := e_row52 F hO hr' hq' hD hA.2.1
  obtain ⟨-, hW4, hW8⟩ := w_rows_of_b2 hCR hRN hr hb2
  have hW4' : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  exact ⟨hCR, hr, hq, h2, hb2, h7_of_b2 hCR hRN hr hb2, hS35, n3W_pos F hO hb2, hW8, hW4', hz⟩


/-! ## `Surv35` on the crown (weak-`D` copies of the `B17E5`/`B17F5` rows) -/

theorem rows_alg_w (a b c g k p q r w : ℝ) (hp : 0 < p) (hr : 1 < r) (hq : q ≤ 1) (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hb : b ≤ 0) (hk : k ≤ 0) (hc : 0 < c) (hD : w * (c - b) ≤ a - b)
    (hT : 0 ≤ p * (a + w * b) + (q - 1) * (b + w * c) + r * (g + w * k)) :
    p * (b - a) + q * (c - b) + (r - 1) * (k - g) ≤ 0 := by
  have hA : 0 < c - b := by linarith
  have hD' : 0 ≤ a - b - w * (c - b) := by linarith
  have hQe : r * (c - b) - (p + q - 1) * (b + w * c) =
      (1 - q) * (1 + w) * c + (r + p + q - 1) * (-b) := by linear_combination (-c) * hwp
  have hQ : 0 ≤ r * (c - b) - (p + q - 1) * (b + w * c) := by
    rw [hQe]
    have h1 : 0 ≤ (1 - q) * (1 + w) * c := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc.le
    have h2 : 0 ≤ (r + p + q - 1) * (-b) := mul_nonneg (by nlinarith) (by linarith)
    linarith
  have hkk : 0 ≤ r * (1 + w) * (-k) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hX : r * ((k - g) - (c - b)) ≤ p * (a - b - w * (c - b)) := by nlinarith
  have hpD : 0 ≤ p * (a - b - w * (c - b)) := mul_nonneg hp.le hD'
  have hY : 0 ≤ (r - 1) * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) :=
    mul_nonneg (by linarith) (by linarith)
  have e1 : r * (p * (b - a) + q * (c - b) + (r - 1) * (k - g)) =
      -(p * (a - b - w * (c - b))) - (r - 1) * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) := by
    linear_combination (-(c - b) * r) * hwp
  have hrG : r * (p * (b - a) + q * (c - b) + (r - 1) * (k - g)) ≤ 0 := by rw [e1]; linarith
  by_contra hn
  push Not at hn
  nlinarith [mul_pos (by linarith : (0 : ℝ) < r) hn]

theorem e_row36_le (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 ≤ 1)
    (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1)
    (h23 : ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) :
    ⟪x 3, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hw := omega3_pos_of_r F hr
  have hwp := omega3_mul_X0 F
  have hb : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hc : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have h0 : x 2 = x 1 := sub_eq_zero.1 h
    have z := F.zero 1 1 (by decide)
    have n := F.neg 1 2 (by decide)
    rw [h0] at n; linarith
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have r3 := Minimality.Cell2LC.hrep x F 3
  have r5 := Minimality.Cell2LC.hrep x F 5
  have hD' : omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) ≤
      ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simpa [Gm, frameGram] using hD
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  have hE : x 2 - x 0 = e2 - e0 := by simp only [he0, he2]; abel
  have hT : 0 ≤ oblX0 x 3 * (⟪e0, e0⟫ + omega3 x * ⟪e0, e2⟫) +
      (oblX2 x 3 - 1) * (⟪e0, e2⟫ + omega3 x * ⟪e2, e2⟫) +
      oblX6 x 3 * (⟪e0, e6⟫ + omega3 x * ⟪e2, e6⟫) := by
    have h1 : ⟪x 3 - x 2, bE9 x⟫ = ⟪x 3 - x 1, bE9 x⟫ - ⟪e2, bE9 x⟫ := by
      rw [← inner_sub_left]; congr 1; simp only [he2]; abel
    have h2 : 0 ≤ ⟪x 3 - x 2, bE9 x⟫ := by rw [inner_sub_left]; linarith
    rw [h1, r3, eb] at h2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      c02, c06, c26] at h2
    linarith
  have z36 : ⟪x 3, x 2 - x 0⟫ - ⟪x 6, x 2 - x 0⟫ =
      oblX0 x 3 * (⟪e0, e2⟫ - ⟪e0, e0⟫) + oblX2 x 3 * (⟪e2, e2⟫ - ⟪e0, e2⟫) +
        (oblX6 x 3 - 1) * (⟪e2, e6⟫ - ⟪e0, e6⟫) := by
    rw [← inner_sub_left, show x 3 - x 6 = (oblX0 x 3 • e0 + oblX2 x 3 • e2 + oblX6 x 3 • e6) - e6 by
      rw [← r3]; simp only [he6]; abel, hE]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, c02, c06, c26]
    ring
  have := rows_alg_w ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
    (omega3 x) hp hr hq hw hwp hb hk hc hD' hT
  linarith [this]

theorem v36_vH_w (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3)
    (h23 : ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) : 0 < ⟪x 3 - x 6, bE9 x⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have r3 := Minimality.Cell2LC.hrep x F 3
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have hH0 : bE9 x ≠ 0 := by
    intro h0
    have hw := omega3_pos_of_r F hr
    have h2 : ⟪F.N 2, bE9 x⟫ = 0 := by rw [h0, inner_zero_right]
    rw [eb, inner_add_right, real_inner_smul_right, he0, he2, F.inner_sub, F.inner_sub, F.zero 2 0 (by decide),
      F.zero 2 2 (by decide)] at h2
    have := F.neg 2 1 (by decide)
    nlinarith
  have hHH : 0 < ⟪bE9 x, bE9 x⟫ := real_inner_self_pos.2 hH0
  have hHH' : ⟪bE9 x, bE9 x⟫ = ⟪e0, bE9 x⟫ + omega3 x * ⟪e2, bE9 x⟫ := by
    calc ⟪bE9 x, bE9 x⟫ = ⟪e0 + omega3 x • e2, bE9 x⟫ := by rw [← eb]
      _ = _ := by rw [inner_add_left, real_inner_smul_left]
  have hv : x 3 - x 6 = oblX0 x 3 • e0 + oblX2 x 3 • e2 + (oblX6 x 3 - 1) • e6 := by
    have : x 3 - x 6 = (x 3 - x 1) - e6 := by simp only [he6]; abel
    rw [this, r3]; module
  have h32 : x 3 - x 2 = oblX0 x 3 • e0 + (oblX2 x 3 - 1) • e2 + oblX6 x 3 • e6 := by
    have : x 3 - x 2 = (x 3 - x 1) - e2 := by simp only [he2]; abel
    rw [this, r3]; module
  have hT : 0 ≤ ⟪x 3 - x 2, bE9 x⟫ := by rw [inner_sub_left]; linarith
  have key : oblX6 x 3 * ⟪x 3 - x 6, bE9 x⟫ =
      (oblX6 x 3 - 1) * ⟪x 3 - x 2, bE9 x⟫ + oblX0 x 3 * ⟪bE9 x, bE9 x⟫ := by
    rw [hHH']
    rw [hv]
    rw [h32]
    simp only [inner_add_left, real_inner_smul_left]
    linear_combination (-(⟪e2, bE9 x⟫)) * hwp
  have hr0 : 0 < oblX6 x 3 := by linarith
  have : 0 < oblX6 x 3 * ⟪x 3 - x 6, bE9 x⟫ := by
    rw [key]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hT) (mul_pos hp hHH)
  exact (mul_pos_iff_of_pos_left hr0).mp this

theorem v36_alg_w (u0 u2 u6 VV p q r w d e f : ℝ) (hr : 1 < r) (hw : 0 < w) (hf : 0 < f)
    (hwp : w * p = q + r - 1) (hu6 : (r - 1) * u6 = VV - p * u0 - q * u2) (hVV : 0 ≤ VV)
    (hH : 0 < u0 + w * u2) (hE : u2 ≤ u0)
    (ha : f * (p + q) < (r - 1) * (d + e - 1)) (hwd : 0 < w * d - e - f + 1) :
    0 < d * u0 + (e - 1) * u2 + f * u6 := by
  have hq : q = w * p - r + 1 := by linarith
  subst hq
  have key : (1 + w) * (r - 1) * (d * u0 + (e - 1) * u2 + f * u6) =
      (1 + w) * f * VV + ((r - 1) * (d + e - 1) - f * (p + (w * p - r + 1))) * (u0 + w * u2) +
        ((r - 1) * (w * d - e - f + 1)) * (u0 - u2) := by
    linear_combination ((1 + w) * f) * hu6
  have t1 : 0 ≤ (1 + w) * f * VV := mul_nonneg (mul_nonneg (by linarith) hf.le) hVV
  have t2 : 0 < ((r - 1) * (d + e - 1) - f * (p + (w * p - r + 1))) * (u0 + w * u2) :=
    mul_pos (by linarith) hH
  have t3 : 0 ≤ ((r - 1) * (w * d - e - f + 1)) * (u0 - u2) :=
    mul_nonneg (mul_pos (by linarith) hwd).le (by linarith)
  have hpos : 0 < (1 + w) * (r - 1) := mul_pos (by linarith) (by linarith)
  have : 0 < (1 + w) * (r - 1) * (d * u0 + (e - 1) * u2 + f * u6) := by rw [key]; linarith
  exact (mul_pos_iff_of_pos_left hpos).mp this

theorem v36_z52_w (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3)
    (hvE : ⟪x 3 - x 6, x 2 - x 0⟫ ≤ 0) (hvH : 0 < ⟪x 3 - x 6, bE9 x⟫)
    (h2 : 0 < ⟪F.N 2, x 6 - x 3⟫) : ⟪x 2, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫ := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hw := omega3_pos_of_r F hr
  have hwp := omega3_mul_X0 F
  have r3 := Minimality.Cell2LC.hrep x F 3
  have r5 := Minimality.Cell2LC.hrep x F 5
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have ha := v36_a01 F hr hf h2
  have hwd := wd_pos F
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  set v := x 3 - x 6 with hvdef
  have hv : v = oblX0 x 3 • e0 + oblX2 x 3 • e2 + (oblX6 x 3 - 1) • e6 := by
    have : x 3 - x 6 = (x 3 - x 1) - e6 := by simp only [he6]; abel
    rw [hvdef, this, r3]; module
  have h52 : x 5 - x 2 = oblX0 x 5 • e0 + (oblX2 x 5 - 1) • e2 + oblX6 x 5 • e6 := by
    have : x 5 - x 2 = (x 5 - x 1) - e2 := by simp only [he2]; abel
    rw [this, r5]; module
  have hVV : ⟪v, v⟫ = oblX0 x 3 * ⟪e0, v⟫ + oblX2 x 3 * ⟪e2, v⟫ + (oblX6 x 3 - 1) * ⟪e6, v⟫ := by
    calc ⟪v, v⟫ = ⟪oblX0 x 3 • e0 + oblX2 x 3 • e2 + (oblX6 x 3 - 1) • e6, v⟫ := by rw [← hv]
      _ = _ := by simp only [inner_add_left, real_inner_smul_left]
  have hH : ⟪e0, v⟫ + omega3 x * ⟪e2, v⟫ = ⟪bE9 x, v⟫ := by
    rw [eb, inner_add_left, real_inner_smul_left]
  have hE : ⟪x 2 - x 0, v⟫ = ⟪e2, v⟫ - ⟪e0, v⟫ := by
    rw [← inner_sub_left]; congr 1; simp only [he0, he2]; abel
  rw [real_inner_comm] at hvH hvE
  have hS : ⟪x 5, v⟫ - ⟪x 2, v⟫ = oblX0 x 5 * ⟪e0, v⟫ + (oblX2 x 5 - 1) * ⟪e2, v⟫ + oblX6 x 5 * ⟪e6, v⟫ := by
    rw [← inner_sub_left, h52]
    simp only [inner_add_left, real_inner_smul_left]
  have := v36_alg_w ⟪e0, v⟫ ⟪e2, v⟫ ⟪e6, v⟫ ⟪v, v⟫ (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hr hw hf hwp (by linarith) (real_inner_self_nonneg)
    (by linarith) (by linarith) (by linarith) hwd
  linarith

theorem crown_surv35 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) : Wire60.Surv35 x := by
  by_contra hn
  unfold Wire60.Surv35 at hn
  push Not at hn
  obtain ⟨h4, h46⟩ := hn
  obtain ⟨hq, hk, h2, hA, hs⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hRB := rn7_B F hRN
  have hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1 := by
    unfold A025 B025 at hRB; linarith
  have h36 := e_row36_le F hCR.1 hr' hq' hD hA.2.1
  have hvE : ⟪x 3 - x 6, x 2 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have hvH := v36_vH_w F hr' hA.2.1
  have hz52 := v36_z52_w F hr' hvE hvH h2
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  apply hL
  refine v36_lexAny F (v36_n0 F hr') (v36_n2 F h2) ?_ ?_ hz52
  · rw [inner_sub_left, inner_sub_left] at h46; linarith
  · rw [inner_sub_left] at h4; linarith

/-! ## the reduction `CrownResidue' -> NS38` -/

/-- the `d <= 1` branch: `NS46` closes to `NS38` on the crown (port of `A35.d1res_open38`). -/
theorem crown_ns46_ns38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (h46 : NS46 x s) : NS38 x := by
  have hF := crownFacts_of hCR hRN hr hb2 (crown_surv35 hCR hRN hr)
  obtain ⟨hd, hs, hz⟩ := h46
  have hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at hz ⊢; linarith
  exact ns38_of_open38 (d1res_open38_c hF hd hs hb)

theorem crown_p8_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) (h : P8 x) : False := by
  obtain ⟨-, -, h6, h5⟩ := h
  have := (eq_add hCR hr (by rw [real_inner_comm]; exact hb2) h6).1
  linarith

theorem crown_p11_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) (h : P11 x) : False := by
  obtain ⟨-, h6, h5, -⟩ := h
  have := (eq_add hCR hr (by rw [real_inner_comm]; exact hb2) h6).1
  linarith

theorem crown_p9h_false {F : S0xFac 9 s0x_S24 x} {t : ℝ} (hCR : CoreRestDomain x F 1 t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (h : P9h x) : False := by
  have hF := crownFacts_of hCR hRN hr hb2 (crown_surv35 hCR hRN hr)
  exact p9_s1_false_c hF (p9h_reduce_c hF h) rfl

/-- **`CrownResidue'` reduces to `NS38` alone** on the crown (`b2 > 0` is the same input as in
`NSCrown2.crown_reduce_all`: automatic for `d <= 1`, `B2Pos.b2_pos` for `d > 1`). -/
theorem crown_reduce_ns38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2)
    (hb2d : 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫) : NS38 x := by
  rcases crown_reduce_all' hCR hRN hr hb2d with h | h | ⟨hd, hs1, h⟩
  · exact h
  · have hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
      obtain ⟨hb1, hb12, -⟩ := cap_rows hCR hRN hr h.1
      rw [real_inner_comm]; linarith
    exact crown_ns46_ns38 hCR hRN hr hb2 h
  · have hb2 := hb2d hd
    subst hs1
    rcases h with h | h | h
    · exact (crown_p11_false hCR hr hb2 h).elim
    · exact (crown_p8_false hCR hr hb2 h).elim
    · exact (crown_p9h_false hCR hRN hr hb2 h).elim

example : (1 : ℝ) * (0 - 1) + 1 / 2 * (1 - 0) + (3 / 2 - 1) * (0 - 0) ≤ 0 :=
  rows_alg_w 1 0 1 0 0 1 (1 / 2) (3 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.Crown38
