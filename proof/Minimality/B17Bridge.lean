module

public import Minimality.B17Red

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1

namespace Minimality.B17Bridge

variable {x : Fin 7 → ℝ³}

theorem facts_dom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : CoreRestDomain x F s t := by
  unfold B17Facts at h; exact h.1
theorem facts_hx3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) :
    x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := by
  have hd := facts_dom h; exact hd.2.2.2.2.2.2.1
theorem facts_hs {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : 0 < s := by
  have hd := facts_dom h; exact hd.2.2.2.2.1
theorem facts_ht {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : 0 < t := by
  have hd := facts_dom h; exact hd.2.2.2.2.2.1
theorem facts_hnl {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : ¬ Gen.LexAny F := by
  have hd := facts_dom h; exact hd.2.1.1.2.2.2.1
theorem facts_h7 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  unfold B17Facts at h; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h7⟩ := h; exact h7
theorem facts_hb2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) :
    0 < ⟪x 2 - x 0, x 5 - x 0⟫ := by
  unfold B17Facts at h; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := h; rw [real_inner_comm]; exact h2
theorem facts_hq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : Yf x 3 1 ≤ 1 := by
  unfold B17Facts at h; exact h.2.2.2.1
theorem facts_hr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : 1 < Yf x 3 2 := by
  unfold B17Facts at h; exact h.2.2.1

/-- the mirror cap rows (28): at the view `A + w C`, `x0` is below `x6` and `x5`. -/
theorem mirror_cap {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) :
    ⟪x 0, capView (x ∘ pi24) 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView (x ∘ pi24) 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView (x ∘ pi24) 1 (omega3 x) 0⟫ ≤ ⟪x 5, capView (x ∘ pi24) 1 (omega3 x) 0⟫ := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hr' : Yf (x ∘ pi24) 3 2 ≤ 1 := by
    rw [A8.yf32_eq (sym24 F), A20Mirror.oblX6_pi24_3]
    have := TailK1aClose.yf_obl F 3
    rw [← this.2.1]; exact hq
  have h := A8.z0_le_of_r_le hCR' hr'
  rw [A20Mirror.omega3_pi24] at h
  simpa [Function.comp_def, pi24] using h

/- wrapper: `ResS1` reduction -/
theorem resS1_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t)
    (hd : 1 < Yf x 5 0) (hs1 : s = 1) :
    Open38 x ∨ P11 x ∨ P8 x ∨ P9h x := by
  subst hs1
  exact resS1_reduce F (facts_hx3 hF) (facts_ht hF) ((n5_F5_neg_iff F).2 hd) (facts_h7 hF)
    (facts_hb2 hF) (facts_hnl hF)


/-! ## frame coordinates and the mirror rows in inner-product form -/

theorem hxY (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = Yf x v 0 • (x 0 - x 1) + Yf x v 1 • (x 2 - x 1) + Yf x v 2 • (x 6 - x 1) := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have h := Frame.frame_eq x 1 0 2 6 hE v
  rw [TailR0Cells.emb_frameE_eq] at h
  rw [h]; simp only [Yf]; abel

theorem w_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) : 0 < omega3 x :=
  (ChainTails3.cbarIn_of_coreRestDomain hCR).1

theorem w_mul_p (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  obtain ⟨a0, a1, a2⟩ := TailK1aClose.yf_obl F 3
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  rw [a0, a1, a2, omega3]; field_simp

theorem p_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := G11bN3Close.n3c_p3_pos F

theorem vA (A C : ℝ³) (w : ℝ) :
    ⟪C - A, A + w • C⟫ = ⟪A, C⟫ + w * ⟪C, C⟫ - ⟪A, A⟫ - w * ⟪A, C⟫ := by
  simp only [inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_comm A C]; ring

theorem vB (A B : ℝ³) (w : ℝ) :
    ⟪B - A, A + w • B⟫ = ⟪A, B⟫ + w * ⟪B, B⟫ - ⟪A, A⟫ - w * ⟪A, B⟫ := by
  simp only [inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_comm A B]; ring

/-- mirror rows (19) and (28) as inner products, `A = x0 - x1`, `C = x6 - x1`, `w = omega3 x` -/
theorem mirror_rows {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) :
    ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ≤
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) ∧
    0 ≤ ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := by
  obtain ⟨h6, h5⟩ := mirror_cap hCR hq
  simp only [capView, pi24, Function.comp_def] at h6 h5
  simp at h6 h5
  have e6 := sub_nonneg.2 h6
  have e5 := sub_nonneg.2 h5
  rw [← inner_sub_left] at e6 e5
  refine ⟨?_, e5⟩
  have : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  rw [this, vA] at e6
  linarith

theorem crown_row {F : S0xFac 9 s0x_S24 x} (h7 : 0 < ⟪F.N 7, V012 x⟫) :
    omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) <
      ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
  have h := (n7_V012_nonpos_iff F).not.1 (not_le.2 h7)
  have h' := not_le.1 h
  simp only [bE9, capView, one_smul, zero_smul, add_zero] at h'
  have : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have e := sub_neg.2 h'
  rw [← inner_sub_left, this, vB] at e
  linarith

theorem cs_strict (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have h01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have h11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  rw [this, h01, h11] at hM; linarith

theorem hl_of_fac (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    F.f 4 (x 2) < F.f 4 (x 1) := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have ho : 0 < omega4 x := hC.2.1
  have hb := ViewA.omega4_mul_b F
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨-, b1, -⟩ := TailK1aClose.yf_obl F 4
  have hb0 : 0 < Yf x 4 1 := by rw [b1]; exact T.X2_pos (v := 4) (by decide)
  have e := congrArg (fun y => ⟪F.N 4, y⟫) (hxY F 4)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have f1 := F.neg 4 1 (by decide)
  by_contra hc
  push Not at hc
  have h1 : 0 ≤ Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) := mul_nonneg hb0.le (by linarith)
  have h2 : 0 < Yf x 4 1 * omega4 x * (-F.f 4 (x 1)) :=
    mul_pos (mul_pos hb0 ho) (by linarith)
  nlinarith

/-- wrapper for `gate23_lexAny`: hypotheses `B17Facts`, `i > k` (`⟨A,B⟩ < ⟨B,C⟩`) and `K ≤ L`. -/
theorem gate23_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t)
    (hik : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hKL : F.f 6 (x 6) ≤ F.f 6 (x 0)) : Gen.LexAny F := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have hq := facts_hq hF
  have hr := facts_hr hF
  have hw := w_pos hCR
  have hwp := w_mul_p F
  have hp := p_pos F
  obtain ⟨h19, -⟩ := mirror_rows hCR hq
  have h7 : 0 < ⟪F.N 7, V012 x⟫ := by
    have hb : BoxL2 x F := by unfold B17Facts at hF; exact hF.2.1
    exact hb.2
  refine gate23_lexAny F (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) (omega3 x) (hxY F 3) hp hq (by linarith) hw
    (by linarith) h19 (crown_row h7) (cs_strict F hO) hik hO.2.2 hO.2.1 hKL (hl_of_fac F hCR)


/-! ## the `d <= 1` branch -/

theorem facts_boxL2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) : BoxL2 x F := by
  unfold B17Facts at h; exact h.2.1

theorem facts_up {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : B17Facts x F s t) :
    R17 x ≤ (rho17 x - N17 x) * P17 x := by
  unfold B17Facts at h; obtain ⟨-, -, -, -, -, -, -, -, hup, -⟩ := h; exact hup

theorem p17_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) : 0 < P17 x := by
  have hCR := facts_dom hF
  have hb := facts_boxL2 hF
  have hup := facts_up hF
  have hO : OB1 x := hCR.1
  obtain ⟨hNr, -, -⟩ := wsign_surv F hCR hb
  have hR := R17_pos F hO
  by_contra h
  push Not at h
  have := mul_nonneg (sub_nonneg.2 hNr.le) (neg_nonneg.2 h)
  linarith only [this, hR, hup]

theorem h5_gt_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) : 1 < h012 x 5 := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have hP := p17_pos hF
  obtain ⟨hA, hB, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hAZ : 0 < Z17 x := div_pos hM (by unfold A025; exact hA)
  have hT : 0 < T17 x := div_pos (by unfold B025; exact hB) (by unfold A025; exact hA)
  have ho : 0 < o5_of x - rho17 x := by
    have : (o5_of x - rho17 x) * (Z17 x / (1 + T17 x)) = P17 x := by simp only [P17]; ring
    have hz : 0 < Z17 x / (1 + T17 x) := div_pos hAZ (by linarith)
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hz.le]
  have B := Minimality.G13TieCProof.base_of_ob1 F hO
  have hf : 0 < Yf x 5 2 := G11bN3Close.n3c_f5_pos F
  rw [h012_eq F B.hMpos.ne' 5, ← rho17_eq F hO]
  have : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by unfold o5_of; field_simp
  nlinarith [mul_pos hf ho]

theorem NV_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) :
    0 < ⟪x 5 - x 0, V012 x⟫ := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  have B := Minimality.G13TieCProof.base_of_ob1 F hO
  have h5 := h5_gt_of_b17 hF
  have h0 := (FootView012b.h012_026 F B.hMpos.ne').1
  rw [h012_eq_def] at h5 h0
  rw [lt_div_iff₀ B.hMpos] at h5
  have h0' := (div_eq_one_iff_eq B.hMpos.ne').1 h0
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  linarith

theorem h5_of_d {F : S0xFac 9 s0x_S24 x} (hd : Yf x 5 0 ≤ 1) : 0 ≤ ⟪F.N 5, x 5 - x 0⟫ :=
  not_lt.1 (fun h => absurd ((n5_F5_neg_iff F).1 h) (not_lt.2 hd))

end Minimality.B17Bridge

namespace Minimality.Crown38
open Minimality.B17Bridge

variable {x : Fin 7 → ℝ³}

/-- the facts the `d <= 1` / `s = 1` closers of `A35`, `A31Red`, `ResS37` use, in the weakest form:
they hold on `B17Facts` (`crownFacts_of_b17`), and on the crown (`RN7`, `r > 1`, `b2 > 0`) except possibly
`s35` (`Crown38.crownFacts_of`). -/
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

theorem crownFacts_of_b17 (hF : B17Facts x F s t) : CrownFacts x F s t := by
  have hCR := facts_dom hF
  have hO : OB1 x := hCR.1
  obtain ⟨-, hBox, -, -, h2, -, s35, -, hR17, -, hws, b2p, h7⟩ := id hF
  obtain ⟨-, -, -, hA, -⟩ := A11.crown_data_of_rgt1 hCR (facts_hr hF)
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact facts_hr hF
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact facts_hq hF
  have hmW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := by
    obtain ⟨hA', hB', hM, -⟩ := v012_pos_of_ob1 F hO
    have hA0 : 0 < A025 x := by unfold A025; exact hA'
    have hB0 : 0 < B025 x := by unfold B025; exact hB'
    have hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0 := by intro h; linarith [hM]
    rw [depth_z4 F (yf52_pos' F).ne' hA0.ne' (by linarith : A025 x + B025 x ≠ 0) hZ]
    have hc := yf42_pos' F
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hR17)]
  have hlt := (e_rows_strict F hO hr' hq' (boxL2_D_pos hCR hBox) hA.2.1).2
  exact ⟨hCR, facts_hr hF, facts_hq hF, h2, b2p, h7, s35, hws.1, hws.2, hmW, hlt⟩

end Minimality.Crown38

namespace Minimality.H38
open Minimality.Crown38 Minimality.B17Bridge

variable {x : Fin 7 → ℝ³}

/-- **H38** (Astra A39): the crown facts of `Crown38.CrownFacts` plus the WEAK box row `D >= 0`,
`w (X + i) <= g + i` (`X = Gm 1 1`, `i = -Gm 0 1`, `g = Gm 0 0`; `RN7` is the equality case). -/
structure H38Facts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop extends CrownFacts x F s t where
  hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1

theorem h38_dom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : CoreRestDomain x F s t := h.dom
theorem h38_hx3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) :
    x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := cf_hx3 h.toCrownFacts
theorem h38_hs {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 0 < s := cf_hs h.toCrownFacts
theorem h38_ht {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 0 < t := cf_ht h.toCrownFacts
theorem h38_hnl {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : ¬ Gen.LexAny F := cf_hnl h.toCrownFacts
theorem h38_hb2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) :
    0 < ⟪x 2 - x 0, x 5 - x 0⟫ := cf_hb2 h.toCrownFacts
theorem h38_hq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : Yf x 3 1 ≤ 1 := h.hq
theorem h38_hr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 1 < Yf x 3 2 := h.hr
theorem h38_h7 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : H38Facts x F s t) : 0 < ⟪F.N 7, x 5 - x 0⟫ := h.h7

theorem h38Facts_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) : H38Facts x F s t :=
  { toCrownFacts := crownFacts_of_b17 hF
    hD := (Minimality.B17.boxL2_D_pos (facts_dom hF) (facts_boxL2 hF)).le }

end Minimality.H38

namespace Minimality.B17Bridge
open Minimality.Crown38

variable {x : Fin 7 → ℝ³}

theorem b1_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) :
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

/-- `Z2 > 0`: `b1 < b2` -/
theorem b12_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : Yf x 5 0 ≤ 1) :
    ⟪x 1 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ := by
  have hO : OB1 x := (facts_dom hF).1
  obtain ⟨hA, hB, -, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hNV := NV_pos hF
  have hb1 := b1_nonneg (crownFacts_of_b17 hF) hd
  rw [V012_eq] at hNV
  simp only [inner_add_right, real_inner_smul_right] at hNV
  have q1 : ⟪x 1 - x 0, x 5 - x 0⟫ = -⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
  have q2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel,
      inner_sub_left (x 2 - x 1) (x 0 - x 1) (x 5 - x 0)]
  rw [real_inner_comm (x 0 - x 1) (x 5 - x 0), real_inner_comm (x 2 - x 1) (x 5 - x 0)] at hNV
  rw [q1] at hb1
  rw [q1, q2]
  by_contra hc
  push Not at hc
  have hu2 : ⟪x 2 - x 1, x 5 - x 0⟫ ≤ 0 := by linarith
  nlinarith [mul_nonneg hA.le hb1, mul_nonneg hB.le (neg_nonneg.2 hu2)]

/-- `b1 <= b6` -/
theorem b16_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) :
    ⟪x 1 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫ := by
  have hCR := cf_dom hF
  have hw := w_pos hCR
  obtain ⟨-, h5⟩ := mirror_rows hCR (cf_hq hF)
  have hb1 := b1_nonneg hF hd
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

theorem d1_gt_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs1 : 1 < s) (hb63 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫) : Open38 x :=
  d1_gt_open38 F (facts_hx3 hF) (facts_ht hF) hs1 (h5_of_d hd) (facts_h7 hF) (b12_of_b17 hF hd) hb63
    (facts_hnl hF)

theorem d1_le_of_b17 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs1 : s ≤ 1) (h8E : s = 1 → 0 ≤ ⟪F.N 8, x 2 - x 0⟫)
    (hb64 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫) : Open38 x :=
  d1_le_open38 F (facts_hx3 hF) (facts_hs hF) (facts_ht hF) (hst_of_fac F (facts_hx3 hF) (facts_hs hF)
    (facts_ht hF)) hs1 h8E (h5_of_d hd) (facts_h7 hF) (b1_nonneg (crownFacts_of_b17 hF) hd) (b12_of_b17 hF hd)
    (b16_of_b17 (crownFacts_of_b17 hF) hd) hb64 (facts_hnl hF)


/-! ## reductions of the residue Props to `Open38` and named exceptions -/

variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `Open38` is contradictory on `B17Facts` (the single open core of `ResGt`, `ResLt`, and the
`d <= 1` and `s = 1` branches). -/
def ResOpen38 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t → Open38 x → False

theorem resGt_of_open38 (h : ResOpen38 x F s t) : ResGt x F s t :=
  fun hF _ _ _ _ _ _ _ _ _ o => h hF o

theorem resLt_of_open38 (h : ResOpen38 x F s t) : ResLt x F s t :=
  fun hF _ _ _ _ _ _ _ _ _ _ o => h hF o

/-- exceptions of the `d <= 1` branch after the `(22)`, `(22')` closers: `b3 <= b6` (`s > 1`), `b4 <= b6`
(`s <= 1`), or `s = 1` with `n8 . E < 0`. -/
def D1Exc (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  (1 < s ∧ ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) ∨
  (s ≤ 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) ∨
  (s = 1 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0)

theorem resD1_reduce {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : Yf x 5 0 ≤ 1) :
    Open38 x ∨ D1Exc x F s := by
  rcases lt_or_ge 1 s with h1 | h1
  · by_cases hb : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫
    · exact Or.inl (d1_gt_of_b17 hF hd h1 hb)
    · exact Or.inr (Or.inl ⟨h1, not_lt.1 hb⟩)
  · by_cases hb : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫
    · by_cases hE : s = 1 → 0 ≤ ⟪F.N 8, x 2 - x 0⟫
      · exact Or.inl (d1_le_of_b17 hF hd h1 hE hb)
      · push Not at hE
        exact Or.inr (Or.inr (Or.inr ⟨hE.1, hE.2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, not_lt.1 hb⟩))

theorem resD1_of (h38 : ResOpen38 x F s t)
    (hE : B17Facts x F s t → Yf x 5 0 ≤ 1 → D1Exc x F s → False) : ResD1 x F s t := by
  intro hF hd
  rcases resD1_reduce hF hd with o | e
  · exact h38 hF o
  · exact hE hF hd e

theorem resS1_of (h38 : ResOpen38 x F s t)
    (hE : B17Facts x F s t → 1 < Yf x 5 0 → s = 1 → P11 x ∨ P8 x ∨ P9h x → False) : ResS1 x F s t := by
  intro hF hd _ hs1
  rcases resS1_of_b17 hF hd hs1 with o | e
  · exact h38 hF o
  · exact hE hF hd hs1 e

end Minimality.B17Bridge

