module

public import Minimality.OffBandT2Guards
public import Minimality.OffBandT2Rows
public import Minimality.OffBandFreeRows
public import Minimality.HeadRowsC0234
public import Minimality.TailRowT0536
public import Minimality.TailR0Cells
public import Minimality.Chamber24

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Wire

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven
  Minimality.TailAssembly Minimality.T24.M4 Minimality.TailEVT
  Minimality.OffBandView36 Minimality.OffBandDepths Minimality.OffBandShape Minimality.OffBandTies
  Minimality.OffBandT2Guards Minimality.OffBandT2Rows Minimality.OffBandFreeRows
  Minimality.TailR0Cells Minimality.HeadRowsC0234 Minimality.TailRowT0536

/-! ## Frame polynomials -/

/-- `sigma = (s-1) X + t Y` in frame entries. -/
def sigB (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : ℝ :=
  (s-1)*((Y 5 1 - 1)*(Y 4 0 + Y 4 2 - 1) - Y 4 1*(Y 5 0 + Y 5 2)) +
    t*((Y 4 2 - 1)*(Y 5 0 + Y 5 1 - 1) - Y 5 2*(Y 4 0 + Y 4 1))

/-- `tau = s X + (t-1) Y` in frame entries. -/
def tauB (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : ℝ :=
  s*((Y 5 1 - 1)*(Y 4 0 + Y 4 2 - 1) - Y 4 1*(Y 5 0 + Y 5 2)) +
    (t-1)*((Y 4 2 - 1)*(Y 5 0 + Y 5 1 - 1) - Y 5 2*(Y 4 0 + Y 4 1))

/-- `Gamma_46 = b f1 + (a + c - 1) be`. -/
def gam46 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 4 1*(Y 5 0*Y 3 2 - Y 5 2*Y 3 0) + (Y 4 0 + Y 4 2 - 1)*(Y 3 2*(1 - Y 5 1) - Y 5 2*(1 - Y 3 1))

/-- `gdet_mirror = (r-1)(d+e-1) - f(p+q)`. -/
def gmB (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Y 3 2 - 1)*(Y 5 0 + Y 5 1 - 1) - Y 5 2*(Y 3 0 + Y 3 1)

/-! ## Cramer identities for sigma, tau in frame form -/

theorem cram_sig (a b c d e f s t m A0 A2 A5 : ℝ)
    (E3 : 0 - m = (1+s*(a-1)+t*(d-1))*(A0-m) + (s*b+t*e)*(A2-m) + (s*c+t*f)*(0-m))
    (E4 : 0 - m = a*(A0-m) + b*(A2-m) + c*(0-m))
    (E5 : A5 - m = d*(A0-m) + e*(A2-m) + f*(0-m)) :
    ((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b))) * (0 - m) =
      (A2 - A5) * ((s*b+t*e)*a - b*(1+s*(a-1)+t*(d-1))) := by
  linear_combination (-(a*(e-1) - b*d)) * E3 + ((1+s*(a-1)+t*(d-1))*(e-1) - (s*b+t*e)*d) * E4 +
    (-((1+s*(a-1)+t*(d-1))*b - (s*b+t*e)*a)) * E5

theorem cram_tau (a b c d e f s t m A0 A4 A6 : ℝ)
    (E3 : 0 - m = (1+s*(a-1)+t*(d-1))*(A0-m) + (s*b+t*e)*(0-m) + (s*c+t*f)*(A6-m))
    (E5 : 0 - m = d*(A0-m) + e*(0-m) + f*(A6-m))
    (E4 : A4 - m = a*(A0-m) + b*(0-m) + c*(A6-m)) :
    (s*((e-1)*(a+c-1) - b*(d+f)) + (t-1)*((c-1)*(d+e-1) - f*(a+b))) * (0 - m) =
      (A6 - A4) * (d*(s*c+t*f) - f*(1+s*(a-1)+t*(d-1))) := by
  linear_combination (-(d*(c-1) - f*a)) * E3 + ((1+s*(a-1)+t*(d-1))*(c-1) - (s*c+t*f)*a) * E5 +
    (-((1+s*(a-1)+t*(d-1))*f - (s*c+t*f)*d)) * E4

theorem sigB_of_sigma {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (H : Facts (frameY x 1 0 2 6) s t) (hσ : sigma542 F = 0) :
    sigB (frameY x 1 0 2 6) s t = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have ev3 := fac_eval_Yf F 8 3
  have ev4 := fac_eval_Yf F 8 4
  have ev5 := fac_eval_Yf F 8 5
  simp only [Yf] at ev3 ev4 ev5
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide), e30, e31, e32] at ev3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at ev4
  rw [F.zero 8 6 (by decide)] at ev5
  have hm : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have key := cram_sig _ _ _ _ _ _ s t (F.f 8 (x 1)) (F.f 8 (x 0)) (F.f 8 (x 2)) (F.f 8 (x 5))
    ev3 ev4 ev5
  have h0 : F.f 8 (x 2) - F.f 8 (x 5) = 0 := hσ
  rw [h0, zero_mul] at key
  unfold sigB
  rcases mul_eq_zero.1 key with h | h
  · exact h
  · linarith

theorem tauB_nonneg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (H : Facts (frameY x 1 0 2 6) s t) (hτ : 0 ≤ tau542 F) :
    0 ≤ tauB (frameY x 1 0 2 6) s t := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have ev3 := fac_eval_Yf F 6 3
  have ev4 := fac_eval_Yf F 6 4
  have ev5 := fac_eval_Yf F 6 5
  simp only [Yf] at ev3 ev4 ev5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide), e30, e31, e32] at ev3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at ev5
  rw [F.zero 6 2 (by decide)] at ev4
  have hm : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have key := cram_tau _ _ _ _ _ _ s t (F.f 6 (x 1)) (F.f 6 (x 0)) (F.f 6 (x 4)) (F.f 6 (x 6))
    ev3 ev5 ev4
  have hf1 := H.f1
  have e3 := H.hY0
  have hf1' : 0 < (frameY x 1 0 2 6 5 0) * (s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2) -
      frameY x 1 0 2 6 5 2 * (1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1)) := by
    have hY1 := H.hY1; have hY2 := H.hY2
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, hY1, hY2, e30, e31, e32] at hf1
    linarith
  have hR : 0 ≤ (F.f 6 (x 6) - F.f 6 (x 4)) *
      (frameY x 1 0 2 6 5 0 * (s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2) -
      frameY x 1 0 2 6 5 2 * (1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1))) :=
    mul_nonneg hτ hf1'.le
  unfold tauB
  rw [← key] at hR
  by_contra hn
  push Not at hn
  have hmp : (0:ℝ) < 0 - F.f 6 (x 1) := by linarith
  have := mul_pos (neg_pos.2 hn) hmp
  linarith

/-! ## Y-level rows -/

-- Expansion tactic for `Facts` determinants (frame `Y`, `Y 3` replaced by `e30 e31 e32`).
set_option hygiene false in
macro "exF" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [Matrix.det_fin_three, Matrix.of_apply,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6,
  e30, e31, e32] $l)

set_option hygiene false in
macro "exG" : tactic => `(tactic| simp only [Matrix.det_fin_three, Matrix.of_apply,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6,
  e30, e31, e32])

/-- **L5 row** from bare guards on `Gamma_46 < 0`. -/
theorem l5_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hA4 : 1 < Y 4 0 + Y 4 2) (hL : 0 ≤ (1 - Y 3 2) * aD Y 2 + Y 3 2 * aD Y 6)
    (hσ : sigB Y s t = 0) (hG : gam46 Y < 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS5 Y) ⬝ᵥ rayS5 Y := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  have a1 := H.a1; have a2 := H.a2; have a6 := H.a6; have f1 := H.f1; have d5 := H.d5
  have d4 := H.d4; have n81 := H.e1
  have hL' := hL; have hG' := hG; have hσ' := hσ
  have hq := hq1; have hr := H.p32
  unfold aD at hL'
  unfold gam46 at hG'
  unfold sigB at hσ'
  rw [e31] at hq
  rw [e32] at hr
  exF at a1 a2 a6 f1 d5 d4 n81 hL'
  simp only [e30, e31, e32] at hG'
  have K := l5_guards (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
    (f := Y 5 2) (s := s) (t := t) H.p41 H.p52 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by unfold lam589; linarith) hσ' hG'
  obtain ⟨k1, k2, k3, k4, k5⟩ := K
  exact l5_of_not_rupert H (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) E hE hnot

/-- **Mirror**: `gdet (x o pi24) < 0` is `0 < gmB`. -/
theorem gm_of_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (H : Facts (frameY x 1 0 2 6) s t) (hg' : gdet (x ∘ pi24) < 0) :
    0 < gmB (frameY x 1 0 2 6) := by
  have hE := frameE_det_ne_of_fac F
  have hY0 := H.hY0; have hY2 := H.hY2; have hY6 := H.hY6
  unfold gdet at hg'
  rw [TailLam2Neg.frameY_pi24 hE 4, TailLam2Neg.frameY_pi24 hE 0, TailLam2Neg.frameY_pi24 hE 6,
    TailLam2Neg.frameY_pi24 hE 3, TailLam2Neg.frameY_pi24 hE 2] at hg'
  have p4 : pi24 4 = 5 := by decide
  have p0 : pi24 0 = 0 := by decide
  have p6 : pi24 6 = 2 := by decide
  have p3 : pi24 3 = 3 := by decide
  have p2 : pi24 2 = 6 := by decide
  have s0 : TailLam2Neg.sg 0 = 0 := by decide
  have s1 : TailLam2Neg.sg 1 = 2 := by decide
  have s2 : TailLam2Neg.sg 2 = 1 := by decide
  rw [p4, p0, p6, p3, p2] at hg'
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Function.comp_apply, s0, s1, s2, hY0, hY2, hY6] at hg'
  unfold gmB
  nlinarith [hg']

/-- **L8 row** on `Gamma_46 > 0`. -/
theorem l8_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hs1 : 1 < s) (hde : 1 ≤ Y 5 0 + Y 5 1) (hgm : 0 < gmB Y)
    (hdg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : sigB Y s t = 0) (hG : 0 < gam46 Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  have hr : 1 < Y 3 2 := by
    by_contra hn
    push Not at hn
    unfold gmB at hgm
    nlinarith [mul_nonneg (sub_nonneg.2 hn) (show 0 ≤ Y 5 0 + Y 5 1 - 1 by linarith),
      mul_pos H.p52 (add_pos H.p30 H.p31)]
  have hA4' : 0 < Y 4 0 + Y 4 2 - 1 := by linarith
  have hdgY : dg Y < 0 := hdg
  have hdB2 : dB2 Y < 0 := H.b2
  have hdg' := hdg
  have hb2 := H.b2
  have hf1 := H.f1
  have hd4 := H.d4
  have he0 : 0 < dE0 Y := H.e0
  have hσ' := hσ
  have hG' := hG
  have hr' := hr
  unfold sigB at hσ'
  unfold gam46 at hG'
  exF at hdg' hb2 hf1 hd4
  simp only [e30, e31, e32] at hG'
  rw [e32] at hr'
  have hp := H.p30
  rw [e30] at hp
  have hc : 1 < Y 4 2 := by
    refine c_gt_one_of_gam (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
      (f := Y 5 2) (s := s) (t := t) H.p40 H.p52 (by linarith) hp hr' (by linarith)
      (by linarith) (by linarith) hσ' (by linarith)
  have hr0 : 0 < Y 3 2 := H.p32
  have hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) := by
    rw [e30, e31, e32]
    rw [e32] at hr0
    nlinarith [mul_pos hA4' hr0, mul_pos H.p41 hr0]
  have h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y) := by
    have h1 := mul_pos H.p42 (neg_pos.2 hdgY)
    have h2 := mul_pos H.p32 (neg_pos.2 hdB2)
    nlinarith
  have h52 : Y 5 2 * dg Y < Y 3 2 * ((-dB2 Y) - (-dB5 Y)) := by
    unfold dg dB2 dB5
    exG
    linarith
  have h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2) := by
    have h1 := mul_pos H.p42 he0
    have h2 : Y 3 2 - Y 4 2 = (s - 1) * Y 4 2 + t * Y 5 2 := by rw [e32]; ring
    have h3 := mul_pos H.p41 (show 0 < (s - 1) * Y 4 2 + t * Y 5 2 from
      add_pos (mul_pos (sub_pos.2 hs1) H.p42) (mul_pos H.ht H.p52))
    rw [h2]; linarith
  exact c0234b_of_not_rupert H hA4' hc hAW h42 h52 h41 E hE hnot

/-- Named (sampled 363 / 363, exact) facts for P4: `p < a`, `q d - p (e-1) > 0`, and three
facet-sign literals at `u34 = Y3 - Y4` (`hx2, hx5, hx8` of `p4_of_not_rupert`). -/
def P4N (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  Y 3 0 < Y 4 0 ∧ 0 < Y 3 1 * Y 5 0 - Y 3 0 * (Y 5 1 - 1) ∧
  0 < -(Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det ∧
  0 < -(Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det ∧
  0 < -(Matrix.of ![Y 5 - Y 1, Y 6 - Y 1, Y 3 - Y 4]).det

/-- Named (sampled 363 / 363, exact) fact for L2: the `hx3` guard of `t0536_of_not_rupert`. -/
def L2N (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det

theorem xy_T2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2) :
    0 ≤ (Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2) ∧
    (Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1) ≤ 0 ∧ 1 < Y 5 1 := by
  have hσ' := hσ
  have hτ' := hτ
  unfold sigB at hσ'
  unfold tauB at hτ'
  have hX := x_nonneg_T2 (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
    (f := Y 5 2) (s := s) (t := t) H.ht H.hst (by linarith) (by linarith)
  have hYn := y_nonpos_T2 (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
    (f := Y 5 2) (s := s) (t := t) H.ht hs1 hX (by linarith)
  have he := e_gt_one_T2 (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
    (f := Y 5 2) H.p41 H.p50 H.p52 (by linarith) hX
  exact ⟨by linarith, by linarith, he⟩

/-- **P4 row**. -/
theorem p4_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t) (hA4 : 1 < Y 4 0 + Y 4 2) (hN : P4N Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS6 Y) ⬝ᵥ rayS6 Y := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  obtain ⟨hpa, hqd, g2, g5, g8⟩ := hN
  obtain ⟨hX, hYn, -⟩ := xy_T2 H hs1 hσ hτ hA4
  have d5 := H.d5
  have hqd' := hqd
  have hpa' := hpa
  rw [e31, e30] at hqd'
  rw [e30] at hpa'
  exF at d5 g2 g5 g8
  exact p4_of_not_rupert H hs1 (by linarith) (by linarith [hX, hYn, d5]) (by linarith) (by linarith)
    (by linarith) (by linarith) E hE hnot

/-- **L2 row** (`T0536`). -/
theorem l2_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hA4 : 1 < Y 4 0 + Y 4 2) (hs1 : 1 < s) (hσ : sigB Y s t = 0) (hτ : 0 ≤ tauB Y s t)
    (hN : L2N Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 5)) ⬝ᵥ (![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hY0 := H.hY0; have hY1 := H.hY1; have hY2 := H.hY2; have hY6 := H.hY6
  have hσ' := hσ
  unfold sigB at hσ'
  obtain ⟨hX, hYn, he⟩ := xy_T2 H hs1 hσ hτ hA4
  have a2 := H.a2
  exF at a2
  have hD : 0 < Y 4 1 * (Y 5 0 + Y 5 1 + Y 5 2 - 1) +
      Y 5 1 * ((Y 5 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 5 0 + Y 5 2)) := by
    have h1 : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := by nlinarith
    exact add_pos_of_pos_of_nonneg (mul_pos H.p41 h1) (mul_nonneg H.p51.le hX)
  have hs1p : 0 < s - 1 := sub_pos.2 hs1
  have hx0 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ![Y 5 0 + Y 5 1 - 1, 0, Y 5 2]]).det := by
    exG
    have h1 := mul_pos hs1p hD
    have hz : Y 5 1 * ((s-1)*((Y 5 1 - 1)*(Y 4 0 + Y 4 2 - 1) - Y 4 1*(Y 5 0 + Y 5 2)) +
      t*((Y 4 2 - 1)*(Y 5 0 + Y 5 1 - 1) - Y 5 2*(Y 4 0 + Y 4 1))) = 0 := by rw [hσ']; ring
    nlinarith [h1, hz]
  exact t0536_of_not_rupert H he hq1 hx0 hN E hE hnot

/-! ## x-level wiring (frame Gram form `pr (Gm x) u v`) -/

section xlevel
variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem row_of (F : S0xFac 9 s0x_S24 x) {u v : Fin 3 → ℝ} (hR : ¬ IsRupert (univ.image x))
    (k : ∀ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det →
      ¬ IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb E)) →
      0 ≤ ((Eᵀ * E) *ᵥ u) ⬝ᵥ v) : 0 ≤ pr (Gm x) u v := by
  obtain ⟨E, hEp, hGE, hnotE⟩ := gram_of_not_rupert (frameE_det_ne_of_fac F) hR
  have := k E hEp hnotE
  unfold pr
  rw [← hGE]
  exact this

/-- **L5 row** on `T2` with `Gamma_46 < 0` (no raw guards). -/
theorem l5_of_T2 (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hσ : sigma542 F = 0) (hG : gam46 (frameY x 1 0 2 6) < 0) (hR : ¬ IsRupert (univ.image x)) :
    0 ≤ pr (Gm x) (sigS5 (frameY x 1 0 2 6)) (rayS5 (frameY x 1 0 2 6)) := by
  have C := tailCtx_of hdom hT
  exact row_of F hR fun E hE hn =>
    l5_Y C.facts C.hq1 C.hA4 hL (sigB_of_sigma F C.facts hσ) hG E hE hn

/-- **L8 row** on `T2` with `Gamma_46 > 0`. -/
theorem l8_of_T2 (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) (hG : 0 < gam46 (frameY x 1 0 2 6)) (hR : ¬ IsRupert (univ.image x)) :
    0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4)
      ![frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1, frameY x 1 0 2 6 4 1, 0] := by
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hde := (Minimality.T24.chamber24_of_hole hdom).noCell.1.1
  exact row_of F hR fun E hE hn =>
    l8_Y C.facts C.hA4 hs1 hde (gm_of_mirror F C.facts hg') C.hg (sigB_of_sigma F C.facts hσ) hG
      E hE hn

theorem tau_of_T2 (hdom : CoreRestDomain x F s t) (hst : sigma542 F ≤ tau542 F)
    (hσ : sigma542 F = 0) : 0 ≤ tauB (frameY x 1 0 2 6) s t := by
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  refine tauB_nonneg F (facts_of_fac F hs ht hx3) ?_
  rw [hσ] at hst
  exact hst

/-- **L2 row** (`T0536`) on `T2`; named guard `L2N`. -/
theorem l2_of_T2 (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0) (hN : L2N (frameY x 1 0 2 6))
    (hR : ¬ IsRupert (univ.image x)) :
    0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5)
      ![frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1, 0, frameY x 1 0 2 6 5 2] := by
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  exact row_of F hR fun E hE hn =>
    l2_Y C.facts C.hq1 C.hA4 hs1 (sigB_of_sigma F C.facts hσ) (tau_of_T2 hdom hst hσ) hN E hE hn

/-- **P4 row** on `T2`; named guard `P4N`. -/
theorem p4_of_T2 (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0) (hN : P4N (frameY x 1 0 2 6))
    (hR : ¬ IsRupert (univ.image x)) :
    0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6)) := by
  have C := tailCtx_of hdom hT
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  exact row_of F hR fun E hE hn =>
    p4_Y C.facts hs1 (sigB_of_sigma F C.facts hσ) (tau_of_T2 hdom hst hσ) C.hA4 hN E hE hn

/-- The rows A, D1..D4, M4, R1, P36, R6, M5 of `t2_rows`. -/
abbrev RowsAD (x : Fin 7 → ℝ³) : Prop :=
  let Y := frameY x 1 0 2 6
  let G := Gm x
  (0 ≤ pr G (Y 0 - Y 4) (Y 6 - Y 3) ∧ 0 ≤ pr G (Y 0 - Y 5) (Y 6 - Y 3) ∧
    0 ≤ pr G (Y 0 - Y 4) (Y 2 - Y 3) ∧ 0 ≤ pr G (Y 0 - Y 5) (Y 2 - Y 3)) ∧
  (0 ≤ pr G (Y 0 - Y 2) (rA Y) ∧ 0 ≤ pr G (Y 3 - Y 2) (rA Y) ∧ 0 ≤ pr G (Y 0 - Y 4) (rA Y)) ∧
  (0 ≤ pr G (Y 0 - Y 6) (rho1 Y) ∧ 0 ≤ pr G (Y 3 - Y 6) (rho1 Y) ∧
    0 ≤ pr G (Y 3 - Y 6) (rho4 Y) ∧ 0 ≤ pr G (Y 0 - Y 5) (rho1 Y))

/-- **Package.**  On the T2 hypotheses (those of `OffBandETieLow`, used part only) and the two
named guard Props `P4N`, `L2N`: Rupert, or all rows, with the `Gamma_46` split. -/
theorem t2_all_rows (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hLD : 0 ≤ LamD (Yf x)) (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F)
    (hσ : sigma542 F = 0) (hP : P4N (frameY x 1 0 2 6)) (hQ : L2N (frameY x 1 0 2 6)) :
    IsRupert (univ.image x) ∨
      (RowsAD x ∧
        0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 5)
          ![frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 - 1, 0, frameY x 1 0 2 6 5 2] ∧
        ((gam46 (frameY x 1 0 2 6) < 0 ∧
            0 ≤ pr (Gm x) (sigS5 (frameY x 1 0 2 6)) (rayS5 (frameY x 1 0 2 6))) ∨
          (0 < gam46 (frameY x 1 0 2 6) ∧
            0 ≤ pr (Gm x) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4)
              ![frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1, frameY x 1 0 2 6 4 1, 0]) ∨
          gam46 (frameY x 1 0 2 6) = 0) ∧
        0 ≤ pr (Gm x) (sigS6 (frameY x 1 0 2 6)) (rayS6 (frameY x 1 0 2 6))) := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  right
  rcases t2_rows hdom hT hL hLD hg' with h | h
  · exact absurd h hR
  refine ⟨h, l2_of_T2 hdom hT hg' hst hσ hQ hR, ?_, p4_of_T2 hdom hT hg' hst hσ hP hR⟩
  rcases lt_trichotomy (gam46 (frameY x 1 0 2 6)) 0 with hG | hG | hG
  · exact Or.inl ⟨hG, l5_of_T2 hdom hT hL hσ hG hR⟩
  · exact Or.inr (Or.inr hG)
  · exact Or.inr (Or.inl ⟨hG, l8_of_T2 hdom hT hg' hσ hG hR⟩)

end xlevel

end Minimality.OffBandT2Wire
