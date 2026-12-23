module

public import Minimality.A78
public import Minimality.A84
public import Minimality.A46b
public import Minimality.HB
public import Minimality.R236comp

@[expose] public section

set_option autoImplicit false

/-!
# A88: Astra A87 sec. 2 -- guard failure forces the mirrored guard (and `r < 1`); `J6 < 0` closes
-/

namespace Minimality.A88

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46

variable {x : Fin 7 → ℝ³}

/-! ### caps -/

private theorem cap_pure2 {p q r g X i j k m : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hD : 0 < g * X - i ^ 2) (hq : q ≤ 1)
    (hm : m = ((X + i) * j + (g + i) * k) / (g * X - i ^ 2)) (hcap : 1 < p + q - r * m) :
    r * j < p * g := by
  have h1 : j / g ≤ m := by
    rw [hm, div_le_div_iff₀ hg hD]
    linarith only [mul_nonneg (mul_nonneg hg.le hi) hj, mul_nonneg (sq_nonneg i) hj,
      mul_nonneg (mul_nonneg hg.le (add_nonneg hg.le hi)) hk, hg, hi, hj, hk]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 : r * j / g < p := by rw [mul_div_assoc]; linarith only [hq, hcap, h2]
  exact (div_lt_iff₀ hg).1 h3

private theorem cap_r (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    Yf x 3 2 * (-Gm x 0 2) < Yf x 3 0 * Gm x 0 0 := by
  have hO : OB1 x := hCR.1
  have P := (A8.pkg2 hCR hr).2.2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at P
  have y := TailK1aClose.yf_obl F 3
  have hp : 0 < Yf x 3 0 := by rw [y.1]; exact p3_pos F
  have hr0 : 0 ≤ Yf x 3 2 := by
    rw [y.2.2]; exact ((M4.type24OfFac F).X6_pos (v := 3) (by decide)).le
  refine cap_pure2 (X := Gm x 1 1) (i := -Gm x 0 1) (k := -Gm x 1 2) (m := mu012 x) g00 hr0
    (by linarith) (by linarith) (by linarith) ?_ hq ?_ P
  · linarith only [hM, neg_sq (Gm x 0 1)]
  · rw [mu012_eq]; congr 1; ring

private theorem cap_q (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    Yf x 3 1 * (-Gm x 0 1) < Yf x 3 0 * Gm x 0 0 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have := cap_r (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq)
  rwa [y30, y32, gm_pi24_02', gm_pi24_00'] at this

/-! ### coordinates -/

theorem a88_xi_eq (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    x i - x 1 = Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hi : x i - x 1 = Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact Minimality.Frame.frame_eq x 1 0 2 6 hE i
  rw [hi, Minimality.TailR0Cells.emb_frameE_eq]

theorem a88_ip3 (A B C : ℝ³) (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪a0 • A + a1 • B + a2 • C, b0 • A + b1 • B + b2 • C⟫ =
      a0 * b0 * ⟪A, A⟫ + a0 * b1 * ⟪A, B⟫ + a0 * b2 * ⟪A, C⟫ + a1 * b0 * ⟪A, B⟫ +
      a1 * b1 * ⟪B, B⟫ + a1 * b2 * ⟪B, C⟫ + a2 * b0 * ⟪A, C⟫ + a2 * b1 * ⟪B, C⟫ +
      a2 * b2 * ⟪C, C⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm A B, real_inner_comm A C, real_inner_comm B C]
  ring

theorem gm_inner (x : Fin 7 → ℝ³) :
    Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ ∧ Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ ∧
    Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ ∧ Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ ∧
    Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ ∧ Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Gm, frameGram]

private theorem a88_ipA (x : Fin 7 → ℝ³) (b0 b1 b2 : ℝ) :
    ⟪x 0 - x 1, b0 • (x 0 - x 1) + b1 • (x 2 - x 1) + b2 • (x 6 - x 1)⟫ =
      b0 * Gm x 0 0 + b1 * Gm x 0 1 + b2 * Gm x 0 2 := by
  obtain ⟨g00, g01, g02, -⟩ := gm_inner x
  rw [g00, g01, g02]
  simp only [inner_add_right, real_inner_smul_right]

theorem u_eq (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 6 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + (Yf x 3 2 - 1) • (x 6 - x 1) := by
  have h := a88_xi_eq F 3
  calc x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    _ = _ := by rw [h]; module

theorem a88_v_eq (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
  have h := a88_xi_eq F 3
  calc x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    _ = _ := by rw [h]; module

private theorem m4_eq (F : S0xFac 9 s0x_S24 x) :
    x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
  have h := a88_xi_eq F 4
  calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    _ = _ := by rw [h]; module

/-! ### (1) guard order -/

theorem guard_order (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 < ⟪x 0 - x 1, x 3 - x 6⟫ ∧ 0 < ⟪x 0 - x 1, x 3 - x 2⟫ := by
  have hO : OB1 x := hCR.1
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have y := TailK1aClose.yf_obl F 3
  have hr0 : 0 ≤ Yf x 3 2 := by
    rw [y.2.2]; exact ((M4.type24OfFac F).X6_pos (v := 3) (by decide)).le
  have hq0 : 0 ≤ Yf x 3 1 := by
    rw [y.2.1]; exact ((M4.type24OfFac F).X2_pos (v := 3) (by decide)).le
  have c1 := cap_r F hCR hq hr
  have c2 := cap_q F hCR hq hr
  constructor
  · rw [u_eq F, a88_ipA]
    linarith only [mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 g02), c2, hr, g02]
  · rw [a88_v_eq F, a88_ipA]
    linarith only [mul_nonneg (sub_nonneg.2 hq) (neg_nonneg.2 g01), c1, hq, g01]

private theorem lt_of_pos (a b c w : ℝ³) (h1 : 0 < ⟪c - a, w⟫) (h2 : 0 < ⟪a - b, w⟫) :
    ⟪a, w⟫ < ⟪c, w⟫ ∧ ⟪b, w⟫ < ⟪c, w⟫ := by
  rw [inner_sub_left] at h1 h2
  constructor <;> linarith

theorem guard_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    Guard x ↔ 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
  have h := (guard_order F hCR hq hr).1
  constructor
  · intro hG
    rw [inner_sub_left]; linarith [hG.1]
  · intro h1
    exact lt_of_pos (x 0) (x 1) (x 3) _ h1 h

/-! ### foot -/

private theorem foot_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      0 < ⟪x 4 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ ∧
      0 < ⟪x 5 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ := by
  obtain ⟨-, -, l0, l1⟩ := A84.lam_range F hCR hq hr
  obtain ⟨r4, r5⟩ := R236comp.rs_pos F hCR hR
  have hl : WallEdges.lam x = footLam (x 2) (x 6) (x 3) := rfl
  have hv : footVec (x 2) (x 6) (x 3) =
      -((1 - WallEdges.lam x) • (x 3 - x 2) + WallEdges.lam x • (x 3 - x 6)) := by
    rw [hl]; unfold footVec; module
  rw [hv, inner_neg_right, inner_neg_right] at r4 r5
  refine ⟨WallEdges.lam x, l0, l1, ?_, ?_⟩
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith

private theorem foot_L (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ 0 < ⟪x 5 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ ∧
      0 < (1 - l) * ⟪x 3 - x 0, x 3 - x 2⟫ + l * ⟪x 3 - x 0, x 3 - x 6⟫ := by
  obtain ⟨l, l0, l1, p4, p5⟩ := foot_pos F hCR hq hr hR
  refine ⟨l, l0, l1, p5, ?_⟩
  have hL : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have : ⟪x 3 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ =
      (1 - l) * ⟪x 3 - x 0, x 3 - x 2⟫ + l * ⟪x 3 - x 0, x 3 - x 6⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [← this]
  have e : ⟪x 3 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ =
      s * ⟪x 4 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ +
      t * ⟪x 5 - x 0, (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)⟫ := by
    conv_lhs => rw [hL]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [e]
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  positivity

/-! ### (2) mirror guard -/

theorem mirror_guard_of_fail (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hG : ¬ Guard x) :
    Guard (x ∘ Sym.pi24) := by
  have hu : ⟪x 3 - x 0, x 3 - x 6⟫ ≤ 0 := by
    by_contra h; push Not at h; exact hG ((guard_iff F hCR hq hr).2 h)
  obtain ⟨l, l0, l1, -, hpos⟩ := foot_L F hCR hq hr hR
  have hv : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := by
    by_contra h; push Not at h
    linarith only [mul_nonneg l0.le (neg_nonneg.2 hu),
      mul_nonneg (sub_pos.2 l1).le (neg_nonneg.2 h), hpos, l0, hu, l1, h]
  have hA := (guard_order F hCR hq hr).2
  exact lt_of_pos (x 0) (x 1) (x 3) _ hv hA

/-! ### (4) r < 1 -/

theorem r_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hG : ¬ Guard x) :
    Yf x 3 2 < 1 := by
  have hu : ⟪x 3 - x 0, x 3 - x 6⟫ ≤ 0 := by
    by_contra h; push Not at h; exact hG ((guard_iff F hCR hq hr).2 h)
  by_contra hr1
  have hr1' : Yf x 3 2 = 1 := le_antisymm hr (not_lt.1 hr1)
  obtain ⟨l, l0, l1, pN, -⟩ := foot_L F hCR hq hr hR
  have hB5 := (HB.hB_of_core hCR hq hr).2
  have nu := A46b.nu_pos F hCR hq hr hR hB5
  -- N.u > 0
  have hNu : 0 < ⟪x 5 - x 0, x 3 - x 6⟫ := by
    have e : x 3 - x 6 = ((1 - l) • (x 3 - x 2) + l • (x 3 - x 6)) + (1 - l) • (x 2 - x 6) := by
      module
    rw [e, inner_add_right, real_inner_smul_right]
    linarith only [mul_pos (sub_pos.2 l1) nu, pN, l1, nu]
  -- M.u >= 0
  have HR := (Wire60.holeRows_of_qr hCR hq hr).2.1
  have y := TailK1aClose.yf_obl F 3
  have e3 : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
    rw [y.1, y.2.1, y.2.2]; linarith [(M4.type24OfFac F).eq3]
  have hp : 0 < Yf x 3 0 := by rw [y.1]; exact p3_pos F
  have hu' : x 3 - x 6 = Yf x 3 0 • ((1:ℝ) • (x 0 - x 1) + omega3 x • (x 2 - x 1) +
      (0:ℝ) • (x 6 - x 1)) := by
    rw [u_eq F, hr1', show Yf x 3 1 = Yf x 3 0 * omega3 x by linarith]
    module
  have hM : 0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rw [hu', real_inner_smul_right, m4_eq F, a88_ip3]
    obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
    rw [← g00, ← g01, ← g02, ← g11, ← g12, ← g22]
    refine mul_nonneg hp.le ?_
    linarith only [HR]
  have hL : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  rw [hL, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hu
  linarith only [mul_nonneg hs.le hM, mul_pos ht hNu, hu, hs, hM, ht, hNu]

/-! ### (3), (4) -/

def Guard1bR2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x → False

theorem guard1bR_of (h : Guard1bR2) : A78.Guard1bR := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB
  by_contra hG
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  by_cases hJ' : J8 (Sym.sym24 F) < 0
  · exact A48b.noSplit_of_dom (Sym.sym24 F) hCR'
      (j8_split_mirror F hCR hq hr e4 hP5 hJ'
        (Or.inr (mirror_guard_of_fail F hCR hq hr hR hG)))
  · exact h x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB (not_lt.1 hJ')
      (t_lt_one' F hCR hq hr (not_lt.1 hJ')) (r_lt_one F hCR hq hr hR hG) hG

end Minimality.A88
