module

public import Minimality.H38
public import Minimality.A36b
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
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b
open Filter Topology

namespace Minimality.H38b

variable {x : Fin 7 → ℝ³}

/-! ## weak-box pure lemmas (Astra A39 section 2b) -/




/-! ## `Surv48` on `H38Facts` (Astra A39 section 3) -/

set_option maxHeartbeats 800000 in
/-- scalar core: `S . E < 0`, i.e. `p D + (r - 1) chi > 0`, with the weak box. -/
theorem se_pure {g i j k X Y p q r w d e f : ℝ} (hw : 0 < w) (hp : 0 < p) (hq0 : 0 < q) (hq : q ≤ 1)
    (hr : 1 < r) (hwp : w * p = q + r - 1) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hX : 0 < X)
    (hCS : j ^ 2 < g * Y) (hD : w * (X + i) ≤ g + i)
    (hT : 0 ≤ p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k)) (hf : 0 < f)
    (hRN : p * (d - 1) * g - p * e * i - p * f * j - (q - 1) * (d - 1) * i + (q - 1) * e * X
      - (q - 1) * f * k - r * (d - 1) * j - r * e * k + r * f * Y ≤ 0) :
    0 < p * (g + i - w * (X + i)) + (r - 1) * (X + i + k - j) := by
  have hD0 : 0 ≤ g + i - w * (X + i) := by linarith
  set T0 := p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k) with hT0
  have P1 : p * (g + i - w * (X + i)) + r * (X + i + k - j) =
      T0 + (1 - q) * (1 + w) * X + (r + p + q - 1) * i + r * (1 + w) * k := by
    rw [hT0]; linear_combination (-X) * hwp
  have t1 : 0 ≤ (1 - q) * (1 + w) * X := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hX.le
  have t2 : 0 ≤ (r + p + q - 1) * i := mul_nonneg (by linarith) hi
  have t3 : 0 ≤ r * (1 + w) * k := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hk
  have hP1 : 0 ≤ p * (g + i - w * (X + i)) + r * (X + i + k - j) := by rw [P1]; linarith
  have hpD : 0 ≤ p * (g + i - w * (X + i)) := mul_nonneg hp.le hD0
  by_contra hcon
  push Not at hcon
  have hid : r * (p * (g + i - w * (X + i)) + (r - 1) * (X + i + k - j)) =
      p * (g + i - w * (X + i)) + (r - 1) * (p * (g + i - w * (X + i)) + r * (X + i + k - j)) := by ring
  have hz1 : p * (g + i - w * (X + i)) = 0 := by
    linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ r - 1) hP1,
      mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ r) hcon, hr, hpD, hP1, hcon]
  have hz2 : p * (g + i - w * (X + i)) + r * (X + i + k - j) = 0 := by
    have : (r - 1) * (p * (g + i - w * (X + i)) + r * (X + i + k - j)) ≤ 0 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ r) hcon, hr, hpD,
        hcon]
    have h0 : (r - 1) * (p * (g + i - w * (X + i)) + r * (X + i + k - j)) = 0 :=
      le_antisymm this (mul_nonneg (by linarith) hP1)
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  rw [P1] at hz2
  have hT00 : T0 = 0 := by linarith
  have hq1 : q = 1 := by
    by_contra hne
    have : 0 < (1 - q) * (1 + w) * X :=
      mul_pos (mul_pos (by have := lt_of_le_of_ne hq hne; linarith) (by linarith)) hX
    linarith
  have hi0 : i = 0 := by
    by_contra hne
    have : 0 < (r + p + q - 1) * i := mul_pos (by linarith) (lt_of_le_of_ne hi (Ne.symm hne))
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have : 0 < r * (1 + w) * k := mul_pos (mul_pos (by linarith) (by linarith)) (lt_of_le_of_ne hk (Ne.symm hne))
    linarith
  subst hq1 hi0 hk0
  have hrw : r = w * p := by linarith
  have hgj : g = w * j := by
    rw [hT0] at hT00
    have : p * (g - w * j) = 0 := by
      subst hrw; linear_combination hT00
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hwY : w * Y ≤ j := by
    subst hrw
    have : p * (f * (w * Y - j)) ≤ 0 := by
      have e : p * (f * (w * Y - j)) = p * (d - 1) * g - p * f * j - w * p * (d - 1) * j + w * p * f * Y := by
        rw [hgj]; ring
      linarith only [hRN, e]
    have h2 : f * (w * Y - j) ≤ 0 := by
      by_contra hn; push Not at hn
      linarith only [mul_pos hp hn, this, hp, hn]
    by_contra hn; push Not at hn
    linarith only [mul_pos hf (sub_pos.2 hn), h2, hf, hn]
  have : g * Y ≤ j ^ 2 := by
    calc g * Y = j * (w * Y) := by rw [hgj]; ring
      _ ≤ j * j := mul_le_mul_of_nonneg_left hwY hj
      _ = j ^ 2 := by ring
  linarith

private theorem SE_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3, x 2 - x 0⟫ - ⟪x 6, x 2 - x 0⟫ =
      -(Yf x 3 0 * (gG x + gI x - omega3 x * (gX x + gI x)) +
        (Yf x 3 2 - 1) * (gX x + gI x + gK x - gJ x)) := by
  have hw := w_mul_p F
  have hxx := hxY F 3
  rw [← inner_sub_left]
  have e : x 3 - x 6 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + (Yf x 3 2 - 1) • (x 6 - x 1) := by
    have : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [this, hxx]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  rw [e, hE, me_expand]
  simp only [gG, gI, gX, gK, gJ]
  linear_combination (-(⟪x 2 - x 1, x 2 - x 1⟫ + -⟪x 0 - x 1, x 2 - x 1⟫)) * hw

private theorem RN_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3 - x 2, x 5 - x 0⟫ =
      Yf x 3 0 * (Yf x 5 0 - 1) * gG x - Yf x 3 0 * Yf x 5 1 * gI x - Yf x 3 0 * Yf x 5 2 * gJ x
      - (Yf x 3 1 - 1) * (Yf x 5 0 - 1) * gI x + (Yf x 3 1 - 1) * Yf x 5 1 * gX x
      - (Yf x 3 1 - 1) * Yf x 5 2 * gK x - Yf x 3 2 * (Yf x 5 0 - 1) * gJ x - Yf x 3 2 * Yf x 5 1 * gK x
      + Yf x 3 2 * Yf x 5 2 * gY x := by
  have e3 : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    have := hxY F 3
    have e2 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [e2, this]; module
  have e5 : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  rw [e3, e5]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, gG, gI, gX, gK, gJ, gY]
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  rw [c1, c2, c3]
  ring

/-- **`Surv48` on `H38Facts`** (no strict box): `S . E < 0` plus the `e5_P1` / `e5_P2` closers. -/
theorem surv48_h38 {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hF : H38Facts x F s t) : Wire60.Surv48 x F := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hnl := h38_hnl hF
  have hq := h38_hq hF
  have hr := h38_hr hF
  obtain ⟨h3r, -⟩ := A33Rows.rows hCR hr
  have hSE : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
    have hbox := hF.hD
    have g00 : Gm x 0 0 = gG x := rfl
    have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
    have g11 : Gm x 1 1 = gX x := rfl
    rw [g00, g01, g11] at hbox
    have hRN : ⟪x 3 - x 2, x 5 - x 0⟫ ≤ 0 := by
      rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, inner_sub_left]; linarith
    rw [RN_eq F] at hRN
    have := se_pure (g := gG x) (i := gI x) (j := gJ x) (k := gK x) (X := gX x) (Y := gY x)
      (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2) (w := omega3 x) (d := Yf x 5 0) (e := Yf x 5 1)
      (f := Yf x 5 2) (w_pos hCR) (p_pos F) (yf_pos' F 3 (by decide)).2.1 hq hr (w_mul_p F) (gI_nn hO) (gJ_nn hO)
      (gK_nn hO) (gX_pos F) (gGY_gt F) (by linarith) (hcrown_of F hF) (yf52_pos' F) hRN
    have e := SE_eq F
    linarith
  by_contra hn
  unfold Wire60.Surv48 at hn
  push Not at hn
  obtain ⟨h8, hn2⟩ := hn
  apply hnl
  rcases lt_or_ge ⟪x 6, x 2 - x 0⟫ ⟪x 1, x 2 - x 0⟫ with h61 | h16
  · exact C2Up025.e5_P1 F h8 hSE h61 hF.e52
  · exact C2Up025.e5_P2 F h8 (hn2 h16) hSE (C2Up025.z0_lt_z1_e F hO)





















/-! ## 5. `Orth235` -/



-- from A36b.jge_of_a_lt_one
theorem jge_of_a_lt_one_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
    (ha : Yf x 4 0 < 1) (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  by_contra hJ
  push Not at hJ
  have hs : Wire60.Surv48 x F := surv48_h38 F hF
  have hO1 : OB1 x := (h38_dom hF).1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rcases hs with h | ⟨h1, -⟩
  · exact absurd h (not_le.2 hJ)
  obtain ⟨-, hb, hc⟩ := yf_pos' F 4 (by decide)
  have hjk : 0 ≤ gJ x - gK x := by
    have e : ⟪x 6 - x 1, x 2 - x 0⟫ = gJ x - gK x := by
      have e1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      rw [e1, inner_sub_right]
      have c1 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
      have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
      simp only [gJ, gK]; linarith
    rw [← e, inner_sub_left]; linarith
  have hM : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    have := hxY F 4
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, this]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have hME' : ⟪x 4 - x 0, x 2 - x 0⟫ = -(Yf x 4 0 - 1) * (gG x + gI x) + Yf x 4 1 * (gX x + gI x) +
      Yf x 4 2 * (gJ x - gK x) := by
    rw [hM, hE, me_expand]
    simp only [gG, gI, gJ, gX, gK]
    ring
  have hg : 0 < gG x := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hi := gI_nn hO1
  have hX := gX_pos F
  rw [hME'] at hME
  linarith only [mul_pos (sub_pos.2 ha) (show 0 < gG x + gI x by linarith),
    mul_pos hb (show 0 < gX x + gI x by linarith), mul_nonneg hc.le hjk, hg, hi, hME, ha, hb,
    hX, hc, hjk]

-- from A36b.redD_split
private theorem redD_split_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hD : RedD x F t) : RedA x ∨ RedD3 x F t := by
  by_cases h5 : R5 x < 1
  · right
    refine ⟨hD, h5, ?_⟩
    rcases (h38_hq hF).lt_or_eq with hq | hq
    · by_cases hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫
      · exact Or.inr (Or.inl (fac3_orth F hF hO h5 hq hD.1 hD.2.1 hD.2.2 hJ))
      · have hs : Wire60.Surv48 x F := surv48_h38 F hF
        rcases hs with h | h
        · exact absurd h hJ
        · exact Or.inr (Or.inr ⟨not_le.1 hJ, h⟩)
    · exact Or.inl hq
  · exact Or.inl (not_lt.1 h5)

/-! ## `SubC` and the reduction (10) on `H38Facts` -/


/-- A30 (10) on `H38Facts` without the `chi` disjunct (`SubA` is replaced by `f2H_neg`). -/
private theorem open38_reduce_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    1 ≤ R5 x ∨
      (Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x ∧ Fv F 6 (Hh x) ≤ 0) ∨
      (1 ≤ t ∧ Fv F 3 (Hh x) = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) := by
  by_cases h5 : 1 ≤ R5 x
  · exact Or.inl h5
  push Not at h5
  have hI := In1_Hh F hF h5
  have hF2 := f2H_neg F hF hO
  by_cases hF6 : Fv F 6 (Hh x) ≤ 0
  · obtain ⟨a, b, c, d⟩ := subB_holds' F hF h5 hF6
    exact Or.inr (Or.inl ⟨a, b, c, d, hF6⟩)
  push Not at hF6
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hHe := Hh_eq hd
  have hH1 := Hh_lt_one F hF
  have hge : 0 ≤ Fv F 3 (Hh x) := by
    by_contra hn
    push Not at hn
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0} :=
      (In1_open x).inter (((isOpen_lt (Fv_cont F 2) continuous_const)).inter
        (isOpen_lt (Fv_cont F 3) continuous_const))
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0) := hS.mem_nhds ⟨hI, hF2, hn⟩
    have ev : ∀ᶠ h in 𝓝[>] (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0) ∧ Hh x < h :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    obtain ⟨h, ⟨h1, h2, h3⟩, h4⟩ := ev.exists
    exact absurd (stmt6 F hF h1 h4 h2).1 (not_le.2 h3)
  have hle : Fv F 3 (Hh x) ≤ 0 := by
    by_contra hn
    push Not at hn
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2} :=
      (In1_open x).inter (((isOpen_lt (Fv_cont F 2) continuous_const)).inter
        ((isOpen_lt continuous_const (Fv_cont F 6)).inter ((isOpen_lt continuous_const (Fv_cont F 3)).inter
          (isOpen_lt continuous_id (by fun_prop)))))
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) := hS.mem_nhds ⟨hI, hF2, hF6, hn, by linarith⟩
    have ev : ∀ᶠ h in 𝓝[<] (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) ∧ h < Hh x :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    obtain ⟨h, ⟨h1, h2, h3, h4, h5'⟩, h6⟩ := ev.exists
    exact absurd (stmt7 F hF h1 h6 h2 h3 h5') (not_le.2 h4)
  have h3 : Fv F 3 (Hh x) = 0 := le_antisymm hle hge
  obtain ⟨c1, c2⟩ := subC F hF hO h5 hF2 hF6 h3
  exact Or.inr (Or.inr ⟨c1, h3, c2⟩)


private theorem open38_reduce_v2_w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    RedA x ∨ RedC2 x F ∨ RedD x F t := by
  rcases open38_reduce_w F hF hO with h | h | h
  · exact Or.inl h
  · by_cases h5 : R5 x < 1
    · exact Or.inr (Or.inl (redC2_of F hF h h5))
    · exact Or.inl (not_lt.1 h5)
  · exact Or.inr (Or.inr h)

/-! ## the residue -/

/-- `Open38Res3` with `B17Facts` replaced by `H38Facts` (same disjunct structure). -/
def H38Res (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0)) ∧
      (RedA x ∨ RedC2 x F ∨ RedD3 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫) ∧ (RedA x ∨ RedD3 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) ∧
    (RedA x ∨ RedD3 x F t)))

/-- **The residue on `H38Facts`** (ports `open38Res_of`, `open38Res'_of`, `open38Res2_of`, `open38Res3_of`). -/
theorem h38Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) :
    H38Res x F s t := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  obtain ⟨h3, h6⟩ := A33Rows.rows hCR (h38_hr hF)
  refine ⟨hF, hO, h3, h6, ?_⟩
  have hred := open38_reduce_v2_w F hF hO
  have key : RedD x F t → RedA x ∨ RedD3 x F t := redD_split_w F hF hO
  have hredD : RedA x ∨ RedD3 x F t → RedA x ∨ RedD3 x F t := id
  have hA := open38_a33_h F hF hO
  rcases hA with h1 | h1 | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hqe⟩ | ⟨ht, hy, hpd, hq1, he1⟩
  · refine Or.inl ⟨Or.inl h1, ?_⟩
    rcases hred with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · rcases key r with r' | r'
      · exact Or.inl r'
      · exact Or.inr (Or.inr r')
  · refine Or.inl ⟨Or.inr h1, ?_⟩
    rcases hred with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · rcases key r with r' | r'
      · exact Or.inl r'
      · exact Or.inr (Or.inr r')
  · exact absurd (caseC_close_h F hF hO hy hpd hqe) hnl
  · -- case D
    have hB : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ := by
      by_contra hB
      push Not at hB
      exact hnl (caseDE_close_h F hF ht hO hy hpd hqe.le hB (fun _ => Or.inl hqe))
    refine Or.inr (Or.inl ⟨⟨ht, hy, hpd, hqe, hB⟩, ?_⟩)
    rcases hred with r | r | r
    · exact Or.inl r
    · exact absurd (redC2_pd_false F r hpd) id
    · exact key r
  · -- case E
    have hres : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0) := by
      by_contra hres
      push Not at hres
      exact hnl (caseDE_close_h F hF ht hO hy hpd (by linarith) hres.1
        (fun _ => Or.inr (fun hh => by
          have := hres.2 hh.1; exact absurd hh.2 this)))
    refine Or.inr (Or.inr ⟨⟨ht, hy, hpd, hq1, he1, hres⟩, ?_⟩)
    rcases hred with r | r | r
    · exact Or.inl r
    · exact absurd (redC2_pd_false F r hpd) id
    · exact key r

/-- the B17 residue implies the H38 residue (strict half: one leaf `H38Res → False`). -/
theorem h38Res_of_res3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : A36b.Open38Res3 x F s t) : H38Res x F s t := by
  obtain ⟨hF, hO, h3, h6, hc⟩ := h
  exact ⟨h38_of_b17 hF, hO, h3, h6, hc⟩

/-- crown provider without the `a <= 1` / `b2 > 0` split (`A38b.b2_pos_gen`). -/
theorem h38_of_crown_gen {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hk3 : 0 < ⟪F.N 3, bE9 x⟫) :
    H38Facts x F s t :=
  h38_of_crown_b2 hCR hRN hr (Minimality.A38b.b2_pos_gen hCR hRN hr hk3)

/-- name used by `Lem256`, `PgRest` -/
alias orth235_of_w := Minimality.A36b.orth235_of

end Minimality.H38b
