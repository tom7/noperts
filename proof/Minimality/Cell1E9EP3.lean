import Minimality.Cell1E9EP2
import Minimality.SideAWire
import Minimality.Type24SplitFamily
import Minimality.Type24HoleAtlas

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E9EP Minimality.Cell1E9EP2

namespace Minimality.Cell1E9EP3

variable {x : Fin 7 → ℝ³}

/-- `z* = F1a / Dd` -/
noncomputable def Zs (x : Fin 7 → ℝ³) : ℝ := F1a x / Dd x
/-- the E9' view `w'(G) = (1, o3 - z*, z*)` -/
noncomputable def Wb (x : Fin 7 → ℝ³) : ℝ³ := capView x 1 (omega3 x - Zs x) (Zs x)
/-- the view tilted up in `z`: `(1, o3 - z*, z* + eps)` -/
noncomputable def Wt (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := capView x 1 (omega3 x - Zs x) (Zs x + ε)
/-- rim test at the base view -/
noncomputable def crB (x : Fin 7 → ℝ³) (A B m : Fin 7) : ℝ := crO x 1 (omega3 x - Zs x) (Zs x) A B m

theorem Wt_eq (ε : ℝ) : Wt x ε = Wb x + ε • (x 6 - x 1) := by
  simp only [Wt, Wb, capView]; module

theorem Wt_zero : Wt x 0 = Wb x := by simp [Wt, Wb]

theorem inner_Wt (y : ℝ³) (ε : ℝ) : ⟪y, Wt x ε⟫ = ⟪y, Wb x⟫ + ε * ⟪y, x 6 - x 1⟫ := by
  rw [Wt_eq, inner_add_right, real_inner_smul_right]

theorem ev_pos_W (y : ℝ³) (h : 0 < ⟪y, Wb x⟫) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, Wt x ε⟫ := by
  filter_upwards [ev_pos_aff _ ⟪y, x 6 - x 1⟫ h] with ε hε
  rw [inner_Wt]; exact hε

theorem ev_neg_W (y : ℝ³) (h : ⟪y, Wb x⟫ < 0) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪y, Wt x ε⟫ < 0 := by
  filter_upwards [ev_pos_aff (-⟪y, Wb x⟫) (-⟪y, x 6 - x 1⟫) (by linarith)] with ε hε
  rw [inner_Wt]; linarith

theorem ev_abs_lt' (a0 a1 b0 b1 : ℝ) (h : |a0| < |b0|) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |a0 + ε * a1| < |b0 + ε * b1| := by
  have hc : Continuous (fun ε : ℝ => |b0 + ε * b1| - |a0 + ε * a1|) := by fun_prop
  have h0 : 0 < (fun ε : ℝ => |b0 + ε * b1| - |a0 + ε * a1|) 0 := by simp; linarith
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds h0))] with ε hε
  have hε' : 0 < |b0 + ε * b1| - |a0 + ε * a1| := hε
  linarith

theorem crO_tilt (x : Fin 7 → ℝ³) (ε : ℝ) (A B m : Fin 7) :
    crO x 1 (omega3 x - Zs x) (Zs x + ε) A B m = crB x A B m + ε * crO x 0 0 1 A B m := by
  simp only [crB, crO, cr, crimF, cd3]; ring

theorem crB_mul (hD : 0 < Dd x) (A B m : Fin 7) : crB x A B m * Dd x = crow x A B m := by
  have hZ : F1a x / Dd x * Dd x = F1a x := div_mul_cancel₀ _ hD.ne'
  unfold crB crO Zs crow
  rw [cr_Z]
  linear_combination (cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 0 (-1) 1 A B m) * hZ

theorem crB_pos (hD : 0 < Dd x) {A B m : Fin 7} (h : 0 < crow x A B m) : 0 < crB x A B m := by
  have := crB_mul hD A B m
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (neg_nonneg.2 hc) hD.le]

theorem crB_neg (hD : 0 < Dd x) {A B m : Fin 7} (h : crow x A B m < 0) : crB x A B m < 0 := by
  have := crB_mul hD A B m
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hc hD.le]

/-! ### facet formulas -/

theorem facet025_eq (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) :
    oblX6 x 5 * ⟪F.N 2, capView x w0 w1 w2⟫ = -F.f 2 (x 1) * crO x w0 w1 w2 0 2 5 := by
  have hz0 := F.zero 2 0 (by decide)
  have hz2 := F.zero 2 2 (by decide)
  have hz5 := F.zero 2 5 (by decide)
  have ev := T24.M4.fac_eval F 2 5
  have i0 := F.inner_sub 2 0 1
  have i2 := F.inner_sub 2 2 1
  have i6 := F.inner_sub 2 6 1
  have ex : ⟪F.N 2, capView x w0 w1 w2⟫ =
      w0 * ⟪F.N 2, x 0 - x 1⟫ + w1 * ⟪F.N 2, x 2 - x 1⟫ + w2 * ⟪F.N 2, x 6 - x 1⟫ := by
    simp only [capView, inner_add_right, real_inner_smul_right]
  rw [ex, i0, i2, i6, hz0, hz2]
  rw [hz5, hz0, hz2] at ev
  simp only [crO, cr, crimF, cd3, xi0, xi1, xi2]
  simp
  linear_combination (-w2) * ev

theorem facet346_eq (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) :
    (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4) * ⟪F.N 8, capView x w0 w1 w2⟫ =
      F.f 8 (x 1) * crO x w0 w1 w2 6 4 3 := by
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [T24.Belt.inner_cap, F.zero 8 6 (by decide)]
  simp only [crO, cr, crimF, cd3, xi0, xi1, xi2]
  simp
  linear_combination (-w0 * oblX2 x 4 + w1 * oblX0 x 4) * e3 - (-w0 * oblX2 x 3 + w1 * oblX0 x 3) * e4

theorem n0_W (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (h2 : 0 < w2) :
    ⟪F.N 0, capView x w0 w1 w2⟫ < 0 := by
  rw [T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  nlinarith [mul_pos h2 (neg_pos.2 (F.neg 0 6 (by decide)))]

theorem n0_W' (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (h2 : 0 ≤ w2) :
    ⟪F.N 0, capView x w0 w1 w2⟫ ≤ 0 := by
  rw [T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  nlinarith [mul_nonneg h2 (neg_nonneg.2 (F.neg 0 6 (by decide)).le)]

theorem n1_W (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (h1 : 0 < w1) :
    ⟪F.N 1, capView x w0 w1 w2⟫ < 0 := by
  rw [T24.Belt.inner_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  nlinarith [mul_pos h1 (neg_pos.2 (F.neg 1 2 (by decide)))]

theorem n5_W (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (h0 : 0 < w0) :
    ⟪F.N 5, capView x w0 w1 w2⟫ < 0 := by
  rw [T24.Belt.inner_cap, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  nlinarith [mul_pos h0 (neg_pos.2 (F.neg 5 0 (by decide)))]

theorem n7_W (F : S0xFac 9 s0x_S24 x) (w1 w2 : ℝ) :
    ⟪F.N 7, capView x 1 w1 w2⟫ = (-F.f 7 (x 1)) * (w1 + w2 - omega3 x) := by
  have := T24.Belt.f7_rel F
  rw [T24.Belt.inner_cap, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  linear_combination this

/-- context facts on a `CbarIn` point -/
theorem ctx (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) :
    0 < omega3 x ∧ 0 < oblX2 x 4 ∧ 0 < oblX0 x 3 ∧ 0 < oblX0 x 4 + oblX6 x 4 - 1 ∧
      oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x ∧
      oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := T24.M4.type24OfFac F
  have ho3 : 0 < omega3 x := hC.1
  have ho4 : 0 < omega4 x := hC.2.1
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hp3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; field_simp
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by rw [← hw4]; exact mul_pos ho4 hb
  have h236 : oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x := by
    have ev := T24.M4.fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have := F.neg 7 4 (by decide)
    have := F.neg 7 1 (by decide)
    have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + oblX0 x 4 * omega3 x - oblX2 x 4 - oblX6 x 4) := by
      rw [ev]; ring
    nlinarith
  exact ⟨ho3, hb, hp3, hac, h236, hw⟩

/-- `0 < F1a` from the T5 row `025 -`. -/
theorem F1a_pos_of_T5 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (r2 : crow x 0 2 5 < 0) : 0 < F1a x := by
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, _⟩ := ctx F hC
  have hf5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ho5 : 0 < omega5 x := hC.2.2.1
  have hw5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; exact div_mul_cancel₀ _ hf5.ne'
  have hs : 0 < oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := by nlinarith [mul_pos ho5 hf5]
  rw [crow_T5] at r2
  by_contra hF; push Not at hF
  nlinarith [mul_pos (mul_pos hf5 (by linarith : 0 < 1 + omega3 x)) hD, mul_nonneg hs.le (neg_nonneg.2 hF)]

/-- `|h_2| > |h_0|` is dead for `c ≤ 1` (the identity `h2 - h0 = (1-c)(1+o3) + z (a+b+c-1)` and `z > 0`). -/
theorem h20_dead (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (r2 : crow x 0 2 5 < 0) (hc : oblX6 x 4 ≤ 1) : crB x 6 4 0 < crB x 6 4 2 := by
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  have hF := F1a_pos_of_T5 F h hD r2
  have hZ : 0 < Zs x := div_pos hF hD
  have e0 : crB x 6 4 0 = (omega3 x - Zs x) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (1 + Zs x) :=
    v640 _ _ _ _ _ _ _ _ _ _ _
  have e2 : crB x 6 4 2 = oblX0 x 4 * omega3 x - (oblX2 x 4 + oblX6 x 4 - 1) :=
    v642 _ _ _ _ _ _ _ _ _ _ _
  rw [e0, e2]
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ 1 + omega3 x),
    mul_pos hZ (by linarith : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 + 0 + 0 + 0 * 1) ]

def rim5 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def U5 : Finset (Fin 9) := {3, 6, 7, 8}
theorem rim5_inj : Function.Injective rim5 := by decide
theorem rim5_cyc : S0xCycUD s0x_S24 rim5 U5 (Finset.univ \ U5) := by decide

def U4 : Finset (Fin 9) := {3, 4, 6, 7, 8}
theorem lab0625_inj : Function.Injective lab0625 := by decide
theorem lab0625_cyc : S0xCycUD s0x_S24 lab0625 U4 (Finset.univ \ U4) := by decide

theorem cell5 (F : S0xFac 9 s0x_S24 x) (w : ℝ³)
    (n0 : ⟪F.N 0, w⟫ < 0) (n1 : ⟪F.N 1, w⟫ < 0) (n2 : ⟪F.N 2, w⟫ < 0) (n3 : 0 < ⟪F.N 3, w⟫)
    (n4 : ⟪F.N 4, w⟫ < 0) (n5 : ⟪F.N 5, w⟫ < 0) (n6 : 0 < ⟪F.N 6, w⟫) (n7 : 0 < ⟪F.N 7, w⟫)
    (n8 : 0 < ⟪F.N 8, w⟫) : CellAt F U5 (Finset.univ \ U5) w := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have : t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem cell4 (F : S0xFac 9 s0x_S24 x) (w : ℝ³)
    (n0 : ⟪F.N 0, w⟫ < 0) (n1 : ⟪F.N 1, w⟫ < 0) (n2 : ⟪F.N 2, w⟫ < 0) (n3 : 0 < ⟪F.N 3, w⟫)
    (n4 : 0 < ⟪F.N 4, w⟫) (n5 : ⟪F.N 5, w⟫ < 0) (n6 : 0 < ⟪F.N 6, w⟫) (n7 : 0 < ⟪F.N 7, w⟫)
    (n8 : 0 < ⟪F.N 8, w⟫) : CellAt F U4 (Finset.univ \ U4) w := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have : t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem cell4le (F : S0xFac 9 s0x_S24 x) (w : ℝ³)
    (n0 : ⟪F.N 0, w⟫ ≤ 0) (n1 : ⟪F.N 1, w⟫ ≤ 0) (n2 : ⟪F.N 2, w⟫ ≤ 0) (n3 : 0 ≤ ⟪F.N 3, w⟫)
    (n4 : 0 ≤ ⟪F.N 4, w⟫) (n5 : ⟪F.N 5, w⟫ ≤ 0) (n6 : 0 ≤ ⟪F.N 6, w⟫) (n7 : 0 ≤ ⟪F.N 7, w⟫)
    (n8 : 0 ≤ ⟪F.N 8, w⟫) : CellLe F U4 (Finset.univ \ U4) w := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have : t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl <;> assumption

/-- facet `346` at the base view: positive when `crow 6 4 3 > 0` and `D8 < 0`. -/
theorem n8_base (F : S0xFac 9 s0x_S24 x) (hD : 0 < Dd x)
    (hD8 : oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4 < 0) (r6 : 0 < crow x 6 4 3)
    (w : ℝ³) (hw : w = Wb x) : 0 < ⟪F.N 8, w⟫ := by
  subst hw
  have e := facet346_eq F 1 (omega3 x - Zs x) (Zs x)
  have q := crB_pos hD r6
  have hf := F.neg 8 1 (by decide)
  have : 0 < -F.f 8 (x 1) * crB x 6 4 3 := mul_pos (by linarith) q
  by_contra hn; push Not at hn
  have h1 : (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4) * ⟪F.N 8, Wb x⟫ ≥ 0 :=
    mul_nonneg_of_nonpos_of_nonpos hD8.le hn
  have h2 : F.f 8 (x 1) * crB x 6 4 3 < 0 := by nlinarith
  have : (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4) * ⟪F.N 8, Wb x⟫ = F.f 8 (x 1) * crB x 6 4 3 := e
  linarith

theorem n2_base (F : S0xFac 9 s0x_S24 x) (hD : 0 < Dd x) (r2 : crow x 0 2 5 < 0) :
    ⟪F.N 2, Wb x⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have e := facet025_eq F 1 (omega3 x - Zs x) (Zs x)
  have q := crB_neg hD r2
  have hf5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hf := F.neg 2 1 (by decide)
  have e' : oblX6 x 5 * ⟪F.N 2, Wb x⟫ = -F.f 2 (x 1) * crB x 0 2 5 := e
  have : -F.f 2 (x 1) * crB x 0 2 5 < 0 := mul_neg_of_pos_of_neg (by linarith) q
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hf5.le hn]

theorem z20 (hD : 0 < Dd x) : ⟪x 0 - x 2, Wt x 0⟫ = 0 ∧ ∀ ε, ⟪x 0 - x 2, Wt x ε⟫ = ε * (h12 x - h02 x) := by
  have hZ' : Zs x * Dd x = F1a x := div_mul_cancel₀ _ hD.ne'
  have hu02 : x 0 - x 2 = (1:ℝ) • (x 0 - x 1) + (-1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have z02 : ∀ ε, ⟪x 0 - x 2, Wt x ε⟫ = ε * (h12 x - h02 x) := fun ε => by
    unfold Wt; rw [depth_of_coords hu02]
    unfold F1a Dd at hZ'; linear_combination hZ'
  exact ⟨by rw [z02]; ring, z02⟩

set_option maxHeartbeats 1000000 in
/-- **Target 1.**  Strict 5-rim `0-5-2-6-4` (046 negative `z* < z_V2`, 025 negative `z* > z_T5`), base `6 -> 4`,
apex `2`, `sigma = -1`: the view `(1, o3 - z*, z* + eps)` closes unless one of the five rows holds. -/
theorem e9pep_fail5_gen (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hr3 : oblX6 x 3 < 1)
    (hD8 : oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4 < 0)
    (r1 : 0 < crow x 6 4 0) (r2 : crow x 0 2 5 < 0)
    (k3 : 0 < ⟪F.N 3, Wb x⟫) (k6 : 0 < ⟪F.N 6, Wb x⟫) :
    ⟪x 4, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨
      |crB x 6 4 2| ≤ |crB x 6 4 5| ∨ |crB x 6 4 2| ≤ |crB x 6 4 0| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c40, c50, c06, c25, c20⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  have hZ0 : 0 ≤ Zs x := div_nonneg h9pa hD.le
  have q0 : 0 < crB x 6 4 0 := crB_pos hD r1
  have q0v : crB x 6 4 0 = (omega3 x - Zs x) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (1 + Zs x) :=
    v640 _ _ _ _ _ _ _ _ _ _ _
  have hOZ : 0 < omega3 x - Zs x := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hac.le, mul_nonneg hb.le hZ0]
  have r6 : 0 < crow x 6 4 3 := SideAWire.C6b_pos x hw hp3 hr3 h236 hD h9pa
  have N2b := n2_base F hD r2
  have N4b : ⟪F.N 4, Wb x⟫ < 0 := facet046_neg_of_V2 F 1 (omega3 x - Zs x) (Zs x) q0
  have N8b := n8_base F hD hD8 r6 (Wb x) rfl
  obtain ⟨z0e, z0t⟩ := z20 hD
  have z20' : ⟪x 2, Wb x⟫ = ⟪x 0, Wb x⟫ := by
    rw [Wt_zero, inner_sub_left] at z0e; linarith
  have e2 := ev_neg_W (x := x) (F.N 2) N2b
  have e3 := ev_pos_W (x := x) (F.N 3) k3
  have e4 := ev_neg_W (x := x) (F.N 4) N4b
  have e6 := ev_pos_W (x := x) (F.N 6) k6
  have e8 := ev_pos_W (x := x) (F.N 8) N8b
  have g4 := ev_pos_W (x := x) (x 4 - x 2) (by rw [inner_sub_left]; linarith)
  have g5 := ev_pos_W (x := x) (x 5 - x 2) (by rw [inner_sub_left]; linarith)
  have g6 := ev_neg_W (x := x) (x 6 - x 2) (by rw [inner_sub_left]; linarith)
  have a0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |crO x 1 (omega3 x - Zs x) (Zs x + ε) 6 4 0| <
      |crO x 1 (omega3 x - Zs x) (Zs x + ε) 6 4 2| := by
    filter_upwards [ev_abs_lt' (crB x 6 4 0) (crO x 0 0 1 6 4 0) (crB x 6 4 2) (crO x 0 0 1 6 4 2) c20]
      with ε hε
    rw [crO_tilt, crO_tilt]; exact hε
  have a5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |crO x 1 (omega3 x - Zs x) (Zs x + ε) 6 4 5| <
      |crO x 1 (omega3 x - Zs x) (Zs x + ε) 6 4 2| := by
    filter_upwards [ev_abs_lt' (crB x 6 4 5) (crO x 0 0 1 6 4 5) (crB x 6 4 2) (crO x 0 0 1 6 4 2) c25]
      with ε hε
    rw [crO_tilt, crO_tilt]; exact hε
  obtain ⟨ε, hε2, hε3, hε4, hε6, hε8, hg4, hg5, hg6, ha0, ha5, hε0⟩ :=
    (e2.and (e3.and (e4.and (e6.and (e8.and (g4.and (g5.and (g6.and (a0.and (a5.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ)))))))))))).exists
  have hε : 0 < ε := hε0
  have hZε : 0 < Zs x + ε := by linarith
  have n0 := n0_W F 1 (omega3 x - Zs x) (Zs x + ε) hZε
  have n1 := n1_W F 1 (omega3 x - Zs x) (Zs x + ε) hOZ
  have n5 := n5_W F 1 (omega3 x - Zs x) (Zs x + ε) one_pos
  have n7 : 0 < ⟪F.N 7, Wt x ε⟫ := by
    show 0 < ⟪F.N 7, capView x 1 (omega3 x - Zs x) (Zs x + ε)⟫
    rw [n7_W]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 7 1 (by decide)))]
  have hcell := cell5 F (Wt x ε) n0 n1 hε2 hε3 hε4 n5 hε6 n7 hε8
  have hcov : ∀ t : Fin 9, t ∈ U5 ∨ t ∈ (Finset.univ \ U5) := by
    intro t; by_cases ht : t ∈ U5 <;> simp [ht]
  have hdet : ∀ m : Fin 7, Split.det3 (x m - x 6) (x 4 - x 6) (Wt x ε) =
      -(det24 x * crO x 1 (omega3 x - Zs x) (Zs x + ε) 6 4 m) := by
    intro m
    rw [Split.det3_eq_minimality, Minimality.det3_swap, ← Split.det3_eq_minimality]
    have := det_crO F 6 4 m 1 (omega3 x - Zs x) (Zs x + ε)
    unfold Wt; rw [this]
  have hdpos : 0 < |det24 x| := abs_pos.2 T.det_ne
  have hsub : ∀ a b : Fin 7, ⟪x a, Wt x ε⟫ - ⟪x b, Wt x ε⟫ = ⟪x a - x b, Wt x ε⟫ := by
    intro a b; rw [inner_sub_left]
  have hz02 : 0 < ⟪x 0, Wt x ε⟫ - ⟪x 2, Wt x ε⟫ := by
    rw [hsub, z0t]; exact mul_pos hε (by linarith)
  refine T24.SF.holeLeaf_not_oc_cell F h (by norm_num) rim5 rim5_inj hcov rim5_cyc hcell
    (a := 3) (cc := 2) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj1 hj2 hj5
    have : j = 0 ∨ j = 1 := by revert hj1 hj2 hj5; revert j; decide
    rcases this with rfl | rfl
    · show |Split.det3 (x 0 - x 6) (x 4 - x 6) (Wt x ε)| < |Split.det3 (x 2 - x 6) (x 4 - x 6) (Wt x ε)|
      rw [hdet, hdet, abs_neg, abs_neg, abs_mul, abs_mul]
      exact mul_lt_mul_of_pos_left ha0 hdpos
    · show |Split.det3 (x 5 - x 6) (x 4 - x 6) (Wt x ε)| < |Split.det3 (x 2 - x 6) (x 4 - x 6) (Wt x ε)|
      rw [hdet, hdet, abs_neg, abs_neg, abs_mul, abs_mul]
      exact mul_lt_mul_of_pos_left ha5 hdpos
  · intro j hj
    have : j = 4 ∨ j = 0 ∨ j = 1 := by revert hj; revert j; decide
    rcases this with rfl | rfl | rfl
    · show (-1:ℝ) * (⟪x 4, Wt x ε⟫ - ⟪x 2, Wt x ε⟫) < 0
      have := hsub 4 2; linarith
    · show (-1:ℝ) * (⟪x 0, Wt x ε⟫ - ⟪x 2, Wt x ε⟫) < 0
      linarith
    · show (-1:ℝ) * (⟪x 5, Wt x ε⟫ - ⟪x 2, Wt x ε⟫) < 0
      have := hsub 5 2; linarith
  · intro j hj
    have : j = 3 := by revert hj; revert j; decide
    subst this
    show 0 < (-1:ℝ) * (⟪x 6, Wt x ε⟫ - ⟪x 2, Wt x ε⟫)
    have := hsub 6 2; linarith

/-- **Target 1, packaged.**  For `c = oblX6 x 4 <= 1` the `|h2| <= |h0|` row is dead. -/
theorem e9pep_fail5 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hr3 : oblX6 x 3 < 1) (hc : oblX6 x 4 ≤ 1)
    (hD8 : oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4 < 0)
    (r1 : 0 < crow x 6 4 0) (r2 : crow x 0 2 5 < 0)
    (k3 : 0 < ⟪F.N 3, Wb x⟫) (k6 : 0 < ⟪F.N 6, Wb x⟫) :
    ⟪x 4, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨
      |crB x 6 4 2| ≤ |crB x 6 4 5| := by
  have hd := h20_dead F h hD r2 hc
  have q0 : 0 < crB x 6 4 0 := crB_pos hD r1
  rcases e9pep_fail5_gen F h hD h9pa hM3 hr3 hD8 r1 r2 k3 k6 with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))
  · rw [abs_of_pos q0, abs_of_pos (q0.trans hd)] at h1; linarith

/-! ### Target 2 -/

theorem robUni4_tie {z : ZMod 4 → ℝ} (h1 : z 1 < z 0) (h2 : z 1 < z 2) (h3 : z 0 < z 3) (h4 : z 2 < z 3) :
    RobUni z := by
  intro B b c d hb hbc hcd hd
  have e1 : b = 1 := by omega
  have e2 : c = 2 := by omega
  have e3 : d = 3 := by omega
  subst e1 e2 e3
  rintro ⟨u1, u2, u3, u4⟩
  rcases (by decide : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3) B with rfl | rfl | rfl | rfl
  · change z 3 ≤ z 0 at u3; linarith
  · change z 2 ≤ z 1 at u1; linarith
  · change z 3 ≤ z 2 at u1; linarith
  · change z 0 ≤ z 1 at u2; linarith

set_option maxHeartbeats 1000000 in
/-- **Target 2.**  `046` positive (`z* > z_V2`), `025` negative: 4-rim `0-6-2-5`, `z0 = z2`: `RobUni` when
`z6 < z0 < z5` closes by `closedCell_lexAny`.  Failure: `z6 >= z0` or `z5 <= z0`. -/
theorem e9pep_fail4b (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hr3 : oblX6 x 3 < 1)
    (hD8 : oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4 < 0)
    (hZo : Zs x < omega3 x)
    (r1 : crow x 6 4 0 < 0) (r2 : crow x 0 2 5 < 0)
    (k3 : 0 < ⟪F.N 3, Wb x⟫) (k6 : 0 < ⟪F.N 6, Wb x⟫) :
    ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c06, c50⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  have hZ0 : 0 ≤ Zs x := div_nonneg h9pa hD.le
  have hOZ : 0 < omega3 x - Zs x := by linarith
  have r6 : 0 < crow x 6 4 3 := SideAWire.C6b_pos x hw hp3 hr3 h236 hD h9pa
  have N2b := n2_base F hD r2
  have N8b := n8_base F hD hD8 r6 (Wb x) rfl
  have N4b : 0 < ⟪F.N 4, Wb x⟫ := by
    have e := facet046_eq F 1 (omega3 x - Zs x) (Zs x)
    have q := crB_neg hD r1
    have hf := F.neg 4 1 (by decide)
    have e' : oblX2 x 4 * ⟪F.N 4, Wb x⟫ = F.f 4 (x 1) * crB x 6 4 0 := e
    have : 0 < F.f 4 (x 1) * crB x 6 4 0 := mul_pos_of_neg_of_neg hf q
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hb.le (neg_nonneg.2 hn)]
  obtain ⟨z0e, z0t⟩ := z20 hD
  have z20' : ⟪x 2, Wb x⟫ = ⟪x 0, Wb x⟫ := by
    rw [Wt_zero, inner_sub_left] at z0e; linarith
  have e3 := ev_pos_W (x := x) (F.N 3) k3
  have e4 := ev_pos_W (x := x) (F.N 4) N4b
  have e6 := ev_pos_W (x := x) (F.N 6) k6
  have e8 := ev_pos_W (x := x) (F.N 8) N8b
  have e2 := ev_neg_W (x := x) (F.N 2) N2b
  obtain ⟨ε, hε3, hε4, hε6, hε8, hε2, hε0⟩ :=
    (e3.and (e4.and (e6.and (e8.and (e2.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))).exists
  have hε : 0 < ε := hε0
  have hZε : 0 < Zs x + ε := by linarith
  have n0 := n0_W F 1 (omega3 x - Zs x) (Zs x + ε) hZε
  have n1 := n1_W F 1 (omega3 x - Zs x) (Zs x + ε) hOZ
  have n5 := n5_W F 1 (omega3 x - Zs x) (Zs x + ε) one_pos
  have n7 : 0 < ⟪F.N 7, Wt x ε⟫ := by
    show 0 < ⟪F.N 7, capView x 1 (omega3 x - Zs x) (Zs x + ε)⟫
    rw [n7_W]
    nlinarith [mul_pos hε (neg_pos.2 (F.neg 7 1 (by decide)))]
  have hcell := cell4 F (Wt x ε) n0 n1 hε2 hε3 hε4 n5 hε6 n7 hε8
  have b0 : ⟪F.N 0, Wb x⟫ ≤ 0 := n0_W' F 1 (omega3 x - Zs x) (Zs x) hZ0
  have b1 : ⟪F.N 1, Wb x⟫ < 0 := n1_W F 1 (omega3 x - Zs x) (Zs x) hOZ
  have b5 : ⟪F.N 5, Wb x⟫ < 0 := n5_W F 1 (omega3 x - Zs x) (Zs x) one_pos
  have b7 : 0 ≤ ⟪F.N 7, Wb x⟫ := by
    show 0 ≤ ⟪F.N 7, capView x 1 (omega3 x - Zs x) (Zs x)⟫
    rw [n7_W]; nlinarith [F.neg 7 1 (by decide)]
  have hle := cell4le F (Wb x) b0 b1.le N2b.le k3.le N4b.le b5.le k6.le b7 N8b.le
  have hR : RobUni (fun i : ZMod 4 => ⟪x (lab0625 i), Wb x⟫) := by
    refine robUni4_tie ?_ ?_ ?_ ?_
    · show ⟪x 6, Wb x⟫ < ⟪x 0, Wb x⟫
      exact c06
    · show ⟪x 6, Wb x⟫ < ⟪x 2, Wb x⟫
      linarith
    · show ⟪x 0, Wb x⟫ < ⟪x 5, Wb x⟫
      exact c50
    · show ⟪x 2, Wb x⟫ < ⟪x 5, Wb x⟫
      linarith
  exact h.2.2.2.1 (T24.Atlas.closedCell_lexAny (by norm_num) F lab0625_inj lab0625_cyc hcell hle hR)

end Minimality.Cell1E9EP3
