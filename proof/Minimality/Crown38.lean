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

/-- the `d <= 1` branch: `NS46` closes to `NS38` on the crown (through `A35.d1res_open38`). -/
theorem crown_ns46_ns38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫)
    (h46 : NS46 x s) : NS38 x := by
  have hF := crownFacts_of hCR hRN hr hb2 (crown_surv35 hCR hRN hr)
  obtain ⟨hd, hs, hz⟩ := h46
  have hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at hz ⊢; linarith
  exact ns38_of_open38 (A35.d1res_open38 hF hd hs hb)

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
  exact p9_s1_false hF (p9h_reduce hF h) rfl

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
