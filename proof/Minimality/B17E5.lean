module

public import Minimality.B17F5
public import Minimality.A11

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36
open Minimality.ChainAssembly Minimality.TailK2Close Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.Sym

namespace Minimality.B17

variable {x : Fin 7 → ℝ³}

/-- `BoxL2.2` in frame form: `w (G11 - G01) < G00 - G01`. -/
theorem boxL2_D_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1 := by
  have hch := Minimality.T24.chamber24_of_hole hCR
  have h7 := hb.2
  rw [Minimality.G13TieCProof.n7_v012 F hch] at h7
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have e7 := (mul_pos_iff_of_pos_left hk7).mp h7
  linarith

/-- (48): survivor of the E5 split.  `C = ⟪x6 - x1, x2 - x0⟫ = j - k`, so `0 ≤ C ↔ z1 ≤ z6` at `E`. -/
theorem b17_e5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hb : BoxL2 x F) :
    0 ≤ ⟪F.N 8, x 2 - x 0⟫ ∨
      (⟪x 1, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ ∧ ⟪x 3, x 2 - x 0⟫ ≤ ⟪x 5, x 2 - x 0⟫) := by
  by_contra hn
  push Not at hn
  obtain ⟨h8, hn2⟩ := hn
  have hr := A8.r_gt_of_n7_pos hCR hb.2
  obtain ⟨hq, hk, h2, hA, hs⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hD := boxL2_D_pos hCR hb
  obtain ⟨h36, h52⟩ := e_rows_strict F hCR.1 hr' hq' hD hA.2.1
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  apply hL
  rcases lt_or_ge ⟪x 6, x 2 - x 0⟫ ⟪x 1, x 2 - x 0⟫ with h61 | h16
  · exact C2Up025.e5_P1 F h8 h36 h61 h52
  · have h35 := hn2 h16
    exact C2Up025.e5_P2 F h8 h35 h36 (C2Up025.z0_lt_z1_e F hCR.1)


/-! ## V36: the edge view `v = x3 - x6`, tilt `E2 = x6 - x1`, rim `0-4-6-2-5` -/

/-- `RobUni` of a 5-cycle with `z1 < z0`, `z2 < z1`, `z3 < z4` (no comparison of `z2` and `z3`). -/
theorem robUni5_down2_up {z : ZMod 5 → ℝ} (h10 : z 1 < z 0) (h21 : z 2 < z 1) (h34 : z 3 < z 4) :
    RobUni z := by
  obtain ⟨a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23, a24, a31, a32, a33, a34', a41, a42, a43, a44⟩ :=
    C2Up025.zmod5_add_tab
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
    a24, a31, a32, a33, a34', a41, a42, a43, a44] at h1 h2 h3 h4 <;>
  rcases lt_or_ge (z 2) (z 3) with h23 | h23 <;>
  linarith

def v36Rim : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
private theorem v36Rim_inj : Function.Injective v36Rim := by decide
private theorem v36Rim_cyc : S0xCycUD s0x_S24 v36Rim {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide +kernel

theorem v36_n1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 3 - x 6⟫ < 0 := by
  rw [F.inner_sub, F.zero 1 6 (by decide)]; linarith [F.neg 1 3 (by decide)]
theorem v36_n4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 3 - x 6⟫ < 0 := by
  rw [F.inner_sub, F.zero 4 6 (by decide)]; linarith [F.neg 4 3 (by decide)]
theorem v36_n5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 3 - x 6⟫ < 0 := by
  rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 3 (by decide)]
theorem v36_n3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 3 - x 6⟫ := by
  rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)]
theorem v36_n6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 3 - x 6⟫ := by
  rw [F.inner_sub, F.zero 6 3 (by decide)]; linarith [F.neg 6 6 (by decide)]
theorem v36_n7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
  rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring
theorem v36_n8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
  rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring
theorem v36_t7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 6 - x 1⟫ := by
  rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 1 (by decide)]
theorem v36_t8 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
  rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]

/-- **V36 closer** (standalone): sign facts `n0 v < 0`, `n2 v < 0` and depths `z6 < z4 < z0`, `z2 < z5` at `v`. -/
theorem v36_lexAny (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 3 - x 6⟫ < 0) (h2 : ⟪F.N 2, x 3 - x 6⟫ < 0)
    (h60 : ⟪x 6, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫) (h40 : ⟪x 4, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫)
    (h25 : ⟪x 2, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) v36Rim_inj v36Rim_cyc (x 3 - x 6) (x 6 - x 1) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (v36_n3 F)
    · exact Or.inl (v36_n6 F)
    · exact Or.inr ⟨v36_n7 F, Or.inl (v36_t7 F)⟩
    · exact Or.inr ⟨v36_n8 F, Or.inl (v36_t8 F)⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 h0)
    · exact Or.inl (neg_pos.2 (v36_n1 F))
    · exact Or.inl (neg_pos.2 h2)
    · exact Or.inl (neg_pos.2 (v36_n4 F))
    · exact Or.inl (neg_pos.2 (v36_n5 F))
  · apply robUni5_down2_up
    · show ⟪x 4, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫; exact h40
    · show ⟪x 6, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫; exact h60
    · show ⟪x 2, x 3 - x 6⟫ < ⟪x 5, x 3 - x 6⟫; exact h25

/-- `n0 · (x3 - x6) < 0` from `r > 1`. -/
theorem v36_n0 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) : ⟪F.N 0, x 3 - x 6⟫ < 0 := by
  have h3 := b17_frep F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 2 (by decide), F.zero 0 1 (by decide)] at h3
  have hz : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  rw [F.inner_sub]
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hr) hz]

/-- `n2 · (x3 - x6) < 0` from `n2 · (x6 - x3) > 0`. -/
theorem v36_n2 (F : S0xFac 9 s0x_S24 x) (h : 0 < ⟪F.N 2, x 6 - x 3⟫) : ⟪F.N 2, x 3 - x 6⟫ < 0 := by
  rw [← neg_sub, inner_neg_right]; linarith

/-- The scalar core of `z5 > z2` at `v`. -/
theorem v36_alg (u0 u2 u6 VV p q r w d e f : ℝ) (hr : 1 < r) (hw : 0 < w) (hf : 0 < f)
    (hwp : w * p = q + r - 1) (hu6 : (r - 1) * u6 = VV - p * u0 - q * u2) (hVV : 0 ≤ VV)
    (hH : 0 < u0 + w * u2) (hE : u2 < u0)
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
  have t3 : 0 < ((r - 1) * (w * d - e - f + 1)) * (u0 - u2) :=
    mul_pos (mul_pos (by linarith) hwd) (by linarith)
  have hpos : 0 < (1 + w) * (r - 1) := mul_pos (by linarith) (by linarith)
  have : 0 < (1 + w) * (r - 1) * (d * u0 + (e - 1) * u2 + f * u6) := by rw [key]; linarith
  exact (mul_pos_iff_of_pos_left hpos).mp this

/-- `(r-1)(d+e-1) > f(p+q)` from the `025` facet: `n2 · (x6 - x3) > 0`, `x5 ∈ 025`. -/
theorem v36_a01 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hf : 0 < oblX6 x 5)
    (h2 : 0 < ⟪F.N 2, x 6 - x 3⟫) :
    oblX6 x 5 * (oblX0 x 3 + oblX2 x 3) <
      (oblX6 x 3 - 1) * (oblX0 x 5 + oblX2 x 5 - 1) := by
  have h3 := b17_frep F 2 3
  have h5 := b17_frep F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h3 h5
  rw [F.zero 2 5 (by decide)] at h5
  rw [F.inner_sub] at h2
  have ha : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have hc : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  -- a' = -f2(x1), c' = -f2(x6)
  have key : -F.f 2 (x 1) * ((oblX6 x 3 - 1) * (oblX0 x 5 + oblX2 x 5 - 1) -
      oblX6 x 5 * (oblX0 x 3 + oblX2 x 3)) =
      oblX6 x 5 * ((oblX6 x 3 - 1) * (-F.f 2 (x 6)) -
        (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * (-F.f 2 (x 1))) := by
    nlinarith [h3, h5]
  have hpos : 0 < oblX6 x 5 * ((oblX6 x 3 - 1) * (-F.f 2 (x 6)) -
        (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * (-F.f 2 (x 1))) := by
    refine mul_pos hf ?_
    nlinarith [h3]
  rw [← key] at hpos
  have := (mul_pos_iff_of_pos_left (neg_pos.2 ha)).mp hpos
  linarith

/-- `r (x3 - x6)·H = (r-1)(x3 - x2)·H + p H·H`, hence `(x3 - x6)·H > 0` on the crown. -/
theorem v36_vH (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3)
    (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1)
    (h23 : ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) : 0 < ⟪x 3 - x 6, bE9 x⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have r3 := Minimality.Cell2LC.hrep x F 3
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have hD' : omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) <
      ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simpa [Gm, frameGram] using hD
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have hH0 : bE9 x ≠ 0 := by
    intro h0
    have : ⟪e0 - e2, bE9 x⟫ = 0 := by rw [h0, inner_zero_right]
    rw [eb] at this
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right, c02] at this
    linarith [this]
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

/-- `z5 > z2` at `v = x3 - x6`. -/
theorem v36_z52 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3)
    (hvE : ⟪x 3 - x 6, x 2 - x 0⟫ < 0) (hvH : 0 < ⟪x 3 - x 6, bE9 x⟫)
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
  have := v36_alg ⟪e0, v⟫ ⟪e2, v⟫ ⟪e6, v⟫ ⟪v, v⟫ (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hr hw hf hwp (by linarith) (real_inner_self_nonneg)
    (by linarith) (by linarith) (by linarith) hwd
  linarith

/-- **B17_V36** (sign facts form): the `(35)` survivor.  `(35) : 0 ≤ F4·v ∨ F4·v ≤ (x6-x0)·v`, `v = x3 - x6`. -/
theorem b17_v36 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hb : BoxL2 x F) :
    0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ ∨ ⟪x 4 - x 0, x 3 - x 6⟫ ≤ ⟪x 6 - x 0, x 3 - x 6⟫ := by
  by_contra hn
  push Not at hn
  obtain ⟨h4, h46⟩ := hn
  have hr := A8.r_gt_of_n7_pos hCR hb.2
  obtain ⟨hq, hk, h2, hA, hs⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hD := boxL2_D_pos hCR hb
  obtain ⟨h36, h52⟩ := e_rows_strict F hCR.1 hr' hq' hD hA.2.1
  have hvE : ⟪x 3 - x 6, x 2 - x 0⟫ < 0 := by rw [inner_sub_left]; linarith
  have hvH := v36_vH F hr' hD hA.2.1
  have hz52 := v36_z52 F hr' hvE hvH h2
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  apply hL
  refine v36_lexAny F (v36_n0 F hr') (v36_n2 F h2) ?_ ?_ hz52
  · rw [inner_sub_left, inner_sub_left] at h46; linarith
  · rw [inner_sub_left] at h4; linarith

end Minimality.B17
