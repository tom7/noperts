module

public import Minimality.Res236K
public import Minimality.Split16b
public import Minimality.Wire60
public import Minimality.A11
public import Minimality.G13Corner3

@[expose] public section

set_option autoImplicit false

/-!
# k3common: common K3 theorem for the Cell-1 residue and the crown (Astra A29 secs. 1-3)
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Kenobi
open Minimality.LexCell Minimality.B17 Minimality.H24K.SAT Minimality.Res236K
open Minimality.TailK2Close Minimality.T24.Corner

namespace Minimality.K3Common

variable {x : Fin 7 → ℝ³}

/-! ## Frame helper -/

theorem facet_obl (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * ⟪F.N t, x 0 - x 1⟫ + oblX2 x v * ⟪F.N t, x 2 - x 1⟫ +
      oblX6 x v * ⟪F.N t, x 6 - x 1⟫ := by
  rw [← F.inner_sub, hrep' F v, inner_cap_V]

/-! ## Exclusion `n4 > 0 > n8` (with `n7 > 0`, `alpha > 0`) -/

theorem excl48_pure (α β γ p q r a b c w l I J : ℝ)
    (hα : 0 < α) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hwp : w * p = q + r - 1) (hl : l * b = a + c - 1)
    (h7x4 : b + c - 1 < w * a) (hI : I < 1) (hJ : J < 1)
    (h8x3 : p * I + q * J + r = 1) (h8x4 : a * I + b * J + c = 1)
    (n7 : 0 < -w * α + β + γ) (n4 : 0 < α - l * β + γ) (n8 : I * α + J * β + γ < 0) : False := by
  have h1 : (I + w) * p = (1 - J) * q := by linear_combination h8x3 + hwp
  have h2 : 0 < (I + w) * a + (J - 1) * b := by nlinarith
  have h1J : 0 < 1 - J := by linarith
  have haq : 0 < (1 - J) * (a * q - b * p) := by
    have e : (1 - J) * (a * q - b * p) = p * ((I + w) * a + (J - 1) * b) := by
      linear_combination (-a) * h1
    rw [e]; exact mul_pos hp h2
  have hq' : b * p < a * q := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h1J.le (sub_nonneg.2 h)]
  rcases le_or_gt (b * α) (a * β) with hc | hc
  · have key : b * ((I * α + J * β + γ) - (α - l * β + γ)) = (1 - I) * (a * β - b * α) := by
      linear_combination β * h8x4 + β * hl
    have h0 : 0 ≤ b * ((I * α + J * β + γ) - (α - l * β + γ)) := by
      rw [key]; exact mul_nonneg (by linarith) (by linarith)
    have : b * ((I * α + J * β + γ) - (α - l * β + γ)) < 0 :=
      mul_neg_of_pos_of_neg hb (by linarith)
    linarith
  · have key : p * ((I * α + J * β + γ) - (-w * α + β + γ)) = (1 - J) * (q * α - p * β) := by
      linear_combination α * h1
    have hqa : 0 < q * α - p * β := by
      have : 0 < a * (q * α - p * β) := by
        nlinarith [mul_pos hα (sub_pos.2 hq'), mul_pos hp (sub_pos.2 hc)]
      exact pos_of_mul_pos_right this ha.le
    have h0 : 0 < p * ((I * α + J * β + γ) - (-w * α + β + γ)) := by
      rw [key]; exact mul_pos h1J hqa
    have := pos_of_mul_pos_right h0 hp.le
    linarith

theorem excl48 (F : S0xFac 9 s0x_S24 x) (Z : ℝ³) (n5 : ⟪F.N 5, Z⟫ < 0) (n7 : 0 < ⟪F.N 7, Z⟫)
    (n4 : 0 < ⟪F.N 4, Z⟫) (n8 : ⟪F.N 8, Z⟫ < 0) : False := by
  obtain ⟨α, β, γ, rfl⟩ := exists_cap F Z
  have T := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  rw [inner_cap5] at n5
  have hα : 0 < α := by
    have := F.neg 5 0 (by decide)
    by_contra h; push Not at h; nlinarith
  rw [inner_cap7] at n7
  rw [inner_cap4] at n4
  rw [inner_cap_V] at n8
  have hκ7 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have hκ4 : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  have hκ : 0 < -F.f 8 (x 1) := by linarith [F.neg 8 1 (by decide)]
  have n7' := pos_of_mul_pos_right n7 hκ7.le
  have n4' := pos_of_mul_pos_right n4 hκ4.le
  set κ := -F.f 8 (x 1) with hκd
  set nA := ⟪F.N 8, x 0 - x 1⟫ with hnA
  set nB := ⟪F.N 8, x 2 - x 1⟫ with hnB
  set nC := ⟪F.N 8, x 6 - x 1⟫ with hnC
  have e0 : nA = F.f 8 (x 0) - F.f 8 (x 1) := F.inner_sub 8 0 1
  have e2 : nB = F.f 8 (x 2) - F.f 8 (x 1) := F.inner_sub 8 2 1
  have e6 : nC = κ := by
    have : nC = F.f 8 (x 6) - F.f 8 (x 1) := F.inner_sub 8 6 1
    rw [this, F.zero 8 6 (by decide)]; ring
  have f0 := F.neg 8 0 (by decide)
  have f2 := F.neg 8 2 (by decide)
  have e3 := facet_obl F 8 3
  have e4 := facet_obl F 8 4
  rw [F.zero 8 3 (by decide)] at e3
  rw [F.zero 8 4 (by decide)] at e4
  obtain ⟨I, hI⟩ : ∃ I, nA = I * κ := ⟨nA / κ, by field_simp⟩
  obtain ⟨J, hJ⟩ : ∃ J, nB = J * κ := ⟨nB / κ, by field_simp⟩
  have hI1 : I < 1 := by nlinarith
  have hJ1 : J < 1 := by nlinarith
  have h8x3 : oblX0 x 3 * I + oblX2 x 3 * J + oblX6 x 3 = 1 := by
    have : κ * (oblX0 x 3 * I + oblX2 x 3 * J + oblX6 x 3 - 1) = 0 := by
      rw [← hnA, ← hnB, ← hnC] at e3
      rw [hI, hJ, e6] at e3
      linear_combination -e3
    have := (mul_eq_zero.1 this).resolve_left hκ.ne'
    linarith
  have h8x4 : oblX0 x 4 * I + oblX2 x 4 * J + oblX6 x 4 = 1 := by
    have : κ * (oblX0 x 4 * I + oblX2 x 4 * J + oblX6 x 4 - 1) = 0 := by
      rw [← hnA, ← hnB, ← hnC] at e4
      rw [hI, hJ, e6] at e4
      linear_combination -e4
    have := (mul_eq_zero.1 this).resolve_left hκ.ne'
    linarith
  have n8' : I * α + J * β + γ < 0 := by
    have : κ * (I * α + J * β + γ) < 0 := by
      rw [hI, hJ, e6] at n8; linarith
    exact neg_of_mul_neg_right this hκ.le
  have hwp := C2E36.omega3_mul_X0 F
  have hl : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by unfold omega4; field_simp
  have h7x4 := apex_c F (y := 4) (by decide)
  exact excl48_pure α β γ _ _ _ _ _ _ (omega3 x) (omega4 x) I J hα hp ha hb hwp hl
    (by linarith) hI1 hJ1 h8x3 h8x4 n7' n4' n8'

/-! ## `n2 > 0` forces `n4 < 0` -/

theorem n4neg_pure (α β γ w l n : ℝ) (hα : 0 < α) (hw : 0 < w) (hl : 0 < l) (hn : 0 < n)
    (hC : 0 ≤ w * l * n - w - l - n - 2) (n2 : 0 < α + β - n * γ)
    (n7 : 0 < -w * α + β + γ) (n4 : 0 ≤ α - l * β + γ) : False := by
  have hS : 0 < α + β + γ := by nlinarith [mul_pos hw hα]
  have hg : γ < (α + β + γ) / (1 + n) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hb : β ≤ (α + β + γ) / (1 + l) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have key : (1 + w) * (1 / (1 + n) + 1 / (1 + l)) ≤ w := by
    rw [div_add_div _ _ (by linarith) (by linarith), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : β + γ < (α + β + γ) * (1 / (1 + n) + 1 / (1 + l)) := by
    have e1 : (α + β + γ) / (1 + n) = (α + β + γ) * (1 / (1 + n)) := by ring
    have e2 : (α + β + γ) / (1 + l) = (α + β + γ) * (1 / (1 + l)) := by ring
    nlinarith
  have h6 := mul_lt_mul_of_pos_left h5 (show 0 < 1 + w by linarith)
  have h7 : (1 + w) * ((α + β + γ) * (1 / (1 + n) + 1 / (1 + l))) =
      (α + β + γ) * ((1 + w) * (1 / (1 + n) + 1 / (1 + l))) := by ring
  have h8 := mul_le_mul_of_nonneg_left key hS.le
  nlinarith

theorem n4_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (Z : ℝ³) (n5 : ⟪F.N 5, Z⟫ < 0)
    (n7 : 0 < ⟪F.N 7, Z⟫) (n2 : 0 < ⟪F.N 2, Z⟫) : ⟪F.N 4, Z⟫ < 0 := by
  by_contra h
  push Not at h
  obtain ⟨α, β, γ, rfl⟩ := exists_cap F Z
  rw [inner_cap5] at n5
  have hα : 0 < α := by
    have := F.neg 5 0 (by decide)
    by_contra h'; push Not at h'; nlinarith
  rw [inner_cap7] at n7
  rw [inner_cap4] at h
  rw [inner_cap2] at n2
  have hκ7 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have hκ4 : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  have hκ2 : 0 < -F.f 2 (x 1) := by linarith [F.neg 2 1 (by decide)]
  obtain ⟨h1, h2, h3, h4⟩ := hC
  unfold Delta24 at h4
  exact n4neg_pure α β γ _ _ _ hα h1 h2 h3 h4 (pos_of_mul_pos_right n2 hκ2.le)
    (pos_of_mul_pos_right n7 hκ7.le) (nonneg_of_mul_nonneg_right h hκ4)


/-! ## `n7(Z) > 0` from a foot vector `W` (Astra (2)) -/

/-- `Z = alpha W + beta N7` with `alpha, beta > 0`; here `W` is any vector with `W . C = W . B`, `N7 . W = 0`,
`W . (A + w B) > 0` and `(x5 - x2) . W > 0`.  Applies to `W = -V236` (Cell 1) and to the crown foot. -/
theorem n7_of_foot (F : S0xFac 9 s0x_S24 x) (W Z : ℝ³) (hperp : ⟪F.N 7, W⟫ = 0)
    (hC : ⟪x 6 - x 1, W⟫ = ⟪x 2 - x 1, W⟫)
    (hpos : 0 < ⟪x 0 - x 1, W⟫ + omega3 x * ⟪x 2 - x 1, W⟫) (hneg : 0 < ⟪x 5 - x 2, W⟫)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) : 0 < ⟪F.N 7, Z⟫ := by
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hwd := B17.wd_pos F
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  obtain ⟨nA, nB, nC⟩ := n7_ABC F
  set κ := -F.f 7 (x 1) with hκd
  set ω := omega3 x with hω
  set P := ⟪x 0 - x 1, W⟫ with hPd
  set Q := ⟪x 2 - x 1, W⟫ with hQd
  have e5 : ⟪x 5 - x 1, W⟫ = oblX0 x 5 * P + (oblX2 x 5 + oblX6 x 5) * Q := by
    rw [hrep' F 5]
    simp only [capView, inner_add_left, real_inner_smul_left]
    rw [hC]; ring
  have hneg' : 0 < oblX0 x 5 * P + (oblX2 x 5 + oblX6 x 5 - 1) * Q := by
    have : ⟪x 5 - x 2, W⟫ = ⟪x 5 - x 1, W⟫ - ⟪x 2 - x 1, W⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [this, e5] at hneg
    nlinarith
  set H5 := (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 with hH5
  have hdH5 : oblX0 x 5 * H5 = 1 - oblX2 x 5 - oblX6 x 5 := by rw [hH5]; field_simp
  have hPH : 0 < P - H5 * Q := by
    have e : oblX0 x 5 * (P - H5 * Q) = oblX0 x 5 * P + (oblX2 x 5 + oblX6 x 5 - 1) * Q := by
      linear_combination (-Q) * hdH5
    have : 0 < oblX0 x 5 * (P - H5 * Q) := by rw [e]; exact hneg'
    exact pos_of_mul_pos_right this hd.le
  have hωH5 : 0 < ω + H5 := by
    have e : oblX0 x 5 * (ω + H5) = ω * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1 := by
      linear_combination hdH5
    have : 0 < oblX0 x 5 * (ω + H5) := by rw [e]; exact hwd
    exact pos_of_mul_pos_right this hd.le
  set D := P + ω * Q with hDd
  set α := (ω + H5) / D with hαd
  set β := (P - H5 * Q) / (D * κ) with hβd
  have hα : α * D = ω + H5 := by rw [hαd]; field_simp
  have hβ : β * (D * κ) = P - H5 * Q := by rw [hβd]; field_simp
  have eA : H5 - α * P + β * κ * ω = 0 := by
    have : (H5 - α * P + β * κ * ω) * D = 0 := by linear_combination (-P) * hα + ω * hβ
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have eB : 1 - α * Q - β * κ = 0 := by
    have : (1 - α * Q - β * κ) * D = 0 := by linear_combination (-Q) * hα - hβ
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hv : Z - α • W - β • F.N 7 = 0 := by
    refine eq_zero_of_inner3 (det3_e026_ne F) ?_ ?_ ?_
    · simp only [inner_sub_right, real_inner_smul_right]
      rw [hZ0, ← real_inner_comm (x 0 - x 1) (F.N 7), nA]
      linear_combination eA
    · simp only [inner_sub_right, real_inner_smul_right]
      rw [hZ2, ← real_inner_comm (x 2 - x 1) (F.N 7), nB]
      linear_combination eB
    · simp only [inner_sub_right, real_inner_smul_right]
      rw [hZ6, hC, ← real_inner_comm (x 6 - x 1) (F.N 7), nC]
      linear_combination eB
  have hZ : Z = α • W + β • F.N 7 := by linear_combination (norm := module) hv
  have hα0 : 0 < α := div_pos hωH5 hpos
  have hβ0 : 0 < β := div_pos hPH (mul_pos hpos hκ)
  have hN7 : F.N 7 ≠ 0 := by
    intro h0
    have := nB
    rw [h0] at this; simp at this; linarith [F.neg 7 1 (by decide)]
  have hNN : 0 < ⟪F.N 7, F.N 7⟫ := real_inner_self_pos.2 hN7
  rw [hZ, inner_add_right, real_inner_smul_right, real_inner_smul_right, hperp]
  nlinarith [mul_pos hβ0 hNN]

/-- `z3 > z6` at `Z` (depths `(H5, 1, 1)`): `z3 - z6 = p (w + H5) > 0`. -/
theorem z63_Z (F : S0xFac 9 s0x_S24 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) : ⟪x 6, Z⟫ < ⟪x 3, Z⟫ := by
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hwd := B17.wd_pos F
  have hwp := C2E36.omega3_mul_X0 F
  set H5 := (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 with hH5
  have hdH5 : oblX0 x 5 * H5 = 1 - oblX2 x 5 - oblX6 x 5 := by rw [hH5]; field_simp
  have hωH5 : 0 < omega3 x + H5 := by
    have e : oblX0 x 5 * (omega3 x + H5) = omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1 := by
      linear_combination hdH5
    have : 0 < oblX0 x 5 * (omega3 x + H5) := by rw [e]; exact hwd
    exact pos_of_mul_pos_right this hd.le
  have h36 : ⟪x 3 - x 6, Z⟫ = oblX0 x 3 * H5 + oblX2 x 3 + oblX6 x 3 - 1 := by
    rw [x3x6_cap F]
    simp only [capView, inner_add_left, real_inner_smul_left, hZ0, hZ2, hZ6]; ring
  have : 0 < ⟪x 3 - x 6, Z⟫ := by
    rw [h36]; nlinarith [mul_pos hp hωH5]
  rw [inner_sub_left] at this; linarith

/-! ## `n0, n1 < 0` from `n5 < 0` -/

theorem n01_of_n5 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (Z : ℝ³)
    (hZ2 : ⟪x 2 - x 1, Z⟫ = 1) (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) (n5 : ⟪F.N 5, Z⟫ < 0) :
    ⟪F.N 0, Z⟫ < 0 ∧ ⟪F.N 1, Z⟫ < 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨hAB, hAC, hBC⟩ := hO
  have hCS := real_inner_mul_inner_self_le (x 2 - x 1) (x 6 - x 1)
  obtain ⟨α, β, γ, rfl⟩ := exists_cap F Z
  rw [inner_cap5] at n5
  have hα : 0 < α := by
    have := F.neg 5 0 (by decide)
    by_contra h; push Not at h; nlinarith
  have e1 : ⟪x 2 - x 1, capView x α β γ⟫ = α * ⟪x 2 - x 1, x 0 - x 1⟫ + β * ⟪x 2 - x 1, x 2 - x 1⟫ +
      γ * ⟪x 2 - x 1, x 6 - x 1⟫ := by rw [inner_cap_V]
  have e2 : ⟪x 6 - x 1, capView x α β γ⟫ = α * ⟪x 6 - x 1, x 0 - x 1⟫ + β * ⟪x 6 - x 1, x 2 - x 1⟫ +
      γ * ⟪x 6 - x 1, x 6 - x 1⟫ := by rw [inner_cap_V]
  rw [hZ2] at e1
  rw [hZ6] at e2
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  set a1 := ⟪x 0 - x 1, x 2 - x 1⟫
  set a2 := ⟪x 0 - x 1, x 6 - x 1⟫
  set kk := ⟪x 2 - x 1, x 6 - x 1⟫
  set X := ⟪x 2 - x 1, x 2 - x 1⟫
  set Y := ⟪x 6 - x 1, x 6 - x 1⟫
  rw [c1] at e1
  rw [c2, c3] at e2
  have hβ : 0 < β := by
    have key : (X * Y - kk * kk) * β = Y * (1 - α * a1) - kk * (1 - α * a2) := by
      linear_combination kk * e2 - Y * e1
    have hpos : 0 < Y * (1 - α * a1) - kk * (1 - α * a2) := by
      nlinarith [mul_nonneg hα.le (neg_nonneg.2 hAB), mul_nonneg hα.le (neg_nonneg.2 hAC),
        mul_nonneg (neg_nonneg.2 hBC) (mul_nonneg hα.le (neg_nonneg.2 hAC)),
        mul_pos hY (show 0 < 1 - α * a1 by nlinarith [mul_nonneg hα.le (neg_nonneg.2 hAB)])]
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hCS) (neg_nonneg.2 h)]
  have hγ : 0 < γ := by
    have key : (X * Y - kk * kk) * γ = X * (1 - α * a2) - kk * (1 - α * a1) := by
      linear_combination kk * e1 - X * e2
    have hpos : 0 < X * (1 - α * a2) - kk * (1 - α * a1) := by
      nlinarith [mul_nonneg hα.le (neg_nonneg.2 hAB), mul_nonneg hα.le (neg_nonneg.2 hAC),
        mul_nonneg (neg_nonneg.2 hBC) (mul_nonneg hα.le (neg_nonneg.2 hAB)),
        mul_pos hX (show 0 < 1 - α * a2 by nlinarith [mul_nonneg hα.le (neg_nonneg.2 hAC)])]
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 hCS) (neg_nonneg.2 h)]
  rw [inner_cap0, inner_cap1]
  exact ⟨mul_neg_of_pos_of_neg hγ (F.neg 0 6 (by decide)), mul_neg_of_pos_of_neg hβ (F.neg 1 2 (by decide))⟩

/-! ## The K3 views -/

/-- Existence of `Z` with depths `(H5, 1, 1)` on `A, B, C`. -/
theorem exists_Z (F : S0xFac 9 s0x_S24 x) :
    ∃ Z : ℝ³, ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 ∧ ⟪x 2 - x 1, Z⟫ = 1 ∧
      ⟪x 6 - x 1, Z⟫ = 1 := by
  obtain ⟨Z, a, b, c⟩ := exists_view (det3_e026_ne F) ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) 1 1
  exact ⟨Z, a, b, c⟩

/-- Depth facts of `Z`: `z6 = z2 = z5 > z0`. -/
theorem Z_facts (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x) (Z : ℝ³)
    (hZa : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZb : ⟪x 2 - x 1, Z⟫ = 1)
    (hZc : ⟪x 6 - x 1, Z⟫ = 1) :
    ⟪x 6, Z⟫ = ⟪x 2, Z⟫ ∧ ⟪x 5, Z⟫ = ⟪x 2, Z⟫ ∧ ⟪x 0, Z⟫ < ⟪x 5, Z⟫ := by
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hω : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
    unfold omega5; field_simp
  have r5 := hrep' F 5
  have i5 : ∀ v : ℝ³, ⟪x 5 - x 1, v⟫ = oblX0 x 5 * ⟪x 0 - x 1, v⟫ + oblX2 x 5 * ⟪x 2 - x 1, v⟫ +
      oblX6 x 5 * ⟪x 6 - x 1, v⟫ := fun v => by
    rw [r5]; simp only [capView, inner_add_left, real_inner_smul_left]
  have e5Z := i5 Z
  rw [hZa, hZb, hZc] at e5Z
  have s : ∀ (j : Fin 7) (v : ℝ³), ⟪x j, v⟫ = ⟪x j - x 1, v⟫ + ⟪x 1, v⟫ := fun j v => by
    rw [inner_sub_left]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [s 6 Z, s 2 Z, hZc, hZb]
  · rw [s 5 Z, s 2 Z, hZb, e5Z]; field_simp; ring
  · rw [s 5 Z, s 0 Z, hZa, e5Z]
    have : (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 < 1 := by
      rw [div_lt_one hd]; nlinarith [mul_pos hω5 hf]
    field_simp at e5Z ⊢
    nlinarith [mul_pos hω5 hf]

/-- The tilt `T` with `z5 < z2 < z6`. -/
theorem exists_T (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x) :
    ∃ T : ℝ³, ⟪x 2, T⟫ < ⟪x 6, T⟫ ∧ ⟪x 5, T⟫ < ⟪x 2, T⟫ := by
  obtain ⟨Z, T, -, -, -, h1, h2⟩ := k3_views F hω5
  exact ⟨T, h1, h2⟩


/-! ## The six K3 rims -/

/-- The depth data of the K3 views: `Z` with `z6 = z2 = z5 > z0`, `z3 > z6`, and the tilt `T` with
`z5 < z2 < z6`. -/
structure ZT (x : Fin 7 → ℝ³) (Z T : ℝ³) : Prop where
  z26 : ⟪x 6, Z⟫ = ⟪x 2, Z⟫
  z25 : ⟪x 5, Z⟫ = ⟪x 2, Z⟫
  z05 : ⟪x 0, Z⟫ < ⟪x 5, Z⟫
  z63 : ⟪x 6, Z⟫ < ⟪x 3, Z⟫
  t62 : ⟪x 2, T⟫ < ⟪x 6, T⟫
  t25 : ⟪x 5, T⟫ < ⟪x 2, T⟫

theorem ll_negT_eq {Z T e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, Z⟫ = ⟪x w, Z⟫)
    (h1 : ⟪x w, T⟫ < ⟪x v, T⟫) : LL x Z (-T) e v w :=
  ll_of_eq_lt h0 (by rw [inner_neg_right, inner_neg_right]; linarith)

def k3rimA : ZMod 6 → Fin 7 := ![0, 5, 2, 6, 3, 4]
theorem k3rimA_inj : Function.Injective k3rimA := by decide
theorem k3rimA_cyc : S0xCycUD s0x_S24 k3rimA {3, 6, 7} {0, 1, 2, 4, 5, 8} := by decide +kernel
def k3rimB : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
theorem k3rimB_inj : Function.Injective k3rimB := by decide
theorem k3rimB_cyc : S0xCycUD s0x_S24 k3rimB {3, 4, 6, 7, 8} {0, 1, 2, 5} := by decide +kernel
def k3rimC : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
theorem k3rimC_inj : Function.Injective k3rimC := by decide
theorem k3rimC_cyc : S0xCycUD s0x_S24 k3rimC {6, 7, 8} {0, 1, 2, 3, 4, 5} := by decide +kernel
def k3rimD : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
theorem k3rimD_inj : Function.Injective k3rimD := by decide
theorem k3rimD_cyc : S0xCycUD s0x_S24 k3rimD {6, 7} {0, 1, 2, 3, 4, 5, 8} := by decide +kernel
def k3rimE : ZMod 6 → Fin 7 := ![0, 6, 2, 5, 3, 4]
theorem k3rimE_inj : Function.Injective k3rimE := by decide
theorem k3rimE_cyc : S0xCycUD s0x_S24 k3rimE {4, 6, 7, 8} {0, 1, 2, 3, 5} := by decide +kernel

section Rims

/-- `n3 > 0, n4 < 0, n8 < 0`: rim `0-5-2-6-3-4`, chain `0 < 5 < 2 < 6 < 3`. -/
theorem lex_pmm (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2 : ⟪F.N 2, Z⟫ < 0) (n3 : 0 < ⟪F.N 3, Z⟫) (n4 : ⟪F.N 4, Z⟫ < 0) (n8 : ⟪F.N 8, Z⟫ < 0) :
    Gen.LexAny F := by
  refine gen_closer F k3rimA (by norm_num) k3rimA_inj _ _ k3rimA_cyc Z T 0 ?_ ?_
    [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl n3
    · exact Or.inl n6
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n2)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
    · exact Or.inl (neg_pos.2 n8)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt h.z05
    · exact ll_of_eq_lt h.z25 h.t25
    · exact ll_of_eq_lt h.z26.symm h.t62
    · exact ll_of_lt h.z63

/-- `n3, n4, n8 > 0`: rim `0-6-2-5`, chain `0 < 5 < 2 < 6` (reverse cyclic). -/
theorem lex_ppp (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2 : ⟪F.N 2, Z⟫ < 0) (n3 : 0 < ⟪F.N 3, Z⟫) (n4 : 0 < ⟪F.N 4, Z⟫) (n8 : 0 < ⟪F.N 8, Z⟫) :
    Gen.LexAny F := by
  refine gen_closer F k3rimB (by norm_num) k3rimB_inj _ _ k3rimB_cyc Z T 0 ?_ ?_
    [(0, 3), (3, 2), (2, 1)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl n3
    · exact Or.inl n4
    · exact Or.inl n6
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n2)
    · exact Or.inl (neg_pos.2 n5)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt h.z05
    · exact ll_of_eq_lt h.z25 h.t25
    · exact ll_of_eq_lt h.z26.symm h.t62

/-- `n3 < 0, n4 < 0, n8 > 0`: rim `2-5-3-4-6`, chain `6 < 2 < 5 < 3` (tilt `-T`). -/
theorem lex_mmp (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2 : ⟪F.N 2, Z⟫ < 0) (n3 : ⟪F.N 3, Z⟫ < 0) (n4 : ⟪F.N 4, Z⟫ < 0) (n8 : 0 < ⟪F.N 8, Z⟫) :
    Gen.LexAny F := by
  refine gen_closer F k3rimC (by norm_num) k3rimC_inj _ _ k3rimC_cyc Z (-T) 0 ?_ ?_
    [(4, 0), (0, 1), (1, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl n6
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n2)
    · exact Or.inl (neg_pos.2 n3)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_negT_eq h.z26 h.t62
    · exact ll_negT_eq h.z25.symm h.t25
    · exact ll_of_lt (v := 5) (w := 3) (by linarith [h.z25, h.z26, h.z63])

/-- `n3 < 0, n4 < 0, n8 < 0`: rim `2-5-3-6`, chain `6 < 2 < 5 < 3` (tilt `-T`). -/
theorem lex_mmm (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2 : ⟪F.N 2, Z⟫ < 0) (n3 : ⟪F.N 3, Z⟫ < 0) (n4 : ⟪F.N 4, Z⟫ < 0) (n8 : ⟪F.N 8, Z⟫ < 0) :
    Gen.LexAny F := by
  refine gen_closer F k3rimD (by norm_num) k3rimD_inj _ _ k3rimD_cyc Z (-T) 0 ?_ ?_
    [(3, 0), (0, 1), (1, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl n6
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n2)
    · exact Or.inl (neg_pos.2 n3)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
    · exact Or.inl (neg_pos.2 n8)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_negT_eq h.z26 h.t62
    · exact ll_negT_eq h.z25.symm h.t25
    · exact ll_of_lt (v := 5) (w := 3) (by linarith [h.z25, h.z26, h.z63])

/-- `n3 < 0, n4 > 0, n8 > 0`: rim `0-6-2-5-3-4`, chain `0 < 6 < 2 < 5 < 3` (tilt `-T`). -/
theorem lex_mpp (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2 : ⟪F.N 2, Z⟫ < 0) (n3 : ⟪F.N 3, Z⟫ < 0) (n4 : 0 < ⟪F.N 4, Z⟫) (n8 : 0 < ⟪F.N 8, Z⟫) :
    Gen.LexAny F := by
  refine gen_closer F k3rimE (by norm_num) k3rimE_inj _ _ k3rimE_cyc Z (-T) 0 ?_ ?_
    [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl n4
    · exact Or.inl n6
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n2)
    · exact Or.inl (neg_pos.2 n3)
    · exact Or.inl (neg_pos.2 n5)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt (v := 0) (w := 6) (by linarith [h.z25, h.z26, h.z05])
    · exact ll_negT_eq h.z26 h.t62
    · exact ll_negT_eq h.z25.symm h.t25
    · exact ll_of_lt (v := 5) (w := 3) (by linarith [h.z25, h.z26, h.z63])

/-- `n2 > 0, n3 > 0, n8 > 0, n4 < 0`: rim `0-2-6-4`, chain `0 < 2 < 6`. -/
theorem lex_n2pos_p (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2' : 0 < ⟪F.N 2, Z⟫) (n3 : 0 < ⟪F.N 3, Z⟫) (n4 : ⟪F.N 4, Z⟫ < 0)
    (n8 : 0 < ⟪F.N 8, Z⟫) : Gen.LexAny F := by
  refine gen_closer F ppShort (by norm_num) ppShort_inj _ _ ppShort_cyc Z T 0 ?_ ?_
    [(0, 1), (1, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl n2'
    · exact Or.inl n3
    · exact Or.inl n6
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ll_of_lt (v := 0) (w := 2) (by linarith [h.z25, h.z05])
    · exact ll_of_eq_lt h.z26.symm h.t62

/-- `n2 > 0, n3 > 0, n8 < 0, n4 < 0`: rim `0-2-6-3-4`, chain `0 < 2 < 6 < 3`. -/
theorem lex_n2pos_m (F : S0xFac 9 s0x_S24 x) {Z T : ℝ³} (h : ZT x Z T) (n0 : ⟪F.N 0, Z⟫ < 0) (n1 : ⟪F.N 1, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n2' : 0 < ⟪F.N 2, Z⟫) (n3 : 0 < ⟪F.N 3, Z⟫) (n4 : ⟪F.N 4, Z⟫ < 0)
    (n8 : ⟪F.N 8, Z⟫ < 0) : Gen.LexAny F := by
  refine gen_closer F ppLong (by norm_num) ppLong_inj _ _ ppLong_cyc Z T 0 ?_ ?_
    [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl n2'
    · exact Or.inl n3
    · exact Or.inl n6
    · exact Or.inl n7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
    · exact Or.inl (neg_pos.2 n8)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (v := 0) (w := 2) (by linarith [h.z25, h.z05])
    · exact ll_of_eq_lt h.z26.symm h.t62
    · exact ll_of_lt h.z63

end Rims

/-! ## The common K3 test -/

/-- **Astra's K3 test, given the signs.**  `n5 < 0 < n6, n7`, `n2 < 0` (or `n2, n3 > 0`) and `n3, n4, n8 != 0`
at the view `Z` (depths `(H5, 1, 1)` on `A, B, C`, `n7 > 0` assumed here) give `Gen.LexAny F`; `n0, n1 < 0`
follow from `n5 < 0` (`OB1`). -/
theorem k3_test_of_n7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) (n7 : 0 < ⟪F.N 7, Z⟫)
    (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫)
    (n2 : ⟪F.N 2, Z⟫ < 0 ∨ (0 < ⟪F.N 2, Z⟫ ∧ 0 < ⟪F.N 3, Z⟫))
    (n3 : ⟪F.N 3, Z⟫ ≠ 0) (n4 : ⟪F.N 4, Z⟫ ≠ 0) (n8 : ⟪F.N 8, Z⟫ ≠ 0) : Gen.LexAny F := by
  obtain ⟨hω3, hω4, hω5, -⟩ := id hC
  obtain ⟨z26, z25, z05⟩ := Z_facts F hω5 Z hZ0 hZ2 hZ6
  obtain ⟨T, t62, t25⟩ := exists_T F hω5
  have h : ZT x Z T := ⟨z26, z25, z05, z63_Z F Z hZ0 hZ2 hZ6, t62, t25⟩
  obtain ⟨n0, n1⟩ := n01_of_n5 F hO Z hZ2 hZ6 n5
  rcases n2 with n2 | ⟨n2, n3p⟩
  · rcases lt_or_gt_of_ne n3 with n3 | n3 <;> rcases lt_or_gt_of_ne n4 with n4' | n4' <;>
      rcases lt_or_gt_of_ne n8 with n8 | n8
    · exact lex_mmm F h n0 n1 n5 n6 n7 n2 n3 n4' n8
    · exact lex_mmp F h n0 n1 n5 n6 n7 n2 n3 n4' n8
    · exact (excl48 F Z n5 n7 n4' n8).elim
    · exact lex_mpp F h n0 n1 n5 n6 n7 n2 n3 n4' n8
    · exact lex_pmm F h n0 n1 n5 n6 n7 n2 n3 n4' n8
    · exact k3_lexAny F hω3 hω4 hω5 Z T h.z26 h.z25 h.z05 h.t62 h.t25 n2 n4' n5 n3 n6 n7 n8
    · exact (excl48 F Z n5 n7 n4' n8).elim
    · exact lex_ppp F h n0 n1 n5 n6 n7 n2 n3 n4' n8
  · have n4' := n4_neg F hC Z n5 n7 n2
    rcases lt_or_gt_of_ne n8 with n8 | n8
    · exact lex_n2pos_m F h n0 n1 n5 n6 n7 n2 n3p n4' n8
    · exact lex_n2pos_p F h n0 n1 n5 n6 n7 n2 n3p n4' n8


/-! ## Cell 1: `n7 > 0` from `Alt236` -/

theorem n7_cell1 (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x) {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t)
    (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hA : U36g.Alt236 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) : 0 < ⟪F.N 7, Z⟫ := by
  have hneg := x5x2_neg F hω5 hs0 ht hs hA
  obtain ⟨hC, hVV⟩ := foot_facts F
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hperp7 : ⟪F.N 7, footVec (x 2) (x 6) (x 3)⟫ = 0 :=
    footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide))
  set V := footVec (x 2) (x 6) (x 3) with hV
  have hVne : V ≠ 0 := by intro h0; rw [h0] at hneg; simp at hneg
  have hVV' : 0 < ⟪V, V⟫ := real_inner_self_pos.2 hVne
  have hpos : 0 < -⟪V, x 0 - x 1⟫ + omega3 x * (-⟪V, x 2 - x 1⟫) := by
    rw [hVV] at hVV'; exact pos_of_mul_pos_right hVV' hp.le
  have c0 : ⟪V, x 0 - x 1⟫ = ⟪x 0 - x 1, V⟫ := real_inner_comm _ _
  have c2 : ⟪V, x 2 - x 1⟫ = ⟪x 2 - x 1, V⟫ := real_inner_comm _ _
  refine n7_of_foot F (-V) Z (by rw [inner_neg_right, hperp7, neg_zero]) ?_ ?_ ?_ hZ0 hZ2 hZ6
  · rw [inner_neg_right, inner_neg_right, hC]
  · rw [inner_neg_right, inner_neg_right]; rw [c0, c2] at hpos; linarith
  · rw [inner_neg_right]; linarith


/-! ## Crown: the common hypothesis (1) from `RN7` and the cap rows -/

/-- `RN7` tangent equality: `g + i = w (X + i)`, i.e. `A . u = B . u` for `u = A + w B`. -/
theorem rn7_R1 (F : S0xFac 9 s0x_S24 x) (hRN : G13Corner3Proof.RN7 x F) :
    ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ =
      omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) := by
  obtain ⟨-, h7, -⟩ := hRN
  have e7 := C2CrownA.n7_V012_eq_bE9 F
  rw [h7] at e7
  have hk := F.neg 7 1 (by decide)
  have hz02 : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ = 0 := by
    rcases mul_eq_zero.1 e7.symm with h' | h'
    · exact absurd h' hk.ne
    · exact h'
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have hu : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ =
      omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1) := by
    rw [← inner_sub_left, g00, g01, g11]
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero, inner_sub_left, inner_sub_right,
      inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  rw [g00, g01, g11] at hu
  linarith

/-- Strict Gram inequality for `A, C`. -/
theorem gram_AC (F : S0xFac 9 s0x_S24 x) : ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2 <
    ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  have h := gram_AB (Minimality.T24.Sym.sym24 F)
  simpa [Minimality.T24.Sym.pi24] using h

/-- Cap row (3): `g + j <= w (Y + j)`, i.e. `(x6 - x0) . (A + w C) >= 0`. -/
theorem cap_row3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < oblX6 x 3) :
    0 ≤ ⟪x 6 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := by
  have hr' : 1 < Yf x 3 2 := by rw [A8.yf32_eq F]; exact hr
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr'
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hr2 : Yf (x ∘ Minimality.T24.Sym.pi24) 3 2 ≤ 1 := by
    rw [A8.yf32_eq (Minimality.T24.Sym.sym24 F), A20Mirror.oblX6_pi24_3]
    have := (TailK1aClose.yf_obl F 3).2.1
    rw [← this]; exact hq
  have h := (A8.z0_le_of_r_le hCR' hr2).1
  rw [A20Mirror.omega3_pi24] at h
  have e : capView (x ∘ Minimality.T24.Sym.pi24) 1 (omega3 x) 0 = (x 0 - x 1) + omega3 x • (x 6 - x 1) := by
    simp [capView, Minimality.T24.Sym.pi24]
  rw [e] at h
  have h0 : (x ∘ Minimality.T24.Sym.pi24) 0 = x 0 := rfl
  have h2 : (x ∘ Minimality.T24.Sym.pi24) 2 = x 6 := rfl
  rw [h0, h2, ← sub_nonneg, ← inner_sub_left] at h
  exact h

/-- Pure core: `w X > i` and `w Y > j` (`i = -a1`, `j = -a2`). -/
theorem crown_pure (g X Y a1 a2 ω : ℝ) (hX : 0 < X) (hY : 0 < Y) (h1 : a1 ≤ 0) (h2 : a2 ≤ 0)
    (gr1 : a1 ^ 2 < g * X) (gr2 : a2 ^ 2 < g * Y)
    (R1 : g - a1 = ω * (X - a1)) (R3 : 0 ≤ (a2 - g) + ω * (Y - a2)) :
    0 < ω * X + a1 ∧ -a2 < ω * Y := by
  constructor
  · by_contra h
    push Not at h
    have hg : g ≤ -ω * a1 := by nlinarith
    nlinarith [mul_nonneg (neg_nonneg.2 h1) (show 0 ≤ -a1 - ω * X by linarith)]
  · by_contra h
    push Not at h
    have hg : g ≤ -ω * a2 := by nlinarith
    nlinarith [mul_nonneg (neg_nonneg.2 h2) (show 0 ≤ -a2 - ω * Y by linarith)]


/-- Abstract form of `chi >= 0` (vectors `A, B, C` spanning space, `N7`, `N0` with the stated inner products). -/
theorem chi_abstract (A B C N7 N0 : ℝ³) (hind : ∀ v : ℝ³, ⟪A, v⟫ = 0 → ⟪B, v⟫ = 0 → ⟪C, v⟫ = 0 → v = 0)
    (κ ω c0 : ℝ) (hκ : 0 < κ) (hc0 : 0 < c0)
    (nA : ⟪N7, A⟫ = κ * (-ω)) (nB : ⟪N7, B⟫ = κ) (nC : ⟪N7, C⟫ = κ)
    (z0A : ⟪N0, A⟫ = 0) (z0B : ⟪N0, B⟫ = 0) (z0C : ⟪N0, C⟫ = -c0)
    (hR1 : ⟪A, A⟫ - ⟪A, B⟫ = ω * (⟪B, B⟫ - ⟪A, B⟫)) (hm : 0 < ⟪B, B⟫ - ⟪A, B⟫)
    (h70 : 0 ≤ ⟪N7, -N0⟫) :
    0 ≤ ⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫ := by
  have hN0 : N0 ≠ 0 := by
    intro h0; rw [h0] at z0C; simp at z0C; linarith
  have hNN : 0 < ⟪N0, N0⟫ := real_inner_self_pos.2 hN0
  have cAB := real_inner_comm A B
  have cAC := real_inner_comm A C
  have cBC := real_inner_comm B C
  have hv : (⟪B, B⟫ - ⟪A, B⟫) • N7 - κ • (B - A) -
      ((κ * (⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫)) / c0) • (-N0) = 0 := by
    apply hind
    · simp only [inner_sub_right, real_inner_smul_right, inner_neg_right]
      rw [← real_inner_comm A N7, ← real_inner_comm A N0, nA, z0A]
      linear_combination κ * hR1
    · simp only [inner_sub_right, real_inner_smul_right, inner_neg_right]
      rw [← real_inner_comm B N7, ← real_inner_comm B N0, nB, z0B, cAB]
      ring
    · simp only [inner_sub_right, real_inner_smul_right, inner_neg_right]
      rw [← real_inner_comm C N7, ← real_inner_comm C N0, nC, z0C, cAC, cBC]
      field_simp
      ring
  have e := congrArg (fun v => ⟪v, -N0⟫) hv
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at e
  have e0 : ⟪B, -N0⟫ = 0 := by rw [inner_neg_right, ← real_inner_comm B N0, z0B, neg_zero]
  have e1 : ⟪A, -N0⟫ = 0 := by rw [inner_neg_right, ← real_inner_comm A N0, z0A, neg_zero]
  have e2 : ⟪-N0, -N0⟫ = ⟪N0, N0⟫ := by rw [inner_neg_left, inner_neg_right, neg_neg]
  rw [e0, e1, e2] at e
  by_contra hχ
  push Not at hχ
  have hlt : (κ * (⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫)) / c0 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hκ hχ) hc0
  nlinarith [mul_neg_of_neg_of_pos hlt hNN, mul_nonneg hm.le h70]


theorem rn7_chi (F : S0xFac 9 s0x_S24 x) (hRN : G13Corner3Proof.RN7 x F)
    (hR1 : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ =
      omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫))
    (hm : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) :
    0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 0 - x 1, x 6 - x 1⟫ := by
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  obtain ⟨nA, nB, nC⟩ := n7_ABC F
  have a : x 0 - x 1 = capView x 1 0 0 := by simp [capView]
  have b : x 2 - x 1 = capView x 0 1 0 := by simp [capView]
  have c : x 6 - x 1 = capView x 0 0 1 := by simp [capView]
  have z0A : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [a, inner_cap0]; ring
  have z0B : ⟪F.N 0, x 2 - x 1⟫ = 0 := by rw [b, inner_cap0]; ring
  have z0C : ⟪F.N 0, x 6 - x 1⟫ = -(-F.f 0 (x 6)) := by rw [c, inner_cap0]; ring
  have hf6 := F.neg 0 6 (by decide)
  exact chi_abstract (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (F.N 7) (F.N 0)
    (fun v h0 h1 h2 => eq_zero_of_inner3 (det3_e026_ne F) h0 h1 h2) (-F.f 7 (x 1)) (omega3 x)
    (-F.f 0 (x 6)) hκ (by linarith) (by rw [nA]) nB nC z0A z0B z0C hR1 hm hRN.2.2.1


/-- Abstract crown core: the foot vector `W = u + y (C - B)`, `u = A + w B`, with `(N + A - B) . W > 0`. -/
theorem crown_abstract (A B C N N7 : ℝ³) (κ ω : ℝ) (hω : 0 < ω)
    (hX : 0 < ⟪B, B⟫) (hY : 0 < ⟪C, C⟫) (h1 : ⟪A, B⟫ ≤ 0) (h2 : ⟪A, C⟫ ≤ 0) (h3 : ⟪B, C⟫ ≤ 0)
    (gr1 : ⟪A, B⟫ ^ 2 < ⟪A, A⟫ * ⟪B, B⟫) (gr2 : ⟪A, C⟫ ^ 2 < ⟪A, A⟫ * ⟪C, C⟫)
    (R1 : ⟪A, A⟫ - ⟪A, B⟫ = ω * (⟪B, B⟫ - ⟪A, B⟫)) (R3 : 0 ≤ ⟪C - A, A + ω • C⟫)
    (hchi : 0 ≤ ⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫)
    (cap1 : 0 < ⟪A + ω • B, N⟫) (cap2 : 0 ≤ ⟪A + ω • C, N⟫)
    (nA : ⟪N7, A⟫ = κ * (-ω)) (nB : ⟪N7, B⟫ = κ) (nC : ⟪N7, C⟫ = κ) :
    ∃ W : ℝ³, ⟪N7, W⟫ = 0 ∧ ⟪C, W⟫ = ⟪B, W⟫ ∧ 0 < ⟪A, W⟫ + ω * ⟪B, W⟫ ∧ 0 < ⟪N + A - B, W⟫ := by
  have cAB := real_inner_comm A B
  have cAC := real_inner_comm A C
  have cBC := real_inner_comm B C
  have R3' : 0 ≤ (⟪A, C⟫ - ⟪A, A⟫) + ω * (⟪C, C⟫ - ⟪A, C⟫) := by
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right] at R3
    rw [cAC] at R3; linarith
  obtain ⟨p1, p2⟩ := crown_pure (⟪A, A⟫) (⟪B, B⟫) (⟪C, C⟫) (⟪A, B⟫) (⟪A, C⟫) ω hX hY h1 h2 gr1 gr2 R1 R3'
  have hD : 0 < ⟪C - B, C - B⟫ := by
    simp only [inner_sub_left, inner_sub_right]; rw [cBC]; linarith
  have huE : ⟪A + ω • B, C - B⟫ = ⟪A, C⟫ - ⟪A, B⟫ + ω * ⟪B, C⟫ - ω * ⟪B, B⟫ := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left]; ring
  have hEE : ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    simp only [inner_sub_left, inner_sub_right]; rw [cBC]; ring
  obtain ⟨y, hy0, hyω, hyD⟩ : ∃ y : ℝ, 0 < y ∧ y < ω ∧ y * ⟪C - B, C - B⟫ = -⟪A + ω • B, C - B⟫ := by
    refine ⟨-⟪A + ω • B, C - B⟫ / ⟪C - B, C - B⟫, ?_, ?_, by field_simp⟩
    · apply div_pos _ hD
      rw [huE]; nlinarith [mul_nonneg hω.le (neg_nonneg.2 h3)]
    · rw [div_lt_iff₀ hD, huE, hEE]; nlinarith [mul_nonneg hω.le (neg_nonneg.2 h3)]
  obtain ⟨W, hW⟩ : ∃ W : ℝ³, W = (A + ω • B) + y • (C - B) := ⟨_, rfl⟩
  have hWE : ⟪C - B, W⟫ = 0 := by
    rw [hW, inner_add_right, real_inner_smul_right, real_inner_comm (A + ω • B) (C - B)]
    linarith
  have hNW : ⟪N, W⟫ = (1 - y / ω) * ⟪A + ω • B, N⟫ + (y / ω) * ⟪A + ω • C, N⟫ := by
    rw [hW]
    simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm A N, real_inner_comm B N, real_inner_comm C N]
    field_simp
    ring
  have hAB : ⟪A - B, W⟫ = y * (⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫) := by
    rw [hW]
    simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right]
    rw [cAB]
    linear_combination R1
  have hpos : 0 < ⟪N + A - B, W⟫ := by
    have e : ⟪N + A - B, W⟫ = ⟪N, W⟫ + ⟪A - B, W⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [e, hNW, hAB]
    have c1 : 0 < 1 - y / ω := by rw [sub_pos, div_lt_one hω]; exact hyω
    have c2 : 0 ≤ y / ω := (div_pos hy0 hω).le
    nlinarith [mul_pos c1 cap1, mul_nonneg c2 cap2, mul_nonneg hy0.le hchi]
  refine ⟨W, ?_, ?_, ?_, hpos⟩
  · rw [hW]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    rw [nA, nB, nC]; ring
  · simp only [inner_sub_left] at hWE; linarith
  · have hWW : ⟪W, W⟫ = ⟪A + ω • B, W⟫ := by
      have e1 : ⟪W, W⟫ = ⟪(A + ω • B) + y • (C - B), W⟫ := by rw [← hW]
      rw [e1, inner_add_left, real_inner_smul_left, hWE, mul_zero, add_zero]
    have hW0 : W ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := real_inner_self_pos.2 hW0
    rw [inner_add_left, real_inner_smul_left] at hWW
    linarith


/-- **Crown (1)**: on `RN7`, `r > 1` and `CoreRestDomain` there is `W` with `W . C = W . B`, `N7 . W = 0`,
`W . (A + w B) > 0` and `(x5 - x2) . W > 0` (Astra A29 sec. 1, via the two cap rows and `chi >= 0`). -/
theorem crown_W (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hs : 0 < s) (ht : 0 < t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : 1 < oblX6 x 3) :
    ∃ W : ℝ³, ⟪F.N 7, W⟫ = 0 ∧ ⟪x 6 - x 1, W⟫ = ⟪x 2 - x 1, W⟫ ∧
      0 < ⟪x 0 - x 1, W⟫ + omega3 x * ⟪x 2 - x 1, W⟫ ∧ 0 < ⟪x 5 - x 2, W⟫ := by
  have hO : OB1 x := hCR.1
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨nA, nB, nC⟩ := n7_ABC F
  have R1 := rn7_R1 F hRN
  have hm : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by linarith [hO.1]
  have R3 : 0 ≤ ⟪(x 6 - x 1) - (x 0 - x 1), (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := by
    have := cap_row3 hCR hr
    rwa [show (x 6 - x 1) - (x 0 - x 1) = x 6 - x 0 by abel]
  obtain ⟨W, h7, hCW, hpos, hneg⟩ := crown_abstract (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 5 - x 0)
    (F.N 7) (-F.f 7 (x 1)) (omega3 x) hC.1 hX hY hO.1 hO.2.1 hO.2.2 (gram_AB F) (gram_AC F) R1 R3
    (rn7_chi F hRN R1 hm) (Split16b.capB_pos F hO hRN hs ht hM) (Split16b.capC_nonneg hCR hr) nA nB nC
  refine ⟨W, h7, hCW, hpos, ?_⟩
  rwa [show (x 5 - x 0) + (x 0 - x 1) - (x 2 - x 1) = x 5 - x 2 by abel] at hneg

/-- **K3 test on the crown** (`RN7`, `r > 1`): signs `n5 < 0 < n6`, `n2 < 0` (or `n2, n3 > 0`),
`n3, n4, n8 != 0` at the view `Z` of depths `(H5, 1, 1)` give `Gen.LexAny F`. -/
theorem k3_crown (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hs : 0 < s) (ht : 0 < t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : 1 < oblX6 x 3) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫)
    (n2 : ⟪F.N 2, Z⟫ < 0 ∨ (0 < ⟪F.N 2, Z⟫ ∧ 0 < ⟪F.N 3, Z⟫))
    (n3 : ⟪F.N 3, Z⟫ ≠ 0) (n4 : ⟪F.N 4, Z⟫ ≠ 0) (n8 : ⟪F.N 8, Z⟫ ≠ 0) : Gen.LexAny F := by
  obtain ⟨W, h7, hCW, hpos, hneg⟩ := crown_W F hCR hRN hs ht hM hr
  exact k3_test_of_n7 F hCR.1 (ChainTails3.cbarIn_of_coreRestDomain hCR) Z hZ0 hZ2 hZ6
    (n7_of_foot F W Z h7 hCW hpos hneg hZ0 hZ2 hZ6) n5 n6 n2 n3 n4 n8

/-- **K3 test on the Cell-1 residue** (`Alt236`). -/
theorem k3_cell1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t)
    (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hA : U36g.Alt236 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫)
    (n2 : ⟪F.N 2, Z⟫ < 0 ∨ (0 < ⟪F.N 2, Z⟫ ∧ 0 < ⟪F.N 3, Z⟫))
    (n3 : ⟪F.N 3, Z⟫ ≠ 0) (n4 : ⟪F.N 4, Z⟫ ≠ 0) (n8 : ⟪F.N 8, Z⟫ ≠ 0) : Gen.LexAny F :=
  k3_test_of_n7 F hO hC Z hZ0 hZ2 hZ6 (n7_cell1 F hC.2.2.1 hs0 ht hs hA Z hZ0 hZ2 hZ6) n5 n6 n2 n3 n4 n8


/-! ## Fourth key `N5 ∩ N6` (Astra A29 sec. 3) -/

def n56Rim : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem n56Rim_inj : Function.Injective n56Rim := by decide
theorem n56Rim_cyc : S0xCycUD s0x_S24 n56Rim {1, 3, 4, 5, 6, 7, 8} {0, 2} := by decide +kernel

/-- **`N5 ∩ N6` closer.**  At the view `T`: facets `0, 2` negative, `1, 3, 4, 7, 8` positive, facets `5, 6` tied
(`n5(T) = n6(T) = 0`); the tilt `τ` resolves both ties positively; depths at `T`: `z2 < z5 < z0 = z1`, and at the tilt
`z0 < z1`.  (Astra's example: `T = C - K B`, `τ = -A + h B`, diagonal Gram, `fY < eKX`, `fY > (e-1)KX`.) -/
theorem n5n6_lexAny (F : S0xFac 9 s0x_S24 x) (T τ : ℝ³)
    (n0 : ⟪F.N 0, T⟫ < 0) (n2 : ⟪F.N 2, T⟫ < 0)
    (n1 : 0 < ⟪F.N 1, T⟫) (n3 : 0 < ⟪F.N 3, T⟫) (n4 : 0 < ⟪F.N 4, T⟫) (n7 : 0 < ⟪F.N 7, T⟫)
    (n8 : 0 < ⟪F.N 8, T⟫) (n5 : ⟪F.N 5, T⟫ = 0) (n6 : ⟪F.N 6, T⟫ = 0)
    (t5 : 0 < ⟪F.N 5, τ⟫) (t6 : 0 < ⟪F.N 6, τ⟫)
    (d25 : ⟪x 2, T⟫ < ⟪x 5, T⟫) (d50 : ⟪x 5, T⟫ < ⟪x 0, T⟫) (d01 : ⟪x 0, T⟫ = ⟪x 1, T⟫)
    (e01 : ⟪x 0, τ⟫ < ⟪x 1, τ⟫) : Gen.LexAny F := by
  refine gen_closer F n56Rim (by norm_num) n56Rim_inj _ _ n56Rim_cyc T τ τ ?_ ?_
    [(2, 3), (3, 0), (0, 1)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl n1
    · exact Or.inl n3
    · exact Or.inl n4
    · exact Or.inr ⟨n5, Or.inl t5⟩
    · exact Or.inr ⟨n6, Or.inl t6⟩
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n2)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt d25
    · exact ll_of_lt d50
    · exact ll_of_eq_lt d01 e01

/-! ## Crown K1 four-rim closer (Astra A29 sec. 2) -/

def k1c4Rim : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
theorem k1c4Rim_inj : Function.Injective k1c4Rim := by decide
theorem k1c4Rim_cyc : S0xCycUD s0x_S24 k1c4Rim {2, 3, 6} {0, 1, 4, 5, 7, 8} := by decide +kernel

/-- **Crown K1 four-rim closer.**  Lex view `(T, E, A)` with `E = x6 - x2`, `A = x0 - x1`: at `T` facets `2, 3, 6`
positive, `0, 1, 4, 5, 8` negative, `n7(T) = 0` (and `N7 . E = 0`, `N7 . A < 0` break the tie); depths at `T`:
`z2 < z0 = z4 < z3`, and along `E`, `z0 < z4`.  Rim `0-2-3-4`. -/
theorem k1c4_lexAny (F : S0xFac 9 s0x_S24 x) (T : ℝ³)
    (n2 : 0 < ⟪F.N 2, T⟫) (n3 : 0 < ⟪F.N 3, T⟫) (n6 : 0 < ⟪F.N 6, T⟫)
    (n0 : ⟪F.N 0, T⟫ < 0) (n1 : ⟪F.N 1, T⟫ < 0) (n4 : ⟪F.N 4, T⟫ < 0) (n5 : ⟪F.N 5, T⟫ < 0)
    (n8 : ⟪F.N 8, T⟫ < 0) (n7 : ⟪F.N 7, T⟫ = 0)
    (n7E : ⟪F.N 7, x 6 - x 2⟫ = 0) (n7A : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (d20 : ⟪x 2, T⟫ < ⟪x 0, T⟫) (d04 : ⟪x 0, T⟫ = ⟪x 4, T⟫) (d43 : ⟪x 4, T⟫ < ⟪x 3, T⟫)
    (e04 : ⟪x 0, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫) : Gen.LexAny F := by
  refine gen_closer F k1c4Rim (by norm_num) k1c4Rim_inj _ _ k1c4Rim_cyc T (x 6 - x 2) (x 0 - x 1) ?_ ?_
    [(1, 0), (0, 3), (3, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl n2
    · exact Or.inl n3
    · exact Or.inl n6
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
    · exact Or.inr ⟨by rw [n7, neg_zero], Or.inr ⟨by rw [n7E, neg_zero], neg_pos.2 n7A⟩⟩
    · exact Or.inl (neg_pos.2 n8)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt d20
    · exact ll_of_eq_lt d04 e04
    · exact ll_of_lt d43

end Minimality.K3Common
