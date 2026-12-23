module

public import Minimality.LeafBP0
public import Minimality.LeafBP4b
public import Minimality.LeafBP7
public import Minimality.A46b
public import Minimality.HB

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.JE

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.LexCell Minimality.O38Pencil Minimality.T24.ViewGen Minimality.A100 Minimality.TailK2Close
  Minimality.T24.Corner Minimality.CoverOB1 Minimality.LeafB.P4b
  Minimality.Frame Minimality.A66 Minimality.A635 Minimality.C2E36 Minimality.FootView012
open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-! ### scalars (Astra A135 sec. 1a): `E = B.N`, `D = C.N`, `D' = B.M`, `E' = C.M`, `N = x5 - x0`, `M = x4 - x0` -/

noncomputable def EE (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 5 - x 0⟫
noncomputable def DD (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 5 - x 0⟫
noncomputable def DP (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 4 - x 0⟫
noncomputable def EP (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 4 - x 0⟫

/-- the inputs of (6) that come from other Parts: `E > 0`, `D < E` (`nu_pos`), `D' > 0`, `D' < E'`. -/
def SixIn (x : Fin 7 → ℝ³) : Prop := 0 < EE x ∧ DD x < EE x ∧ 0 < DP x ∧ DP x < EP x

/-- the pencil direction `T(y) = y B - C` -/
noncomputable def bv (x : Fin 7 → ℝ³) (y : ℝ) : ℝ³ := y • (x 2 - x 1) - (x 6 - x 1)

/-! ### rims -/

/-! ### inner products with the pencil -/

theorem e0 (y : ℝ) : ⟪x 0 - x 1, bv x y⟫ = y * Gm x 0 1 - Gm x 0 2 := by
  obtain ⟨-, g01, g02, -⟩ := A88.gm_inner x
  unfold bv; rw [inner_sub_right, real_inner_smul_right, g01, g02]

theorem e2 (y : ℝ) : ⟪x 2 - x 1, bv x y⟫ = y * Gm x 1 1 - Gm x 1 2 := by
  obtain ⟨-, -, -, g11, g12, -⟩ := A88.gm_inner x
  unfold bv; rw [inner_sub_right, real_inner_smul_right, g11, g12]

theorem e5 (y : ℝ) : ⟪x 5 - x 0, bv x y⟫ = y * EE x - DD x := by
  unfold bv EE DD
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 5 - x 0) (x 2 - x 1),
    real_inner_comm (x 5 - x 0) (x 6 - x 1)]

theorem e4 (y : ℝ) : ⟪x 4 - x 0, bv x y⟫ = y * DP x - EP x := by
  unfold bv DP EP
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 4 - x 0) (x 2 - x 1),
    real_inner_comm (x 4 - x 0) (x 6 - x 1)]

/-! ### facet signs along the pencil, `0 < y < 1` -/

section facets
variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

end facets

/-! ### the two rims -/

/-! ### cut (6) -/

/-! ### (10) -/

/-! ### reduction of Part 10 -/

/-! ### SixIn on PW -/

theorem E_pos_scalar {g X Y i j k w d e f : ℝ} (hg : 0 < g) (hX : 0 < X) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hw : 0 < w)
    (hG : 0 < e + f + (1 - d) * w) (hYj : 0 < Y + j)
    (hrow : (e + f + d - 1) * (g + i) ≤ (e + f + d - 1) * w * (X + i) - (1 + w) * f * (X + i - j + k))
    (hcap : ((1 - d) * g + e * i + f * j) * (Y + j) ≤ (g + j) * (f * Y + (1 - d) * j - e * k))
    (hν : 0 < (e * X + (1 - d) * i - f * k) - (f * Y + (1 - d) * j - e * k)) :
    0 < e * X + (1 - d) * i - f * k := by
  have hEF : (e + f + (1 - d) * w) * (g + X + 2 * i) ≤
      (1 + w) * ((e * X + (1 - d) * i - f * k) + ((1 - d) * g + e * i + f * j)) := by
    nlinarith [hrow]
  have hpos : 0 < (e + f + (1 - d) * w) * (g + X + 2 * i) := mul_pos hG (by linarith)
  have hEF0 : 0 < (e * X + (1 - d) * i - f * k) + ((1 - d) * g + e * i + f * j) := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + w by linarith) (neg_nonneg.2 hc)]
  by_contra hE; push Not at hE
  have hD : f * Y + (1 - d) * j - e * k < 0 := by linarith
  have hF : (1 - d) * g + e * i + f * j < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hc hYj.le, mul_neg_of_pos_of_neg (show 0 < g + j by linarith) hD]
  linarith

theorem DP_pos_scalar {g X i j k b c α : ℝ} (hg : 0 < g) (hX : 0 < X) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hc : 0 < c) (hα : 0 < α) (hT : 0 < g * X - i ^ 2)
    (hcap : c * ((X + i) * j + (g + i) * k) ≤ (b - α) * (g * X - i ^ 2)) :
    0 < b * X + α * i - c * k := by
  have h0 : 0 ≤ c * ((X + i) * j) := mul_nonneg hc.le (mul_nonneg (by linarith) hj)
  have hb : 0 ≤ b - α := by
    by_contra h; push Not at h
    nlinarith [mul_neg_of_neg_of_pos h hT, mul_nonneg hc.le (mul_nonneg (by linarith : (0:ℝ) ≤ g + i) hk)]
  have h1 : c * ((g + i) * k) ≤ (b - α) * (g * X - i ^ 2) := by nlinarith
  have h2 : (b - α) * (g * X - i ^ 2) ≤ (b - α) * ((g + i) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hi hX.le, sq_nonneg i]) hb
  have h3 : (g + i) * (c * k) ≤ (g + i) * ((b - α) * X) := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 (by linarith : 0 < g + i)
  nlinarith [mul_pos hα (show 0 < X + i by linarith)]

theorem n7_coef (F : S0xFac 9 s0x_S24 x) (hB : 0 < ⟪F.N 7, x 5 - x 0⟫) :
    0 < oblX2 x 5 + oblX6 x 5 + (1 - oblX0 x 5) * omega3 x := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hpw := omega3_mul_X0 F
  have hk : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have c5 : ⟪F.N 7, x 5 - x 1⟫ = F.f 7 (x 5) - F.f 7 (x 1) := F.inner_sub _ _ _
  have c3 : ⟪F.N 7, x 3 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have c2 : ⟪F.N 7, x 2 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have c6 : ⟪F.N 7, x 6 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have e3 := coord_eq F 3
  have e5 := coord_eq F 5
  have c0 := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e3
  have c5' := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e5
  simp only [inner_add_right, real_inner_smul_right] at c0 c5'
  rw [c3, c2, c6] at c0
  rw [c5, c2, c6] at c5'
  have ha0' : ⟪F.N 7, x 0 - x 1⟫ = F.f 7 (x 0) - F.f 7 (x 1) := F.inner_sub _ _ _
  have hB' : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub _ _ _
  set a0 := ⟪F.N 7, x 0 - x 1⟫
  set κ := - F.f 7 (x 1) with hκ
  have hκp : 0 < κ := by rw [hκ]; linarith
  have ha0 : a0 = - omega3 x * κ := by
    have : oblX0 x 3 * (a0 + omega3 x * κ) = 0 := by
      nlinarith [hpw]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have h5 : F.f 7 (x 5) = κ * (-(oblX0 x 5) * omega3 x + oblX2 x 5 + oblX6 x 5 - 1) := by
    have : (F.f 7 (x 5) - F.f 7 (x 1)) = oblX0 x 5 * a0 + oblX2 x 5 * κ + oblX6 x 5 * κ := by linarith
    rw [ha0] at this; rw [hκ] at this ⊢; linarith
  have h0 : F.f 7 (x 0) = -κ - omega3 x * κ := by linarith
  have key : ⟪F.N 7, x 5 - x 0⟫ = κ * (oblX2 x 5 + oblX6 x 5 + (1 - oblX0 x 5) * omega3 x) := by
    rw [hB', h5, h0]; ring
  rw [key] at hB
  exact (pos_iff_pos_of_mul_pos hB).1 hκp

theorem cap4v {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) :
    oblX6 x 4 * ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) ≤
      (oblX2 x 4 - (1 - oblX0 x 4)) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  have P := (A8.pkg2 hCR hr).2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at P
  obtain ⟨b0, b1, b2⟩ := TailK1aClose.yf_obl F 4
  rw [mu012_eq, b0, b1, b2] at P
  have hT : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := hM
  have P2 : oblX6 x 4 * (((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)) ≤ oblX2 x 4 - (1 - oblX0 x 4) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hT] at P2
  exact P2

theorem sixIn_PW {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : SixIn x := by
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hj, hi', -⟩ := A81.ingredients F hCR hq hr
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have Tt := M4.type24OfFac F
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have hn5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]; module
  have hn4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, coord_eq F 4]; module
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hC : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have hEE : EE x = oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) - oblX6 x 5 * (-Gm x 1 2) := by
    unfold EE; rw [real_inner_comm (x 5 - x 0) (x 2 - x 1)] at *
    rw [← real_inner_comm (x 5 - x 0) (x 2 - x 1)]
    conv_lhs => rw [hB, hn5]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hDD : DD x = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) - oblX2 x 5 * (-Gm x 1 2) := by
    unfold DD
    conv_lhs => rw [hC, hn5]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hDP : DP x = oblX2 x 4 * Gm x 1 1 + (1 - oblX0 x 4) * (-Gm x 0 1) - oblX6 x 4 * (-Gm x 1 2) := by
    unfold DP
    conv_lhs => rw [hB, hn4]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hEP : EP x = oblX6 x 4 * Gm x 2 2 + (1 - oblX0 x 4) * (-Gm x 0 2) - oblX2 x 4 * (-Gm x 1 2) := by
    unfold EP
    conv_lhs => rw [hC, hn4]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hν := A46b.nu_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).2
  have hρ := A46b.rho_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).1
  have hν' : DD x < EE x := by
    have : ⟪x 5 - x 0, x 2 - x 6⟫ = EE x - DD x := by
      unfold EE DD
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
        real_inner_comm (x 5 - x 0) (x 2 - x 1), real_inner_comm (x 5 - x 0) (x 6 - x 1)]
    linarith
  have hρ' : DP x < EP x := by
    have : ⟪x 4 - x 0, x 2 - x 6⟫ = DP x - EP x := by
      unfold DP EP
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
        real_inner_comm (x 4 - x 0) (x 2 - x 1), real_inner_comm (x 4 - x 0) (x 6 - x 1)]
    linarith
  refine ⟨?_, hν', ?_, hρ'⟩
  · -- E > 0
    have hG := n7_coef F (HB.hB_of_core hCR hq hr).2
    have hcap := cap5v hCR hq
    obtain ⟨hC5, hA20⟩ := a20row hCR hq hr h.res
    have hYj : 0 < Gm x 2 2 + -Gm x 0 2 := by linarith
    rw [hEE]
    refine E_pos_scalar (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1)
      (j := -Gm x 0 2) (k := -Gm x 1 2) (w := omega3 x) (d := oblX0 x 5) (e := oblX2 x 5)
      (f := oblX6 x 5) g00 g11 i0 j0 hw hG hYj (by linarith [hA20]) (by linarith [hcap]) ?_
    rw [hEE, hDD] at hν'
    linarith
  · -- D' > 0
    have hα : 0 < 1 - oblX0 x 4 := by
      have := pa_lt h
      have := h.p1
      linarith
    have hcap := cap4v hCR hr
    obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
    rw [hDP]
    exact DP_pos_scalar (g := Gm x 0 0) (X := Gm x 1 1) (i := -Gm x 0 1) (j := -Gm x 0 2)
      (k := -Gm x 1 2) (b := oblX2 x 4) (c := oblX6 x 4) (α := 1 - oblX0 x 4) g00 g11 i0 j0 k0 hc hα
      (by simpa using hM) (by linarith [hcap])

end Minimality.LeafB.JE
