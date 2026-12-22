module

public import Minimality.A97
public import Minimality.A86
public import Minimality.O38Pencil
public import Minimality.A92
public import Minimality.A76
public import Minimality.G13Assembly2
public import Minimality.G10DUWire
public import Minimality.A94

@[expose] public section

set_option autoImplicit false

/-!
# A100: leaf b, the weakened facet-025 normal certificate `Sig36` (Astra A97 sec. 1)
Layers: (1) generic tertiary direction, lex-sign dichotomies; (2) six rims 0125, 01625, 06125, 046125, 0625, 04625
(`cnfRU` with all unknown depth orders as clauses); (3) the view `(N2, tilt)`; (4) geometry inputs and assembly.
-/

namespace Minimality.A100g

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97

variable {x : Fin 7 → ℝ³}

theorem span_ABC (hE : (frameE x 1 0 2 6).det ≠ 0) (w : ℝ³) :
    ∃ y : Fin 3 → ℝ, w = y 0 • (x 0 - x 1) + y 1 • (x 2 - x 1) + y 2 • (x 6 - x 1) := by
  refine ⟨(frameE x 1 0 2 6)⁻¹ *ᵥ w.ofLp, ?_⟩
  rw [← Minimality.TailR0Cells.emb_frameE_eq]
  unfold Minimality.RimCell.emb
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hE), Matrix.one_mulVec]

theorem eq_zero_of_perp (hE : (frameE x 1 0 2 6).det ≠ 0) (d : ℝ³) (hA : ⟪d, x 0 - x 1⟫ = 0)
    (hB : ⟪d, x 2 - x 1⟫ = 0) (hC : ⟪d, x 6 - x 1⟫ = 0) : d = 0 := by
  obtain ⟨y, hy⟩ := span_ABC hE d
  have : ⟪d, d⟫ = 0 := by
    calc ⟪d, d⟫ = ⟪d, y 0 • (x 0 - x 1) + y 1 • (x 2 - x 1) + y 2 • (x 6 - x 1)⟫ := by rw [← hy]
      _ = 0 := by simp only [inner_add_right, real_inner_smul_right, hA, hB, hC]; ring
  exact inner_self_eq_zero.1 this

noncomputable def uQ (x : Fin 7 → ℝ³) : ℝ :=
  (Gm x 1 1 * (-Gm x 0 2) + (-Gm x 0 1) * (-Gm x 1 2)) / (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)
noncomputable def vQ (x : Fin 7 → ℝ³) : ℝ :=
  ((-Gm x 0 1) * (-Gm x 0 2) + Gm x 0 0 * (-Gm x 1 2)) / (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)
noncomputable def Qv (x : Fin 7 → ℝ³) : ℝ³ :=
  (x 6 - x 1) + uQ x • (x 0 - x 1) + vQ x • (x 2 - x 1)

theorem uQ_vQ_mu : uQ x + vQ x = mu012 x := by
  rw [mu012_eq, uQ, vQ, ← add_div]; congr 1; ring

theorem Q_perp (hD : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) :
    ⟪Qv x, x 0 - x 1⟫ = 0 ∧ ⟪Qv x, x 2 - x 1⟫ = 0 ∧
      ⟪Qv x, x 6 - x 1⟫ = Gm x 2 2 + uQ x * Gm x 0 2 + vQ x * Gm x 1 2 := by
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  have c0 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := (real_inner_comm _ _).trans g02.symm
  have c1 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := (real_inner_comm _ _).trans g12.symm
  have b0 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := (real_inner_comm _ _).trans g01.symm
  have hD' := hD.ne'
  have hu : uQ x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) = Gm x 1 1 * (-Gm x 0 2) + (-Gm x 0 1) * (-Gm x 1 2) :=
    div_mul_cancel₀ _ hD'
  have hv : vQ x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) = (-Gm x 0 1) * (-Gm x 0 2) + Gm x 0 0 * (-Gm x 1 2) :=
    div_mul_cancel₀ _ hD'
  have k1 : Gm x 0 2 + uQ x * Gm x 0 0 + vQ x * Gm x 0 1 = 0 := by
    have : (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) * (Gm x 0 2 + uQ x * Gm x 0 0 + vQ x * Gm x 0 1) = 0 := by
      linear_combination (Gm x 0 0) * hu + (Gm x 0 1) * hv
    exact (mul_eq_zero.1 this).resolve_left hD'
  have k2 : Gm x 1 2 + uQ x * Gm x 0 1 + vQ x * Gm x 1 1 = 0 := by
    have : (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) * (Gm x 1 2 + uQ x * Gm x 0 1 + vQ x * Gm x 1 1) = 0 := by
      linear_combination (Gm x 0 1) * hu + (Gm x 1 1) * hv
    exact (mul_eq_zero.1 this).resolve_left hD'
  have e1 : ⟪Qv x, x 0 - x 1⟫ = Gm x 0 2 + uQ x * Gm x 0 0 + vQ x * Gm x 0 1 := by
    simp only [Qv, inner_add_left, real_inner_smul_left, c0, b0]; rw [← g00]
  have e2 : ⟪Qv x, x 2 - x 1⟫ = Gm x 1 2 + uQ x * Gm x 0 1 + vQ x * Gm x 1 1 := by
    simp only [Qv, inner_add_left, real_inner_smul_left, c1]; rw [← g11, ← g01]
  refine ⟨by rw [e1]; linarith, by rw [e2]; linarith, ?_⟩
  simp only [Qv, inner_add_left, real_inner_smul_left]; rw [← g22, ← g02, ← g12]

theorem V_pair (hD : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) :
    ⟪V012 x, x 0 - x 1⟫ = M22_012 x ∧ ⟪V012 x, x 2 - x 1⟫ = M22_012 x ∧
      ⟪V012 x, x 6 - x 1⟫ = - M22_012 x * mu012 x := by
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  have b0 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := (real_inner_comm _ _).trans g01.symm
  have hD' := hD.ne'
  have hM : M22_012 x = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := M22_012_eq x
  have p0 : ⟪V012 x, x 0 - x 1⟫ = (Gm x 1 1 - Gm x 0 1) * Gm x 0 0 + (Gm x 0 0 - Gm x 0 1) * Gm x 0 1 := by
    rw [V012_eq]; simp only [inner_add_left, real_inner_smul_left, b0]; rw [← g00]
  have p1 : ⟪V012 x, x 2 - x 1⟫ = (Gm x 1 1 - Gm x 0 1) * Gm x 0 1 + (Gm x 0 0 - Gm x 0 1) * Gm x 1 1 := by
    rw [V012_eq]; simp only [inner_add_left, real_inner_smul_left]; rw [← g11, ← g01]
  have p2 : ⟪V012 x, x 6 - x 1⟫ = (Gm x 1 1 - Gm x 0 1) * Gm x 0 2 + (Gm x 0 0 - Gm x 0 1) * Gm x 1 2 := by
    rw [V012_eq]; simp only [inner_add_left, real_inner_smul_left]; rw [← g02, ← g12]
  refine ⟨by rw [p0, hM]; ring, by rw [p1, hM]; ring, ?_⟩
  rw [p2, mu012_eq, hM]
  have h := div_mul_cancel₀ (((Gm x 1 1 - Gm x 0 1) * -Gm x 0 2 + (Gm x 0 0 - Gm x 0 1) * -Gm x 1 2)) hD'
  linear_combination h

theorem cap5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ∧ 0 ≤ mu012 x ∧ 0 < Yf x 5 2 ∧
      1 < Yf x 5 0 + Yf x 5 1 - Yf x 5 2 * mu012 x := by
  obtain ⟨-, -, hM, hmu⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  have P := (A8.pkg2 hCR hr).2.2.2
  rw [h012_eq F hM22] at P
  refine ⟨hM, by rw [mu012_eq]; exact hmu, ?_, P⟩
  rw [(TailK1aClose.yf_obl F 5).2.2]; exact (M4.type24OfFac F).X6_pos (v := 5) (by decide)

theorem n2_num {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    ⟪F.N 2, x 6 - x 1⟫ + (-F.f 2 (x 1)) * mu012 x < 0 := by
  obtain ⟨hD, hmu, hY, hh5⟩ := cap5 hCR hr
  have c2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have h5 := F.inner_sub 2 5 1
  have h0 := F.inner_sub 2 0 1
  have h2 := F.inner_sub 2 2 1
  rw [F.zero 2 5 (by decide), zero_sub] at h5
  rw [F.zero 2 0 (by decide), zero_sub] at h0
  rw [F.zero 2 2 (by decide), zero_sub] at h2
  have e5 : ⟪F.N 2, x 5 - x 1⟫ = Yf x 5 0 * ⟪F.N 2, x 0 - x 1⟫ + Yf x 5 1 * ⟪F.N 2, x 2 - x 1⟫ +
      Yf x 5 2 * ⟪F.N 2, x 6 - x 1⟫ := by
    rw [a88_xi_eq F 5]; simp only [inner_add_right, real_inner_smul_right]
  rw [h5, h0, h2] at e5
  have : Yf x 5 2 * (⟪F.N 2, x 6 - x 1⟫ + (-F.f 2 (x 1)) * mu012 x) < 0 := by
    nlinarith [mul_pos c2 (show 0 < Yf x 5 0 + Yf x 5 1 - Yf x 5 2 * mu012 x - 1 by linarith)]
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg hY.le hh]

theorem Q_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 < Gm x 2 2 + uQ x * Gm x 0 2 + vQ x * Gm x 1 2 := by
  obtain ⟨hD, -, -, -⟩ := cap5 hCR hr
  obtain ⟨q0, q1, q2⟩ := Q_perp hD
  have h60 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have z1 := F.zero 0 1 (by decide)
  have z0 := F.zero 0 0 (by decide)
  have z2 := F.zero 0 2 (by decide)
  have i0 := F.inner_sub 0 0 1
  have i2 := F.inner_sub 0 2 1
  have i6 := F.inner_sub 0 6 1
  rw [z0, z1, sub_zero] at i0
  rw [z2, z1, sub_zero] at i2
  rw [z1, sub_zero] at i6
  have hQN : ⟪F.N 0, Qv x⟫ = ⟪F.N 0, x 6 - x 1⟫ := by
    simp only [Qv, inner_add_right, real_inner_smul_right, i0, i2]; ring
  have hQ0 : Qv x ≠ 0 := by
    intro h; rw [h, inner_zero_right, i6] at hQN; linarith
  have hQQ : ⟪Qv x, Qv x⟫ = Gm x 2 2 + uQ x * Gm x 0 2 + vQ x * Gm x 1 2 := by
    have e : ⟪Qv x, Qv x⟫ = ⟪Qv x, (x 6 - x 1) + uQ x • (x 0 - x 1) + vQ x • (x 2 - x 1)⟫ := rfl
    rw [e]; simp only [inner_add_right, real_inner_smul_right, q0, q1, q2]; ring
  rw [← hQQ]; exact real_inner_self_pos.2 hQ0

theorem n2_decomp {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ T : ℝ³,
      ⟪F.N 2, T⟫ = (-F.f 2 (x 1) / M22_012 x) * ⟪V012 x, T⟫ - ν * ⟪Qv x, T⟫ := by
  obtain ⟨hD, hmu, hY, hh5⟩ := cap5 hCR hr
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hM : 0 < M22_012 x := by rw [M22_012_eq]; exact hD
  obtain ⟨v0, v1, v2⟩ := V_pair hD
  obtain ⟨q0, q1, q2⟩ := Q_perp hD
  have hq := Q_pos hCR hr
  have hnum := n2_num hCR hr
  have c2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have h0 := F.inner_sub 2 0 1
  have h2 := F.inner_sub 2 2 1
  rw [F.zero 2 0 (by decide), zero_sub] at h0
  rw [F.zero 2 2 (by decide), zero_sub] at h2
  set κ := -F.f 2 (x 1) with hκ
  set q := Gm x 2 2 + uQ x * Gm x 0 2 + vQ x * Gm x 1 2 with hqdef
  set ν := -(⟪F.N 2, x 6 - x 1⟫ + κ * mu012 x) / q with hν
  have hνpos : 0 < ν := div_pos (by linarith) hq
  refine ⟨ν, hνpos, fun T => ?_⟩
  have hz : F.N 2 - ((κ / M22_012 x) • V012 x - ν • Qv x) = 0 := by
    apply eq_zero_of_perp hE
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h0, v0, q0]
      field_simp; ring
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h2, v1, q1]
      field_simp; ring
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, v2, q2]
      rw [hν]; field_simp; ring
  have := sub_eq_zero.1 hz
  rw [this, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

/-- all pairings `⟪N_k, N2⟫` through the decomposition of `N2` (`R = P - h Q`, Astra A97 (3)). -/
theorem inner_N2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ k : Fin 9, ⟪F.N k, F.N 2⟫ =
      (-F.f 2 (x 1) / M22_012 x) *
        ((Gm x 1 1 - Gm x 0 1) * ⟪F.N k, x 0 - x 1⟫ + (Gm x 0 0 - Gm x 0 1) * ⟪F.N k, x 2 - x 1⟫) -
      ν * (⟪F.N k, x 6 - x 1⟫ + uQ x * ⟪F.N k, x 0 - x 1⟫ + vQ x * ⟪F.N k, x 2 - x 1⟫) := by
  obtain ⟨ν, hν, h⟩ := n2_decomp hCR hr
  refine ⟨ν, hν, fun k => ?_⟩
  rw [real_inner_comm, h]
  have e1 : ⟪V012 x, F.N k⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N k, x 0 - x 1⟫ + (Gm x 0 0 - Gm x 0 1) * ⟪F.N k, x 2 - x 1⟫ := by
    rw [V012_eq]; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (F.N k) (x 0 - x 1), real_inner_comm (F.N k) (x 2 - x 1)]
  have e2 : ⟪Qv x, F.N k⟫ = ⟪F.N k, x 6 - x 1⟫ + uQ x * ⟪F.N k, x 0 - x 1⟫ + vQ x * ⟪F.N k, x 2 - x 1⟫ := by
    unfold Qv; simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (F.N k) (x 0 - x 1), real_inner_comm (F.N k) (x 2 - x 1), real_inner_comm (F.N k) (x 6 - x 1)]
  rw [e1, e2]

theorem m_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    F.f 2 (x 6) < F.f 2 (x 1) := by
  obtain ⟨hD, hmu, hY, hh5⟩ := cap5 hCR hr
  have := n2_C_neg F (by nlinarith [mul_nonneg hY.le hmu]) hY
  rw [F.inner_sub] at this; linarith

theorem uv_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 ≤ uQ x ∧ 0 ≤ vQ x := by
  obtain ⟨hD, -, -, -⟩ := cap5 hCR hr
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hCR.1
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg g11.le (neg_nonneg.2 g02), mul_nonneg (neg_nonneg.2 g01) (neg_nonneg.2 g12)]) hD.le
  · exact div_nonneg (by nlinarith [mul_nonneg (neg_nonneg.2 g01) (neg_nonneg.2 g02), mul_nonneg g00.le (neg_nonneg.2 g12)]) hD.le

theorem n7_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : Yf x 3 1 ≤ 1)
    (hr : Yf x 3 2 ≤ 1) : ⟪F.N 7, F.N 2⟫ < 0 := by
  obtain ⟨ν, hν, h⟩ := inner_N2 hCR hr
  obtain ⟨hD, hmu, hY, hh5⟩ := cap5 hCR hr
  obtain ⟨hu, hv⟩ := uv_nonneg hCR hr
  have hM : 0 < M22_012 x := by rw [M22_012_eq]; exact hD
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hCR.1
  obtain ⟨-, -, hAp, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  obtain ⟨hA012, hB012, -, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  obtain ⟨hbox, -, h3, -⟩ := A8.pkg2 hCR hr
  have hM22 : M22_012 x ≠ 0 := hM.ne'
  rw [h012_eq F hM22] at h3
  have hy := TailK1aClose.yf_obl F 3
  have hp : 0 < Yf x 3 0 := by rw [hy.1]; exact (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hr0 : 0 ≤ Yf x 3 2 := by rw [hy.2.2]; exact ((M4.type24OfFac F).X6_pos (v := 3) (by decide)).le
  have uvmu : uQ x + vQ x = mu012 x := uQ_vQ_mu
  have c7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have i2 := F.inner_sub 7 2 1
  have i6 := F.inner_sub 7 6 1
  have i3 := F.inner_sub 7 3 1
  rw [F.zero 7 2 (by decide), zero_sub] at i2
  rw [F.zero 7 6 (by decide), zero_sub] at i6
  rw [F.zero 7 3 (by decide), zero_sub] at i3
  have e3 : ⟪F.N 7, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 7, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [a88_xi_eq F 3]; simp only [inner_add_right, real_inner_smul_right]
  have bv : ⟪F.N 7, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 7, x 0 - x 1⟫ + (Gm x 0 0 - Gm x 0 1) * ⟪F.N 7, x 2 - x 1⟫ := by
    rw [V012_eq]; simp only [inner_add_right, real_inner_smul_right]
  have hb := hbox.2
  rw [bv] at hb
  rw [h 7, i2, i6]
  simp only [i2, i6] at hb e3
  set κ7 := -F.f 7 (x 1) with hκ7
  set a7 := ⟪F.N 7, x 0 - x 1⟫ with ha7
  -- p * S > 0
  have hS : 0 < κ7 + uQ x * a7 + vQ x * κ7 := by
    have pa : Yf x 3 0 * a7 = κ7 * (1 - Yf x 3 1 - Yf x 3 2) := by rw [i3] at e3; linarith
    have key : Yf x 3 0 * (κ7 + uQ x * a7 + vQ x * κ7) ≥ κ7 * (Yf x 3 0 - Yf x 3 2 * mu012 x) := by
      have e : Yf x 3 0 * (κ7 + uQ x * a7 + vQ x * κ7) - κ7 * (Yf x 3 0 - Yf x 3 2 * mu012 x) =
          κ7 * (uQ x * (1 - Yf x 3 1) + vQ x * (Yf x 3 0 + Yf x 3 2)) := by
        rw [← uvmu]; linear_combination (uQ x) * pa
      have : 0 ≤ κ7 * (uQ x * (1 - Yf x 3 1) + vQ x * (Yf x 3 0 + Yf x 3 2)) :=
        mul_nonneg c7.le (add_nonneg (mul_nonneg hu (sub_nonneg.2 hq)) (mul_nonneg hv (by linarith)))
      linarith
    have hpos : 0 < κ7 * (Yf x 3 0 - Yf x 3 2 * mu012 x) :=
      mul_pos c7 (by linarith only [h3, hq])
    exact pos_of_mul_pos_right (hpos.trans_le key) hp.le
  have hcoef : 0 ≤ -F.f 2 (x 1) / M22_012 x := div_nonneg (neg_pos.2 (F.neg 2 1 (by decide))).le hM.le
  have := mul_nonpos_of_nonneg_of_nonpos hcoef hb
  linarith only [this, mul_pos hν hS]

theorem yf3_pos {F : S0xFac 9 s0x_S24 x} : 0 < Yf x 3 0 ∧ 0 < Yf x 3 1 ∧ 0 < Yf x 3 2 := by
  have hy := TailK1aClose.yf_obl F 3
  refine ⟨?_, ?_, ?_⟩
  · rw [hy.1]; exact (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  · rw [hy.2.1]; exact (M4.type24OfFac F).X2_pos (v := 3) (by decide)
  · rw [hy.2.2]; exact (M4.type24OfFac F).X6_pos (v := 3) (by decide)

end Minimality.A100g

namespace Minimality.A100

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.O38Pencil Minimality.A94
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### (1) generic direction and dichotomies -/

theorem lexpos3_dich {a b c : ℝ} (hc : c ≠ 0) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  unfold LexPos3
  rcases lt_trichotomy a 0 with h | h | h
  · right; exact Or.inl (by linarith)
  · rcases lt_trichotomy b 0 with h1 | h1 | h1
    · right; exact Or.inr ⟨by simp [h], Or.inl (by linarith)⟩
    · rcases lt_trichotomy c 0 with h2 | h2 | h2
      · right; exact Or.inr ⟨by simp [h], Or.inr ⟨by simp [h1], by linarith⟩⟩
      · exact absurd h2 hc
      · left; exact Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩
    · left; exact Or.inr ⟨h, Or.inl h1⟩
  · left; exact Or.inl h

theorem lexpos3_nonneg {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

theorem N_ne_zero100 (F : S0xFac 9 s0x_S24 x) (k : Fin 9) : F.N k ≠ 0 := by
  have hq : ∃ q : Fin 7, q ∉ s0x_S24 k := by revert k; decide
  have hp : ∃ p : Fin 7, p ∈ s0x_S24 k := by revert k; decide
  obtain ⟨q, hq⟩ := hq
  obtain ⟨p, hp⟩ := hp
  intro h
  have := F.inner_sub k q p
  rw [h, inner_zero_left, F.zero k p hp] at this
  have := F.neg k q hq
  linarith

theorem x_ne (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (h : v ≠ w) : x v - x w ≠ 0 := by
  have : ∃ a : Fin 9, v ∈ s0x_S24 a ∧ w ∉ s0x_S24 a := by revert v w h; decide
  obtain ⟨a, hv, hw⟩ := this
  intro h0
  have := F.inner_sub a v w
  rw [h0, inner_zero_right, F.zero a v hv] at this
  have := F.neg a w hw
  linarith

theorem generic_e (F : S0xFac 9 s0x_S24 x) :
    ∃ e : ℝ³, (∀ k : Fin 9, ⟪F.N k, e⟫ ≠ 0) ∧ ∀ v w : Fin 7, v ≠ w → ⟪x w - x v, e⟫ ≠ 0 := by
  let ι := Fin 9 ⊕ {p : Fin 7 × Fin 7 // p.1 ≠ p.2}
  let vec : ι → ℝ³ := Sum.elim (fun k => F.N k) (fun p => x p.1.2 - x p.1.1)
  obtain ⟨e, -, he⟩ := Minimality.exists_avoid_kernels (ι := ι) (fun i => innerₗ ℝ³ (vec i))
    (fun i hi => by
      have h1 := LinearMap.congr_fun hi (vec i)
      simp only [innerₗ_apply_apply, LinearMap.zero_apply, inner_self_eq_zero] at h1
      rcases i with k | p
      · exact N_ne_zero100 F k h1
      · exact x_ne F (Ne.symm p.2) h1) isOpen_univ Set.univ_nonempty
  refine ⟨e, fun k => ?_, fun v w hvw => ?_⟩
  · simpa [innerₗ_apply_apply, vec] using he (Sum.inl k)
  · exact he (Sum.inr ⟨(v, w), hvw⟩)

/-! ### (2) the six rims -/

def Q2a (a c : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < c)
theorem Q2a.lex {a c : ℝ} (e' : ℝ) (h : Q2a a c) : LexPos3 a c e' :=
  h.imp id (fun h => ⟨h.1, Or.inl h.2⟩)

def Zl100 (x : Fin 7 → ℝ³) (b d e : ℝ³) (v w : Fin 7) : Prop := LexLt3 (zt x b d e v) (zt x b d e w)
/-- two-level depth comparison `z v < z w` -/
def DL (x : Fin 7 → ℝ³) (b d : ℝ³) (v w : Fin 7) : Prop :=
  Q2a (⟪x w, b⟫ - ⟪x v, b⟫) (⟪x w, d⟫ - ⟪x v, d⟫)
theorem DL.zl {b d : ℝ³} (e : ℝ³) {v w : Fin 7} (h : DL x b d v w) : Zl100 x b d e v w :=
  Q2a.lex _ h

def rm0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem rm0125_inj : Function.Injective rm0125 := by decide
theorem rm0125_cyc : S0xCycUD s0x_S24 rm0125 ({0, 2} : Finset (Fin 9)) {1, 3, 5, 6} := by decide +kernel
theorem rm0125_ok : cnfRU 4 [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]] = true := by decide +kernel

def rm06125 : ZMod 5 → Fin 7 := ![0, 6, 1, 2, 5]
theorem rm06125_inj : Function.Injective rm06125 := by decide
theorem rm06125_cyc : S0xCycUD s0x_S24 rm06125 ({0, 1, 2} : Finset (Fin 9)) {3, 4, 5, 6} := by decide +kernel
theorem rm06125_ok : cnfRU 5 [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]] = true := by decide +kernel

/-! ### dispatcher over the lex signs of facets 1, 5, 4 -/

/-! ### (3) the view `(N2, tilt)` for `Sig36` -/

/-! ### (4) geometry inputs from the leaf hypotheses (Astra A97 sec. 1a, 1b) -/

def LeafHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  T24.Corner.CoreRestDomain x F s t ∧ Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ U36g.Residue236 F ∧ Res236K.P4 x ≤ 0 ∧
    Res236K.P5 x ≤ 0 ∧ 0 ≤ A59.J8 F ∧ 0 ≤ A59.J8 (Sym.sym24 F) ∧ s < 1 ∧ t < 1 ∧
    ¬ EdgeOrbitMirror.OrientA x s ∧ ¬ EdgeOrbitMirror.OrientB x t ∧
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) ∧ oblX0 x 3 < 1 ∧ A65.tau x ≤ 0

/-- (4d) `m > 0`: `f2(x6) < f2(x1)` (`A97.n2_C_neg` from `h012 x 5 > 1`, `Yf x 5 2 > 0`, `mu >= 0`). -/
theorem m_pos (h : LeafHyp x F s t) : F.f 2 (x 6) < F.f 2 (x 1) := A100g.m_pos h.1 h.2.2.1

/-! ### (5) the reciprocal side (A86.recipSplitWJ, Astra A100 sec. 1) -/

end Minimality.A100
