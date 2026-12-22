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

theorem n0_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 < ⟪F.N 0, F.N 2⟫ := by
  obtain ⟨ν, hν, h⟩ := inner_N2 hCR hr
  rw [h 0]
  have z0 := F.zero 0 0 (by decide)
  have z1 := F.zero 0 1 (by decide)
  have z2 := F.zero 0 2 (by decide)
  have h60 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  rw [F.inner_sub, F.inner_sub, F.inner_sub, z0, z1, z2]
  nlinarith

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

/-- pure real core of Astra A97 (5) -/
theorem n8_core (p q r a b c u v U V I J x y : ℝ) (hp1 : p < 1) (hr0 : 0 < r)
    (ha : 0 < a) (hb1 : b ≤ 1) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h2a : r * (u + v) < p + q - 1) (h2b : c * (u + v) ≤ a + b - 1) (hpr : 1 < p + r)
    (hx : -u < x) (hy : -v < y) (hy0 : y ≤ 0) (h3 : x + U * y ≤ V) (hV : p + U * q + V * r = 1)
    (hV1 : V < 1) (hI : I < 1) (hJ0 : 0 ≤ J) (hJ1 : J < 1)
    (e2 : a * I + b * J = 1 - c) : I * x + J * y < 1 := by
  have hJy : J * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hJ0 hy0
  rcases le_or_gt 0 x with hx0 | hx0
  · have hrv : r * v < q := by linarith only [h2a, hp1, mul_nonneg hr0.le hu]
    have hry : 0 < q + r * y := by linarith only [hrv, mul_lt_mul_of_pos_left hy hr0]
    have hx1 : x < 1 := by
      rcases le_or_gt U 0 with hU | hU
      · linarith only [h3, hV1, mul_nonneg_of_nonpos_of_nonpos hU hy0]
      · have := mul_le_mul_of_nonneg_left h3 hr0.le
        exact lt_of_mul_lt_mul_left (by linarith only [hV, hpr, this, mul_pos hU hry]) hr0.le
    linarith only [hx1, hJy, mul_nonneg (sub_nonneg.2 hI.le) hx0]
  · set k := -x with hk
    have hk0 : 0 < k := by linarith
    have hku : k < u := by linarith
    by_cases hI0 : 0 ≤ I
    · exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hI0 hx0.le) hJy).trans_lt zero_lt_one
    · push Not at hI0
      have h1 : -I * a < c := by linarith only [e2, hJ1, mul_nonneg hJ0 (sub_nonneg.2 hb1)]
      have h2 : k * c < a := by linarith only [h2b, hb1, mul_pos hc (sub_pos.2 hku), mul_nonneg hc.le hv]
      have h3' : (-I * a) * (k * c) < c * a := by
        have := mul_lt_mul_of_pos_right h1 (mul_pos hk0 hc)
        have hB := mul_lt_mul_of_pos_left h2 hc
        linarith only [this, hB]
      have h4 : -I * k < 1 := by
        have : (-I * k) * (a * c) < 1 * (a * c) := by linarith only [h3']
        exact lt_of_mul_lt_mul_right this (mul_pos ha hc).le
      rw [hk] at h4
      linarith only [h4, hJy]


theorem b_le_q {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    Yf x 4 1 ≤ Yf x 3 1 := by
  have hch := Minimality.T24.chamber24_of_hole hCR
  have := hch.noCell.1.2.2.2.1
  have hq := hch.cham.qb
  simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q] at this
  simp only [Yf]; linarith

theorem yf3_pos {F : S0xFac 9 s0x_S24 x} : 0 < Yf x 3 0 ∧ 0 < Yf x 3 1 ∧ 0 < Yf x 3 2 := by
  have hy := TailK1aClose.yf_obl F 3
  refine ⟨?_, ?_, ?_⟩
  · rw [hy.1]; exact (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  · rw [hy.2.1]; exact (M4.type24OfFac F).X2_pos (v := 3) (by decide)
  · rw [hy.2.2]; exact (M4.type24OfFac F).X6_pos (v := 3) (by decide)

theorem yf4_pos {F : S0xFac 9 s0x_S24 x} : 0 < Yf x 4 0 ∧ 0 < Yf x 4 1 ∧ 0 < Yf x 4 2 := by
  have hy := TailK1aClose.yf_obl F 4
  refine ⟨?_, ?_, ?_⟩
  · rw [hy.1]; exact (M4.type24OfFac F).X0_pos (v := 4) (by decide)
  · rw [hy.2.1]; exact (M4.type24OfFac F).X2_pos (v := 4) (by decide)
  · rw [hy.2.2]; exact (M4.type24OfFac F).X6_pos (v := 4) (by decide)

/-- Astra A97 (5): `n3(R) <= 0`, `y <= 0` give `n8(R) < 0` (uses `J8 >= 0`, `p < 1`, `q,r <= 1`, `b <= q`). -/
theorem n8_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : Yf x 3 1 ≤ 1)
    (hr : Yf x 3 2 ≤ 1) (hJ : 0 ≤ A59.J8 F) (hp : oblX0 x 3 < 1) :
    ⟪F.N 3, F.N 2⟫ ≤ 0 → 0 ≤ ⟪F.N 1, F.N 2⟫ → ⟪F.N 8, F.N 2⟫ < 0 := by
  intro hn3 hn1
  obtain ⟨ν, hν, h⟩ := inner_N2 hCR hr
  obtain ⟨hD, hmu, hY, hh5⟩ := cap5 hCR hr
  obtain ⟨hu, hv⟩ := uv_nonneg hCR hr
  have hM : 0 < M22_012 x := by rw [M22_012_eq]; exact hD
  obtain ⟨hA012, hB012, -, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  obtain ⟨hbox, h4, h3, -⟩ := A8.pkg2 hCR hr
  have hM22 : M22_012 x ≠ 0 := hM.ne'
  rw [h012_eq F hM22] at h3 h4
  have uvmu : uQ x + vQ x = mu012 x := uQ_vQ_mu
  obtain ⟨hp0, hq0, hr0⟩ := yf3_pos (F := F)
  obtain ⟨ha0, hb0, hc0⟩ := yf4_pos (F := F)
  have hb1 : Yf x 4 1 ≤ 1 := (b_le_q hCR).trans hq
  have hp1 : Yf x 3 0 < 1 := by rw [(TailK1aClose.yf_obl F 3).1]; exact hp
  have hpr := (A11.pq_pr_gt hCR hq hr).2
  have hκ : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  set κ := -F.f 2 (x 1) with hκdef
  have hα0 : 0 < κ / M22_012 x * (Gm x 1 1 - Gm x 0 1) := mul_pos (div_pos hκ hM) hA012
  have hβ0 : 0 < κ / M22_012 x * (Gm x 0 0 - Gm x 0 1) := mul_pos (div_pos hκ hM) hB012
  obtain ⟨xx, hxx⟩ : ∃ xx, ν * xx = κ / M22_012 x * (Gm x 1 1 - Gm x 0 1) - ν * uQ x :=
    ⟨_, mul_div_cancel₀ _ hν.ne'⟩
  obtain ⟨yy, hyy⟩ : ∃ yy, ν * yy = κ / M22_012 x * (Gm x 0 0 - Gm x 0 1) - ν * vQ x :=
    ⟨_, mul_div_cancel₀ _ hν.ne'⟩
  have hkey : ∀ k : Fin 9, ⟪F.N k, F.N 2⟫ =
      ν * (xx * ⟪F.N k, x 0 - x 1⟫ + yy * ⟪F.N k, x 2 - x 1⟫ - ⟪F.N k, x 6 - x 1⟫) := by
    intro k
    rw [h k]
    linear_combination (-⟪F.N k, x 0 - x 1⟫) * hxx + (-⟪F.N k, x 2 - x 1⟫) * hyy
  have hx : -uQ x < xx := by
    by_contra hh; push Not at hh; linarith only [hxx, hα0, mul_le_mul_of_nonneg_left hh hν.le]
  have hy : -vQ x < yy := by
    by_contra hh; push Not at hh; linarith only [hyy, hβ0, mul_le_mul_of_nonneg_left hh hν.le]
  -- facet 1
  have hy0 : yy ≤ 0 := by
    have i0 := F.inner_sub 1 0 1
    have i6 := F.inner_sub 1 6 1
    have i2 := F.inner_sub 1 2 1
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_zero] at i0
    rw [F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero] at i6
    have n2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    rw [F.zero 1 1 (by decide), sub_zero] at i2
    rw [hkey 1, i0, i6, i2] at hn1
    by_contra hh; push Not at hh
    linarith only [hn1, mul_neg_of_pos_of_neg (mul_pos hν hh) n2]
  -- facet 3
  have hκ3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  set κ3 := -F.f 3 (x 1) with hκ3d
  have a3 : ⟪F.N 3, x 0 - x 1⟫ = κ3 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; simp [hκ3d]
  have c3 : ⟪F.N 3, x 6 - x 1⟫ < κ3 := by
    rw [F.inner_sub]
    have := F.neg 3 6 (by decide); simp only [hκ3d]; linarith
  have e3 : ⟪F.N 3, x 3 - x 1⟫ = κ3 := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; simp [hκ3d]
  have e3' : ⟪F.N 3, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 3, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 3, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 3, x 6 - x 1⟫ := by
    rw [a88_xi_eq F 3]; simp only [inner_add_right, real_inner_smul_right]
  rw [e3, a3] at e3'
  set b3 := ⟪F.N 3, x 2 - x 1⟫ with hb3
  set c3v := ⟪F.N 3, x 6 - x 1⟫ with hc3v
  have hn3' : xx + (b3 / κ3) * yy ≤ c3v / κ3 := by
    rw [hkey 3, a3] at hn3
    have h' : xx * κ3 + yy * b3 - c3v ≤ 0 := by
      by_contra hh; push Not at hh; linarith [mul_pos hν hh]
    have e : xx + (b3 / κ3) * yy - c3v / κ3 = (xx * κ3 + yy * b3 - c3v) / κ3 := by
      field_simp
    have := div_nonpos_of_nonpos_of_nonneg h' hκ3.le
    linarith
  have hV : Yf x 3 0 + (b3 / κ3) * Yf x 3 1 + (c3v / κ3) * Yf x 3 2 = 1 := by
    field_simp; linarith
  -- facet 8
  have hκ8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  set κ8 := -F.f 8 (x 1) with hκ8d
  have c8 : ⟪F.N 8, x 6 - x 1⟫ = κ8 := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; simp [hκ8d]
  have a8 : ⟪F.N 8, x 0 - x 1⟫ < κ8 := by
    rw [F.inner_sub]; have := F.neg 8 0 (by decide); simp only [hκ8d]; linarith
  have e8 : ⟪F.N 8, x 3 - x 1⟫ = κ8 := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; simp [hκ8d]
  have e8' : ⟪F.N 8, x 4 - x 1⟫ = κ8 := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; simp [hκ8d]
  have x3e : ⟪F.N 8, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 8, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 8, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [a88_xi_eq F 3]; simp only [inner_add_right, real_inner_smul_right]
  have x4e : ⟪F.N 8, x 4 - x 1⟫ = Yf x 4 0 * ⟪F.N 8, x 0 - x 1⟫ + Yf x 4 1 * ⟪F.N 8, x 2 - x 1⟫ +
      Yf x 4 2 * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [a88_xi_eq F 4]; simp only [inner_add_right, real_inner_smul_right]
  rw [e8, c8] at x3e
  rw [e8', c8] at x4e
  have hJ8 : A59.J8 F = ⟪F.N 8, x 2 - x 1⟫ / κ8 := rfl
  have b8lt : ⟪F.N 8, x 2 - x 1⟫ < κ8 := by
    rw [F.inner_sub]; have := F.neg 8 2 (by decide); simp only [hκ8d]; linarith
  have hJ1 : A59.J8 F < 1 := by rw [hJ8, div_lt_one hκ8]; exact b8lt
  have hI1 : ⟪F.N 8, x 0 - x 1⟫ / κ8 < 1 := by rw [div_lt_one hκ8]; exact a8
  have hV1 : c3v / κ3 < 1 := by rw [div_lt_one hκ3]; exact c3
  have hmu2 : Yf x 3 2 * (uQ x + vQ x) < Yf x 3 0 + Yf x 3 1 - 1 := by rw [uvmu]; linarith
  have hmu3 : Yf x 4 2 * (uQ x + vQ x) ≤ Yf x 4 0 + Yf x 4 1 - 1 := by rw [uvmu]; linarith
  have e2 : Yf x 4 0 * (⟪F.N 8, x 0 - x 1⟫ / κ8) + Yf x 4 1 * A59.J8 F = 1 - Yf x 4 2 := by
    rw [hJ8]; field_simp; linarith
  have core := n8_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hr0 ha0 hb1 hc0 hu hv hmu2 hmu3 hpr hx hy hy0
    hn3' hV hV1 hI1 hJ hJ1 e2
  rw [hkey 8, c8]
  have : ⟪F.N 8, x 0 - x 1⟫ / κ8 * xx + A59.J8 F * yy < 1 := core
  rw [hJ8] at this
  have e : ⟪F.N 8, x 0 - x 1⟫ / κ8 * xx + ⟪F.N 8, x 2 - x 1⟫ / κ8 * yy - 1 =
      (xx * ⟪F.N 8, x 0 - x 1⟫ + yy * ⟪F.N 8, x 2 - x 1⟫ - κ8) / κ8 := by
    field_simp
  have h5 : xx * ⟪F.N 8, x 0 - x 1⟫ + yy * ⟪F.N 8, x 2 - x 1⟫ - κ8 < 0 := by
    by_contra hh; push Not at hh
    have := div_nonneg hh hκ8.le
    linarith
  exact mul_neg_of_pos_of_neg hν h5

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

def knP : List (Fin 7 × Fin 7) := [(1,0),(1,2),(1,5),(6,1),(6,0),(6,2),(6,5),(4,0),(4,2),(4,5)]

def rm0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem rm0125_inj : Function.Injective rm0125 := by decide
theorem rm0125_cyc : S0xCycUD s0x_S24 rm0125 ({0, 2} : Finset (Fin 9)) {1, 3, 5, 6} := by decide +kernel
theorem rm0125_ok : cnfRU 4 [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]] = true := by decide +kernel
theorem rm0125_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({0, 2} : Finset (Fin 9)), LP F b d e t) (hD : ∀ t ∈ ({1, 3, 5, 6} : Finset (Fin 9)), LN F b d e t)
    (kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w)
    (htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v)
    (hT : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d e rm0125 (by norm_num) rm0125_inj _ _ rm0125_cyc hU hD [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨kn 1 0 (by decide), htri 0 2 (by decide), htri 0 5 (by decide), kn 1 2 (by decide), kn 1 5 (by decide), htri 2 5 (by decide), hT⟩) rm0125_ok

def rm01625 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]
theorem rm01625_inj : Function.Injective rm01625 := by decide
theorem rm01625_cyc : S0xCycUD s0x_S24 rm01625 ({0, 2, 5} : Finset (Fin 9)) {1, 3, 6, 7} := by decide +kernel
theorem rm01625_ok : cnfRU 5 [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(2,1)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]] = true := by decide +kernel
theorem rm01625_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({0, 2, 5} : Finset (Fin 9)), LP F b d e t) (hD : ∀ t ∈ ({1, 3, 6, 7} : Finset (Fin 9)), LN F b d e t)
    (kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w)
    (htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v)
    (hT : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d e rm01625 (by norm_num) rm01625_inj _ _ rm01625_cyc hU hD [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(2,1)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨kn 1 0 (by decide), kn 6 0 (by decide), htri 0 2 (by decide), htri 0 5 (by decide), kn 6 1 (by decide), kn 1 2 (by decide), kn 1 5 (by decide), kn 6 2 (by decide), kn 6 5 (by decide), htri 2 5 (by decide), hT⟩) rm01625_ok

def rm06125 : ZMod 5 → Fin 7 := ![0, 6, 1, 2, 5]
theorem rm06125_inj : Function.Injective rm06125 := by decide
theorem rm06125_cyc : S0xCycUD s0x_S24 rm06125 ({0, 1, 2} : Finset (Fin 9)) {3, 4, 5, 6} := by decide +kernel
theorem rm06125_ok : cnfRU 5 [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]] = true := by decide +kernel
theorem rm06125_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({0, 1, 2} : Finset (Fin 9)), LP F b d e t) (hD : ∀ t ∈ ({3, 4, 5, 6} : Finset (Fin 9)), LN F b d e t)
    (kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w)
    (htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v)
    (hT : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d e rm06125 (by norm_num) rm06125_inj _ _ rm06125_cyc hU hD [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨kn 6 0 (by decide), kn 1 0 (by decide), htri 0 2 (by decide), htri 0 5 (by decide), kn 6 1 (by decide), kn 6 2 (by decide), kn 6 5 (by decide), kn 1 2 (by decide), kn 1 5 (by decide), htri 2 5 (by decide), hT⟩) rm06125_ok

def rm046125 : ZMod 6 → Fin 7 := ![0, 4, 6, 1, 2, 5]
theorem rm046125_inj : Function.Injective rm046125 := by decide
theorem rm046125_cyc : S0xCycUD s0x_S24 rm046125 ({0, 1, 2, 4} : Finset (Fin 9)) {3, 5, 6, 8} := by decide +kernel
theorem rm046125_ok : cnfRU 6 [[(1,0)], [(2,0)], [(3,0)], [(0,4), (4,0)], [(0,5), (5,0)], [(1,2), (2,1)], [(1,3), (3,1)], [(1,4)], [(1,5)], [(2,3)], [(2,4)], [(2,5)], [(3,4)], [(3,5)], [(4,5), (5,4)], [(4,5), (0,5)]] = true := by decide +kernel
theorem rm046125_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({0, 1, 2, 4} : Finset (Fin 9)), LP F b d e t) (hD : ∀ t ∈ ({3, 5, 6, 8} : Finset (Fin 9)), LN F b d e t)
    (kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w)
    (htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v)
    (hT : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5) : Gen.LexAny F :=
  lexAny_core (k := 6) F b d e rm046125 (by norm_num) rm046125_inj _ _ rm046125_cyc hU hD [[(1,0)], [(2,0)], [(3,0)], [(0,4), (4,0)], [(0,5), (5,0)], [(1,2), (2,1)], [(1,3), (3,1)], [(1,4)], [(1,5)], [(2,3)], [(2,4)], [(2,5)], [(3,4)], [(3,5)], [(4,5), (5,4)], [(4,5), (0,5)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨kn 4 0 (by decide), kn 6 0 (by decide), kn 1 0 (by decide), htri 0 2 (by decide), htri 0 5 (by decide), htri 4 6 (by decide), htri 4 1 (by decide), kn 4 2 (by decide), kn 4 5 (by decide), kn 6 1 (by decide), kn 6 2 (by decide), kn 6 5 (by decide), kn 1 2 (by decide), kn 1 5 (by decide), htri 2 5 (by decide), hT⟩) rm046125_ok

def rm0625 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
theorem rm0625_inj : Function.Injective rm0625 := by decide
theorem rm0625_cyc : S0xCycUD s0x_S24 rm0625 ({1, 2, 5} : Finset (Fin 9)) {3, 4, 6, 7} := by decide +kernel
theorem rm0625_ok : cnfRU 4 [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]] = true := by decide +kernel
theorem rm0625_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({1, 2, 5} : Finset (Fin 9)), LP F b d e t) (hD : ∀ t ∈ ({3, 4, 6, 7} : Finset (Fin 9)), LN F b d e t)
    (kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w)
    (htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v)
    (hT : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d e rm0625 (by norm_num) rm0625_inj _ _ rm0625_cyc hU hD [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨kn 6 0 (by decide), htri 0 2 (by decide), htri 0 5 (by decide), kn 6 2 (by decide), kn 6 5 (by decide), htri 2 5 (by decide), hT⟩) rm0625_ok

def rm04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem rm04625_inj : Function.Injective rm04625 := by decide
theorem rm04625_cyc : S0xCycUD s0x_S24 rm04625 ({2, 4, 5} : Finset (Fin 9)) {3, 6, 7, 8} := by decide +kernel
theorem rm04625_ok : cnfRU 5 [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2), (2,1)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]] = true := by decide +kernel
theorem rm04625_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (hU : ∀ t ∈ ({2, 4, 5} : Finset (Fin 9)), LP F b d e t) (hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), LN F b d e t)
    (kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w)
    (htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v)
    (hT : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d e rm04625 (by norm_num) rm04625_inj _ _ rm04625_cyc hU hD [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2), (2,1)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨kn 4 0 (by decide), kn 6 0 (by decide), htri 0 2 (by decide), htri 0 5 (by decide), htri 4 6 (by decide), kn 4 2 (by decide), kn 4 5 (by decide), kn 6 2 (by decide), kn 6 5 (by decide), htri 2 5 (by decide), hT⟩) rm04625_ok

/-! ### dispatcher over the lex signs of facets 1, 5, 4 -/

theorem view_closer (F : S0xFac 9 s0x_S24 x) (b d : ℝ³)
    (f0 : Q2a ⟪F.N 0, b⟫ ⟪F.N 0, d⟫) (f2 : Q2a ⟪F.N 2, b⟫ ⟪F.N 2, d⟫)
    (f3 : Q2a (-⟪F.N 3, b⟫) (-⟪F.N 3, d⟫)) (f6 : Q2a (-⟪F.N 6, b⟫) (-⟪F.N 6, d⟫))
    (f7 : Q2a (-⟪F.N 7, b⟫) (-⟪F.N 7, d⟫))
    (h8 : 0 ≤ ⟪F.N 1, b⟫ → Q2a (-⟪F.N 8, b⟫) (-⟪F.N 8, d⟫))
    (d10 : DL x b d 1 0) (d12 : DL x b d 1 2) (d15 : DL x b d 1 5) (d61 : DL x b d 6 1)
    (d60 : DL x b d 6 0) (d62 : DL x b d 6 2) (d65 : DL x b d 6 5)
    (d40 : DL x b d 4 0) (d42 : DL x b d 4 2) (d45 : DL x b d 4 5)
    (hT : DL x b d 2 5 ∨ DL x b d 0 5) : Gen.LexAny F := by
  obtain ⟨e, he, hxe⟩ := generic_e F
  have htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v := by
    intro v w hvw
    have h := lexpos3_dich (a := ⟪x w, b⟫ - ⟪x v, b⟫) (b := ⟪x w, d⟫ - ⟪x v, d⟫) (c := ⟪x w, e⟫ - ⟪x v, e⟫)
      (by rw [← inner_sub_left]; exact hxe v w hvw)
    rcases h with h | h
    · left; exact h
    · right; unfold Zl100 zt LexLt3; simpa using h
  have kn : ∀ v w : Fin 7, (v, w) ∈ knP → Zl100 x b d e v w := by
    intro v w h
    simp only [knP, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [d10.zl e, d12.zl e, d15.zl e, d61.zl e, d60.zl e, d62.zl e, d65.zl e, d40.zl e, d42.zl e, d45.zl e]
  have hT' : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5 := hT.imp (DL.zl e) (DL.zl e)
  have dN : ∀ k : Fin 9, LP F b d e k ∨ LN F b d e k := fun k => lexpos3_dich (he k)
  have p0 : LP F b d e 0 := Q2a.lex _ f0
  have p2 : LP F b d e 2 := Q2a.lex _ f2
  have n3 : LN F b d e 3 := Q2a.lex _ f3
  have n6 : LN F b d e 6 := Q2a.lex _ f6
  have n7 : LN F b d e 7 := Q2a.lex _ f7
  have close : ∀ (S : Finset (Fin 9)), (∀ t ∈ S, LP F b d e t ∨ LN F b d e t) → True := fun _ _ => trivial
  rcases dN 1 with u1 | l1
  · have n8 : LN F b d e 8 := Q2a.lex _ (h8 (lexpos3_nonneg u1))
    rcases dN 5 with u5 | l5
    · rcases dN 4 with u4 | l4
      · exact rm04625_closer F b d e (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
          (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)) kn htri hT'
      · exact rm0625_closer F b d e (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
          (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)) kn htri hT'
    · rcases dN 4 with u4 | l4
      · exact rm046125_closer F b d e (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
          (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)) kn htri hT'
      · exact rm06125_closer F b d e (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
          (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)) kn htri hT'
  · rcases dN 5 with u5 | l5
    · exact rm01625_closer F b d e (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
        (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)) kn htri hT'
    · exact rm0125_closer F b d e (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
        (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)) kn htri hT'

/-! ### (3) the view `(N2, tilt)` for `Sig36` -/

/-- Sig36 for a general frame with the four geometric inputs as hypotheses. -/
def Sig36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 3, F.N 2⟫ < 0 ∧ ⟪F.N 6, F.N 2⟫ ≤ 0) ∨ (⟪F.N 3, F.N 2⟫ ≤ 0 ∧ ⟪F.N 6, F.N 2⟫ < 0)

theorem DL_f2 (F : S0xFac 9 s0x_S24 x) (d : ℝ³) {v w : Fin 7} (h : F.f 2 (x v) < F.f 2 (x w)) :
    DL x (F.N 2) d v w := by
  left
  have h2 := F.inner_sub 2 w v
  rw [inner_sub_right, real_inner_comm (x w) (F.N 2), real_inner_comm (x v) (F.N 2)] at h2
  linarith

theorem sig36_core (F : S0xFac 9 s0x_S24 x) (d : ℝ³)
    (f3 : Q2a (-⟪F.N 3, F.N 2⟫) (-⟪F.N 3, d⟫)) (f6 : Q2a (-⟪F.N 6, F.N 2⟫) (-⟪F.N 6, d⟫))
    (hT : DL x (F.N 2) d 2 5 ∨ DL x (F.N 2) d 0 5)
    (h0 : 0 < ⟪F.N 0, F.N 2⟫) (h7 : ⟪F.N 7, F.N 2⟫ < 0)
    (h8 : ⟪F.N 3, F.N 2⟫ ≤ 0 → 0 ≤ ⟪F.N 1, F.N 2⟫ → ⟪F.N 8, F.N 2⟫ < 0)
    (hm : F.f 2 (x 6) < F.f 2 (x 1)) : Gen.LexAny F := by
  have f2_0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have f2_2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have f2_5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have f2_1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f2_4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have f2_6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have h22 : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 (N_ne_zero100 F 2)
  have h3le : ⟪F.N 3, F.N 2⟫ ≤ 0 := by
    rcases f3 with h | ⟨h, -⟩ <;> linarith
  refine view_closer F (F.N 2) d (Or.inl h0) (Or.inl h22) f3 f6 (Or.inl (neg_pos.2 h7))
    (fun h => Or.inl (neg_pos.2 (h8 h3le h)))
    (DL_f2 F d (by linarith)) (DL_f2 F d (by linarith)) (DL_f2 F d (by linarith)) (DL_f2 F d hm)
    (DL_f2 F d (by linarith)) (DL_f2 F d (by linarith)) (DL_f2 F d (by linarith))
    (DL_f2 F d (by linarith)) (DL_f2 F d (by linarith)) (DL_f2 F d (by linarith)) hT

theorem sig36_view (F : S0xFac 9 s0x_S24 x) (hS : Sig36 F)
    (h0 : 0 < ⟪F.N 0, F.N 2⟫) (h7 : ⟪F.N 7, F.N 2⟫ < 0)
    (h8 : ⟪F.N 3, F.N 2⟫ ≤ 0 → 0 ≤ ⟪F.N 1, F.N 2⟫ → ⟪F.N 8, F.N 2⟫ < 0)
    (hm : F.f 2 (x 6) < F.f 2 (x 1)) : Gen.LexAny F := by
  have f2_0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have f2_2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have f2_5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have f6_5 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  have f6_2 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have f6_0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have f3_5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have f3_0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have f3_2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  set E : ℝ³ := x 5 - x 2 with hE
  set Nn : ℝ³ := x 5 - x 0 with hNn
  have hEE : 0 < ⟪E, E⟫ := real_inner_self_pos.2 (by
    intro h; have := F.inner_sub 3 5 2; rw [← hE, h, inner_zero_right] at this; linarith)
  have hNN : 0 < ⟪Nn, Nn⟫ := real_inner_self_pos.2 (x_ne F (by decide : (5 : Fin 7) ≠ 0))
  have n6E : ⟪F.N 6, E⟫ = 0 := by rw [hE, F.inner_sub]; linarith
  have n6N : ⟪F.N 6, Nn⟫ > 0 := by rw [hNn, F.inner_sub]; linarith
  have n3N : ⟪F.N 3, Nn⟫ = 0 := by rw [hNn, F.inner_sub]; linarith
  have n3E : ⟪F.N 3, E⟫ > 0 := by rw [hE, F.inner_sub]; linarith
  have e25 : ∀ d : ℝ³, ⟪x 5, d⟫ - ⟪x 2, d⟫ = ⟪E, d⟫ := fun d => by rw [hE, inner_sub_left]
  have e05 : ∀ d : ℝ³, ⟪x 5, d⟫ - ⟪x 0, d⟫ = ⟪Nn, d⟫ := fun d => by rw [hNn, inner_sub_left]
  have e25R : ⟪x 5, F.N 2⟫ - ⟪x 2, F.N 2⟫ = 0 := by
    have h2 := F.inner_sub 2 5 2; rw [inner_sub_right, real_inner_comm (x 5) (F.N 2), real_inner_comm (x 2) (F.N 2)] at h2; linarith
  have e05R : ⟪x 5, F.N 2⟫ - ⟪x 0, F.N 2⟫ = 0 := by
    have h2 := F.inner_sub 2 5 0; rw [inner_sub_right, real_inner_comm (x 5) (F.N 2), real_inner_comm (x 0) (F.N 2)] at h2; linarith
  rcases hS with ⟨h3, h6⟩ | ⟨h3, h6⟩
  · -- tilt d = E - kappa N
    have hd : ⟪F.N 6, E - kapT E Nn • Nn⟫ < 0 := by
      have hk := kap_pos (N := Nn) hEE
      rw [inner_sub_right, real_inner_smul_right, n6E]; nlinarith
    refine sig36_core F (E - kapT E Nn • Nn) (Or.inl (by linarith)) ?_ (Or.inl (by unfold DL Q2a; exact Or.inr ⟨e25R, by rw [e25]; exact tilt_pos (N := Nn) hEE⟩)) h0 h7 h8 hm
    · rcases h6.lt_or_eq with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
  · have hk := kap_pos (N := E) hNN
    have hd : ⟪F.N 3, Nn - kapT Nn E • E⟫ < 0 := by
      rw [inner_sub_right, real_inner_smul_right, n3N]; nlinarith
    refine sig36_core F (Nn - kapT Nn E • E) ?_ (Or.inl (by linarith)) (Or.inr
      (by unfold DL Q2a; exact Or.inr ⟨e05R, by rw [e05]; exact tilt_pos (N := E) hNN⟩)) h0 h7 h8 hm
    rcases h3.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩

/-! ### (4) geometry inputs from the leaf hypotheses (Astra A97 sec. 1a, 1b) -/

def LeafHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  T24.Corner.CoreRestDomain x F s t ∧ Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ U36g.Residue236 F ∧ Res236K.P4 x ≤ 0 ∧
    Res236K.P5 x ≤ 0 ∧ 0 ≤ A59.J8 F ∧ 0 ≤ A59.J8 (Sym.sym24 F) ∧ s < 1 ∧ t < 1 ∧
    ¬ EdgeOrbitMirror.OrientA x s ∧ ¬ EdgeOrbitMirror.OrientB x t ∧
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) ∧ oblX0 x 3 < 1 ∧ A65.tau x ≤ 0

/-- (4a) `n0(R) > 0`: from the cap `1 < h012 x 5` (`A8.pkg2`): `Z = N2/sigma - P` is parallel to `N0`, `Z.C = mu - m < 0`. -/
theorem n0R_pos (h : LeafHyp x F s t) : 0 < ⟪F.N 0, F.N 2⟫ := A100g.n0_pos h.1 h.2.2.1
/-- (4b) `n7(R) < 0`: caps `p+q-r mu > 1`, `n7(P) <= 0` (`pkg2`, `BoxL1`), `w mu < 1`. -/
theorem n7R_neg (h : LeafHyp x F s t) : ⟪F.N 7, F.N 2⟫ < 0 := A100g.n7_neg h.1 h.2.1 h.2.2.1
/-- (4c) Astra (5): `n3(R) <= 0`, `y <= 0` (`n1(R) >= 0`) give `n8(R) < 0` (uses `J8 >= 0`, `p < 1`, `q,r <= 1`, `b <= q`). -/
theorem n8R_neg (h : LeafHyp x F s t) :
    ⟪F.N 3, F.N 2⟫ ≤ 0 → 0 ≤ ⟪F.N 1, F.N 2⟫ → ⟪F.N 8, F.N 2⟫ < 0 :=
  A100g.n8_neg h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- (4d) `m > 0`: `f2(x6) < f2(x1)` (`A97.n2_C_neg` from `h012 x 5 > 1`, `Yf x 5 2 > 0`, `mu >= 0`). -/
theorem m_pos (h : LeafHyp x F s t) : F.f 2 (x 6) < F.f 2 (x 1) := A100g.m_pos h.1 h.2.2.1
/-- mirror-frame versions of 4a-4d (reflected caps via `coreRest_mirror`) -/
theorem sig36_geom_sym (h : LeafHyp x F s t) :
    0 < ⟪(Sym.sym24 F).N 0, (Sym.sym24 F).N 2⟫ ∧ ⟪(Sym.sym24 F).N 7, (Sym.sym24 F).N 2⟫ < 0 ∧
    (⟪(Sym.sym24 F).N 3, (Sym.sym24 F).N 2⟫ ≤ 0 → 0 ≤ ⟪(Sym.sym24 F).N 1, (Sym.sym24 F).N 2⟫ →
      ⟪(Sym.sym24 F).N 8, (Sym.sym24 F).N 2⟫ < 0) ∧
    (Sym.sym24 F).f 2 ((x ∘ Sym.pi24) 6) < (Sym.sym24 F).f 2 ((x ∘ Sym.pi24) 1) := by
  obtain ⟨hCR, hq, hr, -, -, -, -, hJ', -, -, -, -, -, hp, -⟩ := h
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hq' : Yf (x ∘ Sym.pi24) 3 1 ≤ 1 := by rw [y31]; exact hr
  have hr' : Yf (x ∘ Sym.pi24) 3 2 ≤ 1 := by rw [y32]; exact hq
  have hp' : oblX0 (x ∘ Sym.pi24) 3 < 1 := by
    have := (A61.obl_m F 3 3 rfl).1; rw [this]; exact hp
  exact ⟨A100g.n0_pos hCR' hr', A100g.n7_neg hCR' hq' hr', A100g.n8_neg hCR' hq' hr' hJ' hp', A100g.m_pos hCR' hr'⟩

theorem sig36_closed (h : LeafHyp x F s t) (hS : Sig36 F) : False :=
  h.1.2.1.1.2.2.2.1 (sig36_view F hS (n0R_pos h) (n7R_neg h) (n8R_neg h) (m_pos h))

theorem sig36_closed_sym (h : LeafHyp x F s t) (hS : Sig36 (Sym.sym24 F)) : False := by
  have hCR' := G13Assembly2.coreRest_mirror h.1 (G10DUWire.notRupert_of_coreRest h.1)
  obtain ⟨a, b, c, d⟩ := sig36_geom_sym h
  exact hCR'.2.1.1.2.2.2.1 (sig36_view (Sym.sym24 F) hS a b c d)

/-- **Leaf b after A100**: `LeafBRestP1T2` with `Sig36` in place of `Sig0125`. -/
def LeafBRestP1T3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), LeafHyp x F s t → ¬ Sig36 F → ¬ Sig36 (Sym.sym24 F) → False

theorem leafBRestP1T2_of (h : LeafBRestP1T3) : A94.LeafBRestP1T2 := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp hτ _ _
  have hL : LeafHyp x F s t := ⟨hCR, hq, hr, hR, hP4, hP5, hJ, hJ', hs1, ht1, hA, hB, hm, hp, hτ⟩
  exact h x F s t hL (fun hS => sig36_closed hL hS) (fun hS => sig36_closed_sym hL hS)


/-! ### (5) the reciprocal side (A86.recipSplitWJ, Astra A100 sec. 1) -/

/-- The hypotheses of `A86.recipSplitWJ` that are not leaf hypotheses (W > 0 orientation, `J8 > 0`, depth rows at `R*`). -/
def RecipOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < A59.J8 F ∧ 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 ∧
    0 < ⟪x 5 - x 4, A81.Rst x⟫ ∧ 0 < ⟪x 4 - x 1, A81.Rst x⟫ ∧ 0 < ⟪x 4 - x 6, A81.Rst x⟫

theorem recip_closed (h : LeafHyp x F s t) (hR : RecipOK F) : False := by
  obtain ⟨hCR, hq, hr, -, -, hP5, -, -, hs1, -, -, -, -, hp, -⟩ := h
  exact A48b.noSplit_of_dom F hCR (A86.recipSplitWJ F hCR hq hr hR.1 hP5 hs1 hp hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2)

theorem recip_closed_sym (h : LeafHyp x F s t) (hR : RecipOK (Sym.sym24 F)) : False := by
  obtain ⟨hCR, hq, hr, -, hP4, -, -, -, -, ht1, -, -, -, hp, -⟩ := h
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hp' : oblX0 (x ∘ Sym.pi24) 3 < 1 := by
    have := (A61.obl_m F 3 3 rfl).1; rw [this]; exact hp
  exact A48b.noSplit_of_dom (Sym.sym24 F) hCR'
    (A86.recipSplitWJ (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) hR.1
      (show Res236K.P5 (x ∘ Sym.pi24) ≤ 0 from hP4) ht1 hp' hR.2.1 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2)

/-- **Leaf b after A100 (final)**: both Sig36 and the reciprocal split fail in both frames. -/
def LeafBRestP1T4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), LeafHyp x F s t → ¬ Sig36 F → ¬ Sig36 (Sym.sym24 F) →
    ¬ RecipOK F → ¬ RecipOK (Sym.sym24 F) → False

theorem leafBRestP1T2_of' (h : LeafBRestP1T4) : A94.LeafBRestP1T2 := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp hτ _ _
  have hL : LeafHyp x F s t := ⟨hCR, hq, hr, hR, hP4, hP5, hJ, hJ', hs1, ht1, hA, hB, hm, hp, hτ⟩
  exact h x F s t hL (fun hS => sig36_closed hL hS) (fun hS => sig36_closed_sym hL hS)
    (fun hS => recip_closed hL hS) (fun hS => recip_closed_sym hL hS)

end Minimality.A100
