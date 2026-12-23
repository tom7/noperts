module

public import MathlibSubset
public import Minimality.A90

@[expose] public section

set_option autoImplicit false

/-!
# A95: guard leaf -- the 256-normal LexAny certificate (Astra A91 sec. 2-3b)  -- SKELETON

`w0 x` is the oriented normal of plane 256: coordinate column `G^{-1} (h, 1, 1)`, `h = (1 - e - f)/d`
(`(d,e,f) = Yf x 5`), i.e. `A.w0 = h`, `B.w0 = 1`, `C.w0 = 1` with `A = x0 - x1, B = x2 - x1, C = x6 - x1`.
`B5x x` is the sign test of its first coordinate (`x > 0 iff B5x > 0`).
-/

namespace Minimality.A95

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88

variable {x : Fin 7 → ℝ³}

/-! ### (1) w0 -/

/-- Gram entries in the A91 dictionary: `g = Gm00, i = -Gm01, j = -Gm02, X = Gm11, k = -Gm12, Y = Gm22`. -/
noncomputable def detG (x : Fin 7 → ℝ³) : ℝ :=
  Gm x 0 0 * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) - Gm x 0 1 * (Gm x 0 1 * Gm x 2 2 - Gm x 1 2 * Gm x 0 2)
    + Gm x 0 2 * (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2)

/-- `h = (1 - e - f) / d` -/
noncomputable def hh5 (x : Fin 7 → ℝ³) : ℝ := (1 - Yf x 5 1 - Yf x 5 2) / Yf x 5 0

/-- coordinate column `G^{-1} (h, 1, 1)` by cofactors, times `detG` -/
noncomputable def cw0 (x : Fin 7 → ℝ³) : Fin 3 → ℝ := fun k =>
  (![ (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * hh5 x + (Gm x 0 2 * Gm x 1 2 - Gm x 0 1 * Gm x 2 2) +
        (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1),
      (Gm x 0 2 * Gm x 1 2 - Gm x 0 1 * Gm x 2 2) * hh5 x + (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) +
        (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2),
      (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1) * hh5 x + (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) +
        (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)] k) / detG x

/-- the oriented normal of plane `256` -/
noncomputable def w0 (x : Fin 7 → ℝ³) : ℝ³ :=
  cw0 x 0 • (x 0 - x 1) + cw0 x 1 • (x 2 - x 1) + cw0 x 2 • (x 6 - x 1)

/-- `B5 = (1-e-f)(XY-k^2) + d[(Y+k) i + (X+k) j]`; `B5 > 0 iff x > 0` (A91 (8)) -/
noncomputable def B5x (x : Fin 7 → ℝ³) : ℝ :=
  (1 - Yf x 5 1 - Yf x 5 2) * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) +
    Yf x 5 0 * ((Gm x 2 2 - Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 - Gm x 1 2) * (-Gm x 0 2))

private theorem detG_pos (F : S0xFac 9 s0x_S24 x) : 0 < detG x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hG : Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 = Gm x := by
    ext a b'; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
  have hdet_pos : 0 < (Gm x).det := by
    rw [← hG, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr hE
  have hs10 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs20 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  rw [Matrix.det_fin_three, hs10, hs20, hs21] at hdet_pos
  unfold detG; linarith

theorem w0_dual (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, w0 x⟫ = hh5 x ∧ ⟪x 2 - x 1, w0 x⟫ = 1 ∧ ⟪x 6 - x 1, w0 x⟫ = 1 := by
  have hD := (detG_pos F).ne'
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  have c01 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [g01, real_inner_comm]
  have c02 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by rw [g02, real_inner_comm]
  have c12 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [g12, real_inner_comm]
  unfold w0
  simp only [inner_add_right, real_inner_smul_right, c01, c02, c12, ← g00, ← g01, ← g02, ← g11, ← g12, ← g22]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [cw0] <;> simp <;> field_simp <;> unfold detG <;> ring

theorem w0_depths (F : S0xFac 9 s0x_S24 x) (hd : 0 < Yf x 5 0) :
    ⟪x 2, w0 x⟫ = ⟪x 5, w0 x⟫ ∧ ⟪x 2, w0 x⟫ = ⟪x 6, w0 x⟫ ∧ ⟪x 0, w0 x⟫ - ⟪x 2, w0 x⟫ = hh5 x - 1 := by
  obtain ⟨dA, dB, dC⟩ := w0_dual F
  have h5 := a88_xi_eq F 5
  have e5 : ⟪x 5 - x 1, w0 x⟫ = 1 := by
    rw [h5]
    simp only [inner_add_left, real_inner_smul_left, dA, dB, dC]
    unfold hh5; field_simp; ring
  rw [inner_sub_left] at dA dB dC e5
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [← inner_sub_left]
    have : ⟪x 0, w0 x⟫ - ⟪x 2, w0 x⟫ = (⟪x 0, w0 x⟫ - ⟪x 1, w0 x⟫) - (⟪x 2, w0 x⟫ - ⟪x 1, w0 x⟫) := by ring
    rw [inner_sub_left] at *; linarith

/-- `d * cw0_0 * detG = B5x` -/
theorem cw0_zero_eq (F : S0xFac 9 s0x_S24 x) (hd : 0 < Yf x 5 0) :
    cw0 x 0 * detG x = B5x x / Yf x 5 0 := by
  have hD := (detG_pos F).ne'
  unfold cw0 B5x hh5
  simp only [Matrix.cons_val_zero]
  field_simp
  ring

/-- `J = A - sigma B - theta C = I - theta E`, `I = x0 - x2`, `E = x6 - x2`, `theta = I.E/E.E`. -/
noncomputable def Jv (x : Fin 7 → ℝ³) : ℝ³ :=
  (x 0 - x 2) - (⟪x 0 - x 2, x 6 - x 2⟫ / ⟪x 6 - x 2, x 6 - x 2⟫) • (x 6 - x 2)

/-! ### pencil helpers -/

theorem hd5 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 0 := by
  have := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  rw [(TailK1aClose.yf_obl F 5).1]; exact this

theorem hp3 (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  rw [(TailK1aClose.yf_obl F 3).1]; exact this

private theorem gramP (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 1 1 ∧ 0 < Gm x 2 2 ∧ Gm x 1 2 ≤ 0 ∧ 0 < Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by
  obtain ⟨-, g11, g22, -, -, g12, hD⟩ := Minimality.A590.gram_facts F hO
  exact ⟨g11, g22, g12, hD⟩

/-- `theta = I.E / E.E` -/
noncomputable def thx (x : Fin 7 → ℝ³) : ℝ :=
  ⟪x 0 - x 2, x 6 - x 2⟫ / ⟪x 6 - x 2, x 6 - x 2⟫

private theorem Jv_eq (x : Fin 7 → ℝ³) : Jv x = (x 0 - x 2) - thx x • (x 6 - x 2) := rfl

private theorem Jv_frame (x : Fin 7 → ℝ³) :
    Jv x = (1 : ℝ) • (x 0 - x 1) + (-(1 - thx x)) • (x 2 - x 1) + (-(thx x)) • (x 6 - x 1) := by
  rw [Jv_eq]; module

private theorem thx_range (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : 0 < thx x ∧ thx x < 1 := by
  obtain ⟨g1, g2⟩ := A46b.gram_strict F hCR hq hr
  obtain ⟨-, -, -, -, g12⟩ := A46.a46_gram F hCR.1
  have hx := H24.SAT.inj_of_fac F
  have hDD : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (6 : Fin 7) ≠ 2 by decide)))
  have hχ : 0 < ⟪x 0 - x 2, x 6 - x 2⟫ := by
    have h := A46b.chi_eq x
    have e : ⟪x 0 - x 2, x 6 - x 2⟫ = ⟪x 2 - x 0, x 2 - x 6⟫ := by
      rw [← inner_neg_neg (x 2 - x 0) (x 2 - x 6), neg_sub, neg_sub]
    rw [e, h]; linarith
  have hψ : ⟪x 6 - x 0, x 2 - x 6⟫ < 0 := by rw [A46b.psi_eq]; linarith
  have hsplit : ⟪x 6 - x 2, x 6 - x 2⟫ = ⟪x 0 - x 2, x 6 - x 2⟫ + ⟪x 6 - x 0, x 6 - x 2⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have hneg : ⟪x 6 - x 0, x 6 - x 2⟫ = -⟪x 6 - x 0, x 2 - x 6⟫ := by
    rw [← inner_neg_right, neg_sub]
  refine ⟨div_pos hχ hDD, (div_lt_one hDD).2 ?_⟩
  linarith

private theorem ipE (x : Fin 7 → ℝ³) (v : ℝ³) :
    ⟪x 6 - x 2, v⟫ = ⟪x 6 - x 1, v⟫ - ⟪x 2 - x 1, v⟫ := by
  rw [← inner_sub_left]; congr 1; abel

private theorem ipT (x : Fin 7 → ℝ³) (b c : ℝ) :
    ⟪x 2 - x 1, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = b * Gm x 1 1 + c * Gm x 1 2 ∧
    ⟪x 6 - x 1, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = b * Gm x 1 2 + c * Gm x 2 2 := by
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  have c12 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [g12, real_inner_comm]
  constructor
  · simp only [inner_add_right, real_inner_smul_right, ← g11, ← g12]
  · simp only [inner_add_right, real_inner_smul_right, c12, ← g22]

theorem keyT (F : S0xFac 9 s0x_S24 x) (b c : ℝ)
    (hE : ⟪x 6 - x 2, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = 0) :
    b * Gm x 1 2 + c * Gm x 2 2 = b * Gm x 1 1 + c * Gm x 1 2 ∧
    (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * ⟪x 5 - x 2, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ =
      -B5x x * (b * Gm x 1 1 + c * Gm x 1 2) := by
  obtain ⟨hB, hC⟩ := ipT x b c
  rw [ipE, hB, hC] at hE
  have h2 : b * Gm x 1 2 + c * Gm x 2 2 = b * Gm x 1 1 + c * Gm x 1 2 := by linarith
  refine ⟨h2, ?_⟩
  have hu5 : x 5 - x 2 = Yf x 5 0 • (x 0 - x 1) + (Yf x 5 1 - 1) • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have h := a88_xi_eq F 5
    calc x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) := by abel
      _ = _ := by rw [h]; module
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  have hA : ⟪x 0 - x 1, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = b * Gm x 0 1 + c * Gm x 0 2 := by
    simp only [inner_add_right, real_inner_smul_right, ← g01, ← g02]
  rw [hu5]
  simp only [inner_add_left, real_inner_smul_left, hA, hB, hC]
  unfold B5x
  linear_combination ((Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) * Yf x 5 2 +
    Yf x 5 0 * (Gm x 0 2 * Gm x 1 1 - Gm x 0 1 * Gm x 1 2)) * h2

/-- a vector `b B + c C` orthogonal to `E` and to `x5 - x2` vanishes when `B5 > 0` -/
theorem Z_zero (F : S0xFac 9 s0x_S24 x) (hB5 : 0 < B5x x)
    (b c : ℝ) (hE : ⟪x 6 - x 2, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = 0)
    (hu : ⟪x 5 - x 2, b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = 0) :
    b • (x 2 - x 1) + c • (x 6 - x 1) = 0 := by
  obtain ⟨h2, hid⟩ := keyT F b c hE
  obtain ⟨hB, hC⟩ := ipT x b c
  rw [hu, mul_zero] at hid
  have hm : b * Gm x 1 1 + c * Gm x 1 2 = 0 := by
    rcases mul_eq_zero.1 hid.symm with h | h
    · linarith
    · exact h
  have hZ : ⟪b • (x 2 - x 1) + c • (x 6 - x 1), b • (x 2 - x 1) + c • (x 6 - x 1)⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hB, hC, hm, h2, hm]; ring
  exact inner_self_eq_zero.1 hZ

private theorem Wperp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := by
  have h := (A65.frame_orth F hCR hq hr hR).2.2.2.1
  rw [← A84.Wv_eq]
  rw [← neg_sub, inner_neg_left, h, neg_zero]

private theorem Jperp (F : S0xFac 9 s0x_S24 x) : ⟪x 6 - x 2, Jv x⟫ = 0 := by
  have hx := H24.SAT.inj_of_fac F
  have hDD : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (6 : Fin 7) ≠ 2 by decide)))
  rw [Jv_eq, inner_sub_right, real_inner_smul_right, real_inner_comm (x 0 - x 2) (x 6 - x 2)]
  unfold thx
  rw [div_mul_cancel₀ _ hDD.ne', sub_self]

private theorem Tp_vec (F : S0xFac 9 s0x_S24 x) :
    WallEdges.Wv x - Yf x 3 0 • Jv x =
      (WallEdges.mm x + Yf x 3 0 * (1 - thx x)) • (x 2 - x 1) +
        (WallEdges.hh x + Yf x 3 0 * thx x) • (x 6 - x 1) := by
  rw [WallEdges.Wv_rep F, Jv_frame, (TailK1aClose.yf_obl F 3).1]; module

theorem uW_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : U36g.Residue236 F) : 0 < ⟪x 5 - x 2, WallEdges.Wv x⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hneg := Res236K.x5x2_neg F hC.2.2.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hR.2.2
  rw [← A84.Wv_eq]; unfold A65.Wv; rw [inner_neg_right]; linarith

private theorem uTp_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hB5 : 0 < B5x x) :
    ⟪x 5 - x 2, WallEdges.Wv x - Yf x 3 0 • Jv x⟫ < 0 ∧
    0 < ⟪x 5 - x 2, WallEdges.Wv x⟫ ∧ 0 < ⟪x 5 - x 2, Jv x⟫ := by
  obtain ⟨hm, hh, hl0, hl1⟩ := A84.lam_range F hCR hq hr
  obtain ⟨th0, th1⟩ := thx_range F hCR hq hr
  obtain ⟨g11, g22, g12, hΔ⟩ := gramP F hCR.1
  have hp := hp3 F
  have hE0 : ⟪x 6 - x 2, WallEdges.Wv x - Yf x 3 0 • Jv x⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, Wperp F hCR hq hr hR, Jperp F]; ring
  rw [Tp_vec F] at hE0 ⊢
  obtain ⟨h2, hid⟩ := keyT F _ _ hE0
  have hb : 0 < WallEdges.mm x + Yf x 3 0 * (1 - thx x) := by
    have := mul_pos hp (sub_pos.2 th1); linarith
  have hmm : (Gm x 2 2 - Gm x 1 2) * (((WallEdges.mm x + Yf x 3 0 * (1 - thx x))) * Gm x 1 1 +
      (WallEdges.hh x + Yf x 3 0 * thx x) * Gm x 1 2) =
      (WallEdges.mm x + Yf x 3 0 * (1 - thx x)) * (Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2) := by
    linear_combination Gm x 1 2 * h2
  have hm0 : 0 < ((WallEdges.mm x + Yf x 3 0 * (1 - thx x))) * Gm x 1 1 +
      (WallEdges.hh x + Yf x 3 0 * thx x) * Gm x 1 2 := by
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (show 0 ≤ Gm x 2 2 - Gm x 1 2 by linarith) (neg_nonneg.2 hn),
      mul_pos hb hΔ, g22, g12, hmm, hn, hb, hΔ]
  have hneg : ⟪x 5 - x 2, ((WallEdges.mm x + Yf x 3 0 * (1 - thx x))) • (x 2 - x 1) +
      (WallEdges.hh x + Yf x 3 0 * thx x) • (x 6 - x 1)⟫ < 0 := by
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hΔ.le hn, mul_pos hB5 hm0, hid, hΔ, hn, hB5, hm0]
  have hW := uW_pos F hCR hR
  refine ⟨hneg, hW, ?_⟩
  rw [← Tp_vec F, inner_sub_right, real_inner_smul_right] at hneg
  by_contra hn; push Not at hn
  linarith only [mul_nonneg hp.le (neg_nonneg.2 hn), hneg, hW, hp, hn]

/-! ### (2) facets at `w0` -/

/-- 2b: when `B5 > 0` the normal is a positive multiple of a pencil point `W - y0 J`, `0 < y0 < p`. -/
theorem w0_pencil (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hB5 : 0 < B5x x) :
    ∃ y0 κ : ℝ, 0 < y0 ∧ y0 < Yf x 3 0 ∧ 0 < κ ∧ w0 x = κ • (WallEdges.Wv x - y0 • Jv x) := by
  obtain ⟨hTn, hUW, hUJ⟩ := uTp_neg F hCR hq hr hR hB5
  obtain ⟨g11, g22, g12, hΔ⟩ := gramP F hCR.1
  have hd := hd5 F
  have hD := detG_pos F
  have hp := hp3 F
  have hc0 : 0 < cw0 x 0 := by
    have h := cw0_zero_eq F hd
    have h' : 0 < cw0 x 0 * detG x := by rw [h]; exact div_pos hB5 hd
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (neg_nonneg.2 hn) hD.le, h', hn, hD]
  obtain ⟨y0, hy0eq⟩ : ∃ y0 : ℝ, ⟪x 5 - x 2, WallEdges.Wv x⟫ = y0 * ⟪x 5 - x 2, Jv x⟫ :=
    ⟨_, (div_mul_cancel₀ _ hUJ.ne').symm⟩
  have hy0 : 0 < y0 := by
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (neg_nonneg.2 hn) hUJ.le, hUW, hy0eq, hn, hUJ]
  have hyp : y0 < Yf x 3 0 := by
    rw [inner_sub_right, real_inner_smul_right] at hTn
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (sub_nonneg.2 hn) hUJ.le, hTn, hy0eq, hn, hUJ]
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * (Yf x 3 0 - y0) = cw0 x 0 :=
    ⟨_, div_pos hc0 (sub_pos.2 hyp), div_mul_cancel₀ _ (sub_pos.2 hyp).ne'⟩
  refine ⟨y0, κ, hy0, hyp, hκ0, ?_⟩
  obtain ⟨dep25, dep26, dep0⟩ := w0_depths F hd
  have EW0 : ⟪x 6 - x 2, w0 x⟫ = 0 := by rw [inner_sub_left]; linarith
  have UW0 : ⟪x 5 - x 2, w0 x⟫ = 0 := by rw [inner_sub_left]; linarith
  have hp3' := (TailK1aClose.yf_obl F 3).1
  have hZ : w0 x - κ • (WallEdges.Wv x - y0 • Jv x) =
      (cw0 x 1 - κ * (WallEdges.mm x + y0 * (1 - thx x))) • (x 2 - x 1) +
        (cw0 x 2 - κ * (WallEdges.hh x + y0 * thx x)) • (x 6 - x 1) := by
    have e : w0 x - κ • (WallEdges.Wv x - y0 • Jv x) =
        (cw0 x 0 - κ * (Yf x 3 0 - y0)) • (x 0 - x 1) +
        (cw0 x 1 - κ * (WallEdges.mm x + y0 * (1 - thx x))) • (x 2 - x 1) +
        (cw0 x 2 - κ * (WallEdges.hh x + y0 * thx x)) • (x 6 - x 1) := by
      unfold w0
      rw [WallEdges.Wv_rep F, Jv_frame, ← hp3']
      module
    rw [e, hκ, sub_self, zero_smul, zero_add]
  have hE : ⟪x 6 - x 2, w0 x - κ • (WallEdges.Wv x - y0 • Jv x)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, EW0,
      Wperp F hCR hq hr hR, Jperp F]; ring
  have hu : ⟪x 5 - x 2, w0 x - κ • (WallEdges.Wv x - y0 • Jv x)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, UW0, hy0eq]; ring
  rw [hZ] at hE hu
  have := Z_zero F hB5 _ _ hE hu
  rw [← hZ] at this
  exact sub_eq_zero.1 this

/-- 2b: facet rows of the pencil `T(y) = W - y J`, `0 < y < p`: all but 3 and 8 are automatic
(row 6 needs `J6 >= 0`, i.e. `0 <= <N6, x6 - x1>`, the mirror hypothesis `J8' >= 0` of the leaf). -/
theorem pencil_signs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) {y : ℝ} (hy0 : 0 < y)
    (hyp : y < Yf x 3 0) :
    ⟪F.N 0, WallEdges.Wv x - y • Jv x⟫ < 0 ∧ ⟪F.N 1, WallEdges.Wv x - y • Jv x⟫ < 0 ∧
    ⟪F.N 2, WallEdges.Wv x - y • Jv x⟫ < 0 ∧ ⟪F.N 4, WallEdges.Wv x - y • Jv x⟫ < 0 ∧
    ⟪F.N 5, WallEdges.Wv x - y • Jv x⟫ < 0 ∧ 0 < ⟪F.N 6, WallEdges.Wv x - y • Jv x⟫ ∧
    0 < ⟪F.N 7, WallEdges.Wv x - y • Jv x⟫ := by
  obtain ⟨hm, hh, hl0, hl1⟩ := A84.lam_range F hCR hq hr
  obtain ⟨th0, th1⟩ := thx_range F hCR hq hr
  obtain ⟨w0', w1, w2, w3, w4, w5, w6, w7, w8⟩ := A84.W_signs F hCR hq hr hR
  simp only [A84.Wv_eq] at w0' w1 w2 w4 w6 w7
  have hp := hp3 F
  have hp3' := (TailK1aClose.yf_obl F 3).1
  have nJ : ∀ k : Fin 9, ⟪F.N k, Jv x⟫ =
      (F.f k (x 0) - F.f k (x 2)) - thx x * (F.f k (x 6) - F.f k (x 2)) := by
    intro k
    rw [Jv_eq, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  have nT : ∀ (k : Fin 9) (z : ℝ), ⟪F.N k, WallEdges.Wv x - z • Jv x⟫ =
      ⟪F.N k, WallEdges.Wv x⟫ - z * ⟪F.N k, Jv x⟫ := by
    intro k z; rw [inner_sub_right, real_inner_smul_right]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have z0 := F.zero 0 0 (by decide); have z1 := F.zero 0 1 (by decide); have z2 := F.zero 0 2 (by decide)
    have g6 := F.neg 0 6 (by decide)
    rw [nT, nJ]; simp only [z0, z2]
    linarith only [mul_pos (mul_pos hy0 th0) (neg_pos.2 g6), w0', hy0, th0, g6]
  · have z0 := F.zero 1 0 (by decide); have z6 := F.zero 1 6 (by decide)
    have g2 := F.neg 1 2 (by decide)
    rw [nT, nJ]; simp only [z0, z6]
    linarith only [mul_pos (mul_pos hy0 (sub_pos.2 th1)) (neg_pos.2 g2), w1, hy0, th1, g2]
  · have z0 := F.zero 2 0 (by decide); have z2 := F.zero 2 2 (by decide)
    have g6 := F.neg 2 6 (by decide)
    rw [nT, nJ]; simp only [z0, z2]
    linarith only [mul_pos (mul_pos hy0 th0) (neg_pos.2 g6), w2, hy0, th0, g6]
  · have z0 := F.zero 4 0 (by decide); have z6 := F.zero 4 6 (by decide)
    have g2 := F.neg 4 2 (by decide)
    rw [nT, nJ]; simp only [z0, z6]
    linarith only [mul_pos (mul_pos hy0 (sub_pos.2 th1)) (neg_pos.2 g2), w4, hy0, th1, g2]
  · have h3 := A90.fCoord F 5
    have z1 := F.zero 5 1 (by decide); have z2 := F.zero 5 2 (by decide); have z6 := F.zero 5 6 (by decide)
    have g0 := F.neg 5 0 (by decide)
    rw [z1, z2, z6] at h3
    have e : F.f 5 (x 3) = oblX0 x 3 * F.f 5 (x 0) := by linear_combination h3
    rw [nT, nJ, A90.fW F 5]; simp only [z2, z6, e]
    have hyp' : y < oblX0 x 3 := by rw [← hp3']; exact hyp
    linarith only [mul_pos (sub_pos.2 hyp') (neg_pos.2 g0), hyp', g0]
  · have g1 := F.neg 6 1 (by decide)
    have hBc : (WallEdges.mm x + Yf x 3 0 * (1 - thx x)) * ⟪F.N 6, x 2 - x 1⟫ +
        (WallEdges.hh x + Yf x 3 0 * thx x) * ⟪F.N 6, x 6 - x 1⟫ > 0 := by
      rw [F.inner_sub, F.zero 6 2 (by decide)]
      have hb : 0 < WallEdges.mm x + Yf x 3 0 * (1 - thx x) := by
        have := mul_pos hp (sub_pos.2 th1); linarith
      have hc : 0 ≤ WallEdges.hh x + Yf x 3 0 * thx x := by
        have := mul_pos hp th0; linarith
      linarith only [mul_pos hb (neg_pos.2 g1), mul_nonneg hc hJ6, hb, g1, hc, hJ6]
    have hTp : ⟪F.N 6, WallEdges.Wv x - Yf x 3 0 • Jv x⟫ > 0 := by
      rw [Tp_vec F, inner_add_right, real_inner_smul_right, real_inner_smul_right]; exact hBc
    rw [nT] at hTp ⊢
    have key : Yf x 3 0 * (⟪F.N 6, WallEdges.Wv x⟫ - y * ⟪F.N 6, Jv x⟫) =
        (Yf x 3 0 - y) * ⟪F.N 6, WallEdges.Wv x⟫ +
          y * (⟪F.N 6, WallEdges.Wv x⟫ - Yf x 3 0 * ⟪F.N 6, Jv x⟫) := by ring
    have hpos : 0 < Yf x 3 0 * (⟪F.N 6, WallEdges.Wv x⟫ - y * ⟪F.N 6, Jv x⟫) := by
      rw [key]; linarith only [mul_pos (sub_pos.2 hyp) w6, mul_pos hy0 hTp, hyp, w6, hy0, hTp]
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hp.le (neg_nonneg.2 hn), hpos, hp, hn]
  · have z2 := F.zero 7 2 (by decide); have z6 := F.zero 7 6 (by decide)
    have g0 := F.neg 7 0 (by decide)
    rw [nT, nJ, w7]; simp only [z2, z6]
    linarith only [mul_pos hy0 (neg_pos.2 g0), hy0, g0]

/-! ### (3) depths at `w0` (A91 2c, 3 (15)) -/

theorem w0_z60 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ht1 : t < 1) :
    ⟪x 0, w0 x⟫ < ⟪x 2, w0 x⟫ ∧ ⟪x 0, w0 x⟫ < ⟪x 4, w0 x⟫ := by
  have hd := hd5 F
  have hp := hp3 F
  obtain ⟨dA, dB, dC⟩ := w0_dual F
  obtain ⟨dep25, dep26, dep0⟩ := w0_depths F hd
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hT := M4.type24OfFac F
  have hω5 : 0 < omega5 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).2.2.1
  have hf : 0 < Yf x 5 2 := by
    rw [(TailK1aClose.yf_obl F 5).2.2]; exact hT.X6_pos (v := 5) (by decide)
  have e5 : Yf x 5 0 + Yf x 5 1 - 1 = omega5 x * Yf x 5 2 := by
    have y5 := TailK1aClose.yf_obl F 5
    rw [y5.1, y5.2.1, y5.2.2]; unfold omega5; exact (div_mul_cancel₀ _ (by rw [← y5.2.2]; exact hf.ne')).symm
  have hsum : 1 < Yf x 5 0 + Yf x 5 1 + Yf x 5 2 := by linarith only [mul_pos hω5 hf, hf, e5, hω5]
  have hh1 : hh5 x < 1 := by
    unfold hh5; rw [div_lt_one hd]; linarith
  have hhd : hh5 x * Yf x 5 0 = 1 - Yf x 5 1 - Yf x 5 2 := by unfold hh5; exact div_mul_cancel₀ _ hd.ne'
  refine ⟨by linarith, ?_⟩
  -- facet 7 data
  have z2 := F.zero 7 2 (by decide); have z3 := F.zero 7 3 (by decide); have z6 := F.zero 7 6 (by decide)
  have g1 := F.neg 7 1 (by decide); have g5 := F.neg 7 5 (by decide)
  have n3 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by rw [F.inner_sub, z3, z2]; ring
  have n5 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by rw [F.inner_sub, z2]; linarith
  have hu5 : x 5 - x 2 = Yf x 5 0 • (x 0 - x 1) + (Yf x 5 1 - 1) • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have h := a88_xi_eq F 5
    calc x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) := by abel
      _ = _ := by rw [h]; module
  rw [a88_v_eq F, A84.N_frame] at n3
  rw [hu5, A84.N_frame] at n5
  simp only [z2, z6] at n3 n5
  have hG : 0 < Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) + Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2) := by
    have key : (-F.f 7 (x 1)) * (Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) + Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2)) =
        Yf x 5 0 * (Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + (Yf x 3 1 - 1) * (0 - F.f 7 (x 1)) +
          Yf x 3 2 * (0 - F.f 7 (x 1))) -
        Yf x 3 0 * (Yf x 5 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + (Yf x 5 1 - 1) * (0 - F.f 7 (x 1)) +
          Yf x 5 2 * (0 - F.f 7 (x 1))) := by ring
    rw [n3] at key
    by_contra hn; push Not at hn
    linarith only [mul_pos hp (neg_pos.2 n5), mul_nonneg (neg_pos.2 g1).le (neg_nonneg.2 hn), key,
      hp, n5, g1, hn]
  have hP : 0 < Yf x 3 0 * hh5 x + Yf x 3 1 + Yf x 3 2 - 1 := by
    have hdP : Yf x 5 0 * (Yf x 3 0 * hh5 x + Yf x 3 1 + Yf x 3 2 - 1) =
        Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) + Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2) := by
      linear_combination Yf x 3 0 * hhd
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hd.le (neg_nonneg.2 hn), hG, hdP, hd, hn]
  have i3 : ⟪x 3 - x 1, w0 x⟫ = Yf x 3 0 * hh5 x + Yf x 3 1 + Yf x 3 2 := by
    rw [a88_xi_eq F 3]
    simp only [inner_add_left, real_inner_smul_left, dA, dB, dC]; ring
  have hq3 : ⟪x 3 - x 0, w0 x⟫ = s * ⟪x 4 - x 0, w0 x⟫ + t * ⟪x 5 - x 0, w0 x⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [inner_sub_left] at hq3 i3 dA dB dC
  have hz50 : ⟪x 5, w0 x⟫ - ⟪x 0, w0 x⟫ = 1 - hh5 x := by linarith
  rw [hz50] at hq3
  by_contra hn; push Not at hn
  linarith only [mul_nonneg hs.le (sub_nonneg.2 hn), mul_pos (sub_pos.2 ht1) (sub_pos.2 hh1), hP,
    hq3, i3, dA, hs, hn, ht1, hh1]

/-- `z3 > z2` at `w0` (A91 (15), first line) -/
theorem w0_z32 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ⟪x 2, w0 x⟫ < ⟪x 3, w0 x⟫ := by
  have hd := hd5 F
  have hp := hp3 F
  obtain ⟨dA, dB, dC⟩ := w0_dual F
  have hx3 := hCR.2.2.2.2.2.2.1
  have hT := M4.type24OfFac F
  have z2 := F.zero 7 2 (by decide); have z3 := F.zero 7 3 (by decide); have z6 := F.zero 7 6 (by decide)
  have g1 := F.neg 7 1 (by decide); have g5 := F.neg 7 5 (by decide)
  have hhd : hh5 x * Yf x 5 0 = 1 - Yf x 5 1 - Yf x 5 2 := by unfold hh5; exact div_mul_cancel₀ _ hd.ne'
  have n3 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by rw [F.inner_sub, z3, z2]; ring
  have n5 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by rw [F.inner_sub, z2]; linarith
  have hu5 : x 5 - x 2 = Yf x 5 0 • (x 0 - x 1) + (Yf x 5 1 - 1) • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have h := a88_xi_eq F 5
    calc x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) := by abel
      _ = _ := by rw [h]; module
  rw [a88_v_eq F, A84.N_frame] at n3
  rw [hu5, A84.N_frame] at n5
  simp only [z2, z6] at n3 n5
  have hG : 0 < Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) + Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2) := by
    have key : (-F.f 7 (x 1)) * (Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) + Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2)) =
        Yf x 5 0 * (Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + (Yf x 3 1 - 1) * (0 - F.f 7 (x 1)) +
          Yf x 3 2 * (0 - F.f 7 (x 1))) -
        Yf x 3 0 * (Yf x 5 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + (Yf x 5 1 - 1) * (0 - F.f 7 (x 1)) +
          Yf x 5 2 * (0 - F.f 7 (x 1))) := by ring
    rw [n3] at key
    by_contra hn; push Not at hn
    linarith only [mul_pos hp (neg_pos.2 n5), mul_nonneg (neg_pos.2 g1).le (neg_nonneg.2 hn), key,
      hp, n5, g1, hn]
  have hP : 0 < Yf x 3 0 * hh5 x + Yf x 3 1 + Yf x 3 2 - 1 := by
    have hdP : Yf x 5 0 * (Yf x 3 0 * hh5 x + Yf x 3 1 + Yf x 3 2 - 1) =
        Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) + Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2) := by
      linear_combination Yf x 3 0 * hhd
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hd.le (neg_nonneg.2 hn), hG, hdP, hd, hn]
  have i3 : ⟪x 3 - x 1, w0 x⟫ = Yf x 3 0 * hh5 x + Yf x 3 1 + Yf x 3 2 := by
    rw [a88_xi_eq F 3]
    simp only [inner_add_left, real_inner_smul_left, dA, dB, dC]; ring
  simp only [inner_sub_left] at i3 dB
  linarith

/-- level 3 of the tie `z2 = z6`: `(x6 - x2).(x6 - x2) > 0` -/
theorem tie_E (F : S0xFac 9 s0x_S24 x) : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
  have hx := H24.SAT.inj_of_fac F
  have := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (6 : Fin 7) ≠ 2 by decide)))
  rw [inner_sub_left] at this; linarith

/-- level 2 of the tie `z5 = z2`: `(x5 - x2).J > 0` (A91 2b/2c; equivalent to `(x5-B).J > 0`) -/
theorem tie_J (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hB5 : 0 < B5x x) :
    ⟪x 5, -Jv x⟫ < ⟪x 2, -Jv x⟫ := by
  have h := (uTp_neg F hCR hq hr hR hB5).2.2
  rw [inner_sub_left] at h
  rw [inner_neg_right, inner_neg_right]; linarith

/-! ### (4) the certificate -/

/-- `E = x6 - x2` is orthogonal to `J` -/
theorem Jv_perp (F : S0xFac 9 s0x_S24 x) : ⟪x 6 - x 2, Jv x⟫ = 0 := by
  have hx := H24.SAT.inj_of_fac F
  have hE := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (show (6 : Fin 7) ≠ 2 by decide)))
  unfold Jv
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 6 - x 2) (x 0 - x 2)]
  field_simp
  ring

/-- 3b, `n3(w0) > 0`, `n8(w0) > 0`: `LexAny {w0, -J, C - B}` (rim `0-5-2-6-4`). -/
theorem guard_lex_n3pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) (ht1 : t < 1)
    (hn3 : 0 < ⟪F.N 3, w0 x⟫) (hn8 : 0 < ⟪F.N 8, w0 x⟫) : Gen.LexAny F := by
  have hd : 0 < Yf x 5 0 := by
    obtain ⟨y0, -, -⟩ := TailK1aClose.yf_obl F 5
    rw [y0]; exact (T24.M4.type24OfFac F).X0_pos (v := 5) (by decide)
  obtain ⟨y0, κ, hy0, hyp, hκ, hw⟩ := w0_pencil F hCR hq hr hR hB5
  obtain ⟨p0, p1, p2, p4, p5, p6, p7⟩ := pencil_signs F hCR hq hr hR hJ6 hy0 hyp
  have key : ∀ k : Fin 9, ⟪F.N k, w0 x⟫ = κ * ⟪F.N k, WallEdges.Wv x - y0 • Jv x⟫ := by
    intro k; rw [hw, real_inner_smul_right]
  have n0 : ⟪F.N 0, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p0
  have n1 : ⟪F.N 1, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p1
  have n2 : ⟪F.N 2, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p2
  have n4 : ⟪F.N 4, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p4
  have n5 : ⟪F.N 5, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p5
  have n6 : 0 < ⟪F.N 6, w0 x⟫ := by rw [key]; exact mul_pos hκ p6
  have n7 : 0 < ⟪F.N 7, w0 x⟫ := by rw [key]; exact mul_pos hκ p7
  obtain ⟨d52, d26, -⟩ := w0_depths F hd
  obtain ⟨z02, z04⟩ := w0_z60 F hCR ht1
  have hJ := tie_J F hCR hq hr hR hB5
  have hEE := tie_E F
  have hDJ : ⟪x 2, -Jv x⟫ = ⟪x 6, -Jv x⟫ := by
    have := Jv_perp F
    rw [inner_sub_left] at this
    rw [inner_neg_right, inner_neg_right]; linarith
  refine gen_closer F A65.rimP (by norm_num) A65.rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} A65.rimP_cyc
    (w0 x) (-Jv x) (x 6 - x 2) ?_ ?_ A65.prsLow5 ?_ A65.prs_ok.2.1
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact lp_pos hn3
    · exact lp_pos n6
    · exact lp_pos n7
    · exact lp_pos hn8
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg n0
    · exact lp_neg n1
    · exact lp_neg n2
    · exact lp_neg n4
    · exact lp_neg n5
  · intro p hp
    simp only [A65.prsLow5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt (show ⟪x 0, w0 x⟫ < ⟪x 5, w0 x⟫ by linarith)
    · exact ll_of_eq_lt d52.symm hJ
    · exact A35.ll3 d26 hDJ hEE
    · exact ll_of_lt z04

/-- 3a, `n3(w0) < 0`, `n8(w0) > 0`: `LexAny {w0, J, B - C}` (rim `rimN = 3-5-2-6-4`, path `6<2<5<3`). -/
theorem guard_lex_n3neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hB5 : 0 < B5x x) (hJ6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫)
    (hn3 : ⟪F.N 3, w0 x⟫ < 0) (hn8 : 0 < ⟪F.N 8, w0 x⟫) : Gen.LexAny F := by
  have hd := hd5 F
  obtain ⟨y0, κ, hy0, hyp, hκ, hw⟩ := w0_pencil F hCR hq hr hR hB5
  obtain ⟨p0, p1, p2, p4, p5, p6, p7⟩ := pencil_signs F hCR hq hr hR hJ6 hy0 hyp
  have key : ∀ k : Fin 9, ⟪F.N k, w0 x⟫ = κ * ⟪F.N k, WallEdges.Wv x - y0 • Jv x⟫ := by
    intro k; rw [hw, real_inner_smul_right]
  have n0 : ⟪F.N 0, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p0
  have n1 : ⟪F.N 1, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p1
  have n2 : ⟪F.N 2, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p2
  have n4 : ⟪F.N 4, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p4
  have n5 : ⟪F.N 5, w0 x⟫ < 0 := by rw [key]; exact mul_neg_of_pos_of_neg hκ p5
  have n6 : 0 < ⟪F.N 6, w0 x⟫ := by rw [key]; exact mul_pos hκ p6
  have n7 : 0 < ⟪F.N 7, w0 x⟫ := by rw [key]; exact mul_pos hκ p7
  obtain ⟨d52, d26, -⟩ := w0_depths F hd
  have hJ := tie_J F hCR hq hr hR hB5
  have hEE : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    rw [← neg_sub (x 6) (x 2), inner_neg_right, inner_neg_right]; linarith [tie_E F]
  have hDJ : ⟪x 6, Jv x⟫ = ⟪x 2, Jv x⟫ := by
    have := Jv_perp F
    rw [inner_sub_left] at this; linarith
  have hJ' : ⟪x 2, Jv x⟫ < ⟪x 5, Jv x⟫ := by
    rw [inner_neg_right, inner_neg_right] at hJ; linarith
  have z32 := w0_z32 F hCR
  refine gen_closer F A65.rimN (by norm_num) A65.rimN_inj {6, 7, 8} {0, 1, 2, 3, 4, 5} A65.rimN_cyc
    (w0 x) (Jv x) (x 2 - x 6) ?_ ?_ [(3, 2), (2, 1), (1, 0)] ?_ (by decide)
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact lp_pos n6
    · exact lp_pos n7
    · exact lp_pos hn8
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg n0
    · exact lp_neg n1
    · exact lp_neg n2
    · exact lp_neg hn3
    · exact lp_neg n4
    · exact lp_neg n5
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact A35.ll3 d26.symm hDJ hEE
    · exact ll_of_eq_lt d52 hJ'
    · exact ll_of_lt (show ⟪x 5, w0 x⟫ < ⟪x 3, w0 x⟫ by linarith)

/-! ### (5) the reduced leaf -/

def Guard1bR3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x →
    (B5x x ≤ 0 ∨ ⟪F.N 3, w0 x⟫ = 0 ∨ ⟪F.N 8, w0 x⟫ ≤ 0) → False

theorem j6_of_j8mirror (F : S0xFac 9 s0x_S24 x) (h : 0 ≤ J8 (Sym.sym24 F)) :
    0 ≤ ⟪F.N 6, x 6 - x 1⟫ := by
  have hneg := F.neg 6 1 (by decide)
  unfold J8 at h
  simp only [Sym.sym24_N, Sym.sym24_f] at h
  have e1 : (x ∘ pi24) 2 - (x ∘ pi24) 1 = x 6 - x 1 := by simp [pi24]
  have e2 : (x ∘ pi24) 1 = x 1 := by simp [pi24]
  have e3 : sig24 8 = 6 := by decide
  rw [e1, e2, e3] at h
  have hd : 0 < -F.f 6 (x 1) := neg_pos.2 hneg
  exact (div_nonneg_iff.1 h).elim (fun h' => h'.1) (fun h' => absurd h'.2 (not_le.2 hd))

theorem guard1bR2_of (h : Guard1bR3) : A88.Guard1bR2 := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG
  by_cases hc : B5x x ≤ 0 ∨ ⟪F.N 3, w0 x⟫ = 0 ∨ ⟪F.N 8, w0 x⟫ ≤ 0
  · exact h x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hc
  · push Not at hc
    have hJ6 := j6_of_j8mirror F hJ'
    rcases lt_or_gt_of_ne hc.2.1 with h3 | h3
    · exact hCR.2.1.1.2.2.2.1 (guard_lex_n3neg F hCR hq hr hR hc.1 hJ6 h3 hc.2.2)
    · exact hCR.2.1.1.2.2.2.1 (guard_lex_n3pos F hCR hq hr hR hc.1 hJ6 ht1 h3 hc.2.2)

end Minimality.A95
