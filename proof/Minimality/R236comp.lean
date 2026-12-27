module
public import MathlibSubset
public import Minimality.A46b
public import Minimality.HB

@[expose] public section

set_option autoImplicit false

/-!
# R236comp: the K1 / K2 closers (`Res236K.k1_lexAny`, `k2_lexAny`) composed on `Ctx`
Everything except `0 < P4`, `0 <= N3.T4` (resp. `P5`, `N3.T5`) is DERIVED from the Res236W context:
`OB1`, `omega3,4,5 > 0`, `r,q <= 1`, the hole rows, `mu4 > 0` (`A46b.rho_pos`), `mu5 > 0` (`A46b.nu_pos`),
`Delta4 = Delta5 > 0` (new: `R, S > 0` from `Alt236`).  The two scalar guards are the only missing facts.
-/

namespace Minimality.R236comp

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-- `R = M.W > 0` and `S = N.W > 0` (`W = -V236`): the depths of `x4, x5` at `V236` lie below `x0`'s. -/
theorem rs_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : U36g.Residue236 F) :
    ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ < ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ∧
    ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ < ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hx := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 3) (hx.ne (show (2 : Fin 7) ≠ 6 by decide))
  have hneg := Res236K.x5x2_neg F hC.2.2.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hR.2.2
  rw [inner_sub_left] at hneg
  rcases hR.2.2 with hA | hA
  · rw [max_lt_iff, lt_min_iff, lt_min_iff] at hA
    exact ⟨hA.1.2, hA.2.2⟩
  · exfalso
    rw [max_lt_iff, lt_min_iff, lt_min_iff] at hA
    linarith [hA.1.2]

/-- The shared depth determinant: `Delta4 > 0` (`Delta4 = R nu + rho S`). -/
theorem delta4_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) : 0 < Res236K.Delta4 x := by
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  have rho := A46b.rho_pos F hCR hq hr hR hB4
  have nu := A46b.nu_pos F hCR hq hr hR hB5
  obtain ⟨hR4, hR5⟩ := rs_pos F hCR hR
  rw [Res236K.delta4_eq]
  have hM : ⟪x 4 - x 0, -footVec (x 2) (x 6) (x 3)⟫ =
      ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ - ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ := by
    rw [inner_neg_right, inner_sub_left]; ring
  have hN : ⟪x 5 - x 0, -footVec (x 2) (x 6) (x 3)⟫ =
      ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ - ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ := by
    rw [inner_neg_right, inner_sub_left]; ring
  rw [hM, hN]
  linarith only [mul_pos (sub_pos.2 hR4) nu, mul_pos rho (sub_pos.2 hR5)]

theorem delta5_eq (x : Fin 7 → ℝ³) : Res236K.Delta5 x = Res236K.Delta4 x := by
  have e1 : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
  have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
  simp only [Res236K.Delta4, Res236K.Delta5, Res236K.T4, Res236K.T5, Res236K.mu4, Res236K.mu5,
    Res236K.P4, Res236K.P5, inner_add_right, real_inner_smul_right]
  rw [e1, e2]
  simp only [inner_sub_right, inner_neg_right]
  ring

/-- Hole row 0 in raw form. -/
theorem hrow_K1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫) := by
  have HR := (Wire60.holeRows_of_qr hCR hq hr).1
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  rw [g00, g11, g01] at HR
  exact HR

theorem hrow_K2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 6 - x 1⟫) := by
  have HR := (Wire60.holeRows_of_qr hCR hq hr).2.2.1
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  rw [g00, g22, g02] at HR
  exact HR

/-! ## The two A51 residues, reduced to the scalar guards -/

end Minimality.R236comp
