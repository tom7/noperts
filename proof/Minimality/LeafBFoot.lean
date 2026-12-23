module

public import MathlibSubset
public import Minimality.LeafB
public import Minimality.LeafBP7

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Rows

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
  Minimality.C2E36 Minimality.A66

variable {x : Fin 7 → ℝ³}

/-- Astra's `h` (C-coefficient of the 236 foot vector `W0 = pA + mB + hC`). -/
noncomputable abbrev hF (x : Fin 7 → ℝ³) : ℝ := WallEdges.hh x
/-- Astra's `m`. -/
noncomputable abbrev mF (x : Fin 7 → ℝ³) : ℝ := WallEdges.mm x

/-- foot tie `h (X+Y+2k) = n x - p J` with `n = p (1+w)`, unnormalised Gram:
`X=Gm 1 1, Y = Gm 2 2, k = -Gm 1 2, i = -Gm 0 1, j = -Gm 0 2`. -/
theorem foot_h (F : S0xFac 9 s0x_S24 x) :
    hF x * (Gm x 1 1 + Gm x 2 2 + 2 * (-Gm x 1 2)) =
      oblX0 x 3 * (1 + omega3 x) * (Gm x 1 1 + -Gm x 1 2) -
        oblX0 x 3 * (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) := by
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have hx := H24.SAT.inj_of_fac F
  have hpw := omega3_mul_X0 F
  have hS0 : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have e1 : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by
    module
  have e2 : x 2 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (1 - oblX2 x 3) • (x 2 - x 1) +
      (-oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  have hS : ⟪x 2 - x 6, x 2 - x 6⟫ = Gm x 1 1 + Gm x 2 2 + 2 * (-Gm x 1 2) := by
    rw [e1, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hN : ⟪x 2 - x 3, x 2 - x 6⟫ = -oblX0 x 3 * Gm x 0 1 + oblX0 x 3 * Gm x 0 2 +
      (1 - oblX2 x 3) * Gm x 1 1 + (oblX2 x 3 - 1 - oblX6 x 3) * Gm x 1 2 + oblX6 x 3 * Gm x 2 2 := by
    rw [e1, e2, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hlam : hF x = oblX6 x 3 - ⟪x 2 - x 3, x 2 - x 6⟫ / ⟪x 2 - x 6, x 2 - x 6⟫ := by
    unfold hF WallEdges.hh WallEdges.lam footLam; rfl
  rw [← hS, hlam, sub_mul, div_mul_cancel₀ _ hS0.ne', hN, hS]
  linear_combination (-(Gm x 1 1 + -Gm x 1 2)) * hpw

/-- `m + h = K`. -/
theorem m_add_h : mF x + hF x = oblX2 x 3 + oblX6 x 3 - 1 := by
  unfold mF hF WallEdges.mm WallEdges.hh; ring

/-- foot row `n f < h C5` with `n = p (1 + w)`, `C5 = e + f - (1 - d)`. -/
theorem foot_nf (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t) :
    oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 <
      hF x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5)) := by
  have hCR := h.cr
  have hpw := omega3_mul_X0 F
  have Tt := M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hW := (A84.W_signs F hCR h.q1 h.r1 h.res).2.2.1
  rw [A84.Wv_eq, WallEdges.Wv_rep F] at hW
  set κ := - F.f 2 (x 1) with hκ
  have hκp : 0 < κ := by have := F.neg 2 1 (by decide); rw [hκ]; linarith
  have n0 : ⟪F.N 2, x 0 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
  have n2 : ⟪F.N 2, x 2 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 2 (by decide)]; ring
  have n5 : ⟪F.N 2, x 5 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 5 (by decide)]; ring
  set c6 := ⟪F.N 2, x 6 - x 1⟫ with hc6
  have E2 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at E2
  rw [n5, n0, n2, ← hc6] at E2
  simp only [inner_add_right, real_inner_smul_right] at hW
  rw [n0, n2, ← hc6] at hW
  have key : κ * (oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 -
      hF x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5))) =
      oblX6 x 5 * (oblX0 x 3 * κ + mF x * κ + hF x * c6) := by
    have hm := m_add_h (x := x)
    linear_combination (hF x) * E2 + (κ * oblX6 x 5) * hpw - (κ * oblX6 x 5) * hm
  have : κ * (oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 -
      hF x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5))) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hf hW
  have := (mul_neg_iff.1 this).resolve_right (fun h' => absurd h'.1 (not_lt.2 hκp.le))
  linarith [this.2]

/-- foot row `n b < m C4` with `C4 = b + c - (1 - a)`. -/
theorem foot_nb (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PW x F s t) :
    oblX0 x 3 * (1 + omega3 x) * oblX2 x 4 <
      mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := by
  have hCR := h.cr
  have hpw := omega3_mul_X0 F
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hW := (A84.W_signs F hCR h.q1 h.r1 h.res).2.2.2.2.1
  rw [A84.Wv_eq, WallEdges.Wv_rep F] at hW
  set κ := - F.f 4 (x 1) with hκ
  have hκp : 0 < κ := by have := F.neg 4 1 (by decide); rw [hκ]; linarith
  have n0 : ⟪F.N 4, x 0 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 4 0 (by decide)]; ring
  have n6 : ⟪F.N 4, x 6 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 4 6 (by decide)]; ring
  have n4 : ⟪F.N 4, x 4 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 4 4 (by decide)]; ring
  set c2 := ⟪F.N 4, x 2 - x 1⟫ with hc2
  have E2 := congrArg (fun v : ℝ³ => ⟪F.N 4, v⟫) (coord_eq F 4)
  simp only [inner_add_right, real_inner_smul_right] at E2
  rw [n4, n0, n6, ← hc2] at E2
  simp only [inner_add_right, real_inner_smul_right] at hW
  rw [n0, n6, ← hc2] at hW
  have key : κ * (oblX0 x 3 * (1 + omega3 x) * oblX2 x 4 -
      mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4))) =
      oblX2 x 4 * (oblX0 x 3 * κ + hF x * κ + mF x * c2) := by
    have hm := m_add_h (x := x)
    linear_combination (mF x) * E2 + (κ * oblX2 x 4) * hpw - (κ * oblX2 x 4) * hm
  have : κ * (oblX0 x 3 * (1 + omega3 x) * oblX2 x 4 -
      mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4))) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hb (by linarith)
  have := (mul_neg_iff.1 this).resolve_right (fun h' => absurd h'.1 (not_lt.2 hκp.le))
  linarith [this.2]

end Minimality.LeafB.Rows
