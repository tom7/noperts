module

public import Minimality.Cell2CrownB
public import Minimality.ChainAssembly

@[expose] public section

/-!
# c2crownA: crown (A) of `Cell2E9` against the `n_236` row of `BoxL1`

* `n7_V012_eq_bE9`: `<N_236, V012> = f_236(x1) * (z2 - z0)` at `b' = capView x 1 ω3 0` (`f_236(x1) < 0`), so
  `BoxL1`'s row `<N_236, V012> <= 0` is exactly `F1a = z2 - z0 >= 0`.
* `cell2_n7neg_false`: Cell 2 with the strict row is impossible (crown (A)'s row `z2 <= z0` fails).
* on the tie slice `z0 = z2`: `tie_z6_lt` (crown (A) + `a + b > 1` force `z6 < z1`, i.e. `h02 + ω3 h12 > 0`),
  `tie_z4_lt_z3`, `tie_lexAny` (lex tilt `d1 = x6 - x2`, `d2 = x1 - x2` of `b'` closes the slice when the angle
  of triangle `0 2 6` at `x2` is obtuse), `tie_tilt_id` (no tilt of `b'` keeping `012`, `236` down breaks the tie
  otherwise).
* `cell2_residual` / `cell2_hole_residual`: assembly with the residual of the tie slice.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.C2E9 Minimality.ChainAssembly Minimality.LexCell
open Minimality.H24K.SAT Minimality.T24.Kenobi Minimality.T24.Z0

namespace Minimality.C2CrownA

variable {x : Fin 7 → ℝ³}

/-- **The identity** `<N_236, V012> = f_236(x1) * (z2 - z0)` at `b'` (positive scalar `p = -f_236(x1)`). -/
theorem n7_V012_eq_bE9 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ = F.f 7 (x 1) * (⟪x 2, bE9 x⟫ - ⟪x 0, bE9 x⟫) := by
  have h7 := Belt.f7_rel F
  have z2 := F.zero 7 2 (by decide)
  have e1 : ⟪F.N 7, x 0 - x 1⟫ = F.f 7 (x 0) - F.f 7 (x 1) := (F.hN 7 _ _).symm
  have e2 : ⟪F.N 7, x 2 - x 1⟫ = F.f 7 (x 2) - F.f 7 (x 1) := (F.hN 7 _ _).symm
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, e1, e2, h7, z2, g00, g01, g11]
  simp only [bE9, capView, one_smul, zero_smul, add_zero, inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_comm]
  ring

/-- `<N_236, V012> <= 0  <->  z0 <= z2` at `b'`. -/
theorem n7_V012_nonpos_iff (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ ≤ 0 ↔ ⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ := by
  rw [n7_V012_eq_bE9]
  have hf := F.neg 7 1 (by decide)
  constructor
  · intro h
    by_contra hc
    have hc' : ⟪x 2, bE9 x⟫ - ⟪x 0, bE9 x⟫ < 0 := by linarith [not_le.1 hc]
    nlinarith [mul_pos_of_neg_of_neg hf hc']
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg hf.le (by linarith)

/-- `M = r (a + b - 1) - c (p + q - 1) < 0` (from `crownB_false`'s proof; no `q < 1`, no `c <= r`). -/
theorem M_neg (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1) < 0 := by
  have hv := Minimality.VV03.v0_pos F
  have ht := Minimality.VV03.t_pos F
  have hcop := Minimality.VV03.cop F
  unfold Minimality.VV03.v0 at hv
  unfold Minimality.VV03.v0 Minimality.VV03.vy at hcop
  have hK := K_neg F
  have e := algM _ _ _ _ _ _ _ _ _ hcop
  by_contra hn
  have hn' := not_lt.1 hn
  nlinarith [mul_nonneg hv.le hn', mul_neg_of_pos_of_neg ht hK]

/-- **Tie slice, `z6`**: `z0 = z2`, `z4 <= z0`, `a + b > 1`, `z0 > z1` force `z6 < z1` at `b'`. -/
theorem tie_z6_lt (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫)
    (h40 : ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫) (hab : 1 < oblX0 x 4 + oblX2 x 4)
    (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) : ⟪x 6, bE9 x⟫ < ⟪x 1, bE9 x⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have d4 := depth_rel F (bE9 x) 4
  rw [← htie] at d4
  by_contra hW
  have hW' : 0 ≤ ⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫ := by linarith [not_lt.1 hW]
  nlinarith [mul_nonneg hc.le hW', mul_pos (sub_pos.2 hab) hz0]

/-- **Tie slice, `z4 < z3`**: on `z0 = z2` with `z4 <= z0 <= z3`, `z0 > z1`, the rim pair `4 < 3` is strict
(else `M * Z = 0`). -/
theorem tie_z4_lt_z3 (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫)
    (h40 : ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫) (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫)
    (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) : ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫ := by
  have hM := M_neg F
  have d3 := depth_rel F (bE9 x) 3
  have d4 := depth_rel F (bE9 x) 4
  rw [← htie] at d3 d4
  by_contra hc
  have h34 := not_lt.1 hc
  have e30 : ⟪x 3, bE9 x⟫ = ⟪x 0, bE9 x⟫ := by linarith
  have e40 : ⟪x 4, bE9 x⟫ = ⟪x 0, bE9 x⟫ := by linarith
  have key : (oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1)) *
      (⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) = 0 := by
    first
    | linear_combination oblX6 x 3 * d4 - oblX6 x 4 * d3 - oblX6 x 3 * e40 + oblX6 x 4 * e30
    | linear_combination (-oblX6 x 3) * d4 + oblX6 x 4 * d3 + oblX6 x 3 * e40 - oblX6 x 4 * e30
  nlinarith [mul_neg_of_neg_of_pos hM hz0]

/-- **Tie slice, lex closer.**  Cell 2 (`r > 1`, `k3`), `z0 = z2`, `z4 < z3` at `b'`, and an obtuse angle of
triangle `0 2 6` at `x2` (`<x2 - x0, x6 - x2> > 0`): the lex view `(b', x6 - x2, x1 - x2)` is a closed cell
`0-2-3-4` (`012` down at level 1, `236` down at level 2) with `x0 <lex x2` and `x4 < x3`: `LexAny`. -/
theorem tie_lexAny (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (k3 : 0 < ⟪F.N 3, bE9 x⟫)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (h43 : ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫)
    (hobt : 0 < ⟪x 2 - x 0, x 6 - x 2⟫) : Gen.LexAny F := by
  have h3 := omega3_pos_of_r F hr
  have n0d1 : ⟪F.N 0, x 6 - x 2⟫ < 0 := by
    rw [← F.hN, F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  have n7d1 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
    rw [← F.hN, F.zero 7 2 (by decide), F.zero 7 6 (by decide), sub_zero]
  have n7d2 : ⟪F.N 7, x 1 - x 2⟫ < 0 := by
    rw [← F.hN, F.zero 7 2 (by decide), sub_zero]; exact F.neg 7 1 (by decide)
  refine ⟨4, inferInstance, Cell0234.c0234, Cell0234.U0234, Cell0234.Dn0234, bE9 x, x 6 - x 2, x 1 - x 2,
    le_refl 4, c0234_inj, Cell0234.cyc0234, ?_, ?_, ?_⟩
  · intro t ht
    have : t = 2 ∨ t = 3 ∨ t = 6 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl
    · exact Or.inl (n2_b F h3)
    · exact Or.inl k3
    · exact Or.inl (k6_pos F)
  · intro t ht
    have : t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 := by revert ht; revert t; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [n0_b F, neg_zero], Or.inl (by linarith)⟩
    · exact Or.inl (by linarith [n1_b F h3])
    · exact Or.inl (by linarith [k4_of_r F hr.le])
    · exact Or.inl (by linarith [n5_b F])
    · exact Or.inr ⟨by rw [n7_b F, neg_zero], Or.inr ⟨by rw [n7d1, neg_zero], by linarith⟩⟩
    · exact Or.inl (by linarith [k8_of_r F hr])
  · apply robUniLex_four_of_mixed
    · refine ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide, ?_⟩
      show LexPos3 (⟪x 2, bE9 x⟫ - ⟪x 0, bE9 x⟫) (⟪x 2, x 6 - x 2⟫ - ⟪x 0, x 6 - x 2⟫)
        (⟪x 2, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫)
      rw [← inner_sub_left (x 2) (x 0) (x 6 - x 2)]
      exact Or.inr ⟨by linarith, Or.inl hobt⟩
    · refine ⟨((2 : ZMod 4), (3 : ZMod 4)), by decide, ?_⟩
      show LexPos3 (⟪x 3, bE9 x⟫ - ⟪x 4, bE9 x⟫) (⟪x 3, x 6 - x 2⟫ - ⟪x 4, x 6 - x 2⟫)
        (⟪x 3, x 1 - x 2⟫ - ⟪x 4, x 1 - x 2⟫)
      exact Or.inl (by linarith)

/-- `BoxL1a`'s `h4 > 1` in oblique coordinates. -/
theorem ab_of_boxL1a (F : S0xFac 9 s0x_S24 x) (h : BoxL1a x F) : 1 < oblX0 x 4 + oblX2 x 4 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have := h.2.1
  rwa [h0, h1] at this

/-- The residual of the tie slice as a named Prop (the only Cell-2 points left by `cell2_residual`). -/
def Cell2TieRes (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫ ∧ ⟪x 6, bE9 x⟫ < ⟪x 1, bE9 x⟫ ∧ ⟪x 2 - x 0, x 6 - x 2⟫ ≤ 0 ∧
    ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫

end Minimality.C2CrownA
