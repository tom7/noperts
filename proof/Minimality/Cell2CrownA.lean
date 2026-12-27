module

public import Minimality.Cell2CrownB
public import Minimality.ChainAssembly

@[expose] public section

/-!
# Type 24: the face `236` in the view `V012`

`n7_V012_eq_bE9`: `⟪N 7, V012⟫ = f 7 (x 1) (z2 - z0)`, where `z` is the depth along `capView x 1 ω₃ 0`.  Since `f 7 (x 1) < 0`, the face is
not in front exactly if `z0 ≤ z2` (`n7_V012_nonpos_iff`).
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

end Minimality.C2CrownA
