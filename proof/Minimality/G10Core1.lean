module

public import Minimality.G10DUWire
public import Minimality.W6Views

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core1: formalization of Carbon A379 (hand) -- facet signs along `w6`, G1 has no (1,3) peaks,
the u8 -> w6(0) bridge, the grand-miracle `z5(0) > z0(0)`, and the G1 / F7A cell theorem.

Scratch file (module).
-/

namespace Minimality.G10Core1

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 0. Positivity of frame coordinates -/

theorem yf3_0_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

theorem yf5_1_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 1 = oblX2 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 5) (by decide)

theorem yf5_2_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

/-! ### 1. Facet signs along `w6(u)` (A379 sec. 1) -/

/-! ### 2. THEOREM-G1-NO-13-PEAKS -/

/-! ### 3. The bridge `u8 -> w6(0)` -/

/-! ### 4. GRAND-MIRACLE-W60 -/

/-- `BoxL1`'s `N7` half in shape form: `N7 . V012 <= 0` gives `B <= o3 A`. -/
theorem box_n7 (F : S0xFac 9 s0x_S24 x) (h : ⟪F.N 7, V012 x⟫ ≤ 0) :
    Gm x 0 0 - Gm x 0 1 ≤ omega3 x * (Gm x 1 1 - Gm x 0 1) := by
  have hp := yf3_0_pos' F
  have ho3 := omega3_mul_p' F
  have ev73 := w6_fexp F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h70 : Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ =
      -(Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev73
  have h72 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
  have hdot : ⟪F.N 7, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 7, x 0 - x 1⟫ +
      (Gm x 0 0 - Gm x 0 1) * ⟪F.N 7, x 2 - x 1⟫ := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have key : Yf x 3 0 * ⟪F.N 7, V012 x⟫ = (-F.f 7 (x 1)) *
      (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) := by
    rw [hdot, h72]; linear_combination (Gm x 1 1 - Gm x 0 1) * h70
  have hk : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have h1 : Yf x 3 0 * ⟪F.N 7, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le h
  rw [key] at h1
  have h2 : Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hk hc]
  rw [← ho3] at h2
  by_contra hc; push Not at hc
  nlinarith [mul_pos hp (sub_pos.2 hc)]

/-- `P = <x_i - x0, V012> > 0` from `h012 x i > 1`. -/
theorem inner_V012_pos {x : Fin 7 → ℝ³} (hM : 0 < M22_012 x) (hh0 : h012 x 0 = 1) {i : Fin 7}
    (hi : 1 < h012 x i) : 0 < ⟪x i - x 0, V012 x⟫ := by
  have e : ⟪x i - x 0, V012 x⟫ = ⟪x i - x 1, V012 x⟫ - ⟪x 0 - x 1, V012 x⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have h1 : ⟪x i - x 1, V012 x⟫ = M22_012 x * h012 x i := by
    rw [h012_eq_def]; field_simp
  have h2 : ⟪x 0 - x 1, V012 x⟫ = M22_012 x * h012 x 0 := by
    rw [h012_eq_def]; field_simp
  rw [e, h1, h2, hh0]
  nlinarith

/-! ### 5. The cell theorem (G1 or F7A) -/

end Minimality.G10Core1
