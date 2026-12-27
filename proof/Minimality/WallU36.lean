module

public import Minimality.Tie236
public import Minimality.U36

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split Minimality.B17 Minimality.TailK2Close Minimality.T24.Corner

namespace Minimality.WallU36

variable {x : Fin 7 → ℝ³}

/-! ## (1) the strengthened closer -/

/-! ## (2) depth rows on the wall -/

theorem z6u_core {g Y j k p q r w : ℝ} (hY : 0 < Y) (hj : 0 ≤ j) (hk : 0 ≤ k) (hp : 0 < p)
    (hq : q ≤ 1) (hw : w * p = q + r - 1) (hcs : j ^ 2 < g * Y) (hrow : 0 ≤ -g + w * Y + (w - 1) * j) :
    0 < r * Y - p * j + (1 - q) * k := by
  have h1 : 0 < w * Y - j := by
    by_contra hn; push Not at hn
    linarith only [hcs, mul_nonneg hY.le hrow, mul_nonneg (add_nonneg hY.le hj) (sub_nonneg.2 hn)]
  have hr : r = p * w + 1 - q := by linarith
  have : r * Y - p * j + (1 - q) * k = p * (w * Y - j) + (1 - q) * (Y + k) := by rw [hr]; ring
  rw [this]
  have := mul_pos hp h1
  linarith only [this, mul_nonneg (sub_nonneg.2 hq) (add_nonneg hY.le hk)]

/-- `z6(u) > 0` at `u = x3 - x2` (z relative to `x1`), from the fourth hole row,
`q ≤ 1` and `OB1`. -/
theorem z6u_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1) :
    0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 3
  have e : ⟪x 6 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 6 - x 1, x 0 - x 1⟫ +
      (oblX2 x 3 - 1) * ⟪x 6 - x 1, x 2 - x 1⟫ + oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have ca : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have cb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have hrow := hR.2.2.1
  rw [g00, g22, g02] at hrow
  have hY : 0 < Gm x 2 2 := by
    have := LC126Red.gm_quad F 0 0 1 (by simp)
    simpa using this
  have hg : 0 < Gm x 0 0 := by
    have := LC126Red.gm_quad F 1 0 0 (by simp)
    simpa using this
  have hcs : 0 < Gm x 2 2 * (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) := by
    have := LC126Red.gm_quad F (Gm x 2 2) 0 (-Gm x 0 2) (by
      intro h; exact hY.ne' h.1)
    linarith only [this]
  have hcs' : Gm x 0 2 ^ 2 < Gm x 0 0 * Gm x 2 2 := by
    have := (pos_iff_pos_of_mul_pos hcs).1 hY
    linarith
  rw [g00, g22, g02] at hcs'
  rw [g00] at hg
  rw [g22] at hY
  rw [e, ca, cb]
  have := z6u_core (g := ⟪x 0 - x 1, x 0 - x 1⟫) (Y := ⟪x 6 - x 1, x 6 - x 1⟫) (j := -⟪x 0 - x 1, x 6 - x 1⟫)
    (k := -⟪x 2 - x 1, x 6 - x 1⟫) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (w := omega3 x)
    hY (by linarith [hO.2.1]) (by linarith [hO.2.2]) hp hq hw
    (by linarith only [hcs']) (by linarith)
  linarith only [this]

/-! ## (3) the narrowed residue -/

end Minimality.WallU36
