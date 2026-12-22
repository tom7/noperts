module

public import Minimality.EdgeOrbitMirror

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.H24K.SAT Minimality.LexCell Minimality.A584
open Minimality.T24.Sym Minimality.EdgeOrbit Minimality.T24

namespace Minimality.Split16

variable {x : Fin 7 → ℝ³}

/-! ### Section 1: pure algebra -/

/-- (3): `w (z3 - z6) = q (w z2 + z0) + (r - 1) (w z6 + z0)`; with `z0 = -F`, `z2 = E`, `z6 = L`. -/
theorem z3_gt_z6_pure {p q r w z0 z2 z6 : ℝ} (hw : 0 < w) (hq : 0 < q) (hr : 1 ≤ r)
    (hwp : w * p = q + r - 1) (h2B : 0 < z0 + w * z2) (h2C : 0 ≤ z0 + w * z6) :
    z6 < p * z0 + q * z2 + r * z6 := by
  have key : w * (p * z0 + q * z2 + r * z6 - z6) = q * (z0 + w * z2) + (r - 1) * (z0 + w * z6) := by
    linear_combination z0 * hwp
  have : 0 < w * (p * z0 + q * z2 + r * z6 - z6) := by
    rw [key]; nlinarith [mul_pos hq h2B, mul_nonneg (sub_nonneg.2 hr) h2C]
  have := pos_of_mul_pos_right this hw.le
  linarith

example : (1 : ℝ) < (1 : ℝ) * (-1) + (1 / 2) * 2 + (3 / 2) * 1 := by
  have := z3_gt_z6_pure (p := 1) (q := 1 / 2) (r := 3 / 2) (w := 1) (z0 := -1) (z2 := 2) (z6 := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `z0 < 0 < min (z2, z6)` from (2) and `F = -z0 > 0`. -/
theorem z_signs_pure {w z0 z2 z6 : ℝ} (hw : 0 < w) (hF : z0 < 0) (h2B : 0 < z0 + w * z2)
    (h2C : 0 ≤ z0 + w * z6) : 0 < z2 ∧ 0 < z6 := by
  constructor
  · by_contra h; push Not at h; nlinarith [mul_nonneg hw.le (neg_nonneg.2 h)]
  · by_contra h; push Not at h; nlinarith [mul_nonneg hw.le (neg_nonneg.2 h)]

example : (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 :=
  z_signs_pure (w := 1) (z0 := -1) (z2 := 2) (z6 := 1) one_pos (by norm_num) (by norm_num) (by norm_num)

/-- depth at a frame vector: linearity in the oblique coordinates. -/
theorem z_rep16 (F : S0xFac 9 s0x_S24 x) (N : ℝ³) (v : Fin 7) :
    ⟪x v - x 1, N⟫ = oblX0 x v * ⟪x 0 - x 1, N⟫ + oblX2 x v * ⟪x 2 - x 1, N⟫ +
      oblX6 x v * ⟪x 6 - x 1, N⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have h : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    have := T.rep v
    calc x v - x 1 = (x 1 + oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
        oblX6 x v • (x 6 - x 1)) - x 1 := by rw [← this]
      _ = _ := by abel
  rw [h, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

theorem omega3_mul16 (F : S0xFac 9 s0x_S24 x) :
    omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  unfold omega3; field_simp

/-- **Sec. 1 (3)**: at any view `N`: `z3 > z6`, from `r ≥ 1`, `ω3 > 0` and the two linear facts (2),
`N·(A + ω B) > 0`, `N·(A + ω C) ≥ 0` (`A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`).
Needs neither axis test, nor `d < 1`. -/
theorem z3_gt_z6 (F : S0xFac 9 s0x_S24 x) (N : ℝ³) (hw : 0 < omega3 x) (hr : 1 ≤ oblX6 x 3)
    (h2B : 0 < ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), N⟫)
    (h2C : 0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), N⟫) :
    ⟪x 6, N⟫ < ⟪x 3, N⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  rw [inner_add_left, real_inner_smul_left] at h2B h2C
  have := z3_gt_z6_pure (p := oblX0 x 3) (r := oblX6 x 3) hw hq hr (omega3_mul16 F)
    h2B h2C
  have e := z_rep16 F N 3
  have e6 : ⟪x 6 - x 1, N⟫ = ⟪x 6 - x 1, N⟫ := rfl
  rw [← e] at this
  rw [inner_sub_left] at this e6
  simp only [inner_sub_left] at this ⊢
  linarith

/-! ### Section 2: the height function of edge `6 -> 1` -/

/-- `H(y) = e y_A + u y_B`, `e = oblX2 x 5`, `u = 1 - oblX0 x 5`. -/
noncomputable def hh (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  oblX2 x 5 * oblX0 x v + (1 - oblX0 x 5) * oblX2 x v

/-- `Z = D e - b u`. -/
noncomputable def ZZ (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 4) * oblX2 x 5 - oblX2 x 4 * (1 - oblX0 x 5)

/-! ### The five-rim for `s > 1` -/

/-! ### Facings for `s > 1` at `(N, W) = (x5 - x0, x1 - x0)`: facet 8 is down -/

/-! ### Sec. 2: the split (5), corrected -/

/-! ### Sec. 2 (7): `s > 1`, `z5 > z2` gives LexAny -/

/-! ### Combined residues (sec. 1 + 2) -/

/-! ### Sec. 3: the one-parameter family `N_lam = (x5 - x0) + lam (x2 - x0)` -/

/-- `N_lam = N + lam (B - A)`. -/
noncomputable def Nl (x : Fin 7 → ℝ³) (lam : ℝ) : ℝ³ := (x 5 - x 0) + lam • (x 2 - x 0)

/-- `H_lam(y) = (e + lam) y_A + (u + lam) y_B`. -/
noncomputable def hhl (x : Fin 7 → ℝ³) (lam : ℝ) (v : Fin 7) : ℝ :=
  (oblX2 x 5 + lam) * oblX0 x v + (1 - oblX0 x 5 + lam) * oblX2 x v

end Minimality.Split16
