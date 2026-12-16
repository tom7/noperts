module

public import Minimality.Cell2E36

@[expose] public section

/-!
# e36shape: three of the four `E36Shape4` inequalities are convexity facts

Frame at `x1`: `p q r = X(3)`, `a b c = X(4)`.  Two facet facts carry everything:
* `K6 := b (p + r - 1) - q (a + c - 1) < 0` (facet `046` at `x3`: `b f_046(x3) = -f_046(x1) K6`);
* `K2 := r (a + b - 1) - c (p + q - 1) < 0` (facet `0345` at `x2`: `f(x2) K6 = f(x6) K2`).
Then `D1` (with `c <= r`, `a + b >= 1`), `D2` (with `q <= 1`, `r >= 1`), `S6` (with `r >= 1`).  `S4` is NOT forced:
exact counter-shapes with `c > 1` (REPORT.md); it follows from `c <= 1` (`s4_of_c_le_one`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.ChainAssembly

namespace Minimality.E36S

variable {x : Fin 7 → ℝ³}

/-- `K6 < 0`: facet `046` at `x3`. -/
theorem k6_neg (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) < 0 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e3 := f_rep F 4 3
  have e4 := f_rep F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e4
  rw [F.zero 4 4 (by decide)] at e4
  have n1 := F.neg 4 1 (by decide)
  have n3 := F.neg 4 3 (by decide)
  have key : oblX2 x 4 * F.f 4 (x 3) = -F.f 4 (x 1) *
      (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) := by
    linear_combination oblX2 x 4 * e3 - oblX2 x 3 * e4
  by_contra hn
  have h1 : 0 ≤ -F.f 4 (x 1) *
      (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) :=
    mul_nonneg (by linarith) (not_lt.1 hn)
  have h2 : oblX2 x 4 * F.f 4 (x 3) < 0 := mul_neg_of_pos_of_neg hb n3
  linarith

/-- `f_0345(x2) K6 = f_0345(x6) K2` (facet `0345` through `x0, x3, x4`). -/
theorem f3_couple (F : S0xFac 9 s0x_S24 x) :
    F.f 3 (x 2) * (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) =
      F.f 3 (x 6) * (oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1)) := by
  have e3 := f_rep F 3 3
  have e4 := f_rep F 3 4
  rw [F.zero 3 0 (by decide)] at e3 e4
  rw [F.zero 3 3 (by decide)] at e3
  rw [F.zero 3 4 (by decide)] at e4
  linear_combination (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * e3 - (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * e4

/-- `K2 < 0`: facet `0345` at `x2` (via `K6 < 0`). -/
theorem k2_neg (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1) < 0 := by
  have k6 := k6_neg F
  have key := f3_couple F
  have n2 := F.neg 3 2 (by decide)
  have n6 := F.neg 3 6 (by decide)
  have h1 := mul_pos_of_neg_of_neg n2 k6
  by_contra hn
  have h2 := mul_nonpos_of_nonpos_of_nonneg n6.le (not_lt.1 hn)
  linarith

/-- **`D1`**: `p + q > a + b`, from `K2 < 0`, `c <= r`, `a + b >= 1`. -/
theorem shapeD1 (F : S0xFac 9 s0x_S24 x) (hcr : oblX6 x 4 ≤ oblX6 x 3) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) :
    0 < oblX0 x 3 + oblX2 x 3 - oblX0 x 4 - oblX2 x 4 := by
  have T := T24.M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have k2 := k2_neg F
  have h1 : 0 ≤ (oblX6 x 3 - oblX6 x 4) * (oblX0 x 4 + oblX2 x 4 - 1) :=
    mul_nonneg (by linarith) (by linarith)
  by_contra hn
  have h2 : oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - oblX0 x 4 - oblX2 x 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hn)
  nlinarith

/-- **`D2`**: `(1 - a)(q + r - 1) + p (b + c) > 0`, from `K2 < 0`, `q <= 1`, `r >= 1`. -/
theorem shapeD2 (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hr : 1 ≤ oblX6 x 3) :
    0 < (1 - oblX0 x 4) * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have k2 := k2_neg F
  have hpb : 0 < oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) := mul_pos hp (by linarith)
  rcases le_or_gt 1 (oblX0 x 4 + oblX6 x 4) with h | h
  · -- `D2 = -K2 + (1 - q)(a + c - 1) + b (p + r)`
    have e : (1 - oblX0 x 4) * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) =
        -(oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1)) +
          (1 - oblX2 x 3) * (oblX0 x 4 + oblX6 x 4 - 1) + oblX2 x 4 * (oblX0 x 3 + oblX6 x 3) := by ring
    have t1 : 0 ≤ (1 - oblX2 x 3) * (oblX0 x 4 + oblX6 x 4 - 1) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 < oblX2 x 4 * (oblX0 x 3 + oblX6 x 3) := mul_pos hb (by linarith)
    linarith
  · have t1 : 0 < (1 - oblX0 x 4) * (oblX2 x 3 + oblX6 x 3 - 1) := mul_pos (by linarith) (by linarith)
    linarith

/-- **`S6`**: `(q + r - 1)(a + c - 1) > p b`, from `K6 < 0` and `r >= 1`:
`q S6 = -(q + r - 1) K6 + b (r - 1)(p + q + r - 1)`. -/
theorem shapeS6 (F : S0xFac 9 s0x_S24 x) (hr : 1 ≤ oblX6 x 3) :
    0 < (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX0 x 3 * oblX2 x 4 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have k6 := k6_neg F
  have e : oblX2 x 3 * ((oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX0 x 3 * oblX2 x 4) =
      -(oblX2 x 3 + oblX6 x 3 - 1) *
          (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) +
        oblX2 x 4 * ((oblX6 x 3 - 1) * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1)) := by ring
  have t1 : 0 < -(oblX2 x 3 + oblX6 x 3 - 1) *
      (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) :=
    mul_pos_of_neg_of_neg (by linarith) k6
  have t2 : 0 ≤ oblX2 x 4 * ((oblX6 x 3 - 1) * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1)) :=
    mul_nonneg hb.le (mul_nonneg (by linarith) (by linarith))
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos hq0.le (not_lt.1 hn)
  linarith

/-- `S4` from `c <= 1` (and `r >= 1`, `a + b >= 0`). -/
theorem s4_of_c_le_one (F : S0xFac 9 s0x_S24 x) (hc1 : oblX6 x 4 ≤ 1) (hr : 1 ≤ oblX6 x 3) :
    0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 3 + oblX2 x 3) (by linarith : (0 : ℝ) ≤ 1 - oblX6 x 4)
  have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4 + oblX2 x 4) (by linarith : (0 : ℝ) ≤ oblX6 x 3 - 1)
  linarith

/-- **`E36Shape4` reduced to `S4`**: on the Cell-2 context (`c <= r`, `a + b >= 1`, `q <= 1`, `r >= 1`) only the `S4`
conjunct is not a convexity fact. -/
theorem e36Shape4_of_S4 (F : S0xFac 9 s0x_S24 x) (hcr : oblX6 x 4 ≤ oblX6 x 3)
    (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) (hq : oblX2 x 3 ≤ 1) (hr : 1 ≤ oblX6 x 3)
    (hS4 : 0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1)) :
    E36Shape4 x :=
  ⟨shapeD1 F hcr hab, shapeD2 F hq hr, hS4, (shapeS6 F hr).le⟩

/-- The Cell-2 tie slice against the hole with `E36Shape4` replaced by `S4` (`BoxL1a` supplies `a + b > 1`). -/
theorem cell2_tie_E36_false_S4 (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hB : BoxL1a x F) (hO : OB1 x)
    (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hS4 : 0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1)) : False :=
  cell2_tie_E36_false F hH hO hres hr hq hpq h025
    (e36Shape4_of_S4 F hcr (C2CrownA.ab_of_boxL1a F hB).le hq.le hr.le hS4)

/-- Same, with `c <= 1` in place of `S4`. -/
theorem cell2_tie_E36_false_c1 (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hB : BoxL1a x F) (hO : OB1 x)
    (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) (hc1 : oblX6 x 4 ≤ 1) : False :=
  cell2_tie_E36_false_S4 F hH hB hO hres hr hq hpq hcr h025 (s4_of_c_le_one F hc1 hr.le)

/-! ## `c >= 1`: a second `E36Row4` certificate (replaces `S4` where `S4 < 0`)

`P := (c - 1)(z6 - z2) + (z6 - z4)` at `x6 - x3` equals `<a e0 + (b + c - 1) e2, x3 - x6>`; it is a nonnegative
combination `l43 (z3 - z4) + l03 (z3 - z0) + mu (z0 - z2) + yA G00 - y12 G12` at `b' = e0 + w e2`, with `yA > 0`.
So `c >= 1`, `l43, l03 >= 0` force `z2 < z6 ∨ z4 < z6` (no case hypothesis `z0 <= z4` needed). -/

/-- `H2 > 0`: facet `346` at `x2` (`f(x2) K6 = -f(x0) H2`). -/
theorem h2_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) - oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) := by
  have k6 := k6_neg F
  have e3 := f_rep F 8 3
  have e4 := f_rep F 8 4
  rw [F.zero 8 6 (by decide)] at e3 e4
  rw [F.zero 8 3 (by decide)] at e3
  rw [F.zero 8 4 (by decide)] at e4
  have key : F.f 8 (x 2) * (oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) - oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1)) =
      -F.f 8 (x 0) * (oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) - oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1)) := by
    linear_combination (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * e3 - (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * e4
  have n0 := F.neg 8 0 (by decide)
  have n2 := F.neg 8 2 (by decide)
  have h1 := mul_pos_of_neg_of_neg n2 k6
  by_contra hn
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ -F.f 8 (x 0)) (not_lt.1 hn)
  linarith

/-- **Algebraic core** (Gram entries `A B C D E K` = `G00 G01 G11 G22 G02 G12`): five coordinate equations make
`(c-1) T3 + T4` a nonnegative combination of `z3 - z4`, `z3 - z0`, `G00`, `-G12` plus a multiple of the tie. -/
theorem c1_core (A B C D E K p q r w a b c l43 l03 mu yA y12 : ℝ)
    (e06 : l43 * (r - c) + l03 * r = a * (r - 1))
    (e22 : (l43 * (q - b) + l03 * q - mu) * w = (b + c - 1) * q)
    (e02 : (l43 * (p - a) + l03 * (p - 1) + mu) * w + (l43 * (q - b) + l03 * q - mu) = a * q + (b + c - 1) * p)
    (e00 : (l43 * (p - a) + l03 * (p - 1) + mu) + yA = a * p)
    (e26 : (l43 * (r - c) + l03 * r) * w - y12 = (b + c - 1) * (r - 1)) :
    (c - 1) * bf A B C D E K 0 (-1) 1 (-p) (-q) (1 - r) + bf A B C D E K (-a) (-b) (1 - c) (-p) (-q) (1 - r) =
      l43 * bf A B C D E K (p - a) (q - b) (r - c) 1 w 0 + l03 * bf A B C D E K (p - 1) q r 1 w 0 +
        mu * bf A B C D E K 1 (-1) 0 1 w 0 + yA * A - y12 * K := by
  simp only [bf]
  linear_combination (-A) * e00 - C * e22 - B * e02 - E * e06 - K * e26

/-- Signed form of `c1_core`: with `c >= 1`, `l43, l03 >= 0`, `yA > 0`, `y12 >= 0`, tie, `z0 <= z3`, `z4 <= z3`,
`G00 > 0`, `G12 <= 0`: `0 < (c-1) T3 + T4`, hence `T3 > 0 ∨ T4 > 0`. -/
theorem c1_core_or (A B C D E K p q r w a b c l43 l03 mu yA y12 : ℝ)
    (e06 : l43 * (r - c) + l03 * r = a * (r - 1))
    (e22 : (l43 * (q - b) + l03 * q - mu) * w = (b + c - 1) * q)
    (e02 : (l43 * (p - a) + l03 * (p - 1) + mu) * w + (l43 * (q - b) + l03 * q - mu) = a * q + (b + c - 1) * p)
    (e00 : (l43 * (p - a) + l03 * (p - 1) + mu) + yA = a * p)
    (e26 : (l43 * (r - c) + l03 * r) * w - y12 = (b + c - 1) * (r - 1))
    (hc : 1 ≤ c) (h43 : 0 ≤ l43) (h03 : 0 ≤ l03) (hyA : 0 < yA) (hy12 : 0 ≤ y12) (hA : 0 < A) (hK : K ≤ 0)
    (htie : bf A B C D E K 1 (-1) 0 1 w 0 = 0) (r43 : 0 ≤ bf A B C D E K (p - a) (q - b) (r - c) 1 w 0)
    (r03 : 0 ≤ bf A B C D E K (p - 1) q r 1 w 0) :
    0 < bf A B C D E K 0 (-1) 1 (-p) (-q) (1 - r) ∨ 0 < bf A B C D E K (-a) (-b) (1 - c) (-p) (-q) (1 - r) := by
  have key := c1_core A B C D E K p q r w a b c l43 l03 mu yA y12 e06 e22 e02 e00 e26
  rw [htie, mul_zero, add_zero] at key
  by_contra hn
  obtain ⟨h3, h4⟩ := not_or.1 hn
  have l1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ c - 1) (not_lt.1 h3)
  have t1 := mul_nonneg h43 r43
  have t2 := mul_nonneg h03 r03
  have t3 := mul_pos hyA hA
  have t4 := mul_nonpos_of_nonneg_of_nonpos hy12 hK
  linarith [not_lt.1 h4]

/-- The explicit multipliers (shape only): `W = q + r - 1`, `w = W / p`, `K2 = r (a + b - 1) - c (p + q - 1)`. -/
noncomputable def mM2 (q w b c : ℝ) : ℝ := (b + c - 1) * q / w
noncomputable def mM0 (p q w a b c : ℝ) : ℝ := (a * q + (b + c - 1) * p - mM2 q w b c) / w
noncomputable def mK2 (p q r a b c : ℝ) : ℝ := r * (a + b - 1) - c * (p + q - 1)
noncomputable def mL43 (p q r w a b c : ℝ) : ℝ :=
  (a * (r - 1) * (p + q - 1) - r * (mM0 p q w a b c + mM2 q w b c)) / mK2 p q r a b c
noncomputable def mL03 (p q r w a b c : ℝ) : ℝ :=
  ((r - c) * (mM0 p q w a b c + mM2 q w b c) - a * (r - 1) * (p + q - a - b)) / mK2 p q r a b c
noncomputable def mMu (p q r w a b c : ℝ) : ℝ :=
  mM0 p q w a b c - mL43 p q r w a b c * (p - a) - mL03 p q r w a b c * (p - 1)

theorem m_e06 (p q r w a b c : ℝ) (hK : mK2 p q r a b c ≠ 0) :
    mL43 p q r w a b c * (r - c) + mL03 p q r w a b c * r = a * (r - 1) := by
  unfold mL43 mL03
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hK]
  unfold mK2; ring

theorem m_m2 (p q r w a b c : ℝ) (hK : mK2 p q r a b c ≠ 0) :
    mL43 p q r w a b c * (q - b) + mL03 p q r w a b c * q - mMu p q r w a b c = mM2 q w b c := by
  have h : mL43 p q r w a b c * (p + q - a - b) + mL03 p q r w a b c * (p + q - 1) = mM0 p q w a b c + mM2 q w b c := by
    unfold mL43 mL03
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hK]
    unfold mK2; ring
  unfold mMu
  linear_combination h

/-- `l43 >= 0` from the polynomial form `L43 = r p M - a (r-1)(p+q-1) W^2 >= 0`, `M = a q W + (b+c-1)(p W + q W - p q)`. -/
theorem m_l43_nonneg (p q r w a b c : ℝ) (hp : 0 < p) (hw : w * p = q + r - 1) (hW : 0 < q + r - 1)
    (hK : mK2 p q r a b c < 0)
    (hL : 0 ≤ r * p * (a * q * (q + r - 1) + (b + c - 1) * (p * (q + r - 1) + q * (q + r - 1) - p * q)) -
      a * (r - 1) * (p + q - 1) * (q + r - 1) ^ 2) : 0 ≤ mL43 p q r w a b c := by
  have hw' : w = (q + r - 1) / p := by field_simp; linarith
  have e : mL43 p q r w a b c = (r * p * (a * q * (q + r - 1) + (b + c - 1) * (p * (q + r - 1) + q * (q + r - 1) - p * q)) -
      a * (r - 1) * (p + q - 1) * (q + r - 1) ^ 2) / ((q + r - 1) ^ 2 * (-mK2 p q r a b c)) := by
    unfold mL43 mM0 mM2
    rw [hw']
    have : mK2 p q r a b c ≠ 0 := hK.ne
    field_simp
    ring
  rw [e]
  exact div_nonneg hL (mul_nonneg (sq_nonneg _) (by linarith))

theorem m_l03_nonneg (p q r w a b c : ℝ) (hp : 0 < p) (hw : w * p = q + r - 1) (hW : 0 < q + r - 1)
    (hK : mK2 p q r a b c < 0)
    (hL : 0 ≤ a * (r - 1) * (p + q - a - b) * (q + r - 1) ^ 2 -
      (r - c) * p * (a * q * (q + r - 1) + (b + c - 1) * (p * (q + r - 1) + q * (q + r - 1) - p * q))) :
    0 ≤ mL03 p q r w a b c := by
  have hw' : w = (q + r - 1) / p := by field_simp; linarith
  have e : mL03 p q r w a b c = (a * (r - 1) * (p + q - a - b) * (q + r - 1) ^ 2 -
      (r - c) * p * (a * q * (q + r - 1) + (b + c - 1) * (p * (q + r - 1) + q * (q + r - 1) - p * q))) /
        ((q + r - 1) ^ 2 * (-mK2 p q r a b c)) := by
    unfold mL03 mM0 mM2
    rw [hw']
    have : mK2 p q r a b c ≠ 0 := hK.ne
    field_simp
    ring
  rw [e]
  exact div_nonneg hL (mul_nonneg (sq_nonneg _) (by linarith))

/-- `yA = a p - M0 = p (r-1) H2 / W^2 > 0`. -/
theorem m_yA_pos (p q r w a b c : ℝ) (hp : 0 < p) (hw : w * p = q + r - 1) (hW : 0 < q + r - 1) (hr : 1 < r)
    (hH2 : 0 < a * (q + r - 1) - p * (b + c - 1)) : 0 < a * p - mM0 p q w a b c := by
  have hw' : w = (q + r - 1) / p := by field_simp; linarith
  have e : a * p - mM0 p q w a b c = p * (r - 1) * (a * (q + r - 1) - p * (b + c - 1)) / (q + r - 1) ^ 2 := by
    unfold mM0 mM2
    rw [hw']
    field_simp
    ring
  rw [e]
  exact div_pos (mul_pos (mul_pos hp (by linarith)) hH2) (by positivity)

/-- `y12 = m6 w - (b+c-1)(r-1) = (r-1)(a w - b - c + 1) = (r-1) H2 / p >= 0`. -/
theorem m_y12_nonneg (p q r w a b c : ℝ) (hp : 0 < p) (hw : w * p = q + r - 1) (hr : 1 < r)
    (hH2 : 0 < a * (q + r - 1) - p * (b + c - 1)) : 0 ≤ a * (r - 1) * w - (b + c - 1) * (r - 1) := by
  have e : p * (a * (r - 1) * w - (b + c - 1) * (r - 1)) = (r - 1) * (a * (q + r - 1) - p * (b + c - 1)) := by
    linear_combination a * (r - 1) * hw
  have h : 0 < p * (a * (r - 1) * w - (b + c - 1) * (r - 1)) := by rw [e]; exact mul_pos (by linarith) hH2
  exact (pos_of_mul_pos_right h hp.le).le

/-- **`E36Row4`-type conclusion for `c >= 1`** (no `S4`, no case hypothesis): tie, `z0 <= z3`, `z4 <= z3` at `b'`,
`OB1` (only `G12 <= 0`), `r > 1`, `c >= 1`, and the two polynomial shape conditions `L43 >= 0`, `L03 >= 0`. -/
theorem e36_T34_c1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) (h43 : ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫)
    (hr : 1 < oblX6 x 3) (hc1 : 1 ≤ oblX6 x 4)
    (hL43 : 0 ≤ oblX6 x 3 * oblX0 x 3 * (oblX0 x 4 * oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) +
        (oblX2 x 4 + oblX6 x 4 - 1) * (oblX0 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) -
          oblX0 x 3 * oblX2 x 3)) -
      oblX0 x 4 * (oblX6 x 3 - 1) * (oblX0 x 3 + oblX2 x 3 - 1) * (oblX2 x 3 + oblX6 x 3 - 1) ^ 2)
    (hL03 : 0 ≤ oblX0 x 4 * (oblX6 x 3 - 1) * (oblX0 x 3 + oblX2 x 3 - oblX0 x 4 - oblX2 x 4) *
        (oblX2 x 3 + oblX6 x 3 - 1) ^ 2 -
      (oblX6 x 3 - oblX6 x 4) * oblX0 x 3 * (oblX0 x 4 * oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) +
        (oblX2 x 4 + oblX6 x 4 - 1) * (oblX0 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) -
          oblX0 x 3 * oblX2 x 3))) :
    ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∨ ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have h3 := Minimality.Cell2LC.hrep x F 3
  have h4 := Minimality.Cell2LC.hrep x F 4
  set e0 := x 0 - x 1; set e2 := x 2 - x 1; set e6 := x 6 - x 1
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set w := omega3 x
  have hw : w * p = q + r - 1 := omega3_mul_X0 F
  have hW : 0 < q + r - 1 := by linarith
  have hK2 : mK2 p q r a b c < 0 := k2_neg F
  have hH2 : 0 < a * (q + r - 1) - p * (b + c - 1) := h2_pos F
  have hKne : mK2 p q r a b c ≠ 0 := hK2.ne
  have e06 := m_e06 p q r w a b c hKne
  have em2 := m_m2 p q r w a b c hKne
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hw; linarith
  have e22 : (mL43 p q r w a b c * (q - b) + mL03 p q r w a b c * q - mMu p q r w a b c) * w = (b + c - 1) * q := by
    rw [em2]; unfold mM2; field_simp
  have e02 : (mL43 p q r w a b c * (p - a) + mL03 p q r w a b c * (p - 1) + mMu p q r w a b c) * w +
      (mL43 p q r w a b c * (q - b) + mL03 p q r w a b c * q - mMu p q r w a b c) = a * q + (b + c - 1) * p := by
    rw [em2]
    have : mL43 p q r w a b c * (p - a) + mL03 p q r w a b c * (p - 1) + mMu p q r w a b c = mM0 p q w a b c := by
      unfold mMu; ring
    rw [this]; unfold mM0; field_simp; ring
  have e00 : (mL43 p q r w a b c * (p - a) + mL03 p q r w a b c * (p - 1) + mMu p q r w a b c) +
      (a * p - mM0 p q w a b c) = a * p := by unfold mMu; ring
  have e26 : (mL43 p q r w a b c * (r - c) + mL03 p q r w a b c * r) * w - (a * (r - 1) * w - (b + c - 1) * (r - 1)) =
      (b + c - 1) * (r - 1) := by rw [e06]; ring
  have ev : bE9 x = (1 : ℝ) • e0 + w • e2 + (0 : ℝ) • e6 := rfl
  have eb : x 6 - x 3 = (-p) • e0 + (-q) • e2 + (1 - r) • e6 := by
    rw [show x 6 - x 3 = e6 - (x 3 - x 1) by simp only [e6]; abel, h3]; module
  have key := c1_core_or ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e6, e6⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ p q r w a b c
    (mL43 p q r w a b c) (mL03 p q r w a b c) (mMu p q r w a b c) (a * p - mM0 p q w a b c)
    (a * (r - 1) * w - (b + c - 1) * (r - 1)) e06 e22 e02 e00 e26 hc1
    (m_l43_nonneg p q r w a b c hp hw hW hK2 hL43) (m_l03_nonneg p q r w a b c hp hw hW hK2 hL03)
    (m_yA_pos p q r w a b c hp hw hW hr hH2) (m_y12_nonneg p q r w a b c hp hw hr hH2) (g00_pos F) hO.2.2 ?_ ?_ ?_
  · rcases key with k | k
    · left
      have e : x 6 - x 2 = (0 : ℝ) • e0 + (-1 : ℝ) • e2 + (1 : ℝ) • e6 := by simp only [e2, e6]; module
      rw [← ip3e, ← e, ← eb, inner_sub_left] at k; linarith
    · right
      have e : x 6 - x 4 = (-a) • e0 + (-b) • e2 + (1 - c) • e6 := by
        rw [show x 6 - x 4 = e6 - (x 4 - x 1) by simp only [e6]; abel, h4]; module
      rw [← ip3e, ← e, ← eb, inner_sub_left] at k; linarith
  · have e : x 0 - x 2 = (1 : ℝ) • e0 + (-1 : ℝ) • e2 + (0 : ℝ) • e6 := by simp only [e0, e2]; module
    rw [← ip3e, ← e, ← ev, inner_sub_left, htie, sub_self]
  · have e : x 3 - x 4 = (p - a) • e0 + (q - b) • e2 + (r - c) • e6 := by
      rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, h3, h4]; module
    rw [← ip3e, ← e, ← ev, inner_sub_left]; linarith
  · have e : x 3 - x 0 = (p - 1) • e0 + q • e2 + r • e6 := by
      rw [show x 3 - x 0 = (x 3 - x 1) - e0 by simp only [e0]; abel, h3]; module
    rw [← ip3e, ← e, ← ev, inner_sub_left]; linarith

/-- `L43 >= 0` (polynomial shape condition of the `c >= 1` certificate). -/
def E36L43 (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ oblX6 x 3 * oblX0 x 3 * (oblX0 x 4 * oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) +
        (oblX2 x 4 + oblX6 x 4 - 1) * (oblX0 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) -
          oblX0 x 3 * oblX2 x 3)) -
      oblX0 x 4 * (oblX6 x 3 - 1) * (oblX0 x 3 + oblX2 x 3 - 1) * (oblX2 x 3 + oblX6 x 3 - 1) ^ 2

/-- `L03 >= 0` (polynomial shape condition of the `c >= 1` certificate). -/
def E36L03 (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ oblX0 x 4 * (oblX6 x 3 - 1) * (oblX0 x 3 + oblX2 x 3 - oblX0 x 4 - oblX2 x 4) *
        (oblX2 x 3 + oblX6 x 3 - 1) ^ 2 -
      (oblX6 x 3 - oblX6 x 4) * oblX0 x 3 * (oblX0 x 4 * oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) +
        (oblX2 x 4 + oblX6 x 4 - 1) * (oblX0 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX2 x 3 * (oblX2 x 3 + oblX6 x 3 - 1) -
          oblX0 x 3 * oblX2 x 3))

/-- `S4 < 0` forces `c > 1` (with `r >= 1`). -/
theorem c_gt_one_of_S4_neg (F : S0xFac 9 s0x_S24 x) (hr : 1 ≤ oblX6 x 3)
    (h : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) < 0) :
    1 < oblX6 x 4 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4 + oblX2 x 4) (by linarith : (0 : ℝ) ≤ oblX6 x 3 - 1)
  by_contra hn
  have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 3 + oblX2 x 3) (by linarith : (0 : ℝ) ≤ 1 - oblX6 x 4)
  linarith

/-- **The edge-36 view, `E36Shape4` replaced**: the only shape hypothesis left is
`S4 >= 0 ∨ (L43 >= 0 ∧ L03 >= 0)` (beyond `c <= r`, `a + b >= 1` and `025` DOWN). -/
theorem e36_lexAny_L (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫)
    (h43 : ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫) (h61 : ⟪x 6, bE9 x⟫ ≤ ⟪x 1, bE9 x⟫)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hS : 0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) ∨
      (E36L43 x ∧ E36L03 x)) : Gen.LexAny F := by
  have h20 := z0_lt_z2_b36 F hO hr hq hpq htie h03
  rcases lt_or_ge ⟪x 4, x 6 - x 3⟫ ⟪x 0, x 6 - x 3⟫ with h40 | h04
  · exact e36_Q2 F hr h025 h20 h40
  · apply e36_Q1 F hr h025 h20
    by_cases hS4 : 0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1)
    · exact e36Row4_of_shape F (e36Shape_of F (e36Shape4_of_S4 F hcr hab hq.le hr.le hS4)) htie h43 h61 h04
    · have hL := hS.resolve_left hS4
      exact e36_T34_c1 F hO htie h03 h43.le hr (c_gt_one_of_S4_neg F hr.le (lt_of_not_ge hS4)).le hL.1 hL.2

/-- Against the hole (Cell-2 tie slice): `Cell2TieRes` + context + `025` DOWN + `(S4 >= 0 ∨ L43, L03 >= 0)`
is impossible. -/
theorem cell2_tie_E36_false_L (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hB : BoxL1a x F) (hO : OB1 x)
    (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (hS : 0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) ∨
      (E36L43 x ∧ E36L03 x)) : False :=
  hH.1.2.2.2.1 (e36_lexAny_L F hO hres.1 hres.2.2.2.2.1 hres.2.2.2.2.2 hres.2.1.le hr hq hpq hcr
    (C2CrownA.ab_of_boxL1a F hB).le h025 hS)

/-! ## `S4 < 0` gives `L43, L03 >= 0`: `E36Shape4` is not needed at all

With `s = p + q`, `ρ = r - 1`, `W = q + r - 1`, `sW - pq = q^2 + ρ s`:
* `s L43 = r p (q^2 + ρ s)(-S4) + b r p (q^2 + ρ s)(s + ρ) + a Φ`,
  `Φ = p (s q^2 + s q ρ + ρ q^2 + ρ^2 s (1 - q) + ρ^2 q^2) + ρ (1 - q) s (q + ρ)^2`;
* `s L03 = ρ D1 (q^2 + ρ s) H2 + p M (-S4)`, `M = a q W + (b + c - 1)(q^2 + ρ s)`. -/

/-- `L43 >= 0` from `S4 <= 0`, `q <= 1`, `r >= 1`. -/
theorem l43_of_S4 (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hr : 1 ≤ oblX6 x 3)
    (hS4 : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) ≤ 0) :
    E36L43 x := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  unfold E36L43
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  have key : (p + q) * (r * p * (a * q * (q + r - 1) + (b + c - 1) * (p * (q + r - 1) + q * (q + r - 1) - p * q)) -
      a * (r - 1) * (p + q - 1) * (q + r - 1) ^ 2) =
      r * p * (q ^ 2 + (r - 1) * (p + q)) * (-((p + q) * (1 - c) + (a + b) * (r - 1))) +
      b * r * p * (q ^ 2 + (r - 1) * (p + q)) * (p + q + (r - 1)) +
      a * (p * ((p + q) * q ^ 2 + (p + q) * q * (r - 1) + (r - 1) * q ^ 2 + (r - 1) ^ 2 * (p + q) * (1 - q) +
        (r - 1) ^ 2 * q ^ 2) + (r - 1) * (1 - q) * (p + q) * (q + (r - 1)) ^ 2) := by ring
  have hs : 0 < p + q := by linarith
  have hQ : 0 ≤ q ^ 2 + (r - 1) * (p + q) := by positivity
  have t1 : 0 ≤ r * p * (q ^ 2 + (r - 1) * (p + q)) * (-((p + q) * (1 - c) + (a + b) * (r - 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hp.le) hQ) (by linarith)
  have t2 : 0 ≤ b * r * p * (q ^ 2 + (r - 1) * (p + q)) * (p + q + (r - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb.le (by linarith)) hp.le) hQ) (by linarith)
  have hρ : 0 ≤ r - 1 := by linarith
  have hu : 0 ≤ 1 - q := by linarith
  have t3 : 0 ≤ a * (p * ((p + q) * q ^ 2 + (p + q) * q * (r - 1) + (r - 1) * q ^ 2 + (r - 1) ^ 2 * (p + q) * (1 - q) +
        (r - 1) ^ 2 * q ^ 2) + (r - 1) * (1 - q) * (p + q) * (q + (r - 1)) ^ 2) := by positivity
  by_contra hn
  have := mul_neg_of_pos_of_neg hs (lt_of_not_ge hn)
  linarith

/-- `L03 >= 0` from `S4 <= 0`, `c <= r`, `a + b >= 1`, `r >= 1`. -/
theorem l03_of_S4 (F : S0xFac 9 s0x_S24 x) (hcr : oblX6 x 4 ≤ oblX6 x 3) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (hr : 1 ≤ oblX6 x 3)
    (hS4 : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) ≤ 0) :
    E36L03 x := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hD1 := shapeD1 F hcr hab
  have hH2 := h2_pos F
  unfold E36L03
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  have hc1 : 1 ≤ c := by
    by_contra hn
    have t1 := mul_pos (by linarith : (0 : ℝ) < p + q) (by linarith : (0 : ℝ) < 1 - c)
    have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ a + b) (by linarith : (0 : ℝ) ≤ r - 1)
    linarith
  have key : (p + q) * (a * (r - 1) * (p + q - a - b) * (q + r - 1) ^ 2 -
      (r - c) * p * (a * q * (q + r - 1) + (b + c - 1) * (p * (q + r - 1) + q * (q + r - 1) - p * q))) =
      (r - 1) * (p + q - a - b) * (q ^ 2 + (r - 1) * (p + q)) * (a * (q + r - 1) - p * (b + c - 1)) +
      p * (a * q * (q + r - 1) + (b + c - 1) * (q ^ 2 + (r - 1) * (p + q))) *
        (-((p + q) * (1 - c) + (a + b) * (r - 1))) := by ring
  have hs : 0 < p + q := by linarith
  have hQ : 0 ≤ q ^ 2 + (r - 1) * (p + q) := by positivity
  have t1 : 0 ≤ (r - 1) * (p + q - a - b) * (q ^ 2 + (r - 1) * (p + q)) * (a * (q + r - 1) - p * (b + c - 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hD1.le) hQ) hH2.le
  have hM : 0 ≤ a * q * (q + r - 1) + (b + c - 1) * (q ^ 2 + (r - 1) * (p + q)) :=
    add_nonneg (mul_nonneg (mul_nonneg ha.le hq0.le) (by linarith)) (mul_nonneg (by linarith) hQ)
  have t2 : 0 ≤ p * (a * q * (q + r - 1) + (b + c - 1) * (q ^ 2 + (r - 1) * (p + q))) *
      (-((p + q) * (1 - c) + (a + b) * (r - 1))) := mul_nonneg (mul_nonneg hp.le hM) (by linarith)
  by_contra hn
  have := mul_neg_of_pos_of_neg hs (lt_of_not_ge hn)
  linarith

/-- **The edge-36 view on the Cell-2 tie slice with NO extra shape hypothesis** (`E36Shape4` discharged):
context `c <= r`, `a + b >= 1` (BoxL1a), `025` DOWN. -/
theorem e36_lexAny_free (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫)
    (h43 : ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫) (h61 : ⟪x 6, bE9 x⟫ ≤ ⟪x 1, bE9 x⟫)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) :
    Gen.LexAny F := by
  refine e36_lexAny_L F hO htie h03 h43 h61 hr hq hpq hcr hab h025 ?_
  by_cases hS4 : 0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1)
  · exact Or.inl hS4
  · have h := (lt_of_not_ge hS4).le
    exact Or.inr ⟨l43_of_S4 F hq.le hr.le h, l03_of_S4 F hcr hab hr.le h⟩

/-- **Against the hole**: on the Cell-2 tie slice (`Cell2TieRes`, `BoxL1a`, `OB1`, `r > 1`, `q < 1`, `p + q > 1`,
`c <= r`), `025` DOWN at `x6 - x3` is impossible. -/
theorem cell2_tie_E36_false_free (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hB : BoxL1a x F) (hO : OB1 x)
    (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) : False :=
  hH.1.2.2.2.1 (e36_lexAny_free F hO hres.1 hres.2.2.2.2.1 hres.2.2.2.2.2 hres.2.1.le hr hq hpq hcr
    (C2CrownA.ab_of_boxL1a F hB).le h025)

/-- Residual form: on the hole, the Cell-2 tie slice leaves only `025` not DOWN at `x6 - x3`. -/
theorem cell2_tie_E36_res_free (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hB : BoxL1a x F) (hO : OB1 x)
    (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) : E36Up025 x F := by
  by_contra h
  exact cell2_tie_E36_false_free F hH hB hO hres hr hq hpq hcr (lt_of_not_ge h)

end Minimality.E36S
