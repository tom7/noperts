module
public import Minimality.U36
public import Minimality.U36c

@[expose] public section

/-!
# a607t: the sixth closer `L236` for `Hsplit9` (Carbon A607)

View `V236 = footVec (x 2) (x 6) (x 3) = (x2 - x3) - λ (x2 - x6)` (chord `2 - 6`, apex `3`), 4-rim `2 - 6 - 0 - 5`
(`S0xPathUD s0x_S24 r2605 {1, 2, 5} {3, 4, 6}`: only six facet signs).
* `n1_V236 .. n6_V236`: the facet signs as 1D conditions on `λ` (`126` up unconditionally; `235` down iff `0 < λ`).
* `L236Rows`, `l236_close`: the letter from the 1D conditions.
* `one_sub_q_lt_lam`: `1 - q < λ` on the R16 tie slice from `HoleRows.4`, `OB1`, `σ`-free (A607 (ii)).
* `Hsplit10 := Hsplit9 ∨ L236Rows`, `sig6neg_rupert10`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split Minimality.LCCell Minimality.Cell2LC

namespace Minimality.U36f

variable {x : Fin 7 → ℝ³}

def r2605 : ZMod 4 → Fin 7 := ![2, 6, 0, 5]

theorem r2605_inj : Function.Injective r2605 := by decide

theorem r2605_path : S0xPathUD s0x_S24 r2605 {1, 2, 5} {3, 4, 6} := by
  unfold S0xPathUD; decide

theorem inner_V236 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, footVec (x 2) (x 6) (x 3)⟫ =
      (F.f t (x 2) - F.f t (x 3)) - footLam (x 2) (x 6) (x 3) * (F.f t (x 2) - F.f t (x 6)) := by
  rw [footVec_eq, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-! ### pure cores -/

theorem core1 {f1 f0 f2 f3 f6 p q r lam : ℝ} (h1 : f2 < 0) (h6 : f6 = 0) (h0 : f0 = 0) (h1' : f1 = 0)
    (e3 : f3 = f1 + p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1)) (h : 1 - q < lam) :
    0 < (f2 - f3) - lam * (f2 - f6) := by
  subst h6 h0 h1'
  have := mul_pos_of_neg_of_neg h1 (sub_neg.2 h : (1 - q) - lam < 0)
  rw [e3]; nlinarith [this]

theorem core2 {f0 f1 f2 f3 f5 f6 p q r d e f lam : ℝ} (hf : 0 < f) (h1 : f1 < 0) (h0 : f0 = 0) (h2 : f2 = 0)
    (h5 : f5 = 0)
    (e3 : f3 = f1 + p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e5 : f5 = f1 + d * (f0 - f1) + e * (f2 - f1) + f * (f6 - f1))
    (h : lam * (d + e + f - 1) < r * (d + e - 1) - f * (p + q - 1)) :
    0 < (f2 - f3) - lam * (f2 - f6) := by
  subst h0 h2 h5
  have key : f * ((0 - f3) - lam * (0 - f6)) =
      f1 * (lam * (d + e + f - 1) - (r * (d + e - 1) - f * (p + q - 1))) := by
    rw [e3]; linear_combination (r - lam) * e5
  have : 0 < f * ((0 - f3) - lam * (0 - f6)) := by
    rw [key]; exact mul_pos_of_neg_of_neg h1 (by linarith)
  by_contra hc
  push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hf.le hc]

theorem core4 {f0 f1 f2 f3 f4 f6 a b c p q r lam : ℝ} (hb : 0 < b) (h1 : f1 < 0) (h0 : f0 = 0) (h6 : f6 = 0)
    (h4 : f4 = 0)
    (e3 : f3 = f1 + p * (f0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : f4 = f1 + a * (f0 - f1) + b * (f2 - f1) + c * (f6 - f1))
    (h : lam * (a + b + c - 1) < b * (p + r) + (a + c - 1) * (1 - q)) :
    (f2 - f3) - lam * (f2 - f6) < 0 := by
  subst h0 h6 h4
  have key : b * ((f2 - f3) - lam * (f2 - 0)) =
      f1 * (b * (p + r) + (a + c - 1) * (1 - q) - lam * (a + b + c - 1)) := by
    rw [e3]; linear_combination (lam + q - 1) * e4
  have : b * ((f2 - f3) - lam * (f2 - 0)) < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos h1 (by linarith)
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hb.le hc]

/-! ### facet signs -/

theorem n1_V236 (F : S0xFac 9 s0x_S24 x) (h : 1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3)) :
    0 < ⟪F.N 1, footVec (x 2) (x 6) (x 3)⟫ := by
  rw [inner_V236]
  exact core1 (F.neg 1 2 (by decide)) (F.zero 1 6 (by decide)) (F.zero 1 0 (by decide))
    (F.zero 1 1 (by decide)) (lcFval F 1 3) h

theorem n3_V236 (F : S0xFac 9 s0x_S24 x) (h0 : 0 < footLam (x 2) (x 6) (x 3))
    (h1 : footLam (x 2) (x 6) (x 3) < 1) : ⟪F.N 3, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  rw [inner_V236, F.zero 3 3 (by decide)]
  have a := F.neg 3 2 (by decide)
  have b := F.neg 3 6 (by decide)
  nlinarith [mul_pos h0 (neg_pos.2 b), mul_pos (sub_pos.2 h1) (neg_pos.2 a)]

theorem n5_V236 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, footVec (x 2) (x 6) (x 3)⟫ := by
  rw [inner_V236, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  have := F.neg 5 3 (by decide)
  linarith

theorem n6_V236 (F : S0xFac 9 s0x_S24 x) (h0 : 0 < footLam (x 2) (x 6) (x 3)) :
    ⟪F.N 6, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  rw [inner_V236, F.zero 6 2 (by decide), F.zero 6 3 (by decide)]
  have := F.neg 6 6 (by decide)
  nlinarith [mul_pos h0 (neg_pos.2 this)]

/-! ### the letter -/

/-! ### `1 - q < λ` on the tie slice (A607 (ii)) -/

theorem holeRow4_frame (hR : LC126Red.HoleRows x) :
    0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ + (omega3 x - 1) * -⟪x 0 - x 1, x 6 - x 1⟫ := by
  have h4 := hR.2.2.1
  simp only [TailK2Close.Gm, CoverOB1.frameGram, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h4
  linear_combination h4

theorem num_core (u2 u6 w : ℝ³) : ⟪u2 - w, u2 - u6⟫ = ⟪u2, u2⟫ - ⟪u2, u6⟫ - (⟪w, u2⟫ - ⟪w, u6⟫) := by
  simp only [inner_sub_left, inner_sub_right]; ring

theorem den_core (u2 u6 : ℝ³) : ⟪u2 - u6, u2 - u6⟫ = ⟪u2, u2⟫ - 2 * ⟪u2, u6⟫ + ⟪u6, u6⟫ := by
  have := real_inner_comm u2 u6
  simp only [inner_sub_left, inner_sub_right]; linarith

/-- `⟪x2 - x3, x2 - x6⟫` in the frame (no tie). -/
theorem num_expand (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 3, x 2 - x 6⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ -
      (oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ - oblX0 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ +
        oblX2 x 3 * ⟪x 2 - x 1, x 2 - x 1⟫ - oblX2 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ +
        oblX6 x 3 * ⟪x 6 - x 1, x 2 - x 1⟫ - oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫) := by
  have hx23 : x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) := by abel
  have hx26 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [hx23, hx26, num_core, T24.M4.inner_rep F 3 (x 2 - x 1), T24.M4.inner_rep F 3 (x 6 - x 1)]
  ring

theorem den_expand :
    ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 6 - x 1, x 6 - x 1⟫ := by
  have hx26 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [hx26, den_core]

/-! ### the seventh split -/

end Minimality.U36f
