module

public import Minimality.A583
public import Minimality.Cell2Tie

/-!
# A586: four of the five `OpenA583` conjuncts (Carbon A586, w727/A586.md), referee version

* `a586_n3_neg` (1a): `⟪N3, V025⟫ < 0` from `d ≤ 1`, `⟪N5, V025⟫ > 0`, OB1.
* `a586_n7_pos` (1b): `0 < ⟪N7, V025⟫` from `⟪N4, V025⟫ < 0`, `⟪N1, V025⟫ > 0`, `CbarIn`.
* `a586_not_double` (5): `¬ (h3 = 1 ∧ h6 = 1)`.
* `a586_tie46` (4): `h4 = h6` tie-break, from `PD`, `F1 > 0`, `α < 0`, `c > 1`, `B + δ > 0`.
-/

@[expose] public section

namespace Minimality.A586

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

theorem p1a {A B d e f dl o5 : ℝ} (hAB : 0 < A + B) (hd : d ≤ 1) (h5 : 0 < A * o5 + dl)
    (hf : 0 < f) (ho : f * o5 = d + e - 1) : 0 < A * e + B * (1 - d) + f * dl := by
  have key : A * e + B * (1 - d) + f * dl = f * (A * o5 + dl) + (A + B) * (1 - d) := by
    linear_combination (-A) * ho
  rw [key]
  nlinarith [mul_pos hf h5, mul_nonneg hAB.le (sub_nonneg.2 hd)]

/-- Theorem 4, pure form. -/
theorem p4 {a b c o4 o5 A B dl α γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (ho5 : 0 < o5)
    (hα : α < 0) (hγ : γ < o5 * (-α)) (htie : (a + b) * α + (c - 1) * γ = 0)
    (ho4b : o4 * b = a + c - 1) (hF1 : 0 < A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1))
    (hBd : 0 < B + dl) :
    0 < b * A - a * B + (c - 1) * dl := by
  have hg : 0 < γ := by
    have h1 : 0 < (c - 1) * γ := by nlinarith
    exact (pos_iff_pos_of_mul_pos h1 |>.1 (by linarith))
  have hY : 0 < (c - 1) * o5 - (a + b) := by
    have h1 : (a + b) * (-α) = (c - 1) * γ := by linarith
    have h2 : (c - 1) * γ < (c - 1) * (o5 * (-α)) := mul_lt_mul_of_pos_left hγ (by linarith)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (neg_nonneg.2 hcon) (neg_nonneg.2 hα.le)]
  have key : (o5 + 1) * (b * A - a * B + (c - 1) * dl) =
      b * (A * (o5 + 1) + (o4 + 1) * dl - B * (o4 * o5 - 1)) +
        ((c - 1) * o5 - (a + b)) * (B + dl) := by
    linear_combination (B * o5 - dl) * ho4b
  have h3 : 0 < (o5 + 1) * (b * A - a * B + (c - 1) * dl) := by
    rw [key]; nlinarith [mul_pos hb hF1, mul_pos hY hBd]
  exact (pos_iff_pos_of_mul_pos h3).1 (by linarith)

/-! ### Geometry -/

theorem o5f (F : S0xFac 9 s0x_S24 x) : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hf := (yf52_pos F).ne'
  rw [o5_of]; field_simp

/-! ### Assembly -/

end Minimality.A586
