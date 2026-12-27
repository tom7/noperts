module

public import MathlibSubset
public import Minimality.BoxV012
public import Minimality.TailK2Close
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1

/-!
# Type 24: the hole rows

`HoleRows`: four linear inequalities between the Gram entries of the frame at `1`.  They hold on `CoreRestDomain` with `q, r ≤ 1`
(`Wire60.holeRows_of_qr`).
-/

@[expose] public section

namespace Minimality.LC126Red

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView126

/-! ### 3. `mu126 ≤ ω3` and `h126 x 3 ≥ 1` -/

/-- The hole rows `0, 1, 4, 5` (`Rows9pa.1`, `Rows9pa.2.1`, `Rows9a.1`, `Rows9a.2.1` of
`Cell1Wire`), in `Gm` / `Yf` form (`h_kl = -Gm x k l`). -/
def HoleRows (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ -Gm x 0 0 + omega3 x * Gm x 1 1 + (omega3 x - 1) * (-Gm x 0 1) ∧
  0 ≤ (Yf x 4 0 - 1) * Gm x 0 0 + Yf x 4 1 * omega3 x * Gm x 1 1 +
      ((1 - Yf x 4 0) * omega3 x - Yf x 4 1) * (-Gm x 0 1) - Yf x 4 2 * (-Gm x 0 2) -
      Yf x 4 2 * omega3 x * (-Gm x 1 2) ∧
  0 ≤ -Gm x 0 0 + omega3 x * Gm x 2 2 + (omega3 x - 1) * (-Gm x 0 2) ∧
  0 ≤ (Yf x 5 0 - 1) * Gm x 0 0 + Yf x 5 2 * omega3 x * Gm x 2 2 - Yf x 5 1 * (-Gm x 0 1) -
      ((Yf x 5 0 - 1) * omega3 x + Yf x 5 2) * (-Gm x 0 2) - Yf x 5 1 * omega3 x * (-Gm x 1 2)

/-- `Gm` quadratic form is positive definite. -/
theorem gm_quad {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ)
    (hw : ¬ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0)) :
    0 < w0 * w0 * Gm x 0 0 + w1 * w1 * Gm x 1 1 + w2 * w2 * Gm x 2 2 +
      2 * w0 * w1 * Gm x 0 1 + 2 * w0 * w2 * Gm x 0 2 + 2 * w1 * w2 * Gm x 1 2 := by
  have hE := frameE_det_ne_of_fac F
  have hne : (![w0, w1, w2] : Fin 3 → ℝ) ≠ 0 := by
    intro h0; apply hw
    exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1, by simpa using congrFun h0 2⟩
  have := frameGram_quad x 1 0 2 6 hE _ hne
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
  rw [frameGram_symm x 1 0 2 6 1 0, frameGram_symm x 1 0 2 6 2 0,
    frameGram_symm x 1 0 2 6 2 1] at this
  simp only [Gm, Matrix.of_apply]
  linarith

end Minimality.LC126Red
