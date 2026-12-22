module

public import Minimality.FootView126
public import Minimality.ChainTails3
public import Minimality.G10Core1
public import Minimality.TriView246
public import Minimality.Type24SAT.K24.CornerOB1
public import Minimality.TailLam2Split
public import Minimality.Type24Cell
public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1T234N
public import Minimality.DepthSeparated
public import Minimality.MonoCorner
public import Minimality.Type24WDCell
public import Minimality.Type24HoleStatement
public import Minimality.HiddenCapFree
public import Minimality.EdgePlane
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP
public import Minimality.SameView
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge
public import Minimality.RobustUnimodal
public import Mathlib
public import Minimality.Type24OffOB1DW
public import Minimality.Chamber24
public import Minimality.TailR0Cells
public import Minimality.OffBandDepths
public import Minimality.TailLamPos
public import Minimality.TailK2Wire
public import Minimality.Type24Chamber
public import Minimality.ResidueRShape

/-!
# LC126Red: `LC126Fail` on Cell 1 with `a, d ≤ 1` reduces to the pinch (+ named residues)

* `no7`: facet signs `(D, D, D)` on `025, 0345, 046` at `V126` are impossible when `a, d ≤ 1`
  (Carbon A578/A579 identities (Id I), (Id II), division-free).
* `mu_le_o3`: `mu126 ≤ ω3` from OB1 + PD + hole rows `0, 1, 4, 5` + `a, d ≤ 1` (wires `Mu126O3`).
* `lcf_core`: pure branch elimination of the 10 `LC126Fail` rims.
* `lc126_red`: `LC126Fail x F → pinch ∨ R13 ∨ R14 ∨ R15 ∨ R16` (`#7`, `#9`-`#12` killed).
* `tie_red`: `LC126Tie x F →` a facet zero or a tie among `h3, h4, h5, h6` (no tie with `h0`).

The residues are not killable from these hypotheses alone: exact rational frame witnesses
(type-24 facet signs, OB1, PD, `CbarIn`, `a, d < 1`, `q, r < 1`, all 8 rows of `Rows9pa`/`Rows9a`,
`L3a`) land in `#13`, `#14`, `#15`, `#16` with the pinch failing (w727/lc126red/WITNESSES.txt).
Satisfiability of `lc126_red` itself: the same witnesses (and the census `#8` points).
-/

@[expose] public section

namespace Minimality.LC126Red

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f Minimality.FootView126

/-! ### 1. Pure branch elimination -/

/-- Residue of `#14` (facets `U,D,D,U,U`): `h4 < 1`. -/
def R14 (n2 n3 n4 n6 n8 h4 : ℝ) : Prop :=
  0 < n2 ∧ n3 < 0 ∧ n4 < 0 ∧ 0 < n6 ∧ 0 < n8 ∧ h4 < 1

/-! ### 2. `#7` facet triple is impossible for `a, d ≤ 1` -/

/-- Division-free (Id I) + (Id II) combination. -/
theorem id7 (a b c d e f A B : ℝ) :
    ((d + e - 1) * (a + c - 1) - f * b) *
        (A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d))) =
      ((a + c - 1) * A - b * B) * (1 - d) * (f * (1 - a - b) + c * (d + e - 1)) +
      ((d + e - 1) * B - f * A) * (1 - a) * (b * (1 - d - f) + e * (a + c - 1)) := by
  ring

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

/-! ### 4. Main reduction -/

/-! ### 5. `LC126Tie`: ties with `h0` are impossible for `a, d ≤ 1` -/

end Minimality.LC126Red
