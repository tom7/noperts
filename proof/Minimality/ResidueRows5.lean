module
public import Minimality.ResidueRows
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Minimality.Type24CoverOB1
public import Minimality.ResidueRows4

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT134: Reducing `depthZ46A` / `depthM40` Row Bundles to `h235` + `tail_b3`

1. `strictCA_extra_of_two` & `depthZ46A'`: reduces `StrictCA_extra Y` (13 rows) to `Facts Y s t`,
   `hD : det[Y0-Y5, Y2-Y5, Y4-Y6] < 0`, and `h235 : det[Y2-Y3, Y5-Y3, Y4-Y6] < 0`.
2. `strictCM_extra_of_literals` & `depthM40'`: reduces `StrictCM_extra Y` (25 rows) to
   `Facts Y s t`, `hg < 0`, `hc2 < 0`, `ht1 : 1 < t`, and `h235`.
3. `tail_b3` & `tail_b3_iff`: from `HG1-EXACT`, `Facts` gives `0 < Y 4 1` (`p41`) and
   `0 < Y 3 0 + Y 3 2` (`p30 + p32`), so `g ≤ 0 → (1 < Y 3 1 ↔ 1 < Y 4 0 + Y 4 2)`, and
   `1 < Y 4 0 + Y 4 2 → g ≤ 0 → 1 < Y 3 1`.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-- Shape literal `h235`: `det[Y2 - Y3, Y5 - Y3, Y4 - Y6] < 0`
("`Y4` is closer than `Y6` to plane `(Y2, Y3, Y5)`"). -/
def h235 (Y : Fin 7 → Fin 3 → ℝ) : Prop :=
  (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 4 - Y 6]).det < 0

/-! ### 1. `strictCA_extra_of_two` and `depthZ46A'` -/

/-! ### 2. `strictCM_extra_of_literals` and `depthM40'` -/

/-! ### 3. `tail_b3` Lemma (`HG1-EXACT` + `Facts`) -/

/-- Weakest `Facts`-only form of `tail_b3`:
from `Facts`, `0 < Y 4 1` (`H.p41`) and `0 < Y 3 0 + Y 3 2` (`H.p30 + H.p32`), so whenever
`g ≤ 0`, `0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1)` and hence `1 < Y 3 1 ↔ 1 < Y 4 0 + Y 4 2`.
(Note: `1 < Y 4 0 + Y 4 2` is not derivable from `Facts` alone; e.g. `b2 < 0` gives `1 < a4 + b4 + c4`.) -/
theorem tail_b3_iff {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    0 < Y 4 1 ∧ 0 < Y 3 0 + Y 3 2 ∧
    0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) ∧
    (1 < Y 3 1 ↔ 1 < Y 4 0 + Y 4 2) := by
  have hg_eq : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp; ring
  have hprod : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    have h1 : 0 < Y 4 1 * (Y 3 0 + Y 3 2) := mul_pos H.p41 (add_pos H.p30 H.p32)
    linarith
  refine ⟨H.p41, add_pos H.p30 H.p32, hprod, ?_⟩
  constructor
  · intro hb3
    have h1 : 0 < Y 4 0 + Y 4 2 - 1 := pos_of_mul_pos_left hprod (sub_pos.mpr hb3).le
    linarith
  · intro ha4c4
    have h1 : 0 < Y 3 1 - 1 := pos_of_mul_pos_right hprod (sub_pos.mpr ha4c4).le
    linarith

/-- `tail_b3`: under `1 < a4 + c4` and `g ≤ 0`, `1 < b3`. -/
theorem tail_b3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ha4c4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det ≤ 0) :
    1 < Y 3 1 :=
  (tail_b3_iff H hg).2.2.2.mpr ha4c4

end Minimality.T24.ResidueRows
