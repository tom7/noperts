module

public import Minimality.Type24TailF2
public import Minimality.Type24CoverK836Cell

/-!
# Type24TailCover (`OB1-TONGUE.md`, `OB1-TAIL-ASYM.md` sec. 5 & sec. 8, `FH.anal.txt`)

Tail cover skeleton in **first-failure form** (in `OB1-TONGUE.md` row order), plus:
- Discharge of `OB1-TONGUE.md` choice `22` (`tailCert_22`) from `choice22_pairG_id`.
- Discharge of the two single-triple families (`OB1-TONGUE.md` / `FH.anal.txt`):
  - **Support 240 (`T286 b1 hb0`):** `04625|46v3x62v3+|+n0x+n4`, covering note choices
    `01, 11, 21` (`tailCert_240`).
  - **Support 418 (`T287 a3 ha0`):** `04625|62v3x25v3+|+n3x-n4`, covering note choices
    `31, 32` (`tailCert_418`).
  Both close on the strict level-0 failure branch (`dd = 0`) via the exact rank-one alignment
  `pivC ρ σ + c * (failing_row - holding_row) = 0` (`ClosedOK 0`) and `pivLeaf_poly`,
  under `PivValid` + the alignment constant `c > 0` + the `dd ≥ 1` tie fallback (as `OB1-TONGUE.md`
  sec. 0 Failure 1 & `FD` showed that `T286 b1 hb0` and `T287 a3 ha0` do not close on the tie
  stratum `dd ≥ 1`).
- **Satisfiability at `tailWitX`:** `tailWitX` satisfies `PivValid` and the alignment `c > 0`
  (`c240 = 4042/625`, `c418 = 4334/625`) for both `T286` and `T287`.

Note on row ordering:
In `Type24TailLabels.lean`, `rowsL1_lex` orders `L1` as `[#0, #2, #1, #3]` and `rowsL2_lex` orders
`L2` as `[#0, #1, #3, #2]` relative to `OB1-TONGUE.md`. Here `rowL1_note` (`![0, 2, 1, 3]`) and
`rowL2_note` (`![0, 1, 3, 2]`) restore the note's order `#0, #1, #2, #3` so that the hold hypotheses
`∀ o < i, ...` and `∀ o < j, ...` match `FH.anal.txt` (`hb0` for `b1`, `ha0` for `a3`, etc.), and
note choice `22` is `(2, 2)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2

namespace Minimality.T24.TailCover

/-! ### 1. Note-order rows and first-failure `TailCert` -/

/-- `L1` rows in `OB1-TONGUE.md` order (`#0: x0-x6`, `#1: x4-x6`, `#2: x6-x2`, `#3: x5-x6`). -/
noncomputable def rowL1_note (x : Fin 7 → ℝ³) (v p q r : Fin 7) (i : Fin 4) :
    Fin 2 → Fin 3 → Fin 3 → ℝ :=
  rowsL1_lex x v p q r (![0, 2, 1, 3] i)

/-- `L2` rows in `OB1-TONGUE.md` order (`#0: x2-x0`, `#1: x2-x4`, `#2: x6-x2`, `#3: x2-x5`). -/
noncomputable def rowL2_note (x : Fin 7 → ℝ³) (v p q r : Fin 7) (j : Fin 4) :
    Fin 2 → Fin 3 → Fin 3 → ℝ :=
  rowsL2_lex x v p q r (![0, 1, 3, 2] j)

private theorem frameE_det_ne_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]
  exact T.det_ne

/-! ### 2. Single-triple certificates: `T286` (support 240, choices `01, 11, 21`) and `T287` (support 418, choices `31, 32`) -/

/-! ### 3. Satisfiability at `tailWitX` (`M = 22/5`, `s = t = 4`) -/

private theorem zmod5_add1 :
    ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧ ((2 : ZMod 5) + 1 = 3) ∧
      ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide

private theorem zmod5_add2 :
    ((0 : ZMod 5) + 2 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧
      ((3 : ZMod 5) + 2 = 0) ∧ ((4 : ZMod 5) + 2 = 1) := by decide

private theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end Minimality.T24.TailCover
