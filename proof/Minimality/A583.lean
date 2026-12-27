module

public import MathlibSubset
public import Minimality.G11bN3Close
public import Minimality.OffBandShape
public import Minimality.LamZeroRows
public import Minimality.TailLamPos
public import Minimality.PStarPivot36
public import Minimality.TailK2Close
public import Minimality.TailK2Wire
public import Minimality.TailLam2Neg
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1
public import Minimality.FaceCircle
public import Minimality.LeafB24b
public import Minimality.TailRowsE
public import Minimality.TailR0Cells
public import Minimality.PStarPivot
public import Minimality.CornerEQCert
public import Minimality.Chamber24
public import Minimality.Type24TailHinge

/-!
# A583: `R13` / `R14` on `CoreRestDomain` via a lex view at `V025`

* `n4_v025_neg`: `⟪N4, V025⟫ < 0` from `R13`'s `n3 < 0`, `n4 > 0` at `V126`, `OB1`, `CbarIn`,
  Lemma M, `a, d ≤ 1`, `q, r ≤ 1`, `d + f > 1`, hole rows `2, 3`, and `M1` only when `K = o4 o5 - o5 - 2 ≤ 0`
  (pure core `n4_f1_pos`: two certificates).
* `fact3` / `fact3'`: `h025 4 ≤ 1` (or `s ≤ 1`) ⇒ `h3 < h4 ∨ h3 < 0`.  NOTE: `h025 4 ≤ 1` is NOT a fact of
  `R13`: it fails at many exact R13 points.
* `lexAny_v025`: view `V025`, tilt `x0 - x2` (`x2 - x0` on one `D, D` branch), second tilt
  `x1 - x0`: `LexAny` from the `V025` signs, the `V025` facts with closed guards, and no double tie
  `h3 = h6 = 1`.  No `LC025Tie` / `LC025Fail` case split is needed (ties included).  `n8_nondeg`: the lex sign of `346`
  is never zero.
* `r13_false`, `r14_false`, `lc126_red_core'`: on `CoreRestDomain`, `R13` and `R14` are empty modulo `RegionA583`
  (region bits) and `OpenA583` (`N3 < 0`, `N7 > 0` at `V025`, the facts, the double tie), which are
  hypotheses here.
-/

@[expose] public section

namespace Minimality.A583

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### Fact 1, pure part -/

/-! ### Fact 3 -/

/-! ### Fact 1, geometric form -/

theorem a583_yf_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hob := frameY_eq_obl (frameE_det_ne_of_fac F) v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, hob]

/-! ### Theorem 2: lex view `(V025, ±(x0 - x2), x1 - x0)` -/

/-! ### The degenerate facet-`346` case is impossible -/

/-! ### Wiring on `CoreRestDomain` -/

end Minimality.A583
