module

public import Minimality.Type24WallFoot126
public import Minimality.TieMerge
public import Minimality.RobustUnimodal

/-!
# Type 24: FOOT (the level chord in Lex / cell form) and RAY-R (lex cells at edge views)

Fable's schemas FOOT and RAY-R (nopert229 notes/FABLE-COVER-REPLY.md Idea 3, COVTEST in
tools/genleaves/FACENORM24.md), in `HoleLeaf`-excluded form (conclusion `Gen.LexAny`).

* **FOOT, generic** (`exists_cellAt_cu_of_tie`, any facet family, any rim length `m + 1 ≥ 3`): a view `w0` on a
  closed face of a cell (every facet strict at `w0`, or vanishing at `w0` and along the wall direction `d` with
  the sign of the tilt `v`), an adjacent rim tie `z (r i) = z (r (i + 1))` at `w0` that `d` breaks
  (`⟪x (r (i+1)) - x (r i), d⟫ ≠ 0`), and the merged cycle `skipAt z i` strictly unimodal.  Then the views
  `w0 + s • (±d) + s² • v` (small `s > 0`, the sign continuing the step through the chord) are in the open cell and
  have strictly unimodal rim depths.  This is Lemma LC / TA (`isRupert_levelChord`, `isCyclicUnimodal_of_tieMerge`)
  in cell form: `lexAny_of_tie` (`m ≥ 3`), `cellCert_of_tie` (a `CellCert` of the cell built from the data).
* Region form `LevelChordAt x F w0 d v` (some rim / up-set / tie position with the hypotheses above), `lexAny_of_levelChordAt`,
  and the three wall feet: `FootW0` (wall `016`, `w60 = capView x 1 0 r60`, `d = x 6 - x 1`, tilt `±(x 2 - x 1)`),
  `FootW2` (wall `126`, `w26 = capView x 0 1 r26`, `d = x 6 - x 1`, tilt `±(x 0 - x 1)`), and the wall `012` as
  `FootW0` of the twin `x ∘ π_24`.  Leaves `lexAny_of_footW0(_twin)`, `lexAny_of_footW2(_twin)`, hole facts
  `holeLeaf_not_footW0(_twin)`, `holeLeaf_not_footW2(_twin)`.  No metric, `CbarIn` or `OB1` hypothesis.
* **RAY-R**: `RayRLex x F u v` = a lex cell at the edge view `x v - x u` (facet signs and `RobUniLex` in the
  lexicographic order of `(x v - x u, d1, d2)`, any `d1, d2`, any rim and cell), `lexAny_of_rayRLex(_twin)`,
  `holeLeaf_not_rayRLex(_twin)`; the closed-cell form `rayRLex_of_closedFace` (facets strict or vanishing at the
  ray with the sign of one direction `v`, rim depths `RobUni` strictly at the ray itself).

Relation to the earlier wall lemmas (Type24WallFoot126): WF2 (`WF2At`) and WF0 (`WF0At`) are FOOT in the cells
`0.4.6.2.5` / `0.5.2.3.6` with a sufficient condition for the merged 4-cycle to be no crown, so `FootW2` / `FootW0`
contain them wherever the rim depths at the foot are distinct apart from the chord (ties among the other corners
are allowed by WF0 / WF2, not by FOOT).  CW2 and the WallFoot cell lemmas (`∃ cc` on the wall line, 4-rims) are
not feet: FOOT at a foot in `0.5.2.6` is the case `cc = r26 ∓ ε` of CW2, and conversely CW2 also holds away
from the foot (neither contains the other).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

namespace Minimality.T24.FootLex

/-! ## Lexicographic signs along `w0 + s d + s² v` -/

/-- A lexicographically positive triple is the sign of `A + s B + s² C` for small `s > 0`. -/
theorem ev_lexPos3 {A B C : ℝ} (h : LexCell.LexPos3 A B C) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < A + s * B + s * s * C := by
  rcases h with hA | ⟨rfl, hB | ⟨rfl, hC⟩⟩
  · have hc : Continuous fun s : ℝ => A + s * B + s * s * C := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hA))).filter_mono nhdsWithin_le_nhds
  · have hc : Continuous fun s : ℝ => B + s * C := by fun_prop
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < B + s * C :=
      (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hB))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with s h1 (h2 : 0 < s)
    have := mul_pos h2 h1
    linarith [show (0 : ℝ) + s * B + s * s * C = s * (B + s * C) by ring]
  · filter_upwards [self_mem_nhdsWithin] with s (h2 : 0 < s)
    have := mul_pos (mul_pos h2 h2) hC
    linarith [show (0 : ℝ) + s * 0 + s * s * C = s * s * C by ring]

section Generic

variable {n nf : ℕ} {S : Fin nf → Finset (Fin n)} {y : Fin n → ℝ³}

end Generic

/-! ## Type 24 -/

variable {x : Fin 7 → ℝ³}

/-! ## RAY-R: lex cells at edge views -/

end Minimality.T24.FootLex
