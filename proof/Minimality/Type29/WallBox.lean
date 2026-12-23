module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185
public import Minimality.NeedleBox

/-!
# Type 29: Needle-box region `WallBoxN` (Astra `A190` §1, `HT492a`)

Closes the surviving thin cluster (`b ≈ 0.82, e ≈ t ≈ 0.092, h ∈ [0.94, 1], k ∈ [0.999, 1.017],
m ∈ [1.70, 2.10 h], S ∈ [0.90, 1.06], g ≥ 30`) via the existing Lean lemmas
`Minimality.boxApplies_of_needleGap_core` (`NeedleBox.lean`) and
`Minimality.isRupert_of_boxApplies` (`BoxLemma.lean`).

Split into four committed steps:
1. `scalar_est` : `A190` §1a equations `(5)–(9)` on normalized Gram entries.
2. `inner_bounds` : `A190` §1b equations `(10)–(11)` (added next commit).
3. `outer_bounds` : `A190` §1c equations `(12)–(13)` (added next commit).
4. `WallBoxN` / `wallBox_of` : N-level wall (added next commit).

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallBox

/-! ## Step 4: Parametric geometric instantiation (`boxApplies_of_gram`) and `WallBoxN` -/

section CrossHelpers

private lemma inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

end CrossHelpers

end Minimality.H29.WallBox
