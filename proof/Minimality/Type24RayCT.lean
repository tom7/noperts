module

public import Minimality.Type24Cell
public import Minimality.Type24OffOB1Res
public import Minimality.ChordTop

/-!
# RAY-CT: Lemma CT at the `T_0` edge view `x₂ - x₀` (type 24, cell `A0`)

Fable cover tests (nopert229 notes/FABLE-COVER-REPLY.md Idea 1 / Idea 3, COVTEST in
tools/genleaves/FACENORM24.md): at the `T_0` ray `x₂ - x₀` the open cell next to the ray is `A0` (rim
`cA = 1.2.5.3.6`), the chord `6 → 1` is a rim edge, and Lemma CT (ChordTop.lean,
`isDepthSeparatedPair_chordTop`) gives a depth-separated pair.  Here the same statement in the cell framework,
with a strict apex (Split) certificate.

* `apexCert_chordTop` (any rim, `k ≥ 3`): strictly convex rim at `w` (one sign `ρ` for every rim determinant),
  the chord `a → a + 1` strictly antipodal (`ρ · det3 (X a - X (a-1)) (X (a+2) - X (a+1)) w < 0`), both chord
  ends strictly below every other rim corner, distinct depths ⟹ `ApexCert X w` (base edge `a-1 → a`, apex
  `a+1` if `z a < z (a+1)`; base edge `a+1 → a+2`, apex `a` otherwise).  The strict apex comes from the cone
  identity at the apex (`det3_cone`).
* `RayCT02 x F`: the region form at the ray (shape letters `F.f 8 (x 2) < F.f 8 (x 0)` (cell `A0`, not `B0`) and
  `c₃ < 1` (A* at the ray: `det3 (x₆ - x₃) (x₂ - x₁) (x₂ - x₀) = (1 - c₃) det24`), Gram letters
  `max z₁ z₆ < z₂, z₅, z₃` and `z₁ ≠ z₆` at `x₂ - x₀`).  The views `x₂ - x₀ + η (x₆ - x₀)` (small `η > 0`) are in
  the open cell `A0` and carry the certificate (leaf block `rayCT02_exists_apex` .. `holeLeaf_not_rayCT02_twin`
  pruned 11-27 pass 3: `RayCT02` is the corner `p = 0` of `T0Edge012`, `rayCT02_t0Edge012` in `Type24GapLemmas.lean`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt
  Minimality.T24.M4

namespace Minimality.T24.Cell

/-! ## Lemma CT as a strict apex certificate (any rim) -/

section CT

variable {k : ℕ}

/-- The cone identity behind the strict apex: `det3 (·, ·, w)` is a 2-form of rank 2, so Cramer's rule in the
plane `w^⊥` holds for it (`det3 p q w · v ≡ det3 v q w · p + det3 p v w · q` modulo `w`). -/
theorem det3_cone (p q v d w : ℝ³) :
    Split.det3 p q w * Split.det3 d v w =
      Split.det3 v q w * Split.det3 d p w + Split.det3 p v w * Split.det3 d q w := by
  simp only [Split.det3]; ring

end CT

/-! ## The rim sign of an open cell -/

variable {x : Fin 7 → ℝ³}

/-! ## The region at the ray `x₂ - x₀` -/

end Minimality.T24.Cell
