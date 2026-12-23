module

public import MathlibSubset
public import Minimality.Type24HoleReduce

@[expose] public section

/-!
# The type-24 hole as one open problem

Companion of nopert229 notes/TYPE24-HOLE-STATEMENT.md.  The open problem (closed 2026-12-18) is stated as `def ... : Prop` (statements, nothing proved).  `Hole24`, `HoleLeaf`,
are defined in Type24HoleReduce.lean.

Markers used in the docstrings:
* [PROVED] kernel-checked here (or a re-export of a tree theorem).
* [OPEN]   the open problem itself or a piece of it: a `def ... : Prop` that nobody can prove yet.
* [CONJECTURE] stronger than what the main theorem needs, supported by data only.

Sections:
1. The open statement as the main theorem needs it (`Open24`, `Open24Rupert`, `Open24RupertS`, `AllRupert24`).
2. Form A, leaf-negation form: `HoleLeaf` (in Type24HoleReduce) and `HoleFull` (adds `Resid24`).
3. Generic / special split: off `OB1` the hole lives on special-position strata.
4. Form B, chamber form: open chambers of the facet arrangement on the view sphere.
5. Form C, corner-frame form `x = c + E ∘ X` (shape `X`, linear map `E`, metric `G = Eᵀ E`), metric-free depths.
6. Form D, quantitative splits: deep-obtuse / near-right corner / cube-corner stratum; fatness from the box lemma.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell

namespace Minimality.T24.Stmt

/-! ## 1. The open statement -/

/-- [OPEN] **Rupert form** (weaker than `Open24`, exactly sufficient): every hole point is Rupert.  It admits
proofs by any Rupert mechanism (free views, second-order motions, ...), not only by the generic leaves that the
hole already negates. -/
def Open24Rupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ)
    (hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)),
    Hole24 x (mkFac24 fs hh) → IsRupert (univ.image x)

/-- [PROVED] What the main theorem's type-24 case needs: from the Rupert form, a hole point is not a nopert.
(In `Minimality.lean` the type-24 case also has "no face has an admissible view" (`byThm5Faces`) and injectivity of
`x` as hypotheses; an attempt may use them, this statement does not need them.) -/
theorem main_of_open24Rupert (h : Open24Rupert) {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hN : IsNopert (univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  ((isNopert_iff _).1 hN).2 (h x fs hh hH)

/-! ## 2. Form A: leaf-negation form -/

/-! ## 3. Generic / special split -/

/-! ## 4. `Hole24` = generic leaf negations + `Resid24` + the `Q45` special locus -/

/-! ## 4b. Form B: chamber form (open cells of the facet arrangement on the view sphere) -/

section Perturb
open Filter Topology

end Perturb

/-! ## 5. Form C: corner frame `x = c + E ∘ X` -/

/-! ## 6. Form D: quantitative splits (hypotheses for different proof styles) -/

end Minimality.T24.Stmt
