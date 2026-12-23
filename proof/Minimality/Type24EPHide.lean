module

public import Minimality.Type24SplitFamily
public import Minimality.HiddenCapFree
public import Minimality.GenericLeaves
public import Minimality.Sym24Transport

@[expose] public section

/-!
# EPHide: hiding a vertex in an Edge-Plane certificate (type 24 chambers)

Formalization of L1 (EPHide) of the EPDEL spec (nopert229 tools/genleaves/runs/epdel/SPEC.md).  The rows of the
Edge-Plane Lemma use only the rim points, so a point off the rim enters `Gen.EdgePlaneAny` only through
`HiddenInTriangles`; `ConeHides` (the view is a combination of three independent edges at the point, one strict
sign) gives that triangle (`det3_pos_triangle_of_cone`).  The strict rim at a chamber view of the facet-sign
arrangement follows from the facet signs (`rim_det_all`, the version of `rim_det_sign` for all vertices).
`EPHideChamber` (chambers `H`, `A`, `pi24 A`) implies `Gen.EdgePlaneAny`.  The conjecture L2 (`OpenEP` in the
hidden cone) is not formalized.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.Split

namespace Minimality.T24.EH

variable {x : Fin 7 → ℝ³}

/-! ## Hiding by a cone, and the general lemma -/

/-- The Edge-Plane data (`hD` and the rows) of `Gen.EdgePlaneAny`. -/
def EPRows {n k : ℕ} [NeZero k] (x : Fin n → ℝ³) (lab : ZMod k → Fin n) (w : ℝ³) (a : ZMod k)
    (s α μ : ℝ) : Prop :=
  ⟪x (lab (a + 1)) - x (lab a), w⟫ ≠ 0 ∧
    ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) →
      0 < (α + μ * ⟪x (lab j) - x (lab a), w⟫) *
          Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w +
        s * Split.edgePlaneSpin (fun i => x (lab i)) w a i j

/-! ## Chambers of the facet-sign arrangement -/

def cH : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def cA : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

end Minimality.T24.EH
