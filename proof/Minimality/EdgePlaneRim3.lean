module

public import Minimality.SplitEdgePlane
public import Minimality.SplitApex

/-!
# Every strict 3-rim view is Edge-Plane (up to a generic perturbation)

L1 of job L3R (FACENORM24.md, A73 REFEREE side claim; Carbon A75 Lemma 2.1).  Statement
`edgePlaneAny_of_strictRim3`: a strict triangle rim `lab : ZMod 3 → Fin n` of a view `w₀` (`StrictRimN`, so
every other point is strictly inside the projected triangle) gives `Gen.EdgePlaneAny x` for the point family `x`;
no injectivity of `x`, no facets, no other hypothesis.  Proof: perturb `w₀` (open conditions) so that the three
rim depths are distinct and the planes `hD`, `hnd` are avoided, take the median-depth vertex `c`, `a = c + 1`
(`SplitRows` by `splitRows_of_unimodal_separated` with `k = 3`), then `Split.EV.epRows_of_splitRows`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.Split.Rim3

variable {n : ℕ}

theorem zmod3_cases (j c : ZMod 3) : j = c ∨ j = c + 1 ∨ j = c + 1 + 1 := by
  revert j c; decide

/-- The rim edge `c+1 → c+2` of the triangle. -/
noncomputable def rd (x : Fin n → ℝ³) (lab : ZMod 3 → Fin n) (c : ZMod 3) : ℝ³ :=
  x (lab (c + 1 + 1)) - x (lab (c + 1))

/-- The component of `x (lab c) - x (lab (c+1))` orthogonal to the edge `rd c`. -/
noncomputable def re (x : Fin n → ℝ³) (lab : ZMod 3 → Fin n) (c : ZMod 3) : ℝ³ :=
  x (lab c) - x (lab (c + 1)) -
    (⟪x (lab c) - x (lab (c + 1)), rd x lab c⟫ / ⟪rd x lab c, rd x lab c⟫) • rd x lab c

end Minimality.Split.Rim3
