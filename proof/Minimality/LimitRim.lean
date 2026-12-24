module

public import Mathlib.Analysis.Convex.KreinMilman
public import Minimality.RobustCert
public import Minimality.Perturb

@[expose] public section

/-!
# The limit lemma with lost corners

`LimitCert.lean` passes a labelled rim to the limit when the corner rim of the limit shape is
given.  Here the corner rim is constructed: the shapes `K_t → K` (points `xs t : Fin n → ℝ³`)
carry one labelled rim certificate (`RimCertAt`: the labels `lab : ZMod k → Fin n` form a
strictly convex counterclockwise polygon at the view `us t`, every point lies weakly inside, the
depths are robustly unimodal), with views `us t → u`.  At `K` the labelled rim is only weakly
convex: corners may be lost (two labels over one corner, a label over an open side).

* `RimCertAt`, `RimCertAt.smul`: the frame-free certificate; positive scaling of the view.
* `SuppIn`: `y` lies in the cylinder over the hull of a polygon, in support-function form (closed
  under limits, `suppIn_of_tendsto`); `RimCertAt.suppIn`.
* `exists_cornerRim` (the rim only loses corners): a weakly convex cyclic polygon in the plane,
  not on one line, has a cyclic subsequence that lists the extreme points of its hull
  counterclockwise (the least label over each corner; Krein–Milman for the hull).
* `IsCcwPolygon.mem_side_of_mem_convexHull`: a hull point is interior or on a closed side.
* `isRobustUnimodal_of_tendsto_ties`: robust unimodality passes to a limit whose ties are ties
  along the sequence (in particular, with distinct depths).
* **`isRupert_of_tendsto_rimCert`** (Lemma 18.2 with Theorems 18.1 and 18.3): if `K` has no point
  inside a segment of two others and does not lie in a plane, the ties of the labelled depths of
  `K` are ties along the sequence, and there is no horizontal double normal at `u`, then `K` is
  Rupert.  No (G1), no corner structure and none of the tier's hypotheses at `K`.
* `frequently_exists_of_finite`: a finite pigeonhole for `∃ᶠ`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### The frame-free certificate -/

/-! ### Pigeonhole and limits of inequalities -/

/-! ### Hulls in support-function form -/

/-- `y` lies in the closed cylinder along `u` over the hull of `X`, in support-function form:
every functional vanishing on `u` is at most its maximum over `X` at `y`. -/
def SuppIn {k : ℕ} (u : ℝ³) (X : ZMod k → ℝ³) (y : ℝ³) : Prop :=
  ∀ w : ℝ³, ⟪w, u⟫ = 0 → ∃ i, ⟪w, y⟫ ≤ ⟪w, X i⟫

/-! ### Cyclic order by values, and enumerations -/

/-! ### Extreme points in the plane -/

end Minimality

end
