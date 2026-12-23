module

public import Minimality.LimitRim
public import Minimality.RobustEdge

@[expose] public section

/-!
# Rim certificates in point form

The crossing tests of the tier proofs end in a rim that is strictly convex and counterclockwise
at the view, with robustly unimodal depths, every other point inside, over a side (a middle) or
over a corner (a double or the other axle end).  `RimCertPts V u y` records exactly the part of
this that passes to limits (`RimCertAt` in label form): no horizontal double normal and no
classification of the other points with `δ ≠ 0` (both are checked at the limit shape).

* `RimCertPts`, `RimCert` (a rim with 3, 4 or 5 corners), `RimCertPts.toAt` (labels).
* `rimCertPts_of_class`: from the determinant tests, the robust depths, and every point either
  over a closed side of the rim (corner, double, middle) or strictly inside.
* `rimCertPts_quad`, `rimCertPts_tri`, `rimCertPts_quint`: explicit rims.
* `rimCert_edgePair_robust`, `rimCert_edgeTri_robust`: Lemma E with ties and triangle closings
  (`isRupert_edgePair_robust`, `isRupert_edgeTri_robust` without the horizontal double normal).
-/

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-- **A rim certificate in point form**: the cycle `y` of points of `V` is strictly convex and
counterclockwise at `u`, every point of `V` lies weakly left of every side, and the depths
along `u` are robustly unimodal. -/
structure RimCertPts {k : ℕ} (V : Finset ℝ³) (u : ℝ³) (y : ZMod k → ℝ³) : Prop where
  three : 3 ≤ k
  mem : ∀ i, y i ∈ V
  cyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 → 0 < det3 (y (i + 1) - y i) (y j - y i) u
  left : ∀ z ∈ V, ∀ i : ZMod k, 0 ≤ det3 (y (i + 1) - y i) (z - y i) u
  robust : IsRobustUnimodal (fun i => ⟪y i, u⟫)

/-! ### Explicit rims -/

/-! ### Lemma E with ties, certificate form -/

/-! ### Ties at the segment views -/

/-- **At most one tie at the view along each segment** (the tie clause of `GenPosTie`, without
the parallel clause). -/
structure TieSeg (V : Finset ℝ³) : Prop where
  tie : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → OneTieAt V (w - v)

/-! ### Orientation signs -/

theorem IsRobustUnimodal.sigma {k : ℕ} {z : ZMod k → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hz : IsRobustUnimodal z) : IsRobustUnimodal (fun i => σ * z i) := by
  rcases hσ with rfl | rfl
  · simpa using hz
  · simpa using hz.neg

end Minimality

end
