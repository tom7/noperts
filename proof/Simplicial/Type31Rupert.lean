module

public import Simplicial.Chain

@[expose] public section

/-!
# Type 31 (degrees 3344466): every solid is Rupert

The solid is an edge `01` joined to a path `2-3-4-5-6`: a chain of the four tetrahedra `0123`, `0134`,
`0145`, `0156`.
So every solid of this type has a triangular shadow, and it is locally Rupert. There is no condition on
its position.
-/

open Minimality Finset

namespace Simplicial

/-- **Every solid of type 31 has a triangular shadow.** -/
theorem hasTriangularShadow_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    MinimalityExtra.HasTriangularShadow (univ.image x) :=
  h.hasTriangularShadow (fun k => {0, 1, k + 2, k + 3}) (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- Every solid of type 31 has a strictly inward first-order motion. -/
theorem hasInwardMotion_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    HasInwardMotion (univ.image x) :=
  (hasTriangularShadow_type31 h).hasInwardMotion

/-- **Every solid of type 31 is locally Rupert.** -/
theorem isLocallyRupert_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    MinimalityExtra.IsLocallyRupert (univ.image x) :=
  MinimalityExtra.triangularShadowIsLocallyRupert _ (hasTriangularShadow_type31 h)

/-- **Every solid of type 31 is Rupert.** -/
theorem isRupert_type31 {x : Fin 7 → ℝ³} (h : OrientedFaces 1 x) :
    IsRupert (Finset.univ.image x) :=
  (hasInwardMotion_type31 h).isRupert

end Simplicial

end
