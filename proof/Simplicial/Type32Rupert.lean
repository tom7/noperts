module

public import Simplicial.Chain

@[expose] public section

/-!
# Type 32 (degrees 3344556): every solid is Rupert

The solid is a chain of the four tetrahedra `0123`, `1234`, `2345`, `3456`.
So every solid of this type has a triangular shadow, and it is locally Rupert. There is no condition on
its position.
-/

open Minimality Finset

namespace Simplicial

/-- **Every solid of type 32 has a triangular shadow.** -/
theorem hasTriangularShadow_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    MinimalityExtra.HasTriangularShadow (univ.image x) :=
  h.hasTriangularShadow (fun k => {k, k + 1, k + 2, k + 3}) (by decide) (by decide) (by decide)
    (by decide +kernel)

/-- Every solid of type 32 has a strictly inward first-order motion. -/
theorem hasInwardMotion_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    HasInwardMotion (univ.image x) :=
  (hasTriangularShadow_type32 h).hasInwardMotion

/-- **Every solid of type 32 is locally Rupert.** -/
theorem isLocallyRupert_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    MinimalityExtra.IsLocallyRupert (univ.image x) :=
  MinimalityExtra.triangularShadowIsLocallyRupert _ (hasTriangularShadow_type32 h)

/-- **Every solid of type 32 is Rupert.** -/
theorem isRupert_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    IsRupert (Finset.univ.image x) :=
  (hasInwardMotion_type32 h).isRupert

end Simplicial

end
