module

public import EuclideanSpaceNotation
public import Nopert
public import NopertND

/-!
This file just exists to show that the N-dimensional Rupert
and nopert definitions coincide with the normal 3D ones.
We leave it out of Nopert.lean so that we can keep the main
results clean.
-/

@[expose] public section

/-- A set in space affinely spans it iff it is not coplanar. -/
theorem affineSpan_eq_top_iff_not_coplanar {S : Set ℝ³} :
    affineSpan ℝ S = ⊤ ↔ ¬ Coplanar ℝ S := by
  rw [not_coplanar_iff_interior_convexHull_nonempty,
    interior_convexHull_nonempty_iff_affineSpan_eq_top]

/-- Dropping the last of three coordinates is `proj_xy`. -/
theorem proj_eq_proj_xy (v : ℝ³) : NopertND.proj v = proj_xy v := by
  ext i
  fin_cases i <;> rfl

/-- The normal 3D Rupert property is the `n = 3` case of the general
    one. -/
theorem isRupert_iff_isRupertND {V : Finset ℝ³} :
    IsRupert V ↔ NopertND.IsRupertND V := by
  simp only [IsRupert, NopertND.IsRupertND, proj_eq_proj_xy]

/-- `IsNopert` is the `n = 3` case of `IsNopertND`. -/
theorem isNopert_iff_isNopertND {V : Finset ℝ³} :
    IsNopert V ↔ NopertND.IsNopertND (n := 3) V := by
  rw [IsNopert, NopertND.IsNopertND, affineSpan_eq_top_iff_not_coplanar,
    isRupert_iff_isRupertND]
