module

public import NopertND

/-!
# The Rupert property for 5-simplices (INCOMPLETE: one `sorry`, PROBABLY FALSE)

Original goal: every solid convex polytope in ℝ⁵ with 6 vertices (a 5-simplex)
is Rupert.

`isRupert_of_inward` (`NopertND.lean`) reduces this to finding a view with a
strictly inward infinitesimal motion, but that appears not to exist for every
5-simplex, so `exists_inward_motion` below is probably false.

The suspected counterexample: two equilateral triangles of circumradius 1 in
orthogonal planes, a distance `h < 1/2` apart along the fifth axis. Floating
point sampling (not a proof) found no view with an inward motion. Whether this
simplex has a passage with a large rotation is open.

See `nopert229/simplex-dims/`.
-/

@[expose] public section

namespace Nopert5D

open scoped Matrix
open NopertND

local notation "E" k => EuclideanSpace ℝ (Fin k)

/-! ### The 5-simplex -/

/-- **The missing step.** Every 5-simplex has a view and an inward motion. -/
theorem exists_inward_motion (V : Finset (E 5)) (hcard : V.card = 6)
    (hsolid : (interior (convexHull ℝ (V : Set (E 5)))).Nonempty) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ, ∃ A : Matrix (Fin 5) (Fin 5) ℝ,
      Aᵀ = -A ∧ ∃ τ : E 4, InwardMotion (n := 4) V R A τ := by
  sorry

/-- Every 5-simplex is Rupert (modulo `exists_inward_motion`). -/
theorem isRupert_of_simplex5 (V : Finset (E 5)) (hcard : V.card = 6)
    (hsolid : (interior (convexHull ℝ (V : Set (E 5)))).Nonempty) :
    IsRupertND (n := 4) V := by
  obtain ⟨R, hR, A, hA, τ, h⟩ := exists_inward_motion V hcard hsolid
  exact isRupert_of_inward V R A hR hA τ h

end Nopert5D
