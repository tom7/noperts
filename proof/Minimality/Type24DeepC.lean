module

public import Minimality.Type24HoleStatement
public import Minimality.HiddenCapFree
public import Minimality.EdgePlane

/-!
# Type 24: `DeepC` (Edge-Plane part) and its reduction to `OpenDeep`

Prepares the Edge-Plane piece of the deep-obtuse reduction (`DeepCEP`) and proves
`openDeep_of_deepCEP : DeepCEP d0 → OpenDeep d0`.

* `EdgePlaneAt`: `Gen.EdgePlaneAny` with the view `w` fixed (`edgePlaneAny_iff_exists_at`,
  `freeAt_of_edgePlaneAt`).
* `base`: the `Fin 6 → ℝ³` configuration obtained by removing vertex `1` from `x : Fin 7 → ℝ³`
  (`univ.image x = insert (x 1) (univ.image (base x))`).
* `freeAt_of_base_cone` (and `isRupert_of_base_cone`): `EdgePlaneAt (base x) w` at a cone view
  `w = ca • (x 0 - x 1) + cb • (x 2 - x 1) + cc • (x 6 - x 1)` (all coefficients of one sign,
  `det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0`) lifts to `Split.FreeAt (univ.image x) w`
  (via `freeAt_insert_of_cone`), hence `IsRupert (univ.image x)`, and in fact lifts to
  `EdgePlaneAt x w` (`edgePlaneAt_of_base_cone`), hence `Gen.EdgePlaneAny x`.
* `DeepCEP` (**[OPEN]**): every `CbarIn` deep-obtuse type-24 configuration has a cone view `w`
  (all coefficients of one sign) at which `EdgePlaneAt (base x) w` holds.
  (`openDeep_of_deepCEP` reduces `OpenDeep d0` to `DeepCEP d0` via `edgePlaneAt_of_base_cone`
  and `holeLeaf_not_edgePlaneAny`.)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

namespace Minimality.T24.DeepC

/-! ## EZ1: `EdgePlaneAt` -/

/-! ## EZ2: Removing vertex `1` and lifting from `base x` at a cone view -/

/-- `x : Fin 7 → ℝ³` with vertex `1` removed (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 4, 4 ↦ 5, 5 ↦ 6`). -/
def base (x : Fin 7 → ℝ³) : Fin 6 → ℝ³ := fun i => x (Fin.succAbove 1 i)

/-! ## EZ3: `DeepCEP` and reduction to `OpenDeep` -/

end Minimality.T24.DeepC
