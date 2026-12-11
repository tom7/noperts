module

public import Minimality.Type24CornerOpen
public import Minimality.Type24HoleStatement

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.T24.Wire

open scoped RealInnerProductSpace
open Minimality.T24.Corner Minimality.T24.SAT Minimality.T24.Stmt Minimality.H21 Minimality.T24 Minimality

/-- Wire: the open statement `CornerOpen ∧ T3Open` excludes every type-24 hole point of a nopert. -/
theorem not_hole24_of_open {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : CornerOpen ∧ T3Open)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  main_sorry_of_open24Rupert (open24Rupert_of_corner_t3 hopen.1 hopen.2) hN hH

end Minimality.T24.Wire

