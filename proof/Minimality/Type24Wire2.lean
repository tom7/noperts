module

public import Minimality.Type24Wire
public import Minimality.Type24SeamCarve2

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.T24.Wire

open scoped RealInnerProductSpace
open Minimality.T24.Corner Minimality.T24.SAT Minimality.T24.Stmt Minimality.H21 Minimality.T24 Minimality

/-- Wire with the seam carved out: the seam `g = 0, 1 < b3` closes by `SeamUniform` except the `t = 1`
stratum `SeamT1R6`; off the seam the open statement is `CornerOpenOffSeam ∧ T3OpenOffSeam`. -/
theorem not_hole24_of_open2 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : Minimality.T24.SeamCarve.SeamT1R6 ∧ Minimality.T24.SeamCarve.CornerOpenOffSeam ∧
      Minimality.T24.SeamCarve.T3OpenOffSeam)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  main_sorry_of_open24Rupert
    (Minimality.T24.ChamberAssembly.open24Rupert_of_coreRest
      (Minimality.T24.SeamCarve2.coreRest_of_T1 hopen.1 hopen.2.1 hopen.2.2)) hN hH

end Minimality.T24.Wire
