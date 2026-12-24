module

public import Minimality.Type24SAT.K24.OffOB1

@[expose] public section

/-!
# Type 24: what the SAT core leaves

`Resid24` is the type 24 residual: `OB1`, the class `mpppz` (`ZRes24`), or one of the classes `mpppp`, `mpppm`.
`rupert_or_resid24` takes the nine facet witnesses of the skeleton's type 24 branch (`RealizesFaces`) and gives an inward motion or
`Resid24 x`.  In fact only the first case is left (`hasInwardMotion_offOB1`, one SAT core); the other classes are kept in the statement
because the modules of the `OB1` side are written for it.
-/

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24
open Minimality Minimality.H21 Minimality.T24.SAT

/-- The class `mpppz` (either orientation). -/
def ZRes24 (x : Fin 7 → ℝ³) : Prop :=
  clsz24 x (some false) (some true) (some true) (some true) none

/-- **The type 24 residual**: the obtuse corner `OB1`, the zero class `mpppz` (`ZRes24`), or one of the classes `mpppp`,
`mpppm`. -/
def Resid24 (x : Fin 7 → ℝ³) : Prop :=
  H24K.SAT.OB1 x ∨ ZRes24 x ∨ cls24 x false true true true true ∨ cls24 x false true true true false

/-- **The type 24 branch, closed off the residual**: from the nine facet witnesses (`012 016 126 236 046 025 0345 235
346`, the skeleton's `hR`), the points have an inward motion or `Resid24 x` holds. -/
theorem rupert_or_resid24 {x : Fin 7 → ℝ³} (fA fB fC fD fE fF fG fH fI : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 2} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 2} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({0, 1, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({0, 1, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hC : ∀ i, (i ∈ ({1, 2, 6} : Finset (Fin 7)) → fC (x i) = 0) ∧
      (i ∉ ({1, 2, 6} : Finset (Fin 7)) → fC (x i) < 0))
    (hD : ∀ i, (i ∈ ({2, 3, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({2, 3, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 4, 6} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 4, 6} : Finset (Fin 7)) → fE (x i) < 0))
    (hF : ∀ i, (i ∈ ({0, 2, 5} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({0, 2, 5} : Finset (Fin 7)) → fF (x i) < 0))
    (hG : ∀ i, (i ∈ ({0, 3, 4, 5} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({0, 3, 4, 5} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) < 0))
    (hI : ∀ i, (i ∈ ({3, 4, 6} : Finset (Fin 7)) → fI (x i) = 0) ∧
      (i ∉ ({3, 4, 6} : Finset (Fin 7)) → fI (x i) < 0)) :
    HasInwardMotion (univ.image x) ∨ Resid24 x := by
  by_cases hO : H24K.SAT.OB1 x
  · exact Or.inr (Or.inl hO)
  refine Or.inl (hasInwardMotion_offOB1 (mkFac24 ![fA, fB, fF, fG, fE, fC, fH, fD, fI] ?_) hO)
  intro t i
  fin_cases t
  exacts [hA i, hB i, hF i, hG i, hE i, hC i, hH i, hD i, hI i]

end Minimality.T24
