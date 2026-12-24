module

public import Minimality.Type24SAT.K24.ParR2
public import Minimality.Type24SAT.K24.ParBox

@[expose] public section

/-!
# Type 24: the parallel-pair stratum

`D` a parallelogram with `E ∥ G` or `C ∥ I` has an inward motion: `Minimality.T24.Par.hasInwardMotion_par` (class- and `OB1`-free), including
the box corner `ParBox` (`hasInwardMotion_parBox`): `D` a rectangle with `E, G, C, I` all perpendicular to it (`X 2 = 0`,
`X 6 = |e|²` in the notation of `ParR2`).  The SAT core ONES (`LinkONES`) leaves out exactly this stratum.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.Par
open Minimality Minimality.H21 Minimality.T24.SAT

variable {x : Fin 7 → ℝ³}

open Minimality.H24K.SAT in
/-- The `σ`-image of the box corner (the exclusion of `hasInwardMotion_parCI`) has `E ∥ G`: `E:23 = 0`
(`box_ci` in the `σ` frame). -/
private theorem eg_of_ciBox (F : S0xFac 9 s0x_S24 x) (hP : x 3 = x 4 + x 5 - x 0)
    (hC : ⟪F.N 2, x 3 - x 6⟫ = 0)
    (hB : ⟪x 4 - x 0, x 6 - x 3⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0 ∧ 0 ≤ ⟪x 2 - x 0, x 6 - x 3⟫ ∧
      ⟪x 6 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ ∧
      ⟪x 3 - x 2, x 6 - x 0⟫ ≤ 0) :
    ⟪F.N 4, x 2 - x 3⟫ = 0 := by
  obtain ⟨hw, hs, -, h2, h6, -⟩ := hB
  exact box_ci (facSig F) (x := x ∘ wallSig) (by show x 3 = x 5 + x 4 - x 0; rw [hP]; abel)
    (by show ⟪F.N 2, x 6 - x 3⟫ = 0; rw [show x 6 - x 3 = -(x 3 - x 6) by abel, inner_neg_right, hC, neg_zero])
    hw hs h2 h6

/-- **The parallel-pair stratum of type 24**: `D` a parallelogram (`KD0435 = KD0534 = 0`) and `E ∥ G` (`E:23 = 0`)
or `C ∥ I` (`C:36 = 0`): an inward motion.  No class, `OB1` or acuteness hypothesis. -/
theorem hasInwardMotion_par (F : S0xFac 9 s0x_S24 x)
    (hD : det3 (x 0 - x 4) (x 3 - x 5) (F.N 3) = 0 ∧ det3 (x 0 - x 5) (x 3 - x 4) (F.N 3) = 0)
    (hPar : ⟪F.N 4, x 2 - x 3⟫ = 0 ∨ ⟪F.N 2, x 3 - x 6⟫ = 0) :
    HasInwardMotion (univ.image x) := by
  by_cases hEG : ⟪F.N 4, x 2 - x 3⟫ = 0
  · by_cases hB : ParBox x
    · exact hasInwardMotion_parBox F (par_of_KD F hD) hEG hB
    · exact hasInwardMotion_parEG F hD hEG hB
  have hCI : ⟪F.N 2, x 3 - x 6⟫ = 0 := hPar.resolve_left hEG
  exact hasInwardMotion_parCI F hD hCI fun hR => hEG (eg_of_ciBox F (par_of_KD F hD) hCI hR)

end Minimality.T24.Par
