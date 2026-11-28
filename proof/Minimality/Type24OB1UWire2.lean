module

public import Minimality.Type24OB1U3
public import Minimality.Type24CorePieces28

/-!
# Type 24 on `OB1`: `OB1UF4Crown` is a theorem
(nopert229 notes/OB1-ASSEMBLY.md, sections OB1U3 and HN)

Neither no-tie crown of the depths at `E₀` (`{5, 6}` strictly below or strictly above `{0, 2, 3}`) exists, for any
view: Hydrogen Task HN's Radon partition `α₀ x₀ + α₂ x₂ + α₃ x₃ = β₅ x₅ + β₆ x₆` (all weights positive, equal sums;
`hn_radon_023_56`, `hn_not_crown_a`, `hn_not_crown_b`) needs only `S0xFac`, `ω₃ > 0`, `ω₅ > 0`.  So the premise
`Ob1u3E0Crown` of `OB1UF4Crown` is never satisfied, and the `OB1` chain loses that hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

/-- The `E₀` crown of `OB1U3` never occurs (`S0xFac`, `ω₃, ω₅ > 0`). -/
theorem f4w_not_e0Crown {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (h5 : 0 < omega5 x) :
    ¬ Ob1u3E0Crown x := by
  rintro (⟨a1, a2, a3, a4, a5, a6⟩ | ⟨b1, b2, b3, b4, b5, b6⟩)
  · exact hn_not_crown_a F h3 h5 (x 3 - x 2)
      (max_lt (lt_min a1 (lt_min a2 a3)) (lt_min a4 (lt_min a5 a6)))
  · exact hn_not_crown_b F h3 h5 (x 3 - x 2)
      (max_lt (lt_min b1 b4) (max_lt (lt_min b2 b5) (lt_min b3 b6)))

/-- `OB1UF4Crown` holds (its crown premise is empty). -/
theorem f4w_ob1UF4Crown : OB1UF4Crown := by
  intro x F hC _ _ _ _ _ hcr
  exact absurd hcr (f4w_not_e0Crown F hC.1 hC.2.2.1)

/-- `OpenOB1` from the seven remaining named parts. -/
theorem f4w_openOB1_of_parts (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hX : OB1UCross) (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_partsAll3 f4w_ob1UF4Crown hT hW hM1 hM2 hX hEE hVE

end Minimality.T24.Cell
