module

public import MathlibSubset
public import Minimality.Type24OffOB1DW9

/-!
# Type 24 off-`OB1`: derived letters of `R25bbLet_A5` / `R25bbLet_A7` (job R25BBL-LEAN2)

nopert229 notes/R25BBL-SPEC.md, sections 7.1 / 7.4.  One pairing formula `r25bbl_core` (reciprocal basis
`r25bbl_expand_u` in the frame `x4 - x0, x5 - x0, x6 - x4`) makes every roof letter the sign of two end minors.
* `r25bbl_A5_of_R25bb'`: `R25bbLet_A5` from the R25bb equations, `Q > 0`, prem, and only the metric letters
  (depths 3 < 2, 3 < 6, 2 ≠ 6, hoff);
* `r25bbl_A7_of_R25bb'`: `R25bbLet_A7` from `Q < 0`, 016 up, depths 0 < 2, 0 < 6, 2 ≠ 6, hoff (no prem).
-/

@[expose] public section

/-!
# R25bbL2: the derivable letters of `R25bbLet_A5` / `R25bbLet_A7` (job R25BBL-LEAN2)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

theorem r25bbl_frel (F : S0xFac 9 s0x_S24 x) {s t ρ : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : x 2 - x 5 = ρ • (x 6 - x 4))
    (k : Fin 9) :
    F.f k (x 3) = F.f k (x 0) + s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) ∧
    F.f k (x 2) = F.f k (x 5) + ρ * (F.f k (x 6) - F.f k (x 4)) := by
  constructor
  · have e := F.inner_sub k 3 0
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub k 4 0,
      F.inner_sub k 5 0] at e
    linarith
  · have e := F.inner_sub k 2 5
    rw [hr, real_inner_smul_right, F.inner_sub k 6 4] at e
    linarith

end Minimality.T24.OSpec
