module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24
public import Minimality.Type24SAT.Geo.Top
public import Minimality.Type24Z0

@[expose] public section

/-!
# EO: the meridian view `M_42 = N_4 × N_2` of the type-24 hidden-cap cover

Formalization of `EOSpec.lean` in module form (Hydrogen Task EO):
- `viewM42` (`FacetCellF` moved to Type24Z0.lean)
- Cells `M1, M2, M3`, cycles `cycM1..cycM3`, injectivity `injM1..injM3`
- `(i)` `m42_n4`, `m42_n2`, `m42_signs`, `m42_not_both`
- `(ii)` `m42_cellLe_M1..M3`, `tilt_pp`, `tilt_mp`, `tilt_pm`, `m42_cellAt_M1..M3`
- `(iii)` `Crit`, `isRupert_m42_M1..M3`, `isRupert_m42`
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EO

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC Minimality.T24.Z0

variable {x : Fin 7 → ℝ³}

/-! ## The view -/

/-! ## Cells and cycles -/

def cM1 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]

/-! ## (i) The region lemmas (exact sign statements at the single view `M_42`) -/

private lemma fac_eval (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) = F.f t (x 1) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have hv : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    have := (Minimality.T24.M4.type24OfFac F).rep v
    rw [sub_eq_iff_eq_add]; rw [this]; abel
  have hi := congrArg (fun w => ⟪F.N t, w⟫) hv
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at hi
  linarith

/-! ## (ii) Closed-cell points and cell points -/

/-! ## (iii) The leaves (proved from (i), (ii) and `isRupert_of_closedCell_q4`) -/

end Minimality.T24.EO
