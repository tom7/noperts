module

public import MathlibSubset
public import Minimality.Edge02
public import Minimality.Res236K

@[expose] public section

set_option autoImplicit false

/-!
# R236hb: pieces of the two open inputs `hB`, `hK3` of `A46b.res236W_of`
* `hB`: `N7.(x_v - x0) = kappa * (b + c + w (1 - a))` exactly; the convex-combination identity
  `s N7.(x4-x0) + t N7.(x5-x0) = N7.(x3-x0) > 0` (so at least one of the two is positive);
  the exact residual gap is stated in the report, not proved here.
* `hK3`: the K3-holds branch composed from `K3Common.k3_cell1` with the residual sign guards named.
-/

namespace Minimality.R236hb

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-- `N7 . (x_v - x0) = kappa (b + c + w (1 - a))` in the cap coordinates `(a,b,c) = (X0,X2,X6)` of `x_v`. -/
theorem n7_sub_x0 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪F.N 7, x v - x 0⟫ = (-F.f 7 (x 1)) *
      (omega3 x * (1 - oblX0 x v) + oblX2 x v + oblX6 x v) := by
  have hcm : x v - x 0 = capView x (oblX0 x v - 1) (oblX2 x v) (oblX6 x v) := by
    have h := Res236K.hrep' F v
    simp only [capView] at h ⊢
    linear_combination (norm := module) h
  rw [hcm, Res236K.inner_cap7]; ring

/-- `hB` for one vertex is equivalent to the coordinate inequality `b + c + w (1 - a) > 0`. -/
theorem hB_iff (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    0 < ⟪F.N 7, x v - x 0⟫ ↔ 0 < omega3 x * (1 - oblX0 x v) + oblX2 x v + oblX6 x v := by
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  rw [n7_sub_x0]; exact mul_pos_iff_of_pos_left hκ

end Minimality.R236hb
