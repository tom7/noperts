import Minimality.Cell1E5T6

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T

namespace Minimality.Cell1E10T

variable {x : Fin 7 → ℝ³}

def c10 : ZMod 5 → Fin 7 := ![1, 2, 0, 4, 6]

/-- `beta = d + e - 1 + delta = omega5 f + delta`; the view is `u(delta) = (-delta, beta, f)` in the frame. -/
noncomputable def Bt (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ := oblX0 x 5 + oblX2 x 5 - 1 + δ

/-- depth form at `u(delta)`: frame coordinates `(X,Y,Z)` of a difference vector. -/
noncomputable def zr (x : Fin 7 → ℝ³) (δ X Y Z : ℝ) : ℝ :=
  X * (-δ) * G00 x + Y * Bt x δ * G11 x + Z * oblX6 x 5 * G22 x - (X * Bt x δ + Y * (-δ)) * h01 x
    - (X * oblX6 x 5 + Z * (-δ)) * h02 x - (Y * oblX6 x 5 + Z * Bt x δ) * h12 x

/-- the normalised view -/
noncomputable def Zv (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ³ :=
  capView x (-(δ / Bt x δ)) 1 (oblX6 x 5 / Bt x δ)

/-- shape polynomials of the three facet hypotheses -/
noncomputable def D3 (x : Fin 7 → ℝ³) : ℝ := oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5
noncomputable def K3 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ :=
  δ * (oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5)
      + Bt x δ * (oblX6 x 4 * (1 - oblX0 x 5) - oblX6 x 5 * (1 - oblX0 x 4))
      + oblX6 x 5 * (oblX2 x 5 * (1 - oblX0 x 4) - oblX2 x 4 * (1 - oblX0 x 5))
noncomputable def D6 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5
noncomputable def K6 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ :=
  -δ * (oblX6 x 3 * (1 - oblX2 x 5) - oblX6 x 5 * (1 - oblX2 x 3))
      - Bt x δ * (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5)
      + oblX6 x 5 * (oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5))
noncomputable def D8 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4
noncomputable def K8 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ :=
  -δ * (oblX2 x 3 * (1 - oblX6 x 4) - oblX2 x 4 * (1 - oblX6 x 3))
      + Bt x δ * (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4))
      - oblX6 x 5 * (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4)

theorem hw5 (F : S0xFac 9 s0x_S24 x) : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
  have hf : 0 < oblX6 x 5 := (T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  unfold omega5; field_simp

end Minimality.Cell1E10T
