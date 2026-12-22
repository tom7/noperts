import Minimality.E9Lex
import Minimality.Cell1Leaves
import Minimality.Type24BeltCell
import Minimality.Type24HoleReduce
import Minimality.Type24TailCerts
import Minimality.Type24WallFoot126
import Minimality.Type24WallFoot
import Minimality.Type24CornerOpen

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24

namespace Minimality.Cell1Wire

variable {x : Fin 7 → ℝ³}

/-! Frame Gram entries at vertex 1, axes `e0 = x0 - x1`, `e1 = x2 - x1`, `e2 = x6 - x1`,
OB1 sign convention `h_kl = -G_kl` (as in `Cell1Leaves`). -/
noncomputable def G00 (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫
noncomputable def G11 (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 2 - x 1⟫
noncomputable def G22 (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 6 - x 1⟫
noncomputable def h01 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def h02 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def h12 (x : Fin 7 → ℝ³) : ℝ := -⟪x 2 - x 1, x 6 - x 1⟫

/-- Bilinear expansion in a 3-frame (pure algebra). -/
theorem inner_frame3_full (e0 e1 e2 : ℝ³) (u0 u1 u2 w0 w1 w2 : ℝ) :
    ⟪u0 • e0 + u1 • e1 + u2 • e2, w0 • e0 + w1 • e1 + w2 • e2⟫ =
      u0 * w0 * ⟪e0, e0⟫ + u1 * w1 * ⟪e1, e1⟫ + u2 * w2 * ⟪e2, e2⟫ +
      (u0 * w1 + u1 * w0) * ⟪e0, e1⟫ + (u0 * w2 + u2 * w0) * ⟪e0, e2⟫ +
      (u1 * w2 + u2 * w1) * ⟪e1, e2⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2]
  ring

/-- **Bridge.** A depth difference at a frame view `capView x w0 w1 w2 = w0 e0 + w1 e1 + w2 e2`, given the
frame coordinates `u` of `x i - x j`, is the explicit linear form in `(g, h)` used in `Cell1Leaves`. -/
theorem depth_of_coords {i j : Fin 7} {u0 u1 u2 : ℝ}
    (hu : x i - x j = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1)) (w0 w1 w2 : ℝ) :
    ⟪x i - x j, capView x w0 w1 w2⟫ =
      u0 * w0 * G00 x + u1 * w1 * G11 x + u2 * w2 * G22 x - (u0 * w1 + u1 * w0) * h01 x
        - (u0 * w2 + u2 * w0) * h02 x - (u1 * w2 + u2 * w1) * h12 x := by
  rw [hu, capView, inner_frame3_full]
  simp only [G00, G11, G22, h01, h02, h12]
  ring

