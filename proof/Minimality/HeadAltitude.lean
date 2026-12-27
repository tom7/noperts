module

public import Minimality.LexCell
public import MathlibSubset
public import Minimality.RimCellClosed
public import Minimality.TailR0Cells

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Type 24: the facet functions along vectors in the frame at vertex `1`

`facPhi`: the value along a combination of the axes (`inner_N_frame`).
-/

namespace Minimality.HeadAltitude

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.LexCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.T24.TailCerts Minimality.TailR0Cells

variable {x : Fin 7 → ℝ³}

/-! ### 1. Facet functionals in frame coordinates (`v = (v0, v1, v2)` along `x0-x1, x2-x1, x6-x1`) -/

/-- The facet value of `F.N t` along the frame vector `v`. -/
noncomputable def facPhi (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v0 v1 v2 : ℝ) : ℝ :=
  v0 * (F.f t (x 0) - F.f t (x 1)) + v1 * (F.f t (x 2) - F.f t (x 1)) +
    v2 * (F.f t (x 6) - F.f t (x 1))

theorem inner_N_frame (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v0 v1 v2 : ℝ) :
    ⟪F.N t, v0 • (x 0 - x 1) + v1 • (x 2 - x 1) + v2 • (x 6 - x 1)⟫ = facPhi F t v0 v1 v2 := by
  simp only [inner_add_right, inner_smul_right, F.inner_sub, facPhi]

theorem facPhi6 (F : S0xFac 9 s0x_S24 x) (v0 v1 v2 : ℝ) :
    (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * facPhi F 6 v0 v1 v2 = (-F.f 6 (x 1)) *
      ((-Yf x 5 1 * Yf x 3 2 + Yf x 5 2 * Yf x 3 1 - Yf x 5 2 + Yf x 3 2) * v0 +
        (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * v1 +
        (-Yf x 5 0 * Yf x 3 1 + Yf x 5 0 + Yf x 5 1 * Yf x 3 0 - Yf x 3 0) * v2) := by
  have ev3 := fac_eval_Yf F 6 3
  have ev5 := fac_eval_Yf F 6 5
  have z2 := F.zero 6 2 (by decide); have z3 := F.zero 6 3 (by decide)
  have z5 := F.zero 6 5 (by decide)
  rw [z2, z3] at ev3; rw [z2, z5] at ev5
  unfold facPhi; rw [z2]
  linear_combination (v0 * Yf x 5 2 - v2 * Yf x 5 0) * ev3 +
    (-v0 * Yf x 3 2 + v2 * Yf x 3 0) * ev5

/-- Positive scales of the facet identities (from `Facts`). -/
theorem scales_pos {s t : ℝ} (H : Facts (Yf x) s t) :
    0 < Yf x 5 2 ∧ 0 < Yf x 4 1 ∧ 0 < Yf x 3 0 ∧
      0 < Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2 ∧
      0 < Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0 ∧
      0 < Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0 := by
  have a1 := H.a1; have f1 := H.f1; have e1 := H.e1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] at a1 f1 e1
  refine ⟨H.p52, H.p41, H.p30, by linarith, by linarith, by linarith⟩

end Minimality.HeadAltitude
