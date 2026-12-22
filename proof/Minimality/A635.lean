module

public import Minimality.FootView126
public import Minimality.Wire60
public import Minimality.Res236K
public import Minimality.K3Common
public import Minimality.U36g

@[expose] public section

set_option autoImplicit false

/-!
# A635: exact general-G identities at `V126` on `Res236W` (Carbon A635, checked in Lean)

Notation: `G = Gm x`, `X = G11, Y = G22, i = -G01, j = -G02, k = -G12`, `M00 = X Y - k^2`,
`V126 = capView (0, Y+k, X+k)`, `P0 = capView (M00, iY+jk, ik+Xj)` (so `G P0 = det G * e0`).
-/

namespace Minimality.A635

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame

variable {x : Fin 7 → ℝ³}

/-! ### frame calculus -/

theorem inner_cap_cap (x : Fin 7 → ℝ³) (a b c a' b' c' : ℝ) :
    ⟪capView x a b c, capView x a' b' c'⟫ =
      a * (Gm x 0 0 * a' + Gm x 0 1 * b' + Gm x 0 2 * c') +
      b * (Gm x 0 1 * a' + Gm x 1 1 * b' + Gm x 1 2 * c') +
      c * (Gm x 0 2 * a' + Gm x 1 2 * b' + Gm x 2 2 * c') := by
  have g00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by simp [Gm, frameGram]
  have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by simp [Gm, frameGram]
  have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := by simp [Gm, frameGram]
  have g11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := by simp [Gm, frameGram]
  have g12 : ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 := by simp [Gm, frameGram]
  have g22 : ⟪x 6 - x 1, x 6 - x 1⟫ = Gm x 2 2 := by simp [Gm, frameGram]
  have g10 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [real_inner_comm]; exact g01
  have g20 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by rw [real_inner_comm]; exact g02
  have g21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm]; exact g12
  simp only [capView, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, g00, g01, g02, g11, g12, g22, g10, g20, g21]
  ring

/-- `foot vector = capView (-p, 1-q-lam, lam-r)`; i.e. `-footVec = (p, q-1+lam, r-lam)`. -/
theorem footVec_cap (F : S0xFac 9 s0x_S24 x) :
    footVec (x 2) (x 6) (x 3) = capView x (-oblX0 x 3) (1 - oblX2 x 3 - footLam (x 2) (x 6) (x 3))
      (footLam (x 2) (x 6) (x 3) - oblX6 x 3) := by
  have h3 := Res236K.hrep' F 3
  rw [footVec_eq]
  simp only [capView] at h3 ⊢
  linear_combination (norm := module) (-1 : ℝ) • h3

/-! ### pure real identities -/

/-! ### N2 and N4 at V126 -/

theorem p3_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 3 :=
  (M4.type24OfFac F).X0_pos (v := 3) (by decide)

/-! ### N3 and the K3 / Alt-B identities -/

/-- the depth pattern `(4, 5)` below `min 1 (h3)` (Alt-A, the residual). -/
def AltA (x : Fin 7 → ℝ³) : Prop :=
  h126 x 4 < min 1 (h126 x 3) ∧ h126 x 5 < min 1 (h126 x 3)

theorem det_Gm_pos (F : S0xFac 9 s0x_S24 x) : 0 < (Gm x).det := by
  have hE := frameE_det_ne_of_fac F
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b
    simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]
    ring
  rw [← hG, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_pos.2 hE

end Minimality.A635
