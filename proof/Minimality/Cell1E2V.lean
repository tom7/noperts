import Minimality.Cell1Lev6
import Minimality.HeadMirrorMid

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24
  Minimality.Cell1Wire Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP
  Minimality.Cell1Lev Minimality.Cell1Lev6

namespace Minimality.Cell1E2V

variable {x : Fin 7 → ℝ³}

/-- the axle view `x5 - x0`, pushed into the interior of facets `025`, `0345` by `eps (x1 - x0)` -/
noncomputable def vE (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := (x 5 - x 0) + ε • (x 1 - x 0)

theorem inner_vE (y : ℝ³) (ε : ℝ) : ⟪y, vE x ε⟫ = ⟪y, x 5 - x 0⟫ + ε * ⟪y, x 1 - x 0⟫ := by
  simp only [vE, inner_add_right, real_inner_smul_right]

/-! ### Facet values -/

theorem fE (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (ε : ℝ) :
    ⟪F.N t, vE x ε⟫ = (F.f t (x 5) - F.f t (x 0)) + ε * (F.f t (x 1) - F.f t (x 0)) := by
  rw [inner_vE, ← F.hN t (x 5) (x 0), ← F.hN t (x 1) (x 0)]

theorem fac5 (F : S0xFac 9 s0x_S24 x) (hd : oblX0 x 5 < 1) : 0 < F.f 5 (x 5) - F.f 5 (x 0) := by
  have e := T24.M4.fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have h0 := F.neg 5 0 (by decide)
  nlinarith [mul_pos (sub_pos.2 hd) (neg_pos.2 h0)]

theorem fac6 (F : S0xFac 9 s0x_S24 x) : 0 < F.f 6 (x 5) - F.f 6 (x 0) := by
  have h0 := F.neg 6 0 (by decide)
  rw [F.zero 6 5 (by decide)]; linarith

theorem fac7 (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x) (hd : oblX0 x 5 < 1) :
    0 < F.f 7 (x 5) - F.f 7 (x 0) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hs : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have e3 := T24.M4.fac_eval F 7 3
  have e5 := T24.M4.fac_eval F 7 5
  have q := T24.M4.eq3 F
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
  have k : (F.f 7 (x 0) - F.f 7 (x 1)) = F.f 7 (x 1) * omega3 x := by
    have : oblX0 x 3 * ((F.f 7 (x 0) - F.f 7 (x 1)) - F.f 7 (x 1) * omega3 x) = 0 := by
      linear_combination (-1) * e3 + F.f 7 (x 1) * q
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have key : F.f 7 (x 5) - F.f 7 (x 0) =
      -F.f 7 (x 1) * ((oblX2 x 5 + oblX6 x 5) + omega3 x * (1 - oblX0 x 5)) := by
    rw [e5]; linear_combination (-(1 - oblX0 x 5)) * k
  rw [key]
  exact mul_pos (neg_pos.2 hs) (by nlinarith [mul_pos ho (sub_pos.2 hd)])

/-! ### The `pi24` mirror: axle view `x4 - x0` -/

end Minimality.Cell1E2V
