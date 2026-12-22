import Minimality.Cell1E9EP
import Minimality.SideA
import Minimality.Cell1E5T6
import Minimality.Type24SplitFamily
import Minimality.Type24HoleAtlas

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24
  Minimality.Cell1Wire Minimality.Cell1E5T Minimality.Cell1E9EP

namespace Minimality.Cell1E9EP3

variable {x : Fin 7 → ℝ³}

/-- `z* = F1a / Dd` -/
noncomputable def Zs (x : Fin 7 → ℝ³) : ℝ := F1a x / Dd x
/-- the view tilted up in `z`: `(1, o3 - z*, z* + eps)` -/
noncomputable def Wt (x : Fin 7 → ℝ³) (ε : ℝ) : ℝ³ := capView x 1 (omega3 x - Zs x) (Zs x + ε)

/-! ### facet formulas -/

theorem n0_W (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (h2 : 0 < w2) :
    ⟪F.N 0, capView x w0 w1 w2⟫ < 0 := by
  rw [T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  nlinarith [mul_pos h2 (neg_pos.2 (F.neg 0 6 (by decide)))]

theorem n5_W (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (h0 : 0 < w0) :
    ⟪F.N 5, capView x w0 w1 w2⟫ < 0 := by
  rw [T24.Belt.inner_cap, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  nlinarith [mul_pos h0 (neg_pos.2 (F.neg 5 0 (by decide)))]

theorem n7_W (F : S0xFac 9 s0x_S24 x) (w1 w2 : ℝ) :
    ⟪F.N 7, capView x 1 w1 w2⟫ = (-F.f 7 (x 1)) * (w1 + w2 - omega3 x) := by
  have := T24.Belt.f7_rel F
  rw [T24.Belt.inner_cap, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  linear_combination this

/-- context facts on a `CbarIn` point -/
theorem ctx (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) :
    0 < omega3 x ∧ 0 < oblX2 x 4 ∧ 0 < oblX0 x 3 ∧ 0 < oblX0 x 4 + oblX6 x 4 - 1 ∧
      oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x ∧
      oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := T24.M4.type24OfFac F
  have ho3 : 0 < omega3 x := hC.1
  have ho4 : 0 < omega4 x := hC.2.1
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hp3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; field_simp
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by rw [← hw4]; exact mul_pos ho4 hb
  have h236 : oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x := by
    have ev := T24.M4.fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have := F.neg 7 4 (by decide)
    have := F.neg 7 1 (by decide)
    have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + oblX0 x 4 * omega3 x - oblX2 x 4 - oblX6 x 4) := by
      rw [ev]; ring
    nlinarith
  exact ⟨ho3, hb, hp3, hac, h236, hw⟩

def rim5 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def U5 : Finset (Fin 9) := {3, 6, 7, 8}

def U4 : Finset (Fin 9) := {3, 4, 6, 7, 8}

theorem z20 (hD : 0 < Dd x) : ⟪x 0 - x 2, Wt x 0⟫ = 0 ∧ ∀ ε, ⟪x 0 - x 2, Wt x ε⟫ = ε * (h12 x - h02 x) := by
  have hZ' : Zs x * Dd x = F1a x := div_mul_cancel₀ _ hD.ne'
  have hu02 : x 0 - x 2 = (1:ℝ) • (x 0 - x 1) + (-1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have z02 : ∀ ε, ⟪x 0 - x 2, Wt x ε⟫ = ε * (h12 x - h02 x) := fun ε => by
    unfold Wt; rw [depth_of_coords hu02]
    unfold F1a Dd at hZ'; linear_combination hZ'
  exact ⟨by rw [z02]; ring, z02⟩

/-! ### Target 2 -/

end Minimality.Cell1E9EP3
