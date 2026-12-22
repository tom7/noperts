module

public import Minimality.Split16
public import Minimality.A11
public import Minimality.A20OrbitMirror
public import Minimality.B17S5W

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.H24K.SAT Minimality.LexCell Minimality.A584
open Minimality.T24.Sym Minimality.EdgeOrbit Minimality.T24 Minimality.Split16
  Minimality.T24.Corner Minimality.ChainAssembly Minimality.FootView012
  Minimality.Frame Minimality.TailK2Close Minimality.MidAssembly

namespace Minimality.Split16b

variable {x : Fin 7 → ℝ³}

/-! ### Cap rows from the domain -/

/-- (27): `N.(A + w B) > 0` at `N = x5 - x0`, from `RN7` and the quad relation. -/
theorem capB_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), x 5 - x 0⟫ := by
  obtain ⟨-, h7, -, -, -, -, -, h3, h4⟩ := hRN
  have e7 := C2CrownA.n7_V012_eq_bE9 F
  rw [h7] at e7
  have hk := F.neg 7 1 (by decide)
  have hz02 : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ = 0 := by
    rcases mul_eq_zero.1 e7.symm with h' | h'
    · exact absurd h' hk.ne
    · exact h'
  obtain ⟨hA, -, hM', -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have hu : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ =
      omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1) := by
    rw [← inner_sub_left, g00, g01, g11]
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero, inner_sub_left, inner_sub_right,
      inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  have hBw : Gm x 0 0 - Gm x 0 1 = omega3 x * (Gm x 1 1 - Gm x 0 1) := by linarith
  have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • C2E9.bE9 x := by
    rw [V012_eq, hBw, C2E9.bE9, capView]; module
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM'
  obtain ⟨h0, -, -⟩ := FootView012b.h012_026 F hMpos.ne'
  rw [h012_eq_def, div_eq_one_iff_eq hMpos.ne'] at h0
  rw [h012_eq_def, le_div_iff₀ hMpos] at h3
  rw [h012_eq_def, div_lt_one hMpos] at h4
  have sp : ∀ k : Fin 7, ⟪x k - x 0, V012 x⟫ = ⟪x k - x 1, V012 x⟫ - ⟪x 0 - x 1, V012 x⟫ := by
    intro k; rw [← inner_sub_left]; congr 1; abel
  have i3 : 0 ≤ ⟪x 3 - x 0, V012 x⟫ := by rw [sp]; linarith
  have i4 : ⟪x 4 - x 0, V012 x⟫ < 0 := by rw [sp]; linarith
  have e := congrArg (fun w => ⟪w, V012 x⟫) hM
  simp only [inner_add_left, real_inner_smul_left] at e
  have i5 : 0 < ⟪x 5 - x 0, V012 x⟫ := by
    have : 0 < t * ⟪x 5 - x 0, V012 x⟫ := by nlinarith [mul_pos hs (neg_pos.2 i4)]
    exact pos_of_mul_pos_right this ht.le
  rw [hV, real_inner_smul_right] at i5
  have i5' := pos_of_mul_pos_right i5 hA.le
  have : C2E9.bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp [C2E9.bE9, capView]
  rw [this] at i5'; rw [real_inner_comm]; exact i5'

/-- (28): `N.(A + w C) >= 0` from `A8.z0_le_of_r_le` at the mirror (`q <= 1` because `r > 1`). -/
theorem capC_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < oblX6 x 3) :
    0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), x 5 - x 0⟫ := by
  have hr' : 1 < Yf x 3 2 := by rw [A8.yf32_eq F]; exact hr
  obtain ⟨hq, -⟩ := A11.crown_data_of_rgt1 hCR hr'
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hr2 : Yf (x ∘ pi24) 3 2 ≤ 1 := by
    rw [A8.yf32_eq (sym24 F), A20Mirror.oblX6_pi24_3]
    have := (TailK1aClose.yf_obl F 3).2.1
    rw [← this]; exact hq
  have h := (A8.z0_le_of_r_le hCR' hr2).2
  rw [A20Mirror.omega3_pi24] at h
  have e : capView (x ∘ pi24) 1 (omega3 x) 0 = (x 0 - x 1) + omega3 x • (x 6 - x 1) := by
    simp [capView, pi24]
  rw [e] at h
  have h0 : (x ∘ pi24) 0 = x 0 := rfl
  have h4 : (x ∘ pi24) 4 = x 5 := rfl
  rw [h0, h4, ← sub_nonneg, ← inner_sub_left] at h
  rw [real_inner_comm]; exact h

/-- The hypotheses `h2B`, `h2C` of `z3_gt_z6` are discharged on the domain with `RN7`, `r > 1`. -/
theorem z3_gt_z6_of_dom (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hs : 0 < s) (ht : 0 < t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : 1 < oblX6 x 3) :
    ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  exact z3_gt_z6 F _ hC.1 hr.le (capB_pos F hCR.1 hRN hs ht hM) (capC_nonneg hCR hr)

/-! ### (4) `s < 1`, subregion `z4 > z6` -/

end Minimality.Split16b
