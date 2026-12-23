module

public import Minimality.Res236K
public import Minimality.Split16b
public import Minimality.Wire60
public import Minimality.A11
public import Minimality.G13Corner3

@[expose] public section

set_option autoImplicit false

/-!
# k3common: common K3 theorem for the Cell-1 residue and the crown (Astra A29 secs. 1-3)
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Kenobi
open Minimality.LexCell Minimality.B17 Minimality.H24K.SAT Minimality.Res236K
open Minimality.TailK2Close Minimality.T24.Corner

namespace Minimality.K3Common

variable {x : Fin 7 → ℝ³}

/-! ## Frame helper -/

/-! ## Exclusion `n4 > 0 > n8` (with `n7 > 0`, `alpha > 0`) -/

/-! ## `n2 > 0` forces `n4 < 0` -/

/-! ## `n7(Z) > 0` from a foot vector `W` (Astra (2)) -/

/-! ## `n0, n1 < 0` from `n5 < 0` -/

/-! ## The K3 views -/

/-! ## The six K3 rims -/

section Rims

end Rims

/-! ## The common K3 test -/

/-! ## Cell 1: `n7 > 0` from `Alt236` -/

/-! ## Crown: the common hypothesis (1) from `RN7` and the cap rows -/

/-- `RN7` tangent equality: `g + i = w (X + i)`, i.e. `A . u = B . u` for `u = A + w B`. -/
theorem rn7_R1 (F : S0xFac 9 s0x_S24 x) (hRN : G13Corner3Proof.RN7 x F) :
    ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ =
      omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) := by
  obtain ⟨-, h7, -⟩ := hRN
  have e7 := C2CrownA.n7_V012_eq_bE9 F
  rw [h7] at e7
  have hk := F.neg 7 1 (by decide)
  have hz02 : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ = 0 := by
    rcases mul_eq_zero.1 e7.symm with h' | h'
    · exact absurd h' hk.ne
    · exact h'
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have hu : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ =
      omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1) := by
    rw [← inner_sub_left, g00, g01, g11]
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero, inner_sub_left, inner_sub_right,
      inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  rw [g00, g01, g11] at hu
  linarith

/-- Abstract form of `chi >= 0` (vectors `A, B, C` spanning space, `N7`, `N0` with the stated inner products). -/
private theorem chi_abstract (A B C N7 N0 : ℝ³) (hind : ∀ v : ℝ³, ⟪A, v⟫ = 0 → ⟪B, v⟫ = 0 → ⟪C, v⟫ = 0 → v = 0)
    (κ ω c0 : ℝ) (hκ : 0 < κ) (hc0 : 0 < c0)
    (nA : ⟪N7, A⟫ = κ * (-ω)) (nB : ⟪N7, B⟫ = κ) (nC : ⟪N7, C⟫ = κ)
    (z0A : ⟪N0, A⟫ = 0) (z0B : ⟪N0, B⟫ = 0) (z0C : ⟪N0, C⟫ = -c0)
    (hR1 : ⟪A, A⟫ - ⟪A, B⟫ = ω * (⟪B, B⟫ - ⟪A, B⟫)) (hm : 0 < ⟪B, B⟫ - ⟪A, B⟫)
    (h70 : 0 ≤ ⟪N7, -N0⟫) :
    0 ≤ ⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫ := by
  have hN0 : N0 ≠ 0 := by
    intro h0; rw [h0] at z0C; simp at z0C; linarith
  have hNN : 0 < ⟪N0, N0⟫ := real_inner_self_pos.2 hN0
  have cAB := real_inner_comm A B
  have cAC := real_inner_comm A C
  have cBC := real_inner_comm B C
  have hv : (⟪B, B⟫ - ⟪A, B⟫) • N7 - κ • (B - A) -
      ((κ * (⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫)) / c0) • (-N0) = 0 := by
    apply hind
    · simp only [inner_sub_right, real_inner_smul_right, inner_neg_right]
      rw [← real_inner_comm A N7, ← real_inner_comm A N0, nA, z0A]
      linear_combination κ * hR1
    · simp only [inner_sub_right, real_inner_smul_right, inner_neg_right]
      rw [← real_inner_comm B N7, ← real_inner_comm B N0, nB, z0B, cAB]
      ring
    · simp only [inner_sub_right, real_inner_smul_right, inner_neg_right]
      rw [← real_inner_comm C N7, ← real_inner_comm C N0, nC, z0C, cAC, cBC]
      field_simp
      ring
  have e := congrArg (fun v => ⟪v, -N0⟫) hv
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at e
  have e0 : ⟪B, -N0⟫ = 0 := by rw [inner_neg_right, ← real_inner_comm B N0, z0B, neg_zero]
  have e1 : ⟪A, -N0⟫ = 0 := by rw [inner_neg_right, ← real_inner_comm A N0, z0A, neg_zero]
  have e2 : ⟪-N0, -N0⟫ = ⟪N0, N0⟫ := by rw [inner_neg_left, inner_neg_right, neg_neg]
  rw [e0, e1, e2] at e
  by_contra hχ
  push Not at hχ
  have hlt : (κ * (⟪B, B⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪A, C⟫)) / c0 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hκ hχ) hc0
  nlinarith [mul_neg_of_neg_of_pos hlt hNN, mul_nonneg hm.le h70]

theorem rn7_chi (F : S0xFac 9 s0x_S24 x) (hRN : G13Corner3Proof.RN7 x F)
    (hR1 : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ =
      omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫))
    (hm : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) :
    0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 0 - x 1, x 6 - x 1⟫ := by
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  obtain ⟨nA, nB, nC⟩ := n7_ABC F
  have a : x 0 - x 1 = capView x 1 0 0 := by simp [capView]
  have b : x 2 - x 1 = capView x 0 1 0 := by simp [capView]
  have c : x 6 - x 1 = capView x 0 0 1 := by simp [capView]
  have z0A : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [a, inner_cap0]; ring
  have z0B : ⟪F.N 0, x 2 - x 1⟫ = 0 := by rw [b, inner_cap0]; ring
  have z0C : ⟪F.N 0, x 6 - x 1⟫ = -(-F.f 0 (x 6)) := by rw [c, inner_cap0]; ring
  have hf6 := F.neg 0 6 (by decide)
  exact chi_abstract (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (F.N 7) (F.N 0)
    (fun v h0 h1 h2 => eq_zero_of_inner3 (det3_e026_ne F) h0 h1 h2) (-F.f 7 (x 1)) (omega3 x)
    (-F.f 0 (x 6)) hκ (by linarith) (by rw [nA]) nB nC z0A z0B z0C hR1 hm hRN.2.2.1

/-! ## Fourth key `N5 ∩ N6` (Astra A29 sec. 3) -/

/-! ## Crown K1 four-rim closer (Astra A29 sec. 2) -/

end Minimality.K3Common
