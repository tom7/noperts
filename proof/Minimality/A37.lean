module

public import MathlibSubset
public import Minimality.A33Sec3

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3

namespace Minimality.A37

variable {x : Fin 7 → ℝ³}

/-! ## (1) `R5 >= 1` is `H <= -mu`, and `-w < H` -/

/-! ## the named shape regions -/

def HighMix (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 < 1 ∧ t ≤ 1 ∧ Yf x 3 0 < Yf x 5 0 ∧ Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 ∧
  Kc F < Lc F ∧ 0 ≤ Kc F ∧ gI x ≤ gK x ∧
  0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∧
  (Yf x 5 0 - Yf x 3 0) + omega4 x * (Yf x 3 1 - Yf x 5 1) ≤ Yf x 3 2 - Yf x 5 2

def HighT (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 < 1 ∧ 1 ≤ t ∧ Yf x 3 0 < Yf x 5 0 ∧ Yf x 5 1 < Yf x 3 1 ∧ Yf x 5 2 < Yf x 3 2 ∧
  Yf x 4 0 < 1 ∧ Kc F < Lc F ∧ 0 ≤ Kc F ∧ gI x ≤ gK x ∧
  Yf x 4 1 + Yf x 4 2 * Kc F ≤ (1 - Yf x 4 0) * Lc F ∧
  (1 < t → Yf x 4 1 + Yf x 4 2 * Kc F < (1 - Yf x 4 0) * Lc F) ∧
  (t = 1 → (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
    (0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫))

def HighQ1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ 1 ≤ Yf x 5 0 ∧ ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 ∧
  Kc F < 0 ∧ 0 < Lc F ∧ gI x ≤ gK x ∧
  ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 ∧
  (Yf x 5 0 = 1 → gI x = 0 ∧ gJ x = 0 ∧ Yf x 5 2 * gY x = Yf x 5 1 * gK x) ∧
  (t ≤ 1 → (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0) ∨
    (0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ Yf x 3 0 < Yf x 5 0 ∧ 0 < ⟪x 2 - x 1, x 3 - x 5⟫))

/-! ## common inputs -/

private theorem vol3_self (a b : ℝ³) : vol3 a b a = 0 := by
  simp only [vol3]; ring

section common
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}

theorem obl6_zero : oblX6 x 0 = 0 := by
  unfold oblX6; rw [vol3_self]; simp

include F

theorem l_mul_b :
    omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
  obtain ⟨b3, b4, b5⟩ := (yf_obl F 4)
  have hb : 0 < oblX2 x 4 := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  rw [b3, b4, b5]; unfold omega4; field_simp

theorem rd_pf_yf : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
  have := rd_pf_pos F
  rw [(yf_obl F 3).1, (yf_obl F 3).2.2, (yf_obl F 5).1, (yf_obl F 5).2.2]; exact this

theorem n2M :
    Yf x 5 2 * (Yf x 4 0 - 1 + Yf x 4 1) < (Yf x 5 0 + Yf x 5 1 - 1) * Yf x 4 2 := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have e4 := f_expand F 2 4
  have e5 := f_expand F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4 e5
  rw [F.zero 2 5 (by decide)] at e5
  have n4 := F.neg 2 4 (by decide)
  have n1 := F.neg 2 1 (by decide)
  have key : Yf x 5 2 * F.f 2 (x 4) = (-F.f 2 (x 1)) *
      (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    linear_combination Yf x 5 2 * e4 - Yf x 4 2 * e5
  have h1 : Yf x 5 2 * F.f 2 (x 4) < 0 := mul_neg_of_pos_of_neg hf n4
  rw [key] at h1
  have := neg_of_mul_neg_right h1 (neg_pos.2 n1).le
  linarith

theorem hR_q1 (hq1 : Yf x 3 1 = 1) :
    x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
  have hwp := w_mul_p F
  have hr_eq : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
  rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1, hr_eq]; module

private theorem hN_eq : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
    Yf x 5 2 • (x 6 - x 1) := by
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module

theorem N_dot_A : ⟪x 5 - x 0, x 0 - x 1⟫ =
    (Yf x 5 0 - 1) * gG x - Yf x 5 1 * gI x - Yf x 5 2 * gJ x := by
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  rw [hN_eq F]
  simp only [inner_add_left, real_inner_smul_left, c1, c2, gG, gI, gJ]; ring

theorem N_dot_C : ⟪x 5 - x 0, x 6 - x 1⟫ =
    (Yf x 5 0 - 1) * (-gJ x) + Yf x 5 1 * (-gK x) + Yf x 5 2 * gY x := by
  rw [hN_eq F]
  simp only [inner_add_left, real_inner_smul_left, gY, gJ, gK]; ring

end common

end Minimality.A37
