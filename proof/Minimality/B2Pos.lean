module

public import Minimality.NSCrown2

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
open Minimality.NSCrown Minimality.V025N7 Minimality.NSCrown2

namespace Minimality.B2Pos

variable {x : Fin 7 → ℝ³}

/-! ## (A) the two new rims `0-2-6-3-5` and `0-2-6-4-3-5` -/

def b2Rim5 : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
def b2Rim6 : ZMod 6 → Fin 7 := ![0, 2, 6, 4, 3, 5]
private theorem b2Rim5_inj : Function.Injective b2Rim5 := by decide
private theorem b2Rim6_inj : Function.Injective b2Rim6 := by decide
private theorem b2Rim5_cyc : S0xCycUD s0x_S24 b2Rim5 {2, 6, 7} {0, 3, 5, 8} := by decide +kernel
private theorem b2Rim6_cyc : S0xCycUD s0x_S24 b2Rim6 {2, 6, 7, 8} {0, 3, 4, 5} := by decide +kernel

theorem b2Rim5_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f2 : FU F b d e 2) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g0 : FD F b d e 0) (g3 : FD F b d e 3) (g5 : FD F b d e 5) (g8 : FD F b d e 8)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x b d e (b2Rim5 (p.1 : ℕ)) (b2Rim5 (p.2 : ℕ)))
    (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  refine gen_closer F b2Rim5 (by norm_num) b2Rim5_inj _ _ b2Rim5_cyc b d e ?_ ?_ prs h hok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption

theorem b2Rim6_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f2 : FU F b d e 2) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x b d e (b2Rim6 (p.1 : ℕ)) (b2Rim6 (p.2 : ℕ)))
    (hok : pairsRU 6 prs = true) : Gen.LexAny F := by
  refine gen_closer F b2Rim6 (by norm_num) b2Rim6_inj _ _ b2Rim6_cyc b d e ?_ ?_ prs h hok
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption

example : pairsRU 5 [(0, 1), (1, 2), (2, 3)] = true := by decide
example : pairsRU 5 [(2, 1), (1, 0), (0, 4)] = true := by decide
example : pairsRU 6 [(0, 1), (1, 2), (2, 3), (3, 4)] = true := by decide
example : pairsRU 6 [(0, 1), (1, 2), (2, 3), (5, 4), (0, 5)] = true := by decide
example : pairsRU 6 [(2, 1), (1, 0), (0, 5), (3, 4)] = true := by decide
example : pairsRU 6 [(2, 1), (1, 0), (0, 5), (5, 4)] = true := by decide
example : pairsRU 4 [(0, 1), (1, 2)] = true := by decide
example : pairsRU 5 [(0, 1), (1, 2), (2, 3)] = true := by decide
example : pairsRU 4 [(2, 1), (1, 0)] = true := by decide
example : pairsRU 5 [(2, 1), (1, 0), (0, 4)] = true := by decide
example : pairsRU 4 [(2, 1), (1, 0), (0, 3)] = true := by decide
example : pairsRU 5 [(0, 1), (4, 0), (3, 2)] = true := by decide
example : pairsRU 5 [(0, 1), (4, 0), (1, 2)] = true := by decide

/-! ## (B) Gram algebra in the oblique frame at `x1` -/

theorem b2_inner_obl (x : Fin 7 → ℝ³) (p q r p' q' r' : ℝ) :
    ⟪p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1),
      p' • (x 0 - x 1) + q' • (x 2 - x 1) + r' • (x 6 - x 1)⟫ =
    p * p' * Gm x 0 0 + (p * q' + q * p') * Gm x 0 1 + (p * r' + r * p') * Gm x 0 2 +
      q * q' * Gm x 1 1 + (q * r' + r * q') * Gm x 1 2 + r * r' * Gm x 2 2 := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := rfl
  rw [g00, g01, g02, g11, g12, g22]
  have c02 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c06 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c26 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c02, c06, c26]
  ring

theorem g00_eq {F : S0xFac 9 s0x_S24 x} (hRN : G13Corner3Proof.RN7 x F) :
    Gm x 0 0 = omega3 x * Gm x 1 1 + (1 - omega3 x) * Gm x 0 1 := by
  have h := rn7_B F hRN
  unfold A025 B025 at h
  linear_combination h

theorem hN5 (F : S0xFac 9 s0x_S24 x) :
    x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
  have := hxY F 5
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module

/-- `N . u > 0` in Gram form: `m Q > j + w k`, where `Q = w X + G01` (`= wX - i`). -/
private theorem m_core {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) :
    0 < o5_of x * (omega3 x * Gm x 1 1 + Gm x 0 1) + Gm x 0 2 + omega3 x * Gm x 1 2 := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hB := Split16b.capB_pos F hCR.1 hRN hs ht hM
  have hu : (x 0 - x 1) + omega3 x • (x 2 - x 1) =
      (1 : ℝ) • (x 0 - x 1) + omega3 x • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  rw [hu, hN5 F, b2_inner_obl] at hB
  have ho := yf52_mul_o5 F
  have hf := yf52_pos' F
  have h00 := g00_eq hRN
  have key : 0 < Yf x 5 2 * (o5_of x * (omega3 x * Gm x 1 1 + Gm x 0 1) + Gm x 0 2 + omega3 x * Gm x 1 2) := by
    have : (1 : ℝ) * (Yf x 5 0 - 1) * Gm x 0 0 + (1 * Yf x 5 1 + omega3 x * (Yf x 5 0 - 1)) * Gm x 0 1 +
      (1 * Yf x 5 2 + 0 * (Yf x 5 0 - 1)) * Gm x 0 2 + omega3 x * Yf x 5 1 * Gm x 1 1 +
      (omega3 x * Yf x 5 2 + 0 * Yf x 5 1) * Gm x 1 2 + 0 * Yf x 5 2 * Gm x 2 2 =
      Yf x 5 2 * (o5_of x * (omega3 x * Gm x 1 1 + Gm x 0 1) + Gm x 0 2 + omega3 x * Gm x 1 2) := by
      rw [h00]
      linear_combination (omega3 x * Gm x 1 1 + Gm x 0 1) * (-ho)
    linarith
  exact pos_of_mul_pos_right key hf.le

private theorem hm_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) : 0 < o5_of x * A025 x + delta012 x := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hw : 0 < omega3 x := hC.1
  have ho5 : 0 < o5_of x := by rw [o5_eq_omega5 F]; exact hC.2.2.1
  have H := m_core hCR hRN
  have hO := hCR.1
  have h1 : Gm x 0 1 ≤ 0 := hO.1
  have h2 : Gm x 0 2 ≤ 0 := hO.2.1
  have h3 : Gm x 1 2 ≤ 0 := hO.2.2
  unfold A025 delta012
  by_contra hn
  push Not at hn
  have e1 : o5_of x * Gm x 1 1 ≤ -Gm x 1 2 + o5_of x * Gm x 0 1 - Gm x 0 2 := by nlinarith only [h2, hn]
  have e2 : omega3 x * (o5_of x * Gm x 1 1) ≤ omega3 x * (-Gm x 1 2 + o5_of x * Gm x 0 1 - Gm x 0 2) :=
    mul_le_mul_of_nonneg_left e1 hw.le
  nlinarith only [mul_nonneg ho5.le (neg_nonneg.2 h1), mul_nonneg hw.le (neg_nonneg.2 h3),
    mul_nonneg hw.le (mul_nonneg ho5.le (neg_nonneg.2 h1)), mul_nonneg hw.le (neg_nonneg.2 h2), H,
    h2, e2, ho5, h1, hw, hn]


/-! ## (C) `rho17`, `P17` on the crown -/

private theorem z17_eq {F : S0xFac 9 s0x_S24 x} (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) :
    Z17 x = omega3 x * Gm x 1 1 + Gm x 0 1 := by
  obtain ⟨hA, -, -, -⟩ := v012_pos_of_ob1 F hO
  have h00 := g00_eq hRN
  unfold Z17 A025
  rw [div_eq_iff hA.ne', h00]; ring

private theorem t17_eq {F : S0xFac 9 s0x_S24 x} (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) :
    T17 x = omega3 x := by
  obtain ⟨hA, -, -, -⟩ := v012_pos_of_ob1 F hO
  unfold T17
  rw [div_eq_iff (by unfold A025; exact hA.ne')]
  exact rn7_B F hRN

theorem qw_pos {F : S0xFac 9 s0x_S24 x} (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) :
    0 < omega3 x * Gm x 1 1 + Gm x 0 1 := by
  rw [← z17_eq hO hRN]
  obtain ⟨hA, -, hM, -⟩ := v012_pos_of_ob1 F hO
  unfold Z17 A025
  exact div_pos hM hA

theorem b2_rho_eq {F : S0xFac 9 s0x_S24 x} (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) :
    rho17 x = (-Gm x 0 2 + omega3 x * (-Gm x 1 2)) / (omega3 x * Gm x 1 1 + Gm x 0 1) := by
  unfold rho17
  rw [t17_eq hO hRN, z17_eq hO hRN]

theorem rho_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) : 0 ≤ rho17 x := by
  have hO := hCR.1
  have hw := w_pos hCR
  rw [b2_rho_eq hO hRN]
  apply div_nonneg _ (qw_pos hO hRN).le
  have h2 : Gm x 0 2 ≤ 0 := hO.2.1
  have h3 : Gm x 1 2 ≤ 0 := hO.2.2
  linarith only [neg_nonneg.2 h2, mul_nonneg hw.le (neg_nonneg.2 h3), h2, hw, h3]

private theorem rho_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) : rho17 x < o5_of x := by
  have hO := hCR.1
  rw [b2_rho_eq hO hRN, div_lt_iff₀ (qw_pos hO hRN)]
  have := m_core hCR hRN
  nlinarith

theorem rho_r {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) :
    Yf x 3 2 * rho17 x ≤ Yf x 3 0 + Yf x 3 1 - 1 := by
  have hO := hCR.1
  obtain ⟨hq, -, -, hA, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have hT := hT_row F hA.2.1
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hQ := qw_pos hO hRN
  have h00 := g00_eq hRN
  rw [b2_rho_eq hO hRN, ← mul_div_assoc, div_le_iff₀ hQ, y30, y31, y32]
  rw [h00] at hT
  linarith only [hT]

theorem P_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) : 0 < P17 x := by
  have hO := hCR.1
  unfold P17
  apply div_pos (mul_pos (sub_pos.2 (rho_lt hCR hRN)) (by rw [z17_eq hO hRN]; exact qw_pos hO hRN))
  rw [t17_eq hO hRN]; linarith [w_pos hCR]

private theorem zlin (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (v : Fin 7) :
    ⟪x v - x 0, Wn x⟫ = (Yf x v 0 + Yf x v 1 - 1) * P17 x + Yf x v 2 * S17 x := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  exact depth_lin F (yf52_pos' F).ne' hA.ne' hAB.ne' hM.ne' v


/-! ## (D) depth facts and facet signs at `Wn` -/

theorem b2_w_depth {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) :
    ⟪x 0, Wn x⟫ = ⟪x 2, Wn x⟫ ∧ ⟪x 0, Wn x⟫ < ⟪x 5, Wn x⟫ ∧ ⟪x 0, Wn x⟫ < ⟪x 3, Wn x⟫ ∧
      ⟪x 6, Wn x⟫ < ⟪x 3, Wn x⟫ := by
  have hO := hCR.1
  obtain ⟨d0, d2, d6, d3, d4, d5⟩ := depth_all F hO
  have hP := P_pos hCR hRN
  have hR := R17_pos F hO
  have hρ0 := rho_nonneg hCR hRN
  have hρm := rho_lt hCR hRN
  have hρr := rho_r hCR hRN hr
  have hr1 := yf32_pos' F
  have hf := yf52_pos' F
  have hrq : Yf x 3 2 * Q17 x = Yf x 3 0 + Yf x 3 1 - 1 := by
    unfold Q17; field_simp
  have hQρ : rho17 x ≤ Q17 x := by
    by_contra h
    push Not at h
    linarith only [mul_lt_mul_of_pos_left h hr1, hρr, hrq, h, hr1]
  rw [inner_sub_left] at d0 d2 d6 d3 d5
  have e30 : 0 < ⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫ := by
    rw [d3]
    exact mul_pos hr1 (by linarith only [mul_nonneg (sub_nonneg.2 hQρ) hP.le, hR, hQρ, hP])
  have e50 : 0 < ⟪x 5, Wn x⟫ - ⟪x 0, Wn x⟫ := by
    rw [d5]
    exact mul_pos hf (by linarith only [mul_pos (sub_pos.2 hρm) hP, hR, hρm, hP])
  have hr2 : 0 < Yf x 3 2 - 1 := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hS : S17 x = R17 x - rho17 x * P17 x := rfl
  have e : ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ =
      (Yf x 3 2 - 1) * R17 x + (Yf x 3 2 * (Q17 x - rho17 x) + rho17 x + 1) * P17 x := by
    have : ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ = (⟪x 3, Wn x⟫ - ⟪x 0, Wn x⟫) - (⟪x 6, Wn x⟫ - ⟪x 0, Wn x⟫) := by ring
    rw [this, d3]
    have h60 : ⟪x 6, Wn x⟫ - ⟪x 0, Wn x⟫ = S17 x - P17 x := by linarith
    rw [h60, hS]; ring
  have : 0 < ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ := by
    rw [e]
    linarith only [mul_pos hr2 hR, mul_nonneg (mul_nonneg hr1.le (sub_nonneg.2 hQρ)) hP.le,
      mul_nonneg hρ0 hP.le, hP, hr2, hR, hr1, hQρ, hρ0]
  linarith

theorem rows_alg2 (a b c g k p q r w d e f : ℝ) (hp : 0 < p) (hr : 1 < r) (hq : q ≤ 1) (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hb : b ≤ 0) (hk : k ≤ 0) (hc : 0 < c) (hD : w * (c - b) ≤ a - b)
    (hT : 0 ≤ p * (a + w * b) + (q - 1) * (b + w * c) + r * (g + w * k))
    (hf : 0 < f) (hwd : 0 < w * d - e - f + 1) (hrd : 0 < r * d - p * f) :
    d * (b - a) + (e - 1) * (c - b) + f * (k - g) < 0 := by
  have hA : 0 < c - b := by linarith
  have hD' : 0 ≤ a - b - w * (c - b) := by linarith
  have hQe : r * (c - b) - (p + q - 1) * (b + w * c) =
      (1 - q) * (1 + w) * c + (r + p + q - 1) * (-b) := by linear_combination (-c) * hwp
  have hQ : 0 ≤ r * (c - b) - (p + q - 1) * (b + w * c) := by
    rw [hQe]
    have h1 : 0 ≤ (1 - q) * (1 + w) * c := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc.le
    have h2 : 0 ≤ (r + p + q - 1) * (-b) := mul_nonneg (by nlinarith only [hp, hwp, hw, hb]) (by linarith only [hp, hwp, hw, hb])
    linarith
  have hkk : 0 ≤ r * (1 + w) * (-k) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hX : r * ((k - g) - (c - b)) ≤ p * (a - b - w * (c - b)) := by linarith only [hT, hQ, hkk]
  have hrG : r * (d * (b - a) + (e - 1) * (c - b) + f * (k - g)) < 0 := by
    have e1 : r * (d * (b - a) + (e - 1) * (c - b) + f * (k - g)) =
        -((r * d - p * f) * (a - b - w * (c - b))) - r * (w * d - e - f + 1) * (c - b)
        - f * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) := by
      ring
    have t1 : 0 ≤ (r * d - p * f) * (a - b - w * (c - b)) := mul_nonneg hrd.le hD'
    have t2 : 0 < r * (w * d - e - f + 1) * (c - b) := mul_pos (mul_pos (by linarith) hwd) hA
    have t3 : 0 ≤ f * (p * (a - b - w * (c - b)) - r * ((k - g) - (c - b))) :=
      mul_nonneg hf.le (by linarith)
    rw [e1]; linarith
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r) hn, hr, hrG, hn]

theorem e_row52 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 ≤ 1)
    (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1)
    (h23 : ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) :
    ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hw := omega3_pos_of_r F hr
  have hwp := omega3_mul_X0 F
  have hb : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hc : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have h0 : x 2 = x 1 := sub_eq_zero.1 h
    have z := F.zero 1 1 (by decide)
    have n := F.neg 1 2 (by decide)
    rw [h0] at n; linarith
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have r3 := Minimality.Cell2LC.hrep x F 3
  have r5 := Minimality.Cell2LC.hrep x F 5
  have hD' : omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) ≤
      ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simpa [Gm, frameGram] using hD
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  have hE : x 2 - x 0 = e2 - e0 := by simp only [he0, he2]; abel
  have hT : 0 ≤ oblX0 x 3 * (⟪e0, e0⟫ + omega3 x * ⟪e0, e2⟫) +
      (oblX2 x 3 - 1) * (⟪e0, e2⟫ + omega3 x * ⟪e2, e2⟫) +
      oblX6 x 3 * (⟪e0, e6⟫ + omega3 x * ⟪e2, e6⟫) := by
    have h1 : ⟪x 3 - x 2, bE9 x⟫ = ⟪x 3 - x 1, bE9 x⟫ - ⟪e2, bE9 x⟫ := by
      rw [← inner_sub_left]; congr 1; simp only [he2]; abel
    have h2 : 0 ≤ ⟪x 3 - x 2, bE9 x⟫ := by rw [inner_sub_left]; linarith
    rw [h1, r3, eb] at h2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      c02, c06, c26] at h2
    linarith
  have z52 : ⟪x 5, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫ =
      oblX0 x 5 * (⟪e0, e2⟫ - ⟪e0, e0⟫) + (oblX2 x 5 - 1) * (⟪e2, e2⟫ - ⟪e0, e2⟫) +
        oblX6 x 5 * (⟪e2, e6⟫ - ⟪e0, e6⟫) := by
    rw [← inner_sub_left, show x 5 - x 2 = (oblX0 x 5 • e0 + oblX2 x 5 • e2 + oblX6 x 5 • e6) - e2 by
      rw [← r5]; simp only [he2]; abel, hE]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, c02, c06, c26]
    ring
  have := rows_alg2 ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
    (omega3 x) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hp hr hq hw hwp hb hk hc hD' hT hf (wd_pos F) (rd_pf_pos F)
  linarith [this]

private theorem sc_of (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {t : Fin 9} (h : ⟪F.N t, -V025 x⟫ < 0) :
    ⟪F.N t, Wn x⟫ < 0 := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos (yf52_pos' F) hAB)
  rw [inner_Wn F t]; exact mul_neg_of_pos_of_neg hc0 h

private theorem sp_of (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {t : Fin 9} (h : 0 < ⟪F.N t, -V025 x⟫) :
    0 < ⟪F.N t, Wn x⟫ := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos (yf52_pos' F) hAB)
  rw [inner_Wn F t]; exact mul_pos hc0 h

theorem b2_w_signs {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) :
    0 < ⟪F.N 7, Wn x⟫ ∧ ⟪F.N 4, Wn x⟫ < 0 ∧ ⟪F.N 1, Wn x⟫ < 0 ∧ 0 < ⟪F.N 6, Wn x⟫ ∧
      ⟪F.N 0, Wn x⟫ < 0 ∧ ⟪F.N 5, Wn x⟫ < 0 ∧ ⟪F.N 2, Wn x⟫ = 0 := by
  have hO := hCR.1
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hchi := chi_pos hCR hRN hr
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hw := w_pos hCR
  have hRB := rn7_B F hRN
  have hH : 0 < H025 x := by
    rw [H025_eq, hRB]
    linarith only [mul_pos (by linarith : (0 : ℝ) < 1 + omega3 x) hchi, hw, hchi]
  have hm := hm_pos hCR hRN
  obtain ⟨hq, -, -, hA', -⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hD : omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ Gm x 0 0 - Gm x 0 1 := by
    unfold A025 B025 at hRB; linarith
  have hz := e_row52 F hO hr' hq' hD hA'.2.1
  refine ⟨sp_of F hO (n7_W_pos F hH), sc_of F hO (n4_W_neg F hC hH hAB), sc_of F hO (n1_W_neg F hC hH hAB),
    sp_of F hO (n6_W_pos F hz), sc_of F hO (n0_W_neg F hAB), sc_of F hO (n5_W_neg F hm), ?_⟩
  rw [inner_Wn F 2, n2_V025_zero F, mul_zero]

/-! ## (E) the sign of `n3` at `Wn` equals the sign of `b2` -/

private theorem n3W_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, Wn x⟫ = (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (-(F.f 3 (x 2)) * ⟪x 5 - x 0, x 2 - x 0⟫) := by
  rw [inner_Wn F 3, inner_neg_right, C2Tie.n3_V025_eq F]; ring

theorem n3W_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hb2 : ⟪x 5 - x 0, x 2 - x 0⟫ < 0) :
    ⟪F.N 3, Wn x⟫ < 0 := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos (yf52_pos' F) hAB)
  have hf := F.neg 3 2 (by decide)
  rw [n3W_eq F]
  exact mul_neg_of_pos_of_neg hc0 (mul_neg_of_pos_of_neg (neg_pos.2 hf) hb2)

theorem n3W_zero (F : S0xFac 9 s0x_S24 x) (hb2 : ⟪x 5 - x 0, x 2 - x 0⟫ = 0) :
    ⟪F.N 3, Wn x⟫ = 0 := by
  rw [n3W_eq F, hb2]; ring

theorem n3W_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    0 < ⟪F.N 3, Wn x⟫ := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hc0 : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos (yf52_pos' F) hAB)
  have hf := F.neg 3 2 (by decide)
  rw [n3W_eq F]
  exact mul_pos hc0 (mul_pos (neg_pos.2 hf) hb2)


/-! ## (F) closers at the view `(W, d, x6 - x1)` -/

/-- the strict facet signs at the base view `b`; `n2 = 0`, facet 8 undecided. -/
structure WSig (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop where
  n0 : ⟪F.N 0, b⟫ < 0
  n1 : ⟪F.N 1, b⟫ < 0
  n4 : ⟪F.N 4, b⟫ < 0
  n5 : ⟪F.N 5, b⟫ < 0
  n6 : 0 < ⟪F.N 6, b⟫
  n7 : 0 < ⟪F.N 7, b⟫
  n2 : ⟪F.N 2, b⟫ = 0

theorem wsig_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) : WSig F (Wn x) := by
  obtain ⟨n7, n4, n1, n6, n0, n5, n2⟩ := b2_w_signs hCR hRN hr
  exact ⟨n0, n1, n4, n5, n6, n7, n2⟩

/-- 3 down, `n2` up at the tilt `d`: chain `0 < 2 < 6 < 3` (and `6 < 4`, `4 < 3 ∨ (5 < 3 ∧ 0 < 5)`). -/
private theorem cl3d_inc (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb : WSig F b) (hd2 : 0 < ⟪F.N 2, d⟫)
    (h3 : FD F b d (x 6 - x 1) 3)
    (h02 : LL x b d (x 6 - x 1) 0 2) (h26 : LL x b d (x 6 - x 1) 2 6)
    (h63 : LL x b d (x 6 - x 1) 6 3) (h64 : LL x b d (x 6 - x 1) 6 4)
    (h5 : LL x b d (x 6 - x 1) 4 3 ∨ (LL x b d (x 6 - x 1) 5 3 ∧ LL x b d (x 6 - x 1) 0 5)) :
    Gen.LexAny F := by
  have f2 : FU F b d (x 6 - x 1) 2 := lp_tie hb.n2 hd2
  have f6 : FU F b d (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b d (x 6 - x 1) 7 := lp_pos hb.n7
  have g0 : FD F b d (x 6 - x 1) 0 := lp_neg hb.n0
  have g4 : FD F b d (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b d (x 6 - x 1) 5 := lp_neg hb.n5
  rcases class8 (a := ⟪F.N 8, b⟫) (b := ⟪F.N 8, d⟫) (c := ⟪F.N 8, x 6 - x 1⟫) (v36_t8 F) with ⟨hu, -⟩ | hdn
  · rcases h5 with h4 | ⟨h5, h05⟩
    · refine b2Rim6_closer F b d _ f2 f6 f7 hu g0 h3 g4 g5 [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h02
      · exact h26
      · exact h64
      · exact h4
    · refine b2Rim6_closer F b d _ f2 f6 f7 hu g0 h3 g4 g5 [(0, 1), (1, 2), (2, 3), (5, 4), (0, 5)] ?_
        (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact h02
      · exact h26
      · exact h64
      · exact h5
      · exact h05
  · refine b2Rim5_closer F b d _ f2 f6 f7 g0 h3 g5 hdn [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h02
    · exact h26
    · exact h63

/-- 3 down, `n2` up at the tilt `d`: chain `6 < 2 < 0 < 5` and `4 < 3 ∨ 5 < 3`. -/
theorem cl3d_dec (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb : WSig F b) (hd2 : 0 < ⟪F.N 2, d⟫)
    (h3 : FD F b d (x 6 - x 1) 3)
    (h62 : LL x b d (x 6 - x 1) 6 2) (h20 : LL x b d (x 6 - x 1) 2 0)
    (h05 : LL x b d (x 6 - x 1) 0 5)
    (h5 : LL x b d (x 6 - x 1) 4 3 ∨ LL x b d (x 6 - x 1) 5 3) :
    Gen.LexAny F := by
  have f2 : FU F b d (x 6 - x 1) 2 := lp_tie hb.n2 hd2
  have f6 : FU F b d (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b d (x 6 - x 1) 7 := lp_pos hb.n7
  have g0 : FD F b d (x 6 - x 1) 0 := lp_neg hb.n0
  have g4 : FD F b d (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b d (x 6 - x 1) 5 := lp_neg hb.n5
  rcases class8 (a := ⟪F.N 8, b⟫) (b := ⟪F.N 8, d⟫) (c := ⟪F.N 8, x 6 - x 1⟫) (v36_t8 F) with ⟨hu, -⟩ | hdn
  · rcases h5 with h4 | h5
    · refine b2Rim6_closer F b d _ f2 f6 f7 hu g0 h3 g4 g5 [(2, 1), (1, 0), (0, 5), (3, 4)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h62
      · exact h20
      · exact h05
      · exact h4
    · refine b2Rim6_closer F b d _ f2 f6 f7 hu g0 h3 g4 g5 [(2, 1), (1, 0), (0, 5), (5, 4)] ?_ (by decide)
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h62
      · exact h20
      · exact h05
      · exact h5
  · refine b2Rim5_closer F b d _ f2 f6 f7 g0 h3 g5 hdn [(2, 1), (1, 0), (0, 4)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h62
    · exact h20
    · exact h05

/-- 3 up: chain `0 < 2 < 6`, and `6 < 3` (for facet 8 down). -/
theorem cl3u_inc (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb : WSig F b) (hd2 : 0 < ⟪F.N 2, d⟫)
    (h3 : FU F b d (x 6 - x 1) 3)
    (h02 : LL x b d (x 6 - x 1) 0 2) (h26 : LL x b d (x 6 - x 1) 2 6)
    (h63 : LL x b d (x 6 - x 1) 6 3) : Gen.LexAny F := by
  have f2 : FU F b d (x 6 - x 1) 2 := lp_tie hb.n2 hd2
  have f6 : FU F b d (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b d (x 6 - x 1) 7 := lp_pos hb.n7
  have g0 : FD F b d (x 6 - x 1) 0 := lp_neg hb.n0
  have g1 : FD F b d (x 6 - x 1) 1 := lp_neg hb.n1
  have g4 : FD F b d (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b d (x 6 - x 1) 5 := lp_neg hb.n5
  rcases class8 (a := ⟪F.N 8, b⟫) (b := ⟪F.N 8, d⟫) (c := ⟪F.N 8, x 6 - x 1⟫) (v36_t8 F) with ⟨hu, -⟩ | hdn
  · refine ppShort_closer F b d _ f2 h3 f6 f7 hu g0 g1 g4 g5 [(0, 1), (1, 2)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h02
    · exact h26
  · refine ppLong_closer F b d _ f2 h3 f6 f7 g0 g1 g4 g5 hdn [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h02
    · exact h26
    · exact h63

/-- 3 up: chain `6 < 2 < 0`, and (`0 < 4` unless facet 8 is up) -- the two exits separately. -/
private theorem cl3u_dec_up (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb : WSig F b) (hd2 : 0 < ⟪F.N 2, d⟫)
    (h3 : FU F b d (x 6 - x 1) 3) (h8 : FU F b d (x 6 - x 1) 8)
    (h62 : LL x b d (x 6 - x 1) 6 2) (h20 : LL x b d (x 6 - x 1) 2 0) : Gen.LexAny F := by
  have f2 : FU F b d (x 6 - x 1) 2 := lp_tie hb.n2 hd2
  have f6 : FU F b d (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b d (x 6 - x 1) 7 := lp_pos hb.n7
  have g0 : FD F b d (x 6 - x 1) 0 := lp_neg hb.n0
  have g1 : FD F b d (x 6 - x 1) 1 := lp_neg hb.n1
  have g4 : FD F b d (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b d (x 6 - x 1) 5 := lp_neg hb.n5
  refine ppShort_closer F b d _ f2 h3 f6 f7 h8 g0 g1 g4 g5 [(2, 1), (1, 0)] ?_ (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact h62
  · exact h20

theorem cl3u_dec_dn (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (hb : WSig F b) (hd2 : 0 < ⟪F.N 2, d⟫)
    (h3 : FU F b d (x 6 - x 1) 3)
    (h62 : LL x b d (x 6 - x 1) 6 2) (h20 : LL x b d (x 6 - x 1) 2 0)
    (h04 : LL x b d (x 6 - x 1) 0 4) : Gen.LexAny F := by
  have f2 : FU F b d (x 6 - x 1) 2 := lp_tie hb.n2 hd2
  have f6 : FU F b d (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b d (x 6 - x 1) 7 := lp_pos hb.n7
  have g0 : FD F b d (x 6 - x 1) 0 := lp_neg hb.n0
  have g1 : FD F b d (x 6 - x 1) 1 := lp_neg hb.n1
  have g4 : FD F b d (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b d (x 6 - x 1) 5 := lp_neg hb.n5
  rcases class8 (a := ⟪F.N 8, b⟫) (b := ⟪F.N 8, d⟫) (c := ⟪F.N 8, x 6 - x 1⟫) (v36_t8 F) with ⟨hu, -⟩ | hdn
  · exact cl3u_dec_up F b d hb hd2 h3 hu h62 h20
  · refine ppLong_closer F b d _ f2 h3 f6 f7 g0 g1 g4 g5 hdn [(2, 1), (1, 0), (0, 4)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h62
    · exact h20
    · exact h04

/-- rim `2-5-3-4-6` with the pairs `2 < 5`, `6 < 2`, and `4 < 3` or `5 < 3`. -/
private theorem mmLong2_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h25 : LL x b d e 2 5) (h62 : LL x b d e 6 2) (h5 : LL x b d e 4 3 ∨ LL x b d e 5 3) :
    Gen.LexAny F := by
  rcases h5 with h3 | h3
  · exact mmLong_closer' F b d e f6 f7 f8 g2 g3 g4 g5 h25 h62 h3
  · refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc b d e ?_ ?_
      [(0, 1), (4, 0), (1, 2)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h25
      · exact h62
      · exact h3

/-- the `(W, -A, x6 - x1)` closer (`n2`, `n3` tie at `W` resolved down by `-A`). -/
theorem cl_mm (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb : WSig F b) (h3 : ⟪F.N 3, b⟫ = 0)
    (h25 : ⟪x 2, b⟫ < ⟪x 5, b⟫) (h62 : ⟪x 6, b⟫ < ⟪x 2, b⟫) (h63 : ⟪x 6, b⟫ < ⟪x 3, b⟫)
    (h5 : ⟪x 4, b⟫ < ⟪x 3, b⟫ ∨ ⟪x 5, b⟫ < ⟪x 3, b⟫) : Gen.LexAny F := by
  have m3 : ⟪F.N 3, -(x 0 - x 1)⟫ < 0 := by
    rw [inner_neg_right, F.inner_sub, F.zero 3 0 (by decide)]
    have := F.neg 3 1 (by decide)
    linarith
  have m2 : ⟪F.N 2, -(x 0 - x 1)⟫ < 0 := by
    rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
    have := F.neg 2 1 (by decide)
    linarith
  have f6 : FU F b (-(x 0 - x 1)) (x 6 - x 1) 6 := lp_pos hb.n6
  have f7 : FU F b (-(x 0 - x 1)) (x 6 - x 1) 7 := lp_pos hb.n7
  have g2 : FD F b (-(x 0 - x 1)) (x 6 - x 1) 2 := fd_of hb.n2.le (fun _ => m2)
  have g3 : FD F b (-(x 0 - x 1)) (x 6 - x 1) 3 := fd_of h3.le (fun _ => m3)
  have g4 : FD F b (-(x 0 - x 1)) (x 6 - x 1) 4 := lp_neg hb.n4
  have g5 : FD F b (-(x 0 - x 1)) (x 6 - x 1) 5 := lp_neg hb.n5
  rcases class8 (a := ⟪F.N 8, b⟫) (b := ⟪F.N 8, -(x 0 - x 1)⟫) (c := ⟪F.N 8, x 6 - x 1⟫) (v36_t8 F)
    with ⟨hu, -⟩ | hdn
  · exact mmLong2_closer F b _ _ f6 f7 hu g2 g3 g4 g5 (ll_of_lt h25) (ll_of_lt h62)
      (h5.imp ll_of_lt ll_of_lt)
  · exact mmShort_closer F b _ _ f6 f7 g2 g3 g5 hdn (ll_of_lt h25) (ll_of_lt h63)


/-! ## (G) tilt directions -/

theorem tB_facts (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < ⟪F.N 2, x 2 - x 1⟫ ∧ ⟪x 0, x 2 - x 1⟫ < ⟪x 2, x 2 - x 1⟫ := by
  obtain ⟨hA, -, -, -⟩ := v012_pos_of_ob1 F hO
  refine ⟨?_, ?_⟩
  · rw [F.inner_sub, F.zero 2 2 (by decide)]
    have := F.neg 2 1 (by decide)
    linarith
  · have e : ⟪x 2, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫ = A025 x := by
      rw [← inner_sub_left, show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
      rfl
    have : 0 < A025 x := hA
    linarith

theorem exists_dd {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) :
    ∃ d : ℝ³, 0 < ⟪F.N 2, d⟫ ∧ 0 < ⟪F.N 3, d⟫ ∧ ⟪x 2, d⟫ < ⟪x 0, d⟫ ∧ ⟪x 6, d⟫ < ⟪x 2, d⟫ := by
  have hO := hCR.1
  have hw := w_pos hCR
  obtain ⟨-, hk, -, -, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have hQ := qw_pos hO hRN
  have h00 := g00_eq hRN
  obtain ⟨hA, -, -, -⟩ := v012_pos_of_ob1 F hO
  have hj : Gm x 0 2 ≤ 0 := hCR.1.2.1
  have hkk : Gm x 1 2 ≤ 0 := hCR.1.2.2
  have hK : 0 < |Gm x 0 2 - Gm x 0 1| + 1 := by positivity
  set ε : ℝ := (omega3 x * Gm x 1 1 + Gm x 0 1) / (|Gm x 0 2 - Gm x 0 1| + 1) with hε
  have hεp : 0 < ε := div_pos hQ hK
  have hεK : ε * (|Gm x 0 2 - Gm x 0 1| + 1) = omega3 x * Gm x 1 1 + Gm x 0 1 := by
    rw [hε]; field_simp
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have hd : bE9 x + ε • (x 0 - x 1) =
      (1 + ε) • (x 0 - x 1) + omega3 x • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by rw [eb]; module
  refine ⟨bE9 x + ε • (x 0 - x 1), ?_, ?_, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, eb, inner_add_right, real_inner_smul_right,
      F.inner_sub 2 0 1, F.inner_sub 2 2 1, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    have := F.neg 2 1 (by decide)
    linarith only [mul_pos hw (neg_pos.2 this), mul_pos hεp (neg_pos.2 this), this, hw, hεp]
  · rw [inner_add_right, real_inner_smul_right]
    have h1 : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
      rw [F.inner_sub, F.zero 3 0 (by decide)]; ring
    rw [h1]
    have := F.neg 3 1 (by decide)
    linarith only [mul_pos hεp (neg_pos.2 this), hk, hεp, this]
  · have e : ⟪x 2 - x 0, bE9 x + ε • (x 0 - x 1)⟫ = -(omega3 x * ε * (Gm x 1 1 - Gm x 0 1)) := by
      rw [show x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) by module,
        hd, b2_inner_obl, h00]
      ring
    have : 0 < omega3 x * ε * (Gm x 1 1 - Gm x 0 1) := mul_pos (mul_pos hw hεp) hA
    rw [inner_sub_left] at e
    linarith
  · have e : ⟪x 6 - x 2, bE9 x + ε • (x 0 - x 1)⟫ =
        Gm x 0 2 + omega3 x * Gm x 1 2 - (omega3 x * Gm x 1 1 + Gm x 0 1) + ε * (Gm x 0 2 - Gm x 0 1) := by
      rw [show x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) by module,
        hd, b2_inner_obl]
      ring
    have h1 : ε * (Gm x 0 2 - Gm x 0 1) ≤ ε * |Gm x 0 2 - Gm x 0 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hεp.le
    rw [inner_sub_left] at e
    linarith only [mul_nonneg hw.le (neg_nonneg.2 hkk), neg_nonneg.2 hj, hj, hεp, hεK, e, h1, hw,
      hkk]

/-! ## (H) the facet-3/4/7 algebra: `n7 . N > 0` and `n3 . B < 0` when `d > 1`, `a <= 1` -/

theorem fac_alg (a b c d e f w k3 A3 C3 k4 B4 : ℝ) (hb : 0 < b) (he : 0 < e) (hf : 0 < f) (hw : 0 < w)
    (hk3 : 0 < k3) (hk4 : 0 < k4) (ha : a ≤ 1) (hd : 1 < d)
    (e4 : k3 = a * k3 + b * A3 + c * C3) (e5 : k3 = d * k3 + e * A3 + f * C3)
    (f4 : k4 = a * k4 + b * B4 + c * k4) (f5 : -k4 + (d + f) * k4 + e * B4 < 0)
    (hu : 0 ≤ k3 + w * A3) : A3 < 0 ∧ 0 < C3 ∧ 0 < e + f + w * (1 - d) := by
  have h1 : b * (-k4 + (d + f) * k4 + e * B4) < 0 := mul_neg_of_pos_of_neg hb f5
  have h2 : k4 * (b * (d + f - 1) + e * (1 - a - c)) < 0 := by
    have : k4 * (b * (d + f - 1) + e * (1 - a - c)) =
        b * (-k4 + (d + f) * k4 + e * B4) + e * ((1 - a - c) * k4 - b * B4) := by ring
    rw [this]
    have h3 : (1 - a - c) * k4 - b * B4 = 0 := by linarith
    rw [h3]; linarith
  have key : b * (d + f - 1) + e * (1 - a - c) < 0 := by
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hk4.le hn, h2, hk4, hn]
  have hY : 0 < e * (1 - a) + b * (d - 1) := by
    linarith only [mul_nonneg he.le (sub_nonneg.2 ha), mul_pos hb (sub_pos.2 hd), he, ha, hb, hd]
  have hΔ : e * (1 - a) + b * (d - 1) < e * c - b * f := by linarith only [key]
  have hC : (e * c - b * f) * C3 = k3 * (e * (1 - a) + b * (d - 1)) := by
    linear_combination b * e5 - e * e4
  have hC3 : 0 < C3 := by
    by_contra hn
    push Not at hn
    have : (e * c - b * f) * C3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn
    linarith only [mul_pos hk3 hY, hC, this, hk3, hY]
  have hA3e : e * A3 = (1 - d) * k3 - f * C3 := by linarith
  have hA3 : A3 < 0 := by
    have : e * A3 < 0 := by rw [hA3e]; nlinarith only [mul_pos hf hC3, hf, hC3, hk3, hd]
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg he.le hn, this, he, hn]
  refine ⟨hA3, hC3, ?_⟩
  have h4 : 0 ≤ e * (k3 + w * A3) := mul_nonneg he.le hu
  have h5 : k3 * (e + w * (1 - d)) ≥ w * (f * C3) := by nlinarith only [h4, hw, e5]
  have h6 : 0 < k3 * (e + w * (1 - d)) := lt_of_lt_of_le (mul_pos hw (mul_pos hf hC3)) h5
  have h7 : 0 < e + w * (1 - d) := pos_of_mul_pos_right h6 hk3.le
  linarith

theorem n7N_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) (hd : 1 < Yf x 5 0) :
    0 < ⟪F.N 7, x 5 - x 0⟫ ∧ ⟪F.N 3, x 2 - x 1⟫ < 0 := by
  have hw := w_pos hCR
  obtain ⟨-, hk, -, -, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have T := T24.M4.type24OfFac F
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  obtain ⟨d0, d1, d2⟩ := yf_obl F 5
  obtain ⟨p0, p1, p2⟩ := yf_obl F 3
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have e34 := b17_frep F 3 4
  have e35 := b17_frep F 3 5
  have e44 := b17_frep F 4 4
  have e45 := b17_frep F 4 5
  have e73 := b17_frep F 7 3
  have e75 := b17_frep F 7 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e34
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e35
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e45
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e75
  have hk3 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hk4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hk7 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h45 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have hu : 0 ≤ -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) := by
    have : ⟪F.N 3, bE9 x⟫ = -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) := by
      rw [eb, inner_add_right, real_inner_smul_right, F.inner_sub 3 0 1, F.inner_sub 3 2 1,
        F.zero 3 0 (by decide)]
      ring
    linarith
  have fa := fac_alg (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x)
    (-F.f 3 (x 1)) (F.f 3 (x 2) - F.f 3 (x 1)) (F.f 3 (x 6) - F.f 3 (x 1))
    (-F.f 4 (x 1)) (F.f 4 (x 2) - F.f 4 (x 1)) hb he hf hw (by linarith) (by linarith)
    (by rw [← a0]; exact ha) (by rw [← d0]; exact hd) (by linarith only [e34, e35, e44]) (by linarith only [e34, e35, e44]) (by linarith only [e34, e35, e44])
    (by linarith only [e45, h45]) hu
  obtain ⟨hA3, -, hpos⟩ := fa
  refine ⟨?_, ?_⟩
  · -- n7 . N = k7 (e + f + w (1 - d))
    have hΔ : F.f 7 (x 0) - F.f 7 (x 1) = -(omega3 x * (-F.f 7 (x 1))) := by
      apply mul_left_cancel₀ hp.ne'
      linear_combination (-1 : ℝ) * e73 + (-F.f 7 (x 1)) * hwp
    have : ⟪F.N 7, x 5 - x 0⟫ = (-F.f 7 (x 1)) * (oblX2 x 5 + oblX6 x 5 + omega3 x * (1 - oblX0 x 5)) := by
      rw [F.inner_sub]
      linear_combination e75 + (oblX0 x 5 - 1) * hΔ
    rw [this]
    exact mul_pos (by linarith) hpos
  · have : ⟪F.N 3, x 2 - x 1⟫ = F.f 3 (x 2) - F.f 3 (x 1) := by rw [F.inner_sub]
    rw [this]; exact hA3

theorem c_gt_one {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hs1 : s ≤ 1) : 1 < Yf x 4 2 := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hn2, -, -⟩ := A11.crown_data_of_rgt1 hCR hr
  have hsum := sum4_pos F hCR
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  have e24 := b17_frep F 2 4
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e24
  have e := congrArg (fun y => ⟪F.N 2, y⟫) hM
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at e
  rw [F.inner_sub] at hn2
  have hk : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have h6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have hlt : F.f 2 (x 4) < F.f 2 (x 6) := by
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hs.le (sub_nonneg.2 hn),
      mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 h6.le), hn2, e, hs, hn, hs1, h6]
  by_contra hc
  push Not at hc
  rw [a0, a1, a2] at hsum
  rw [a2] at hc
  have : (oblX6 x 4 - 1) * F.f 2 (x 6) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) h6.le
  linarith only [mul_pos (neg_pos.2 hk) hsum, e24, hlt, this, hk, hsum]


/-! ## (I) assembly -/

theorem five_of {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (v : ℝ³) (h : ⟪x 0, v⟫ < ⟪x 3, v⟫) :
    ⟪x 4, v⟫ < ⟪x 3, v⟫ ∨ ⟪x 5, v⟫ < ⟪x 3, v⟫ := by
  have e := congrArg (fun w => ⟪w, v⟫) hM
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at e
  by_contra hc
  push Not at hc
  obtain ⟨h4, h5⟩ := hc
  linarith only [mul_nonneg hs.le (sub_nonneg.2 h4), mul_nonneg ht.le (sub_nonneg.2 h5),
    mul_pos (sub_pos.2 hst) (sub_pos.2 h), e, hs, h4, ht, h5, hst, h]

theorem z_rel (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ⟪x 6, Wn x⟫ - ⟪x 0, Wn x⟫ = S17 x - P17 x ∧
    ⟪x 4, Wn x⟫ - ⟪x 0, Wn x⟫ = (Yf x 4 0 + Yf x 4 1 - 1) * P17 x + Yf x 4 2 * S17 x := by
  obtain ⟨d0, -, d6, -, -, -⟩ := depth_all F hO
  have h4 := zlin F hO 4
  rw [inner_sub_left] at d0 d6 h4
  exact ⟨by linarith, h4⟩

theorem mA2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, -(x 0 - x 1)⟫ < 0 := by
  rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
  have := F.neg 2 1 (by decide)
  linarith

theorem mA3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, -(x 0 - x 1)⟫ < 0 := by
  rw [inner_neg_right, F.inner_sub, F.zero 3 0 (by decide)]
  have := F.neg 3 1 (by decide)
  linarith

/-- **`b2 > 0` on the crown** (Astra A32 sec. 1b), in the form `LexAny ∨ b2 > 0`:
`CoreRestDomain`, `RN7`, `r > 1`, `a <= 1`, `d > 1`. -/
theorem b2_lex {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) (hd : 1 < Yf x 5 0) :
    Gen.LexAny F ∨ 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hnl, hb2⟩ := hcon
  apply hnl
  have hO := hCR.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  obtain ⟨h7N, n3B⟩ := n7N_pos hCR hr ha hd
  rcases lt_or_ge 1 s with hs1 | hs1
  · -- `s > 1`: the view `(N, -A, x6 - x1)`, rim `2-5-3-6`
    have h5 := (n5_F5_neg_iff F).2 hd
    obtain ⟨h1, -, -⟩ := n8_F5_sign F hM ht
    have h8 := h1 hs1
    have hb63 := b63 hCR hRN hr
    have hb5 := inner_F5_pos F
    have e2 : ⟪x 2, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 2 - x 0⟫ := by
      rw [← inner_sub_left]; exact real_inner_comm _ _
    have e3 : ⟪x 5, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := (inner_sub_left _ _ _).symm
    refine mmShort_closer F (x 5 - x 0) (-(x 0 - x 1)) (x 6 - x 1) (lp_pos (f5_n6 F)) (lp_pos h7N)
      (fd_of (f5_n2 F).le (fun _ => mA2 F)) (fd_of (f5_n3 F).le (fun _ => mA3 F)) (lp_neg h5)
      (lp_neg h8) (ll_of_lt ?_) (ll_of_lt ?_)
    · linarith
    · simp only [inner_sub_left] at hb63; linarith
  · -- `s <= 1`
    have hc := c_gt_one hCR hr hs1
    have hb := wsig_of hCR hRN hr
    obtain ⟨z02, z05, z03, z63⟩ := b2_w_depth hCR hRN hr
    have hst : 1 < s + t := hst_of_fac F hM hs ht
    have h5 := five_of hs ht hst hM (Wn x) z03
    obtain ⟨dd, hd2, hd3, hdd20, hdd62⟩ := exists_dd hCR hRN hr
    obtain ⟨hB2, hB02⟩ := tB_facts F hO
    have hP := P_pos hCR hRN
    obtain ⟨zr6, zr4⟩ := z_rel F hO
    have hsum := sum4_pos F hCR
    have T := T24.M4.type24OfFac F
    obtain ⟨a0, a1, a2⟩ := yf_obl F 4
    have ha4 : 0 < Yf x 4 0 := by rw [a0]; exact T.X0_pos (v := 4) (by decide)
    have hb4 : 0 < Yf x 4 1 := by rw [a1]; exact T.X2_pos (v := 4) (by decide)
    have h5L : LL x (Wn x) dd (x 6 - x 1) 4 3 ∨ LL x (Wn x) dd (x 6 - x 1) 5 3 :=
      h5.imp ll_of_lt ll_of_lt
    have h20 : LL x (Wn x) dd (x 6 - x 1) 2 0 := ll_of_eq_lt z02.symm hdd20
    have h05 : LL x (Wn x) dd (x 6 - x 1) 0 5 := ll_of_lt z05
    -- `R > P`, tilt by `B`
    have incB : ⟪x 2, Wn x⟫ < ⟪x 6, Wn x⟫ → FD F (Wn x) (x 2 - x 1) (x 6 - x 1) 3 → Gen.LexAny F := by
      intro hR h3d
      have hS : P17 x < S17 x := by linarith
      have h64 : ⟪x 6, Wn x⟫ < ⟪x 4, Wn x⟫ := by
        linarith only [mul_pos (add_pos ha4 hb4) hP, mul_pos (sub_pos.2 hc) (hP.trans hS), zr6,
          zr4, ha4, hb4, hP, hc, hS]
      exact cl3d_inc F (Wn x) (x 2 - x 1) hb hB2 h3d (ll_of_eq_lt z02 hB02) (ll_of_lt hR)
        (ll_of_lt z63) (ll_of_lt h64) (h5.imp ll_of_lt (fun h => ⟨ll_of_lt h, ll_of_lt z05⟩))
    rcases hb2.lt_or_eq with hb2l | hb2e
    · have h3d : FD F (Wn x) dd (x 6 - x 1) 3 := lp_neg (n3W_neg F hO hb2l)
      rcases lt_trichotomy ⟪x 6, Wn x⟫ ⟪x 2, Wn x⟫ with hR | hR | hR
      · exact cl3d_dec F (Wn x) dd hb hd2 h3d (ll_of_lt hR) h20 h05 h5L
      · exact cl3d_dec F (Wn x) dd hb hd2 h3d (ll_of_eq_lt hR hdd62) h20 h05 h5L
      · exact incB hR (lp_neg (n3W_neg F hO hb2l))
    · have n3z := n3W_zero F hb2e
      rcases lt_trichotomy ⟪x 6, Wn x⟫ ⟪x 2, Wn x⟫ with hR | hR | hR
      · exact cl_mm F (Wn x) hb n3z (by linarith) hR z63 h5
      · have hS : S17 x = P17 x := by linarith
        have h04 : ⟪x 0, Wn x⟫ < ⟪x 4, Wn x⟫ := by
          have : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * P17 x := mul_pos hsum hP
          rw [hS] at zr4
          linarith only [zr4, this]
        exact cl3u_dec_dn F (Wn x) dd hb hd2 (lp_tie n3z hd3) (ll_of_eq_lt hR hdd62) h20 (ll_of_lt h04)
      · exact incB hR (fd_of n3z.le (fun _ => n3B))

theorem b2_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) (hd : 1 < Yf x 5 0) :
    0 < ⟪x 5 - x 0, x 2 - x 0⟫ :=
  (b2_lex hCR hRN hr ha hd).resolve_left hCR.2.1.1.2.2.2.1

/-! ## (J) the `W` rows when `b2 > 0` (Astra A32 sec. 1c) -/

theorem w_rows_of_b2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    ⟪x 6, Wn x⟫ < ⟪x 2, Wn x⟫ ∧ ⟪x 4, Wn x⟫ ≤ ⟪x 0, Wn x⟫ ∧ ⟪F.N 8, Wn x⟫ ≤ 0 := by
  have hO := hCR.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hb := wsig_of hCR hRN hr
  obtain ⟨z02, z05, z03, z63⟩ := b2_w_depth hCR hRN hr
  obtain ⟨dd, hd2, hd3, hdd20, hdd62⟩ := exists_dd hCR hRN hr
  obtain ⟨hB2, hB02⟩ := tB_facts F hO
  have hP := P_pos hCR hRN
  obtain ⟨zr6, zr4⟩ := z_rel F hO
  have hsum := sum4_pos F hCR
  have n3 := n3W_pos F hO hb2
  have h20 : LL x (Wn x) dd (x 6 - x 1) 2 0 := ll_of_eq_lt z02.symm hdd20
  have hlt : ⟪x 6, Wn x⟫ < ⟪x 2, Wn x⟫ := by
    rcases lt_trichotomy ⟪x 6, Wn x⟫ ⟪x 2, Wn x⟫ with hR | hR | hR
    · exact hR
    · exfalso
      apply hnl
      have hS : S17 x = P17 x := by linarith
      have h04 : ⟪x 0, Wn x⟫ < ⟪x 4, Wn x⟫ := by
        have : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * P17 x := mul_pos hsum hP
        rw [hS] at zr4
        linarith only [zr4, this]
      exact cl3u_dec_dn F (Wn x) dd hb hd2 (lp_pos n3) (ll_of_eq_lt hR hdd62) h20 (ll_of_lt h04)
    · exfalso
      apply hnl
      exact cl3u_inc F (Wn x) (x 2 - x 1) hb hB2 (lp_pos n3) (ll_of_eq_lt z02 hB02) (ll_of_lt hR)
        (ll_of_lt z63)
  refine ⟨hlt, ?_, ?_⟩
  · by_contra h4
    push Not at h4
    exact hnl (cl3u_dec_dn F (Wn x) dd hb hd2 (lp_pos n3) (ll_of_lt hlt) h20 (ll_of_lt h4))
  · by_contra h8
    push Not at h8
    exact hnl (cl3u_dec_up F (Wn x) dd hb hd2 (lp_pos n3) (lp_pos h8) (ll_of_lt hlt) h20)

/-- the payoff: `z6 < z2` at `N = x5 - x0` once `b2 > 0`. -/
theorem z62_N {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫) :
    ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ :=
  z6_lt_z2_of_W F hCR.1 hb2 (chi_pos hCR hRN hr) (w_rows_of_b2 hCR hRN hr hb2).1.le


/-! ## (K) wiring to the three leaves of `NSCrown2` -/

theorem a_le_one_of_L1b {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : BoxL1b x F) : Yf x 4 0 ≤ 1 := by
  have hab : Yf x 4 0 + Yf x 4 1 ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : BoxL1a x F := (A8.boxL1a_iff hCR).2 ⟨hL.1.2, h⟩
    exact hL.2 ⟨h, h1.2.2⟩
  have hb : 0 < Yf x 4 1 := by
    rw [(yf_obl F 4).2.1]; exact (T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  linarith

theorem hb2d_p10 :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      BoxL1a x F → BoxR1a x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 → 1 < Yf x 5 0 →
      0 < ⟪x 5 - x 0, x 2 - x 0⟫ :=
  fun _ _ _ _ hCR hL hR hr ha hd => b2_pos hCR (A8.rn7_of_rem hCR hL hR hr ha) hr ha hd

theorem hb2d_mixB :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Wire60.MixB x F → 1 < Yf x 3 2 → 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  intro x F s t hCR hb hr hd
  have hRN : G13Corner3Proof.RN7 x F := by
    rcases A8.flat5 hCR hb.1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hr (not_lt.2 h)
  exact b2_pos hCR hRN hr (a_le_one_of_L1b hCR hb.1) hd

theorem hb2d_ttb :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Wire60.TTB x F → 1 < Yf x 3 2 → 1 < Yf x 5 0 → 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  intro x F s t hCR hb hr hd
  have hRN : G13Corner3Proof.RN7 x F := by
    rcases A8.flat5 hCR hb.1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hr (not_lt.2 h)
  exact b2_pos hCR hRN hr (a_le_one_of_L1b hCR hb.1) hd

/-! ## instances of the pure algebra lemmas (hypotheses are jointly satisfiable) -/

example : (-3 / 2 : ℝ) < 0 ∧ 0 < (1 / 2 : ℝ) ∧ 0 < (1 : ℝ) + 1 + 1 / 2 * (1 - 2) :=
  fac_alg 0 1 5 2 1 1 (1 / 2) 1 (-3 / 2) (1 / 2) 1 (-4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example : (2 : ℝ) * (0 - 1) + (1 - 1) * (1 - 0) + 1 * (0 - 0) < 0 :=
  rows_alg2 1 0 1 0 0 1 (1 / 2) (3 / 2) 1 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Minimality.B2Pos
