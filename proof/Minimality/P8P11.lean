module

public import Minimality.A31Red
public import Minimality.Edge02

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
open Minimality.A31Red

namespace Minimality.P8P11

variable {x : Fin 7 → ℝ³} {s t : ℝ}

/-! ## 0. small vector facts -/

theorem isub (x : Fin 7 → ℝ³) (v w : Fin 7) (z : ℝ³) :
    ⟪x v - x w, z⟫ = ⟪x v - x 0, z⟫ - ⟪x w - x 0, z⟫ := by
  rw [← inner_sub_left]; congr 1; abel

theorem n2A (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]

theorem n3A (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem n2E (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring

/-- `(C - B) . N = 0` from `b6 = b2`. -/
theorem cbN (hb : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫) : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by
  rw [isub x 6 2]; linarith

/-- general decomposition in the plane orthogonal to `P`. -/
theorem decomp {N W E P : ℝ³} (hW : W ≠ 0) (hE : E ≠ 0) (hP : P ≠ 0)
    (hWE : ⟪W, E⟫ = 0) (hPN : ⟪P, N⟫ = 0) (hPW : ⟪P, W⟫ = 0) (hPE : ⟪P, E⟫ = 0) :
    N = (⟪N, W⟫ / ⟪W, W⟫) • W + (⟪N, E⟫ / ⟪E, E⟫) • E := by
  have hWW : ⟪W, W⟫ ≠ 0 := fun h => hW (inner_self_eq_zero.1 h)
  have hEE : ⟪E, E⟫ ≠ 0 := fun h => hE (inner_self_eq_zero.1 h)
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  have hWP : ⟪W, P⟫ = 0 := by rw [real_inner_comm]; exact hPW
  have hEP : ⟪E, P⟫ = 0 := by rw [real_inner_comm]; exact hPE
  have c1 : ⟪N, W⟫ / ⟪W, W⟫ * ⟪W, W⟫ = ⟪N, W⟫ := div_mul_cancel₀ _ hWW
  have c2 : ⟪N, E⟫ / ⟪E, E⟫ * ⟪E, E⟫ = ⟪N, E⟫ := div_mul_cancel₀ _ hEE
  set Z : ℝ³ := N - (⟪N, W⟫ / ⟪W, W⟫) • W - (⟪N, E⟫ / ⟪E, E⟫) • E with hZ
  have zW : ⟪W, Z⟫ = 0 := by
    rw [hZ, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hWE,
      real_inner_comm N W]
    linarith
  have zE : ⟪E, Z⟫ = 0 := by
    rw [hZ, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hEW,
      real_inner_comm N E]
    linarith
  have zP : ⟪P, Z⟫ = 0 := by
    rw [hZ, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hPN, hPW, hPE]
    ring
  have := p9_orth3 hW hE hP hWE hWP hEP zW zE
  rw [zP, zero_div, zero_smul] at this
  have h0 : N - (⟪N, W⟫ / ⟪W, W⟫) • W - (⟪N, E⟫ / ⟪E, E⟫) • E = 0 := this
  have : N = (⟪N, W⟫ / ⟪W, W⟫) • W + (⟪N, E⟫ / ⟪E, E⟫) • E := by
    rw [← sub_eq_zero, ← h0]; abel
  exact this

/-! ## 1. the W facts and the T3 identities -/

/-- the tilt `T3 = b2 W - (N.W) E` (A632 sec. 1; `Wn` is the scaled `W`). -/
noncomputable def T3 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 2 - x 0⟫ • Wn x - ⟪x 5 - x 0, Wn x⟫ • (x 2 - x 0)

/-- `T2 = b2 N - b5 M`. -/
noncomputable def T2 (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 2 - x 0⟫ • (x 5 - x 0) - ⟪x 5 - x 0, x 5 - x 0⟫ • (x 4 - x 0)

/-! ## 2. pair-closer wrappers on the rims `0-2-6-4` and `0-4-6-2-5` -/

example : pairsRU 4 [(0, 1), (2, 1), (3, 2)] = true := by decide
example : pairsRU 5 [(1, 2), (2, 3), (3, 4), (0, 2)] = true := by decide
example : pairsRU 5 [(0, 1), (1, 2), (2, 3), (3, 4)] = true := by decide

/-! ## 3. facet-sign helpers at `N = x5 - x0` -/

/-! ## 4. exist-lemmas for the tilt parameters -/

theorem exists_eps {m2 a2 m8 a8 : ℝ} (hm2 : m2 < 0) (ha2 : 0 < a2) (hm8 : 0 < m8) :
    ∃ ε : ℝ, 0 < ε ∧ m2 + ε * a2 < 0 ∧ 0 < m8 + ε * a8 := by
  have e1 : 0 < -m2 / (2 * a2) := div_pos (by linarith) (by linarith)
  have k1 : -m2 / (2 * a2) * a2 = -m2 / 2 := by field_simp
  rcases le_or_gt 0 a8 with h8 | h8
  · refine ⟨-m2 / (2 * a2), e1, by linarith, by nlinarith [mul_nonneg e1.le h8]⟩
  · have e2 : 0 < m8 / (-2 * a8) := div_pos hm8 (by linarith)
    have ha8 : a8 ≠ 0 := h8.ne
    have k2 : m8 / (-2 * a8) * a8 = -m8 / 2 := by field_simp
    refine ⟨min (-m2 / (2 * a2)) (m8 / (-2 * a8)), lt_min e1 e2, ?_, ?_⟩
    · nlinarith [min_le_left (-m2 / (2 * a2)) (m8 / (-2 * a8))]
    · nlinarith [min_le_right (-m2 / (2 * a2)) (m8 / (-2 * a8))]

theorem exists_lam {a c d e : ℝ} (hc : 0 < c) (he : e < 0) (h : 0 ≤ a ∨ (-a) * d < c * (-e)) :
    ∃ lam : ℝ, 0 < lam ∧ 0 < a + lam * c ∧ e + lam * d < 0 := by
  rcases le_or_gt d 0 with hd | hd
  · refine ⟨(|a| + 1) / c, div_pos (by positivity) hc, ?_, ?_⟩
    · have : (|a| + 1) / c * c = |a| + 1 := div_mul_cancel₀ _ hc.ne'
      nlinarith [neg_abs_le a]
    · nlinarith [mul_nonneg (div_pos (by positivity : 0 < |a| + 1) hc).le (neg_nonneg.2 hd)]
  · rcases le_or_gt 0 a with ha | ha
    · refine ⟨-e / (2 * d), div_pos (by linarith) (by linarith), by
        nlinarith [mul_pos (div_pos (by linarith : 0 < -e) (by linarith : 0 < 2 * d)) hc], ?_⟩
      have : -e / (2 * d) * d = -e / 2 := by field_simp
      linarith
    · have hh : (-a) * d < c * (-e) := by
        rcases h with h | h
        · linarith
        · exact h
      set p := -a / c with hp
      set q := -e / d with hq
      have pc : p * c = -a := div_mul_cancel₀ _ hc.ne'
      have qd : q * d = -e := div_mul_cancel₀ _ hd.ne'
      have pq : p < q := by
        by_contra hn
        push Not at hn
        nlinarith [mul_pos hc hd, mul_le_mul_of_nonneg_right hn (mul_pos hc hd).le]
      refine ⟨(p + q) / 2, ?_, ?_, ?_⟩
      · have : 0 < p := div_pos (by linarith) hc
        linarith
      · nlinarith [mul_pos hc (show 0 < (q - p) / 2 by linarith)]
      · nlinarith [mul_pos hd (show 0 < (q - p) / 2 by linarith)]

end Minimality.P8P11
