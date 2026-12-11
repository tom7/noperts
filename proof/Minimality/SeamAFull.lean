module

public import Minimality.SeamAAlt
public import Minimality.SeamGeBase
public import Minimality.EdgeViewLink

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! s382: `z2 < z6` at `u = x4 - x3` for the seam case A' (identity
`z6 - z2 = (1-A) h43 + (1-B)(z4-z2) + B |u|^2`) and the h21-free A' closer `seamA_full`. -/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.Frame Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst
  Minimality.SeamRoute2 Minimality.SeamGeBase Minimality.SeamGeCert Minimality.SeamRoute3
  Minimality.SeamRoute Minimality.T24.ResidueRows Minimality.MidAssembly Minimality.EdgeViewLink

namespace Minimality.SeamAFull

/-- Pure algebra: `B = b/(q-1) < 1`, i.e. `b < q - 1`. -/
theorem b_lt_q_sub_one {a b c d e f s t p q r : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (b2 : 1 < a + b + c) (c6 : 1 < d + e + f) (hq1 : 1 < q)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) : b < q - 1 := by
  have L3 : p + q + r - 1 = s * (a + b + c - 1) + t * (d + e + f - 1) := by
    subst hp hq hr; ring
  have hL : b * (p + q + r - 1) = (a + b + c - 1) * (q - 1) := by linear_combination hg
  have h1 : 0 < a + b + c - 1 := by linarith
  have h2 : 0 < d + e + f - 1 := by linarith
  have hlt : a + b + c - 1 < p + q + r - 1 := by
    rw [L3]; nlinarith [mul_pos ht h2, mul_pos (sub_pos.2 hs1) h1]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0:ℝ) ≤ p + q + r - 1),
    mul_pos (sub_pos.2 hq1) (sub_pos.2 hlt)]

example : ∃ a b c d e f s t p q r : ℝ, 1 < s ∧ 0 < t ∧ p = 1 + s * (a - 1) + t * (d - 1) ∧
    q = s * b + t * e ∧ r = s * c + t * f ∧ 1 < a + b + c ∧ 1 < d + e + f ∧ 1 < q ∧
    b * (p + r) - (a + c - 1) * (q - 1) = 0 := by
  refine ⟨1, 1/2, 1/2, 2, 3, 0, 2, 1, 2, 4, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `seam_base0` with `B < 1` (needs `1 < s`). -/
theorem seam_base1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) :
    ∃ B A : ℝ, Coord x B A s t ∧ 0 < B ∧ B < 1 ∧ 0 < A ∧ A < 1 := by
  have hs : 0 < s := by linarith
  have H := facts_of_fac F hs ht hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F hs ht hx3
  have hgq := gdet_eq F hs ht hx3
  obtain ⟨hA6, -⟩ := facts_poly H
  obtain ⟨b2, c6, c4, d4, d0⟩ := facts_expand H
  have hg' : frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * (frameY x 1 0 2 6 3 1 - 1) = 0 := by
    rw [← hgq]; exact hg
  obtain ⟨hq1, hB, hA0, hA1⟩ := pure_base hs ht c1 c2 c3 H.p41 H.p30 H.p32 b2 c6 hA6 c4 d4 d0 hg'
  have hbq := b_lt_q_sub_one hs1 ht c1 c2 c3 b2 c6 hq1 hg'
  have hB1 : frameY x 1 0 2 6 4 1 / (frameY x 1 0 2 6 3 1 - 1) < 1 := by
    rw [div_lt_one (by linarith)]; exact hbq
  refine ⟨_, _, ⟨?_, hx3⟩, hB, hB1, hA0, hA1⟩
  rw [decomp_explicit F hq1 hg]
  module

/-- The identity `z6 - z2 = (1-A) h43 + (1-B)(z4-z2) + B |u|^2`, in the seam basis. -/
theorem z26_core {x0 x2 x3 x4 x6 : ℝ³} {B A : ℝ}
    (h4 : x4 - x0 = B • (x3 - x2) - A • (x0 - x6)) (hB0 : 0 < B) (hB1 : B < 1) (hA1 : A < 1)
    (h43 : ⟪x4, x0 - x6⟫ ≤ ⟪x3, x0 - x6⟫) (z24 : ⟪x2, x4 - x3⟫ < ⟪x4, x4 - x3⟫) :
    ⟪x2, x4 - x3⟫ < ⟪x6, x4 - x3⟫ := by
  have hv : x6 - x2 = (x4 - x3) - (1 - A) • (x0 - x6) + (1 - B) • (x3 - x2) := by
    have : x4 = x0 + (B • (x3 - x2) - A • (x0 - x6)) := by rw [← h4]; abel
    rw [this]; module
  have e1 : ⟪x6 - x2, x4 - x3⟫ = ⟪x4 - x3, x4 - x3⟫ - (1 - A) * ⟪x0 - x6, x4 - x3⟫
      + (1 - B) * ⟪x3 - x2, x4 - x3⟫ := by
    rw [hv, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪x4 - x2, x4 - x3⟫ = ⟪x4 - x3, x4 - x3⟫ + ⟪x3 - x2, x4 - x3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have hQ : ⟪x0 - x6, x4 - x3⟫ ≤ 0 := by
    rw [real_inner_comm, inner_sub_left]; linarith
  have hP : 0 ≤ ⟪x4 - x3, x4 - x3⟫ := real_inner_self_nonneg
  have hz : 0 < ⟪x4 - x2, x4 - x3⟫ := by rw [inner_sub_left]; linarith
  have : 0 < ⟪x6 - x2, x4 - x3⟫ := by
    rw [e1]
    nlinarith [mul_nonneg hB0.le hP, mul_pos (sub_pos.2 hB1) hz,
      mul_nonneg (sub_nonneg.2 hA1.le) (neg_nonneg.2 hQ)]
  rw [inner_sub_left] at this; linarith

example : ∃ (x0 x2 x3 x4 x6 : ℝ³) (B A : ℝ), x4 - x0 = B • (x3 - x2) - A • (x0 - x6) ∧
    0 < B ∧ B < 1 ∧ A < 1 ∧ ⟪x4, x0 - x6⟫ ≤ ⟪x3, x0 - x6⟫ ∧ ⟪x2, x4 - x3⟫ < ⟪x4, x4 - x3⟫ := by
  refine ⟨0, 0, !₂[0, 1, 0], !₂[-1/2, 1/4, 0], !₂[-1, 0, 0], 1/4, 1/2, ?_, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · ext i; fin_cases i <;> simp <;> norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- `z2 < z6` at `u = x4 - x3` on the seam (`gdet = 0`, `1 < s`), given `h43` and the A' row `z2 < z4`. -/
theorem z26_of_seam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  obtain ⟨B, A, C, hB0, hB1, -, hA1⟩ := seam_base1 F hs1 ht hx3 hg
  exact z26_core C.h4 hB0 hB1 hA1 h43 z24

/-- The A' branch of `seam_core10` (rows `z5 < z4`, `z2 < z4`) without the `LA` literals: no `h21`. -/
theorem seamA_full (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (z54 : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫) (z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  have h50 : x 5 ≠ x 0 := fun h => by
    have := inj_of_fac24 F h; exact absurd this (by decide)
  exact SeamAAlt.seamA_alt F hx3 hs1 ht hD hK1 hS z24 z54
    (z26_of_seam F hs1 ht hx3 hg h43 z24)
    (SeamAAlt.z5_lt_z0_of_h5 h50 hs1 ht hx3 h5 ha5)
    (seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43)

end Minimality.SeamAFull
