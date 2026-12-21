module

public import Minimality.MidG0SeamS

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamS

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4

/-- Pure algebra of fact `z5 < z0` at view 34.  `a = |p|^2`, `P = <p, x4 - x0>`, `p = x5 - x0`,
`R = <p, x6 - x0>`, `T = <p, x5 - x3>`; `u = x4 - x3` has `<p,u> = (1-s) P - t a`,
and `T = (1-t) a - s P` (when `<p, x3 - x2> = 0`). -/
theorem core50 (a P R s t α : ℝ) (ha : 0 < a) (hs : 0 < s) (hst : 1 < s + t)
    (hT : (1 - t) * a - s * P ≤ 0) (hα : 0 ≤ α) (hR : R ≤ 0) (hP : P = α * R) :
    (1 - s) * P - t * a < 0 := by
  rcases le_or_gt s 1 with h | h
  · have : P ≤ 0 := by rw [hP]; exact mul_nonpos_of_nonneg_of_nonpos hα hR
    have ht : 0 < t := by nlinarith [mul_nonneg hs.le (neg_nonneg.2 this)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 this), mul_pos ht ha]
  · -- s (F) = (1-s) sP - s t a <= (1-s)(1-t) a - s t a = (1 - s - t) a < 0
    have h1 : (1 - s) * (s * P) ≤ (1 - s) * ((1 - t) * a) := by
      apply mul_le_mul_of_nonpos_left _ (by linarith); linarith
    have h2 : s * ((1 - s) * P - t * a) < 0 := by nlinarith [mul_pos ha (sub_pos.2 hst)]
    exact neg_of_mul_neg_right h2 hs.le

example : ∃ a P R s t α : ℝ, 0 < a ∧ 0 < s ∧ 0 < t ∧ 1 < s + t ∧ (1 - t) * a - s * P ≤ 0 ∧
    0 ≤ α ∧ R ≤ 0 ∧ P = α * R :=
  ⟨1, 0, 0, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, by norm_num⟩

theorem s_plus_t {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 1 < s + t := by
  have hI := congrArg (fun v => ⟪F.N 8, v⟫) hx3
  simp only [inner_add_right, inner_smul_right, F.inner_sub, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at hI
  have f0 := F.neg 8 0 (by decide)
  have f5 := F.neg 8 5 (by decide)
  nlinarith

/-- **Fact `z5 < z0` at view `u = x4 - x3`** (`<x5 - x0, u> < 0`).  Hypotheses: seam hyps `h5`
(`z5 = z0` at `x3 - x2`), `ha5`, `ha56`, and the `g = 0` decomposition `hq` of `x4 - x0` along
`x6 - x0` and `x3 - x2` with `0 ≤ α`. -/
theorem seam34_z5_lt_z0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hq : ∃ α β : ℝ, 0 ≤ α ∧ x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2)) :
    ⟪x 5, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  obtain ⟨α, β, hα, hq⟩ := hq
  have hst := s_plus_t F ht hx3
  have hx := EdgeViewLink.inj_of_fac24 F
  have hp : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  have ha : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 hp
  have hw : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
    rw [inner_sub_left]; linarith
  have e1 : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
    calc x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have e2 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) := by abel
  have e3 : x 3 - x 2 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by
    rw [← hx3]; abel
  have k1 : ⟪x 5 - x 0, x 4 - x 3⟫ =
      (1 - s) * ⟪x 5 - x 0, x 4 - x 0⟫ - t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [e1, inner_sub_right, inner_smul_right, inner_smul_right]
  have k2 : ⟪x 5 - x 0, x 5 - x 2⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ + ⟪x 5 - x 0, x 0 - x 2⟫ := by
    rw [e2, inner_add_right]
  have k3 : ⟪x 5 - x 0, x 3 - x 2⟫ = s * ⟪x 5 - x 0, x 4 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫
      + ⟪x 5 - x 0, x 0 - x 2⟫ := by
    rw [e3, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have k4 : ⟪x 5 - x 0, x 4 - x 0⟫ = α * ⟪x 5 - x 0, x 6 - x 0⟫ := by
    rw [hq, inner_add_right, inner_smul_right, inner_smul_right, hw]; ring
  have := core50 _ _ _ s t α ha hs hst (by linarith) hα ha56 k4
  rw [← sub_neg, ← inner_sub_left, k1]; exact this

/-- **Fact `z5 < z6` at view 34**: `z5 < z0` and `z0 ≤ z6` (seam hyp `h43`). -/
theorem seam34_z5_lt_z6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hq : ∃ α β : ℝ, 0 ≤ α ∧ x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2))
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) :
    ⟪x 5, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫ := by
  have h := seam34_z5_lt_z0 F hs ht hx3 h5 ha5 ha56 hq
  have h' : ⟪x 4 - x 3, x 0 - x 6⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have e : x 5 - x 6 = (x 5 - x 0) + (x 0 - x 6) := by abel
  have h2 : ⟪x 5 - x 6, x 4 - x 3⟫ < 0 := by
    rw [e, inner_add_left, real_inner_comm (x 4 - x 3) (x 0 - x 6)]
    rw [← sub_neg, ← inner_sub_left] at h
    linarith
  rw [inner_sub_left] at h2; linarith

end Minimality.MidG0SeamS

