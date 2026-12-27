module

public import Minimality.LeafB
public import Minimality.A85

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close Minimality.T24.Corner

variable {x : Fin 7 → ℝ³}

/-- `<N, x v - x 1>` in the frame. -/
private theorem inner_coord (F : S0xFac 9 s0x_S24 x) (n : ℝ³) (v : Fin 7) :
    ⟪n, x v - x 1⟫ = oblX0 x v * ⟪n, x 0 - x 1⟫ + oblX2 x v * ⟪n, x 2 - x 1⟫ +
      oblX6 x v * ⟪n, x 6 - x 1⟫ := by
  rw [A66.coord_eq F v]
  simp only [inner_add_right, real_inner_smul_right]

/-- pure algebra of Part 1. -/
private theorem part1_alg {a b c d e f u0 uB uC : ℝ} (hu0 : 0 < u0)
    (h4 : (1 - a) * u0 = b * uB + c * uC) (h5 : (1 - d) * u0 = e * uB + f * uC)
    (hU : uB < u0)
    (h2 : f * (a + b - 1) + c * (1 - d - e) < 0) :
    0 < c * e - b * f ∧
      ((1 - a) * f - (1 - d) * c) * u0 = -(c * e - b * f) * uB ∧
      ((1 - d) * b - (1 - a) * e) * u0 = -(c * e - b * f) * uC := by
  have hW : ((1 - a) * f - (1 - d) * c) * u0 = -(c * e - b * f) * uB := by
    linear_combination f * h4 - c * h5
  have hW' : ((1 - d) * b - (1 - a) * e) * u0 = -(c * e - b * f) * uC := by
    linear_combination b * h5 - e * h4
  refine ⟨?_, hW, hW'⟩
  have hk : 0 < (c * e - b * f) * (u0 - uB) := by
    have : (c * e - b * f) * (u0 - uB) =
        (-(f * (a + b - 1) + c * (1 - d - e))) * u0 := by
      linear_combination (-1 : ℝ) * hW
    rw [this]; exact mul_pos (by linarith) hu0
  exact (pos_iff_pos_of_mul_pos hk).2 (by linarith)

private theorem part1_facts (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 3, x 0 - x 1⟫ ∧ ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 0 - x 1⟫ ∧
    (1 - oblX0 x 4) * ⟪F.N 3, x 0 - x 1⟫ =
      oblX2 x 4 * ⟪F.N 3, x 2 - x 1⟫ + oblX6 x 4 * ⟪F.N 3, x 6 - x 1⟫ ∧
    (1 - oblX0 x 5) * ⟪F.N 3, x 0 - x 1⟫ =
      oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ + oblX6 x 5 * ⟪F.N 3, x 6 - x 1⟫ ∧
    oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) + oblX6 x 4 * (1 - oblX0 x 5 - oblX2 x 5) < 0 := by
  have f0 : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have k3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have k2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have i3 : ∀ v, ⟪F.N 3, x v - x 1⟫ = F.f 3 (x v) - F.f 3 (x 1) := fun v => F.inner_sub 3 v 1
  have i2 : ∀ v, ⟪F.N 2, x v - x 1⟫ = F.f 2 (x v) - F.f 2 (x 1) := fun v => F.inner_sub 2 v 1
  have e3 := inner_coord F (F.N 3)
  have e2 := inner_coord F (F.N 2)
  have u0 : ⟪F.N 3, x 0 - x 1⟫ = 0 - F.f 3 (x 1) := by rw [i3 0, F.zero 3 0 (by decide)]
  have uB : ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [i3 2, i3 0, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have h4 := e3 4
  rw [i3 4, F.zero 3 4 (by decide)] at h4
  have h5 := e3 5
  rw [i3 5, F.zero 3 5 (by decide)] at h5
  -- facet 2
  have a0 : ⟪F.N 2, x 0 - x 1⟫ = 0 - F.f 2 (x 1) := by rw [i2 0, F.zero 2 0 (by decide)]
  have a2 : ⟪F.N 2, x 2 - x 1⟫ = 0 - F.f 2 (x 1) := by rw [i2 2, F.zero 2 2 (by decide)]
  have a5 := e2 5
  rw [i2 5, F.zero 2 5 (by decide), a0, a2] at a5
  have a4 := e2 4
  rw [i2 4, a0, a2] at a4
  have a4n := F.neg 2 4 (by decide)
  refine ⟨by linarith, uB, by linear_combination u0 + h4, by linear_combination u0 + h5, ?_⟩
  set nC := ⟪F.N 2, x 6 - x 1⟫
  set kk := F.f 2 (x 1)
  -- a5: -kk = d*(-kk) + e*(-kk) + f*nC ; a4 : f4 - kk = a*(-kk) + b*(-kk) + c*nC
  have key : (-kk) * (oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) + oblX6 x 4 * (1 - oblX0 x 5 - oblX2 x 5)) =
      oblX6 x 5 * F.f 2 (x 4) := by
    linear_combination oblX6 x 4 * a5 - oblX6 x 5 * a4
  have hneg : oblX6 x 5 * F.f 2 (x 4) < 0 := mul_neg_of_pos_of_neg f0 a4n
  rw [← key] at hneg
  by_contra hc
  push Not at hc
  linarith only [hneg, mul_nonneg k2.le hc]

theorem part1_one (F : S0xFac 9 s0x_S24 x) (hW : WW x ≤ 0) : 0 ≤ Uq F ∧ (WW (x ∘ Sym.pi24) ≤ 0 → 0 ≤ Vq F) := by
  obtain ⟨hu0, hU, h4, h5, h2⟩ := part1_facts F
  obtain ⟨hΔ, hWu, hWu'⟩ := part1_alg hu0 h4 h5 hU (by linarith)
  constructor
  · unfold Uq
    apply div_nonneg _ hu0.le
    by_contra hc; push Not at hc
    have : WW x * ⟪F.N 3, x 0 - x 1⟫ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hW hu0.le
    unfold WW at this
    linarith only [hWu, this, mul_pos hΔ (neg_pos.2 hc)]
  · intro hW'
    unfold Vq
    apply div_nonneg _ hu0.le
    by_contra hc; push Not at hc
    have hW'e : WW (x ∘ Sym.pi24) = (1 - oblX0 x 5) * oblX2 x 4 - (1 - oblX0 x 4) * oblX2 x 5 := by
      simp only [WW, Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24, Sym.pi24_4, Sym.pi24_5]
    rw [hW'e] at hW'
    have : ((1 - oblX0 x 5) * oblX2 x 4 - (1 - oblX0 x 4) * oblX2 x 5) * ⟪F.N 3, x 0 - x 1⟫ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hW' hu0.le
    linarith only [hWu', this, mul_pos hΔ (neg_pos.2 hc)]

theorem part1_proof : Part1_Division := by
  intro x F s t _ hW hW'
  exact ⟨(part1_one F hW).1, (part1_one F hW).2 hW'⟩

/-! ### `r < 1` on `PW` (A128 (9)): `P4 = p (w D' - F') > 0` at `r = 1` -/

open A81 in
theorem pa_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : oblX0 x 4 < oblX0 x 3 := by
  have hCR := h.cr
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have c0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  have hK8' := A61.k8_nonpos F h.j8
  unfold A59.K8 at hK8'
  have hdf := A601.df_ge_one hCR h.q1
  have hpr := (A11.pq_pr_gt hCR h.q1 h.r1).2
  obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
  have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
    obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
  have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
  exact (A85.pureW hs ht h.s1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' hW h.p1).2

end Minimality.LeafB
