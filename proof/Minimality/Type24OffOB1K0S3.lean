module

public import Minimality.Type24OffOB1Res

/-!
# Type 24: `kJ = 0` and the facet-3 tie `S3` force parallel edges (2026-12-01)

If the four vertices `x2, x4, x5, x6` are coplanar (`kJ = det3 (x5 - x6) (x2 - x6) (x4 - x6) = 0`) and
`f3 x2 = f3 x6` (facet 3 = `0435`), then `x4 - x5` is parallel to `x2 - x6`.  Both edge vectors are orthogonal
to `N 3`; if they were independent, the plane of `2456` would be parallel to facet 3 and share `x4` with it,
putting `x6` on facet 3, against `f3 x6 < 0`.  So `K0 ∩ S3` is the parallel-edge locus (codim 2); this holds for
every type-24 polytope, without `CbarIn` (RISK-OFFOB1-1201, CBARIN AUDIT, Theorem K0S3).  Strengthens
`k0_a45_of_s3`.  Proof written by the Haiku arm of the Lean-MCP pilot.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Pure real core: a, b orthogonal to n, c = a x b with c . d = 0 and n . d != 0 forces c = 0. -/
theorem k0s3_core (a0 a1 a2 b0 b1 b2 n0 n1 n2 d0 d1 d2 : ℝ)
    (hA : a0*n0 + a1*n1 + a2*n2 = 0) (hB : b0*n0 + b1*n1 + b2*n2 = 0)
    (hD : (a1*b2 - a2*b1)*d0 + (a2*b0 - a0*b2)*d1 + (a0*b1 - a1*b0)*d2 = 0)
    (hδ : n0*d0 + n1*d1 + n2*d2 ≠ 0) :
    a1*b2 - a2*b1 = 0 ∧ a2*b0 - a0*b2 = 0 ∧ a0*b1 - a1*b0 = 0 := by
  have e0 : (a2*b0 - a0*b2)*n2 - (a0*b1 - a1*b0)*n1 = 0 := by
    linear_combination b0*hA - a0*hB
  have e1 : (a0*b1 - a1*b0)*n0 - (a1*b2 - a2*b1)*n2 = 0 := by
    linear_combination b1*hA - a1*hB
  have e2 : (a1*b2 - a2*b1)*n1 - (a2*b0 - a0*b2)*n0 = 0 := by
    linear_combination b2*hA - a2*hB
  have k0 : (a1*b2 - a2*b1) * (n0*d0 + n1*d1 + n2*d2) = 0 := by
    linear_combination n0*hD - d2*e1 + d1*e2
  have k1 : (a2*b0 - a0*b2) * (n0*d0 + n1*d1 + n2*d2) = 0 := by
    linear_combination n1*hD + d2*e0 - d0*e2
  have k2 : (a0*b1 - a1*b0) * (n0*d0 + n1*d1 + n2*d2) = 0 := by
    linear_combination n2*hD - d1*e0 + d0*e1
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp k0).resolve_right hδ
  · exact (mul_eq_zero.mp k1).resolve_right hδ
  · exact (mul_eq_zero.mp k2).resolve_right hδ

theorem k0s3_inner (u v : ℝ³) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem k0s3_cross (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) :
    cross (x 4 - x 5) (x 2 - x 6) = 0 := by
  have h45 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have h55 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have hG : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hA := F.hN 3 (x 4) (x 5)
  have hB := F.hN 3 (x 2) (x 6)
  have hC := F.hN 3 (x 4) (x 6)
  rw [h45, h55, sub_zero] at hA
  rw [hS3, sub_self] at hB
  rw [h45] at hC
  have hdN : F.N 3 0 * (x 4 - x 6) 0 + F.N 3 1 * (x 4 - x 6) 1 + F.N 3 2 * (x 4 - x 6) 2 ≠ 0 := by
    rw [← k0s3_inner]
    intro h
    linarith
  have hAc : (x 4 - x 5) 0 * F.N 3 0 + (x 4 - x 5) 1 * F.N 3 1 + (x 4 - x 5) 2 * F.N 3 2 = 0 := by
    rw [← k0s3_inner, real_inner_comm]; linarith
  have hBc : (x 2 - x 6) 0 * F.N 3 0 + (x 2 - x 6) 1 * F.N 3 1 + (x 2 - x 6) 2 * F.N 3 2 = 0 := by
    rw [← k0s3_inner, real_inner_comm]; linarith
  have K : ⟪cross (x 5 - x 6) (x 2 - x 6), x 4 - x 6⟫ = 0 := by
    unfold det3 at hkJ; exact hkJ
  rw [k0s3_inner] at K
  have hD : ((x 4 - x 5) 1 * (x 2 - x 6) 2 - (x 4 - x 5) 2 * (x 2 - x 6) 1) * (x 4 - x 6) 0
      + ((x 4 - x 5) 2 * (x 2 - x 6) 0 - (x 4 - x 5) 0 * (x 2 - x 6) 2) * (x 4 - x 6) 1
      + ((x 4 - x 5) 0 * (x 2 - x 6) 1 - (x 4 - x 5) 1 * (x 2 - x 6) 0) * (x 4 - x 6) 2 = 0 := by
    simp [cross, PiLp.sub_apply] at K ⊢
    linear_combination (-1 : ℝ) * K
  obtain ⟨c0, c1, c2⟩ := k0s3_core _ _ _ _ _ _ _ _ _ _ _ _ hAc hBc hD hdN
  simp only [PiLp.sub_apply] at c0 c1 c2
  ext k
  fin_cases k
  · simp [cross, PiLp.sub_apply]; linear_combination c0
  · simp [cross, PiLp.sub_apply]; linear_combination c1
  · simp [cross, PiLp.sub_apply]; linear_combination c2


/-- Pure real core: a x b = 0 with b != 0 gives a = l b. -/
theorem k0s3_par_core (a0 a1 a2 b0 b1 b2 : ℝ)
    (h0 : a1*b2 - a2*b1 = 0) (h1 : a2*b0 - a0*b2 = 0) (h2 : a0*b1 - a1*b0 = 0)
    (hb : b0*b0 + b1*b1 + b2*b2 ≠ 0) :
    ∃ l : ℝ, a0 = l*b0 ∧ a1 = l*b1 ∧ a2 = l*b2 := by
  refine ⟨(a0*b0 + a1*b1 + a2*b2)/(b0*b0 + b1*b1 + b2*b2), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hb]
    linear_combination b1*h2 - b2*h1
  · rw [div_mul_eq_mul_div, eq_div_iff hb]
    linear_combination b2*h0 - b0*h2
  · rw [div_mul_eq_mul_div, eq_div_iff hb]
    linear_combination b0*h1 - b1*h0

theorem k0s3_parallel (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) :
    ∃ l : ℝ, x 4 - x 5 = l • (x 2 - x 6) := by
  have hc := k0s3_cross F hkJ hS3
  have hne : x 2 - x 6 ≠ 0 := by
    intro h
    have h1 := F.hN 1 (x 2) (x 6)
    rw [h, inner_zero_right] at h1
    have a := F.neg 1 2 (by decide)
    have b := F.zero 1 6 (by decide)
    linarith
  have hb : (x 2 - x 6) 0 * (x 2 - x 6) 0 + (x 2 - x 6) 1 * (x 2 - x 6) 1 + (x 2 - x 6) 2 * (x 2 - x 6) 2 ≠ 0 := by
    intro hz
    apply hne
    have e0 : (x 2 - x 6) 0 = 0 := by nlinarith [mul_self_nonneg ((x 2 - x 6) 0), mul_self_nonneg ((x 2 - x 6) 1), mul_self_nonneg ((x 2 - x 6) 2)]
    have e1 : (x 2 - x 6) 1 = 0 := by nlinarith [mul_self_nonneg ((x 2 - x 6) 0), mul_self_nonneg ((x 2 - x 6) 1), mul_self_nonneg ((x 2 - x 6) 2)]
    have e2 : (x 2 - x 6) 2 = 0 := by nlinarith [mul_self_nonneg ((x 2 - x 6) 0), mul_self_nonneg ((x 2 - x 6) 1), mul_self_nonneg ((x 2 - x 6) 2)]
    ext k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
  have hc0 := congrArg (fun v : ℝ³ => v 0) hc
  have hc1 := congrArg (fun v : ℝ³ => v 1) hc
  have hc2 := congrArg (fun v : ℝ³ => v 2) hc
  simp [cross] at hc0 hc1 hc2
  obtain ⟨l, q0, q1, q2⟩ := k0s3_par_core _ _ _ _ _ _ hc0 hc1 hc2 hb
  refine ⟨l, ?_⟩
  ext k
  fin_cases k
  · simp; linarith
  · simp; linarith
  · simp; linarith

end Minimality.T24.OSpec
