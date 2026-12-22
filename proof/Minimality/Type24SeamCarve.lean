module

public import Minimality.Type24CornerOpen
public import Minimality.MidG0SeamS
public import Minimality.MidG0SeamT1H
public import Minimality.SeamGeView32

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.T24.SeamCarve

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame Minimality.MidAssembly
  Minimality.MidG0 Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.MidG0SeamS
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.T24.Corner Minimality.SeamGeBase
  Minimality.SeamView32Frame Minimality.SeamRoute2

/-! ### 1. Carve-out definitions and `CoreRest` split -/

/-! ### 2. Exact `γ = -(t - 1) * Dv` identity on `g = 0` (Addendum 2a / REPORT394) -/

/-- On `g = 0`, `det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) = -(t - 1) * Dv x`. -/
theorem gamma_eq_neg_t_sub_one_Dv {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) :
    det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) = -(t - 1) * Dv x := by
  have hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0 := mid_hE0 F hg
  have hG1 := G1_expand (x := x) hx3
  have hG2 := inner_G2 F hx3 hE0
  have hsw1 : det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) =
      -det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hsw2 : det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 0) =
      -det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hG2' : det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) =
      t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    rw [hsw1, hsw2] at hG2; linarith
  have hDv : Dv x = s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) -
      det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    have hc : ∀ i, x 3 i = x 0 i + s * (x 4 i - x 0 i) + t * (x 5 i - x 0 i) := fun i => by
      have := congrArg (fun v : ℝ³ => v i) hx3
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    simp only [Dv, det3_expand, PiLp.sub_apply, hc]; ring
  rw [hG1, hG2', hDv]
  ring

/-- On `g = 0` with `h5`, `ha5`, `ha56`, `⟪F.N 6, x 6 - x 0⟫ < 0` implies `1 < t`. -/
theorem t_gt_one_of_gamma_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (hγ : ⟪F.N 6, x 6 - x 0⟫ < 0) : 1 < t := by
  obtain ⟨B, A, C, hB, hA0, _⟩ := seam_base0 F hs ht hx3 hg
  have hinj := EdgeViewLink.inj_of_fac24 F
  have ht_ge : 1 ≤ t := seam_t_ge_one C hA0 hs (hinj.ne (by decide)) h5 ha5 ha56
  rcases eq_or_lt_of_le ht_ge with rfl | ht1
  · exfalso
    have hid := gamma_eq_neg_t_sub_one_Dv F hx3 hg
    simp only [sub_self, neg_zero, zero_mul] at hid
    have hdp := det_perp' (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) (F.N 6)
      (perp24 F 6 3 2 (by decide) (by decide)) (perp24 F 6 5 2 (by decide) (by decide))
    rw [hid, zero_mul] at hdp
    rcases mul_eq_zero.1 hdp.symm with hdet0 | hγ0
    · have hN7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
        have h1 : F.f 7 (x 3) - F.f 7 (x 2) = ⟪F.N 7, x 3 - x 2⟫ := F.hN 7 (x 3) (x 2)
        have hz3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
        have hz2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
        linarith
      have hN7_52 : ⟪F.N 7, x 5 - x 2⟫ < 0 := by
        have h1 : F.f 7 (x 5) - F.f 7 (x 2) = ⟪F.N 7, x 5 - x 2⟫ := F.hN 7 (x 5) (x 2)
        have hz2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
        have hn5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
        linarith
      have hcross0 : cross (x 3 - x 2) (x 5 - x 2) = 0 := by
        have hdp2 := det_perp' (x 3 - x 2) (x 5 - x 2) (cross (x 3 - x 2) (x 5 - x 2)) (F.N 6)
          (perp24 F 6 3 2 (by decide) (by decide)) (perp24 F 6 5 2 (by decide) (by decide))
        rw [hdet0, zero_mul] at hdp2
        have hn0 : ⟪F.N 6, F.N 6⟫ ≠ 0 := (nn24 F 6).ne'
        have hd0 : det3 (x 3 - x 2) (x 5 - x 2) (cross (x 3 - x 2) (x 5 - x 2)) = 0 :=
          (mul_eq_zero.1 hdp2).resolve_right hn0
        have hsq : ⟪cross (x 3 - x 2) (x 5 - x 2), cross (x 3 - x 2) (x 5 - x 2)⟫ = 0 := by
          simpa [det3] using hd0
        exact inner_self_eq_zero.1 hsq
      have hlin : ⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
          ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2) = 0 := by
        have h0 := congrArg (fun v : ℝ³ => v 0) hcross0
        have h1 := congrArg (fun v : ℝ³ => v 1) hcross0
        have h2 := congrArg (fun v : ℝ³ => v 2) hcross0
        simp only [cross, PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_sub, Pi.sub_apply] at h0 h1 h2
        have e0 : (⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
            ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2)) 0 = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          linear_combination ((x 3).ofLp 2 - (x 2).ofLp 2) * h1 - ((x 3).ofLp 1 - (x 2).ofLp 1) * h2
        have e1 : (⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
            ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2)) 1 = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          linear_combination ((x 3).ofLp 0 - (x 2).ofLp 0) * h2 - ((x 3).ofLp 2 - (x 2).ofLp 2) * h0
        have e2 : (⟪x 3 - x 2, x 3 - x 2⟫ • (x 5 - x 2) -
            ⟪x 3 - x 2, x 5 - x 2⟫ • (x 3 - x 2)) 2 = 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
          linear_combination ((x 3).ofLp 1 - (x 2).ofLp 1) * h0 - ((x 3).ofLp 0 - (x 2).ofLp 0) * h1
        ext i
        fin_cases i
        · exact e0
        · exact e1
        · exact e2
      have hpair : ⟪x 3 - x 2, x 3 - x 2⟫ * ⟪F.N 7, x 5 - x 2⟫ = 0 := by
        have := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) hlin
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hN7_32,
          mul_zero, sub_zero, inner_zero_right] at this
        exact this
      rcases mul_eq_zero.1 hpair with hu0 | hv0
      · have h32 : x 3 - x 2 = 0 := inner_self_eq_zero.1 hu0
        exact absurd (hinj (sub_eq_zero.1 h32)) (by decide)
      · exact hN7_52.ne hv0
    · exact hγ.ne hγ0
  · exact ht1

/-! ### 3. Named seam gaps and `seamCRupert_of_gaps` -/

/-! ### 4. Satisfiability smoke check -/

end Minimality.T24.SeamCarve
