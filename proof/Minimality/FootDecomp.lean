module

public import Minimality.AltitudeSum

/-!
# FootDecomp

Carbon A435 [ID-M0-MAGIC] as a general triangle identity.  Triangle `A, B, C` (Carbon: `x0, x4, x6`).
Conventions: `m0 = A - P_BC = -footVec B C A` (apex minus foot), `lamB = footLam B C A` (foot on `BC`
measured from `B`), `V = footVec A C B` (= Carbon's `V046`, foot of `B` on chord `AC` minus `B`).
Then `m0 = (|m0|^2/|A-C|^2) (A-C) + (1 - lamB) V`.  Carbon's coefficient `1 - lam4` is correct.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Kenobi

namespace Minimality.FootDecomp

/-- The apex vector `m0 = A - P_BC`. -/
noncomputable def mApex (A B C : ℝ³) : ℝ³ := -footVec B C A

/-- **[ID-M0-MAGIC]**. -/
theorem m0_decomp {A B C : ℝ³} (hAC : A ≠ C) (hBC : B ≠ C) :
    mApex A B C = (⟪mApex A B C, mApex A B C⟫ / ⟪A - C, A - C⟫) • (A - C) +
      (1 - footLam B C A) • footVec A C B := by
  obtain ⟨-, r2, r3⟩ := Minimality.AltSum.foot_rel (C := A) hBC
  obtain ⟨r1, -, -⟩ := Minimality.AltSum.foot_rel (C := B) hAC
  have hu : ⟪A - C, A - C⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 hAC)).ne'
  set u := A - C with hu_def
  set l := footLam B C A
  set mu := footLam A C B
  have hV : footVec A C B = (A - B) - mu • u := by rw [footVec_eq]
  have hf : footVec B C A = (B - A) - l • (B - C) := by rw [footVec_eq]
  have hm : mApex A B C = l • (B - C) + (A - B) := by
    unfold mApex; rw [hf]; module
  have hk : mApex A B C = (l + (1 - l) * mu) • u + (1 - l) • footVec A C B := by
    rw [hm, hV, hu_def]; module
  have hVu : ⟪footVec A C B, u⟫ = 0 := by rw [real_inner_comm]; exact r1
  have hmu : ⟪mApex A B C, u⟫ = ⟪mApex A B C, mApex A B C⟫ := by
    have h0 : mApex A B C = -footVec B C A := rfl
    have e : A - C = -(C - A) := by abel
    rw [h0, hu_def, e, inner_neg_left, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, neg_neg, r3]
  have hk2 : ⟪mApex A B C, u⟫ = (l + (1 - l) * mu) * ⟪u, u⟫ := by
    rw [hk, inner_add_left, real_inner_smul_left, real_inner_smul_left, hVu]; ring
  have hkk : l + (1 - l) * mu = ⟪mApex A B C, mApex A B C⟫ / ⟪u, u⟫ := by
    rw [eq_div_iff hu, ← hmu, hk2]
  rw [← hkk]
  exact hk

/-- Inner-product form, for every `w`. -/
theorem inner_m0_decomp {A B C : ℝ³} (hAC : A ≠ C) (hBC : B ≠ C) (w : ℝ³) :
    ⟪w, mApex A B C⟫ = (⟪mApex A B C, mApex A B C⟫ / ⟪A - C, A - C⟫) * ⟪w, A - C⟫ +
      (1 - footLam B C A) * ⟪w, footVec A C B⟫ := by
  have := congrArg (fun v => ⟪w, v⟫) (m0_decomp hAC hBC)
  simpa [inner_add_right, inner_smul_right] using this

/-- Height-difference form: `w = P i - P j` (`P : ι → ℝ³` the vertex family). -/
theorem height_diff_m0_decomp {ι : Type*} (P : ι → ℝ³) (i j : ι) {A B C : ℝ³} (hAC : A ≠ C) (hBC : B ≠ C) :
    ⟪P i - P j, mApex A B C⟫ = (⟪mApex A B C, mApex A B C⟫ / ⟪A - C, A - C⟫) * ⟪P i - P j, A - C⟫ +
      (1 - footLam B C A) * ⟪P i - P j, footVec A C B⟫ :=
  inner_m0_decomp hAC hBC _

end Minimality.FootDecomp
