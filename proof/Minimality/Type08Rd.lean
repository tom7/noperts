module

public import Minimality.SlideDS

@[expose] public section

/-!
# Type 08: coordinates for the set `R_d`

* `pt a b c`: a point of `ℝ³` by its coordinates.
* `IsFrame S T N`: an orthonormal frame, of either orientation; `orthoFrameMat` is the matrix with
  rows `S`, `T`, `N`.
* `hasInwardMotion_of_frame_image`: Rupertness transported back from the frame coordinates
  `x ↦ (⟪x − v, S⟫, ⟪x − v, T⟫, ⟪x − v, N⟫)`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter

/-- A point of `ℝ³` by its coordinates. -/
noncomputable def pt (a b c : ℝ) : ℝ³ := !₂[a, b, c]

@[simp] theorem pt_zero (a b c : ℝ) : pt a b c 0 = a := rfl
@[simp] theorem pt_one (a b c : ℝ) : pt a b c 1 = b := rfl
@[simp] theorem pt_two (a b c : ℝ) : pt a b c 2 = c := rfl

/-- The determinant expansion used for the slot tests in coordinates. -/
macro "rd_simp" : tactic => `(tactic| simp only [det3_expand, cross_apply_zero, cross_apply_one,
  cross_apply_two, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
  pt_zero, pt_one, pt_two])

-- Unfold the named view, motion and rim and expand the determinants.
set_option hygiene false in
macro "rd_unfold" : tactic =>
  `(tactic| (simp only [hu₀, hu₁, hω₀, hω₁, hτ₀, hτ₁, hv_def, hm_def, hf_def, hgf_def,
    hgv_def] ; rd_simp))

/-- An orthonormal frame `S, T, N` (any orientation). -/
def IsFrame (S T N : ℝ³) : Prop :=
  ⟪S, S⟫ = 1 ∧ ⟪T, T⟫ = 1 ∧ ⟪N, N⟫ = 1 ∧ ⟪S, T⟫ = 0 ∧ ⟪S, N⟫ = 0 ∧ ⟪T, N⟫ = 0

/-- The matrix with rows `S`, `T`, `N`. -/
noncomputable def orthoFrameMat (S T N : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![S 0, S 1, S 2], ![T 0, T 1, T 2], ![N 0, N 1, N 2]]

theorem orthoFrameMat_apply (S T N x : ℝ³) :
    (orthoFrameMat S T N).toEuclideanLin x = pt ⟪x, S⟫ ⟪x, T⟫ ⟪x, N⟫ := by
  ext i; fin_cases i <;>
    simp [orthoFrameMat, pt, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, PiLp.inner_apply]

theorem IsFrame.mul_transpose {S T N : ℝ³} (h : IsFrame S T N) :
    orthoFrameMat S T N * (orthoFrameMat S T N)ᵀ = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2 h3 h4 h5 h6
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination h1 | linear_combination h2 | linear_combination h3 |
      linear_combination h4 | linear_combination h5 | linear_combination h6

/-- Local Rupertness transported back from the frame coordinates `x ↦ (⟪x − v, S⟫, ⟪x − v, T⟫,
⟪x − v, N⟫)` (an isometry, possibly orientation-reversing). -/
theorem isLocallyRupert_of_frame_image (V : Finset ℝ³) {v S T N : ℝ³} (hF : IsFrame S T N)
    (h : IsLocallyRupert (V.image fun x => (orthoFrameMat S T N).toEuclideanLin (x - v))) : IsLocallyRupert V := by
  classical
  set A := orthoFrameMat S T N
  have hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr hF.mul_transpose
  have hAA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have hAt : Aᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact hAA
  have := isLocallyRupert_image_similarity v 1 one_ne_zero Aᵀ hAt _ h
  rw [Finset.image_image] at this
  have hcomp : ((fun x => v + (1 : ℝ) • Aᵀ.toEuclideanLin x) ∘
      fun x => A.toEuclideanLin (x - v)) = id := by
    funext x
    simp only [Function.comp_apply, one_smul, id]
    have : Aᵀ.toEuclideanLin (A.toEuclideanLin (x - v)) = x - v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hAA]
    rw [this]; abel
  rwa [hcomp, Finset.image_id] at this

/-- An inward motion, transported back from the frame coordinates `x ↦ (⟪x − v, S⟫, ⟪x − v, T⟫,
⟪x − v, N⟫)` (an isometry, possibly orientation-reversing). -/
theorem hasInwardMotion_of_frame_image (V : Finset ℝ³) {v S T N : ℝ³} (hF : IsFrame S T N)
    (h : HasInwardMotion (V.image fun x => (orthoFrameMat S T N).toEuclideanLin (x - v))) : HasInwardMotion V := by
  classical
  set A := orthoFrameMat S T N
  have hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr hF.mul_transpose
  have hAA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have hAt : Aᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact hAA
  have := hasInwardMotion_image_similarity v 1 one_ne_zero Aᵀ hAt _ h
  rw [Finset.image_image] at this
  have hcomp : ((fun x => v + (1 : ℝ) • Aᵀ.toEuclideanLin x) ∘
      fun x => A.toEuclideanLin (x - v)) = id := by
    funext x
    simp only [Function.comp_apply, one_smul, id]
    have : Aᵀ.toEuclideanLin (A.toEuclideanLin (x - v)) = x - v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hAA]
    rw [this]; abel
  rwa [hcomp, Finset.image_id] at this

/-! ### The `R_d` conditions along an edge view, and the two type-08 closings -/

end Minimality

end
