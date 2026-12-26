module

public import Nopert
public import Pipeline.Similarity

@[expose] public section

/-!
# Noperts in another frame

The checker wants integer vertices, and for solids with symmetries it wants a frame where these are the permutations of the coordinates. A solid with rational vertices, or in another
frame, is similar to such a solid.
-/

namespace Compact

open Noperts.Pipeline
open scoped Matrix

/-- **A solid is a nopert if its image under a similarity is one.** The similarity is `v ↦ c + s • Q v` with a rotation `Q` and `s ≠ 0`;
for `s < 0` it contains a reflection. -/
theorem isNopert_of_similar_image (V : Finset ℝ³) (c : ℝ³) {s : ℝ} (hs : s ≠ 0) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : IsNopert (V.image fun v => c + s • Q.toEuclideanLin v)) : IsNopert V := by
  refine ⟨fun hcop => h.1 ?_, fun hR => h.2 ?_⟩
  · let g : ℝ³ →ᵃ[ℝ] ℝ³ := (s • Q.toEuclideanLin).toAffineMap + AffineMap.const ℝ ℝ³ c
    have e : ((V.image fun v => c + s • Q.toEuclideanLin v : Finset ℝ³) : Set ℝ³) = g '' (V : Set ℝ³) := by
      rw [Finset.coe_image]
      exact Set.image_congr fun v _ => by simp [g, add_comm]
    rw [e, coplanar_iff_finrank_le_two, ← AffineMap.map_vectorSpan]
    exact (Submodule.finrank_map_le _ _).trans (coplanar_iff_finrank_le_two.mp hcop)
  · have h1 := isRupert_image_add c _ (isRupert_image_smul s hs _ (isRupert_image_rotation Q hQ V hR))
    rwa [Finset.image_image, Finset.image_image] at h1

/-- **The image of a nopert under a similarity is a nopert**, also if the similarity contains a reflection. -/
theorem isNopert_image {V : Finset ℝ³} (h : IsNopert V) (c : ℝ³) {s : ℝ} (hs : s ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    IsNopert (V.image fun v => c + s • M.toEuclideanLin v) := by
  have hMM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM
  have hd : M.det * M.det = 1 := by simpa using congrArg Matrix.det hMM
  -- the inverse, with the rotation `det M • Mᵀ`
  refine isNopert_of_similar_image _ (-(s⁻¹ • Mᵀ.toEuclideanLin c)) (s := M.det * s⁻¹) (mul_ne_zero (left_ne_zero_of_mul_eq_one hd) (inv_ne_zero hs)) (Q := M.det • Mᵀ) ?_ ?_
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, hd, one_smul]
    · rw [Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin]
      linear_combination (M.det ^ 2 + 1) * hd
  · rw [Finset.image_image]
    convert h
    refine (Finset.image_congr fun v _ => ?_).trans Finset.image_id
    have e : Mᵀ.toEuclideanLin (M.toEuclideanLin v) = v := by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hMM]
    simp only [Function.comp, id, map_add, map_smul, LinearMap.smul_apply, e, smul_smul, smul_add]
    rw [mul_right_comm, hd, one_mul, mul_assoc, inv_mul_cancel_left₀ hs, hd, one_smul, neg_add_cancel_left]

/-- **A solid is a nopert if its image under a scaling is one.** -/
theorem isNopert_of_smul_image (V : Finset ℝ³) {s : ℝ} (hs : s ≠ 0) (h : IsNopert (V.image fun v => s • v)) : IsNopert V :=
  isNopert_of_similar_image V 0 hs (one_mem _) (by simpa using h)

/-- The reflection in the plane `x + y + z = 0`, then `v ↦ s v + (c, c, c)`. For solids with the permutations of the coordinates as symmetries the axis stays the same. -/
noncomputable def axisReflection (c s : ℝ) (v : ℝ³) : ℝ³ :=
  let m := 2 / 3 * (v 0 + v 1 + v 2)
  !₂[c + s * (v 0 - m), c + s * (v 1 - m), c + s * (v 2 - m)]

/-- The half turn about the axis `(1, 1, 1)`. The reflection above is this half turn, then the factor `-s`. -/
noncomputable def halfTurn : Matrix (Fin 3) (Fin 3) ℝ := !![-1/3, 2/3, 2/3; 2/3, -1/3, 2/3; 2/3, 2/3, -1/3]

theorem halfTurn_mem : halfTurn ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [halfTurn, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [halfTurn, Matrix.det_fin_three]

/-- **A solid is a nopert if its image under this reflection is one.** -/
theorem isNopert_of_axisReflection (V : Finset ℝ³) (c : ℝ) {s : ℝ} (hs : s ≠ 0) (h : IsNopert (V.image (axisReflection c s))) : IsNopert V := by
  refine isNopert_of_similar_image V !₂[c, c, c] (neg_ne_zero.mpr hs) halfTurn_mem ?_
  convert h using 2
  funext v; ext i
  fin_cases i <;> simp [axisReflection, halfTurn, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;> ring

end Compact

end
