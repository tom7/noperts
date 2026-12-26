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

/-- **A solid is a nopert if its image under a scaling is one.** -/
theorem isNopert_of_smul_image (V : Finset ℝ³) {s : ℝ} (hs : s ≠ 0) (h : IsNopert (V.image fun v => s • v)) : IsNopert V :=
  isNopert_of_similar_image V 0 hs (one_mem _) (by simpa using h)

end Compact

end
