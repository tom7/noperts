module

public import MinimalityExtra
public import MinimalityExtra.SectionShadow
public import MinimalityExtra.ContactScreen

/-!
# Passages on screens with skew axes

A certificate for a passage that needs no square roots. A screen is given by two vectors `p 0`, `p 1`, which do not have to be perpendicular or of length 1. Two screens can be compared if their pairs of vectors have the same products.

- `exists_orthonormal_axes`: Two such screens are the same linear map after two screens with orthonormal axes.
- `passageWithSkewAxesIsRupert`: The certificate with vectors.
- `isRupert_of_gram`: The certificate in coordinates, with any two matrices `P₁`, `P₂` such that `P₁ G⁻¹ P₁ᵀ = P₂ G⁻¹ P₂ᵀ`.
- `passageInCoordinatesIsRupert`: The certificate in coordinates, with the two matrices `P (1 - A)` and `P (1 + A)`.
- `mem_interior_of_triangle`: A test for a point in the interior, with three determinants.
- `Example.cube_isRupert`: The cube, with rational numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Matrix Minimality

namespace MinimalityExtra

namespace SkewAxes

open SectionShadow

/-- The picture on the screen with the axes `p 0`, `p 1`, which can be any two vectors. -/
noncomputable def picture (p : Fin 2 → ℝ³) : ℝ³ →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x k := ⟪p k, x⟫
  map_add' x y := by ext k; simp [inner_add_right]
  map_smul' c x := by ext k; simp [inner_smul_right]

theorem picture_apply (p : Fin 2 → ℝ³) (x : ℝ³) (k : Fin 2) : picture p x k = ⟪p k, x⟫ := rfl

/-- If the picture is not flat, then the axes are independent. -/
theorem linearIndependent_of_surjective {p : Fin 2 → ℝ³} (h : Function.Surjective (picture p)) : LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨x, hx⟩ := h (Pi.single i 1)
  have h1 : ⟪∑ k, g k • p k, x⟫ = ∑ k, g k * picture p x k := by simp only [sum_inner, real_inner_smul_left, picture_apply]
  rw [hg, inner_zero_left, hx] at h1
  simpa [Pi.single_apply] using h1.symm

/-- A set with an inner picture point is seen by a surjective map. -/
theorem surjective_of_interior {p : Fin 2 → ℝ³} {K : Set ℝ³} (h : (interior (picture p '' K)).Nonempty) : Function.Surjective (picture p) := by
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_nonempty_interior' _ (h.mono (interior_mono ?_))
  rintro _ ⟨x, -, rfl⟩
  exact ⟨x, rfl⟩

/-- **Two screens with the same products.** They are the same linear map after two screens with orthonormal axes. -/
theorem exists_orthonormal_axes {p q : Fin 2 → ℝ³} (hp : LinearIndependent ℝ p) (h : ∀ i j, ⟪p i, p j⟫ = ⟪q i, q j⟫) :
    ∃ e f : Fin 2 → ℝ³, Orthonormal ℝ e ∧ Orthonormal ℝ f ∧ ∃ B : ℝ² →ₗ[ℝ] (Fin 2 → ℝ),
      (∀ x, picture p x = B (screen e x)) ∧ ∀ x, picture q x = B (screen f x) := by
  obtain ⟨L, hL⟩ := ContactScreen.exists_linearIsometry_of_inner h
  let S := Submodule.span ℝ (Set.range p)
  have hd : Module.finrank ℝ S = 2 := by simpa using finrank_span_eq_card hp
  let u : OrthonormalBasis (Fin 2) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hd)
  let e : Fin 2 → ℝ³ := fun m => (u m : ℝ³)
  have he : Orthonormal ℝ e := u.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  let r : Fin 2 → Fin 2 → ℝ := fun k m => u.repr ⟨p k, Submodule.subset_span ⟨k, rfl⟩⟩ m
  have hr : ∀ k, p k = ∑ m, r k m • e m := by
    intro k
    have := congrArg (Subtype.val) (u.sum_repr ⟨p k, Submodule.subset_span ⟨k, rfl⟩⟩)
    simpa [r, e] using this.symm
  have hq : ∀ k, q k = ∑ m, r k m • L (e m) := by
    intro k
    rw [← hL k, hr k]; simp only [map_sum, map_smul]
  refine ⟨e, fun m => L (e m), he, he.comp_linearIsometry L, (Matrix.of r).mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap, fun x => ?_, fun x => ?_⟩
  · ext k
    rw [picture_apply, hr k, sum_inner]
    change _ = ∑ m, r k m * screen e x m
    exact sum_congr rfl fun m _ => by rw [real_inner_smul_left, screen_apply]
  · ext k
    rw [picture_apply, hq k, sum_inner]
    change _ = ∑ m, r k m * screen (fun m => L (e m)) x m
    exact sum_congr rfl fun m _ => by rw [real_inner_smul_left, screen_apply]

/-- The certificate with vectors, for the picture of the convex hull. -/
theorem isRupert_of_pictures {V : Finset ℝ³} {p q : Fin 2 → ℝ³} (b : Fin 2 → ℝ) (h : ∀ i j, ⟪p i, p j⟫ = ⟪q i, q j⟫)
    (hV : ∀ x ∈ V, picture q x + b ∈ interior (picture p '' convexHull ℝ (V : Set ℝ³))) : IsRupert V := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨1, one_mem _, 0, 1, one_mem _, ?_⟩
    simp
  have hs := surjective_of_interior ⟨_, hV x₀ hx₀⟩
  obtain ⟨e, f, he, hf, B, hB, hB'⟩ := exists_orthonormal_axes (linearIndependent_of_surjective hs) h
  have hBs : Function.Surjective B := fun z => by
    obtain ⟨x, hx⟩ := hs z
    exact ⟨screen e x, by rw [← hB, hx]⟩
  have hBi : Function.Injective B := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hBs
  let E : ℝ² ≃L[ℝ] (Fin 2 → ℝ) := (LinearEquiv.ofBijective B ⟨hBi, hBs⟩).toContinuousLinearEquiv
  have hE : ∀ z, E z = B z := fun z => rfl
  refine isRupert_of_screens hf he (E.symm b) fun x hx => ?_
  have h1 : picture p '' convexHull ℝ (V : Set ℝ³) = E '' (screen e '' convexHull ℝ (V : Set ℝ³)) := by
    rw [Set.image_image]
    exact Set.image_congr fun y _ => hB y
  have h2 := hV x hx
  have h3 : picture q x + b = E (E.symm b + screen f x) := by
    rw [map_add, E.apply_symm_apply, hE, ← hB', add_comm]
  rw [h1, h3] at h2
  have h4 := (E.toHomeomorph.image_interior (screen e '' convexHull ℝ (V : Set ℝ³))).symm.subset h2
  obtain ⟨z, hz, hz'⟩ := h4
  rwa [← E.injective hz']

end SkewAxes

open SkewAxes

/-- `PassageWithSkewAxesIsRupert` is true. -/
theorem passageWithSkewAxesIsRupert : PassageWithSkewAxesIsRupert := by
  intro V p q b h hV
  refine isRupert_of_pictures b h fun x hx => ?_
  rw [(picture p).image_convexHull]
  exact hV x hx

namespace SkewAxes

/-- **The certificate in coordinates, with two matrices.** The matrix `N` is the inverse of the matrix of the products `⟪a k, a l⟫`. -/
theorem isRupert_of_gram {ι : Type*} [Fintype ι] {a : Fin 3 → ℝ³} (c : ι → Fin 3 → ℝ) {P₁ P₂ : Matrix (Fin 2) (Fin 3) ℝ} {N : Matrix (Fin 3) (Fin 3) ℝ} (b : Fin 2 → ℝ)
    (hN : (Matrix.of fun k l => ⟪a k, a l⟫) * N = 1) (hP : P₁ * N * P₁ᵀ = P₂ * N * P₂ᵀ)
    (h : ∀ i, P₂ *ᵥ c i + b ∈ interior (convexHull ℝ (Set.range fun j => P₁ *ᵥ c j))) : IsRupert (univ.image fun i => ∑ k, c i k • a k) := by
  set G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k l => ⟪a k, a l⟫ with hG
  have hN' : N * G = 1 := mul_eq_one_comm.1 hN
  have hGt : Gᵀ = G := by ext k l; simp [hG, real_inner_comm]
  have hNt : Nᵀ = N := by
    have h1 : Nᵀ * G = 1 := by rw [← hGt, ← transpose_mul, hN, transpose_one]
    calc Nᵀ = Nᵀ * (G * N) := by rw [hN, mul_one]
      _ = N := by rw [← Matrix.mul_assoc, h1, one_mul]
  let v : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ³ := fun P k => ∑ m, (P * N) k m • a m
  have hv : ∀ P k l, ⟪v P k, a l⟫ = P k l := by
    intro P k l
    have h1 : ⟪v P k, a l⟫ = (P * N * G) k l := by simp only [v, sum_inner, real_inner_smul_left, Matrix.mul_apply (M := P * N), hG, of_apply]
    rw [h1, Matrix.mul_assoc, hN', Matrix.mul_one]
  have hvv : ∀ P k l, ⟪v P k, v P l⟫ = (P * N * Pᵀ) k l := by
    intro P k l
    have h1 : ⟪v P k, v P l⟫ = (P * (P * N)ᵀ) k l := by
      conv_lhs => rw [show v P l = ∑ m, (P * N) l m • a m from rfl]
      simp only [inner_sum, real_inner_smul_right, hv, Matrix.mul_apply (M := P), transpose_apply]
      exact sum_congr rfl fun m _ => mul_comm _ _
    rw [h1, transpose_mul, hNt, ← Matrix.mul_assoc]
  have hpic : ∀ P i, picture (v P) (∑ k, c i k • a k) = P *ᵥ c i := by
    intro P i
    ext k
    simp only [picture_apply, inner_sum, real_inner_smul_right, hv, mulVec, dotProduct]
    exact sum_congr rfl fun m _ => mul_comm _ _
  refine isRupert_of_pictures (p := v P₁) (q := v P₂) b (fun i j => by rw [hvv, hvv, hP]) fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  rw [(picture (v P₁)).image_convexHull, coe_image, coe_univ, Set.image_univ, ← Set.range_comp, hpic]
  convert h i using 4
  exact funext fun j => hpic P₁ j

/-- The matrix of the products of a basis is invertible. -/
theorem exists_inverse {a : Fin 3 → ℝ³} (ha : LinearIndependent ℝ a) : ∃ N, (Matrix.of fun k l => ⟪a k, a l⟫) * N = 1 := by
  have h : IsUnit (Matrix.of fun k l => ⟪a k, a l⟫ : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin (Matrix.of fun k l => ⟪a k, a l⟫))).2 ?_
    intro z hz
    have h1 : ⟪∑ k, z k • a k, ∑ k, z k • a k⟫ = z ⬝ᵥ ((Matrix.of fun k l => ⟪a k, a l⟫) *ᵥ z) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, mulVec, of_apply, mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [real_inner_comm]; ring
    rw [show (Matrix.of fun k l => ⟪a k, a l⟫) *ᵥ z = 0 from hz, dotProduct_zero, inner_self_eq_zero] at h1
    exact funext (Fintype.linearIndependent_iff.1 ha z h1)
  exact ⟨_, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)⟩

/-- The two matrices `P (1 - A)` and `P (1 + A)` satisfy the hypothesis of `isRupert_of_gram`. -/
theorem gram_eq {G A N : Matrix (Fin 3) (Fin 3) ℝ} (P : Matrix (Fin 2) (Fin 3) ℝ) (hGt : Gᵀ = G) (hN : G * N = 1) (hA : (G * A)ᵀ = -(G * A)) :
    P * (1 - A) * N * (P * (1 - A))ᵀ = P * (1 + A) * N * (P * (1 + A))ᵀ := by
  have hN' : N * G = 1 := mul_eq_one_comm.1 hN
  have h1 : N * Aᵀ = -(A * N) := by
    calc N * Aᵀ = N * (Aᵀ * Gᵀ) * N := by rw [hGt, Matrix.mul_assoc, Matrix.mul_assoc Aᵀ, hN, mul_one]
      _ = -(N * G * A * N) := by rw [← transpose_mul, hA]; simp only [mul_neg, neg_mul, Matrix.mul_assoc]
      _ = -(A * N) := by rw [hN', one_mul]
  have h2 : (1 - A) * N * (1 - A)ᵀ = (1 + A) * N * (1 + A)ᵀ := by
    have e1 : (1 - A) * N * (1 - A)ᵀ = N - A * N - (N * Aᵀ - A * (N * Aᵀ)) := by
      rw [transpose_sub, transpose_one]; noncomm_ring
    have e2 : (1 + A) * N * (1 + A)ᵀ = N + A * N + (N * Aᵀ + A * (N * Aᵀ)) := by
      rw [transpose_add, transpose_one]; noncomm_ring
    rw [e1, e2, h1]; noncomm_ring
  calc P * (1 - A) * N * (P * (1 - A))ᵀ = P * ((1 - A) * N * (1 - A)ᵀ) * Pᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = P * (1 + A) * N * (P * (1 + A))ᵀ := by rw [h2]; simp only [transpose_mul, Matrix.mul_assoc]

end SkewAxes

/-- `PassageInCoordinatesIsRupert` is true. -/
theorem passageInCoordinatesIsRupert : PassageInCoordinatesIsRupert := by
  intro n a c P A b ha hA h
  obtain ⟨N, hN⟩ := exists_inverse ha
  exact isRupert_of_gram c b hN (gram_eq P (by ext k l; simp [real_inner_comm]) hN hA) h

namespace SkewAxes

theorem convex_three {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K) {x y z : E} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) : α • x + β • y + γ • z ∈ K := by
  have := hK.sum_mem (t := univ) (w := ![α, β, γ]) (z := ![x, y, z]) (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

/-- A point strictly on the left of the three sides of a triangle is in the interior of each convex set that contains the corners. -/
theorem mem_interior_of_triangle {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K) {x y z s : Fin 2 → ℝ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (h1 : 0 < (y 0 - x 0) * (s 1 - x 1) - (y 1 - x 1) * (s 0 - x 0)) (h2 : 0 < (z 0 - y 0) * (s 1 - y 1) - (z 1 - y 1) * (s 0 - y 0))
    (h3 : 0 < (x 0 - z 0) * (s 1 - z 1) - (x 1 - z 1) * (s 0 - z 0)) : s ∈ interior K := by
  let U : Set (Fin 2 → ℝ) := {s | 0 < (y 0 - x 0) * (s 1 - x 1) - (y 1 - x 1) * (s 0 - x 0) ∧ 0 < (z 0 - y 0) * (s 1 - y 1) - (z 1 - y 1) * (s 0 - y 0) ∧
    0 < (x 0 - z 0) * (s 1 - z 1) - (x 1 - z 1) * (s 0 - z 0)}
  have ho : ∀ a b c d : ℝ, IsOpen {s : Fin 2 → ℝ | 0 < a * (s 1 - b) - c * (s 0 - d)} := fun a b c d => isOpen_lt (by fun_prop) (by fun_prop)
  have hU : IsOpen U := (ho _ _ _ _).inter ((ho _ _ _ _).inter (ho _ _ _ _))
  refine interior_maximal (t := U) ?_ hU ⟨h1, h2, h3⟩
  rintro s ⟨h1, h2, h3⟩
  set α := (z 0 - y 0) * (s 1 - y 1) - (z 1 - y 1) * (s 0 - y 0) with hα
  set β := (x 0 - z 0) * (s 1 - z 1) - (x 1 - z 1) * (s 0 - z 0) with hβ
  set γ := (y 0 - x 0) * (s 1 - x 1) - (y 1 - x 1) * (s 0 - x 0) with hγ
  have hD : 0 < α + β + γ := by positivity
  have hs : s = (α / (α + β + γ)) • x + (β / (α + β + γ)) • y + (γ / (α + β + γ)) • z := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    fin_cases k <;> simp only [hα, hβ, hγ, Fin.zero_eta, Fin.mk_one] <;> ring
  rw [hs]
  exact convex_three hK hx hy hz (by positivity) (by positivity) (by positivity) (by field_simp)

namespace Example

/-- The vertices of the cube with the edge 2. -/
def cube : Fin 8 → Fin 3 → ℝ := ![![-1, -1, -1], ![-1, -1, 1], ![-1, 1, -1], ![-1, 1, 1], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1]]

/-- **The cube is Rupert**, by `PassageInCoordinatesIsRupert` with small rational numbers: The matrix `P` has the rows `(34, 13, -1)` and `(-7, 26, -17)`, the matrix `5 A` is the cross product with `(-3, -1, 2)`, and `b = 0`. -/
theorem cube_isRupert : IsRupert (univ.image fun i => ∑ k, cube i k • EuclideanSpace.single k (1 : ℝ)) := by
  have e₁ : (!![34, 13, -1; -7, 26, -17] : Matrix (Fin 2) (Fin 3) ℝ) * (1 - (!![0, -2 / 5, -1 / 5; 2 / 5, 0, 3 / 5; 1 / 5, -3 / 5, 0] : Matrix (Fin 3) (Fin 3) ℝ)) = !![29, 26, -2; -14, 13, -34] := by
    ext k l; fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have e₂ : (!![34, 13, -1; -7, 26, -17] : Matrix (Fin 2) (Fin 3) ℝ) * (1 + (!![0, -2 / 5, -1 / 5; 2 / 5, 0, 3 / 5; 1 / 5, -3 / 5, 0] : Matrix (Fin 3) (Fin 3) ℝ)) = !![39, 0, 0; 0, 39, 0] := by
    ext k l; fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  refine passageInCoordinatesIsRupert 8 (fun k => EuclideanSpace.single k 1) cube !![34, 13, -1; -7, 26, -17]
    !![0, -2 / 5, -1 / 5; 2 / 5, 0, 3 / 5; 1 / 5, -3 / 5, 0] 0 (EuclideanSpace.orthonormal_single).linearIndependent ?_ ?_
  · have hG : (Matrix.of fun k l => ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)⟫ : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      ext k l; rw [Matrix.of_apply, orthonormal_iff_ite.1 EuclideanSpace.orthonormal_single, Matrix.one_apply]
    simp only [hG, one_mul]
    ext k l; fin_cases k <;> fin_cases l <;> norm_num
  · intro i
    rw [e₁, e₂]
    let t : Fin 8 → Fin 8 × Fin 8 × Fin 8 := ![(0, 1, 5), (0, 1, 5), (0, 1, 2), (0, 1, 2), (0, 5, 7), (0, 5, 7), (0, 6, 2), (0, 6, 2)]
    refine mem_interior_of_triangle (convex_convexHull ℝ _) (subset_convexHull ℝ _ ⟨(t i).1, rfl⟩) (subset_convexHull ℝ _ ⟨(t i).2.1, rfl⟩)
      (subset_convexHull ℝ _ ⟨(t i).2.2, rfl⟩) ?_ ?_ ?_ <;>
    fin_cases i <;> norm_num [t, cube, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Example

end SkewAxes

end MinimalityExtra
