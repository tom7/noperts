module

public import Nopert
public import Minimality
public import Pipeline.Similarity

/-!
# Geometric lemmas for the Septopert family

Two ways to see that a point set is not a nopert:

* `not_isNopert_of_mem_convexHull_erase`: one of seven points is a convex combination of
  the others, so at most 6 points span the same hull, and every solid with at
  most 6 points is Rupert (`isRupert_of_card_le_six`);
* `isRupert_of_forall_mem_interior` with `mem_interior_convexHull_of_next`: an
  explicit Rupert passage. Some points of the outer shadow, each with a successor,
  are given, and every point of the inner shadow lies strictly to the left of the way
  from each of them to its successor.

Also `isNopert_of_isNopert_image`: being a nopert is invariant under
`v ↦ c + s • v` with `s ≠ 0` (translations, scalings, the point reflection), and
`quatRot_mem_SO3`: a nonzero quaternion `q` gives the rotation
`M(q) / |q|²` (`quatMat`), rational when `q` is.
-/

@[expose] public section

namespace SeptopertFamily

open scoped RealInnerProductSpace Matrix

/-! ### Similarities -/

theorem coplanar_image_affine {X : Set ℝ³} (g : ℝ³ →ᵃ[ℝ] ℝ³) (h : Coplanar ℝ X) :
    Coplanar ℝ (g '' X) := by
  rw [coplanar_iff_finrank_le_two] at h ⊢
  rw [← AffineMap.map_vectorSpan]
  exact (Submodule.finrank_map_le _ _).trans h

/-- Being a nopert is invariant under `v ↦ c + s • v`, `s ≠ 0`. -/
theorem isNopert_of_isNopert_image (V : Finset ℝ³) (c : ℝ³) (s : ℝ) (hs : s ≠ 0)
    (h : IsNopert (V.image fun v => c + s • v)) : IsNopert V := by
  refine ⟨fun hcop => h.1 ?_, fun hR => h.2 ?_⟩
  · let g : ℝ³ →ᵃ[ℝ] ℝ³ :=
      (s • (LinearMap.id : ℝ³ →ₗ[ℝ] ℝ³)).toAffineMap + AffineMap.const ℝ ℝ³ c
    have hg : ∀ v, g v = c + s • v := fun v => by
      simp [g, add_comm]
    have := coplanar_image_affine g hcop
    rw [Finset.coe_image]
    convert this using 1
    ext v
    simp [hg]
  · have h1 := Noperts.Pipeline.isRupert_image_smul s hs V hR
    have h2 := Noperts.Pipeline.isRupert_image_add c _ h1
    rwa [Finset.image_image] at h2

/-! ### A point inside the hull of the others -/

/-- If point `i` of `f` is a convex combination of the other points, the
points are not a nopert. -/
theorem not_isNopert_of_mem_convexHull_erase (f : Fin 7 → ℝ³) (i : Fin 7)
    (hi : f i ∈ convexHull ℝ (((Finset.univ.erase i).image f : Finset ℝ³) : Set ℝ³)) :
    ¬ IsNopert (Finset.univ.image f) := by
  intro hN
  set V' := (Finset.univ.erase i).image f
  have hsub : ((Finset.univ.image f : Finset ℝ³) : Set ℝ³) ⊆ convexHull ℝ (V' : Set ℝ³) := by
    intro v hv
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv
    obtain ⟨k, rfl⟩ := hv
    by_cases hk : k = i
    · subst hk; exact hi
    · apply subset_convexHull
      rw [Finset.mem_coe]
      exact Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  have hhull : convexHull ℝ ((Finset.univ.image f : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ (V' : Set ℝ³) := by
    apply le_antisymm
    · exact convexHull_min hsub (convex_convexHull ℝ _)
    · apply convexHull_mono
      intro v hv
      simp only [V', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv
      obtain ⟨k, -, rfl⟩ := hv
      simp
  have hint := (not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1
  rw [hhull] at hint
  have hcard : V'.card ≤ 6 := by
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hR := isRupert_of_card_le_six V' hcard
    ((not_coplanar_iff_interior_convexHull_nonempty _).mpr hint)
  exact hN.2 ((Minimality.isRupert_congr_hull hhull).mpr hR)

/-! ### Rupert passages -/

/-- A passage: if every inner shadow point of a vertex lies in the interior of
the convex hull of the outer shadow points of the vertices, the set is Rupert. -/
theorem isRupert_of_forall_mem_interior (V : Finset ℝ³) {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ}
    (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3) (o : ℝ²)
    (h : ∀ v ∈ V, o + proj_xy (Ri.toEuclideanLin v) ∈
      interior (convexHull ℝ ((fun p => proj_xy (Ro.toEuclideanLin p)) '' (V : Set ℝ³)))) :
    IsRupert V := by
  refine ⟨Ri, hRi, o, Ro, hRo, ?_⟩
  dsimp only
  let fi : ℝ³ →ᵃ[ℝ] ℝ² :=
    (Minimality.projL ∘ₗ (Ri.toEuclideanLin : ℝ³ →ₗ[ℝ] ℝ³)).toAffineMap + AffineMap.const ℝ ℝ³ o
  let fo : ℝ³ →ₗ[ℝ] ℝ² := Minimality.projL ∘ₗ (Ro.toEuclideanLin : ℝ³ →ₗ[ℝ] ℝ³)
  have hfi : ∀ p, fi p = o + proj_xy (Ri.toEuclideanLin p) := fun p => by
    simp [fi, Minimality.projL_apply, add_comm]
  have hfo : ∀ p, fo p = proj_xy (Ro.toEuclideanLin p) := fun p => by
    simp [fo, Minimality.projL_apply]
  have hin : { x | ∃ p ∈ convexHull ℝ (V : Set ℝ³), o + proj_xy (Ri.toEuclideanLin p) = x } =
      convexHull ℝ (fi '' (V : Set ℝ³)) := by
    rw [← AffineMap.image_convexHull]
    ext x; simp [hfi]
  have hout : { x | ∃ p ∈ convexHull ℝ (V : Set ℝ³), proj_xy (Ro.toEuclideanLin p) = x } =
      convexHull ℝ ((fun p => proj_xy (Ro.toEuclideanLin p)) '' (V : Set ℝ³)) := by
    have := LinearMap.image_convexHull fo (V : Set ℝ³)
    have e : (fo : ℝ³ → ℝ²) = fun p => proj_xy (Ro.toEuclideanLin p) := funext hfo
    rw [e] at this
    rw [← this]
    ext x; simp
  rw [hin, hout]
  apply convexHull_min _ (convex_convexHull ℝ _).interior
  rintro _ ⟨v, hv, rfl⟩
  rw [hfi]
  exact h v hv

/-- The cross product `u × v = u₀ v₁ − u₁ v₀` of the plane. -/
def cross2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

/-- **A point inside a hull.** Finitely many points, each with a successor among them. If `p` lies strictly to the left of the way from each point to its
successor, then `p` lies in the interior of the hull. The points don't have to be the corners of a convex polygon, or be in order.

Otherwise a line separates `p` from the hull. In the coordinates `g` along the line and `f > 0` across it, with the origin `p`, the quotient `g / f`
decreases from each point to its successor. But it has a smallest value. -/
theorem mem_interior_convexHull_of_next {ι : Type*} [Finite ι] [Nonempty ι] (q : ι → ℝ²) (next : ι → ι) (p : ℝ²)
    (h : ∀ i, 0 < cross2 (q i - p) (q (next i) - p)) : p ∈ interior (convexHull ℝ (Set.range q)) := by
  have key : ∀ y : ℝ², (∀ i, 0 < cross2 (q i - y) (q (next i) - y)) → y ∈ convexHull ℝ (Set.range q) := by
    intro y hy
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) ((Set.finite_range q).isClosed_convexHull ℝ) hn
    have e : ∀ v : ℝ², f v = v 0 * f (EuclideanSpace.single 0 1) + v 1 * f (EuclideanSpace.single 1 1) := by
      intro v
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1; ext i; fin_cases i <;> simp
    have pos : ∀ i, 0 < f (q i - y) := fun i => by
      rw [map_sub]; linarith [hf _ (subset_convexHull ℝ _ (Set.mem_range_self i))]
    set α := f (EuclideanSpace.single 0 1)
    set β := f (EuclideanSpace.single 1 1)
    let g : ℝ² → ℝ := fun v => v 0 * β - v 1 * α
    have hαβ : 0 < α ^ 2 + β ^ 2 := by
      by_contra h0
      have h1 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have h2 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
      have := pos (Classical.arbitrary ι)
      rw [e, h1, h2] at this
      simp at this
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => g (q i - y) / f (q i - y)
    have h1 := (div_le_div_iff₀ (pos i) (pos (next i))).1 (hi (next i))
    have h2 := mul_pos hαβ (hy i)
    rw [e (q i - y), e (q (next i) - y)] at h1
    simp only [g, cross2] at h1 h2
    linarith
  have hc : ∀ P Q : ℝ², Continuous fun y : ℝ² => cross2 (P - y) (Q - y) := fun P Q => by
    have h0 : Continuous fun y : ℝ² => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun y : ℝ² => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    simp only [cross2, PiLp.sub_apply]
    fun_prop
  have hU : IsOpen {y : ℝ² | ∀ i, 0 < cross2 (q i - y) (q (next i) - y)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc _ _)
  exact interior_maximal (show {y : ℝ² | ∀ i, 0 < cross2 (q i - y) (q (next i) - y)} ⊆ _ from fun y hy => key y hy) hU h

/-! ### Quaternion rotations -/

/-- The quaternion matrix: `M(q) = |q|² R(q)` for the rotation `R(q)` of the
quaternion `q = (w, x, y, z)`. -/
def quatMat {R : Type*} [CommRing R] (q : Fin 4 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![q 0 * q 0 + q 1 * q 1 - q 2 * q 2 - q 3 * q 3, 2 * (q 1 * q 2 - q 0 * q 3),
      2 * (q 1 * q 3 + q 0 * q 2);
     2 * (q 1 * q 2 + q 0 * q 3), q 0 * q 0 - q 1 * q 1 + q 2 * q 2 - q 3 * q 3,
      2 * (q 2 * q 3 - q 0 * q 1);
     2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1),
      q 0 * q 0 - q 1 * q 1 - q 2 * q 2 + q 3 * q 3]

/-- `|q|²`. -/
def quatNorm {R : Type*} [CommRing R] (q : Fin 4 → R) : R :=
  q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3

/-- The rotation of a nonzero real quaternion. -/
noncomputable def quatRot (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (quatNorm q)⁻¹ • quatMat q

theorem quatMat_mul_transpose {R : Type*} [CommRing R] (q : Fin 4 → R) :
    quatMat q * (quatMat q)ᵀ = (quatNorm q ^ 2) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, quatNorm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_quatMat {R : Type*} [CommRing R] (q : Fin 4 → R) :
    (quatMat q).det = quatNorm q ^ 3 := by
  simp [quatMat, quatNorm, Matrix.det_fin_three]
  ring

theorem quatRot_mem_SO3 (q : Fin 4 → ℝ) (hq : quatNorm q ≠ 0) : quatRot q ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · unfold quatRot
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, quatMat_mul_transpose,
      smul_smul, smul_smul]
    convert one_smul ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ) using 2
    field_simp
  · unfold quatRot
    rw [Matrix.det_smul, det_quatMat]
    simp only [Fintype.card_fin]
    field_simp

end SeptopertFamily

end
