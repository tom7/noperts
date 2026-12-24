module

public import Nopert
public import Pipeline.Similarity
public import Rupert.LocallyRupert
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Locally Rupert solids

A solid is *locally Rupert* (`IsLocallyRupert`, `Rupert/LocallyRupert.lean`) if it has passages arbitrarily close to the trivial
position. Such a solid is Rupert (`IsLocallyRupert.isRupert`). A *local nopert* (`IsLocalNopert`) is a
solid that is not locally Rupert, so every nopert is one (`IsNopert.isLocalNopert`).

Being locally Rupert depends only on the convex hull (`isLocallyRupert_of_convexHull_eq`) and is
invariant under similarities (`isLocallyRupert_image_similarity`).
-/

open scoped Matrix

/-- A *local nopert*: a finite set of points that do not all lie in one plane and whose convex hull
is not locally Rupert. -/
def IsLocalNopert (V : Finset ℝ³) : Prop :=
  ¬ Coplanar ℝ (V : Set ℝ³) ∧ ¬ IsLocallyRupert V

/-- A locally Rupert solid is Rupert. -/
theorem IsLocallyRupert.isRupert {V : Finset ℝ³} (h : IsLocallyRupert V) : IsRupert V := by
  obtain ⟨R₁, hR₁, o, R₂, hR₂, -, -, hsub⟩ := h 1 one_pos
  exact ⟨R₁, hR₁, o, R₂, hR₂, hsub⟩

/-- Every nopert is a local nopert. -/
theorem IsNopert.isLocalNopert {V : Finset ℝ³} (h : IsNopert V) : IsLocalNopert V :=
  ⟨h.1, fun hV => h.2 hV.isRupert⟩

/-- The convex hull of a local nopert has nonempty interior. -/
theorem IsLocalNopert.interior_nonempty {V : Finset ℝ³} (h : IsLocalNopert V) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty :=
  (not_coplanar_iff_interior_convexHull_nonempty _).mp h.1

/-- `IsLocalNopert` in terms of the interior of the hull, as `isNopert_iff`. -/
theorem isLocalNopert_iff (V : Finset ℝ³) :
    IsLocalNopert V ↔
      (interior (convexHull ℝ (V : Set ℝ³))).Nonempty ∧ ¬ IsLocallyRupert V := by
  rw [IsLocalNopert, not_coplanar_iff_interior_convexHull_nonempty]

/-- Being locally Rupert depends only on the convex hull. -/
theorem isLocallyRupert_of_convexHull_eq {V W : Finset ℝ³}
    (h : convexHull ℝ (V : Set ℝ³) = convexHull ℝ (W : Set ℝ³)) (hV : IsLocallyRupert V) :
    IsLocallyRupert W := by
  simpa only [IsLocallyRupert, h] using hV

/-- The shadow of a small matrix applied to `c` is short. -/
private theorem norm_proj_xy_lt {A : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (hA : ∀ i j, |A i j| < δ)
    (c : ℝ³) : ‖proj_xy (A.toEuclideanLin c)‖ ≤ 2 * (δ * (|c 0| + |c 1| + |c 2|)) := by
  have hrow : ∀ i, |A.toEuclideanLin c i| ≤ δ * (|c 0| + |c 1| + |c 2|) := by
    intro i
    have h : ∀ j, |A i j * c j| ≤ δ * |c j| := fun j => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA i j).le (abs_nonneg _)
    have e : A.toEuclideanLin c i = A i 0 * c 0 + A i 1 * c 1 + A i 2 * c 2 := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [e]
    linarith [abs_add_three (A i 0 * c 0) (A i 1 * c 1) (A i 2 * c 2), h 0, h 1, h 2]
  have hn := abs_nonneg (A.toEuclideanLin c 0)
  have hn' := abs_nonneg (A.toEuclideanLin c 1)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by linarith [hrow 0], ?_⟩
  simp only [proj_xy, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hrow 0, hrow 1]

/-- `isLocallyRupert_image_similarity` for a rotation `M`. The passage `(R₁, o, R₂)` becomes
`(R₁ Mᵀ, s o + P(R₂ Mᵀ c) - P(R₁ Mᵀ c), R₂ Mᵀ)`. -/
private theorem isLocallyRupert_image_similarity_rotation (c : ℝ³) (s : ℝ) (hs : s ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (V : Finset ℝ³) (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image fun x => c + s • M.toEuclideanLin x) := by
  intro ε hε
  set K : ℝ := |c 0| + |c 1| + |c 2| with hK
  have hK0 : 0 ≤ K := by positivity
  have hs0 : 0 < |s| := abs_pos.mpr hs
  set B : ℝ := 3 + |s| + 6 * K with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨R₁, hR₁, o, R₂, hR₂, hR, ho, hsub⟩ := h (ε / B) (div_pos hε hB0)
  set δ := ε / B with hδ
  have hδ0 : 0 < δ := div_pos hε hB0
  have hδB : δ * B = ε := div_mul_cancel₀ _ hB0.ne'
  have hMt : Mᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have := Matrix.mem_specialOrthogonalGroup_iff.mp hM
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simpa using (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp this.1,
      by simpa using this.2⟩
  have hMtM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM.1
  have hM1 : ∀ i j, |M i j| ≤ 1 := fun i j => entry_norm_bound_of_unitary hM.1 i j
  -- the new rotations are close
  have hR' : ∀ i j, |(R₁ * Mᵀ - R₂ * Mᵀ) i j| < 3 * δ := by
    intro i j
    have e : (R₁ * Mᵀ - R₂ * Mᵀ) i j = (R₁ - R₂) i 0 * M j 0 + (R₁ - R₂) i 1 * M j 1 +
        (R₁ - R₂) i 2 * M j 2 := by
      rw [← Matrix.sub_mul, Matrix.mul_apply, Fin.sum_univ_three]; rfl
    have hk : ∀ k, |(R₁ - R₂) i k * M j k| < δ := fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hM1 j k)).trans_lt (hR i k)
    rw [e]
    linarith [abs_add_three ((R₁ - R₂) i 0 * M j 0) ((R₁ - R₂) i 1 * M j 1)
      ((R₁ - R₂) i 2 * M j 2), hk 0, hk 1, hk 2]
  -- both shadows are transformed by the same map
  set d := proj_xy ((R₂ * Mᵀ).toEuclideanLin c) with hd
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addRight d)
  have he : ∀ x, e x = s • x + d := fun x => rfl
  have hhull : convexHull ℝ (↑(V.image fun x => c + s • M.toEuclideanLin x) : Set ℝ³) =
      (fun x => c + s • M.toEuclideanLin x) '' convexHull ℝ ↑V := by
    rw [Finset.coe_image]
    exact (AffineMap.image_convexHull
      (AffineMap.const ℝ ℝ³ c + (s • M.toEuclideanLin).toAffineMap) (↑V : Set ℝ³)).symm
  have hpt : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ³),
      proj_xy ((R * Mᵀ).toEuclideanLin (c + s • M.toEuclideanLin p)) =
        proj_xy ((R * Mᵀ).toEuclideanLin c) + s • proj_xy (R.toEuclideanLin p) := by
    intro R p
    rw [map_add, map_smul, Noperts.Pipeline.proj_xy_add, Noperts.Pipeline.proj_xy_smul]
    congr 3
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hMtM]
  refine ⟨R₁ * Mᵀ, Submonoid.mul_mem _ hR₁ hMt, s • o + d - proj_xy ((R₁ * Mᵀ).toEuclideanLin c),
    R₂ * Mᵀ, Submonoid.mul_mem _ hR₂ hMt, fun i j => (hR' i j).trans_le ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hδ0.le hs0.le, mul_nonneg hδ0.le hK0]
  · have e1 : s • o + d - proj_xy ((R₁ * Mᵀ).toEuclideanLin c) =
        s • o - proj_xy ((R₁ * Mᵀ - R₂ * Mᵀ).toEuclideanLin c) := by
      rw [hd]
      ext i
      fin_cases i <;> simp [proj_xy, Matrix.toLpLin_apply] <;> ring
    rw [e1]
    have h1 := norm_sub_le (s • o) (proj_xy ((R₁ * Mᵀ - R₂ * Mᵀ).toEuclideanLin c))
    have h2 := norm_proj_xy_lt hR' c
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h3 := mul_lt_mul_of_pos_left ho hs0
    nlinarith [hδB]
  · dsimp only at hsub ⊢
    rw [hhull]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hin := Set.mem_image_of_mem e (hsub ⟨p, hp, rfl⟩)
    rw [e.image_interior] at hin
    have hx : s • o + d - proj_xy ((R₁ * Mᵀ).toEuclideanLin c) +
        proj_xy ((R₁ * Mᵀ).toEuclideanLin (c + s • M.toEuclideanLin p)) =
        e (o + proj_xy (R₁.toEuclideanLin p)) := by
      rw [hpt, he, smul_add]; abel
    rw [hx]
    refine interior_mono ?_ hin
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, by rw [hpt, he, add_comm]⟩

/-- **Being locally Rupert is invariant under similarities** `x ↦ c + s M x` (`s ≠ 0`, `M` orthogonal). -/
theorem isLocallyRupert_image_similarity (c : ℝ³) (s : ℝ) (hs : s ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (V : Finset ℝ³) (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image fun x => c + s • M.toEuclideanLin x) := by
  -- `s M = (s det M) (det M · M)`, and `det M · M` is a rotation
  have hdet : M.det * M.det = 1 := by
    simpa using congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM)
  have hrot : M.det • M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · simp [smul_smul, hdet,
        (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM]
    · rw [Matrix.det_smul, Fintype.card_fin]
      linear_combination (M.det * M.det + 1) * hdet
  have := isLocallyRupert_image_similarity_rotation c (s * M.det)
    (mul_ne_zero hs (left_ne_zero_of_mul_eq_one hdet)) _ hrot V h
  simpa [smul_smul, mul_assoc, hdet] using this

/-- Being locally Rupert is invariant under a nonzero scaling. -/
theorem isLocallyRupert_image_smul (t : ℝ) (ht : t ≠ 0) (V : Finset ℝ³) (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image fun x => t • x) := by
  simpa [Matrix.toLpLin_apply] using
    isLocallyRupert_image_similarity 0 t ht 1 (Submonoid.one_mem _) V h

/-- Being locally Rupert is invariant under translation. -/
theorem isLocallyRupert_image_add (c : ℝ³) (V : Finset ℝ³) (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image fun x => c + x) := by
  simpa [Matrix.toLpLin_apply] using
    isLocallyRupert_image_similarity c 1 one_ne_zero 1 (Submonoid.one_mem _) V h

/-- Being locally Rupert is invariant under translation (converse direction). -/
theorem isLocallyRupert_of_isLocallyRupert_image_add (c : ℝ³) (V : Finset ℝ³)
    (h : IsLocallyRupert (V.image fun x => c + x)) : IsLocallyRupert V := by
  have := isLocallyRupert_image_add (-c) _ h
  rwa [Finset.image_image, show ((fun x => -c + x) ∘ fun x => c + x) = id by
    funext x; simp, Finset.image_id] at this

/-- Being locally Rupert is invariant under rotating the points. -/
theorem isLocallyRupert_image_rotation (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (V : Finset ℝ³) (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image Q.toEuclideanLin) := by
  simpa using isLocallyRupert_image_similarity 0 1 one_ne_zero Q hQ.1 V h

/-- Being locally Rupert is invariant under rotating the points (converse direction). -/
theorem isLocallyRupert_of_isLocallyRupert_image_rotation (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (V : Finset ℝ³)
    (h : IsLocallyRupert (V.image Q.toEuclideanLin)) : IsLocallyRupert V := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ.1
  have hQt : Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simpa using hQtQ, by simpa using (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2⟩
  have := isLocallyRupert_image_rotation Qᵀ hQt _ h
  rwa [Finset.image_image, show (Qᵀ.toEuclideanLin ∘ Q.toEuclideanLin) = id by
    funext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQtQ], Finset.image_id] at this

end
