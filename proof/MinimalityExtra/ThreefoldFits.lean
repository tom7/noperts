module

public import MinimalityExtra.NearMiddle
public import MinimalityExtra.ThreefoldShapeNear
public import Pipeline.SymmetryDistance
public import Pipeline.CapStrict
public import BalancedSupport.Rupert
import MinimalityExtra.PassageSymmetry

/-!
# From checked tables to the trivial fits of a solid with a three-fold axis

The parts of the argument "the solid fits into itself only in the trivial ways" that are the same for all solids.

* `shadowFits_of_fitsWithin`, `fitsWithin_of_shadowFits`: a fit of the solid (`FitsWithin 0`) is a fit of its vertices (`ShadowFits`);
* `eq_zero_of_noFit`, `eq_zero_of_noFit_row`: a fit has the relative rotation 1 if its view has a certificate of `NearCover`;
* `nearTrivial_of_eq_zero`: then the pose is a trivial pose;
* `shadowFits_of_affine`: a fit of a moved and scaled solid is a fit of the solid;
* `fits_of_shadowFits`: if all fits are trivial poses, then vectors that the symmetries permute have the same shadows, up to the permutation;
* `symmetry_apex`, `Base.symmetry_edges`: a linear symmetry of the solid permutes the three edges at the apex;
* `Base.fits_trivial`: if all fits are trivial poses, then the edges at the apex have the same shadows, up to a permutation. This is the
  hypothesis `hfit` of `ThreefoldNear.Base.exists_radius_walls`.
-/

@[expose] public section

namespace MinimalityExtra.ThreefoldFits

open Noperts Noperts.Pipeline Matrix ThreefoldNear NearCover
open Robust (sh sh_eq)
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem outerShadow_eq (P : Polyhedron (Fin n) ℝ³) (p : MatrixPose) :
    outerShadow p P.hull = convexHull ℝ (Set.range fun j => proj_xy (p.outerRot.val.toEuclideanLin (P.v j))) := by
  rw [BalancedSupport.outerShadow_poly_hull_eq]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, by simp only [proj_xy_eq_proj_xyL]; rfl⟩

/-- A fit of a polyhedron is a fit of its vertices. -/
theorem shadowFits_of_fitsWithin {P : Polyhedron (Fin n) ℝ³} {p : MatrixPose} (h : FitsWithin 0 p P.hull) :
    ShadowFits P.v p.innerRot.val p.innerOffset p.outerRot.val := by
  rw [FitsWithin, Metric.cthickening_zero, outerShadow_eq, ((Set.finite_range _).isClosed_convexHull ℝ).closure_eq] at h
  intro i
  have hi : P.v i ∈ P.hull := subset_convexHull ℝ _ ⟨i, rfl⟩
  have e : p.innerOffset + proj_xy (p.innerRot.val.toEuclideanLin (P.v i)) = proj_xyL (PoseLike.inner p (P.v i)) := by
    rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
  rw [e]
  exact h ⟨P.v i, hi, rfl⟩

/-- A fit of the vertices, in terms of the matrix pose. -/
theorem fitsWithin_of_shadowFits {P : Polyhedron (Fin n) ℝ³} {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits P.v Ri o Ro) :
    FitsWithin 0 (MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o) P.hull := by
  set p : MatrixPose := MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o
  refine subset_trans ?_ (Metric.self_subset_cthickening _)
  rw [outerShadow_eq]
  rintro _ ⟨v, hv, rfl⟩
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (proj_xyL.toLinearMap.toAffineMap).comp (PoseLike.inner p)
  have himage : f '' P.hull ⊆ convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (P.v j))) := by
    rw [Polyhedron.hull, AffineMap.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have e : f (P.v i) = o + proj_xy (Ri.toEuclideanLin (P.v i)) := by
      show proj_xyL (PoseLike.inner p (P.v i)) = _
      rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
    rw [e]
    exact h i
  exact himage ⟨v, hv, rfl⟩

theorem outer_mul_transpose (q : MatrixPose) : q.outerRot.val * q.outerRot.valᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin 3) ℝ).mp q.outerRot.property.1

theorem inner_eq (q : MatrixPose) : q.innerRot.val = q.outerRot.val * q.relativeRotation := by
  rw [MatrixPose.relativeRotation, ← Matrix.mul_assoc, outer_mul_transpose, Matrix.one_mul]

theorem view_ne (q : MatrixPose) : (q.view 0, q.view 1, q.view 2) ≠ (0 : ℝ × ℝ × ℝ) := by
  intro h0
  simp only [Prod.mk_eq_zero, MatrixPose.view] at h0
  have := congrFun (congrFun (outer_mul_transpose q) 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, h0] at this

/-- A fit whose view has a certificate has the relative rotation 1, if its Cayley vector `w` is at most `1 / D.R`. -/
theorem eq_zero_of_noFit {P : Polyhedron (Fin n) ℝ³} {D : Dat} {L : ℕ} {vs : List V3} {sides : List (V3 × V3 × V3)} (hv : Scaled P.v L vs)
    (hrows : rowsMidOk D.R D.tab vs sides = true) {q : MatrixPose} (hfit : FitsWithin 0 q P.hull) (h : NoFit D (q.view 0, q.view 1, q.view 2))
    {w : Fin 3 → ℝ} (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : (D.R : ℝ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≤ 1) : w = 0 := by
  have hs := shadowFits_of_fitsWithin hfit
  rw [inner_eq, hR] at hs
  obtain ⟨h0, h1, h2⟩ := cayley_eq_zero_of_noFit_mid hv hrows q.outerRot.property (w := q.view) (.inl rfl) h hw hs
  ext i; fin_cases i; exacts [h0, h1, h2]

/-- The same for certificates without the rows over the middles of the sides. -/
theorem eq_zero_of_noFit_row {P : Polyhedron (Fin n) ℝ³} {D : Dat} {L : ℕ} {vs : List V3} (hv : Scaled P.v L vs) (hrows : rowsOk D.tab vs = true)
    {q : MatrixPose} (hfit : FitsWithin 0 q P.hull) (h : NoFit D (q.view 0, q.view 1, q.view 2)) {w : Fin 3 → ℝ}
    (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2)) (hw : (D.R : ℝ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≤ 1) : w = 0 := by
  have hs := shadowFits_of_fitsWithin hfit
  rw [inner_eq, hR] at hs
  obtain ⟨h0, h1, h2⟩ := cayley_eq_zero_of_noFit hv hrows q.outerRot.property (w := q.view) (.inl rfl) h hw hs
  ext i; fin_cases i; exacts [h0, h1, h2]

theorem nearTrivial_of_eq_zero {V : Set ℝ³} {q : MatrixPose} {w : Fin 3 → ℝ} (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (h0 : w = 0) : NearTrivial V 0 q.innerRot.val q.outerRot.val := by
  have e : q.innerRot.val = q.outerRot.val := by
    rw [inner_eq, hR, h0]; simp [cayleyMatrix_zero]
  refine ⟨1, .one _, fun v => ?_⟩
  simp [e, screenSign_one]

/-- A fit of the solid `u`, as a fit of a solid `v` that has the points `a + s • u i`. -/
theorem shadowFits_of_affine {v u : Fin n → ℝ³} {σ : Fin n → Fin n} (hσ : Function.Surjective σ) {a : ℝ³} {s : ℝ}
    (e : ∀ i, v (σ i) = a + s • u i)
    {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} {o : ℝ²} (h : ∀ i, o + sh Ri (u i) ∈ convexHull ℝ (Set.range fun j => sh Ro (u j))) :
    ShadowFits v Ri (s • o + sh Ro a - sh Ri a) Ro := by
  intro j
  obtain ⟨i, rfl⟩ := hσ j
  let M : ℝ² →ᵃ[ℝ] ℝ² := s • AffineMap.id ℝ ℝ² + AffineMap.const ℝ ℝ² (sh Ro a)
  have hM : ∀ y, M y = s • y + sh Ro a := fun y => rfl
  have h1 := Set.mem_image_of_mem M (h i)
  rw [AffineMap.image_convexHull, hM] at h1
  have h2 : s • o + sh Ro a - sh Ri a + proj_xy (Ri.toEuclideanLin (v (σ i))) = s • (o + sh Ri (u i)) + sh Ro a := by
    change _ + sh Ri _ = _
    rw [e, _root_.ArcCap.sh_add_right, _root_.ArcCap.sh_smul_right]
    module
  rw [h2]
  refine convexHull_mono ?_ h1
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  refine ⟨σ k, ?_⟩
  change sh Ro _ = _
  rw [e, _root_.ArcCap.sh_add_right, _root_.ArcCap.sh_smul_right, hM, add_comm]

/-- **If every fit of `P` is a trivial pose** (up to the symmetries of `V`), then vectors `q` that these symmetries permute have the same shadows in
every fit, up to a permutation. -/
theorem fits_of_shadowFits {ι : Type*} {P : Polyhedron (Fin n) ℝ³} {V : Set ℝ³} {q : ι → ℝ³}
    (hsym : ∀ g, IsLinearSymmetry V g → ∃ π : Equiv.Perm ι, ∀ i, g.toEuclideanLin (q i) = q (π i))
    (hN : ∀ p : MatrixPose, FitsWithin 0 p P.hull → NearTrivial V 0 p.innerRot.val p.outerRot.val)
    {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ) (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {o : ℝ²}
    (hS : ShadowFits P.v Ri o Ro) : ∃ π : Equiv.Perm ι, ∀ i, sh Ri (q i) = sh Ro (q (π i)) := by
  obtain ⟨g, hg, hn⟩ := hN _ (fitsWithin_of_shadowFits hRi hRo hS)
  have hE : Ri = screenSign g.det * Ro * g := by
    rw [← sub_eq_zero]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have h1 := hn (Pi.single j 1)
    rw [zero_mul] at h1
    rw [Matrix.zero_mulVec]
    exact dotProduct_self_eq_zero.mp (le_antisymm h1 (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨π, hπ⟩ := hsym g hg
  refine ⟨π, fun i => ?_⟩
  rw [hE, Matrix.mul_assoc, ← hπ]
  refine (proj_diag _ _ _).trans ?_
  rw [tel_mul]
  rfl

/-- A linear symmetry of seven points fixes the apex `v 6` and permutes the three edges to `v 0`, `v 1`, `v 2`, if the squares `N i / s` of the lengths
of the points tell the apex and these three points apart from the others. -/
theorem symmetry_apex {v : Fin 7 → ℝ³} {N : Fin 7 → ℕ} {s : ℝ} (hs : s ≠ 0) (hN : ∀ i, (v i).ofLp ⬝ᵥ (v i).ofLp = N i / s)
    (h6 : ∀ j, N 6 = N j → j = 6) (hup : ∀ i j, N (up i) = N j → ∃ k, up k = j) (he : Function.Injective fun k => v (up k) - v 6)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry (Set.range v) g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (v (up i) - v 6) = v (up (π i)) - v 6 := by
  have hn : ∀ i, ∃ j, g.toEuclideanLin (v i) = v j ∧ N i = N j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    refine ⟨j, hj.symm, ?_⟩
    have h1 := dotProduct_mulVec_orthogonal hg.1 (v i).ofLp
    have h2 : g *ᵥ (v i).ofLp = (v j).ofLp := congrArg (·.ofLp) hj.symm
    rw [h2, hN, hN, div_left_inj₀ hs] at h1
    exact_mod_cast h1.symm
  have h6' : g.toEuclideanLin (v 6) = v 6 := by
    obtain ⟨j, h1, h2⟩ := hn 6
    rw [h1, h6 j h2]
  have h3 : ∀ i, ∃ k, g.toEuclideanLin (v (up i)) = v (up k) := by
    intro i
    obtain ⟨j, h1, h2⟩ := hn (up i)
    obtain ⟨k, rfl⟩ := hup i j h2
    exact ⟨k, h1⟩
  choose f hf using h3
  have hinj : Function.Injective g.toEuclideanLin := by
    intro x y hxy
    have h : gᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hg.1
    have h2 := congrArg gᵀ.toEuclideanLin hxy
    have h3 : ∀ x : ℝ³, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x = x := fun x => by ext i; simp
    rwa [← tel_mul, ← tel_mul, h, h3, h3] at h2
  have hfi : Function.Injective f := fun i j hij => he (hinj (by simp only [map_sub, hf, hij]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi), fun i => by rw [map_sub, hf, h6']; rfl⟩

section Base

variable {v : Fin 7 → ℝ³} {D : Fin 7 → Fin 7 → ℕ} {x₀ z₀ g₀ L : ℝ} {q : Fin 3 → ℝ³}

theorem norm_sq_orthogonal {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g ∈ orthogonalGroup (Fin 3) ℝ) (x : ℝ³) : ‖g.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := dotProduct_mulVec_orthogonal hg x.ofLp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa [dotProduct, toLpLin_apply, pow_two] using h

/-- A linear symmetry of the solid, scaled by `c`, permutes the three edges at the apex. -/
theorem symmetry_edges (H : Base v D x₀ z₀ g₀ L q) {P : Fin 7 → ℝ³} {c : ℝ} (hc : c ≠ 0) (hP : ∀ i, P i = c • v i) {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsLinearSymmetry (Set.range P) g) : ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (q i) = q (π i) := by
  have h1 : ∀ i, ∃ j, g.toEuclideanLin (v i) = v j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    have hj' : c • v j = c • g.toEuclideanLin (v i) := by rw [← map_smul, ← hP, ← hP]; exact hj
    exact ⟨j, (smul_right_injective _ hc hj').symm⟩
  choose σ hσ using h1
  obtain ⟨h6, ρ, hρ⟩ := H.labels σ fun i j => by
    have h2 : (D (σ i) (σ j) : ℝ) = D i j := by
      rw [← H.sq_norm, ← H.sq_norm, ← hσ, ← hσ, ← map_sub, norm_sq_orthogonal hg.1]
    exact_mod_cast h2
  have hL : L ≠ 0 := by linarith [H.one_le]
  refine ⟨ρ, fun k => smul_right_injective _ hL ?_⟩
  change L • g.toEuclideanLin (q k) = L • q (ρ k)
  rw [← map_smul, ← H.edge, ← H.edge, map_sub, hσ, hσ, h6, (hρ k).1]

/-- **If every fit of the polyhedron `P` is a trivial pose, then its solid `cap x₀ z₀ q` fits only trivially.** Here `P` is the solid `v` of `H`,
scaled by `c`. -/
theorem fits_trivial (H : Base v D x₀ z₀ g₀ L q) {P : Polyhedron (Fin 7) ℝ³} {c : ℝ} (hc : c ≠ 0) (hP : ∀ i, P.v i = c • v i)
    (hN : ∀ p : MatrixPose, FitsWithin 0 p P.hull → NearTrivial (Set.range P.v) 0 p.innerRot.val p.outerRot.val) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)) := by
  intro Ri hRi Ro hRo o h
  have e : ∀ i, P.v (![6, 0, 1, 2, 3, 4, 5] i) = c • v 6 + (c * L) • cap x₀ z₀ q i := fun i => by
    rw [hP, H.eq, smul_add, smul_smul]
  exact fits_of_shadowFits (fun _ hg => symmetry_edges H hc hP hg) hN hRi hRo (shadowFits_of_affine Base.idx_surj e h)

end Base

end MinimalityExtra.ThreefoldFits
