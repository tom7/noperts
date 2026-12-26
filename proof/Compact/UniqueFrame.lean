module

public import Compact.Unique
public import Compact.Similar

@[expose] public section

/-!
# The fits of a solid in another frame

`FitsBySymmetry V L`: each fit of a shadow of the solid `V` in a shadow of `V`, also with contact, comes from a symmetry. The certificates prove it (`fitsBySymmetry_of_checks`),
for the frame of the certificate. The theorems about the solids near `V` use other frames, and they name the symmetries by what they do with a few vectors, for example with the
three edges at the apex. `FitsBySymmetry.permutes` translates: if `w` is a copy of `V` and the symmetries permute the vectors `q`, then in each fit of `w` the shadows of the `q`
are the same, up to a permutation. `FitsBySymmetry.permutes_turned` is the case of the solids with three perpendicular edges at the apex.
-/

namespace Compact

open scoped Matrix

/-- **The solid fits into itself only by its symmetries**, also with contact: there is a symmetry `g`, and the inner shadow of each point `v` is the outer shadow of `g v`. -/
def FitsBySymmetry {J : Type*} (V : J → Fin 3 → ℝ) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Prop :=
  ∀ I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
    (∀ i, o + proj_xy (I.toEuclideanLin (WithLp.toLp 2 (V i))) ∈ convexHull ℝ (Set.range fun j => proj_xy (O.toEuclideanLin (WithLp.toLp 2 (V j))))) →
    ∃ g ∈ L, ∀ v : Fin 3 → ℝ, proj_xy (I.toEuclideanLin (WithLp.toLp 2 v)) = proj_xy (O.toEuclideanLin (WithLp.toLp 2 (real g *ᵥ v)))

/-- The certificates of `isNopert_of_checks` prove more: the solid fits into itself only by its symmetries. -/
theorem fitsBySymmetry_of_checks {P : Solid} (hP : P.Symmetric) {T : List Region} (hT : T.Forall (RegionOK P.vert)) {fuel D0 D1 D2 D3 : ℕ}
    (h0 : check P .s3 T 0 root fuel D0 = true) (h1 : check P .s3 T 1 root fuel D1 = true) (h2 : check P .s3 T 2 root fuel D2 = true)
    (h3 : check P .s3 T 3 root fuel D3 = true) : FitsBySymmetry P.vert Symmetry.perms := fun I hI O hO o h => by
  obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := shadow_symmetry_of_fits s3_reduces hP.acts (List.forall_iff_forall_mem.mp hT) (fun c (hc : c < 4) => by
    interval_cases c
    exacts [check_sound h0, check_sound h1, check_sound h2, check_sound h3]) hI hO h
  exact ⟨g, hg, h⟩

variable {J : Type*} {V : J → Fin 3 → ℝ} {L : List (Matrix (Fin 3) (Fin 3) ℤ)} {ι κ : Type*} {w : ι → ℝ³} {σ : ι → J}

/-- **The fits of a copy `w` of the solid.** The copy is `V (σ i) = a + s • Q (w i)`, with a rotation `Q` and `s ≠ 0`; for `s < 0` it contains a reflection. The symmetries
permute the integer vectors `E`, and `q` are the same vectors in the frame of `w`, up to a factor. -/
theorem FitsBySymmetry.permutes (H : FitsBySymmetry V L) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {a : ℝ³} {s : ℝ}
    (hσ : Function.Surjective σ) (hw : ∀ i, WithLp.toLp 2 (V (σ i)) = a + s • Q.toEuclideanLin (w i)) {E : κ → Fin 3 → ℤ}
    (hE : ∀ g ∈ L, ∃ π : Equiv.Perm κ, ∀ k, g *ᵥ E k = E (π k)) {q : κ → ℝ³} {t : ℝ} (ht : t ≠ 0)
    (hq : ∀ k, WithLp.toLp 2 (fun i => (E k i : ℝ)) = t • Q.toEuclideanLin (q k)) :
    ∀ I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + proj_xy (I.toEuclideanLin (w i)) ∈ convexHull ℝ (Set.range fun j => proj_xy (O.toEuclideanLin (w j)))) →
      ∃ π : Equiv.Perm κ, ∀ k, proj_xy (I.toEuclideanLin (q k)) = proj_xy (O.toEuclideanLin (q (π k))) := by
  intro I hI O hO o h
  have o1 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ' : Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by rw [Matrix.transpose_transpose, o1]),
      by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2⟩
  have add : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ³), proj_xy (M.toEuclideanLin (x + y)) = proj_xy (M.toEuclideanLin x) + proj_xy (M.toEuclideanLin y) := fun M x y => by
    rw [map_add]; ext i; fin_cases i <;> simp [proj_xy]
  have smul : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (x : ℝ³), proj_xy (M.toEuclideanLin (r • x)) = r • proj_xy (M.toEuclideanLin x) := fun M r x => by
    rw [map_smul]; ext i; fin_cases i <;> simp [proj_xy]
  -- the frame of `V`, seen by the turned rotations
  have turn : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³), (M * Qᵀ).toEuclideanLin (Q.toEuclideanLin x) = M.toEuclideanLin x := fun M x => by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, o1]
  let A : ℝ² →ᵃ[ℝ] ℝ² := s • AffineMap.id ℝ ℝ² + AffineMap.const ℝ ℝ² (proj_xy ((O * Qᵀ).toEuclideanLin a))
  have hA : ∀ y, A y = s • y + proj_xy ((O * Qᵀ).toEuclideanLin a) := fun y => rfl
  obtain ⟨g, hg, e⟩ := H _ (mul_mem hI hQ') _ (mul_mem hO hQ')
    (s • o + proj_xy ((O * Qᵀ).toEuclideanLin a) - proj_xy ((I * Qᵀ).toEuclideanLin a)) (fun j => by
      obtain ⟨i, rfl⟩ := hσ j
      have h1 := Set.mem_image_of_mem A (h i)
      rw [AffineMap.image_convexHull, hA] at h1
      rw [hw, add, smul, turn]
      have h2 : ∀ x y z u : ℝ², s • x + y - z + (z + s • u) = s • (x + u) + y := fun x y z u => by module
      rw [h2]
      refine convexHull_mono ?_ h1
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨σ k, by simp only [hw, add, smul, turn, hA]; exact add_comm _ _⟩)
  obtain ⟨π, hπ⟩ := hE g hg
  refine ⟨π, fun k => smul_right_injective _ ht ?_⟩
  have m : real g *ᵥ (fun i => (E k i : ℝ)) = fun i => (E (π k) i : ℝ) := by
    rw [← hπ]; funext i; simp [real, Matrix.mulVec, dotProduct]
  have e1 := e fun i => (E k i : ℝ)
  rw [m, hq, hq, smul, smul, turn, turn] at e1
  exact e1

/-- The permutations of the coordinates permute the three axes. -/
theorem s3_axes : ∀ g ∈ Symmetry.perms, ∃ π : Equiv.Perm (Fin 3), ∀ k, g *ᵥ (Pi.single k 1 : Fin 3 → ℤ) = Pi.single (π k) 1 := by decide +kernel

/-- **A solid with three perpendicular edges at the apex, on the axis of the symmetries.** In the frame of the certificate these edges are parallel to the coordinate axes. In
the frame of `w` they have the directions `(-1, 2, 2)`, `(2, -1, 2)` and `(2, 2, -1)`. -/
theorem FitsBySymmetry.permutes_turned (H : FitsBySymmetry V Symmetry.perms) {a : ℝ³} {s : ℝ} (hσ : Function.Surjective σ)
    (hw : ∀ i, WithLp.toLp 2 (V (σ i)) = a + s • halfTurn.toEuclideanLin (w i)) :
    ∀ I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + proj_xy (I.toEuclideanLin (w i)) ∈ convexHull ℝ (Set.range fun j => proj_xy (O.toEuclideanLin (w j)))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ k, proj_xy (I.toEuclideanLin ((![!₂[-1 / 3, 2 / 3, 2 / 3], !₂[2 / 3, -1 / 3, 2 / 3], !₂[2 / 3, 2 / 3, -1 / 3]] : Fin 3 → ℝ³) k)) =
        proj_xy (O.toEuclideanLin ((![!₂[-1 / 3, 2 / 3, 2 / 3], !₂[2 / 3, -1 / 3, 2 / 3], !₂[2 / 3, 2 / 3, -1 / 3]] : Fin 3 → ℝ³) (π k))) :=
  H.permutes halfTurn_mem hσ hw s3_axes one_ne_zero fun k => by
    ext i
    fin_cases k <;> fin_cases i <;> norm_num [halfTurn, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

end Compact

end
