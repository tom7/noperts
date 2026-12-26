module

public import Compact.Main
public import Compact.Similar

@[expose] public section

/-!
# A solid fits into itself only by its symmetries

The hypotheses are those of `isNopert_of_covered`: the root boxes are covered up to some regions, and in the regions the identity is the only fit. Then every pose where the inner
shadow is in the outer one, also with contact, is equivalent to the identity (`act_eq_one_of_fits`), and the inner shadow of each point is the outer shadow of its image under
a symmetry (`shadow_symmetry_of_fits`). Theorems about solids near this one need this, since a limit of passages is a fit with contact.

`FitsBySymmetry V L` says this for the solid `V` and the integer matrices `L`. The theorems about the solids near `V` use other frames, and they name the symmetries by what they do
with a few vectors, for example with the three edges at the apex. `FitsBySymmetry.permutes` translates: if `w` is a copy of `V` and the symmetries permute the vectors `q`, then in
each fit of `w` the shadows of the `q` are the same, up to a permutation. `FitsBySymmetry.permutes_turned` is the case of the solids with three perpendicular edges at the apex.
-/

namespace Compact

open scoped Matrix

section
variable {J : Type*} {V : J → Fin 3 → ℝ} {S : Symmetry} {G : Set (Matrix (Fin 3) (Fin 3) ℝ)}

/-- A symmetry moves the reflection at a view to the one at the image of the view. -/
theorem refl_move {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g * gᵀ = 1) (n : Fin 3 → ℝ) {l : ℝ} (hl : l ≠ 0) : refl (l • (g *ᵥ n)) = g * refl n * gᵀ := by
  have hg' : gᵀ * g = 1 := mul_eq_one_comm.mp hg
  have e : (l • (g *ᵥ n)) ⬝ᵥ (l • (g *ᵥ n)) = l ^ 2 * (n ⬝ᵥ n) := by
    rw [smul_dotProduct, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hg', Matrix.vecMul_one, smul_eq_mul, smul_eq_mul]
    ring
  have h : Matrix.vecMulVec (l • (g *ᵥ n)) (l • (g *ᵥ n)) = l ^ 2 • (g * Matrix.vecMulVec n n * gᵀ) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [refl, refl, e, h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hg, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  by_cases h0 : n ⬝ᵥ n = 0
  · simp [h0]
  · field_simp

/-- The action at the image of a view, in terms of the one at the view. -/
theorem act_move (hG : IsFiniteGroup G) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g ∈ G) (n : Fin 3 → ℝ) {l : ℝ} (hl : l ≠ 0) (R k : Matrix (Fin 3) (Fin 3) ℝ) :
    act (l • (g *ᵥ n)) (g * R * gᵀ) k = g * act n R (gᵀ * k * g) * gᵀ := by
  have o := hG.orth g hg
  have o' : gᵀ * g = 1 := mul_eq_one_comm.mp o
  have d : (gᵀ * k * g).det = k.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rcases hG.det_eq hg with h | h <;> simp [h]
  have hl' : lfac (l • (g *ᵥ n)) k = g * lfac n k * gᵀ := by
    unfold lfac
    split_ifs
    · rw [Matrix.mul_one, o]
    · exact refl_move o n hl
  have e : lfac n (gᵀ * k * g) = lfac n k := by unfold lfac; rw [d]
  have c : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, gᵀ * (g * X) = X := fun X => by rw [← Matrix.mul_assoc, o', Matrix.one_mul]
  rw [act, act, e, hl']
  simp only [Matrix.mul_assoc, c, o, Matrix.mul_one]

variable (hS : S.Reduces G) (hV : Acts G V) {T : List Region} (hT : ∀ R ∈ T, RegionOK V R S) (H : ∀ c < S.charts, Covered V S T c S.root)
include hS hV hT H

/-- **Each fit, also with contact, is equivalent to the identity.** -/
theorem act_eq_one_of_fits {n : Fin 3 → ℝ} (hn : n ≠ 0) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : InsideM (· ≤ ·) V n R) :
    ∃ g ∈ G, act n R g = 1 := by
  obtain ⟨g, hg, k, hk, p, q, q₀, u, ⟨l, hl⟩, hd, hcell, hf, hu, hpos, hQ⟩ := exists_handled hS hV H homogeneous_le id hn hR h
  have hu : u = 0 := by
    rcases hu with h0 | ⟨h1, A, hA, hin⟩
    · exact h0
    · rw [h1] at hcell hf; exact hT A hA p q _ hd hcell hin hf
  have hl0 : l ≠ 0 := by rintro rfl; simpa using congrFun hl 0
  have o' : gᵀ * g = 1 := mul_eq_one_comm.mp (hS.group.orth g hg)
  refine ⟨gᵀ * k * g, hS.group.mul _ (hS.group.mul _ (hS.group.inv g hg) k hk) g hg, ?_⟩
  rw [hu] at hQ hpos
  have h1 : act ![1, p, q] (g * R * gᵀ) k = 1 := by
    refine smul_right_injective _ hpos.ne' ?_
    refine hQ.trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat, qsq]
  rw [← hl, act_move hS.group hg n hl0 R k] at h1
  generalize act n R (gᵀ * k * g) = X at h1 ⊢
  calc X = gᵀ * (g * X * gᵀ) * g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, o', Matrix.mul_one, ← Matrix.mul_assoc, o', Matrix.one_mul]
    _ = 1 := by rw [h1, Matrix.mul_one, o']

/-- **A shadow of the solid is in a shadow of the solid, also with contact, only if they are equal**: there is a symmetry `g`, and the inner shadow of each point `v` is the outer
shadow of `g v`. -/
theorem shadow_symmetry_of_fits [Fintype J] [Nonempty J] {I O : Matrix (Fin 3) (Fin 3) ℝ} (hI : I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {o : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, o + proj_xy (I.toEuclideanLin (WithLp.toLp 2 (V i))) ∈ convexHull ℝ (Set.range fun j => proj_xy (O.toEuclideanLin (WithLp.toLp 2 (V j))))) :
    ∃ g ∈ G, ∀ v : Fin 3 → ℝ, proj_xy (I.toEuclideanLin (WithLp.toLp 2 v)) = proj_xy (O.toEuclideanLin (WithLp.toLp 2 (g *ᵥ v))) := by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  have h2 : Oᵀ * O = 1 := mul_eq_one_comm.mp h1
  obtain ⟨k, hk, e⟩ := act_eq_one_of_fits hS hV hT H (view_ne_zero hO) (relative_mem hI hO) (insideM_of_fits h2 h)
  refine ⟨kᵀ, hS.group.inv k hk, fun v => ?_⟩
  -- the first two rows of `O` don't see the reflection at the third one
  have r : ∀ i : Fin 3, i ≠ 2 → O i ᵥ* lfac (O 2) k = O i := by
    intro i hi
    unfold lfac
    split_ifs
    · rw [Matrix.vecMul_one]
    · have h0 : O i ⬝ᵥ O 2 = 0 := by simpa [Matrix.mul_apply, dotProduct, hi] using congrFun (congrFun h1 i) 2
      rw [refl, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, h0]
      simp
  have e2 : lfac (O 2) k * Oᵀ * I = kᵀ := by
    calc lfac (O 2) k * Oᵀ * I = lfac (O 2) k * (Oᵀ * I) * k * kᵀ := by rw [Matrix.mul_assoc _ k, hS.group.orth k hk, Matrix.mul_one, Matrix.mul_assoc]
      _ = kᵀ := by rw [show lfac (O 2) k * (Oᵀ * I) * k = 1 from e, Matrix.one_mul]
  have e3 : ∀ i : Fin 3, i ≠ 2 → I i = O i ᵥ* kᵀ := by
    intro i hi
    rw [← e2, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, r i hi]
    have : O i ᵥ* (Oᵀ * I) = (O * (Oᵀ * I)) i := rfl
    rw [this, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e4 : ∀ i : Fin 3, i ≠ 2 → (I *ᵥ v) i = (O *ᵥ (kᵀ *ᵥ v)) i := fun i hi => by
    show I i ⬝ᵥ v = O i ⬝ᵥ _
    rw [e3 i hi, Matrix.dotProduct_mulVec]
  ext i
  fin_cases i
  · simpa [proj_xy, Matrix.toLpLin_apply] using e4 0 (by decide)
  · simpa [proj_xy, Matrix.toLpLin_apply] using e4 1 (by decide)

end

/-! ### The fits in another frame -/

/-- **The solid fits into itself only by its symmetries**, also with contact: there is a symmetry `g`, and the inner shadow of each point `v` is the outer shadow of `g v`. -/
def FitsBySymmetry {J : Type*} (V : J → Fin 3 → ℝ) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Prop :=
  ∀ I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
    (∀ i, o + proj_xy (I.toEuclideanLin (WithLp.toLp 2 (V i))) ∈ convexHull ℝ (Set.range fun j => proj_xy (O.toEuclideanLin (WithLp.toLp 2 (V j))))) →
    ∃ g ∈ L, ∀ v : Fin 3 → ℝ, proj_xy (I.toEuclideanLin (WithLp.toLp 2 v)) = proj_xy (O.toEuclideanLin (WithLp.toLp 2 (real g *ᵥ v)))

/-- The hypotheses of `isNopert_of_covered` give more: the solid fits into itself only by its symmetries. -/
theorem fitsBySymmetry_of_covered {P : Solid} (hP : P.Symmetric) {T : List Region} (hT : ∀ R ∈ T, RegionOK P.vert R) (H : ∀ c < 4, Covered P.vert .s3 T c root) :
    FitsBySymmetry P.vert Symmetry.perms := fun I hI O hO o h => by
  obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := shadow_symmetry_of_fits s3_reduces hP.acts hT H hI hO h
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
