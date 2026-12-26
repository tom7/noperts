module

public import Compact.Main

@[expose] public section

/-!
# A solid fits into itself only by its symmetries

The hypotheses are those of `isNopert_of_covered`: the root boxes are covered up to some regions, and in the regions the identity is the only fit. Then every pose where the inner
shadow is in the outer one, also with contact, is equivalent to the identity (`act_eq_one_of_fits`), and the inner shadow of each point is the outer shadow of its image under
a symmetry (`shadow_symmetry_of_fits`). Theorems about solids near this one need this, since a limit of passages is a fit with contact.
-/

namespace Compact

open scoped Matrix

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
  obtain ⟨g, hg, k, hk, p, q, ⟨l, hl⟩, hd, c, hc, x, y, z, hx, hy, hz, hcell, hf, hpos, hQ⟩ := exists_pose hS hV homogeneous_le hn hR h
  have hu : uv c 1 x y z = 0 := by
    rcases H c hc p q x y z (inBox_symmetry_root hS hd hx hy hz) ⟨hd, hcell⟩ hf with h0 | ⟨h1, A, hA, hin⟩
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
theorem shadow_symmetry_of_fits [Fintype J] [Nonempty J] {I O : Matrix (Fin 3) (Fin 3) ℝ} (hI : I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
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

end Compact

end
