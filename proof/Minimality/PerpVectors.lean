module

public import Minimality.OctaTools

@[expose] public section

/-!
# Vectors orthogonal to others in `ℝ³`

Expansions and determinants of vectors that are orthogonal to a given vector, and Gram's identity.
-/

namespace Minimality.PerpVectors

open scoped RealInnerProductSpace
open Minimality

open Matrix in
/-- A vector orthogonal to three independent vectors is zero. -/
theorem perp_basis_zero {a b u W : ℝ³} (hdet : det3 a b u ≠ 0)
    (ha : ⟪W, a⟫ = 0) (hb : ⟪W, b⟫ = 0) (hu : ⟪W, u⟫ = 0) : W = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a.ofLp, b.ofLp, u.ofLp]
  have hMdet : M.det ≠ 0 := by
    have heq : M.det = det3 a b u := by
      simp only [M, det3_expand, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heq]; exact hdet
  have hmul : M *ᵥ W.ofLp = 0 := by
    ext i
    fin_cases i
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using ha
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hb
    · simpa [M, Matrix.mulVec, dotProduct, PiLp.inner_apply, Fin.sum_univ_three,
        real_inner_comm] using hu
  have hW0 : W.ofLp = 0 := by
    have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
    calc W.ofLp = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ W.ofLp := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ W.ofLp := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ W.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  ext i; exact congrFun hW0 i

/-- A vector orthogonal to `Z` is a combination of two independent vectors orthogonal to `Z`. -/
theorem span_of_perp (Z a b Q : ℝ³) (hZ : Z ≠ 0) (ha : ⟪a, Z⟫ = 0) (hb : ⟪b, Z⟫ = 0)
    (hQ : ⟪Q, Z⟫ = 0) (hli : LinearIndependent ℝ ![a, b]) : ∃ u v : ℝ, Q = u • a + v • b := by
  have : Fact (Module.finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
  have hP := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hZ
  have mem : ∀ y : ℝ³, ⟪y, Z⟫ = 0 → y ∈ (ℝ ∙ Z)ᗮ := fun y hy =>
    (Submodule.mem_orthogonal_singleton_iff_inner_left).2 hy
  let ab : Fin 2 → (ℝ ∙ Z)ᗮ := ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩]
  have hab : LinearIndependent ℝ ab := by
    apply LinearIndependent.of_comp (ℝ ∙ Z)ᗮ.subtype
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  let bas := basisOfLinearIndependentOfCardEqFinrank hab (by simp [hP])
  have h1 := bas.sum_repr ⟨Q, mem Q hQ⟩
  have h2 := congrArg Subtype.val h1
  refine ⟨bas.repr ⟨Q, mem Q hQ⟩ 0, bas.repr ⟨Q, mem Q hQ⟩ 1, ?_⟩
  rw [Fin.sum_univ_two] at h2
  have e0 : (bas 0 : ℝ³) = a := by simp [bas, ab]
  have e1 : (bas 1 : ℝ³) = b := by simp [bas, ab]
  simp only [Submodule.coe_add, Submodule.coe_smul, e0, e1] at h2
  exact h2.symm

/-- For `nU` and `nD` orthogonal to `e`, the minor of their products with `v1` and `v2` is a product of two determinants. -/
theorem det3_mul_det3_of_perp (e nU nD v1 v2 : ℝ³)
    (hU : ⟪nU, e⟫ = 0) (hD : ⟪nD, e⟫ = 0) :
    ⟪e, e⟫ * (⟪nU, v1⟫ * ⟪nD, v2⟫ - ⟪nD, v1⟫ * ⟪nU, v2⟫) =
      det3 e nU nD * det3 e v1 v2 := by
  simp only [det3_expand, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three] at hU hD ⊢
  linear_combination
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nU.ofLp 0 * v1.ofLp 0 + nU.ofLp 1 * v1.ofLp 1 + nU.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nU.ofLp 0 * v2.ofLp 0 + nU.ofLp 1 * v2.ofLp 1 + nU.ofLp 2 * v2.ofLp 2)) * hD -
    ((e.ofLp 0 * v2.ofLp 0 + e.ofLp 1 * v2.ofLp 1 + e.ofLp 2 * v2.ofLp 2) *
      (nD.ofLp 0 * v1.ofLp 0 + nD.ofLp 1 * v1.ofLp 1 + nD.ofLp 2 * v1.ofLp 2) -
     (e.ofLp 0 * v1.ofLp 0 + e.ofLp 1 * v1.ofLp 1 + e.ofLp 2 * v1.ofLp 2) *
      (nD.ofLp 0 * v2.ofLp 0 + nD.ofLp 1 * v2.ofLp 1 + nD.ofLp 2 * v2.ofLp 2)) * hU

/-- Expansion in the basis `a, b, a x b` with the dual vectors. -/
theorem expand_dual (a b y : ℝ³) :
    (⟪Minimality.cross a b, Minimality.cross a b⟫) • y =
      ⟪y, Minimality.cross b (Minimality.cross a b)⟫ • a +
      ⟪y, Minimality.cross (Minimality.cross a b) a⟫ • b +
      ⟪y, Minimality.cross a b⟫ • Minimality.cross a b := by
  ext i
  fin_cases i <;>
  simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

/-- The square of the determinant is the determinant of the Gram matrix. -/
theorem gram_det3 (a b c : ℝ³) : det3 a b c ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ +
    2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪c, a⟫ - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪c, a⟫ ^ 2 -
    ⟪c, c⟫ * ⟪a, b⟫ ^ 2 := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

end Minimality.PerpVectors
