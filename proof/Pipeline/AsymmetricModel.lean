module

public import Pipeline.SolidModel

@[expose] public section

/-!
# The solid model of a list of points without symmetry

`SolidModel.ofVertices` is the model for the certificate pipeline of a solid that is given by `n` rational points, with no
symmetry: one orbit, `n` seeds, the identity as its only rotation, and no errors. Its hull is the convex hull of the points
(`hull_ofVertices`). The points must have norms between `1/10` and `1 - 10⁻¹²`, as for every `SolidModel`.
-/

namespace Noperts.Pipeline

/-- The model of `n` rational points, with the trivial symmetry. The vertex number `k` of the packed certificates is the
point `k`. -/
@[reducible] def SolidModel.ofVertices (n : ℕ) [NeZero n] (v : Fin n → Fin 3 → ℚ)
    (h : ∀ i, (1 / 100 : ℚ) ≤ v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 ∧
      v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2) : SolidModel where
  orbitCount := 1
  seedCount := n
  orbitCount_pos := one_pos
  seedCount_pos := Nat.pos_of_neZero n
  rationalVertices i := v (i.cast (Nat.one_mul n))
  seedVertex := v
  symmetryMatrixErased := Erased.mk fun _ => 1
  symmetryMatrixQ := fun _ => 1
  symmetryErrorQ := 0
  modelErrorQ := 0
  vertexSlot k := ⟨k % n, by rw [Nat.one_mul]; exact Nat.mod_lt _ (Nat.pos_of_neZero n)⟩
  symmetry_mem k := by rw [Erased.out_mk]; exact one_mem _
  symmetry_mul a b := by simp
  symmetry_zero := by simp
  symmetryQ_close k := by
    rw [Erased.out_mk, Matrix.map_one _ (by simp) (by simp), sub_self]
    simp
  seed_close i := by
    have hi : (⟨i.val % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩ : Fin n) = i.cast (Nat.one_mul n) :=
      Fin.ext (Nat.mod_eq_of_lt (by simpa using i.isLt))
    rw [Erased.out_mk, hi]
    simp
  modelErrorQ_nonneg := le_rfl
  modelErrorQ_le := by norm_num
  rationalVertex_sq_norm_bounds i := h _

/-- The hull of the model is the convex hull of the points. -/
theorem hull_ofVertices (n : ℕ) [NeZero n] (v : Fin n → Fin 3 → ℚ)
    (h : ∀ i, (1 / 100 : ℚ) ≤ v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 ∧
      v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2) :
    (@CyclicModel.polyhedron (SolidModel.ofVertices n v h) (@exactModel (SolidModel.ofVertices n v h))).hull =
      convexHull ℝ (Set.range fun i => toR3 (v i)) := by
  let _ : SolidModel := SolidModel.ofVertices n v h
  have hx (i : VertexIndex) : exactVertex i = toR3 (v (i.cast (Nat.one_mul n))) := by
    have hi : seedIndex i = i.cast (Nat.one_mul n) :=
      Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_eq (Nat.one_mul n)))
    have ho : orbitIndex i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [exactVertex, ho, symmetryMatrix_zero, hi, Matrix.toLpLin_one]
    rfl
  unfold Polyhedron.hull
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (hx i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.cast (Nat.one_mul n).symm, hx _⟩

end Noperts.Pipeline
