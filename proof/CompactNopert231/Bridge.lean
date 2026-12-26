module

public import CompactNopert231.NotIsolated
public import Nopert231.Ideal231

@[expose] public section

/-!
# The old definitions of #231

The old statements about #231 follow from the new ones: every `C5Model` is `verts s` for seeds `s` near the table, and `Ideal231.model` is the same solid as `nopert231`.
-/

namespace CompactNopert231

open Nopert231 Real
open Noperts.Pipeline (exactModel exactVerts)

/-- The rotations are the same. -/
theorem turn_eq_RzL (k : Fin 5) (p : ℝ³) : turn k p = RzL (2 * π * (k : ℝ) / 5) p := by
  ext i
  fin_cases i <;> simp [turn, RzL, Rz_mat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Vertex `4 k + j` of a `C5Model` is seed `j`, turned `k` times. -/
theorem vertex_index (P : C5Model) (k : Fin 5) (j : Fin 4) : P.vertex (index k j) = turn k (P.seed j) := by
  rw [turn_eq_RzL]
  exact P.vertex_eq k j rfl

/-- **Every `C5Model` is `verts s`** for its seeds `s`. -/
theorem verts_c5Model (P : C5Model) : P.verts = verts P.seed := by
  rw [← verts_coords]
  refine Finset.image_congr fun n _ => ?_
  obtain ⟨k, j, rfl⟩ := exists_index n
  rw [coords_index, ← vertex_index]

/-- **The seeds of a `C5Model` are within `6 · 10⁻¹⁶` of the table.** -/
theorem c5Model_close (P : C5Model) (j : Fin 4) (i : Fin 3) : |P.seed j i - seedVertex j i| ≤ 6 / 10 ^ 16 := by
  have h := (PiLp.norm_apply_le (P.vertex (index 0 j) - toR3 (Noperts.Pipeline.rationalVertex (index 0 j))) i).trans (P.vertex_close_model (index 0 j))
  have e : rationalVertices (index 0 j) i = seedVertex j i := by fin_cases j <;> rfl
  have e0 : turn 0 (P.seed j) = P.seed j := by ext m; fin_cases m <;> simp [turn]
  rw [modelErrorQ_value, vertex_index, e0] at h
  push_cast at h
  rw [← e]
  exact h

/-- **The solid is the same**: the vertices of `Ideal231.model` are `nopert231`. -/
theorem ideal231_eq : Ideal231.model.verts = nopert231 := by
  rw [verts_c5Model]
  congr 1

/-- The solid with the rational seeds is `verts` of the table. -/
theorem exactVerts_eq : exactVerts = verts fun j => WithLp.toLp 2 fun i => (seedVertex j i : ℝ) :=
  verts_c5Model exactModel

/-! ### The old theorems -/

/-- Every `C5Model` is a nopert. -/
theorem isNopert_c5Model (P : C5Model) : IsNopert P.verts :=
  verts_c5Model P ▸ isNopert fun j i => (c5Model_close P j i).trans (by norm_num)

theorem nonempty_c5Model : Nonempty C5Model := ⟨exactModel⟩

theorem isNopert_exactVerts : IsNopert exactVerts := isNopert_c5Model exactModel

theorem isNopert_ideal231 : IsNopert Ideal231.model.verts := isNopert_c5Model Ideal231.model

/-- The solid with the rational seeds is not an isolated nopert. -/
theorem not_isolated_exactVerts {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : Noperts.Pipeline.VertexIndex → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (exactModel.vertex i) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') exactVerts := by
  obtain ⟨v', h1, h2, h3⟩ := not_isolated_near (s := exactModel.seed) (fun j i => (c5Model_close exactModel j i).trans_lt (by norm_num)) hε
  let f : Fin 20 → Fin 5 × Fin 4 := fun n => (⟨n / 4, by omega⟩, ⟨n % 4, by omega⟩)
  have hf : ∀ i, f (index i.1 i.2) = i := by decide +kernel
  have e : Finset.univ.image (fun n : Fin 20 => v' (f n)) = Finset.univ.image v' := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨n, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨index i.1 i.2, by rw [hf, h]⟩⟩
  refine ⟨fun n => v' (f n), e ▸ h1, fun n => ?_, ?_⟩
  · obtain ⟨k, j, rfl⟩ := exists_index n
    rw [vertex_index]
    change dist (v' (f (index k j))) _ < ε
    rw [show f (index k j) = (k, j) from hf (k, j)]
    exact h2 (k, j)
  · have : exactVerts = verts exactModel.seed := verts_c5Model exactModel
    rw [this]
    exact e ▸ h3

end CompactNopert231

end

/-- info: 'CompactNopert231.ideal231_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.ideal231_eq

/-- info: 'CompactNopert231.isNopert_c5Model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.isNopert_c5Model

/-- info: 'CompactNopert231.not_isolated_exactVerts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.not_isolated_exactVerts
