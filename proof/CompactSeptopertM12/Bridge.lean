module

public import CompactSeptopertM12.Final
public import SeptopertM12.IsNotRupert

@[expose] public section

/-! # The statement for `SeptopertM12.verts`

Only this file imports the older proof, for its definition of the vertex set. Nothing in the compact proof needs it. -/

namespace CompactSeptopertM12

theorem vertices_eq : vertices = SeptopertM12.verts := by
  have e : ∀ a b c : ℚ, toR3 ![a, b, c] = !₂[(a : ℝ), b, c] := fun a b c => by ext k; fin_cases k <;> simp [toR3]
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  norm_num [SeptopertM12.verts, huniv, vertices, SeptopertM12.vertexQ, Finset.image_insert, e]

/-- **SeptopertM12 does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopertM12_compact : IsNopert SeptopertM12.verts := vertices_eq ▸ isNopert_septopertM12

end CompactSeptopertM12

end
