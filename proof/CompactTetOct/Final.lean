module

public import Compact.Main
public import Compact.Similar
public import CompactTetOct.Cert
public import CompactTetOct.LocalCert

@[expose] public section

/-!
# The tetrahedron and the octahedron: a nopert with ten vertices

The proof uses the kernel only (`decide +kernel`, no `native_decide`).
-/

namespace CompactTetOct

open Compact Compact.Local

/-- No pose of the regions is a passage. -/
theorem regionOK : ∀ R ∈ regions, RegionOK tetOct.vert R .td := by
  simp only [regions, List.forall_mem_singleton]
  exact Tetra.TestsM.regionOK ⟨cM_1, cM_20, cM_22⟩

/-- **The solid with these ten vertices does not have Rupert's property.** -/
theorem isNopert_tetOct : IsNopert tetOct.verts := isNopert_of_covered_td tetOct hasSymmetry_tetOct regionOK (check_sound check_0)

/-- The vertices in the usual size, `(1, 1, 1)`, … and `±7/4` on each axis. -/
noncomputable def vertices : Finset ℝ³ :=
  {!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[7 / 4, 0, 0], !₂[-7 / 4, 0, 0], !₂[0, 7 / 4, 0], !₂[0, -7 / 4, 0], !₂[0, 0, 7 / 4], !₂[0, 0, -7 / 4]}

theorem image_vertices : vertices.image (fun v => (4 : ℝ) • v) = tetOct.verts := by
  have e : ∀ a b c : ℝ, (4 : ℝ) • (!₂[a, b, c] : ℝ³) = !₂[4 * a, 4 * b, 4 * c] := fun a b c => by ext k; fin_cases k <;> simp
  have h : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [tetOct.verts_eq (n := 10) rfl fun _ => rfl, h]
  simp only [vertices, Finset.image_insert, Finset.image_singleton, e]
  norm_num [tetOct, vec]

/-- **The convex hull of the tetrahedron and the octahedron does not have Rupert's property.** -/
theorem isNopert_vertices : IsNopert vertices := isNopert_of_smul_image _ four_ne_zero (image_vertices ▸ isNopert_tetOct)

end CompactTetOct

end

/--
info: 'CompactTetOct.isNopert_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactTetOct.isNopert_vertices
