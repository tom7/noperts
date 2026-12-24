module

public import MinimalityExtra.SeptopertM12RigidCheck
public import MinimalityExtra.NearSeptopertM12

/-!
# The SeptopertM12 is rigid to first order, with the rows of its sides

The certificates of `SeptopertM12RigidData` are combined with the general argument of `RigidCover`. As for the Septopert, the rows
of the sides are used at the views in the planes that contain a side and are parallel to the axis. `hrig_m12` is the hypothesis `hrig` of
`nopertsNearSeptopertM12_of`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace M12Rigid

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear RigidCells

/-- The edges at the apex, times 3. -/
def ed : Fin 3 → V3 := ![(-1, 2, 2), (2, -1, 2), (2, 2, -1)]

theorem coord : Coord ed 3 edgesM18 := by
  refine ⟨by norm_num, fun u => ?_⟩
  ext i
  fin_cases i <;> simp [ip, ed, edgesM18] <;> ring

/-- A view along an edge. The vertices 2 and 4 have the same shadow. -/
def eV : V3 := (-4, 5, 14)

theorem edge_ok : edgesOK vtx tab eV [15, 270, 3, 27] 2 4 (-11, -6, -1) (-67, 64, -42) edgeCells = true := by decide +kernel

theorem tree_ok : treeOK (leafOK (zOK ed 5 14) eV (extra0 ++ extra1) (cells0 ++ cells1 ++ cells2 ++ cells3 ++ cells4)) tree
    ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true := by decide +kernel

theorem good {u : ℝ³} (h0 : u ≠ 0) : Good vtx sides ((5 : ℕ) / (14 : ℕ)) edgesM18 u := by
  refine good_all (by unfold Sym7; decide) (by unfold Sym7; decide) ?_ ?_ (fun u h0 => ?_) h0
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, edgesM18, Equiv.swap_apply_def]
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, edgesM18, Equiv.swap_apply_def]
  · exact good_domain (leafOK_sound coord (by norm_num) (fun _ => edge_view edge_ok) extra_ok cells_ok) tree_ok h0

theorem toR_vtx (i : Fin 7) : toR (vtx i) = m12 i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [toR, vtx, m12]

/-- **The SeptopertM12 is rigid to first order at every view, with the rows of its sides**, except at the normals of its three mirrors and the views
`q j - t (q i)`, `0 ≤ t ≤ 5 / 14`, for the directions `q i` of its edges at the apex. -/
theorem hrig_m12 (u : ℝ³) (h0 : u ≠ 0) (h : ¬ Degenerate (5 / 14) edgesM18 u) : RigidWithSides (7 / 9) (5 / 18) edgesM18 u := by
  have e : (fun i => toR (vtx i)) = m12 := funext toR_vtx
  refine (e ▸ base_m12).rigidWithSides_of_rigid (fun s hs => ?_) ((good h0).resolve_right (by exact_mod_cast h))
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  exacts [⟨0, by ext j; fin_cases j <;> norm_num [toR, sideNormal, edgesM18, Fin.sum_univ_three], rfl⟩,
    ⟨1, by ext j; fin_cases j <;> norm_num [toR, sideNormal, edgesM18, Fin.sum_univ_three], rfl⟩,
    ⟨2, by ext j; fin_cases j <;> norm_num [toR, sideNormal, edgesM18, Fin.sum_univ_three], rfl⟩]

end M12Rigid
