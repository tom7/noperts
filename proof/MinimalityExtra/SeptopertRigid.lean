module

public import MinimalityExtra.SeptopertRigidCheck
public import MinimalityExtra.NearSeptopert

/-!
# The Septopert is rigid to first order, with the rows of its sides

The certificates of `SeptopertRigidData` are combined with the general argument of `RigidCover`. The faces
through the sides are parallel to the axis, and the rows of the sides are used at the views in the planes of these faces: at the axis and at the
views `(1 - s, 1, 1 + s)` and their images. `hrig_m7` is the hypothesis `hrig` of `nopertsNearSeptopert_of`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace M7Rigid

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear RigidCells

/-- The directions of the edges at the apex. -/
def ed : Fin 3 → V3 := ![(-1, 0, 0), (0, -1, 0), (0, 0, -1)]

theorem coord : Coord ed 1 edgesM7 := by
  refine ⟨by norm_num, fun u => ?_⟩
  ext i
  fin_cases i <;> simp [ip, ed, edgesM7]

/-- A view along an edge. The vertices 0 and 4 have the same shadow. -/
def eV : V3 := (-3, 4, 11)

theorem edge_ok : edgesOK vtx tab eV [3, 21, 56, 4] 0 4 (-7, 58, -23) (26, 14, 2) edgeCells = true := by decide +kernel

theorem tree_ok : treeOK (leafOK (zOK ed 4 11) eV (extra0 ++ extra1) (cells0 ++ cells1 ++ cells2 ++ cells3 ++ cells4)) tree
    ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true := by decide +kernel

theorem good {u : ℝ³} (h0 : u ≠ 0) : Good vtx sides ((4 : ℕ) / (11 : ℕ)) edgesM7 u := by
  refine good_all (by unfold Sym7; decide) (by unfold Sym7; decide) ?_ ?_ (fun u h0 => ?_) h0
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, edgesM7, Equiv.swap_apply_def]
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, edgesM7, Equiv.swap_apply_def]
  · exact good_domain (leafOK_sound coord (by norm_num) (fun _ => edge_view edge_ok) extra_ok cells_ok) tree_ok h0

theorem toR_vtx (i : Fin 7) : toR (vtx i) = m7 i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [toR, vtx, m7]

/-- **The Septopert is rigid to first order at every view, with the rows of its sides**, except at the normals of its three mirrors and the views
`q j - t (q i)`, `0 ≤ t ≤ 4 / 11`, for the directions `q i` of its edges at the apex. -/
theorem hrig_m7 (u : ℝ³) (h0 : u ≠ 0) (h : ¬ Degenerate (4 / 11) edgesM7 u) : RigidWithSides (11 / 14) (2 / 7) edgesM7 u := by
  have hr := (good h0).resolve_right (by exact_mod_cast h)
  refine rigidWithSides_m7 fun ω τ hω => (hr ω τ hω).imp ?_ ?_
  · rintro ⟨m, hm, H⟩
    simp only [toR_vtx] at H
    exact ⟨m, hm, H⟩
  · rintro ⟨s, hs, hm, H⟩
    rw [toR_vtx] at H
    simp only [inner_toR] at hm H
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨0, ?_, ?_⟩ <;> simp [ip, low, Fin.sum_univ_three] at hm H ⊢ <;> linarith
    · refine ⟨1, ?_, ?_⟩ <;> simp [ip, low, Fin.sum_univ_three] at hm H ⊢ <;> linarith
    · refine ⟨2, ?_, ?_⟩ <;> simp [ip, low, Fin.sum_univ_three] at hm H ⊢ <;> linarith

/-- `nopertsNearSeptopert_of` without the hypothesis of rigidity: only the contact fits of the Septopert are left. -/
theorem nopertsNearSeptopert_of_fits
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (11 / 14) (2 / 7) edgesM7 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (11 / 14) (2 / 7) edgesM7 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM7 i) = sh Ro (edgesM7 (π i))) : NopertsNearSeptopert :=
  nopertsNearSeptopert_of hfit hrig_m7

end M7Rigid
