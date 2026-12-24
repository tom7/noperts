module

public import MinimalityExtra.SeptopertM18RigidCheck

/-!
# The SeptopertM18 is rigid to first order at every view that is not degenerate

The certificates of `SeptopertM18RigidData` are combined with the general argument of `RigidCover`. `rigidAt_m18` is the hypothesis `hrig` of
`ThreefoldNear.not_isRupert_near_m18`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace M18Rigid

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear RigidCells

/-- The edges at the apex, times 3. -/
def ed : Fin 3 → V3 := ![(-1, 2, 2), (2, -1, 2), (2, 2, -1)]

theorem coord : Coord ed 3 edgesM18 := by
  refine ⟨by norm_num, fun u => ?_⟩
  ext i
  fin_cases i <;> simp [ip, ed, edgesM18] <;> ring

/-- A view along an edge. The vertices 2 and 4 have the same shadow. -/
def eV : V3 := (-6, 8, 21)

theorem edge_ok : edgesOK vtx tab eV [1, 14, 27] 2 4 (-379, -216, -26) (-457, 429, -294) edgeCells = true := by decide +kernel

theorem tree_ok : treeOK (leafOK (zOK ed 11 32) eV (extra0 ++ extra1) (cells0 ++ cells1 ++ cells2 ++ cells3)) tree
    ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true := by decide +kernel

theorem good {u : ℝ³} (h0 : u ≠ 0) : Good vtx [] ((11 : ℕ) / (32 : ℕ)) edgesM18 u := by
  refine good_all (by unfold Sym7; decide) (by unfold Sym7; decide) ?_ ?_ (fun u h0 => ?_) h0
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, edgesM18, Equiv.swap_apply_def]
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, edgesM18, Equiv.swap_apply_def]
  · exact good_domain (leafOK_sound coord (by norm_num) (fun _ => edge_view edge_ok) extra_ok cells_ok) tree_ok h0

/-! ### The solid `cap` -/

theorem cap_eq (i : Fin 7) : cap (64 / 81) (22 / 81) edgesM18 i = (1 / 27 : ℝ) • toR (vtx (![6, 0, 1, 2, 3, 4, 5] i)) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [cap, ArcCap.capSolid, edgesM18, vtx, toR] <;> norm_num

/-- **The SeptopertM18 is rigid to first order at every view**, except the normals of its three mirrors and the views
`q j - t (q i)`, `0 ≤ t ≤ 11 / 32`, for its edges `q i` at the apex. -/
theorem rigidAt_m18 (u : ℝ³) (h0 : u ≠ 0) (h : ¬ Degenerate (22 / 64) edgesM18 u) : RigidAt (cap (64 / 81) (22 / 81) edgesM18) u :=
  rigidAt_scale (v := fun i => toR (vtx i)) (by norm_num) (by decide) cap_eq
    ((good h0).resolve_right (by convert h using 1; norm_num)).rigidAt

/-- **Symmetric solids near the SeptopertM18 with angles of at least 90 degrees at the apex are Noperts**, if the SeptopertM18 has only trivial fits,
even with contact. This is `not_isRupert_near_m18` without the hypothesis of rigidity. -/
theorem not_isRupert_near_m18_of_fits
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g s : ℝ) (a : ℝ³) (p : Fin 3 → ℝ³), |x - 64 / 81| < ε → |z - 22 / 81| < ε → |g| < ε → g ≤ 0 → 0 < s →
      Sym g p → (∀ i, ‖p i - edgesM18 i‖ < ε) → ¬ IsRupert (Finset.univ.image fun i => a + s • cap x z p i) :=
  not_isRupert_near_m18 hfit rigidAt_m18

end M18Rigid
