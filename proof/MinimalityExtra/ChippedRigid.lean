module

public import MinimalityExtra.ChippedRigidCheck
public import MinimalityExtra.ChippedFamily

/-!
# The Chipped M18 is rigid to first order at every view that is not special

The special views are those along the three edges at the apex and the normals of the three mirrors. The certificates of `ChippedRigidData` are
combined with the general argument of `RigidCover`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ChippedRigid

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear RigidCells

theorem coord : Coord ed 3 edgesM18 := by
  refine ⟨by norm_num, fun u => ?_⟩
  ext i
  fin_cases i <;> simp [ip, ed, edgesM18] <;> ring

theorem chippedEdge_zero (k : Fin 3) : chippedEdge 0 k = edgesM18 k := by
  fin_cases k <;> ext j <;> fin_cases j <;> simp [chippedEdge, edgesM18] <;> norm_num

theorem free_sound (T : Tri) (m : Msk) (h : free T m = true) (p q r : ℝ) (hp : Wt m.1 p) (hq : Wt m.2.1 q) (hr : Wt m.2.2 r) :
    Good vtx [] ((0 : ℕ) / (1 : ℕ)) edgesM18 (pt T p q r) := by
  simp only [free, Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact Or.inr (zOK_sound coord one_pos h hp hq hr)
  · exact Or.inl (edgeAt_sound (fun _ => edge_view edgeA_ok) h hp hq hr)
  · exact Or.inl (edgeAt_sound (fun _ => edge_view edgeB_ok) h hp hq hr)

theorem good {u : ℝ³} (h0 : u ≠ 0) : Good vtx [] ((0 : ℕ) / (1 : ℕ)) edgesM18 u := by
  refine good_all (by unfold Sym7; decide) (by unfold Sym7; decide) ?_ ?_ (fun u h0 => ?_) h0
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, edgesM18, Equiv.swap_apply_def]
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, edgesM18, Equiv.swap_apply_def]
  · exact good_domain (leafOK_sound_of free_sound (fun _ => edge_view edgeC_ok) extra_ok cells_ok) tree_ok h0

theorem family_eq (i : Fin 19) : chippedFamily 0 (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) i = (1 / 3564 : ℝ) • toR (vtx i) := by
  simp only [chippedFamily, chippedCoord, chipY_published, chipS_published, chipH_published, atEdges, chippedEdge_zero]
  fin_cases i <;> ext j <;> fin_cases j <;> simp [edgesM18, vtx, toR] <;> norm_num

/-- **The Chipped M18 is rigid to first order at every view**, except the views along its three edges at the apex and the normals of its three mirrors. -/
theorem rigidAt_chipped {u : ℝ³} (h0 : u ≠ 0) (h1 : ∀ (k : Fin 3) (c : ℝ), u ≠ c • chippedEdge 0 k)
    (h2 : ∀ i j : Fin 3, i ≠ j → ∀ c : ℝ, u ≠ c • (chippedEdge 0 i - chippedEdge 0 j)) :
    RigidAt (chippedFamily 0 (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54)) u := by
  refine rigidAt_scale (v := fun i => toR (vtx i)) (by norm_num) Function.surjective_id family_eq ((good h0).resolve_right ?_).rigidAt
  rintro ⟨i, j, hij, c, h | ⟨t, t0, t1, h⟩⟩
  · exact h2 i j hij c (by rw [chippedEdge_zero, chippedEdge_zero]; exact h)
  · obtain rfl : t = 0 := le_antisymm (by simpa using t1) t0
    exact h1 j c (by rw [chippedEdge_zero, h, zero_smul, sub_zero])

end ChippedRigid
