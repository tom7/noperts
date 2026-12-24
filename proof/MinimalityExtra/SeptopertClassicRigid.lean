module

public import MinimalityExtra.SeptopertClassicRigidCheck
public import MinimalityExtra.NearSeptopertClassic

/-!
# Septopert Classic is rigid to first order off the normals of its mirrors

The certificates of `SeptopertClassicRigidData` are combined with the general argument of `RigidCover`. For the Septopert the views on certain arcs,
the views along the edges at the apex included, are degenerate. Here only the normals of the three mirrors are.
`hrig_classic` is the hypothesis `hrig` of `nopertsNearSeptopertClassic_of`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ClassicRigid

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear RigidCells

/-- The unit vectors. The normals of the mirrors are their differences. -/
noncomputable def ax : Fin 3 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
def ed : Fin 3 → V3 := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

theorem coord : Coord ed 1 ax := by
  refine ⟨by norm_num, fun u => ?_⟩
  ext i
  fin_cases i <;> simp [ip, ed, ax]

/-- The view along the edge from the apex to the vertex 0. -/
def eA : V3 := (-426431, 841858, 841858)
/-- The view along the edge from the vertex 2 to the vertex 4. -/
def eB : V3 := (-279863, 376317, 988426)

theorem edgeA_ok : edgesOK vtx tab eA [1, 1268289] 0 6 (-1058455435530, 531573941127, -1067719240962) (1058455435530, 1067719240962, -531573941127) edgeA = true := by
  decide +kernel

theorem edgeB_ok : edgesOK vtx tab eB [1, 2, 1268289, 1312360] 2 4 (-841976576327, -477278711613, -56686082380) (-506641618697, 474996025837, -324292686340) edgeB = true := by
  decide +kernel

theorem tree_ok : treeOK (leafOK (fun T m => zMir ed T m || edgeAt eA T m) eB (extra0 ++ extra1 ++ extra2 ++ extra3) (cells0 ++ cells1 ++ cells2 ++ cells3)) tree
    ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true := by decide +kernel

theorem good {u : ℝ³} (h0 : u ≠ 0) : Good vtx [] (-1) ax u := by
  refine good_all (by unfold Sym7; decide) (by unfold Sym7; decide) ?_ ?_ (fun u h0 => ?_) h0
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, ax, Equiv.swap_apply_def]
  · intro i; fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, ax, Equiv.swap_apply_def]
  · refine good_domain (leafOK_sound_of (fun T m h p q r hp hq hr => ?_) (fun _ => edge_view edgeB_ok) extra_ok cells_ok) tree_ok h0
    rcases (Bool.or_eq_true_iff ..).1 h with h | h
    · exact Or.inr (zMir_sound coord h _ hp hq hr)
    · exact Or.inl (edgeAt_sound (fun _ => edge_view edgeA_ok) h hp hq hr)

theorem toR_vtx (i : Fin 7) : toR (vtx i) = classic i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [toR, vtx, classic]

theorem ax_sub (i j : Fin 3) : classic (up i) - classic (up j) = (1268289 : ℝ) • (ax j - ax i) := by
  fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp [classic, up, ax] <;> norm_num

/-- **Septopert Classic is rigid to first order at every view**, except at the normals of its three mirrors. -/
theorem hrig_classic (u : ℝ³) (h0 : u ≠ 0) (h : ¬ ∃ i j, i ≠ j ∧ ∃ c : ℝ, u = c • (classic (up i) - classic (up j))) : RigidAt classic u := by
  rcases good h0 with hr | ⟨i, j, hij, c, hu | ⟨t, h1, h2, -⟩⟩
  · simpa only [toR_vtx] using hr.rigidAt
  · refine absurd ⟨j, i, hij.symm, c / 1268289, ?_⟩ h
    rw [ax_sub, smul_smul, div_mul_cancel₀ _ (by norm_num), hu]
  · linarith

end ClassicRigid

namespace MinimalityExtra

open ThreefoldNear Robust

/-- `nopertsNearSeptopertClassic_of` without the hypothesis of rigidity: only the contact fits of Septopert Classic are left. -/
theorem nopertsNearSeptopertClassic_of_fits
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (classic i) ∈ convexHull ℝ (Set.range fun j => sh Ro (classic j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (classic (up i) - classic 6) = sh Ro (classic (up (π i)) - classic 6)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - classic i‖ < ε) →
      (¬ IsRupert (Finset.univ.image w) ↔
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) :=
  nopertsNearSeptopertClassic_of hfit ClassicRigid.hrig_classic

end MinimalityExtra
