module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion

/-!
# Solids with only global passages: the general part

Passages arbitrarily close to the trivial position give a first-order motion in the limit
(`Robust.Rigid.no_limit`). So a solid that is rigid to first order at every view has none of them, and
the same is true for all solids near it (`MinimalityExtra.rigidIsNotLocallyRupert`). If the solid also has
a symmetry, then some of these near solids are Rupert (`MinimalityExtra.symmetricIsLimitOfRupert`).
-/

@[expose] public section

open Filter Topology

namespace MinimalityExtra

theorem rigidIsNotLocallyRupert : RigidIsNotLocallyRupert := by
  intro n v hn h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hcon
  have key : ∀ k : ℕ, ∃ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < 1 / ((k : ℝ) + 1)) ∧
      ∃ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∃ o, (∀ i j, |(Ri - Ro) i j| < 1 / ((k : ℝ) + 1)) ∧
        Robust.Pass w Ri o Ro := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    by_contra hk'
    refine hcon ⟨_, hk, fun w hw hL => hk' ⟨w, hw, ?_⟩⟩
    obtain ⟨Ri, hRi, o, Ro, hRo, hd, -, hsub⟩ := hL _ hk
    exact ⟨Ri, hRi, Ro, hRo, o, hd, Robust.pass_of_subset hsub⟩
  choose w hw Ri hRi Ro hRo o hd hp using key
  refine Robust.Rigid.no_limit (v := v) h (fun i => ?_) hRi hRo ?_ hp
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hw k i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact squeeze_zero_norm (fun k => (hd k i j).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem symmetricRigidHasOnlyGlobalNeighbors : SymmetricRigidHasOnlyGlobalNeighbors := by
  intro n v hv h g hg hid hpt ε hε
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hv
    · exact hn
  obtain ⟨δ, hδ, H⟩ := rigidIsNotLocallyRupert n v hn h
  obtain ⟨w, hw, hR⟩ := symmetricIsLimitOfRupert n v hv g hg hid hpt (min ε δ) (lt_min hε hδ)
  exact ⟨w, fun i => (hw i).trans_le (min_le_left _ _), hR,
    H w fun i => (hw i).trans_le (min_le_right _ _)⟩

end MinimalityExtra
