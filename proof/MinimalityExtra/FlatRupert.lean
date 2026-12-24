module

public import MinimalityExtra
public import MinimalityExtra.FlatNeedle

/-!
# Flat solids are Rupert

`FlatNeedle.lean` shows that the box lemma applies to a flat solid. Here are the statement with an explicit number
and the consequence that a limit of noperts is flat only if it is a single point.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter Finset

namespace MinimalityExtra

namespace FlatRupert

theorem factor_pos (N : ℕ) : (0 : ℝ) < 132 * ((N : ℝ) ^ 3 + 1) ^ 2 * ((N : ℝ) ^ 2 + 1) ^ 2 := by positivity

theorem thinAlpha_eq (N : ℕ) :
    thinAlpha N = 1 / (132 * ((N : ℝ) ^ 3 + 1) ^ 2 * ((N : ℝ) ^ 2 + 1) ^ 2) := by
  have h1 : ((N : ℝ) ^ 3 + 1) ≠ 0 := by positivity
  have h2 : ((N : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  simp only [thinAlpha, needleKappa, plateKappa]
  field_simp
  norm_num

/-- Points whose hull has no interior are in a plane. -/
theorem exists_normal {ι : Type*} (w : ι → ℝ³) (h : ¬ (interior (convexHull ℝ (Set.range w))).Nonempty) :
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ i j, ⟪u, w i - w j⟫ = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨EuclideanSpace.single 0 1, by simp, fun i => (hι.false i).elim⟩
  have h1 : vectorSpan ℝ (Set.range w) ≠ ⊤ := by
    intro htop
    refine h (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ?_)
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (Set.range_nonempty w)).2 htop
  have h2 : (vectorSpan ℝ (Set.range w))ᗮ ≠ ⊥ := fun h => h1 ((Submodule.orthogonal_eq_bot_iff).1 h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)], fun i j => ?_⟩
  rw [real_inner_smul_left, ← vsub_eq_sub, Submodule.inner_left_of_mem_orthogonal
    (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)) hv, mul_zero]

end FlatRupert

open FlatRupert

theorem flatSolidIsRupert : FlatSolidIsRupert := by
  intro V u b w x y hsol hu hslab hx hy h
  refine Minimality.isRupert_of_boxApplies V hsol
    (boxApplies_of_thin V V.card le_rfl (not_collinear_of_interior_nonempty V hsol) u
      (by rw [real_inner_self_eq_norm_sq, hu, one_pow]) b w hslab x y hx hy ?_)
  rw [thinAlpha_eq, one_div, ← div_eq_inv_mul, lt_div_iff₀ (factor_pos _), mul_comm]
  exact h

theorem limitOfNopertsIsSolid : LimitOfNopertsIsSolid := by
  classical
  intro n v w hv hlim i j hij
  by_contra hflat
  obtain ⟨u, hu, huw⟩ := exists_normal w hflat
  have hcomp : ∀ i, Tendsto (fun k => v k i) atTop (𝓝 (w i)) := fun i => (tendsto_pi_nhds.1 hlim) i
  have hpair : ∀ᶠ k in atTop, ∀ a b, |⟪u, v k a - v k b⟫| < thinAlpha n * ‖v k i - v k j‖ := by
    rw [eventually_all]; intro a
    rw [eventually_all]; intro b
    have h1 : Tendsto (fun k => |⟪u, v k a - v k b⟫|) atTop (𝓝 |⟪u, w a - w b⟫|) :=
      (tendsto_const_nhds.inner ((hcomp a).sub (hcomp b))).abs
    have h2 : Tendsto (fun k => thinAlpha n * ‖v k i - v k j‖) atTop (𝓝 (thinAlpha n * ‖w i - w j‖)) :=
      (((hcomp i).sub (hcomp j)).norm).const_mul _
    refine h1.eventually_lt h2 ?_
    rw [huw, abs_zero]
    exact mul_pos (thinAlpha_pos n) (norm_pos_iff.2 (sub_ne_zero.2 hij))
  obtain ⟨k, hk⟩ := hpair.exists
  have hsol : (interior (convexHull ℝ ((univ.image (v k) : Finset ℝ³) : Set ℝ³))).Nonempty := by
    rw [coe_image, coe_univ, Set.image_univ]; exact (hv k).1
  have hne : (univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i, j), mem_univ _⟩
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun p : Fin n × Fin n => |⟪u, v k p.1 - v k p.2⟫|) hne
  exact (hv k).2 (Minimality.isRupert_of_boxApplies _ hsol
    (boxApplies_of_thin_fin (v k) hsol u (by rw [real_inner_self_eq_norm_sq, hu, one_pow])
      |⟪u, v k p.1 - v k p.2⟫| (fun a b => hp (a, b) (mem_univ _)) i j (hk p.1 p.2)))

end MinimalityExtra
