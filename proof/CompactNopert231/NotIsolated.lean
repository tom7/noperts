module

public import CompactNopert231.Final
public import Pipeline.Similar

@[expose] public section

/-!
# Nopert #231 is not an isolated nopert

Scale the seed `0` by `1 + t`: the distances between its copies grow, those between the copies of seed `1`
stay.
-/

namespace CompactNopert231

open Noperts Nopert231 Filter
open Noperts.Pipeline hiding VertexIndex SeedIndex rationalVertex
open scoped Topology

/-- The rational vertices are within `3.5 · 10⁻¹⁶` of the tight rotations of the seeds. -/
theorem rationalVertices_tight_sq_close_strict : ∀ i : Fin (5 * 4),
    (rationalVertices i 0 - tightVertex Nopert231.seedVertex i 0) ^ 2 +
    (rationalVertices i 1 - tightVertex Nopert231.seedVertex i 1) ^ 2 +
    (rationalVertices i 2 - tightVertex Nopert231.seedVertex i 2) ^ 2 ≤
      (35 / 10^17 : ℚ) ^ 2 := by
  decide +kernel

/-- The exact model is strictly inside the ball of models. -/
theorem exactModel_strict (i : VertexIndex) :
    ‖exactModel.vertex i - toR3 (rationalVertex i)‖ < (modelErrorQ : ℝ) := by
  have h1 := tightVertex_exact_close Nopert231.seedVertex (fun t => by exact_mod_cast seedVertex_xy_sq_le_one t) (show Fin (5 * 4) from i)
  have h2 : ‖toR3 (tightVertex Nopert231.seedVertex (show Fin (5 * 4) from i)) - toR3 (rationalVertex i)‖ ≤ 35 / 10 ^ 17 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (rationalVertices_tight_sq_close_strict i)
    push_cast at h
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [toR3, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (_ - (rationalVertices i 0 : ℝ)) ^ 2 + (_ - (rationalVertices i 1 : ℝ)) ^ 2 +
      (_ - (rationalVertices i 2 : ℝ)) ^ 2 ≤ _
    simp only [sub_sq_comm _ (rationalVertices i _ : ℝ)]
    exact h
  have h3 : exactModel.vertex i =
      (fivefoldRotation (fivefoldOrbit (show Fin (5 * 4) from i))).toEuclideanLin
        (toR3 (Nopert231.seedVertex (fivefoldSeed (show Fin (5 * 4) from i)))) := by
    rw [exactModel_vertex, exactVertex, symmetryMatrix_eq_fivefoldRotation]
    rfl
  have h4 := norm_sub_le_norm_sub_add_norm_sub (exactModel.vertex i) (toR3 (tightVertex Nopert231.seedVertex (show Fin (5 * 4) from i)))
    (toR3 (rationalVertex i))
  rw [norm_sub_rev] at h1
  rw [← h3] at h1
  have : (modelErrorQ : ℝ) = 6 / 10 ^ 16 := by rw [modelErrorQ_value]; norm_num
  linarith

/-- The motion of the exact model: the copies of seed `0` are scaled by `1 + t`. -/
noncomputable def motion (i : VertexIndex) : ℝ³ := if i.val % 4 = 0 then exactModel.vertex i else 0

theorem eventually_model : ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∃ Q : C5Model, Q.verts = Finset.univ.image fun i => exactModel.vertex i + t • motion i := by
  have key : ∀ t : ℝ, ∀ i : VertexIndex, (symmetryMatrix (orbitIndex i)).toEuclideanLin
      ((if (seedIndex i).val = 0 then 1 + t else 1) • exactModel.seed (seedIndex i)) =
      exactModel.vertex i + t • motion i := by
    intro t i
    have e : (seedIndex i).val = i.val % 4 := rfl
    rw [map_smul, motion, e]
    change _ • exactModel.vertex i = _
    split <;> module
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ‖exactModel.vertex i + t • motion i - toR3 (rationalVertex i)‖ <
      (modelErrorQ : ℝ) := by
    refine eventually_all.mpr fun i => ?_
    have hl := (tendsto_pi_nhds.mp (tendsto_line exactModel.vertex motion) i).sub_const (toR3 (rationalVertex i))
    exact hl.norm.eventually_lt_const (exactModel_strict i)
  filter_upwards [h] with t ht
  let Q : C5Model :=
    { seed := fun s => (if s.val = 0 then 1 + t else 1) • exactModel.seed s
      close := fun i => by rw [key]; exact (ht i).le }
  refine ⟨Q, Finset.image_congr fun i _ => ?_⟩
  exact key t i

theorem exactModel_ne (a b : VertexIndex) (h : 1 / 1000 < |rationalVertices a 0 - rationalVertices b 0|) :
    exactModel.vertex a ≠ exactModel.vertex b := by
  intro e
  have h1 := (PiLp.norm_apply_le (exactModel.vertex a - toR3 (rationalVertex a)) 0).trans
    (exactModel.vertex_close_model a)
  have h2 := (PiLp.norm_apply_le (exactModel.vertex b - toR3 (rationalVertex b)) 0).trans
    (exactModel.vertex_close_model b)
  have he : (modelErrorQ : ℝ) = 6 / 10 ^ 16 := by rw [modelErrorQ_value]; norm_num
  simp only [toR3, PiLp.sub_apply, Real.norm_eq_abs, he, e] at h1 h2
  have h3 := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h3
  have h4 := abs_sub_le (rationalVertices a 0 : ℝ) (exactModel.vertex b 0) (rationalVertices b 0 : ℝ)
  rw [abs_sub_comm] at h1
  change _ ≤ _ at h1 h2
  change |exactModel.vertex b 0 - (rationalVertices b 0 : ℝ)| ≤ _ at h2
  change |(rationalVertices a 0 : ℝ) - exactModel.vertex b 0| ≤ _ at h1
  linarith

/-- **Nopert #231 is not an isolated nopert.** Within every `ε` of the exact
model (vertex by vertex) there are noperts that are not similar to it. -/
theorem not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : VertexIndex → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (exactModel.vertex i) < ε) ∧
      ¬ Similar (Finset.univ.image v') exactVerts := by
  rw [← exactModel_verts]
  have a : exactModel.vertex 0 ≠ exactModel.vertex 4 := exactModel_ne 0 4 (by decide +kernel)
  have b : exactModel.vertex 1 ≠ exactModel.vertex 5 := exactModel_ne 1 5 (by decide +kernel)
  refine exists_nopert_not_similar_near exactModel.vertex motion 0 4 1 5 b ?_ ?_ (isNopert exactModel).1
    ?_ hε
  · simp only [motion]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  · simp only [motion]
    rw [ite_eq_left (by decide), ite_eq_left (by decide)]
    exact a
  · filter_upwards [eventually_model] with t ht
    obtain ⟨Q, hQ⟩ := ht
    exact hQ ▸ (isNopert Q).2

end CompactNopert231

end

/-- info: 'CompactNopert231.not_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.not_isolated
