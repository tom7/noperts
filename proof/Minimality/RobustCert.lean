module

public import Minimality.RobustUnimodal
public import Minimality.QuadFacets
public import Minimality.Type08Cases

@[expose] public section

/-!
# Theorem 18.3 in the certificate forms: rims with ties

Every consumer of Theorem 7.3 in `UnimodalCert.lean`, `UniformTilt.lean`, `Type08Cases.lean` and
`OctAxis.lean` with `IsCyclicUnimodal` (distinct unimodal corner depths) replaced by
`IsRobustUnimodal` (ties allowed: weakly unimodal, no three equal, no level edge inside a run).
The proofs are those of the distinct-depth forms with Theorem 18.3
(`exists_firstOrderInward_of_robustUnimodal`) in place of Theorem 7.3.

* `exists_tiltCert_of_robustUnimodal`: the certificate form;
* `isRupert_of_chords_robustUnimodal`, `isRupert_of_edgeChords_robustUnimodal`: Propositions
  8.8 and 8.9 with ties;
* `isRupert_of_edgeChords_uniform_robustUnimodal` (Lemma 16.27) and
  **`isRupert_of_uniform_doubles_robustUnimodal`** (Theorem 18.1 in its tie form, §18.3:
  "Theorem 18.1 holds with robustly unimodal in place of distinct and unimodal");
* the determinant-test forms `isRupert_of_edgeView_robust`, `isRupert_of_vertexView_robust`,
  `isRupert_of_edgeView_uniform_robust`.

Sources of robust unimodality: `IsCyclicUnimodal.isRobustUnimodal`, `isRobustUnimodal_three`
(triangle rims), `IsCcwPolygon.isRobustUnimodal_affine` (planar rims), and the limit forms
`isRobustUnimodal_of_tendsto`, `isRobustUnimodal_of_tendsto_single_tie`, and the limit lemma
(`LimitCert.lean`).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

theorem IsRobustUnimodal.smul {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z) {c : ℝ}
    (hc : 0 < c) : IsRobustUnimodal (fun i => c * z i) where
  noPeaks B a b c' d hab hbc hcd hdk h := hz.noPeaks B a b c' d hab hbc hcd hdk (by
    simp only [mul_lt_mul_iff_right₀ hc] at h; exact h)
  noTriple i j l hij hjl hil e1 e2 := hz.noTriple i j l hij hjl hil
    (mul_left_cancel₀ hc.ne' e1) (mul_left_cancel₀ hc.ne' e2)
  noLevelRun B a b c' d hab hbc hcd hdk e := by
    have := hz.noLevelRun B a b c' d hab hbc hcd hdk (mul_left_cancel₀ hc.ne' e)
    simp only [mul_lt_mul_iff_right₀ hc]; exact this

/-- **Theorem 18.3 at a rotated view.**  The rotated form of
`exists_firstOrderInward_of_robustUnimodal`: the points are given before rotating. -/
private theorem exists_firstOrderInward_image_of_robustUnimodal (V : Finset ℝ³)
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) (hxV : ∀ i, x i ∈ V)
    (hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))))
    (hin : ∀ v ∈ V, (∀ i, v ≠ x i) → proj_xy (R.toEuclideanLin v) ∈
      interior (convexHull ℝ (Set.range fun i => proj_xy (R.toEuclideanLin (x i)))))
    (hz : IsRobustUnimodal (fun i => (R.toEuclideanLin (x i)) 2))
    (hnd : ¬ HasHorizontalDoubleNormal (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2)) :
    ∃ ω τ : ℝ³, FirstOrderInward (V.image R.toEuclideanLin) ω τ := by
  classical
  exact exists_firstOrderInward_of_robustUnimodal (V.image R.toEuclideanLin)
    (fun i => R.toEuclideanLin (x i)) (fun i => mem_image_of_mem _ (hxV i)) hp
    (by
      intro w hw hc
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact hin v hv fun i h => hc i (by rw [h]))
    hz hnd

/-- **Proposition 8.8 with a robustly unimodal `K′`.**  As
`isRupert_of_chords_of_firstOrderInward`, with `K′` robustly unimodal at `u₀` and
without horizontal double normal (Theorem 18.3). -/
theorem isRupert_of_chords_robustUnimodal (V M : Finset ℝ³) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ SO3) {u₀ : ℝ³} {r : ℝ} (hr : 0 < r) (hRu : R.toEuclideanLin u₀ = r • ez)
    {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) (hxV : ∀ i, x i ∈ V) (hxM : ∀ i, x i ∉ M)
    (hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))))
    (hin : ∀ v ∈ V, v ∉ M → (∀ i, v ≠ x i) → proj_xy (R.toEuclideanLin v) ∈
      interior (convexHull ℝ (Set.range fun i => proj_xy (R.toEuclideanLin (x i)))))
    (hz : IsRobustUnimodal (fun i => (R.toEuclideanLin (x i)) 2))
    (hnd : ¬ HasHorizontalDoubleNormal (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2))
    (hM : ∀ m ∈ M, ∃ i : ZMod k, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = x i + s • (x (i + 1) - x i) + δ • u₀) : IsRupert V := by
  classical
  exact isRupert_of_chords_of_firstOrderInward V M R hR hr hRu x hxV hxM hp hin
    (exists_firstOrderInward_image_of_robustUnimodal (V \ M) R x
      (fun i => mem_sdiff.mpr ⟨hxV i, hxM i⟩) hp
      (fun v hv hvx => hin v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2 hvx) hz hnd) hM

/-- **Theorem 8.9 with a robustly unimodal `K_v`.**  As
`isRupert_of_edgeChords_of_firstOrderInward`, with `K_v` robustly unimodal at `u₀` and
without horizontal double normal (Theorem 18.3). -/
theorem isRupert_of_edgeChords_robustUnimodal (V M : Finset ℝ³) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ SO3) {u₀ : ℝ³} {r : ℝ} (hr : 0 < r) (hRu : R.toEuclideanLin u₀ = r • ez)
    {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) (i₀ : ZMod k) (w : ℝ³) (h : ℝ) (hwV : w ∈ V)
    (hw : w = x i₀ - h • u₀) (hh : h ≠ 0) (hxV : ∀ i, x i ∈ V) (hxM : ∀ i, x i ∉ M)
    (hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))))
    (hin : ∀ v ∈ V, v ∉ M → v ≠ w → (∀ i, v ≠ x i) → proj_xy (R.toEuclideanLin v) ∈
      interior (convexHull ℝ (Set.range fun i => proj_xy (R.toEuclideanLin (x i)))))
    (hz : IsRobustUnimodal (fun i => (R.toEuclideanLin (x i)) 2))
    (hnd : ¬ HasHorizontalDoubleNormal (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2))
    (hM : ∀ m ∈ M, EdgeMiddle u₀ (x i₀) w (x (i₀ + 1)) (x (i₀ - 1)) h m) : IsRupert V := by
  classical
  exact isRupert_of_edgeChords_of_firstOrderInward V M R hR hr hRu x i₀ w h hwV hw hh hxV hxM hp
    hin (exists_firstOrderInward_image_of_robustUnimodal ((V \ M).erase w) R x
      (fun i => mem_erase.mpr ⟨corner_ne_axle hr hRu hp hw hh i, mem_sdiff.mpr ⟨hxV i, hxM i⟩⟩) hp
      (fun v hv hvx => by
        obtain ⟨hvw, hv'⟩ := mem_erase.mp hv
        exact hin v (mem_sdiff.mp hv').1 (mem_sdiff.mp hv').2 hvw hvx) hz hnd) hM

/-- **Theorem 8.9 with a robustly unimodal `K_v`, at an edge view given by determinant
tests.**  Two faces share the edge `v w` (`v = x i₀`, `w = v − h u₀`); the cycle `x`
passes all determinant tests at `u₀` (strictly convex, counterclockwise), every
other point except the middles `M` and `w` is strictly inside, the depths
`⟪x i, u₀⟫` are robustly unimodal, and there is no horizontal double normal.
Then `V` is Rupert. -/
theorem isRupert_of_edgeView_robust (V M : Finset ℝ³) (u₀ : ℝ³) (hu₀ : u₀ ≠ 0) {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (x : ZMod k → ℝ³) (i₀ : ZMod k) (w : ℝ³) (h : ℝ) (hwV : w ∈ V)
    (hw : w = x i₀ - h • u₀) (hh : h ≠ 0) (hxV : ∀ i, x i ∈ V) (hxM : ∀ i, x i ∉ M)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) u₀)
    (hrest : ∀ y ∈ V, y ∉ M → y ≠ w → (∀ j, y ≠ x j) → ∀ i,
      0 < det3 (x (i + 1) - x i) (y - x i) u₀)
    (hz : IsRobustUnimodal (fun i => ⟪x i, u₀⟫)) (hnd : NoHDNAt (V.erase w) u₀)
    (hM : ∀ m ∈ M, EdgeMiddle u₀ (x i₀) w (x (i₀ + 1)) (x (i₀ - 1)) h m) : IsRupert V := by
  obtain ⟨R, hR, r, hr, hRu⟩ := exists_rotation_to_ez_pos u₀ hu₀
  have hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))) := by
    refine ⟨hk, fun i j hi hj => ?_⟩
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hr hRu (hcyc i j hi hj)
  have hdepth : ∀ y, (R.toEuclideanLin y) 2 = r⁻¹ * ⟪y, u₀⟫ := by
    intro y
    have : r * (R.toEuclideanLin y) 2 = ⟪y, u₀⟫ := by
      rw [← inner_ez, ← real_inner_smul_right, ← hRu, inner_toEuclideanLin_SO3 hR]
    rw [← this]; field_simp
  refine isRupert_of_edgeChords_robustUnimodal V M R hR hr hRu x i₀ w h hwV hw hh hxV hxM hp
    ?_ ?_ ?_ hM
  · intro y hy hyM hyw hyx
    refine hp.mem_interior_of_left fun i => ?_
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hr hRu (hrest y hy hyM hyw hyx i)
  · simp only [hdepth]; exact hz.smul (inv_pos.mpr hr)
  · exact hnd R hR r hr.ne' hRu k x
      (fun i => mem_erase.mpr ⟨corner_ne_axle hr hRu hp hw hh i, hxV i⟩) hp

end Minimality

end
