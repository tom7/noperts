module

public import MathlibSubset
public import EuclideanSpaceNotation
public import MinimalityExtra
public import MinimalityExtra.ShadowMap
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.List.GetD

/-!
# Hausdorff stability of the Rupert property

`clearanceStable`: a passage of `W` with clearance `δ` carries over to `V` when the two hulls are
close, `ε₁ + ε₂ < δ`. `exists_clearance`: a Rupert passage has positive clearance. The use for solids
close to one with at most six vertices is in `RupertNearFewPoints.lean`.
-/

@[expose] public section

open MinimalityExtra

namespace RupertStab
open scoped RealInnerProductSpace

theorem rot_norm {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p : ℝ³) : ‖R.toEuclideanLin p‖ = ‖p‖ := by
  have h1 : R.transpose * R = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' _ _ |>.mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1)
    simpa [Matrix.star_eq_conjTranspose] using this
  have key : ∀ v : Fin 3 → ℝ, (R.mulVec v) ⬝ᵥ (R.mulVec v) = v ⬝ᵥ v := by
    intro v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h1,
      Matrix.one_mulVec]
  have : ‖R.toEuclideanLin p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [dotProduct, sq, Matrix.mulVec] using key p.ofLp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this


theorem proj_norm (v : ℝ³) : ‖proj_xy v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, proj_xy]
  linarith only [sq_nonneg (v 2)]

theorem gL_dist {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p q : ℝ³) :
    dist (gL R p) (gL R q) ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  calc ‖gL R (p - q)‖ ≤ ‖R.toEuclideanLin (p - q)‖ := proj_norm _
    _ = ‖p - q‖ := rot_norm hR _

/-- A convex set stays convex when thickened: if the points of `V` are within `ε` of the convex
set `K`, so are the points of its hull. -/
theorem hull_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V K : Set E}
    (hK : Convex ℝ K) {ε : ℝ} (h : ∀ v ∈ V, ∃ q ∈ K, dist v q ≤ ε) :
    ∀ p ∈ convexHull ℝ V, ∃ q ∈ K, dist p q ≤ ε := by
  have hc : Convex ℝ {x : E | ∃ q ∈ K, dist x q ≤ ε} := by
    intro x hx y hy a b ha hb hab
    obtain ⟨qx, hqx, hx'⟩ := hx
    obtain ⟨qy, hqy, hy'⟩ := hy
    refine ⟨a • qx + b • qy, hK hqx hqy ha hb hab, ?_⟩
    have : a • x + b • y - (a • qx + b • qy) = a • (x - qx) + b • (y - qy) := by
      simp only [smul_sub]; abel
    rw [dist_eq_norm, this]
    calc ‖a • (x - qx) + b • (y - qy)‖ ≤ ‖a • (x - qx)‖ + ‖b • (y - qy)‖ := norm_add_le _ _
      _ = a * dist x qx + b * dist y qy := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          dist_eq_norm, dist_eq_norm]
      _ ≤ a * ε + b * ε := by gcongr
      _ = ε := by rw [← add_mul, hab, one_mul]
  intro p hp
  exact convexHull_min (fun v hv => h v hv) hc hp

theorem inner_le_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n x y : E) :
    ⟪n, x⟫ ≤ ⟪n, y⟫ + ‖n‖ * dist x y := by
  have : ⟪n, x - y⟫ ≤ ‖n‖ * ‖x - y‖ := real_inner_le_norm _ _
  rw [inner_sub_right] at this
  rw [dist_eq_norm]; linarith

theorem clearanceStable {V W : Finset ℝ³} {δ ε₁ ε₂ : ℝ} (h : MinimalityExtra.HasClearance W δ)
    (h1 : ∀ v ∈ V, ∃ q ∈ convexHull ℝ (W : Set ℝ³), dist v q ≤ ε₁)
    (h2 : ∀ w ∈ W, ∃ q ∈ convexHull ℝ (V : Set ℝ³), dist w q ≤ ε₂)
    (hε : ε₁ + ε₂ < δ) : IsRupert V := by
  obtain ⟨Ri, hRi, off, Ro, hRo, hcl⟩ := h
  refine ⟨Ri, hRi, off, Ro, hRo, ?_⟩
  have hW1 := hull_close (convex_convexHull ℝ (W : Set ℝ³)) h1
  have hV2 := hull_close (convex_convexHull ℝ (V : Set ℝ³)) h2
  let B : Set (EuclideanSpace ℝ (Fin 2)) := gL Ro '' convexHull ℝ (V : Set ℝ³)
  have hBconv : Convex ℝ B := (convex_convexHull ℝ _).linear_image (gL Ro)
  have hBcomp : IsCompact B :=
    (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image (LinearMap.continuous_of_finiteDimensional (gL Ro))
  dsimp only
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := hW1 p hp
  have hBne : B.Nonempty := ⟨gL Ro p, p, hp, rfl⟩
  set ρ := δ - ε₁ - ε₂ with hρ
  have hρpos : 0 < ρ := by linarith
  set c := off + proj_xy (Ri.toEuclideanLin p) with hc
  set c' := off + proj_xy (Ri.toEuclideanLin q) with hc'
  have hcc : dist c c' ≤ ε₁ := by
    have := gL_dist hRi p q
    rw [gL_apply, gL_apply] at this
    calc dist c c' = dist (proj_xy (Ri.toEuclideanLin p)) (proj_xy (Ri.toEuclideanLin q)) := by
          rw [hc, hc']; exact dist_add_left _ _ _
      _ ≤ dist p q := this
      _ ≤ ε₁ := hpq
  have hball : Metric.ball c ρ ⊆ B := by
    intro z hz
    by_contra hzB
    obtain ⟨z0, hz0B, hz0⟩ := exists_norm_eq_iInf_of_complete_convex hBne hBcomp.isComplete hBconv z
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero hBconv hz0B).1 hz0
    set n := z - z0 with hn
    have hn0 : n ≠ 0 := fun h0 => hzB (by rw [hn, sub_eq_zero] at h0; rwa [h0])
    have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn0
    have hz0z : ⟪n, z0⟫ ≤ ⟪n, z⟫ := by
      have : ⟪n, z - z0⟫ = ‖n‖ ^ 2 := by rw [← hn]; exact real_inner_self_eq_norm_sq n
      rw [inner_sub_right] at this
      linarith only [this, sq_nonneg ‖n‖]
    set a := c' + (δ / ‖n‖) • n with ha
    have hε2 : 0 ≤ ε₂ := le_trans dist_nonneg (hV2 q hq).choose_spec.2
    have hδ : 0 ≤ δ := by linarith [dist_nonneg (x := p) (y := q)]
    have hadist : dist a c' ≤ δ := by
      rw [dist_eq_norm, ha, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg hδ hnpos.le), div_mul_cancel₀ _ hnpos.ne']
    obtain ⟨a0, ha0, hga0⟩ := hcl q hq (Metric.mem_closedBall.2 hadist)
    obtain ⟨b0, hb0, hab0⟩ := hV2 a0 ha0
    have hbB : gL Ro b0 ∈ B := ⟨b0, hb0, rfl⟩
    have hab : dist a (gL Ro b0) ≤ ε₂ := by
      have := gL_dist hRo a0 b0
      rw [gL_apply, gL_apply] at this
      rw [← hga0]; exact this.trans hab0
    have e1 := hproj _ hbB
    have e2 : ⟪n, gL Ro b0⟫ ≤ ⟪n, z0⟫ := by
      rw [inner_sub_right] at e1; linarith
    have e3 : ⟪n, a⟫ ≤ ⟪n, gL Ro b0⟫ + ‖n‖ * ε₂ := by
      have := inner_le_add n a (gL Ro b0)
      nlinarith only [hnpos, hab, this]
    have e4 : ⟪n, a⟫ = ⟪n, c'⟫ + δ * ‖n‖ := by
      rw [ha, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have e5 : ⟪n, c⟫ ≤ ⟪n, c'⟫ + ‖n‖ * ε₁ := by
      have := inner_le_add n c c'
      nlinarith only [hcc, hnpos, this]
    have e6 : ⟪n, z⟫ < ⟪n, c⟫ + ‖n‖ * ρ := by
      have := inner_le_add n z c
      have hd : dist z c < ρ := Metric.mem_ball.1 hz
      nlinarith only [hnpos, hz0z, e2, e3, e4, e5, this, hd]
    linarith only [hz0z, e2, e3, e4, e5, e6]
  exact mem_interior.2 ⟨_, hball, Metric.isOpen_ball, Metric.mem_ball_self hρpos⟩

theorem exists_clearance {W : Finset ℝ³} (h : IsRupert W) : ∃ δ > 0, MinimalityExtra.HasClearance W δ := by
  obtain ⟨Ri, hRi, off, Ro, hRo, hsub⟩ := h
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p => off + gL Ri p) '' convexHull ℝ (W : Set ℝ³)
  have hK : IsCompact K :=
    (W.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image
      (continuous_const.add (LinearMap.continuous_of_finiteDimensional (gL Ri)))
  have hKsub : K ⊆ interior { proj_xy (Ro.toEuclideanLin p) | p ∈ convexHull ℝ (W : Set ℝ³) } := by
    rintro _ ⟨p, hp, rfl⟩
    exact hsub ⟨p, hp, rfl⟩
  obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open isOpen_interior hKsub
  refine ⟨δ, hδ, Ri, hRi, off, Ro, hRo, fun p hp => ?_⟩
  intro x hx
  exact interior_subset (hth (Metric.closedBall_subset_cthickening (show off + proj_xy (Ri.toEuclideanLin p) ∈ K from ⟨p, hp, rfl⟩) δ hx))

end RupertStab

namespace MinimalityExtra

theorem clearanceStable' : ClearanceStable := fun _ _ _ _ _ h h1 h2 he => RupertStab.clearanceStable h h1 h2 he

theorem rupertHasClearance : RupertHasClearance := fun _ h => RupertStab.exists_clearance h

end MinimalityExtra
