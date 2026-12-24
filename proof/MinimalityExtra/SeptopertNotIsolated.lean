module

public import MinimalityExtra.OddMove
public import MinimalityExtra.NearSeptopert
public import Pipeline.Similar

/-!
# The Septopert is not an isolated nopert

Move the small triangle of the Septopert along the axis, by a small amount. The solid keeps its symmetry, the right
angles at the apex and the ratio one half of the sides of the two triangles. So by the description of the noperts near
the Septopert (`NopertsNearSeptopert`, a hypothesis here, proved from three checked tables in
`NearSeptopertOfTables.lean`) it is a nopert. It is not similar to the Septopert, since the distance from the apex to
the small triangle has changed, and the large triangle has not.
-/

@[expose] public section

namespace MinimalityExtra.SeptopertNotIsolated

open scoped RealInnerProductSpace EuclideanGeometry Topology
open Filter Set

/-- The Septopert. -/
noncomputable def vert : Fin 7 → ℝ³ :=
  ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3], !₂[7, 7, 7]]

/-- The small triangle moves along the axis. -/
noncomputable def dir : Fin 7 → ℝ³ := ![0, 0, 0, !₂[1, 1, 1], !₂[1, 1, 1], !₂[1, 1, 1], 0]

noncomputable def pulled (t : ℝ) (i : Fin 7) : ℝ³ := vert i + t • dir i

theorem convexIndependent_pulled {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : ConvexIndependent ℝ (pulled t) := by
  refine OddMove.convexIndependent_of_expose fun i => ⟨(![!₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[0, -1, -1],
    !₂[-1, 0, -1], !₂[-1, -1, 0], !₂[1, 1, 1]] : Fin 7 → ℝ³) i, fun j hj => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hj
    | (simp [pulled, vert, dir, PiLp.inner_apply, Fin.sum_univ_three]; done)
    | (simp [pulled, vert, dir, PiLp.inner_apply, Fin.sum_univ_three]; linarith)

theorem symmetric (t : ℝ) : ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
    g (pulled t i) (π k) = g (pulled t j) k := by
  refine ⟨AffineIsometryEquiv.refl ℝ ℝ³, fun π i => ?_⟩
  have h : ∀ i : Fin 7, ∀ k : Fin 3, pulled t i k =
      if i.val = 6 then 7 else if i.val < 3 then (if k.val = i.val then -7 else 7)
        else (if k.val + 3 = i.val then 3 + t else -4 + t) := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [pulled, vert, dir]
  have h2 : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j : Fin 7, ∀ k : Fin 3, (i.val = 6 ↔ j.val = 6) ∧
      (i.val < 3 ↔ j.val < 3) ∧ ((π k).val = i.val ↔ k.val = j.val) ∧ ((π k).val + 3 = i.val ↔ k.val + 3 = j.val) := by
    decide
  obtain ⟨j, hj⟩ := h2 π i
  refine ⟨j, fun k => ?_⟩
  obtain ⟨a, b, c, d⟩ := hj k
  simp only [AffineIsometryEquiv.coe_refl, id_eq, h, a, b, c, d]

/-- A set that is similar, with a real factor, is similar in the sense of `Noperts.Similar`. -/
theorem similar_of {w v : Fin 7 → ℝ³} (hw : Function.Injective w) {r : ℝ} {f : ℝ³ →ᵃⁱ[ℝ] ℝ³}
    (h : range w = (fun x => r • f x) '' range v) :
    Noperts.Similar (Finset.univ.image w) (Finset.univ.image v) := by
  have hr : r ≠ 0 := by
    rintro rfl
    have h1 : ∀ i, w i = 0 := fun i => by
      have : w i ∈ (fun x => (0 : ℝ) • f x) '' range v := h ▸ mem_range_self i
      obtain ⟨_, -, h2⟩ := this
      simpa using h2.symm
    exact absurd (hw ((h1 0).trans (h1 1).symm)) (by decide)
  let g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³ := f.toAffineIsometryEquiv rfl
  have hg : ∀ x, g x = f x := fun x => rfl
  refine ⟨fun x => g.symm (r⁻¹ • x), |r⁻¹|, abs_pos.mpr (inv_ne_zero hr), fun x y => ?_, ?_⟩
  · rw [g.symm.dist_map, dist_smul₀, Real.norm_eq_abs]
  · rw [← Finset.coe_inj]
    simp only [Finset.coe_image, Finset.coe_univ, image_univ]
    rw [h, image_image]
    simp only [smul_smul, inv_mul_cancel₀ hr, one_smul, ← hg, g.symm_apply_apply, image_id']

/-- **The Septopert is not an isolated nopert**, given the description of the noperts near it. -/
theorem hasNopertsNearby (hN : NopertsNearSeptopert) : HasNopertsNearby vert := by
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := hN
  have hd : ∀ i, ‖dir i‖ ≤ 2 := by
    intro i
    have h1 : ‖(!₂[1, 1, 1] : ℝ³)‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
      simp [Fin.sum_univ_three]
      norm_num
    fin_cases i <;> simp only [dir] <;> first | exact h1 | simp
  have h1 := Noperts.eventually_not_similar vert pulled (Noperts.tendsto_line vert dir) 3 6 0 1
    (by intro h; have := congrArg (fun x : ℝ³ => x 0) h; norm_num [vert] at this) (by
      have h2 := Noperts.eventually_norm_add_smul_ne (vert 3 - vert 6) !₂[1, 1, 1]
        (by intro h; have := congrArg (fun x : ℝ³ => x 0) h; norm_num at this)
      filter_upwards [h2] with t ht h3
      have h4 : pulled t 3 - pulled t 6 = (vert 3 - vert 6) + t • !₂[1, 1, 1] := by
        simp only [pulled, show dir 3 = !₂[1, 1, 1] from rfl, show dir 6 = 0 from rfl]; module
      have h5 : pulled t 0 = vert 0 := by simp [pulled, dir]
      have h6 : pulled t 1 = vert 1 := by simp [pulled, dir]
      have h7 : dist (vert 0) (vert 1) ≠ 0 := by
        rw [dist_ne_zero]; intro h; have := congrArg (fun x : ℝ³ => x 0) h; norm_num [vert] at this
      rw [h5, h6, dist_eq_norm (pulled t 3), h4, dist_eq_norm (vert 3)] at h3
      exact ht (mul_right_cancel₀ h7 h3))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min 1 (min (ε / 3) (δ / 3)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := h5
  obtain ⟨t1, t2⟩ := lt_min_iff.mp h4
  obtain ⟨t2, t3⟩ := lt_min_iff.mp t2
  have hn : ∀ i, ‖pulled t i - vert i‖ ≤ t * 2 := fun i => by
    rw [pulled, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left (hd i) ht0.le
  have hci := convexIndependent_pulled ht0.le t1
  have h6 := (hw (pulled t) fun i => (hn i).trans_lt (by linarith)).mpr ⟨symmetric t, ?_, ?_⟩
  · refine ⟨pulled t, fun i => (hn i).trans_lt (by linarith), hci, ⟨?_, h6⟩, ?_⟩
    · refine Noperts.not_coplanar_of_det3_ne_zero (a := pulled t 6) (b := pulled t 0) (c := pulled t 1)
        (d := pulled t 2) (by simp) (by simp) (by simp) (by simp) ?_
      simp [Noperts.det3, pulled, vert, dir, Matrix.det_fin_three]
      norm_num
    · rintro ⟨r, f, hr⟩
      exact h3 (similar_of hci.injective hr)
  · refine ⟨ge_of_eq ?_, ge_of_eq ?_, ge_of_eq ?_⟩ <;>
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] <;>
      simp [pulled, vert, dir, PiLp.inner_apply, Fin.sum_univ_three]
  · have h7 : dist (pulled t 3) (pulled t 4) = dist (vert 3) (vert 4) := by simp [pulled, dir]
    have h8 : dist (pulled t 0) (pulled t 1) = dist (vert 0) (vert 1) := by simp [pulled, dir]
    rw [h7, h8, dist_eq_norm, dist_eq_norm]
    have h9 : vert 0 - vert 1 = (-2 : ℝ) • (vert 3 - vert 4) := by
      ext k; fin_cases k <;> simp [vert] <;> norm_num
    rw [h9, norm_smul]
    norm_num

end MinimalityExtra.SeptopertNotIsolated

end
