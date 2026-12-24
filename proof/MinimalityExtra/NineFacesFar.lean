module

public import MinimalityExtra.FarFits
public import MinimalityExtra.SmallNoperts
public import NineFaces.SolidModel
public import MinimalityExtra.NearPlanes

/-!
# The solid with nine faces fits into itself only near the identity

`fitsOnlyWithin_of_farTables`: If the far tables of the solid with nine faces are valid (`NineFaces.FarTablesValid`), then a shadow of it
fits into a shadow of it, even with contact, only if the relative rotation has an angle of at most `2 arctan (1 / 256)`, about 0.45 degrees.
With the near part (`nineFacesIsRobustNopert_of_far`) the solid is then a robust Nopert (`nineFacesIsRobustNopert_of_farTables`).
Every vertex lies on exactly three planes, so the planes can be moved, too: all solids with nearly the same nine planes have nine
faces and are not Rupert (`nopertsWithNineFaces_of_farTables`). These implications are proved in Lean. Their hypothesis is not
proved here. It is checked by the program `checkNineFacesFar`, which is compiled code.
-/

@[expose] public section

namespace MinimalityExtra.NineFacesFar
open Noperts
open scoped RealInnerProductSpace Topology

/-- The rational points times the common denominator are the integer points of `NineFacesRigid`. -/
theorem den_mul_vertices : ∀ i : Fin 14,
    (NineFaces.den : ℚ) * _root_.NineFaces.vertices i 0 = (NineFaces.pts.getD i (0, 0, 0)).1 ∧
    (NineFaces.den : ℚ) * _root_.NineFaces.vertices i 1 = (NineFaces.pts.getD i (0, 0, 0)).2.1 ∧
    (NineFaces.den : ℚ) * _root_.NineFaces.vertices i 2 = (NineFaces.pts.getD i (0, 0, 0)).2.2 := by
  decide +kernel

theorem toR3_vertices (i : Fin 14) : toR3 (_root_.NineFaces.vertices i) = nineVertices i := by
  have hd : (NineFaces.den : ℝ) ≠ 0 := by exact_mod_cast NineFacesNear.den_pos.ne'
  obtain ⟨h0, h1, h2⟩ := den_mul_vertices i
  have h0' : (NineFaces.den : ℝ) * (_root_.NineFaces.vertices i 0 : ℝ) = (NineFaces.pts.getD i (0, 0, 0)).1 := by exact_mod_cast h0
  have h1' : (NineFaces.den : ℝ) * (_root_.NineFaces.vertices i 1 : ℝ) = (NineFaces.pts.getD i (0, 0, 0)).2.1 := by exact_mod_cast h1
  have h2' : (NineFaces.den : ℝ) * (_root_.NineFaces.vertices i 2 : ℝ) = (NineFaces.pts.getD i (0, 0, 0)).2.2 := by exact_mod_cast h2
  rw [nineVertices, eq_inv_smul_iff₀ hd]
  ext j
  fin_cases j
  · simpa [toR3, WideCover.toR] using h0'
  · simpa [toR3, WideCover.toR] using h1'
  · simpa [toR3, WideCover.toR] using h2'

/-- **Fits of the solid with nine faces have nearly the same orientation**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables (h : _root_.NineFaces.FarTablesValid) : FitsOnlyWithin nineVertices 256 := by
  rw [← funext toR3_vertices]
  refine MinimalityExtra.fitsOnlyWithin_of_farTables _root_.NineFaces.vertices_sq_norm_bounds ?_
  rw [show (1 / ((256 : ℕ) : ℚ) ^ 2) = 1 / 256 ^ 2 by norm_num]
  exact h

/-- The solid with nine faces is a robust Nopert, given valid far tables. -/
theorem nineFacesIsRobustNopert_of_farTables (h : _root_.NineFaces.FarTablesValid) : NineFacesIsRobustNopert :=
  nineFacesIsRobustNopert_of_far (fitsOnlyWithin_of_farTables h)

/-! ### Moving the planes -/

section Planes
open WideCover (toR dz dtz ptz)
open MinimalityExtra.NineFaces (nrm tri fac)

theorem tdet_toR (a b d : ViewCover.V3) : PlanePolytope.tdet (toR a) (toR b) (toR d) = (dtz a b d : ℝ) := by
  simp only [PlanePolytope.tdet, toR, dtz, dz, WideCover.crz, PiLp.toLp_apply, Matrix.cons_val]
  push_cast
  ring

theorem inner_tpt_toR (f a b d : ViewCover.V3) :
    ⟪toR f, PlanePolytope.tpt (toR a) (toR b) (toR d)⟫ = (dz f (ptz a b d) : ℝ) := by
  simp only [PlanePolytope.inner_coord, PlanePolytope.tpt, toR, ptz, dz, WideCover.crz, PiLp.toLp_apply, Matrix.cons_val]
  push_cast
  ring

/-- Every vertex lies strictly below the planes that do not contain it. -/
theorem simple₁ : ∀ i : Fin 14, dtz (nrm (tri i).1) (nrm (tri i).2.1) (nrm (tri i).2.2) ≠ 0 ∧
    ∀ f, (f = (tri i).1 ∨ f = (tri i).2.1 ∨ f = (tri i).2.2) ∨
      dz (nrm f) (ptz (nrm (tri i).1) (nrm (tri i).2.1) (nrm (tri i).2.2)) * dtz (nrm (tri i).1) (nrm (tri i).2.1) (nrm (tri i).2.2) <
        dtz (nrm (tri i).1) (nrm (tri i).2.1) (nrm (tri i).2.2) ^ 2 := by
  decide +kernel

/-- Three different planes meet in a vertex or strictly outside the solid. -/
theorem simple₂ : ∀ a b d : Fin 9, (a = b ∨ b = d ∨ a = d) ∨
    (∃ i, ((tri i).1 = a ∨ (tri i).1 = b ∨ (tri i).1 = d) ∧ ((tri i).2.1 = a ∨ (tri i).2.1 = b ∨ (tri i).2.1 = d) ∧
      ((tri i).2.2 = a ∨ (tri i).2.2 = b ∨ (tri i).2.2 = d)) ∨
    ∃ f, dtz (nrm a) (nrm b) (nrm d) ^ 2 < dz (nrm f) (ptz (nrm a) (nrm b) (nrm d)) * dtz (nrm a) (nrm b) (nrm d) := by
  decide +kernel

/-- The three chosen vertices of a face lie on its plane. -/
theorem on_face : ∀ (f : Fin 9) (i : Fin 14), (i = (fac f).1 ∨ i = (fac f).2.1 ∨ i = (fac f).2.2) →
    f = (tri i).1 ∨ f = (tri i).2.1 ∨ f = (tri i).2.2 := by
  decide +kernel

theorem nrm_injective : Function.Injective nrm := by
  unfold Function.Injective
  decide +kernel

theorem normals_ne {f g : Fin 9} (h : f ≠ g) : nineFaceNormals f ≠ nineFaceNormals g := by
  rw [NineFaces.nrm_eq, NineFaces.nrm_eq]
  intro e
  refine h (nrm_injective ?_)
  have e0 := congrArg (fun p : ℝ³ => p 0) e
  have e1 := congrArg (fun p : ℝ³ => p 1) e
  have e2 := congrArg (fun p : ℝ³ => p 2) e
  simp only [toR, PiLp.toLp_apply, Matrix.cons_val] at e0 e1 e2
  exact Prod.ext (by exact_mod_cast e0) (Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2))

/-- The vertex number `i` of the solid with the normals `n`. -/
noncomputable def movedVertex (n : Fin 9 → ℝ³) (i : Fin 14) : ℝ³ :=
  PlanePolytope.vertex 1000 (n (tri i).1) (n (tri i).2.1) (n (tri i).2.2)

theorem tdet_ne (i : Fin 14) :
    PlanePolytope.tdet (nineFaceNormals (tri i).1) (nineFaceNormals (tri i).2.1) (nineFaceNormals (tri i).2.2) ≠ 0 := by
  simp only [NineFaces.nrm_eq, tdet_toR]
  exact_mod_cast (simple₁ i).1

theorem movedVertex_self (i : Fin 14) : movedVertex nineFaceNormals i = nineVertices i := by
  have hL : (NineFaces.den : ℝ) ≠ 0 := by exact_mod_cast NineFacesNear.den_pos.ne'
  have on : ∀ {f}, dz (nrm f) (NineFaces.pts.getD i (0, 0, 0)) = 1000 * NineFaces.den →
      ⟪nineFaceNormals f, nineVertices i⟫ = 1000 := by
    intro f h
    have e := WideCover.inner_toR (M := nrm) (P := fun i : Fin 14 => NineFaces.pts.getD i (0, 0, 0)) NineFacesNear.toR_eq f i
    rw [h, ← NineFaces.nrm_eq] at e
    push_cast at e
    exact mul_left_cancel₀ hL (by linarith)
  obtain ⟨p, q, r⟩ := (NineFaces.planes.2.2 i).1
  exact (PlanePolytope.eq_vertex (tdet_ne i) (on p) (on q) (on r)).symm

theorem hull_moved : ∀ᶠ n in 𝓝 nineFaceNormals,
    convexHull ℝ (Set.range (movedVertex n)) = {x : ℝ³ | ∀ f, ⟪n f, x⟫ ≤ 1000} := by
  refine PlanePolytope.hull_near (T := tri) (r := 4) (by norm_num) (by norm_num) (fun x hx => ?_) (fun i => ?_) (fun a b d => ?_)
  · have h : ∀ k, |x k| ≤ 2 := NineFaces.bounds x fun f => by rw [← NineFaces.nrm_eq]; exact_mod_cast hx f
    have h0 := abs_le.mp (h 0)
    have h1 := abs_le.mp (h 1)
    have h2 := abs_le.mp (h 2)
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · simp only [NineFaces.nrm_eq, tdet_toR, inner_tpt_toR]
    exact_mod_cast simple₁ i
  · simp only [NineFaces.nrm_eq, tdet_toR, inner_tpt_toR]
    exact_mod_cast simple₂ a b d

theorem tendsto_movedVertex (i : Fin 14) : Filter.Tendsto (fun n => movedVertex n i) (𝓝 nineFaceNormals) (𝓝 (nineVertices i)) := by
  rw [← movedVertex_self]
  exact PlanePolytope.tendsto_vertex (tdet_ne i)

theorem face_det (f : Fin 9) :
    PlanePolytope.tdet (nineVertices (fac f).1) (nineVertices (fac f).2.1) (nineVertices (fac f).2.2) ≠ 0 := by
  intro h0
  refine (NineFaces.faces f).2.2.2 ?_
  have : ((dtz (NineFaces.pts.getD (fac f).1 (0, 0, 0)) (NineFaces.pts.getD (fac f).2.1 (0, 0, 0))
      (NineFaces.pts.getD (fac f).2.2 (0, 0, 0)) : ℤ) : ℝ) = 0 := by
    rw [← tdet_toR, NineFacesNear.toR_eq, NineFacesNear.toR_eq, NineFacesNear.toR_eq]
    simp only [PlanePolytope.tdet, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination (NineFaces.den : ℝ) ^ 3 * h0
  exact_mod_cast this

theorem inner_movedVertex {n : Fin 9 → ℝ³} {i : Fin 14} (h : PlanePolytope.tdet (n (tri i).1) (n (tri i).2.1) (n (tri i).2.2) ≠ 0)
    {f : Fin 9} (hf : f = (tri i).1 ∨ f = (tri i).2.1 ∨ f = (tri i).2.2) : ⟪n f, movedVertex n i⟫ = 1000 := by
  rw [movedVertex, PlanePolytope.inner_vertex]
  rcases hf with rfl | rfl | rfl
  · rw [PlanePolytope.inner_tpt₁, div_mul_cancel₀ _ h]
  · rw [PlanePolytope.inner_tpt₂, div_mul_cancel₀ _ h]
  · rw [PlanePolytope.inner_tpt₃, div_mul_cancel₀ _ h]

theorem zero_mem_interior (n : Fin 9 → ℝ³) : (0 : ℝ³) ∈ interior {x : ℝ³ | ∀ f, ⟪n f, x⟫ ≤ 1000} := by
  have ho : IsOpen (⋂ f, {x : ℝ³ | ⟪n f, x⟫ < 1000}) :=
    isOpen_iInter_of_finite fun f => isOpen_lt (by fun_prop) continuous_const
  have hs : (⋂ f, {x : ℝ³ | ⟪n f, x⟫ < 1000}) ⊆ {x : ℝ³ | ∀ f, ⟪n f, x⟫ ≤ 1000} := fun x hx f =>
    le_of_lt (show ⟪n f, x⟫ < 1000 from Set.mem_iInter.mp hx f)
  refine interior_maximal hs ho (Set.mem_iInter.mpr fun f => ?_)
  simp

/-- All solids whose nine planes are close to those of the solid with nine faces have nine faces and are not Rupert, if shadows of the solid
fit into shadows only for relative rotations with `tan (θ / 2) ≤ 1 / 256`. -/
theorem nopertsWithNineFaces_of_far (far : FitsOnlyWithin nineVertices 256) : NopertsWithNineFaces := by
  obtain ⟨-, δ, hδ, rob⟩ := robust_of_far_near rigid_nineVertices far fun _ hRi _ hRo _ hn hf =>
    nineFaces_near hRi hRo (by norm_num at hn ⊢; exact hn) hf
  have e1 : ∀ᶠ n in 𝓝 nineFaceNormals, ∀ i, PlanePolytope.tdet (n (tri i).1) (n (tri i).2.1) (n (tri i).2.2) ≠ 0 :=
    Filter.eventually_all.mpr fun i => ((PlanePolytope.continuous_tdet (continuous_apply (A := fun _ : Fin 9 => ℝ³) _) (continuous_apply _)
      (continuous_apply _)).tendsto nineFaceNormals).eventually_ne (tdet_ne i)
  have e2 : ∀ᶠ n in 𝓝 nineFaceNormals, ∀ i, ‖movedVertex n i - nineVertices i‖ < δ :=
    Filter.eventually_all.mpr fun i => by
      simpa [dist_eq_norm] using (tendsto_movedVertex i).eventually (Metric.ball_mem_nhds _ hδ)
  have e3 : ∀ᶠ n in 𝓝 nineFaceNormals, ∀ f,
      PlanePolytope.tdet (movedVertex n (fac f).1) (movedVertex n (fac f).2.1) (movedVertex n (fac f).2.2) ≠ 0 :=
    Filter.eventually_all.mpr fun f => by
      have hc : Continuous fun p : ℝ³ × ℝ³ × ℝ³ => PlanePolytope.tdet p.1 p.2.1 p.2.2 :=
        PlanePolytope.continuous_tdet continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
      exact ((hc.tendsto _).comp ((tendsto_movedVertex _).prodMk_nhds
        ((tendsto_movedVertex _).prodMk_nhds (tendsto_movedVertex _)))).eventually_ne (face_det f)
  have e4 : ∀ᶠ n in 𝓝 nineFaceNormals, ∀ f g, f ≠ g → n f ≠ n g := by
    refine Filter.eventually_all.mpr fun f => Filter.eventually_all.mpr fun g => ?_
    by_cases h : f = g
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · exact (((continuous_apply (A := fun _ : Fin 9 => ℝ³) f).sub (continuous_apply g)).tendsto nineFaceNormals |>.eventually_ne
        (sub_ne_zero.mpr (normals_ne h))).mono fun _ h _ => sub_ne_zero.mp h
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp (hull_moved.and (e1.and (e2.and (e3.and e4))))
  refine ⟨ε, hε, fun n hn => ?_⟩
  obtain ⟨hull, d1, d2, d3, d4⟩ := H ((dist_pi_lt_iff hε).mpr fun f => by rw [dist_eq_norm]; exact hn f)
  have mem : ∀ i, movedVertex n i ∈ {x : ℝ³ | ∀ f, ⟪n f, x⟫ ≤ 1000} := fun i => hull ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
  refine ⟨fun f g h => by_contra fun hne => d4 f g hne h, ⟨0, zero_mem_interior n⟩, fun f => ?_, Finset.univ.image (movedVertex n), ?_,
    rob _ d2⟩
  · exact ⟨_, mem _, _, mem _, _, mem _, PlanePolytope.linearIndependent_of_tdet (d3 f), inner_movedVertex (d1 _) (on_face f _ (Or.inl rfl)),
      inner_movedVertex (d1 _) (on_face f _ (Or.inr (Or.inl rfl))), inner_movedVertex (d1 _) (on_face f _ (Or.inr (Or.inr rfl)))⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hull]

/-- All solids whose nine planes are close to those of the solid with nine faces have nine faces and are not Rupert, given valid far tables. -/
theorem nopertsWithNineFaces_of_farTables (h : _root_.NineFaces.FarTablesValid) : NopertsWithNineFaces :=
  nopertsWithNineFaces_of_far (fitsOnlyWithin_of_farTables h)

theorem existsNopertWithNineFaces_of_near (h : NopertsWithNineFaces) : ExistsNopertWithNineFaces := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨inj, int, faces, vs, hull, hvs⟩ := h nineFaceNormals fun f => by simpa using hε
  have scale : ∀ (f : Fin 9) (x : ℝ³), ⟪(1000 : ℝ)⁻¹ • nineFaceNormals f, x⟫ = 1000⁻¹ * ⟪nineFaceNormals f, x⟫ :=
    fun f x => real_inner_smul_left _ _ _
  have hK : {x : ℝ³ | ∀ f, ⟪(1000 : ℝ)⁻¹ • nineFaceNormals f, x⟫ ≤ 1} = {x : ℝ³ | ∀ f, ⟪nineFaceNormals f, x⟫ ≤ 1000} := by
    ext x
    refine forall_congr' fun f => ?_
    rw [scale, inv_mul_le_iff₀ (by norm_num), mul_one]
  refine ⟨fun f => (1000 : ℝ)⁻¹ • nineFaceNormals f, ?_⟩
  simp only [hK]
  refine ⟨fun f g e => inj (smul_right_injective _ (by norm_num : (1000 : ℝ)⁻¹ ≠ 0) e), int, fun f => ?_, vs, hull, hvs⟩
  obtain ⟨x, hx, y, hy, z, hz, li, a, b, c⟩ := faces f
  exact ⟨x, hx, y, hy, z, hz, li, by rw [scale, a]; norm_num, by rw [scale, b]; norm_num, by rw [scale, c]; norm_num⟩

/-- There is a solid with nine faces that is not Rupert, given valid far tables. -/
theorem existsNopertWithNineFaces_of_farTables (h : _root_.NineFaces.FarTablesValid) : ExistsNopertWithNineFaces :=
  existsNopertWithNineFaces_of_near (nopertsWithNineFaces_of_farTables h)

end Planes

end MinimalityExtra.NineFacesFar
