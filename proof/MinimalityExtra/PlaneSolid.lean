module

public import MinimalityExtra.WideRigid
public import MinimalityExtra.NearPlanes
public import MinimalityExtra.NearShell

/-!
# Solids given by planes with integer normals: the planes can be moved

`nopertsWithFaces`: Let a robust Nopert be given by `m` planes `⟪n f, x⟫ = c` with integer normals, and let every vertex lie on exactly
three of them. Then all solids whose `m` planes are close to these have `m` faces and are not Rupert. All conditions on the planes are tests
with integers (`Simple`), which the kernel decides for a given solid. The notation is that of `MinimalityExtra.WideRigid`: `M` are the
normals, `Q` the vertices times `L`, and `T i` the three planes through the vertex `i`. `F f` are three vertices on the plane `f`.
-/

@[expose] public section

namespace MinimalityExtra.PlaneSolid
open Noperts
open WideCover (toR dz dtz ptz)
open ViewCover (V3)
open scoped RealInnerProductSpace Topology

variable {m n : ℕ} {M : Fin m → V3} {c L : ℕ} {Q : Fin n → V3} {T : Fin n → Fin m × Fin m × Fin m} {F : Fin m → Fin n × Fin n × Fin n}
  {v : Fin n → ℝ³}

/-- Every vertex lies strictly below the planes that do not contain it. -/
def Below (M : Fin m → V3) (T : Fin n → Fin m × Fin m × Fin m) : Prop :=
  ∀ i, dtz (M (T i).1) (M (T i).2.1) (M (T i).2.2) ≠ 0 ∧
    ∀ f, (f = (T i).1 ∨ f = (T i).2.1 ∨ f = (T i).2.2) ∨
      dz (M f) (ptz (M (T i).1) (M (T i).2.1) (M (T i).2.2)) * dtz (M (T i).1) (M (T i).2.1) (M (T i).2.2) <
        dtz (M (T i).1) (M (T i).2.1) (M (T i).2.2) ^ 2

/-- Three different planes meet in a vertex or strictly outside the solid. -/
def Meet (M : Fin m → V3) (T : Fin n → Fin m × Fin m × Fin m) : Prop :=
  ∀ a b d, (a = b ∨ b = d ∨ a = d) ∨
    (∃ i, ((T i).1 = a ∨ (T i).1 = b ∨ (T i).1 = d) ∧ ((T i).2.1 = a ∨ (T i).2.1 = b ∨ (T i).2.1 = d) ∧
      ((T i).2.2 = a ∨ (T i).2.2 = b ∨ (T i).2.2 = d)) ∨
    ∃ f, dtz (M a) (M b) (M d) ^ 2 < dz (M f) (ptz (M a) (M b) (M d)) * dtz (M a) (M b) (M d)

/-- The points `Q` are the vertices, and `F f` are three independent vertices on the plane `f`. -/
def Incident (M : Fin m → V3) (c L : ℕ) (Q : Fin n → V3) (T : Fin n → Fin m × Fin m × Fin m) (F : Fin m → Fin n × Fin n × Fin n) : Prop :=
  (∀ i, dz (M (T i).1) (Q i) = c * L ∧ dz (M (T i).2.1) (Q i) = c * L ∧ dz (M (T i).2.2) (Q i) = c * L) ∧
  ∀ f, dtz (Q (F f).1) (Q (F f).2.1) (Q (F f).2.2) ≠ 0 ∧
    ∀ i, (i = (F f).1 ∨ i = (F f).2.1 ∨ i = (F f).2.2) → f = (T i).1 ∨ f = (T i).2.1 ∨ f = (T i).2.2

/-- The tests: the vertices are simple, and the planes are different. -/
def Simple (M : Fin m → V3) (c L : ℕ) (Q : Fin n → V3) (T : Fin n → Fin m × Fin m × Fin m) (F : Fin m → Fin n × Fin n × Fin n) : Prop :=
  Below M T ∧ Meet M T ∧ Incident M c L Q T F ∧ Function.Injective M

theorem tdet_toR (a b d : V3) : PlanePolytope.tdet (toR a) (toR b) (toR d) = (dtz a b d : ℝ) := by
  simp only [PlanePolytope.tdet, toR, dtz, dz, WideCover.crz, PiLp.toLp_apply, Matrix.cons_val]
  push_cast
  ring

theorem inner_tpt_toR (f a b d : V3) : ⟪toR f, PlanePolytope.tpt (toR a) (toR b) (toR d)⟫ = (dz f (ptz a b d) : ℝ) := by
  simp only [PlanePolytope.inner_coord, PlanePolytope.tpt, toR, ptz, dz, WideCover.crz, PiLp.toLp_apply, Matrix.cons_val]
  push_cast
  ring

theorem toR_injective : Function.Injective toR := by
  intro a b e
  have e0 := congrArg (fun p : ℝ³ => p 0) e
  have e1 := congrArg (fun p : ℝ³ => p 1) e
  have e2 := congrArg (fun p : ℝ³ => p 2) e
  simp only [toR, PiLp.toLp_apply, Matrix.cons_val] at e0 e1 e2
  exact Prod.ext (by exact_mod_cast e0) (Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2))

/-- The vertex number `i` of the solid with the normals `N`. -/
noncomputable def moved (c : ℕ) (T : Fin n → Fin m × Fin m × Fin m) (N : Fin m → ℝ³) (i : Fin n) : ℝ³ :=
  PlanePolytope.vertex c (N (T i).1) (N (T i).2.1) (N (T i).2.2)

theorem tdet_ne (h : Below M T) (i : Fin n) : PlanePolytope.tdet (toR (M (T i).1)) (toR (M (T i).2.1)) (toR (M (T i).2.2)) ≠ 0 := by
  rw [tdet_toR]
  exact_mod_cast (h i).1

theorem moved_self (hL : 0 < L) (h : Simple M c L Q T F) (hv : ∀ i, toR (Q i) = (L : ℝ) • v i) (i : Fin n) :
    moved c T (fun f => toR (M f)) i = v i := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have on : ∀ {f}, dz (M f) (Q i) = c * L → ⟪toR (M f), v i⟫ = (c : ℝ) := by
    intro f h
    have e := WideCover.inner_toR (M := M) hv f i
    rw [h] at e
    push_cast at e
    exact mul_left_cancel₀ hL' (by linarith)
  obtain ⟨p, q, r⟩ := h.2.2.1.1 i
  exact (PlanePolytope.eq_vertex (tdet_ne h.1 i) (on p) (on q) (on r)).symm

theorem tendsto_moved (hL : 0 < L) (h : Simple M c L Q T F) (hv : ∀ i, toR (Q i) = (L : ℝ) • v i) (i : Fin n) :
    Filter.Tendsto (fun N => moved c T N i) (𝓝 fun f => toR (M f)) (𝓝 (v i)) := by
  rw [← moved_self hL h hv]
  exact PlanePolytope.tendsto_vertex (N := fun f => toR (M f)) (tdet_ne h.1 i)

theorem face_det (h : Simple M c L Q T F) (hv : ∀ i, toR (Q i) = (L : ℝ) • v i) (f : Fin m) :
    PlanePolytope.tdet (v (F f).1) (v (F f).2.1) (v (F f).2.2) ≠ 0 := by
  intro h0
  refine (h.2.2.1.2 f).1 ?_
  have : ((dtz (Q (F f).1) (Q (F f).2.1) (Q (F f).2.2) : ℤ) : ℝ) = 0 := by
    rw [← tdet_toR, hv, hv, hv]
    simp only [PlanePolytope.tdet, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination (L : ℝ) ^ 3 * h0
  exact_mod_cast this

theorem inner_moved {N : Fin m → ℝ³} {i : Fin n} (h : PlanePolytope.tdet (N (T i).1) (N (T i).2.1) (N (T i).2.2) ≠ 0)
    {f : Fin m} (hf : f = (T i).1 ∨ f = (T i).2.1 ∨ f = (T i).2.2) : ⟪N f, moved c T N i⟫ = (c : ℝ) := by
  rw [moved, PlanePolytope.inner_vertex]
  rcases hf with rfl | rfl | rfl
  · rw [PlanePolytope.inner_tpt₁, div_mul_cancel₀ _ h]
  · rw [PlanePolytope.inner_tpt₂, div_mul_cancel₀ _ h]
  · rw [PlanePolytope.inner_tpt₃, div_mul_cancel₀ _ h]

theorem zero_mem_interior (hc : 0 < c) (N : Fin m → ℝ³) : (0 : ℝ³) ∈ interior {x : ℝ³ | ∀ f, ⟪N f, x⟫ ≤ (c : ℝ)} := by
  have ho : IsOpen (⋂ f, {x : ℝ³ | ⟪N f, x⟫ < (c : ℝ)}) :=
    isOpen_iInter_of_finite fun f => isOpen_lt (by fun_prop) continuous_const
  have hs : (⋂ f, {x : ℝ³ | ⟪N f, x⟫ < (c : ℝ)}) ⊆ {x : ℝ³ | ∀ f, ⟪N f, x⟫ ≤ (c : ℝ)} := fun x hx f =>
    le_of_lt (show ⟪N f, x⟫ < (c : ℝ) from Set.mem_iInter.mp hx f)
  refine interior_maximal hs ho (Set.mem_iInter.mpr fun f => ?_)
  simpa using hc

/-- **The planes of a robust Nopert can be moved**, if each vertex lies on exactly three of them. The solids with nearly the same planes
have the same number of faces and are not Rupert. -/
theorem nopertsWithFaces (hc : 0 < c) (hL : 0 < L) (h : Simple M c L Q T F) (hv : ∀ i, toR (Q i) = (L : ℝ) • v i)
    (hb : Bornology.IsBounded {x : ℝ³ | ∀ f, ⟪toR (M f), x⟫ ≤ (c : ℝ)})
    (rob : ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin n → ℝ³, (∀ i, ‖w i - v i‖ < ε) → ¬ IsRupert (Finset.univ.image w)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : Fin m → ℝ³, (∀ f, ‖N f - toR (M f)‖ < ε) →
      let K : Set ℝ³ := {x | ∀ f, ⟪N f, x⟫ ≤ (c : ℝ)}
      Function.Injective N ∧ (interior K).Nonempty ∧
      (∀ f, ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, LinearIndependent ℝ ![x, y, z] ∧
        ⟪N f, x⟫ = (c : ℝ) ∧ ⟪N f, y⟫ = (c : ℝ) ∧ ⟪N f, z⟫ = (c : ℝ)) ∧
      ∃ vs : Finset ℝ³, convexHull ℝ vs = K ∧ ¬ IsRupert vs := by
  obtain ⟨δ, hδ, rob⟩ := rob
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hb
  have e0 : ∀ᶠ N in 𝓝 (fun f => toR (M f)), convexHull ℝ (Set.range (moved c T N)) = {x : ℝ³ | ∀ f, ⟪N f, x⟫ ≤ (c : ℝ)} := by
    refine PlanePolytope.hull_near (T := T) (r := max r 1) (by exact_mod_cast hc) (by positivity)
      (fun x hx => (hr x hx).trans (le_max_left _ _)) (fun i => ?_) (fun a b d => ?_)
    · simp only [tdet_toR, inner_tpt_toR]
      exact_mod_cast h.1 i
    · simp only [tdet_toR, inner_tpt_toR]
      exact_mod_cast h.2.1 a b d
  have e1 : ∀ᶠ N in 𝓝 (fun f => toR (M f)), ∀ i, PlanePolytope.tdet (N (T i).1) (N (T i).2.1) (N (T i).2.2) ≠ 0 :=
    Filter.eventually_all.mpr fun i => ((PlanePolytope.continuous_tdet (continuous_apply (A := fun _ : Fin m => ℝ³) _) (continuous_apply _)
      (continuous_apply _)).tendsto fun f => toR (M f)).eventually_ne (tdet_ne h.1 i)
  have e2 : ∀ᶠ N in 𝓝 (fun f => toR (M f)), ∀ i, ‖moved c T N i - v i‖ < δ :=
    Filter.eventually_all.mpr fun i => by
      simpa [dist_eq_norm] using (tendsto_moved hL h hv i).eventually (Metric.ball_mem_nhds _ hδ)
  have e3 : ∀ᶠ N in 𝓝 (fun f => toR (M f)), ∀ f,
      PlanePolytope.tdet (moved c T N (F f).1) (moved c T N (F f).2.1) (moved c T N (F f).2.2) ≠ 0 :=
    Filter.eventually_all.mpr fun f => by
      have hc : Continuous fun p : ℝ³ × ℝ³ × ℝ³ => PlanePolytope.tdet p.1 p.2.1 p.2.2 :=
        PlanePolytope.continuous_tdet continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
      exact ((hc.tendsto _).comp ((tendsto_moved hL h hv _).prodMk_nhds
        ((tendsto_moved hL h hv _).prodMk_nhds (tendsto_moved hL h hv _)))).eventually_ne (face_det h hv f)
  have e4 : ∀ᶠ N in 𝓝 (fun f => toR (M f)), ∀ f g, f ≠ g → N f ≠ N g := by
    refine Filter.eventually_all.mpr fun f => Filter.eventually_all.mpr fun g => ?_
    by_cases hfg : f = g
    · exact Filter.Eventually.of_forall fun _ h' => absurd hfg h'
    · exact (((continuous_apply (A := fun _ : Fin m => ℝ³) f).sub (continuous_apply g)).tendsto (fun f => toR (M f)) |>.eventually_ne
        (sub_ne_zero.mpr fun e => hfg (h.2.2.2 (toR_injective e)))).mono fun _ h _ => sub_ne_zero.mp h
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp (e0.and (e1.and (e2.and (e3.and e4))))
  refine ⟨ε, hε, fun N hN => ?_⟩
  obtain ⟨hull, d1, d2, d3, d4⟩ := H ((dist_pi_lt_iff hε).mpr fun f => by rw [dist_eq_norm]; exact hN f)
  have mem : ∀ i, moved c T N i ∈ {x : ℝ³ | ∀ f, ⟪N f, x⟫ ≤ (c : ℝ)} := fun i => hull ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
  have on := fun f => (h.2.2.1.2 f).2
  refine ⟨fun f g h => by_contra fun hne => d4 f g hne h, ⟨0, zero_mem_interior hc N⟩, fun f => ?_, Finset.univ.image (moved c T N), ?_,
    rob _ d2⟩
  · exact ⟨_, mem _, _, mem _, _, mem _, PlanePolytope.linearIndependent_of_tdet (d3 f), inner_moved (d1 _) (on f _ (Or.inl rfl)),
      inner_moved (d1 _) (on f _ (Or.inr (Or.inl rfl))), inner_moved (d1 _) (on f _ (Or.inr (Or.inr rfl)))⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hull]

end MinimalityExtra.PlaneSolid
