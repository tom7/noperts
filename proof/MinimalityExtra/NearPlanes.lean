module

public import MinimalityExtra.PlanePolytope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Moving the planes of a simple polytope

Let `K = {x | ∀ f, ⟪N f, x⟫ ≤ c}` be a bounded polytope with `c > 0`, such that each vertex lies on exactly three of the planes and
no other three planes meet in a point of `K`. If the normals `N f` move a little, then the planes through the vertices stay the
same and the vertices move a little (`hull_near`): `K` is the convex hull of the points `vertex c (M a) (M b) (M d)`, for the
same triples `(a, b, d)`, for all `M` close to `N`.
-/

@[expose] public section

namespace MinimalityExtra
open scoped RealInnerProductSpace Topology

namespace PlanePolytope

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The determinant of three vectors. -/
def tdet (a b d : E) : ℝ :=
  a 0 * (b 1 * d 2 - b 2 * d 1) + a 1 * (b 2 * d 0 - b 0 * d 2) + a 2 * (b 0 * d 1 - b 1 * d 0)

/-- `b × d + d × a + a × b`, which is the common point of the planes `⟪a, x⟫ = ⟪b, x⟫ = ⟪d, x⟫ = 1` times `tdet a b d`. -/
noncomputable def tpt (a b d : E) : E :=
  !₂[b 1 * d 2 - b 2 * d 1 + (d 1 * a 2 - d 2 * a 1) + (a 1 * b 2 - a 2 * b 1),
    b 2 * d 0 - b 0 * d 2 + (d 2 * a 0 - d 0 * a 2) + (a 2 * b 0 - a 0 * b 2),
    b 0 * d 1 - b 1 * d 0 + (d 0 * a 1 - d 1 * a 0) + (a 0 * b 1 - a 1 * b 0)]

/-- The common point of the planes `⟪a, x⟫ = ⟪b, x⟫ = ⟪d, x⟫ = c`. -/
noncomputable def vertex (c : ℝ) (a b d : E) : E := (c / tdet a b d) • tpt a b d

theorem inner_coord (a x : E) : ⟪a, x⟫ = a 0 * x 0 + a 1 * x 1 + a 2 * x 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem inner_tpt₁ (a b d : E) : ⟪a, tpt a b d⟫ = tdet a b d := by
  simp only [inner_coord, tpt, tdet, Matrix.cons_val]; ring

theorem inner_tpt₂ (a b d : E) : ⟪b, tpt a b d⟫ = tdet a b d := by
  simp only [inner_coord, tpt, tdet, Matrix.cons_val]; ring

theorem inner_tpt₃ (a b d : E) : ⟪d, tpt a b d⟫ = tdet a b d := by
  simp only [inner_coord, tpt, tdet, Matrix.cons_val]; ring

/-- Cramer's rule. -/
theorem tdet_smul {a b d x : E} {c : ℝ} (ha : ⟪a, x⟫ = c) (hb : ⟪b, x⟫ = c) (hd : ⟪d, x⟫ = c) :
    tdet a b d • x = c • tpt a b d := by
  rw [inner_coord] at ha hb hd
  ext k
  fin_cases k <;> simp only [tdet, tpt, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination (b 1 * d 2 - b 2 * d 1) * ha + (d 1 * a 2 - d 2 * a 1) * hb + (a 1 * b 2 - a 2 * b 1) * hd
  · linear_combination (b 2 * d 0 - b 0 * d 2) * ha + (d 2 * a 0 - d 0 * a 2) * hb + (a 2 * b 0 - a 0 * b 2) * hd
  · linear_combination (b 0 * d 1 - b 1 * d 0) * ha + (d 0 * a 1 - d 1 * a 0) * hb + (a 0 * b 1 - a 1 * b 0) * hd

theorem eq_vertex {a b d x : E} {c : ℝ} (h : tdet a b d ≠ 0) (ha : ⟪a, x⟫ = c) (hb : ⟪b, x⟫ = c) (hd : ⟪d, x⟫ = c) :
    x = vertex c a b d := by
  rw [vertex, div_eq_inv_mul, mul_smul, ← tdet_smul ha hb hd, inv_smul_smul₀ h]

theorem inner_vertex {a b d f : E} (c : ℝ) : ⟪f, vertex c a b d⟫ = c / tdet a b d * ⟪f, tpt a b d⟫ := by
  rw [vertex, inner_smul_right]

theorem continuous_tdet {X : Type*} [TopologicalSpace X] {a b d : X → E} (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) : Continuous fun x => tdet (a x) (b x) (d x) := by
  unfold tdet
  fun_prop

theorem continuous_tpt {X : Type*} [TopologicalSpace X] {a b d : X → E} (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) : Continuous fun x => tpt (a x) (b x) (d x) := by
  unfold tpt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

theorem linearIndependent_of_tdet {a b d : E} (h : tdet a b d ≠ 0) : LinearIndependent ℝ ![a, b, d] := by
  have hm : Matrix.det !![a 0, a 1, a 2; b 0, b 1, b 2; d 0, d 1, d 2] ≠ 0 := by
    convert h using 1
    rw [Matrix.det_fin_three]
    simp [tdet]
    ring
  rw [Fintype.linearIndependent_iff]
  intro w hw
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero hm (funext fun k => ?_))
  have := congrArg (fun p : E => p k) hw
  simp only [Fin.sum_univ_three, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
  fin_cases k <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this

variable {m n : ℕ} {N : Fin m → E} {c r : ℝ} {T : Fin n → Fin m × Fin m × Fin m}

/-- If the normals move by at most `c / (2 r)`, then a polytope in the ball of radius `r` stays in the ball of radius `2 r`. -/
theorem norm_le_near (hr : 0 < r) (hb : ∀ x : E, (∀ f, ⟪N f, x⟫ ≤ c) → ‖x‖ ≤ r) {M : Fin m → E}
    (hM : ∀ f, ‖M f - N f‖ ≤ c / (2 * r)) {x : E} (hx : ∀ f, ⟪M f, x⟫ ≤ c) : ‖x‖ ≤ 2 * r := by
  have hs : (0 : ℝ) < 1 + ‖x‖ / (2 * r) := by positivity
  have h := hb ((1 + ‖x‖ / (2 * r))⁻¹ • x) fun f => by
    rw [inner_smul_right, inv_mul_le_iff₀ hs]
    have h1 : ⟪N f, x⟫ = ⟪M f, x⟫ - ⟪M f - N f, x⟫ := by rw [inner_sub_left]; ring
    have h2 := (abs_le.mp (abs_real_inner_le_norm (M f - N f) x)).1
    have h3 := mul_le_mul_of_nonneg_right (hM f) (norm_nonneg x)
    have h4 : c / (2 * r) * ‖x‖ = ‖x‖ / (2 * r) * c := by ring
    linarith [hx f]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs] at h
  have h5 : (1 + ‖x‖ / (2 * r)) * r = r + ‖x‖ / 2 := by field_simp
  linarith

/-- **The vertices follow the planes.** `T i` are the three planes through the vertex `i`. The first condition says that the vertex lies
strictly below all other planes, the second that three planes which do not belong to a vertex meet strictly outside the
polytope. -/
theorem hull_near (hc : 0 < c) (hr : 0 < r) (hb : ∀ x : E, (∀ f, ⟪N f, x⟫ ≤ c) → ‖x‖ ≤ r)
    (h1 : ∀ i, tdet (N (T i).1) (N (T i).2.1) (N (T i).2.2) ≠ 0 ∧ ∀ f, (f = (T i).1 ∨ f = (T i).2.1 ∨ f = (T i).2.2) ∨
      ⟪N f, tpt (N (T i).1) (N (T i).2.1) (N (T i).2.2)⟫ * tdet (N (T i).1) (N (T i).2.1) (N (T i).2.2) <
        tdet (N (T i).1) (N (T i).2.1) (N (T i).2.2) ^ 2)
    (h2 : ∀ a b d, (a = b ∨ b = d ∨ a = d) ∨
      (∃ i, ((T i).1 = a ∨ (T i).1 = b ∨ (T i).1 = d) ∧ ((T i).2.1 = a ∨ (T i).2.1 = b ∨ (T i).2.1 = d) ∧
        ((T i).2.2 = a ∨ (T i).2.2 = b ∨ (T i).2.2 = d)) ∨
      ∃ f, tdet (N a) (N b) (N d) ^ 2 < ⟪N f, tpt (N a) (N b) (N d)⟫ * tdet (N a) (N b) (N d)) :
    ∀ᶠ M in 𝓝 N, convexHull ℝ (Set.range fun i => vertex c (M (T i).1) (M (T i).2.1) (M (T i).2.2)) =
      {x : E | ∀ f, ⟪M f, x⟫ ≤ c} := by
  have cD : ∀ a b d, Continuous fun M : Fin m → E => tdet (M a) (M b) (M d) := fun a b d =>
    continuous_tdet (continuous_apply a) (continuous_apply b) (continuous_apply d)
  have cP : ∀ f a b d, Continuous fun M : Fin m → E => ⟪M f, tpt (M a) (M b) (M d)⟫ * tdet (M a) (M b) (M d) := fun f a b d =>
    ((continuous_apply f).inner (continuous_tpt (continuous_apply a) (continuous_apply b) (continuous_apply d))).mul (cD a b d)
  have e0 : ∀ᶠ M in 𝓝 N, ∀ f, ‖M f - N f‖ ≤ c / (2 * r) := by
    refine Filter.eventually_all.mpr fun f => ?_
    have : Continuous fun M : Fin m → E => ‖M f - N f‖ := by fun_prop
    refine (this.tendsto N).eventually_le_const ?_
    simp only [sub_self, norm_zero]
    positivity
  have e1 : ∀ᶠ M in 𝓝 N, ∀ i, tdet (M (T i).1) (M (T i).2.1) (M (T i).2.2) ≠ 0 :=
    Filter.eventually_all.mpr fun i => ((cD _ _ _).tendsto N).eventually_ne (h1 i).1
  have e2 : ∀ᶠ M in 𝓝 N, ∀ i f, (f = (T i).1 ∨ f = (T i).2.1 ∨ f = (T i).2.2) ∨
      ⟪M f, tpt (M (T i).1) (M (T i).2.1) (M (T i).2.2)⟫ * tdet (M (T i).1) (M (T i).2.1) (M (T i).2.2) <
        tdet (M (T i).1) (M (T i).2.1) (M (T i).2.2) ^ 2 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun f => ?_
    rcases (h1 i).2 f with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · exact (((cP _ _ _ _).tendsto N).eventually_lt (((cD _ _ _).pow 2).tendsto N) h).mono fun _ h => Or.inr h
  have e3 : ∀ᶠ M in 𝓝 N, ∀ a b d, (a = b ∨ b = d ∨ a = d) ∨
      (∃ i, ((T i).1 = a ∨ (T i).1 = b ∨ (T i).1 = d) ∧ ((T i).2.1 = a ∨ (T i).2.1 = b ∨ (T i).2.1 = d) ∧
        ((T i).2.2 = a ∨ (T i).2.2 = b ∨ (T i).2.2 = d)) ∨
      ∃ f, tdet (M a) (M b) (M d) ^ 2 < ⟪M f, tpt (M a) (M b) (M d)⟫ * tdet (M a) (M b) (M d) := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => Filter.eventually_all.mpr fun d => ?_
    rcases h2 a b d with h | h | ⟨f, h⟩
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · exact Filter.Eventually.of_forall fun _ => Or.inr (Or.inl h)
    · exact ((((cD _ _ _).pow 2).tendsto N).eventually_lt ((cP _ _ _ _).tendsto N) h).mono fun _ h => Or.inr (Or.inr ⟨f, h⟩)
  filter_upwards [e0, e1, e2, e3] with M g0 g1 g2 g3
  refine hull_eq (isBounded_iff_forall_norm_le.mpr ⟨2 * r, fun x hx => norm_le_near hr hb g0 hx⟩) (fun i f => ?_)
    fun x hx g hg hi => ?_
  · have hD := g1 i
    rw [inner_vertex]
    rcases g2 i f with (rfl | rfl | rfl) | h
    · rw [inner_tpt₁, div_mul_cancel₀ _ hD]
    · rw [inner_tpt₂, div_mul_cancel₀ _ hD]
    · rw [inner_tpt₃, div_mul_cancel₀ _ hD]
    · generalize tdet (M (T i).1) (M (T i).2.1) (M (T i).2.2) = D at *
      generalize ⟪M f, tpt (M (T i).1) (M (T i).2.1) (M (T i).2.2)⟫ = q at *
      have hD2 : 0 < D ^ 2 := by positivity
      have : c / D * q = c * (q * D) / D ^ 2 := by field_simp
      rw [this, div_le_iff₀ hD2]
      exact mul_le_mul_of_nonneg_left h.le hc.le
  · rcases g3 (g 0) (g 1) (g 2) with h | ⟨i, p, q, s⟩ | ⟨f, h⟩
    · have hj := hi.injective
      rcases h with h | h | h
      · exact absurd (hj (congrArg M h)) (by decide)
      · exact absurd (hj (congrArg M h)) (by decide)
      · exact absurd (hj (congrArg M h)) (by decide)
    · have on : ∀ k, (k = g 0 ∨ k = g 1 ∨ k = g 2) → ⟪M k, x⟫ = c := by
        rintro k (rfl | rfl | rfl) <;> exact hg _
      exact ⟨i, (eq_vertex (g1 i) (on _ p) (on _ q) (on _ s)).symm⟩
    · have e := congrArg (fun y => ⟪M f, y⟫) (tdet_smul (hg 0) (hg 1) (hg 2))
      simp only [inner_smul_right] at e
      generalize tdet (M (g 0)) (M (g 1)) (M (g 2)) = D at *
      generalize ⟪M f, tpt (M (g 0)) (M (g 1)) (M (g 2))⟫ = q at *
      have h3 : D ^ 2 * ⟪M f, x⟫ ≤ D ^ 2 * c := mul_le_mul_of_nonneg_left (hx f) (sq_nonneg D)
      have h4 : D ^ 2 * ⟪M f, x⟫ = c * (q * D) := by linear_combination D * e
      have h5 := mul_lt_mul_of_pos_left h hc
      linarith

/-- The vertices depend continuously on the planes. -/
theorem tendsto_vertex {a b d : Fin m} (h : tdet (N a) (N b) (N d) ≠ 0) :
    Filter.Tendsto (fun M : Fin m → E => vertex c (M a) (M b) (M d)) (𝓝 N) (𝓝 (vertex c (N a) (N b) (N d))) := by
  have hD := (continuous_tdet (continuous_apply (A := fun _ : Fin m => E) a) (continuous_apply b) (continuous_apply d)).tendsto N
  have hP := (continuous_tpt (continuous_apply (A := fun _ : Fin m => E) a) (continuous_apply b) (continuous_apply d)).tendsto N
  exact (tendsto_const_nhds.div hD h).smul hP

end PlanePolytope

end MinimalityExtra
