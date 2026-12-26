module

public import MinimalityExtra
public import MinimalityExtra.SymmetricOpening
public import Minimality.ManyTies
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Passages that keep two or three points fixed

A copy `g V` of a solid (`g` is an isometry, a rotation or a reflection) is seen along `w` strictly inside the shadow of `V`, except for some contact points that are points
of the solid, too. If all contact points are on a segment (`isRupert_of_segment`) or in a triangle (`isRupert_of_triangle`) of the solid, then a small motion of
the copy opens all of them, after a small change of the view.

- `Under V w y`: the point `y` is strictly inside the shadow of `V` along `w`. This is an open condition on `w` and `y`.
- `under_of_combo`: a combination with positive coefficients of points of the solid that span the screen is strictly inside.
- `isRupert_of_motion`: it is enough that a motion `y ↦ y + (ω × y + τ)` moves the contact points to points strictly inside.
- `exists_motion_two`: the motion shortens the shadow of the segment. For this the segment must not be parallel to the screen.
- `exists_motion_three`: the motion shortens the shadow of one side `a b` of the triangle, and turns the third corner `m` about this side. In the shadow this moves `m` along the
  line where the screen meets the plane of the triangle. The line has to enter the triangle at `m`: one of the three corners has this property.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra.ContactPassage

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

local macro "vcoords" : tactic => `(tactic| (
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords))

/-! ## Points strictly inside the shadow -/

/-- The point `y` is strictly inside the shadow of the solid `V` along `w`: the line through `y` parallel to `w` meets the interior. -/
def Under (V : Finset ℝ³) (w y : ℝ³) : Prop := ∃ t : ℝ, y + t • w ∈ interior (convexHull ℝ (V : Set ℝ³))

variable {V : Finset ℝ³} {w y q : ℝ³}

theorem Under.shift {r : ℝ} (h : Under V w (y + r • w)) : Under V w y := by
  obtain ⟨t, ht⟩ := h
  exact ⟨r + t, by rwa [add_smul, ← add_assoc]⟩

theorem isOpen_under (V : Finset ℝ³) : IsOpen {p : ℝ³ × ℝ³ | Under V p.1 p.2} := by
  have : {p : ℝ³ × ℝ³ | Under V p.1 p.2} = ⋃ t : ℝ, (fun p : ℝ³ × ℝ³ => p.2 + t • p.1) ⁻¹' interior (convexHull ℝ (V : Set ℝ³)) := by
    ext p; simp [Under]
  rw [this]
  exact isOpen_iUnion fun t => isOpen_interior.preimage (by fun_prop)

theorem Under.eventually (h : Under V w y) {X : Type*} {l : Filter X} {f k : X → ℝ³} (hf : Tendsto f l (𝓝 w)) (hk : Tendsto k l (𝓝 y)) :
    ∀ᶠ x in l, Under V (f x) (k x) :=
  (hf.prodMk_nhds hk).eventually ((isOpen_under V).mem_nhds h)

theorem convex_under (V : Finset ℝ³) (w : ℝ³) : Convex ℝ {y | Under V w y} := by
  rintro x ⟨s, hs⟩ y ⟨t, ht⟩ a b ha hb hab
  refine ⟨a * s + b * t, ?_⟩
  have := (convex_convexHull ℝ (V : Set ℝ³)).interior hs ht ha hb hab
  convert this using 1
  module

/-- A point between a point of the solid and a point strictly inside the shadow is strictly inside. -/
theorem Under.combo (h : Under V w y) (hq : q ∈ convexHull ℝ (V : Set ℝ³)) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    Under V w ((1 - s) • q + s • y) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨s * t, ?_⟩
  have := (convex_convexHull ℝ (V : Set ℝ³)).combo_self_interior_mem_interior hq ht (sub_nonneg.2 h1) h0 (by ring)
  convert this using 1
  module

/-- A combination with positive coefficients of points of the solid is strictly inside the shadow, if the points span the screen: some interior
point `z` is an affine combination of them, up to a multiple of `w`. -/
theorem under_of_combo {ι : Type*} [Fintype ι] {k : ι → ℝ³} (hk : ∀ i, k i ∈ convexHull ℝ (V : Set ℝ³)) {c a : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hc1 : ∑ i, c i = 1) (ha1 : ∑ i, a i = 1) {z : ℝ³} (hz : z ∈ interior (convexHull ℝ (V : Set ℝ³))) {r s : ℝ}
    (hza : z + r • w = ∑ i, a i • k i) (hq : y + s • w = ∑ i, c i • k i) : Under V w y := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 0 < c i - δ * a i := eventually_all.2 fun i => by
    have : ContinuousAt (fun δ : ℝ => c i - δ * a i) 0 := by fun_prop
    exact (this.eventually (lt_mem_nhds (by simpa using hc i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
  have h3 : 0 < 1 - δ := by linarith [h2.2]
  have hu : ∑ i, ((1 - δ)⁻¹ * (c i - δ * a i)) • k i ∈ convexHull ℝ (V : Set ℝ³) := by
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => (mul_pos (inv_pos.2 h3) (h1 i)).le) ?_ fun i _ => hk i
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, hc1, ha1]
    field_simp
  refine ⟨s - δ * r, ?_⟩
  have := (convex_convexHull ℝ (V : Set ℝ³)).combo_self_interior_mem_interior hu hz h3.le h2.1 (by ring)
  convert this using 1
  have e : (1 - δ) • ∑ i, ((1 - δ)⁻¹ * (c i - δ * a i)) • k i = ∑ i, c i • k i - δ • ∑ i, a i • k i := by
    rw [smul_sum, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_inv_cancel_left₀ h3.ne']
    module
  rw [e, ← hza, ← hq]
  module

/-! ## From strict containment to a passage -/

/-- An isometry of space is an orthogonal matrix and a translation. -/
theorem exists_matrix {g : ℝ³ → ℝ³} (hg : Isometry g) :
    ∃ L ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ x, g x = L.toEuclideanLin x + g 0 := by
  let G := hg.affineIsometryOfStrictConvexSpace
  let e := G.linearIsometry.toLinearIsometryEquiv rfl
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨b.toBasis.toMatrix (b.map e).toBasis, b.toMatrix_orthonormalBasis_mem_unitary (b.map e), fun x => ?_⟩
  have h1 : (b.toBasis.toMatrix (b.map e).toBasis).toEuclideanLin x = e x := by
    ext i
    rw [← b.sum_repr x]
    simp [b, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Fin.sum_univ_three, mul_comm]
  have := G.map_vadd 0 x
  rw [h1]
  exact (by simpa using this : G x = G.linearIsometry x + G 0)

theorem isRupert_of_under {g : ℝ³ → ℝ³} (hg : Isometry g) (hw : w ≠ 0) (h : ∀ x ∈ V, Under V w (g x)) : IsRupert V := by
  obtain ⟨L, hL, hgL⟩ := exists_matrix hg
  obtain ⟨R, hR, r, hr, hRw⟩ := exists_rotation_to_ez_pos w hw
  obtain ⟨R₁, hR₁, hR₁L⟩ := SymOpen.exists_rotation_same_shadow hR hL
  rw [isRupert_iff_shadows]
  refine ⟨R₁, hR₁, proj_xy (R.toEuclideanLin (g 0)), R, hR, ?_⟩
  set P : ℝ³ →ₗ[ℝ] ℝ² := projL ∘ₗ R.toEuclideanLin with hP
  have hPa : ∀ q, P q = proj_xy (R.toEuclideanLin q) := fun q => rfl
  set S := outerShadow R (convexHull ℝ (V : Set ℝ³)) with hS
  have hSe : S = P '' convexHull ℝ (V : Set ℝ³) := rfl
  have hSc : Convex ℝ S := by rw [hSe]; exact (convex_convexHull ℝ _).linear_image P
  have hPw : P w = 0 := by
    rw [hPa, hRw]; ext i; fin_cases i <;> simp [proj_xy, ez]
  have hsurj : Function.Surjective P := by
    intro v
    refine ⟨(so3Isometry hR).symm !₂[v 0, v 1, 0], ?_⟩
    rw [hPa, ← so3Isometry_apply hR, LinearIsometryEquiv.apply_symm_apply]
    ext i; fin_cases i <;> simp [proj_xy]
  have hopen : IsOpenMap P := P.isOpenMap_of_finiteDimensional hsurj
  have key : ∀ y, Under V w y → P y ∈ interior S := by
    rintro y ⟨t, ht⟩
    have h1 : P y = P (y + t • w) := by rw [map_add, map_smul, hPw, smul_zero, add_zero]
    rw [h1, hSe]
    exact interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior) ⟨_, ht, rfl⟩
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (projL ∘ₗ R₁.toEuclideanLin).toAffineMap + AffineMap.const ℝ ℝ³ (proj_xy (R.toEuclideanLin (g 0)))
  have hf : ∀ q, f q = proj_xy (R.toEuclideanLin (g 0)) + proj_xy (R₁.toEuclideanLin q) := by
    intro q; rw [add_comm]; rfl
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ f ⁻¹' interior S := by
    refine convexHull_min ?_ (hSc.interior.affine_preimage f)
    intro q hq
    have := key _ (h q hq)
    rw [hgL, map_add, hPa, hPa, ← hR₁L, add_comm] at this
    rw [Set.mem_preimage, hf]
    exact this
  rintro _ ⟨q, hq, rfl⟩
  have := hsub hq
  rwa [Set.mem_preimage, hf] at this

/-- **A motion opens the contacts.** Each point of the copy `g V` is strictly inside the shadow of `V`, or it is a point of the solid and the motion `y ↦ y + (ω × y + τ)`
moves it to a point strictly inside. Then `V` is Rupert. -/
theorem isRupert_of_motion {g : ℝ³ → ℝ³} (hg : Isometry g) (hw : w ≠ 0) {ω τ : ℝ³}
    (h : ∀ x ∈ V, Under V w (g x) ∨ (g x ∈ convexHull ℝ (V : Set ℝ³) ∧ Under V w (g x + (cross ω (g x) + τ)))) : IsRupert V := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V, Under V w (g x + ε • (SymOpen.turn ω ε (g x) + τ)) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    have ht : Tendsto (fun ε : ℝ => SymOpen.turn ω ε (g x)) (𝓝[>] 0) (𝓝 (cross ω (g x))) := by
      have := (Continuous.turn ω continuous_id (continuous_const (y := g x))).tendsto (0 : ℝ)
      simp only [id, SymOpen.turn_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    rcases h x hx with h | ⟨h1, h2⟩
    · refine h.eventually tendsto_const_nhds ?_
      simpa using (tendsto_const_nhds (x := g x)).add (h0.smul (ht.add_const τ))
    · filter_upwards [h2.eventually tendsto_const_nhds (tendsto_const_nhds.add (ht.add_const τ)), Ioo_mem_nhdsGT one_pos] with ε h3 h4
      have := h3.combo h1 h4.1 h4.2.le
      convert this using 1
      module
  obtain ⟨ε, hε⟩ := key.exists
  obtain ⟨C, hC, hCz⟩ := SymOpen.exists_turn ω ε
  have hCi : Isometry C.toEuclideanLin := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x => ?_
    have h1 : C.toEuclideanLin x ⬝ᵥ C.toEuclideanLin x = x ⬝ᵥ x := by
      simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_iff' hC, Matrix.one_mulVec]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact h1
  refine isRupert_of_under (g := fun x => C.toEuclideanLin (g x) + ε • τ) ((isometry_add_right _).comp (hCi.comp hg)) hw fun x hx => ?_
  have := hε x hx
  rwa [smul_add, ← add_assoc, ← hCz] at this

/-- Points that a motion moves strictly inside form a convex set. -/
theorem convex_opened (V : Finset ℝ³) (w ω τ : ℝ³) : Convex ℝ {y | Under V w (y + (cross ω y + τ))} := by
  intro x hx y hy a b ha hb hab
  have := convex_under V w hx hy ha hb hab
  simp only [Set.mem_ofPred_eq] at this ⊢
  convert this using 1
  have e : cross ω (a • x + b • y) = a • cross ω x + b • cross ω y := by vcoords
  rw [e]
  nth_rewrite 1 [← one_smul ℝ τ, ← hab]
  module

/-! ## Two contacts -/

/-- A motion that moves both ends of a segment to its middle, up to multiples of `w`. -/
theorem exists_motion_two {p q : ℝ³} (hm : Under V w (midpoint ℝ p q)) (hpq : ⟪w, q - p⟫ ≠ 0) :
    ∃ ω τ, ∀ y ∈ segment ℝ p q, Under V w (y + (cross ω y + τ)) := by
  set c := ⟪w, q - p⟫⁻¹ with hc
  have hc' : c * ⟪w, q - p⟫ = 1 := inv_mul_cancel₀ hpq
  refine ⟨c • cross (q - p) w, (1 / 2 : ℝ) • (q - p) - cross (c • cross (q - p) w) p, fun y hy => ?_⟩
  refine (convex_opened V w _ _).segment_subset ?_ ?_ hy
  · change Under V w _
    convert hm using 1
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  · refine Under.shift (r := -(c * ⟪q - p, q - p⟫)) ?_
    convert hm using 1
    have e : cross (c • cross (q - p) w) q = cross (c • cross (q - p) w) p + c • (⟪q - p, q - p⟫ • w - ⟪w, q - p⟫ • (q - p)) := by vcoords
    rw [e, midpoint_eq_smul_add, invOf_eq_inv]
    linear_combination (norm := module) (-hc') • (q - p)

/-- **Two contacts.** The points of the copy `g V` are strictly inside the shadow of `V`, or on the segment `p q`. The segment belongs to the solid, and its middle is strictly inside
the shadow. Then `V` is Rupert. -/
theorem isRupert_of_segment {g : ℝ³ → ℝ³} (hg : Isometry g) {p q : ℝ³} (hp : p ∈ convexHull ℝ (V : Set ℝ³))
    (hq : q ∈ convexHull ℝ (V : Set ℝ³)) (hm : Under V w (midpoint ℝ p q)) (h : ∀ x ∈ V, g x ∈ segment ℝ p q ∨ Under V w (g x)) :
    IsRupert V := by
  let d : ℝ³ := if q = p then EuclideanSpace.single 0 1 else q - p
  have hd : d ≠ 0 := by
    by_cases hpq : q = p
    · simp [d, hpq]
    · simpa [d, hpq] using sub_ne_zero.2 hpq
  have hw : ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪w + e • d, d⟫ ≠ 0 := by
    have hdd : ⟪d, d⟫ ≠ 0 := inner_self_ne_zero.2 hd
    have := eventually_affine_ne (A := ⟪w, d⟫) (B := ⟪d, d⟫) fun _ => hdd
    filter_upwards [this] with e he
    rwa [inner_add_left, real_inner_smul_left]
  have ht : Tendsto (fun e : ℝ => w + e • d) (𝓝[>] 0) (𝓝 w) := by
    have : Tendsto (fun e : ℝ => w + e • d) (𝓝 0) (𝓝 (w + (0 : ℝ) • d)) := (by fun_prop : Continuous fun e : ℝ => w + e • d).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hV : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ V, g x ∈ segment ℝ p q ∨ Under V (w + e • d) (g x) :=
    (eventually_all_finset V).2 fun x hx => (h x hx).elim (fun h => .of_forall fun _ => .inl h)
      fun h => (h.eventually ht tendsto_const_nhds).mono fun _ => .inr
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := ((hw.and (hm.eventually ht tendsto_const_nhds)).and hV).exists
  have hne : w + e • d ≠ 0 := fun h => h1 (by rw [h, inner_zero_left])
  by_cases hpq : q = p
  · refine isRupert_of_under hg hne fun x hx => (h3 x hx).elim (fun h => ?_) id
    rw [hpq, segment_same, Set.mem_singleton_iff] at h
    rw [hpq, midpoint_self] at h2
    rwa [h]
  · obtain ⟨ω, τ, hm⟩ := exists_motion_two h2 (by simpa [d, hpq] using h1)
    exact isRupert_of_motion hg hne (ω := ω) (τ := τ) fun x hx => (h3 x hx).elim
      (fun h => .inr ⟨(convex_convexHull ℝ _).segment_subset hp hq h, hm _ h⟩) .inl

/-! ## Three contacts -/

theorem inner_cross_self (X N : ℝ³) : ⟪X, X⟫ * ⟪N, N⟫ = ⟪X, N⟫ ^ 2 + ⟪cross X N, cross X N⟫ := by coords

theorem cross_ne_zero {X N : ℝ³} (hX : X ≠ 0) (hN : N ≠ 0) (h : ⟪X, N⟫ = 0) : cross X N ≠ 0 := by
  intro h0
  have := inner_cross_self X N
  rw [h, h0, inner_zero_left] at this
  have h1 := mul_ne_zero (inner_self_ne_zero (𝕜 := ℝ).2 hX) (inner_self_ne_zero (𝕜 := ℝ).2 hN)
  exact h1 (by simpa using this)

theorem cramer (e f u z : ℝ³) : det3 e f u • z = det3 z f u • e + det3 e z u • f + det3 e f z • u := by vcoords

theorem exists_large {α β : ℝ} (h : 0 < α * β) (κ ν : ℝ) : ∃ μ, 0 < κ + μ * α ∧ 0 < ν + μ * β := by
  have hα : α ≠ 0 := fun h0 => by simp [h0] at h
  have hβ : β ≠ 0 := fun h0 => by simp [h0] at h
  refine ⟨(|κ| + 1) / α + (|ν| + 1) / β, ?_, ?_⟩
  · have e : ((|κ| + 1) / α + (|ν| + 1) / β) * α = |κ| + 1 + (|ν| + 1) * (α * β) / β ^ 2 := by field_simp
    have : 0 ≤ (|ν| + 1) * (α * β) / β ^ 2 := by positivity
    rw [e]; linarith [neg_abs_le κ]
  · have e : ((|κ| + 1) / α + (|ν| + 1) / β) * β = |ν| + 1 + (|κ| + 1) * (α * β) / α ^ 2 := by field_simp; ring
    have : 0 ≤ (|κ| + 1) * (α * β) / α ^ 2 := by positivity
    rw [e]; linarith [neg_abs_le ν]

/-- A motion that moves the three corners `a`, `b`, `m` of a triangle strictly inside. The view is `w = α (a - m) + β (b - m) + σ n`, where `n` is normal to the triangle. As `α` and
`β` have the same sign, the plane part of `w` points from `m` into the triangle, or away from it. -/
theorem exists_motion_of_side {a b m : ℝ³} (ha : a ∈ convexHull ℝ (V : Set ℝ³)) (hb : b ∈ convexHull ℝ (V : Set ℝ³))
    (hm : m ∈ convexHull ℝ (V : Set ℝ³)) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {α β σ : ℝ} (hαβ : 0 < α * β) (hσ : σ ≠ 0)
    (hn : cross (a - b) (m - b) ≠ 0) (hw : w = α • (a - m) + β • (b - m) + σ • cross (a - b) (m - b)) (hab : ⟪w, a - b⟫ ≠ 0) :
    ∃ ω τ, Under V w (a + (cross ω a + τ)) ∧ Under V w (b + (cross ω b + τ)) ∧ Under V w (m + (cross ω m + τ)) := by
  obtain ⟨z, hz⟩ := hV
  have hD : det3 (a - b) (m - b) w ≠ 0 := by
    have : det3 (a - b) (m - b) w = σ * ⟪cross (a - b) (m - b), cross (a - b) (m - b)⟫ := by rw [hw]; coords
    rw [this]; exact mul_ne_zero hσ (inner_self_ne_zero.2 hn)
  obtain ⟨z1, z2, z3, hz'⟩ : ∃ z1 z2 z3 : ℝ, z - b = z1 • (a - b) + z2 • (m - b) + z3 • w := by
    refine ⟨(det3 (a - b) (m - b) w)⁻¹ * det3 (z - b) (m - b) w, (det3 (a - b) (m - b) w)⁻¹ * det3 (a - b) (z - b) w,
      (det3 (a - b) (m - b) w)⁻¹ * det3 (a - b) (m - b) (z - b), ?_⟩
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← cramer, inv_smul_smul₀ hD]
  have combo : ∀ (y : ℝ³) (c1 c2 c3 s : ℝ), 0 < c1 → 0 < c2 → 0 < c3 → c1 + c2 + c3 = 1 → y + s • w = c1 • a + c2 • b + c3 • m → Under V w y := by
    intro y c1 c2 c3 s h1 h2 h3 h4 h5
    refine under_of_combo (k := ![a, b, m]) (c := ![c1, c2, c3]) (a := ![z1, 1 - z1 - z2, z2]) (r := -z3) (s := s) ?_ ?_ ?_ ?_ hz ?_ ?_
    · intro i; fin_cases i; exacts [ha, hb, hm]
    · intro i; fin_cases i; exacts [h1, h2, h3]
    · simpa [Fin.sum_univ_three] using h4
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (norm := module) hz'
    · simpa [Fin.sum_univ_three] using h5
  set c := 3 * ⟪w, a - b⟫⁻¹ with hc
  have hc' : c * ⟪w, a - b⟫ = 3 := by rw [hc, mul_assoc, inv_mul_cancel₀ hab, mul_one]
  set κ := 1 - c * ⟪w, m - b⟫ with hκ
  obtain ⟨μ, h1, h2⟩ := exists_large hαβ κ (-κ - 1)
  obtain ⟨ε, h0, h3, h4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * 3 < 1 ∧ ε * ((κ + μ * α) + (-κ - 1 + μ * β)) < 1 := by
    have hs : 0 < (κ + μ * α) + (-κ - 1 + μ * β) := add_pos h1 h2
    refine ⟨((κ + μ * α) + (-κ - 1 + μ * β) + 3)⁻¹, by positivity, ?_, ?_⟩ <;> rw [inv_mul_lt_iff₀ (by linarith)] <;> linarith
  set ω := ε • (c • cross (a - b) w + (-(σ * μ)) • (a - b)) with hω
  have ea : cross ω a = cross ω b + (ε * c) • (⟪a - b, a - b⟫ • w - ⟪w, a - b⟫ • (a - b)) := by rw [hω]; vcoords
  have em : cross ω m = cross ω b + (ε * c) • (⟪a - b, m - b⟫ • w - ⟪w, m - b⟫ • (a - b)) - (ε * μ) • (σ • cross (a - b) (m - b)) := by
    rw [hω]; vcoords
  refine ⟨ω, ε • ((a - b) + (m - b)) - cross ω b, ?_, ?_, ?_⟩
  · refine combo _ (1 - 2 * ε) ε ε (-(ε * c * ⟪a - b, a - b⟫)) (by linarith) h0 h0 (by ring) ?_
    rw [ea]
    linear_combination (norm := module) (-ε * hc') • (a - b)
  · refine combo _ ε (1 - 2 * ε) ε 0 h0 (by linarith) h0 (by ring) ?_
    module
  · refine combo _ (ε * (κ + μ * α)) (ε * (-κ - 1 + μ * β)) (1 - ε * ((κ + μ * α) + (-κ - 1 + μ * β))) (-(ε * c * ⟪a - b, m - b⟫) + ε * μ)
      (mul_pos h0 h1) (mul_pos h0 h2) (by linarith) (by ring) ?_
    rw [em]
    linear_combination (norm := module) (ε * μ) • hw + (ε * hκ) • (a - b)

/-- Next to each view there is a view with a motion that moves the three corners of a triangle strictly inside. -/
theorem exists_motion_three {p₀ p₁ p₂ : ℝ³} (h₀ : p₀ ∈ convexHull ℝ (V : Set ℝ³)) (h₁ : p₁ ∈ convexHull ℝ (V : Set ℝ³))
    (h₂ : p₂ ∈ convexHull ℝ (V : Set ℝ³)) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hn : cross (p₁ - p₀) (p₂ - p₀) ≠ 0)
    {O : Set ℝ³} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ w ∈ O, w ≠ 0 ∧ ∃ ω τ, Under V w (p₀ + (cross ω p₀ + τ)) ∧ Under V w (p₁ + (cross ω p₁ + τ)) ∧ Under V w (p₂ + (cross ω p₂ + τ)) := by
  set E := p₁ - p₀ with hE
  set F := p₂ - p₀ with hF
  set N := cross E F with hN
  have hE0 : E ≠ 0 := fun h => hn (by rw [hN, h]; vcoords)
  have hF0 : F ≠ 0 := fun h => hn (by rw [hN, h]; vcoords)
  have hG0 : F - E ≠ 0 := fun h => hn (by rw [hN, sub_eq_zero.1 h]; vcoords)
  have oE : ⟪E, N⟫ = 0 := by rw [hN]; coords
  have oF : ⟪F, N⟫ = 0 := by rw [hN]; coords
  have oG : ⟪F - E, N⟫ = 0 := by rw [inner_sub_left, oE, oF, sub_zero]
  obtain ⟨w, hwO, hw⟩ := exists_avoid_kernels (ι := Fin 7)
    (fun i => innerₗ ℝ³ (![N, E, F, F - E, cross F N, cross E N, cross (F - E) N] i)) (fun i h => by
      have h1 : (![N, E, F, F - E, cross F N, cross E N, cross (F - E) N] i) ≠ 0 := by
        fin_cases i
        exacts [hn, hE0, hF0, hG0, cross_ne_zero hF0 hn oF, cross_ne_zero hE0 hn oE, cross_ne_zero hG0 hn oG]
      exact h1 (by simpa using LinearMap.congr_fun h (![N, E, F, F - E, cross F N, cross E N, cross (F - E) N] i))) hO hne
  have w0 : ⟪N, w⟫ ≠ 0 := hw 0
  have w1 : ⟪E, w⟫ ≠ 0 := hw 1
  have w2 : ⟪F, w⟫ ≠ 0 := hw 2
  have w3 : ⟪F - E, w⟫ ≠ 0 := hw 3
  have w4 : ⟪cross F N, w⟫ ≠ 0 := hw 4
  have w5 : ⟪cross E N, w⟫ ≠ 0 := hw 5
  have w6 : ⟪cross (F - E) N, w⟫ ≠ 0 := hw 6
  refine ⟨w, hwO, fun h => w0 (by rw [h, inner_zero_right]), ?_⟩
  have hNN : ⟪N, N⟫ ≠ 0 := inner_self_ne_zero.2 hn
  have hdec : ⟪N, N⟫ • w = ⟪cross F N, w⟫ • E - ⟪cross E N, w⟫ • F + ⟪N, w⟫ • N := by
    have h1 := cramer E F N w
    have e1 : det3 E F N = ⟪N, N⟫ := by rw [hN]; coords
    have e2 : det3 w F N = ⟪cross F N, w⟫ := by coords
    have e3 : det3 E w N = -⟪cross E N, w⟫ := by coords
    have e4 : det3 E F w = ⟪N, w⟫ := by rw [hN]; coords
    rw [e1, e2, e3, e4] at h1
    rw [h1]
    module
  set γ₁ := ⟪N, N⟫⁻¹ * ⟪cross F N, w⟫ with hγ₁
  set γ₂ := -(⟪N, N⟫⁻¹ * ⟪cross E N, w⟫) with hγ₂
  set σ := ⟪N, N⟫⁻¹ * ⟪N, w⟫ with hσ
  have hw' : w = γ₁ • E + γ₂ • F + σ • N := by
    rw [← inv_smul_smul₀ hNN w, hdec]; module
  have g1 : γ₁ ≠ 0 := mul_ne_zero (inv_ne_zero hNN) w4
  have g2 : γ₂ ≠ 0 := neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hNN) w5)
  have g0 : γ₁ + γ₂ ≠ 0 := by
    have e : γ₁ + γ₂ = ⟪N, N⟫⁻¹ * ⟪cross (F - E) N, w⟫ := by
      have : ⟪cross (F - E) N, w⟫ = ⟪cross F N, w⟫ - ⟪cross E N, w⟫ := by coords
      rw [this, hγ₁, hγ₂]; ring
    rw [e]; exact mul_ne_zero (inv_ne_zero hNN) w6
  have gσ : σ ≠ 0 := mul_ne_zero (inv_ne_zero hNN) w0
  have n1 : cross (p₁ - p₂) (p₀ - p₂) = -N := by rw [hN, hE, hF]; vcoords
  have n2 : cross (p₁ - p₀) (p₂ - p₀) = N := rfl
  have n3 : cross (p₂ - p₀) (p₁ - p₀) = -N := by rw [hN, hE, hF]; vcoords
  have cases : 0 < γ₁ * γ₂ ∨ 0 < γ₁ * -(γ₁ + γ₂) ∨ 0 < γ₂ * -(γ₁ + γ₂) := by
    rcases lt_or_gt_of_ne g1 with a | a <;> rcases lt_or_gt_of_ne g2 with b | b <;> rcases lt_or_gt_of_ne g0 with c | c
    · exact .inl (mul_pos_of_neg_of_neg a b)
    · linarith
    · exact .inr (.inr (mul_pos b (by linarith)))
    · exact .inr (.inl (mul_pos_of_neg_of_neg a (by linarith)))
    · exact .inr (.inl (mul_pos a (by linarith)))
    · exact .inr (.inr (mul_pos_of_neg_of_neg b (by linarith)))
    · linarith
    · exact .inl (mul_pos a b)
  rcases cases with h | h | h
  · obtain ⟨ω, τ, a, b, m⟩ := exists_motion_of_side (w := w) h₁ h₂ h₀ hV h (neg_ne_zero.2 gσ) (by rw [n1]; exact neg_ne_zero.2 hn)
      (by rw [n1, neg_smul_neg]; exact hw') (by
        rw [real_inner_comm, show p₁ - p₂ = -(F - E) by rw [hE, hF]; abel, inner_neg_left]; exact neg_ne_zero.2 w3)
    exact ⟨ω, τ, m, a, b⟩
  · obtain ⟨ω, τ, a, b, m⟩ := exists_motion_of_side (w := w) h₁ h₀ h₂ hV h gσ (by rw [n2]; exact hn)
      (by rw [n2]; linear_combination (norm := module) hw' + γ₁ • hE + γ₂ • hF) (by rw [real_inner_comm]; exact w1)
    exact ⟨ω, τ, b, a, m⟩
  · obtain ⟨ω, τ, a, b, m⟩ := exists_motion_of_side (w := w) h₂ h₀ h₁ hV h (neg_ne_zero.2 gσ) (by rw [n3]; exact neg_ne_zero.2 hn)
      (by rw [n3, neg_smul_neg]; linear_combination (norm := module) hw' + γ₁ • hE + γ₂ • hF) (by rw [real_inner_comm]; exact w2)
    exact ⟨ω, τ, b, m, a⟩

/-- **Three contacts.** The points of the copy `g V` are strictly inside the shadow of `V`, or in the triangle `p₀ p₁ p₂`. The triangle belongs to the solid and has three different
corners that are not on a line. Then `V` is Rupert. -/
theorem isRupert_of_triangle {g : ℝ³ → ℝ³} (hg : Isometry g) {p₀ p₁ p₂ : ℝ³} (h₀ : p₀ ∈ convexHull ℝ (V : Set ℝ³))
    (h₁ : p₁ ∈ convexHull ℝ (V : Set ℝ³)) (h₂ : p₂ ∈ convexHull ℝ (V : Set ℝ³)) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hn : cross (p₁ - p₀) (p₂ - p₀) ≠ 0) (h : ∀ x ∈ V, g x ∈ convexHull ℝ {p₀, p₁, p₂} ∨ Under V w (g x)) : IsRupert V := by
  have hev : ∀ᶠ u in 𝓝 w, ∀ x ∈ V, g x ∈ convexHull ℝ {p₀, p₁, p₂} ∨ Under V u (g x) :=
    (eventually_all_finset V).2 fun x hx => (h x hx).elim (fun h => .of_forall fun _ => .inl h)
      fun h => (h.eventually tendsto_id tendsto_const_nhds).mono fun _ => .inr
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 hev
  obtain ⟨u, huO, hu, ω, τ, m0, m1, m2⟩ := exists_motion_three h₀ h₁ h₂ hV hn hOo ⟨w, hwO⟩
  refine isRupert_of_motion hg hu (ω := ω) (τ := τ) fun x hx => (hO u huO x hx).elim (fun h => .inr ⟨?_, ?_⟩) .inl
  · refine convexHull_min ?_ (convex_convexHull ℝ _) h
    rintro _ (rfl | rfl | rfl)
    exacts [h₀, h₁, h₂]
  · refine convexHull_min ?_ (convex_opened V u ω τ) h
    rintro _ (rfl | rfl | rfl)
    exacts [m0, m1, m2]

/-- Three points that are not on a line span a parallelogram with a nonzero area. -/
theorem cross_ne_zero_of_not_collinear {p₀ p₁ p₂ : ℝ³} (h : ¬ Collinear ℝ {p₀, p₁, p₂}) : cross (p₁ - p₀) (p₂ - p₀) ≠ 0 := by
  intro h0
  by_cases hE : p₁ - p₀ = 0
  · rw [sub_eq_zero.1 hE, Set.insert_eq_of_mem (Set.mem_insert _ _)] at h
    exact h (collinear_pair ℝ _ _)
  · have h1 : ⟪p₁ - p₀, p₁ - p₀⟫ • (p₂ - p₀) = ⟪p₁ - p₀, p₂ - p₀⟫ • (p₁ - p₀) + cross (cross (p₁ - p₀) (p₂ - p₀)) (p₁ - p₀) := by vcoords
    have h2 : cross 0 (p₁ - p₀) = 0 := by vcoords
    rw [h0, h2, add_zero] at h1
    refine h ((collinear_iff_of_mem (Set.mem_insert p₀ _)).2 ⟨p₁ - p₀, ?_⟩)
    intro y hy
    rcases hy with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · refine ⟨⟪p₁ - p₀, p₁ - p₀⟫⁻¹ * ⟪p₁ - p₀, p₂ - p₀⟫, ?_⟩
      rw [Set.mem_singleton_iff.1 h, mul_smul, ← h1, inv_smul_smul₀ (inner_self_ne_zero.2 hE), vadd_eq_add, sub_add_cancel]

end MinimalityExtra.ContactPassage

end
