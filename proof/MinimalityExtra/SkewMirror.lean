module

public import MinimalityExtra
public import MinimalityExtra.AffineFamily
public import MinimalityExtra.SectionShadow
public import MinimalityExtra.ContactScreen

/-!
# Solids with a skew mirror

An affine map `y ↦ y - (⟪n, y⟫ - c) • d` with `⟪n, d⟫ = 2` fixes the plane `⟪n, y⟫ = c`, and reverses the direction `d`. It is a true reflection only if `n` and `d` are
parallel. Here it takes the vertices of a solid into themselves, and `n` and `d` are not parallel.

- `isRupert_of_two_vectors`: an affine map of the solid into itself that makes the segments in the plane of two vectors longer, with the condition on the plane as a determinant.
- `isRupert_of_narrow`: any affine symmetry of the solid with an axis `h`, and a slab in another direction that is short along `h`.
- `isRupert_of_longer_chord`: a chord from a highest to a lowest point that has a longer mirror image.
- `isRupert_of_axis`: the only highest and the only lowest vertex are on a line parallel to `h`.
- `solidWithASkewMirrorIsRupert`: together.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SkewMirror

open ContactPassage ContactMirror

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

/-- Expand inner products of sums. -/
local macro "bilin" : tactic => `(tactic|
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right])

variable {V : Finset ℝ³}

/-! ## Preliminaries -/

/-- A solid has a vertex beyond each interior point, in each direction. -/
theorem exists_beyond {z f : ℝ³} (hz : z ∈ interior (convexHull ℝ (V : Set ℝ³))) (hf : f ≠ 0) : ∃ y ∈ V, ⟪f, z⟫ < ⟪f, y⟫ := by
  obtain ⟨ε, h1, h2⟩ := (((tendsto_view z f).eventually (isOpen_interior.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have h2 : 0 < ε := h2
  by_contra hc
  push Not at hc
  have hs : convexHull ℝ (V : Set ℝ³) ⊆ {y | ⟪f, y⟫ ≤ ⟪f, z⟫} :=
    convexHull_min (fun y hy => hc y hy) (convex_halfSpace_le (innerₛₗ ℝ f).isLinear _)
  have h3 : ⟪f, z + ε • f⟫ ≤ ⟪f, z⟫ := hs (interior_subset h1)
  rw [inner_add_right, real_inner_smul_right] at h3
  linarith [mul_pos h2 (real_inner_self_pos.2 hf)]

/-- An affine map of the solid into itself is a passage if the change of the squared lengths is positive on the plane of two vectors. -/
theorem isRupert_of_two_vectors (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (T : ℝ³ →ᵃ[ℝ] ℝ³) (hT : ∀ y ∈ V, T y ∈ convexHull ℝ (V : Set ℝ³))
    (v₁ v₂ : ℝ³) (h1 : 0 < ⟪T.linear v₁, T.linear v₁⟫ - ⟪v₁, v₁⟫)
    (h2 : (⟪T.linear v₁, T.linear v₂⟫ - ⟪v₁, v₂⟫) ^ 2 < (⟪T.linear v₁, T.linear v₁⟫ - ⟪v₁, v₁⟫) * (⟪T.linear v₂, T.linear v₂⟫ - ⟪v₂, v₂⟫)) :
    IsRupert V := by
  have key : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → ⟪x • v₁ + y • v₂, x • v₁ + y • v₂⟫ < ⟪T.linear (x • v₁ + y • v₂), T.linear (x • v₁ + y • v₂)⟫ := by
    intro x y hxy
    rw [map_add, map_smul, map_smul]
    generalize T.linear v₁ = w₁ at *
    generalize T.linear v₂ = w₂ at *
    bilin
    rw [real_inner_comm v₁ v₂, real_inner_comm w₁ w₂]
    generalize ⟪v₁, v₁⟫ = a₁ at *
    generalize ⟪v₁, v₂⟫ = a₂ at *
    generalize ⟪v₂, v₂⟫ = a₃ at *
    generalize ⟪w₁, w₁⟫ = b₁ at *
    generalize ⟪w₁, w₂⟫ = b₂ at *
    generalize ⟪w₂, w₂⟫ = b₃ at *
    have h3 : 0 < (b₁ - a₁) * ((b₁ - a₁) * x ^ 2 + 2 * (b₂ - a₂) * (x * y) + (b₃ - a₃) * y ^ 2) := by
      rw [show (b₁ - a₁) * ((b₁ - a₁) * x ^ 2 + 2 * (b₂ - a₂) * (x * y) + (b₃ - a₃) * y ^ 2) =
        ((b₁ - a₁) * x + (b₂ - a₂) * y) ^ 2 + ((b₁ - a₁) * (b₃ - a₃) - (b₂ - a₂) ^ 2) * y ^ 2 by ring]
      by_cases hy : y = 0
      · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
        rw [hy]
        have := mul_pos h1 h1
        have := mul_pos this (pow_pos (abs_pos.2 hx) 2)
        rw [sq_abs] at this
        linarith
      · have := mul_pos (sub_pos.2 h2) (pow_pos (abs_pos.2 hy) 2)
        rw [sq_abs] at this
        linarith [sq_nonneg ((b₁ - a₁) * x + (b₂ - a₂) * y)]
    linarith [pos_of_mul_pos_right h3 h1.le]
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    by_contra hc
    have := key x y (by by_contra h; push Not at h; exact hc h)
    rw [hxy, map_zero] at this
    exact lt_irrefl _ this
  refine affineSelfMapIsRupert V T (Submodule.span ℝ (Set.range ![v₁, v₂])) hV hT (by rw [finrank_span_eq_card hli]; simp) fun v hv hv0 => ?_
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hv
  obtain ⟨x, y, rfl⟩ := hv
  have := key x y (by by_contra h; push Not at h; exact hv0 (by simp [h.1, h.2]))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

/-- The map that presses the space to a line. -/
noncomputable def press (a v q : ℝ³) : ℝ³ →ᵃ[ℝ] ℝ³ := ((innerₛₗ ℝ a).smulRight v).toAffineMap + AffineMap.const ℝ ℝ³ q

theorem press_apply (a v q y : ℝ³) : press a v q y = ⟪a, y⟫ • v + q := rfl

theorem press_linear (a v q y : ℝ³) : (press a v q).linear y = ⟪a, y⟫ • v := by
  simp [press]

/-- A mixture of a map of the solid into itself and a map to a segment in the solid. -/
theorem mix_mem {R : ℝ³ →ᵃ[ℝ] ℝ³} (hR : ∀ y ∈ V, R y ∈ convexHull ℝ (V : Set ℝ³)) {p q a : ℝ³} (hp : p ∈ convexHull ℝ (V : Set ℝ³))
    (hq : q ∈ convexHull ℝ (V : Set ℝ³)) {l r δ : ℝ} (hr : 0 < r) (hl : ∀ y ∈ V, l ≤ ⟪a, y⟫ ∧ ⟪a, y⟫ ≤ l + r) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {y : ℝ³} (hy : y ∈ V) :
    ((1 - δ) • R + δ • press a (r⁻¹ • (p - q)) (q - (l * r⁻¹) • (p - q))) y ∈ convexHull ℝ (V : Set ℝ³) := by
  obtain ⟨l1, l2⟩ := hl y hy
  have h2 : 0 ≤ (⟪a, y⟫ - l) * r⁻¹ := mul_nonneg (by linarith) (inv_pos.2 hr).le
  have h3 : (⟪a, y⟫ - l) * r⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hr]; linarith
  have h4 := convex_convexHull ℝ (V : Set ℝ³) hq hp (sub_nonneg.2 h3) h2 (by ring)
  have h5 := convex_convexHull ℝ (V : Set ℝ³) (hR y hy) h4 (sub_nonneg.2 h1) h0 (by ring)
  convert h5 using 1
  change (1 - δ) • R y + δ • press a (r⁻¹ • (p - q)) (q - (l * r⁻¹) • (p - q)) y = _
  rw [press_apply]
  module

theorem mix_linear (R : ℝ³ →ᵃ[ℝ] ℝ³) (a v q y : ℝ³) (δ : ℝ) :
    ((1 - δ) • R + δ • press a v q).linear y = (1 - δ) • R.linear y + (δ * ⟪a, y⟫) • v := by
  rw [AffineMap.add_linear, AffineMap.smul_linear, AffineMap.smul_linear, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, press_linear, smul_smul]

/-! ## A slab that is short in the direction of the axis -/

/-- `R` maps the solid into itself, and `h` is an axis of `R`: It is fixed, and `R` takes the perpendicular vector `w` to a longer perpendicular vector. The solid is in the slab
`l ≤ ⟪a, y⟫ ≤ l + r`, where `⟪a, h⟫ = ⟪h, h⟫`, and it has a chord with a larger component along `h`. -/
theorem isRupert_of_narrow (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {R : ℝ³ →ᵃ[ℝ] ℝ³} (hR : ∀ y ∈ V, R y ∈ convexHull ℝ (V : Set ℝ³)) {h w a p q : ℝ³}
    (hh : R.linear h = h) (h0 : h ≠ 0) (hw : ⟪h, w⟫ = 0) (hw' : ⟪h, R.linear w⟫ = 0) (hlong : ⟪w, w⟫ < ⟪R.linear w, R.linear w⟫)
    (hp : p ∈ convexHull ℝ (V : Set ℝ³)) (hq : q ∈ convexHull ℝ (V : Set ℝ³)) (ha : ⟪a, h⟫ = ⟪h, h⟫) {l r : ℝ} (hr : 0 < r) (hl : ∀ y ∈ V, l ≤ ⟪a, y⟫ ∧ ⟪a, y⟫ ≤ l + r)
    (hlt : r < ⟪h, p - q⟫) : IsRupert V := by
  obtain ⟨v, hv⟩ : ∃ v, v = r⁻¹ • (p - q) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, ⟪h, v⟫ = 1 + κ := ⟨⟪h, v⟫ - 1, by ring⟩
  have hκ0 : 0 < κ := by
    have : 1 < ⟪h, v⟫ := by rw [hv, real_inner_smul_right, inv_mul_eq_div, one_lt_div hr]; exact hlt
    linarith
  have hN : 0 < ⟪h, h⟫ := real_inner_self_pos.2 h0
  let A : ℝ → ℝ := fun δ => ⟪(1 - δ) • R.linear w + (δ * ⟪a, w⟫) • v, (1 - δ) • R.linear w + (δ * ⟪a, w⟫) • v⟫ - ⟪w, w⟫
  let b : ℝ → ℝ := fun δ => (1 - δ) * ⟪a, w⟫ * (1 + κ) + ⟪h, h⟫ * (1 - δ) * ⟪v, R.linear w⟫ + δ * ⟪h, h⟫ * ⟪a, w⟫ * ⟪v, v⟫
  have hA : Continuous A := by fun_prop
  have hb : Continuous b := by fun_prop
  have hA0 : A 0 = ⟪R.linear w, R.linear w⟫ - ⟪w, w⟫ := by simp [A]
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ :=
    (hA.tendsto 0 |>.eventually (lt_mem_nhds (by rw [hA0]; linarith))).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ * (2 * κ * ⟪h, h⟫) - δ * b δ ^ 2 := by
    have : Continuous fun δ => A δ * (2 * κ * ⟪h, h⟫) - δ * b δ ^ 2 := by fun_prop
    refine (this.tendsto 0 |>.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    rw [hA0, zero_mul, sub_zero]
    exact mul_pos (by linarith) (by positivity)
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (Ioo_mem_nhdsGT one_pos)).exists
  have hT := mix_linear R a v (q - (l * r⁻¹) • (p - q))
  have Tw : ((1 - δ) • R + δ • press a v (q - (l * r⁻¹) • (p - q))).linear w = (1 - δ) • R.linear w + (δ * ⟪a, w⟫) • v := hT w δ
  have Th : ((1 - δ) • R + δ • press a v (q - (l * r⁻¹) • (p - q))).linear h = (1 - δ) • h + (δ * ⟪h, h⟫) • v := by rw [hT, hh, ha]
  have hc : 2 * δ * κ * ⟪h, h⟫ ≤ ⟪(1 - δ) • h + (δ * ⟪h, h⟫) • v, (1 - δ) • h + (δ * ⟪h, h⟫) • v⟫ - ⟪h, h⟫ := by
    have c1 := real_inner_mul_inner_self_le h ((1 - δ) • h + (δ * ⟪h, h⟫) • v)
    have c2 : ⟪h, (1 - δ) • h + (δ * ⟪h, h⟫) • v⟫ = ⟪h, h⟫ * (1 + δ * κ) := by bilin; rw [hκ]; ring
    rw [c2] at c1
    have c3 : ⟪h, h⟫ * (1 + δ * κ) ^ 2 ≤ ⟪(1 - δ) • h + (δ * ⟪h, h⟫) • v, (1 - δ) • h + (δ * ⟪h, h⟫) • v⟫ :=
      le_of_mul_le_mul_left (by linarith) hN
    linarith [mul_nonneg hN.le (sq_nonneg (δ * κ))]
  refine isRupert_of_two_vectors hV _ (fun y hy => mix_mem hR hp hq hr hl h3.1.le h3.2.le hy) w h ?_ ?_
  · rw [← hv, Tw]; exact h1
  · rw [← hv, Tw, Th]
    have hB : ⟪(1 - δ) • R.linear w + (δ * ⟪a, w⟫) • v, (1 - δ) • h + (δ * ⟪h, h⟫) • v⟫ - ⟪w, h⟫ = δ * b δ := by
      bilin
      rw [real_inner_comm h (R.linear w), hw', real_inner_comm h w, hw, real_inner_comm h v, hκ, real_inner_comm v (R.linear w)]
      simp only [b]; ring
    rw [hB]
    calc (δ * b δ) ^ 2 = δ * (δ * b δ ^ 2) := by ring
      _ < δ * (A δ * (2 * κ * ⟪h, h⟫)) := mul_lt_mul_of_pos_left (by linarith) h3.1
      _ = A δ * (2 * δ * κ * ⟪h, h⟫) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc h1.le

/-! ## The mirror -/

section Mirror

variable {n d h : ℝ³} {c : ℝ}

/-- The skew mirror as an affine map. -/
noncomputable def mirror (n d : ℝ³) (c : ℝ) : ℝ³ →ᵃ[ℝ] ℝ³ := AffineMap.id ℝ ℝ³ - press n d (-c • d)

theorem mirror_apply (n d : ℝ³) (c : ℝ) (y : ℝ³) : mirror n d c y = y - (⟪n, y⟫ - c) • d := by
  change y - press n d (-c • d) y = _
  rw [press_apply]; module

theorem mirror_linear (n d : ℝ³) (c : ℝ) (y : ℝ³) : (mirror n d c).linear y = y - ⟪n, y⟫ • d := by
  rw [mirror, AffineMap.sub_linear, LinearMap.sub_apply, press_linear]; simp

theorem mirror_mirror (hnd : ⟪n, d⟫ = 2) (y : ℝ³) : mirror n d c (mirror n d c y) = y := by
  rw [mirror_apply, mirror_apply, inner_sub_right, real_inner_smul_right, hnd]; module

theorem mirror_height (hd : ⟪d, h⟫ = 0) (y : ℝ³) : ⟪h, mirror n d c y⟫ = ⟪h, y⟫ := by
  rw [mirror_apply, inner_sub_right, real_inner_smul_right, real_inner_comm d h, hd]; ring

theorem mirror_sub (y y' : ℝ³) : mirror n d c y - mirror n d c y' = (y - y') - ⟪n, y - y'⟫ • d := by
  rw [mirror_apply, mirror_apply, inner_sub_right]; module

/-- The mirror is skew. -/
theorem skew (hnd : ⟪n, d⟫ = 2) (hs : ¬ ∃ r : ℝ, n = r • d) : 0 < ⟪n, n⟫ * ⟪d, d⟫ - 4 := by
  have hd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 fun h => by rw [h, inner_zero_right] at hnd; norm_num at hnd
  have h1 : 0 < ⟪⟪d, d⟫ • n - (2 : ℝ) • d, ⟪d, d⟫ • n - (2 : ℝ) • d⟫ := real_inner_self_pos.2 fun h =>
    hs ⟨⟪d, d⟫⁻¹ * 2, by rw [mul_smul, ← sub_eq_zero.1 h, inv_smul_smul₀ hd.ne']⟩
  have h2 : ⟪⟪d, d⟫ • n - (2 : ℝ) • d, ⟪d, d⟫ • n - (2 : ℝ) • d⟫ = ⟪d, d⟫ * (⟪n, n⟫ * ⟪d, d⟫ - 4) := by
    bilin; rw [real_inner_comm n d, hnd]; ring
  rw [h2] at h1
  exact pos_of_mul_pos_right h1 hd.le

theorem coords_mirror (hnd : ⟪n, d⟫ = 2) (hE : 0 < ⟪n, n⟫ * ⟪d, d⟫ - 4) (h0 : h ≠ 0) (hn : ⟪n, h⟫ = 0) (hd : ⟪d, h⟫ = 0) {s : ℝ³} (hs : ⟪h, s⟫ = 0) :
    ∃ x y : ℝ, s = x • n + y • d := by
  have hN : 0 < ⟪h, h⟫ := real_inner_self_pos.2 h0
  have hdet : det3 n d h ≠ 0 := fun h1 => by
    have h2 : det3 n d h ^ 2 = ⟪n, n⟫ * ⟪d, d⟫ * ⟪h, h⟫ + 2 * ⟪n, d⟫ * ⟪d, h⟫ * ⟪n, h⟫ - ⟪n, n⟫ * ⟪d, h⟫ ^ 2 - ⟪d, d⟫ * ⟪n, h⟫ ^ 2 - ⟪h, h⟫ * ⟪n, d⟫ ^ 2 := by coords
    rw [h1, hn, hd, hnd] at h2
    linarith [mul_pos hE hN]
  obtain ⟨x, y, z, e⟩ := exists_coord hdet s
  have h3 : z * ⟪h, h⟫ = 0 := by
    rw [e] at hs
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm n h, real_inner_comm d h, hn, hd] at hs
    linarith
  have h4 : z = 0 := (mul_eq_zero.1 h3).resolve_right hN.ne'
  exact ⟨x, y, by rw [e, h4, zero_smul, add_zero]⟩

/-! ## A chord that becomes longer -/

/-- The numbers for the plane in `isRupert_of_longer_chord`. The horizontal vectors are written in the basis `n`, `d`, and `a` is the solution of a linear equation. -/
theorem plane_numbers {N D x y a : ℝ} (hE : 0 < N * D - 4) (ha : 4 * (N * D - 4) * a = x * (N * D - 4) - (2 * y + x * N) * D) (hnd : ⟪n, d⟫ = 2) (hN : ⟪n, n⟫ = N)
    (hD : ⟪d, d⟫ = D) {s t t' w w' : ℝ³} (hs : s = x • n + y • d) (ht : t = a • (N • d - (2 : ℝ) • n) + (y / 2) • d)
    (ht' : t' = a • (N • d - (2 : ℝ) • n) - (y / 2) • d) (hw : w = N • d - (2 : ℝ) • n - d) (hw' : w' = N • d - (2 : ℝ) • n + d) :
    ⟪s + t', s + t'⟫ - ⟪t, t⟫ = x * (x * N + 2 * y) ∧ ⟪s + t', w'⟫ - ⟪t, w⟫ = 0 ∧ ⟪w', w'⟫ - ⟪w, w⟫ = 4 * (N * D - 4) := by
  have hdn : ⟪d, n⟫ = 2 := by rw [real_inner_comm]; exact hnd
  have hE' := hE.ne'
  have ha' : a = (x * (N * D - 4) - (2 * y + x * N) * D) / (4 * (N * D - 4)) := by rw [eq_div_iff (by positivity)]; linarith
  subst hs ht ht' hw hw'
  refine ⟨?_, ?_, ?_⟩ <;> bilin <;> rw [hN, hD, hnd, hdn]
  · rw [ha']; field_simp; ring
  · rw [ha']; field_simp; ring
  · ring

/-- A chord from a lowest point `q` to a highest point `p` becomes longer. -/
theorem isRupert_of_longer_chord (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hnd : ⟪n, d⟫ = 2) (hE : 0 < ⟪n, n⟫ * ⟪d, d⟫ - 4) (h0 : h ≠ 0) (hn : ⟪n, h⟫ = 0)
    (hd : ⟪d, h⟫ = 0) (hR : ∀ y ∈ V, mirror n d c y ∈ V) {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hpq : ∀ y ∈ V, ⟪h, q⟫ ≤ ⟪h, y⟫ ∧ ⟪h, y⟫ ≤ ⟪h, p⟫)
    (hlt : 0 < ⟪h, p - q⟫) (hlong : ‖p - q‖ < ‖mirror n d c p - mirror n d c q‖) : IsRupert V := by
  have hhd : ⟪h, d⟫ = 0 := by rw [real_inner_comm]; exact hd
  have hhn : ⟪h, n⟫ = 0 := by rw [real_inner_comm]; exact hn
  have hdn : ⟪d, n⟫ = 2 := by rw [real_inner_comm]; exact hnd
  have hH : 0 < ⟪h, h⟫ := real_inner_self_pos.2 h0
  obtain ⟨r, hr⟩ : ∃ r, r = ⟪h, p - q⟫ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact hlt
  obtain ⟨v, hv⟩ : ∃ v, v = r⁻¹ • (p - q) := ⟨_, rfl⟩
  have hv1 : ⟪h, v⟫ = 1 := by rw [hv, real_inner_smul_right, ← hr, inv_mul_cancel₀ hr0.ne']
  have hrv : p - q = r • v := by rw [hv, smul_inv_smul₀ hr0.ne']
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪h, h⟫ • v - h := ⟨_, rfl⟩
  have hsh : ⟪h, s⟫ = 0 := by rw [hs, inner_sub_right, real_inner_smul_right, hv1]; ring
  obtain ⟨x, y, hxy⟩ := coords_mirror hnd hE h0 hn hd hsh
  -- the sign
  have hsign : 0 < x * (x * ⟪n, n⟫ + 2 * y) := by
    have e1 : ⟪n, p - q⟫ * (⟪d, d⟫ * ⟪n, p - q⟫ - 2 * ⟪d, p - q⟫) = ‖mirror n d c p - mirror n d c q‖ ^ 2 - ‖p - q‖ ^ 2 := by
      rw [mirror_sub, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      bilin
      rw [real_inner_comm d p, real_inner_comm d q]; ring
    have e2 : 0 < ⟪n, p - q⟫ * (⟪d, d⟫ * ⟪n, p - q⟫ - 2 * ⟪d, p - q⟫) := by
      rw [e1]; exact sub_pos.2 (pow_lt_pow_left₀ hlong (norm_nonneg _) two_ne_zero)
    have e3 : ⟪h, h⟫ • v = h + (x • n + y • d) := by rw [← hxy, hs]; abel
    have e4 : ⟪h, h⟫ * ⟪n, v⟫ = x * ⟪n, n⟫ + 2 * y := by
      rw [← real_inner_smul_right, e3]; bilin; rw [hn, hnd]; ring
    have e5 : ⟪h, h⟫ * ⟪d, v⟫ = 2 * x + y * ⟪d, d⟫ := by
      rw [← real_inner_smul_right, e3]; bilin; rw [hd, hdn]; ring
    rw [hrv, real_inner_smul_right, real_inner_smul_right] at e2
    have e6 : ⟪h, h⟫ ^ 2 * (r * ⟪n, v⟫ * (⟪d, d⟫ * (r * ⟪n, v⟫) - 2 * (r * ⟪d, v⟫))) = r ^ 2 * (⟪n, n⟫ * ⟪d, d⟫ - 4) * (x * (x * ⟪n, n⟫ + 2 * y)) := by
      calc _ = r ^ 2 * ((⟪h, h⟫ * ⟪n, v⟫) * (⟪d, d⟫ * (⟪h, h⟫ * ⟪n, v⟫) - 2 * (⟪h, h⟫ * ⟪d, v⟫))) := by ring
        _ = _ := by rw [e4, e5]; ring
    have e7 : 0 < r ^ 2 * (⟪n, n⟫ * ⟪d, d⟫ - 4) * (x * (x * ⟪n, n⟫ + 2 * y)) := by rw [← e6]; exact mul_pos (by positivity) e2
    exact pos_of_mul_pos_right e7 (by positivity)
  -- the two vectors
  obtain ⟨N, hN⟩ : ∃ N, ⟪n, n⟫ = N := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, ⟪d, d⟫ = D := ⟨_, rfl⟩
  rw [hN] at hsign
  rw [hN, hD] at hE
  obtain ⟨a, ha⟩ : ∃ a, 4 * (N * D - 4) * a = x * (N * D - 4) - (2 * y + x * N) * D :=
    ⟨(x * (N * D - 4) - (2 * y + x * N) * D) / (4 * (N * D - 4)), mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨t, ht⟩ : ∃ t, t = a • (N • d - (2 : ℝ) • n) + (y / 2) • d := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t', t' = a • (N • d - (2 : ℝ) • n) - (y / 2) • d := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = N • d - (2 : ℝ) • n - d := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = N • d - (2 : ℝ) • n + d := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := plane_numbers hE ha hnd hN hD hxy ht ht' hw hw'
  have Lt : (mirror n d c).linear t = t' := by
    rw [mirror_linear, ht, ht']; bilin; rw [hN, hnd]; module
  have Lw : (mirror n d c).linear w = w' := by
    rw [mirror_linear, hw, hw']; bilin; rw [hN, hnd]; module
  have Lh : (mirror n d c).linear h = h := by rw [mirror_linear, hn]; simp
  have ot : ⟪h, t⟫ = 0 := by rw [ht]; bilin; rw [hhd, hhn]; ring
  have ot' : ⟪h, t'⟫ = 0 := by rw [ht']; bilin; rw [hhd, hhn]; ring
  have ow : ⟪h, w⟫ = 0 := by rw [hw]; bilin; rw [hhd, hhn]; ring
  have ow' : ⟪h, w'⟫ = 0 := by rw [hw']; bilin; rw [hhd, hhn]; ring
  let A : ℝ → ℝ := fun δ => ⟪s + (1 - δ) • t', s + (1 - δ) • t'⟫ - ⟪t, t⟫
  let B : ℝ → ℝ := fun δ => ⟪s + (1 - δ) • t', (1 - δ) • w'⟫ - ⟪t, w⟫
  let C : ℝ → ℝ := fun δ => ⟪(1 - δ) • w', (1 - δ) • w'⟫ - ⟪w, w⟫
  have cA : Continuous A := by fun_prop
  have cB : Continuous B := by fun_prop
  have cC : Continuous C := by fun_prop
  have hA0 : A 0 = x * (x * N + 2 * y) := by rw [← n1]; simp [A]
  have hB0 : B 0 = 0 := by simp only [B, sub_zero, one_smul]; exact n2
  have hC0 : C 0 = 4 * (N * D - 4) := by rw [← n3]; simp [C]
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ :=
    (cA.tendsto 0 |>.eventually (lt_mem_nhds (by rw [hA0]; exact hsign))).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A δ * C δ - B δ ^ 2 := by
    have : Continuous fun δ => A δ * C δ - B δ ^ 2 := by fun_prop
    refine (this.tendsto 0 |>.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    rw [hA0, hB0, hC0]
    have := mul_pos hsign hE
    linarith
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (Ioo_mem_nhdsGT one_pos)).exists
  have hT := mix_linear (mirror n d c) h v (q - (⟪h, q⟫ * r⁻¹) • (p - q))
  have T1 : ((1 - δ) • mirror n d c + δ • press h v (q - (⟪h, q⟫ * r⁻¹) • (p - q))).linear (h + δ • t) = h + δ • (s + (1 - δ) • t') := by
    rw [hT, map_add, map_smul, Lh, Lt, inner_add_right, real_inner_smul_right, ot, hs]; module
  have T2 : ((1 - δ) • mirror n d c + δ • press h v (q - (⟪h, q⟫ * r⁻¹) • (p - q))).linear w = (1 - δ) • w' := by
    rw [hT, Lw, ow]; module
  have os : ⟪h, s + (1 - δ) • t'⟫ = 0 := by bilin; rw [hsh, ot']; ring
  have q1 : ⟪h + δ • (s + (1 - δ) • t'), h + δ • (s + (1 - δ) • t')⟫ - ⟪h + δ • t, h + δ • t⟫ = δ ^ 2 * A δ := by
    simp only [A]
    generalize s + (1 - δ) • t' = z at *
    bilin
    rw [real_inner_comm h z, real_inner_comm h t, os, ot]; ring
  have q2 : ⟪h + δ • (s + (1 - δ) • t'), (1 - δ) • w'⟫ - ⟪h + δ • t, w⟫ = δ * B δ := by
    simp only [B]
    generalize s + (1 - δ) • t' = z at *
    bilin
    rw [ow, ow']; ring
  have hδ : 0 < δ ^ 2 := pow_pos h3.1 2
  refine isRupert_of_two_vectors hV _ (fun z hz => mix_mem (a := h) (fun z hz => subset_convexHull ℝ _ (hR z hz)) (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) hr0
    (l := ⟪h, q⟫) (fun z hz => ⟨(hpq z hz).1, by rw [hr, inner_sub_right]; linarith [(hpq z hz).2]⟩) h3.1.le h3.2.le hz) (h + δ • t) w ?_ ?_
  · rw [← hv, T1, q1]; exact mul_pos hδ h1
  · rw [← hv, T1, T2, q1, q2]
    have := mul_pos hδ h2
    change _ < δ ^ 2 * A δ * C δ
    linarith

/-! ## Two vertices on the axis -/

/-- A vector perpendicular to `m` and `h` is parallel to `cross m h`. -/
theorem parallel_cross {m h x : ℝ³} (hm : m ≠ 0) (h0 : h ≠ 0) (hmh : ⟪m, h⟫ = 0) (h1 : ⟪m, x⟫ = 0) (h2 : ⟪h, x⟫ = 0) : ∃ r : ℝ, x = r • cross m h := by
  have hM := real_inner_self_pos.2 hm
  have hH := real_inner_self_pos.2 h0
  have hdet : det3 m h (cross m h) ≠ 0 := by
    have e : det3 m h (cross m h) = ⟪m, m⟫ * ⟪h, h⟫ - ⟪m, h⟫ ^ 2 := by coords
    rw [e, hmh]
    have := mul_pos hM hH
    exact ne_of_gt (by linarith)
  obtain ⟨α, β, γ, e⟩ := exists_coord hdet x
  have c1 : ⟪m, cross m h⟫ = 0 := by coords
  have c2 : ⟪h, cross m h⟫ = 0 := by coords
  rw [e] at h1 h2
  simp only [inner_add_right, real_inner_smul_right, c1, c2, hmh, real_inner_comm m h] at h1 h2
  have a0 : α = 0 := (mul_eq_zero.1 (show α * ⟪m, m⟫ = 0 by linarith)).resolve_right hM.ne'
  have b0 : β = 0 := (mul_eq_zero.1 (show β * ⟪h, h⟫ = 0 by linarith)).resolve_right hH.ne'
  exact ⟨γ, by rw [e, a0, b0]; simp⟩

/-- The points of the axis are strictly inside the shadow, if there are vertices on both sides. -/
theorem under_axis (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {m p q a b : ℝ³} {k τ : ℝ} (hm : m ≠ 0) (h0 : h ≠ 0) (hmh : ⟪m, h⟫ = 0) (hp : p ∈ V) (hq : q ∈ V)
    (hk : 0 < k) (hpq : p - q = k • h) (ha : a ∈ V) (hb : b ∈ V) (ha' : 0 < ⟪m, a - q⟫) (hb' : ⟪m, b - q⟫ < 0) (h1 : 0 < τ) (h2 : τ < 1) :
    Under V (cross m h) (q + τ • (p - q)) := by
  obtain ⟨z, hz⟩ := hV
  have hH := real_inner_self_pos.2 h0
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪m, a - q⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = -⟪m, b - q⟫ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = k * ⟪h, h⟫ := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hX0 : 0 < X := by rw [hX]; exact ha'
  have hY0 : 0 < Y := by rw [hY]; linarith
  have ep : ⟪h, p - q⟫ = L := by rw [hpq, real_inner_smul_right, hL]
  have ep' : ⟪m, p - q⟫ = 0 := by rw [hpq, real_inner_smul_right, hmh, mul_zero]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (Y * ⟪h, a - q⟫ + X * ⟪h, b - q⟫) / L := ⟨_, rfl⟩
  have hZ' : Z * L = Y * ⟪h, a - q⟫ + X * ⟪h, b - q⟫ := by rw [hZ]; exact div_mul_cancel₀ _ hL0.ne'
  obtain ⟨ε, ⟨e1, e2⟩, e3⟩ : ∃ ε : ℝ, (0 < τ - ε * Z ∧ 0 < 1 - (τ - ε * Z) - ε * Y - ε * X) ∧ 0 < ε := by
    have c1 : Continuous fun ε : ℝ => τ - ε * Z := by fun_prop
    have c2 : Continuous fun ε : ℝ => 1 - (τ - ε * Z) - ε * Y - ε * X := by fun_prop
    have t1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < τ - ε * Z := (c1.tendsto 0 |>.eventually (lt_mem_nhds (by simpa using h1))).filter_mono nhdsWithin_le_nhds
    have t2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - (τ - ε * Z) - ε * Y - ε * X :=
      (c2.tendsto 0 |>.eventually (lt_mem_nhds (by simpa using h2))).filter_mono nhdsWithin_le_nhds
    exact ((t1.and t2).and self_mem_nhdsWithin).exists
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ * X = ⟪m, z - q⟫ := ⟨⟪m, z - q⟫ / X, div_mul_cancel₀ _ hX0.ne'⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ * L = ⟪h, z - q⟫ - x₁ * ⟪h, a - q⟫ := ⟨(⟪h, z - q⟫ - x₁ * ⟪h, a - q⟫) / L, div_mul_cancel₀ _ hL0.ne'⟩
  obtain ⟨r, hr⟩ := parallel_cross (x := x₁ • (a - q) + x₂ • (p - q) - (z - q)) hm h0 hmh
    (by rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ep', ← hX]; linarith)
    (by rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ep]; linarith)
  obtain ⟨s, hs⟩ := parallel_cross (x := (ε * Y) • (a - q) + (ε * X) • (b - q) - (ε * Z) • (p - q)) hm h0 hmh
    (by rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ep', ← hX, show ⟪m, b - q⟫ = -Y by rw [hY]; ring]; ring)
    (by rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ep]; linear_combination (-ε) * hZ')
  refine under_of_combo (k := ![q, p, a, b]) (c := ![1 - (τ - ε * Z) - ε * Y - ε * X, τ - ε * Z, ε * Y, ε * X]) (a := ![1 - x₁ - x₂, x₂, x₁, 0]) (r := r) (s := s) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ hq, subset_convexHull ℝ _ hp, subset_convexHull ℝ _ ha, subset_convexHull ℝ _ hb]
  · intro i; fin_cases i
    exacts [e2, e1, mul_pos e3 hY0, mul_pos e3 hX0]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hr]; module
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hs]; module

/-- A direction `m` on the screen, close to `n`. The adjoint of the mirror makes it longer. -/
theorem exists_screen (hnd : ⟪n, d⟫ = 2) (hE : 0 < ⟪n, n⟫ * ⟪d, d⟫ - 4) (hn : ⟪n, h⟫ = 0) (hd : ⟪d, h⟫ = 0) {a b : ℝ³} (ha : 0 < ⟪n, a⟫) (hb : ⟪n, b⟫ < 0) :
    ∃ m : ℝ³, ⟪m, h⟫ = 0 ∧ 0 < ⟪m, a⟫ ∧ ⟪m, b⟫ < 0 ∧ ‖m‖ < ‖m - ⟪d, m⟫ • n‖ := by
  obtain ⟨k, hk⟩ : ∃ k, k = ⟪n, n⟫ • d - (2 : ℝ) • n := ⟨_, rfl⟩
  have c1 : Continuous fun η : ℝ => ⟪n + η • k, a⟫ := by fun_prop
  have c2 : Continuous fun η : ℝ => ⟪n + η • k, b⟫ := by fun_prop
  have t1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < ⟪n + η • k, a⟫ := (c1.tendsto 0 |>.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  have t2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ⟪n + η • k, b⟫ < 0 := (c2.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := ((t1.and t2).and self_mem_nhdsWithin).exists
  have h3 : 0 < η := h3
  have hdn : ⟪d, n⟫ = 2 := by rw [real_inner_comm]; exact hnd
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 fun h => by rw [h, inner_zero_left] at ha; exact lt_irrefl _ ha
  refine ⟨n + η • k, by rw [hk]; bilin; rw [hn, hd]; ring, h1, h2, ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← sub_pos]
  have e : ⟪n + η • k - ⟪d, n + η • k⟫ • n, n + η • k - ⟪d, n + η • k⟫ • n⟫ - ⟪n + η • k, n + η • k⟫ =
      (2 + η * (⟪n, n⟫ * ⟪d, d⟫ - 4)) * (η * (⟪n, n⟫ * (⟪n, n⟫ * ⟪d, d⟫ - 4))) := by
    rw [hk]; bilin; rw [hnd, hdn]; ring
  rw [e]
  positivity

/-- **The highest and the lowest vertex on the axis.** -/
theorem isRupert_of_axis (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hnd : ⟪n, d⟫ = 2) (hE : 0 < ⟪n, n⟫ * ⟪d, d⟫ - 4) (h0 : h ≠ 0) (hn : ⟪n, h⟫ = 0)
    (hd : ⟪d, h⟫ = 0) (hR : ∀ y ∈ V, mirror n d c y ∈ V) {p q : ℝ³} {k : ℝ} (hp : p ∈ V) (hq : q ∈ V) (hk : 0 < k) (hpq : p - q = k • h) (hqc : ⟪n, q⟫ = c)
    (hy : ∀ y ∈ V, y = p ∨ y = q ∨ ⟪h, q⟫ < ⟪h, y⟫ ∧ ⟪h, y⟫ < ⟪h, p⟫) : IsRupert V := by
  have hn0 : n ≠ 0 := fun h => by rw [h, inner_zero_left] at hnd; norm_num at hnd
  have hH := real_inner_self_pos.2 h0
  have hRq : ∀ y, mirror n d c y - q = (y - q) - ⟪n, y - q⟫ • d := fun y => by rw [mirror_apply, inner_sub_right, hqc]; module
  -- vertices on both sides
  obtain ⟨a, ha, b, hb, ha', hb'⟩ : ∃ a ∈ V, ∃ b ∈ V, 0 < ⟪n, a - q⟫ ∧ ⟪n, b - q⟫ < 0 := by
    have side : ∃ a ∈ V, ⟪n, a - q⟫ ≠ 0 := by
      obtain ⟨z, hz⟩ := hV
      obtain ⟨y, y1, y2⟩ := exists_beyond hz hn0
      obtain ⟨y', y1', y2'⟩ := exists_beyond hz (neg_ne_zero.2 hn0)
      rw [inner_neg_left, inner_neg_left] at y2'
      by_contra hc
      push Not at hc
      have c1 := hc y y1
      have c2 := hc y' y1'
      rw [inner_sub_right] at c1 c2
      linarith
    obtain ⟨a, ha, ha'⟩ := side
    have hs : ⟪n, mirror n d c a - q⟫ = -⟪n, a - q⟫ := by rw [hRq, inner_sub_right, real_inner_smul_right, hnd]; ring
    rcases lt_or_gt_of_ne ha' with h | h
    · exact ⟨_, hR a ha, a, ha, by rw [hs]; linarith, h⟩
    · exact ⟨a, ha, _, hR a ha, h, by rw [hs]; linarith⟩
  obtain ⟨m, hmh, hma, hmb, hml⟩ := exists_screen hnd hE hn hd ha' hb'
  have hm0 : m ≠ 0 := fun h => by rw [h, inner_zero_left] at hma; exact lt_irrefl _ hma
  obtain ⟨m', hm'⟩ : ∃ m', m' = m - ⟪d, m⟫ • n := ⟨_, rfl⟩
  rw [← hm'] at hml
  have hmp : 0 < ‖m'‖ := (norm_nonneg _).trans_lt hml
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖m‖ / ‖m'‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hmp]; exact hml
  have hmm : ‖ρ • m'‖ = ‖m‖ := by rw [norm_smul, Real.norm_of_nonneg hρ0, hρ]; exact div_mul_cancel₀ _ hmp.ne'
  have hm'h : ⟪m', h⟫ = 0 := by rw [hm', inner_sub_left, real_inner_smul_left, hmh, hn]; ring
  -- the reflection that exchanges the two directions
  let S := (ℝ ∙ (ρ • m' - m))ᗮ.reflection
  have Sm : S m = ρ • m' := by
    have h1 : S (ρ • m') = m := Submodule.reflection_sub hmm
    rw [← h1]; exact Submodule.reflection_reflection _ _
  have Sh : S h = h := Submodule.reflection_mem_subspace_eq_self (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, real_inner_smul_left, hmh, hm'h]; ring)
  have Sin : ∀ x y : ℝ³, ⟪x, S y⟫ = ⟪S x, y⟫ := fun x y => by
    rw [← S.inner_map_map x (S y)]; congr 1; exact Submodule.reflection_reflection _ _
  let g : ℝ³ → ℝ³ := fun y => q + S (y - q)
  have hg : Isometry g := Isometry.of_dist_eq fun y y' => by
    simp only [g]; rw [dist_add_left, S.dist_map, dist_sub_right]
  refine AffineFamily.isRupert_of_any_segment (w := cross m h) hg hV (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) fun y hyV => ?_
  rcases hy y hyV with rfl | rfl | ⟨y1, y2⟩
  · refine .inl ?_
    have : g y = y := by simp only [g]; rw [hpq, map_smul, Sh, ← hpq]; abel
    rw [this]; exact left_mem_segment ℝ _ _
  · refine .inl ?_
    have : g y = y := by simp only [g]; rw [sub_self, map_zero, add_zero]
    rw [this]; exact right_mem_segment ℝ _ _
  · refine .inr ?_
    have hL : ⟪h, p - q⟫ = k * ⟪h, h⟫ := by rw [hpq, real_inner_smul_right]
    have hL0 : 0 < ⟪h, p - q⟫ := by rw [hL]; positivity
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⟪h, y - q⟫ / ⟪h, p - q⟫ := ⟨_, rfl⟩
    have hτ' : τ * ⟪h, p - q⟫ = ⟪h, y - q⟫ := by rw [hτ]; exact div_mul_cancel₀ _ hL0.ne'
    have hu := under_axis hV (τ := τ) hm0 h0 hmh hp hq hk hpq ha hb hma hmb (by rw [hτ]; refine div_pos ?_ hL0; rw [inner_sub_right]; linarith)
      (by rw [hτ, div_lt_one hL0, inner_sub_right, inner_sub_right]; linarith)
    have hc := hu.combo (subset_convexHull ℝ _ (hR y hyV)) (s := 1 - ρ) (by linarith) (by linarith)
    have hmpq : ⟪m, p - q⟫ = 0 := by rw [hpq, real_inner_smul_right, hmh, mul_zero]
    obtain ⟨r, hr⟩ := parallel_cross (x := (1 - (1 - ρ)) • (mirror n d c y - q) + ((1 - ρ) * τ) • (p - q) - S (y - q)) hm0 h0 hmh
      (by
        rw [inner_sub_right, Sin, Sm, hRq, hm']; bilin
        rw [inner_sub_right] at hmpq
        rw [real_inner_comm m d, show ⟪m, p⟫ = ⟪m, q⟫ by linarith]; ring)
      (by
        rw [inner_sub_right, Sin, Sh, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right h (mirror n d c y), mirror_height hd, mul_assoc, hτ']
        rw [inner_sub_right]; ring)
    refine Under.shift (r := r) ?_
    rw [← hr]
    convert hc using 1
    simp only [g]; module

/-! ## Together -/

/-- A vertical plane separates the highest vertices from the lowest ones. -/
theorem isRupert_of_separated (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hnd : ⟪n, d⟫ = 2) (hE : 0 < ⟪n, n⟫ * ⟪d, d⟫ - 4) (h0 : h ≠ 0) (hn : ⟪n, h⟫ = 0)
    (hd : ⟪d, h⟫ = 0) (hR : ∀ y ∈ V, mirror n d c y ∈ V) {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hpq : ∀ y ∈ V, ⟪h, q⟫ ≤ ⟪h, y⟫ ∧ ⟪h, y⟫ ≤ ⟪h, p⟫)
    (hlt : 0 < ⟪h, p - q⟫) {g : ℝ³} (hg : ⟪g, h⟫ = 0) (hs : ∀ y ∈ V, ∀ y' ∈ V, ⟪h, y⟫ = ⟪h, p⟫ → ⟪h, y'⟫ = ⟪h, q⟫ → ⟪g, y'⟫ < ⟪g, y⟫) : IsRupert V := by
  have ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ V, ∀ y' ∈ V, ⟪h - η • g, y⟫ - ⟪h - η • g, y'⟫ < ⟪h, p - q⟫ := by
    refine (eventually_all_finset V).2 fun y hy => (eventually_all_finset V).2 fun y' hy' => ?_
    by_cases hc : ⟪h, y⟫ = ⟪h, p⟫ ∧ ⟪h, y'⟫ = ⟪h, q⟫
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      have := mul_pos hη (sub_pos.2 (hs y hy y' hy' hc.1 hc.2))
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hc.1, hc.2, inner_sub_right]
      linarith
    · have hl : ⟪h, y⟫ - ⟪h, y'⟫ < ⟪h, p - q⟫ := by
        rw [inner_sub_right]
        by_contra h1
        exact hc ⟨by linarith [(hpq y hy).2, (hpq y' hy').1], by linarith [(hpq y hy).2, (hpq y' hy').1]⟩
      have : Continuous fun η : ℝ => ⟪h - η • g, y⟫ - ⟪h - η • g, y'⟫ := by fun_prop
      exact (this.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hl))).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη⟩ := ev.exists
  obtain ⟨y₁, m1, i1⟩ := V.exists_min_image (fun y => ⟪h - η • g, y⟫) ⟨p, hp⟩
  obtain ⟨y₂, m2, i2⟩ := V.exists_max_image (fun y => ⟪h - η • g, y⟫) ⟨p, hp⟩
  have r1 := hη y₂ m2 y₁ m1
  have r2 := i1 y₂ m2
  have hhd : ⟪h, d⟫ = 0 := by rw [real_inner_comm]; exact hd
  have hhn : ⟪h, n⟫ = 0 := by rw [real_inner_comm]; exact hn
  have hdn : ⟪d, n⟫ = 2 := by rw [real_inner_comm]; exact hnd
  have Lw : (mirror n d c).linear (⟪n, n⟫ • d - (2 : ℝ) • n - d) = ⟪n, n⟫ • d - (2 : ℝ) • n + d := by
    rw [mirror_linear]; bilin; rw [hnd]; module
  refine isRupert_of_narrow hV (fun y hy => subset_convexHull ℝ _ (hR y hy)) (h := h) (w := ⟪n, n⟫ • d - (2 : ℝ) • n - d) (a := h - η • g)
    (l := ⟪h - η • g, y₁⟫) (r := (⟪h - η • g, y₂⟫ - ⟪h - η • g, y₁⟫ + ⟪h, p - q⟫) / 2)
    (by rw [mirror_linear, hn]; simp) h0 (by bilin; rw [hhd, hhn]; ring) (by rw [Lw]; bilin; rw [hhd, hhn]; ring) ?_
    (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) (by rw [inner_sub_left, real_inner_smul_left, hg]; ring) (by linarith)
    (fun y hy => ⟨i1 y hy, by linarith [i2 y hy]⟩) (by linarith)
  rw [Lw]; bilin; rw [hnd, hdn]; linarith

end Mirror

end SkewMirror

open SkewMirror in
theorem solidWithASkewMirrorIsRupert : SolidWithASkewMirrorIsRupert := by
  intro V n d h c hV hnd hs h0 hn hd R hR p hp q hq hpq hc
  have hE := skew hnd hs
  have hRe : ∀ y, mirror n d c y = R y := mirror_apply n d c
  have hR' : ∀ y ∈ V, mirror n d c y ∈ V := fun y hy => by rw [hRe]; exact hR y hy
  have hd0 : d ≠ 0 := fun h => by rw [h, inner_zero_right] at hnd; norm_num at hnd
  have hlt : 0 < ⟪h, p - q⟫ := by
    obtain ⟨z, hz⟩ := hV
    obtain ⟨y, y1, y2⟩ := exists_beyond hz h0
    obtain ⟨y', y1', y2'⟩ := exists_beyond hz (neg_ne_zero.2 h0)
    rw [inner_neg_left, inner_neg_left] at y2'
    rw [inner_sub_right]
    linarith [(hpq y y1).2, (hpq y' y1').1]
  rcases hc with hc | hc | ⟨g, hg, hc⟩
  · by_cases hx : ∃ k : ℝ, p - q = k • h
    · obtain ⟨k, hk⟩ := hx
      have hH := real_inner_self_pos.2 h0
      have hk0 : 0 < k := by
        rw [hk, real_inner_smul_right] at hlt
        exact pos_of_mul_pos_left hlt hH.le
      have hq' : mirror n d c q = q := (hc _ (hR' q hq)).2 (mirror_height hd q)
      rw [mirror_apply, sub_eq_self, smul_eq_zero] at hq'
      refine isRupert_of_axis hV hnd hE h0 hn hd hR' hp hq hk0 hk (by linarith [hq'.resolve_right hd0]) fun y hy => ?_
      by_cases h1 : ⟪h, y⟫ = ⟪h, p⟫
      · exact .inl ((hc y hy).1 h1)
      · by_cases h2 : ⟪h, y⟫ = ⟪h, q⟫
        · exact .inr (.inl ((hc y hy).2 h2))
        · exact .inr (.inr ⟨lt_of_le_of_ne (hpq y hy).1 (Ne.symm h2), lt_of_le_of_ne (hpq y hy).2 h1⟩)
    · have hH := real_inner_self_pos.2 h0
      obtain ⟨g, hg⟩ : ∃ g, g = (p - q) - (⟪h, p - q⟫ / ⟪h, h⟫) • h := ⟨_, rfl⟩
      have hgh : ⟪g, h⟫ = 0 := by
        rw [hg, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hH.ne', real_inner_comm, sub_self]
      have hg0 : g ≠ 0 := fun h => hx ⟨_, sub_eq_zero.1 (hg.symm.trans h)⟩
      have hgp : 0 < ⟪g, p - q⟫ := by
        have e : p - q = g + (⟪h, p - q⟫ / ⟪h, h⟫) • h := by rw [hg]; abel
        rw [e, inner_add_right, real_inner_smul_right, hgh, mul_zero, add_zero]
        exact real_inner_self_pos.2 hg0
      refine isRupert_of_separated hV hnd hE h0 hn hd hR' hp hq hpq hlt hgh fun y hy y' hy' e e' => ?_
      rw [(hc y hy).1 e, (hc y' hy').2 e']
      rw [inner_sub_right] at hgp
      linarith
  · rcases lt_or_gt_of_ne hc with hl | hl
    · refine isRupert_of_longer_chord hV hnd hE h0 hn hd hR' (hR' p hp) (hR' q hq) (fun y hy => ?_) ?_ ?_
      · rw [mirror_height hd, mirror_height hd]; exact hpq y hy
      · rw [inner_sub_right, mirror_height hd, mirror_height hd, ← inner_sub_right]; exact hlt
      · rw [mirror_mirror hnd, mirror_mirror hnd, hRe, hRe]; exact hl
    · exact isRupert_of_longer_chord hV hnd hE h0 hn hd hR' hp hq hpq hlt (by rw [hRe, hRe]; exact hl)
  · exact isRupert_of_separated hV hnd hE h0 hn hd hR' hp hq hpq hlt hg hc

end MinimalityExtra

end
