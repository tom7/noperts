module

public import Minimality.BoxLemma
public import Minimality.PlateRule
public import Minimality.ThinBox
public import MinimalityExtra.FlatSolids
public import MinimalityExtra.FlatTriangle
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flat solids are Rupert, with a size

A solid lies between two planes at distance `w`, with unit normal `n`.  Its shadow along `n` has
diameter `D` and least width `m`.  If `w < m (D - m) / (D + √(D² - m²))`, the solid is Rupert
(`isRupert_of_plate`): look along the long way of the shadow, so that the inner shadow is in a box
`m × w`, and put this box along the diameter of the face-on view.

All the passages here come from one statement (`isRupert_of_two_triangles`): the outer view contains
two triangles on a common base of length `D`, with apexes at heights `h₁` above and `h₂` below,
and the inner view is in a box `m × w` with `w (D + |x₁ - x₂|) < (h₁ + h₂) (D - m)`, where `x₁`, `x₂` are
the feet of the two heights.  The feet may be anywhere on the line of the base.

* `isRupert_of_plate_pair`: the same for the face-on view and a given choice of four vertices.
* `isRupert_of_mirror_pillar`: a solid with a mirror that is long along the normal of the mirror.
* `isRupert_of_flat_seven`: at most seven vertices, width at most `0.0199 d` and width across at
  least `0.0417 d`, where `d` is the diameter.
* `isRupert_of_flat_five`: five points in the shadow, `0.035 d` and `0.076 d`.
-/

@[expose] public section

namespace MinimalityExtra

open Minimality

open scoped RealInnerProductSpace
open Finset

/-! ## Points of the hull -/

theorem hullComb_three {V : Finset ℝ³} {p q r : ℝ³} (hp : HullComb V p) (hq : HullComb V q)
    (hr : HullComb V r) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    HullComb V (a • p + b • q + c • r) := by
  obtain ⟨ν₁, hν₁, hs₁, e₁⟩ := hp
  obtain ⟨ν₂, hν₂, hs₂, e₂⟩ := hq
  obtain ⟨ν₃, hν₃, hs₃, e₃⟩ := hr
  refine ⟨fun v => a * ν₁ v + b * ν₂ v + c * ν₃ v, ?_, ?_, ?_⟩
  · intro v hv
    have := mul_nonneg ha (hν₁ v hv)
    have := mul_nonneg hb (hν₂ v hv)
    have := mul_nonneg hc (hν₃ v hv)
    linarith
  · simp only [sum_add_distrib, ← mul_sum, hs₁, hs₂, hs₃]; linarith
  · rw [e₁, e₂, e₃]
    simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]

/-- The box lemma with the corners of the outer rectangle only in the hull, and a rectangle that is
strictly longer and wider than the box. -/
theorem isRupert_of_hull_rectangle (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (e e' f g : ℝ³) (hee : ⟪e, e⟫ = 1) (he'e' : ⟪e', e'⟫ = 1) (hee' : ⟪e, e'⟫ = 0)
    (hff : ⟪f, f⟫ = 1) (hgg : ⟪g, g⟫ = 1) (hfg : ⟪f, g⟫ = 0)
    (a b μ w x y L H : ℝ) (hμL : μ < L) (hwH : w < H)
    (hbox : ∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + μ ∧ b ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ b + w)
    (hcorner : ∀ s t : ℝ, (s = 0 ∨ s = 1) → (t = 0 ∨ t = 1) →
      ∃ P, HullComb V P ∧ ⟪f, P⟫ = x + s * L ∧ ⟪g, P⟫ = y + t * H) :
    IsRupert V := by
  have hne : V.Nonempty := by
    have := hsol.mono interior_subset
    simpa using (convexHull_nonempty_iff.1 this)
  obtain ⟨v₀, hv₀⟩ := hne
  have hμ : 0 ≤ μ := by have := hbox v₀ hv₀; linarith [this.1, this.2.1]
  have hw : 0 ≤ w := by have := hbox v₀ hv₀; linarith [this.2.2.1, this.2.2.2]
  have hL : 0 < L := by linarith
  have hH : 0 < H := by linarith
  set n : ℝ := (V.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast card_pos.2 ⟨v₀, hv₀⟩
  set c : ℝ³ := ∑ v ∈ V, (1 / n) • v with hc
  set η : ℝ := min ((L - μ) / (2 * L)) ((H - w) / (2 * H)) with hη
  have hη0 : 0 < η := lt_min
    (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))
  have hηL : η * (2 * L) ≤ L - μ := (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have hηH : η * (2 * H) ≤ H - w := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hη1 : η < 1 := by
    by_contra h
    push Not at h
    nlinarith
  refine isRupert_of_box_frame V hsol e e' hee he'e' hee' (frameMat_mem_SO3 f g hff hgg hfg)
    a b μ w ((1 - η) * x + η * ⟪f, c⟫) ((1 - η) * y + η * ⟪g, c⟫) ((1 - η) * L) ((1 - η) * H)
    (mul_pos (by linarith) hL) (mul_pos (by linarith) hH) (by nlinarith) (by nlinarith) hbox ?_
  intro s t hs ht
  obtain ⟨P, ⟨ν, hν, hν1, hP⟩, h1, h2⟩ := hcorner s t hs ht
  refine ⟨fun v => (1 - η) * ν v + η * (1 / n), ?_, ?_, ?_⟩
  · intro v hv
    have := mul_nonneg (show 0 ≤ 1 - η by linarith) (hν v hv)
    have : 0 < η * (1 / n) := mul_pos hη0 (by positivity)
    linarith
  · rw [sum_add_distrib, ← mul_sum, hν1, sum_const, nsmul_eq_mul, ← hn]
    field_simp
    ring
  · have hcomb : (∑ v ∈ V, ((1 - η) * ν v + η * (1 / n)) • v) = (1 - η) • P + η • c := by
      rw [hP, hc]
      simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    have hlin : (∑ v ∈ V, ((1 - η) * ν v + η * (1 / n)) • proj_xy ((frameMat f g).toEuclideanLin v))
        = proj_xy ((frameMat f g).toEuclideanLin (∑ v ∈ V, ((1 - η) * ν v + η * (1 / n)) • v)) := by
      simp only [← projL_apply, map_sum, map_smul]
    rw [hlin, hcomb, proj_frameMat]
    simp only [inner_add_right, real_inner_smul_right, h1, h2]
    ext i
    fin_cases i <;> simp <;> ring

/-! ## Two triangles on a common base -/

/-- The outer view (directions `f`, `g`) has the base from `p` to `q` of length `D`, the point
`u` at height `h₁` above it with foot `x₁`, and the point `v` at depth `h₂` below it with foot
`x₂`.
The inner view (directions `e`, `e'`) is in a box `m × w`.  If `w (D + |x₁ - x₂|) < (h₁ + h₂) (D - m)`,
the solid is Rupert.  The points `p`, `q`, `u`, `v` may be any points of the solid. -/
theorem isRupert_of_two_triangles (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (e e' f g : ℝ³) (hee : ⟪e, e⟫ = 1) (he'e' : ⟪e', e'⟫ = 1) (hee' : ⟪e, e'⟫ = 0)
    (hff : ⟪f, f⟫ = 1) (hgg : ⟪g, g⟫ = 1) (hfg : ⟪f, g⟫ = 0)
    (a b m w : ℝ)
    (hbox : ∀ z ∈ V, a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + m ∧ b ≤ ⟪e', z⟫ ∧ ⟪e', z⟫ ≤ b + w)
    (p q u v : ℝ³) (hp : HullComb V p) (hq : HullComb V q) (hu : HullComb V u) (hv : HullComb V v)
    (D x₁ x₂ h₁ h₂ : ℝ)
    (hqf : ⟪f, q - p⟫ = D) (hqg : ⟪g, q - p⟫ = 0)
    (huf : ⟪f, u - p⟫ = x₁) (hug : ⟪g, u - p⟫ = h₁)
    (hvf : ⟪f, v - p⟫ = x₂) (hvg : ⟪g, v - p⟫ = -h₂)
    (hD₀ : 0 ≤ D) (hH₀ : 0 ≤ h₁ + h₂)
    (h : w * (D + |x₁ - x₂|) < (h₁ + h₂) * (D - m)) :
    IsRupert V := by
  have hne : V.Nonempty := by
    have := hsol.mono interior_subset
    simpa using (convexHull_nonempty_iff.1 this)
  obtain ⟨z₀, hz₀⟩ := hne
  have hm : 0 ≤ m := by have := hbox z₀ hz₀; linarith [this.1, this.2.1]
  have hw : 0 ≤ w := by have := hbox z₀ hz₀; linarith [this.2.2.1, this.2.2.2]
  set δ := |x₁ - x₂| with hδ
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hprod : 0 < (h₁ + h₂) * (D - m) := lt_of_le_of_lt (mul_nonneg hw (by linarith)) h
  have hH : 0 < h₁ + h₂ := by
    rcases eq_or_lt_of_le hH₀ with h0 | h0
    · rw [← h0, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
    · exact h0
  have hDm : 0 < D - m := pos_of_mul_pos_right hprod hH.le
  have hD : 0 < D := by linarith
  have hDδ : 0 < D + δ := by linarith
  have hlt : w / (h₁ + h₂) < (D - m) / (D + δ) := by
    rw [div_lt_div_iff₀ hH hDδ]; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between hlt
  have hs0 : 0 < s := lt_of_le_of_lt (div_nonneg hw hH.le) hs1
  have hsH : w < s * (h₁ + h₂) := (div_lt_iff₀ hH).1 hs1
  have hsD : s * (D + δ) < D - m := (lt_div_iff₀ hDδ).1 hs2
  have hs_lt : s < 1 := by
    have : (D - m) / (D + δ) ≤ 1 := (div_le_one hDδ).2 (by linarith)
    linarith
  set M := max x₁ x₂ with hM
  set N := min x₁ x₂ with hN
  have hMN : M - N = δ := max_sub_min_eq_abs' x₁ x₂
  have key : ∀ r : ℝ³, HullComb V r → ∀ x : ℝ, ⟪f, r - p⟫ = x → ∀ X : ℝ, s * x ≤ X →
      X - s * x ≤ D * (1 - s) → ∀ y : ℝ, ⟪g, r - p⟫ = y →
      ∃ P, HullComb V P ∧ ⟪f, P⟫ = ⟪f, p⟫ + X ∧ ⟪g, P⟫ = ⟪g, p⟫ + s * y := by
    intro r hr x hx X h1 h2 y hy
    set β := (X - s * x) / D with hβ
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hD.le
    have hβ1 : β ≤ 1 - s := by rw [hβ, div_le_iff₀ hD]; linarith
    have hβD : β * D = X - s * x := by rw [hβ]; field_simp
    refine ⟨(1 - s - β) • p + β • q + s • r,
      hullComb_three hp hq hr (by linarith) hβ0 hs0.le (by ring), ?_, ?_⟩
    · rw [inner_sub_right] at hqf hx
      simp only [inner_add_right, real_inner_smul_right]
      linear_combination β * hqf + s * hx + hβD
    · rw [inner_sub_right] at hqg hy
      simp only [inner_add_right, real_inner_smul_right]
      linear_combination β * hqg + s * hy
  have hx1M : x₁ ≤ M := le_max_left _ _
  have hx2M : x₂ ≤ M := le_max_right _ _
  have hNx1 : N ≤ x₁ := min_le_left _ _
  have hNx2 : N ≤ x₂ := min_le_right _ _
  refine isRupert_of_hull_rectangle V hsol e e' f g hee he'e' hee' hff hgg hfg a b m w
    (⟪f, p⟫ + s * M) (⟪g, p⟫ - s * h₂) (D - s * (D + δ)) (s * (h₁ + h₂))
    (by linarith) hsH hbox ?_
  intro σ τ hσ hτ
  set X := s * M + σ * (D - s * (D + δ)) with hX
  have hσ' : 0 ≤ σ ∧ σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlen : 0 ≤ D - s * (D + δ) := by linarith
  have hXlo : s * M ≤ X := by rw [hX]; linarith [mul_nonneg hσ'.1 hlen]
  have hXhi : X ≤ D - s * (D - N) := by
    have h1 := mul_le_mul_of_nonneg_right hσ'.2 hlen
    have h2 : s * (D + δ) = s * D + s * M - s * N := by rw [← hMN]; ring
    have h3 : s * (D - N) = s * D - s * N := by ring
    rw [hX]; linarith
  have hgoal : ∀ x : ℝ, x ≤ M → N ≤ x → s * x ≤ X ∧ X - s * x ≤ D * (1 - s) := by
    intro x h1 h2
    have e1 := mul_le_mul_of_nonneg_left h1 hs0.le
    have e2 := mul_le_mul_of_nonneg_left h2 hs0.le
    exact ⟨by linarith, by linarith⟩
  rcases hτ with rfl | rfl
  · obtain ⟨c1, c2⟩ := hgoal x₂ hx2M hNx2
    obtain ⟨P, hP, e1, e2⟩ := key v hv x₂ hvf X c1 c2 (-h₂) hvg
    exact ⟨P, hP, by rw [e1, hX]; ring, by rw [e2]; ring⟩
  · obtain ⟨c1, c2⟩ := hgoal x₁ hx1M hNx1
    obtain ⟨P, hP, e1, e2⟩ := key u hu x₁ huf X c1 c2 h₁ hug
    exact ⟨P, hP, by rw [e1, hX]; ring, by rw [e2]; ring⟩

/-! ## The face-on view -/

/-- A frame `f`, `g`, `n` with `f` along the shadow of `d`. -/
theorem exists_shadow_frame (n d : ℝ³) (hn : ⟪n, n⟫ = 1) (D : ℝ) (hD : 0 < D)
    (hd : ‖d‖ ^ 2 - ⟪n, d⟫ ^ 2 = D ^ 2) :
    ∃ f g : ℝ³, ⟪f, f⟫ = 1 ∧ ⟪g, g⟫ = 1 ∧ ⟪f, g⟫ = 0 ∧ ⟪f, n⟫ = 0 ∧ ⟪g, n⟫ = 0 ∧
      ⟪f, d⟫ = D ∧ ⟪g, d⟫ = 0 ∧
      (∀ z, ⟪f, z⟫ = (⟪d, z⟫ - ⟪n, d⟫ * ⟪n, z⟫) / D) ∧
      (∀ z, ⟪g, z⟫ = ⟪cross n d, z⟫ / D) ∧
      ∀ z, ⟪f, z⟫ ^ 2 + ⟪g, z⟫ ^ 2 = ‖z‖ ^ 2 - ⟪n, z⟫ ^ 2 := by
  have hdd : ⟪d, d⟫ - ⟪n, d⟫ ^ 2 = D ^ 2 := by rw [real_inner_self_eq_norm_sq]; exact hd
  set k := ⟪n, d⟫ with hk
  set f : ℝ³ := D⁻¹ • (d - k • n) with hf
  set g : ℝ³ := D⁻¹ • cross n d with hg
  have hfz : ∀ z, ⟪f, z⟫ = (⟪d, z⟫ - k * ⟪n, z⟫) / D := by
    intro z
    rw [hf, real_inner_smul_left, inner_sub_left, real_inner_smul_left]; ring
  have hgz : ∀ z, ⟪g, z⟫ = ⟪cross n d, z⟫ / D := by
    intro z; rw [hg, real_inner_smul_left]; ring
  have hcn : ⟪cross n d, n⟫ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
    simp; ring
  have hcd : ⟪cross n d, d⟫ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
    simp; ring
  have hcc : ⟪cross n d, cross n d⟫ = ⟪n, n⟫ * ⟪d, d⟫ - ⟪n, d⟫ ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross]
    simp; ring
  have hfn : ⟪f, n⟫ = 0 := by rw [hfz, real_inner_comm n d, ← hk, hn]; ring
  have hgn : ⟪g, n⟫ = 0 := by rw [hgz, hcn, zero_div]
  have hfd : ⟪f, d⟫ = D := by
    rw [hfz, ← hk, show ⟪d, d⟫ - k * k = D ^ 2 by rw [← hdd]; ring]; field_simp
  have hgd : ⟪g, d⟫ = 0 := by rw [hgz, hcd, zero_div]
  have hff : ⟪f, f⟫ = 1 := by
    have e : ⟪f, f⟫ = (⟪d, f⟫ - k * ⟪n, f⟫) / D := hfz f
    rw [real_inner_comm f d, real_inner_comm f n, hfd, hfn, mul_zero, sub_zero,
      div_self hD.ne'] at e
    exact e
  have hgg : ⟪g, g⟫ = 1 := by
    rw [hg, real_inner_smul_left, real_inner_smul_right, hcc, hn, ← hk, one_mul, hdd]
    field_simp
  have hfg : ⟪f, g⟫ = 0 := by
    rw [hfz, hg, real_inner_smul_right, real_inner_smul_right, real_inner_comm (cross n d) d,
      real_inner_comm (cross n d) n, hcd, hcn]
    ring
  refine ⟨f, g, hff, hgg, hfg, hfn, hgn, hfd, hgd, hfz, hgz, fun z => ?_⟩
  have hon : Orthonormal ℝ ![f, g, n] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hff, hgg, hn, hfg, hfn, hgn, real_inner_comm f g, real_inner_comm f n,
        real_inner_comm g n, -inner_self_eq_norm_sq_to_K]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![f, g, n]) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have := (OrthonormalBasis.mk hon hsp).sum_sq_inner_right z
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  linarith

/-- **Flat solids, for the pair at hand.**  All vertices are within `w` in the direction `n` and
within `m` in the direction `e` across `n`.  `D` is the length of the shadow of `q - p`.  Up to the
factor `D`, `X z` is the foot and `Y z` the height of the shadow of `z` over the line `pq`.  If
`v` is not higher than `u` and
`w (D² + |X u - X v|) < (Y u - Y v) (D - m)`, the solid is Rupert. -/
theorem isRupert_of_plate_pair (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (n e : ℝ³) (hn : ⟪n, n⟫ = 1) (hee : ⟪e, e⟫ = 1) (hen : ⟪e, n⟫ = 0)
    (a c m w : ℝ) (hbe : ∀ z ∈ V, a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + m)
    (hbn : ∀ z ∈ V, c ≤ ⟪n, z⟫ ∧ ⟪n, z⟫ ≤ c + w)
    (p q u v : ℝ³) (hp : p ∈ V) (hq : q ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (D : ℝ) (hD : 0 < D) (hpq : ‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2 = D ^ 2)
    (X Y : ℝ³ → ℝ) (hX : ∀ z, X z = ⟪q - p, z - p⟫ - ⟪n, q - p⟫ * ⟪n, z - p⟫)
    (hY : ∀ z, Y z = ⟪cross n (q - p), z - p⟫)
    (hY₀ : Y v ≤ Y u)
    (h : w * (D ^ 2 + |X u - X v|) < (Y u - Y v) * (D - m)) :
    IsRupert V := by
  obtain ⟨f, g, hff, hgg, hfg, -, -, hfd, hgd, hfz, hgz, -⟩ :=
    exists_shadow_frame n (q - p) hn D hD hpq
  have hfX : ∀ z, ⟪f, z - p⟫ = X z / D := fun z => by rw [hfz, hX]
  have hgY : ∀ z, ⟪g, z - p⟫ = Y z / D := fun z => by rw [hgz, hY]
  refine isRupert_of_two_triangles V hsol e n f g hee hn hen hff hgg hfg a c m w
    (fun z hz => ⟨(hbe z hz).1, (hbe z hz).2, (hbn z hz).1, (hbn z hz).2⟩)
    p q u v (hullComb_of_mem hp) (hullComb_of_mem hq) (hullComb_of_mem hu) (hullComb_of_mem hv)
    D (X u / D) (X v / D) (Y u / D) (-(Y v / D)) hfd hgd (hfX u) (hgY u) (hfX v)
    (by rw [hgY, neg_neg]) hD.le (by
      rw [← sub_eq_add_neg, ← sub_div]; exact div_nonneg (sub_nonneg.2 hY₀) hD.le) ?_
  have e1 : w * (D + |X u / D - X v / D|) = w * (D ^ 2 + |X u - X v|) / D := by
    rw [← sub_div, abs_div, abs_of_pos hD]; field_simp
  have e2 : (Y u / D + -(Y v / D)) * (D - m) = (Y u - Y v) * (D - m) / D := by ring
  rw [e1, e2]
  exact (div_lt_div_iff_of_pos_right hD).2 h

/-- **Flat solids are Rupert.**  The solid is within `w` in the direction `n`.  Its shadow along `n`
has diameter `D`, has width `m` in the direction `e`, and width at least `m` in every direction.  If
`w < m (D - m) / (D + √(D² - m²))`, the solid is Rupert. -/
theorem isRupert_of_plate (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (n e : ℝ³) (hn : ⟪n, n⟫ = 1) (hee : ⟪e, e⟫ = 1) (hen : ⟪e, n⟫ = 0)
    (a c m w D : ℝ) (hbe : ∀ z ∈ V, a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + m)
    (hbn : ∀ z ∈ V, c ≤ ⟪n, z⟫ ∧ ⟪n, z⟫ ≤ c + w)
    (p q : ℝ³) (hp : p ∈ V) (hq : q ∈ V) (hD : 0 ≤ D)
    (hpq : ‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2 = D ^ 2)
    (hdiam : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ^ 2 - ⟪n, y - z⟫ ^ 2 ≤ D ^ 2)
    (hleast : ∀ g : ℝ³, ⟪g, g⟫ = 1 → ⟪g, n⟫ = 0 → ∃ y ∈ V, ∃ z ∈ V, m ≤ ⟪g, y - z⟫)
    (h : w < m * (D - m) / (D + Real.sqrt (D ^ 2 - m ^ 2))) :
    IsRupert V := by
  have hm : 0 ≤ m := by have := hbe p hp; linarith [this.1, this.2]
  have hw : 0 ≤ w := by have := hbn p hp; linarith [this.1, this.2]
  set r := Real.sqrt (D ^ 2 - m ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hfr : 0 < m * (D - m) / (D + r) := lt_of_le_of_lt hw h
  have hDr : 0 < D + r := by
    rcases eq_or_lt_of_le (add_nonneg hD hr0) with h0 | h0
    · rw [← h0, div_zero] at hfr; exact absurd hfr (lt_irrefl 0)
    · exact h0
  have hmD : 0 < m * (D - m) := (div_pos_iff_of_pos_right hDr).1 hfr
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le hm with h0 | h0
    · rw [← h0, zero_mul] at hmD; exact absurd hmD (lt_irrefl 0)
    · exact h0
  have hDm : 0 < D - m := pos_of_mul_pos_right hmD hm
  have hD' : 0 < D := by linarith
  obtain ⟨f, g, hff, hgg, hfg, -, hgn, hfd, hgd, -, -, hpar⟩ :=
    exists_shadow_frame n (q - p) hn D hD' hpq
  obtain ⟨u, hu, humax⟩ := V.exists_max_image (fun z => ⟪g, z⟫) ⟨p, hp⟩
  obtain ⟨v, hv, hvmin⟩ := V.exists_min_image (fun z => ⟪g, z⟫) ⟨p, hp⟩
  have hHm : m ≤ ⟪g, u - p⟫ - ⟪g, v - p⟫ := by
    obtain ⟨y, hy, z, hz, hyz⟩ := hleast g hgg hgn
    have h1 := humax y hy
    have h2 := hvmin z hz
    simp only [inner_sub_right] at hyz h1 h2 ⊢
    linarith
  have hshadow : ∀ y ∈ V, ∀ z ∈ V, ⟪f, y - z⟫ ^ 2 + ⟪g, y - z⟫ ^ 2 ≤ D ^ 2 :=
    fun y hy z hz => (hpar _).le.trans (hdiam y hy z hz)
  refine isRupert_of_two_triangles V hsol e n f g hee hn hen hff hgg hfg a c m w
    (fun z hz => ⟨(hbe z hz).1, (hbe z hz).2, (hbn z hz).1, (hbn z hz).2⟩)
    p q u v (hullComb_of_mem hp) (hullComb_of_mem hq) (hullComb_of_mem hu) (hullComb_of_mem hv)
    D ⟪f, u - p⟫ ⟪f, v - p⟫ ⟪g, u - p⟫ (-⟪g, v - p⟫) hfd hgd rfl rfl rfl (neg_neg _).symm
    hD ?_ ?_
  · rw [← sub_eq_add_neg]; exact hm.trans hHm
  · have huv := hshadow u hu v hv
    have e : u - v = (u - p) - (v - p) := by abel
    rw [e, inner_sub_right f (u - p) (v - p), inner_sub_right g (u - p) (v - p)] at huv
    have hδ : |⟪f, u - p⟫ - ⟪f, v - p⟫| ≤ r := by
      rw [hr]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      nlinarith [mul_le_mul hHm hHm hm (hm.trans hHm)]
    calc w * (D + |⟪f, u - p⟫ - ⟪f, v - p⟫|) ≤ w * (D + r) :=
          mul_le_mul_of_nonneg_left (by linarith) hw
      _ < m * (D - m) := (lt_div_iff₀ hDr).1 h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [← sub_eq_add_neg]; exact hHm) hDm.le

/-! ## A mirror, long along its normal -/

/-- **A pillar with a mirror.**  The reflection `z ↦ z - 2 (⟪n, z⟫ - c) n` keeps the vertices.  The
vertices are within `m` and `E` in the orthonormal directions `e`, `e'`.  `D` is the length of the
shadow along `n` of `q - p`, and the vertex `u` is at height `l` over the mirror, anywhere.
If `E D < 2 l (D - m)`, the solid is Rupert. -/
theorem isRupert_of_mirror_pillar (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (n e e' : ℝ³) (hn : ⟪n, n⟫ = 1) (hee : ⟪e, e⟫ = 1) (he'e' : ⟪e', e'⟫ = 1)
    (hee' : ⟪e, e'⟫ = 0)
    (c : ℝ) (hmirror : ∀ z ∈ V, z - (2 * (⟪n, z⟫ - c)) • n ∈ V)
    (a b m E : ℝ)
    (hbox : ∀ z ∈ V, a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + m ∧ b ≤ ⟪e', z⟫ ∧ ⟪e', z⟫ ≤ b + E)
    (p q u : ℝ³) (hp : p ∈ V) (hq : q ∈ V) (hu : u ∈ V)
    (D : ℝ) (hD : 0 < D) (hpq : ‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2 = D ^ 2)
    (l : ℝ) (hl : l = ⟪n, u⟫ - c) (hl0 : 0 ≤ l)
    (h : E * D < 2 * l * (D - m)) :
    IsRupert V := by
  obtain ⟨f, g, hff, -, -, hfn, -, hfd, -, -, -, -⟩ :=
    exists_shadow_frame n (q - p) hn D hD hpq
  -- the points of the mirror under `p` and `q`
  have hmid : ∀ z ∈ V, HullComb V (z - (⟪n, z⟫ - c) • n) := by
    intro z hz
    have h3 := hullComb_three (hullComb_of_mem hz) (hullComb_of_mem (hmirror z hz))
      (hullComb_of_mem hz) (a := 1 / 2) (b := 1 / 2) (c := 0) (by norm_num) (by norm_num) le_rfl
      (by norm_num)
    have e : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (z - (2 * (⟪n, z⟫ - c)) • n) + (0 : ℝ) • z
        = z - (⟪n, z⟫ - c) • n := by module
    rwa [e] at h3
  have hnf : ⟪n, f⟫ = 0 := by rw [real_inner_comm, hfn]
  set p' := p - (⟪n, p⟫ - c) • n with hp'
  set q' := q - (⟪n, q⟫ - c) • n with hq'
  set u' := u - (2 * (⟪n, u⟫ - c)) • n with hu'
  obtain ⟨x, hfoot⟩ : ∃ x, ⟪f, u - p⟫ = x := ⟨_, rfl⟩
  have hqp : ⟪f, q' - p'⟫ = D := by
    rw [← hfd, hp', hq']
    simp only [inner_sub_right, real_inner_smul_right, hfn]; ring
  have hqn : ⟪n, q' - p'⟫ = 0 := by
    rw [hp', hq']
    simp only [inner_sub_right, real_inner_smul_right, hn]; ring
  have huf : ⟪f, u - p'⟫ = x := by
    rw [← hfoot, hp']
    simp only [inner_sub_right, real_inner_smul_right, hfn]; ring
  have hun : ⟪n, u - p'⟫ = l := by
    rw [hl, hp']
    simp only [inner_sub_right, real_inner_smul_right, hn]; ring
  have hvf : ⟪f, u' - p'⟫ = x := by
    rw [← hfoot, hp', hu']
    simp only [inner_sub_right, real_inner_smul_right, hfn]; ring
  have hvn : ⟪n, u' - p'⟫ = -l := by
    rw [hl, hp', hu']
    simp only [inner_sub_right, real_inner_smul_right, hn]; ring
  refine isRupert_of_two_triangles V hsol e e' f n hee he'e' hee' hff hn hfn a b m E hbox
    p' q' u u' (hmid p hp) (hmid q hq) (hullComb_of_mem hu) (hullComb_of_mem (hmirror u hu))
    D x x l l hqp hqn huf hun hvf hvn hD.le (add_nonneg hl0 hl0) ?_
  rw [sub_self, abs_zero, add_zero, ← two_mul]
  exact h

/-! ## The least width of a few points in the plane -/

/-- Among `k` points of the plane with diameter at most `D` there is a direction of width at most
`D cos β`, for every `β < π / (2 k)`. -/
theorem exists_width_le_mul_cos (P : Finset (ℝ × ℝ)) (hP : P.Nonempty) (k : ℕ) (hk : P.card ≤ k)
    (D β : ℝ) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hkβ : 2 * k * β < Real.pi)
    (hdiam : ∀ y ∈ P, ∀ z ∈ P, (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 ≤ D ^ 2) :
    ∃ φ : ℝ, ∀ y ∈ P, ∀ z ∈ P,
      (y.1 - z.1) * Real.cos φ + (y.2 - z.2) * Real.sin φ ≤ D * Real.cos β := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (card_pos.2 hP) hk
  have hβ2 : β ≤ Real.pi / 2 := by nlinarith
  set h : ℝ × ℝ → ℝ → ℝ := fun y θ => y.1 * Real.cos θ + y.2 * Real.sin θ with hh
  -- `y` is the right end of a side of the outline with the outer normal `θ`
  set Tie : ℝ × ℝ → ℝ → Prop := fun y θ => (∀ z ∈ P, h z θ ≤ h y θ) ∧
    ∃ z ∈ P, ∃ t : ℝ, 0 < t ∧ z.1 = y.1 + t * Real.sin θ ∧ z.2 = y.2 - t * Real.cos θ with hTie
  have huniq : ∀ y ∈ P, ∀ θ₁ θ₂, Tie y θ₁ → Tie y θ₂ → Real.sin (θ₁ - θ₂) = 0 := by
    intro y _ θ₁ θ₂ ⟨m1, z1, hz1, t1, ht1, a1, b1⟩ ⟨m2, z2, hz2, t2, ht2, a2, b2⟩
    have i1 := m2 z1 hz1
    have i2 := m1 z2 hz2
    simp only [hh, a1, b1] at i1
    simp only [hh, a2, b2] at i2
    have j1 : t1 * Real.sin (θ₁ - θ₂) ≤ 0 := by rw [Real.sin_sub]; linarith
    have j2 : t2 * (-Real.sin (θ₁ - θ₂)) ≤ 0 := by rw [Real.sin_sub]; linarith
    have k1 : Real.sin (θ₁ - θ₂) ≤ 0 := by
      by_contra hc; exact absurd (mul_pos ht1 (not_le.1 hc)) (not_lt.2 j1)
    have k2 : -Real.sin (θ₁ - θ₂) ≤ 0 := by
      by_contra hc; exact absurd (mul_pos ht2 (not_le.1 hc)) (not_lt.2 j2)
    linarith
  set c : ℝ × ℝ → ℝ := fun y => if hy : ∃ θ, Tie y θ then hy.choose else 0 with hc
  have hsum : ∑ _y ∈ P, 2 * β < Real.pi := by
    rw [sum_const, nsmul_eq_mul]
    have : (P.card : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨φ, hφ⟩ := FlatSolids.exists_angle P c (fun _ => β) (fun _ _ => hβ) hsum
  have hnotie : ∀ y ∈ P, ∀ θ, |θ - φ| ≤ β → ∀ n : ℤ, ¬ Tie y (θ + n * Real.pi) := by
    intro y hy θ hθ n hT
    have hex : ∃ θ, Tie y θ := ⟨_, hT⟩
    have hcy : c y = hex.choose := by simp only [hc, dite_eq_left hex]
    have h0 := huniq y hy _ _ hT hex.choose_spec
    rw [← hcy] at h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    have e : φ - c y = (φ - θ) + ((m - n : ℤ) : ℝ) * Real.pi := by
      push_cast; linear_combination -hm
    have h1 := hφ y hy
    rw [e, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul] at h1
    have h2 : |φ - θ| ≤ β := by rwa [abs_sub_comm]
    have h3 : |Real.sin (φ - θ)| ≤ Real.sin β := by
      obtain ⟨l, r⟩ := abs_le.1 h2
      rw [abs_le, ← Real.sin_neg]
      constructor
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) l
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hβ2 r
    exact absurd h1 (not_lt.2 h3)
  -- the highest point stays the same on the whole arc
  have hconst : ∀ n : ℤ, ∃ y ∈ P, ∀ θ, |θ - φ| ≤ β →
      ∀ z ∈ P, h z (θ + n * Real.pi) ≤ h y (θ + n * Real.pi) := by
    intro n
    obtain ⟨y, hy, hmax⟩ := P.exists_max_image (fun z => h z (φ + n * Real.pi)) hP
    refine ⟨y, hy, fun θ₁ hθ₁ z hz => ?_⟩
    by_contra hlt
    push Not at hlt
    have hne : (P.erase y).Nonempty :=
      ⟨z, mem_erase.2 ⟨fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hz⟩⟩
    set G : ℝ → ℝ := fun θ => (P.erase y).sup' hne
      (fun z => h z (θ + n * Real.pi) - h y (θ + n * Real.pi)) with hG
    have hGc : Continuous G := by
      refine Continuous.finset_sup'_apply hne fun i _ => ?_
      simp only [hh]; fun_prop
    have hmaxeq : ∀ θ, |θ - φ| ≤ β → ∀ y₁ ∈ P, ∀ y₂ ∈ P, y₁ ≠ y₂ →
        (∀ z ∈ P, h z (θ + n * Real.pi) ≤ h y₁ (θ + n * Real.pi)) →
        h y₂ (θ + n * Real.pi) = h y₁ (θ + n * Real.pi) → False := by
      intro θ hθ y₁ h₁ y₂ h₂ hne12 hm1 heq
      set ψ := θ + n * Real.pi with hψ
      set t := (y₂.1 - y₁.1) * Real.sin ψ - (y₂.2 - y₁.2) * Real.cos ψ with ht
      simp only [hh] at heq
      have hsc := Real.sin_sq_add_cos_sq ψ
      have e1 : y₂.1 = y₁.1 + t * Real.sin ψ := by
        rw [ht]; linear_combination (-(y₂.1 - y₁.1)) * hsc + Real.cos ψ * heq
      have e2 : y₂.2 = y₁.2 - t * Real.cos ψ := by
        rw [ht]; linear_combination (-(y₂.2 - y₁.2)) * hsc + Real.sin ψ * heq
      rcases lt_trichotomy t 0 with h0 | h0 | h0
      · refine hnotie y₂ h₂ θ hθ n ⟨fun z hz => ?_, y₁, h₁, -t, by linarith, ?_, ?_⟩
        · rw [← hψ]; exact (hm1 z hz).trans (le_of_eq (by simp only [hh]; exact heq.symm))
        · rw [← hψ]; linear_combination -e1
        · rw [← hψ]; linear_combination -e2
      · rw [h0, zero_mul, add_zero] at e1
        rw [h0, zero_mul, sub_zero] at e2
        exact hne12 (Prod.ext e1.symm e2.symm)
      · exact hnotie y₁ h₁ θ hθ n ⟨hm1, y₂, h₂, t, h0, e1, e2⟩
    have hG0 : G φ < 0 := by
      rw [hG]
      refine (sup'_lt_iff hne).2 fun w hw => ?_
      obtain ⟨hwy, hwP⟩ := mem_erase.1 hw
      have h1 := hmax w hwP
      rcases eq_or_lt_of_le h1 with he | hl
      · exact (hmaxeq φ (by simpa using hβ) y hy w hwP (Ne.symm hwy) hmax he).elim
      · exact sub_neg.2 hl
    have hG1 : 0 < G θ₁ := by
      have hzy : z ∈ P.erase y :=
        mem_erase.2 ⟨fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hz⟩
      exact lt_of_lt_of_le (sub_pos.2 hlt)
        (le_sup' (fun z => h z (θ₁ + n * Real.pi) - h y (θ₁ + n * Real.pi)) hzy)
    obtain ⟨θ, hθ, h0⟩ := intermediate_value_uIcc (a := φ) (b := θ₁) hGc.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨hG0.le, hG1.le⟩))
    have hθβ : |θ - φ| ≤ β := (Set.abs_sub_left_of_mem_uIcc hθ).trans hθ₁
    obtain ⟨w, hw, hwe⟩ := exists_mem_eq_sup' hne
      (fun z => h z (θ + n * Real.pi) - h y (θ + n * Real.pi))
    obtain ⟨hwy, hwP⟩ := mem_erase.1 hw
    refine hmaxeq θ hθβ y hy w hwP (Ne.symm hwy) (fun z hz => ?_) ?_
    · by_cases hzy : z = y
      · rw [hzy]
      · have : h z (θ + n * Real.pi) - h y (θ + n * Real.pi) ≤ G θ :=
          le_sup' (fun z => h z (θ + n * Real.pi) - h y (θ + n * Real.pi)) (mem_erase.2 ⟨hzy, hz⟩)
        linarith
    · have : G θ = h w (θ + n * Real.pi) - h y (θ + n * Real.pi) := hwe
      linarith
  obtain ⟨y, hy, hymax⟩ := hconst 0
  obtain ⟨z, hz, hzmax⟩ := hconst 1
  have hbound : ∀ θ, |θ - φ| ≤ β →
      (y.1 - z.1) * Real.cos θ + (y.2 - z.2) * Real.sin θ ≤ D * Real.cos β →
      ∀ y' ∈ P, ∀ z' ∈ P,
        (y'.1 - z'.1) * Real.cos θ + (y'.2 - z'.2) * Real.sin θ ≤ D * Real.cos β := by
    intro θ hθ hw y' hy' z' hz'
    have h1 := hymax θ hθ y' hy'
    have h2 := hzmax θ hθ z' hz'
    simp only [hh, Int.cast_zero, zero_mul, add_zero] at h1
    simp only [hh, Int.cast_one, one_mul, Real.cos_add_pi, Real.sin_add_pi] at h2
    linarith
  set U := (y.1 - z.1) * Real.cos φ + (y.2 - z.2) * Real.sin φ with hU
  set W := (y.1 - z.1) * Real.sin φ - (y.2 - z.2) * Real.cos φ with hW
  have hUD : U ≤ D := by
    have h1 := hdiam y hy z hz
    have h2 : U ^ 2 + W ^ 2 = (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 := by
      rw [hU, hW]
      linear_combination ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) * Real.sin_sq_add_cos_sq φ
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg W]) hD
  have hcos : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hβ2
  have hUc := mul_le_mul_of_nonneg_right hUD hcos
  have hsin : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ (by linarith [Real.pi_pos])
  rcases le_total 0 W with hW0 | hW0
  · have hθ : |φ + β - φ| ≤ β := by rw [add_sub_cancel_left, abs_of_nonneg hβ]
    refine ⟨φ + β, hbound _ hθ ?_⟩
    have e : (y.1 - z.1) * Real.cos (φ + β) + (y.2 - z.2) * Real.sin (φ + β)
        = U * Real.cos β - W * Real.sin β := by
      rw [Real.cos_add, Real.sin_add, hU, hW]; ring
    rw [e]; linarith [mul_nonneg hW0 hsin]
  · have hθ : |φ - β - φ| ≤ β := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hβ]
    refine ⟨φ - β, hbound _ hθ ?_⟩
    have e : (y.1 - z.1) * Real.cos (φ - β) + (y.2 - z.2) * Real.sin (φ - β)
        = U * Real.cos β + W * Real.sin β := by
      rw [Real.cos_sub, Real.sin_sub, hU, hW]; ring
    rw [e]; linarith [mul_nonpos_of_nonpos_of_nonneg hW0 hsin]

/-! ## Flat solids with few points in the shadow -/

/-- The inequality behind the constants, from two polynomial inequalities. -/
theorem plate_bound (ε s : ℝ) (hε : 0 < ε) (hs : 0 < s) (hR : 0 < s * (1 - s) - ε)
    (hcub : 0 < s * ((1 - s) ^ 2 + ε ^ 2) - 2 * ε * (1 - s)) :
    ε * (1 + Real.sqrt (1 - s ^ 2)) < s * (1 - s) := by
  have hsq : Real.sqrt (1 - s ^ 2) < (s * (1 - s) - ε) / ε := by
    rw [Real.sqrt_lt' (div_pos hR hε), div_pow, lt_div_iff₀ (pow_pos hε 2)]
    have := mul_pos hs hcub
    nlinarith
  rw [lt_div_iff₀ hε] at hsq
  linarith

/-- The inequality for seven points: `s = m / D` is between `0.0417` and `0.975`. -/
theorem plate_seven_bound (s : ℝ) (h0 : 0.0417 ≤ s) (h1 : s ≤ 0.975) :
    0.019905 * (1 + Real.sqrt (1 - s ^ 2)) < s * (1 - s) :=
  plate_bound 0.019905 s (by norm_num) (by linarith)
    (by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]) (by
      rcases le_total s 0.5 with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h),
          mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h)) (show 0 ≤ s by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h),
          mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)) (show 0 ≤ s by linarith)])

/-- The same for five points: `s` is between `0.076` and `0.9517`. -/
theorem plate_five_bound (s : ℝ) (h0 : 0.076 ≤ s) (h1 : s ≤ 0.9517) :
    0.03503 * (1 + Real.sqrt (1 - s ^ 2)) < s * (1 - s) :=
  plate_bound 0.03503 s (by norm_num) (by linarith)
    (by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]) (by
      rcases le_total s 0.5 with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h),
          mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h)) (show 0 ≤ s by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h),
          mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)) (show 0 ≤ s by linarith)])

/-- **Flat solids whose shadow has few points.**  `d` is the diameter.  The solid is within `ρ d` in
the direction `n`, its width is at least `s₀ d` in every direction across `n`, and its vertices have
at most `k` different shadows along `n`.  The other numbers are constants for the proof: `ρ` and `κ`
bound `D / d` from below, `c ≥ cos β` with `β < π / (2 k)` bounds the width over the diameter
for `k` points, and `hb` is the inequality of `isRupert_of_plate` for these. -/
theorem isRupert_of_flat_shadow (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (n : ℝ³) (hn : ⟪n, n⟫ = 1) (d : ℝ) (p₀ q₀ : ℝ³) (hp₀ : p₀ ∈ V) (hq₀ : q₀ ∈ V)
    (hd : ‖q₀ - p₀‖ = d) (hdiam : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ≤ d)
    (k : ℕ) (hk : (V.image fun z => z - ⟪n, z⟫ • n).card ≤ k)
    (ρ κ ε s₀ c β : ℝ) (hρ : 0 ≤ ρ) (hκ : 0 < κ) (hρκ : κ ^ 2 + ρ ^ 2 ≤ 1) (hρε : ρ ≤ ε * κ)
    (hs₀ : 0 < s₀) (hβ : 0 ≤ β) (hkβ : 2 * k * β < Real.pi)
    (hcos : Real.cos β ≤ c)
    (hb : ∀ s, s₀ ≤ s → s ≤ c → ε * (1 + Real.sqrt (1 - s ^ 2)) < s * (1 - s))
    (hflat : ∀ y ∈ V, ∀ z ∈ V, ⟪n, y - z⟫ ≤ ρ * d)
    (hacross : ∀ g : ℝ³, ⟪g, g⟫ = 1 → ⟪g, n⟫ = 0 →
      ∃ y ∈ V, ∃ z ∈ V, s₀ * d ≤ ⟪g, y - z⟫) :
    IsRupert V := by
  have hd0 : 0 < d := by
    rcases eq_or_lt_of_le (hd ▸ norm_nonneg (q₀ - p₀)) with h0 | h0
    · exfalso
      refine MinimalityExtra.FlatRupert.not_collinear_of_interior_nonempty V hsol ?_
      have : (V : Set ℝ³) ⊆ {p₀} := by
        intro z hz
        have := hdiam z hz p₀ hp₀
        rw [← h0] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      exact (collinear_singleton ℝ p₀).subset this
    · exact h0
  -- the diameter of the shadow
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := (V ×ˢ V).exists_max_image
    (fun x => ‖x.2 - x.1‖ ^ 2 - ⟪n, x.2 - x.1⟫ ^ 2) ⟨(p₀, q₀), mk_mem_product hp₀ hq₀⟩
  obtain ⟨hp, hq⟩ := mem_product.1 hpq
  have habs : ∀ y ∈ V, ∀ z ∈ V, ⟪n, y - z⟫ ^ 2 ≤ (ρ * d) ^ 2 := by
    intro y hy z hz
    have h1 := hflat y hy z hz
    have h2 := hflat z hz y hy
    rw [← neg_sub y z, inner_neg_right] at h2
    exact sq_le_sq' (by linarith) h1
  have hbig : d ^ 2 - (ρ * d) ^ 2 ≤ ‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2 := by
    have h1 := hmax (p₀, q₀) (mk_mem_product hp₀ hq₀)
    simp only [hd] at h1
    linarith [habs q₀ hq₀ p₀ hp₀]
  have hsmall : ‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2 ≤ d ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hdiam q hq p hp) 2
    nlinarith [sq_nonneg ⟪n, q - p⟫]
  set D := Real.sqrt (‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2) with hDdef
  have hd2 : (κ * d) ^ 2 ≤ d ^ 2 - (ρ * d) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hρκ (sq_nonneg d)]
  have hDsq : ‖q - p‖ ^ 2 - ⟪n, q - p⟫ ^ 2 = D ^ 2 := by
    rw [hDdef, Real.sq_sqrt]; linarith [sq_nonneg (κ * d)]
  have hDlo : κ * d ≤ D := by
    rw [hDdef]; exact Real.le_sqrt_of_sq_le (hd2.trans hbig)
  have hDhi : D ≤ d := by
    rw [hDdef]; exact (Real.sqrt_le_sqrt hsmall).trans_eq (Real.sqrt_sq hd0.le)
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos hκ hd0) hDlo
  have hdiamD : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ^ 2 - ⟪n, y - z⟫ ^ 2 ≤ D ^ 2 := by
    intro y hy z hz
    rw [← hDsq]
    exact hmax (z, y) (mk_mem_product hz hy)
  -- the direction of least width across `n`
  obtain ⟨f, g, hff, hgg, hfg, hfn, hgn, -, -, -, -, hpar⟩ :=
    exists_shadow_frame n (q - p) hn D hD0 hDsq
  set dir : ℝ → ℝ³ := fun φ => Real.cos φ • f + Real.sin φ • g with hdir
  have hdz : ∀ φ z, ⟪dir φ, z⟫ = ⟪f, z⟫ * Real.cos φ + ⟪g, z⟫ * Real.sin φ := by
    intro φ z
    simp only [hdir, inner_add_left, real_inner_smul_left]; ring
  have hdirn : ∀ φ, ⟪dir φ, n⟫ = 0 := by
    intro φ; rw [hdz, hfn, hgn]; ring
  have hdir1 : ∀ φ, ⟪dir φ, dir φ⟫ = 1 := by
    intro φ
    have e1 : ⟪f, dir φ⟫ = Real.cos φ := by
      rw [real_inner_comm, hdz, hff, real_inner_comm f g, hfg]; ring
    have e2 : ⟪g, dir φ⟫ = Real.sin φ := by
      rw [real_inner_comm, hdz, hfg, hgg]; ring
    rw [hdz, e1, e2, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq φ
  have hVV : (V ×ˢ V).Nonempty := ⟨(p, p), mk_mem_product hp hp⟩
  set W : ℝ → ℝ := fun φ => (V ×ˢ V).sup' hVV (fun x => ⟪dir φ, x.1 - x.2⟫) with hW
  have hWc : Continuous W := by
    refine Continuous.finset_sup'_apply hVV fun i _ => ?_
    simp only [hdz]; fun_prop
  obtain ⟨φ₁, -, hφ₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
    (Set.nonempty_Icc.2 (by positivity)) hWc.continuousOn
  have hmin : ∀ φ, W φ₁ ≤ W φ := by
    intro φ
    have hper : Function.Periodic W (2 * Real.pi) := by
      intro x
      simp only [hW, hdir, Real.cos_add_two_pi, Real.sin_add_two_pi]
    obtain ⟨y, hy, hye⟩ := hper.exists_mem_Ico₀ (by positivity) φ
    rw [hye]
    exact hφ₁ ⟨hy.1, hy.2.le⟩
  set m := W φ₁ with hm
  have hle : ∀ y ∈ V, ∀ z ∈ V, ⟪dir φ₁, y - z⟫ ≤ m := fun y hy z hz =>
    le_sup' (fun x : ℝ³ × ℝ³ => ⟪dir φ₁, x.1 - x.2⟫) (b := (y, z)) (mk_mem_product hy hz)
  have hmlo : s₀ * d ≤ m := by
    obtain ⟨y, hy, z, hz, h⟩ := hacross _ (hdir1 φ₁) (hdirn φ₁)
    exact h.trans (hle y hy z hz)
  -- `k` points have a direction of width at most `c D`
  have hmhi : m ≤ c * D := by
    classical
    set P := V.image (fun z => (⟪f, z⟫, ⟪g, z⟫)) with hP
    have hPk : P.card ≤ k := by
      have : P = (V.image fun z => z - ⟪n, z⟫ • n).image fun z => (⟪f, z⟫, ⟪g, z⟫) := by
        rw [hP, image_image]
        refine image_congr fun z _ => ?_
        simp only [Function.comp, inner_sub_right, real_inner_smul_right, hfn, hgn, mul_zero,
          sub_zero]
      rw [this]; exact card_image_le.trans hk
    obtain ⟨φ, hφ⟩ := exists_width_le_mul_cos P (Finset.Nonempty.image ⟨p, hp⟩ _) k hPk
      D β hD0.le hβ hkβ (by
        intro y hy z hz
        obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
        obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
        have h1 := hpar (y' - z')
        rw [inner_sub_right, inner_sub_right] at h1
        rw [inner_sub_right n] at h1
        exact h1.le.trans (by rw [← inner_sub_right]; exact hdiamD y' hy' z' hz'))
    refine (hmin φ).trans ((sup'_le hVV _ fun x hx => ?_).trans
      ((mul_le_mul_of_nonneg_left hcos hD0.le).trans_eq (by ring)))
    obtain ⟨hy, hz⟩ := mem_product.1 hx
    have := hφ _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hz)
    rw [hdz, inner_sub_right, inner_sub_right]
    exact this
  -- the box and the slab
  obtain ⟨z₁, hz₁, hz₁min⟩ := V.exists_min_image (fun z => ⟪dir φ₁, z⟫) ⟨p, hp⟩
  obtain ⟨z₂, hz₂, hz₂min⟩ := V.exists_min_image (fun z => ⟪n, z⟫) ⟨p, hp⟩
  refine isRupert_of_plate V hsol n (dir φ₁) hn (hdir1 φ₁) (hdirn φ₁) ⟪dir φ₁, z₁⟫ ⟪n, z₂⟫ m
    (ρ * d) D (fun z hz => ⟨hz₁min z hz, ?_⟩) (fun z hz => ⟨hz₂min z hz, ?_⟩)
    p q hp hq hD0.le hDsq hdiamD (fun k hk1 hkn => ?_) ?_
  · have := hle z hz z₁ hz₁; rw [inner_sub_right] at this; linarith
  · have := hflat z hz z₂ hz₂; rw [inner_sub_right] at this; linarith
  · -- every direction across `n` is some `dir φ`
    have hk2 : ⟪f, k⟫ ^ 2 + ⟪g, k⟫ ^ 2 = 1 := by
      rw [hpar, ← real_inner_self_eq_norm_sq, hk1, real_inner_comm, hkn]; ring
    set z : ℂ := ⟨⟪f, k⟫, ⟪g, k⟫⟩ with hz
    have hz1 : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, hz]
      simp only
      rw [← sq, ← sq, hk2, Real.sqrt_one]
    have hc : Real.cos z.arg = ⟪f, k⟫ := by
      have := Complex.norm_mul_cos_arg z; rwa [hz1, one_mul] at this
    have hs : Real.sin z.arg = ⟪g, k⟫ := by
      have := Complex.norm_mul_sin_arg z; rwa [hz1, one_mul] at this
    have hkdir : k = dir z.arg := by
      have h1 : ⟪k, dir z.arg⟫ = 1 := by
        rw [real_inner_comm, hdz, hc, hs, ← sq, ← sq, hk2]
      exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ)
        (by rw [norm_eq_sqrt_real_inner, hk1, Real.sqrt_one])
        (by rw [norm_eq_sqrt_real_inner, hdir1, Real.sqrt_one])).1 h1
    obtain ⟨x, hx, hxe⟩ := exists_mem_eq_sup' hVV (fun x => ⟪dir z.arg, x.1 - x.2⟫)
    obtain ⟨hy, hz'⟩ := mem_product.1 hx
    refine ⟨x.1, hy, x.2, hz', ?_⟩
    rw [hkdir, ← hxe]
    exact hmin _
  · set r := Real.sqrt (D ^ 2 - m ^ 2) with hr
    set s := m / D with hs
    have hms : m = s * D := by rw [hs]; field_simp
    have hsd : s₀ * D ≤ m := (mul_le_mul_of_nonneg_left hDhi hs₀.le).trans hmlo
    have hs0 : s₀ ≤ s := by rw [hs, le_div_iff₀ hD0]; exact hsd
    have hs1 : s ≤ c := by rw [hs, div_le_iff₀ hD0]; exact hmhi
    have hspos : 0 < s := lt_of_lt_of_le hs₀ hs0
    have hrs : r = D * Real.sqrt (1 - s ^ 2) := by
      rw [hr, hms, show D ^ 2 - (s * D) ^ 2 = D ^ 2 * (1 - s ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD0.le]
    have hbs := hb s hs0 hs1
    set t := Real.sqrt (1 - s ^ 2) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hDr : 0 < D + r := by rw [hrs]; positivity
    rw [lt_div_iff₀ hDr, hrs, hms]
    have hε : 0 ≤ ε := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) hκ
      linarith
    have hw : ρ * d ≤ ε * D := by
      have h1 := mul_le_mul_of_nonneg_right hρε hd0.le
      have h2 := mul_le_mul_of_nonneg_left hDlo hε
      linarith
    calc ρ * d * (D + D * t) ≤ ε * D * (D + D * t) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = D ^ 2 * (ε * (1 + t)) := by ring
      _ < D ^ 2 * (s * (1 - s)) := mul_lt_mul_of_pos_left hbs (by positivity)
      _ = s * D * (D - s * D) := by ring

/-! ## Seven vertices -/

/-- **At most seven vertices, flat and not a needle.**  `d` is the diameter.  If the solid is within
`0.0199 d` in the direction `n`, and its width is at least `0.0417 d` in every direction across `n`,
it is Rupert. -/
theorem isRupert_of_flat_seven (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hV : V.card ≤ 7)
    (n : ℝ³) (hn : ⟪n, n⟫ = 1) (d : ℝ) (p₀ q₀ : ℝ³) (hp₀ : p₀ ∈ V) (hq₀ : q₀ ∈ V)
    (hd : ‖q₀ - p₀‖ = d) (hdiam : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ≤ d)
    (hflat : ∀ y ∈ V, ∀ z ∈ V, ⟪n, y - z⟫ ≤ 0.0199 * d)
    (hacross : ∀ g : ℝ³, ⟪g, g⟫ = 1 → ⟪g, n⟫ = 0 →
      ∃ y ∈ V, ∃ z ∈ V, 0.0417 * d ≤ ⟪g, y - z⟫) :
    IsRupert V := by
  have hcos : Real.cos 0.2242 ≤ 0.975 := by
    have h := Real.cos_bound (x := 0.2242) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 0.2242 by norm_num)] at h
    have := (abs_le.1 h).2
    norm_num at this ⊢
    linarith
  exact isRupert_of_flat_shadow V hsol n hn d p₀ q₀ hp₀ hq₀ hd hdiam 7 (card_image_le.trans hV)
    0.0199 0.9998 0.019905 0.0417 0.975 0.2242 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by have := Real.pi_gt_d4; norm_num; linarith) hcos plate_seven_bound hflat hacross

/-- **Five points in the shadow.**  The same with at most five shadows along `n`, as for seven
vertices and a mirror with normal `n` that exchanges two pairs: within `0.035 d` along `n` and at
least `0.076 d` across. -/
theorem isRupert_of_flat_five (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (n : ℝ³) (hn : ⟪n, n⟫ = 1) (hV : (V.image fun z => z - ⟪n, z⟫ • n).card ≤ 5)
    (d : ℝ) (p₀ q₀ : ℝ³) (hp₀ : p₀ ∈ V) (hq₀ : q₀ ∈ V)
    (hd : ‖q₀ - p₀‖ = d) (hdiam : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ≤ d)
    (hflat : ∀ y ∈ V, ∀ z ∈ V, ⟪n, y - z⟫ ≤ 0.035 * d)
    (hacross : ∀ g : ℝ³, ⟪g, g⟫ = 1 → ⟪g, n⟫ = 0 →
      ∃ y ∈ V, ∃ z ∈ V, 0.076 * d ≤ ⟪g, y - z⟫) :
    IsRupert V := by
  have hcos : Real.cos 0.3141 ≤ 0.9517 := by
    have h := Real.cos_bound (x := 0.3141) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 0.3141 by norm_num)] at h
    have := (abs_le.1 h).2
    norm_num at this ⊢
    linarith
  exact isRupert_of_flat_shadow V hsol n hn d p₀ q₀ hp₀ hq₀ hd hdiam 5 hV
    0.035 0.99938 0.03503 0.076 0.9517 0.3141 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by have := Real.pi_gt_d4; norm_num; linarith) hcos plate_five_bound hflat hacross

end MinimalityExtra

end
