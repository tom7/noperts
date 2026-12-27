module

public import Minimality.BoxLemma
public import Minimality.PlateRule
public import Minimality.ThinBox
public import MinimalityExtra.FlatTriangle

/-!
# Two perpendicular chords

A solid with two perpendicular chords of lengths `L` and `H` is Rupert when one of its shadows is in
a box `E × W` with `E / L + W / H < 1`: the convex hull of the two chords contains rectangles
`s L × (1 - s) H` for every `s` between `0` and `1` (seen along the direction across the two chords),
and one of them is larger than the box.  The chords need not cross, and nothing is assumed about the
level of one chord along the other.

* `isRupert_of_perpendicular_shadow_chords`: the general form, with the chords measured in an outer
  view.
* `isRupert_of_perpendicular_chords`: two perpendicular chords of the solid.
* `isRupert_of_perpendicular_chords_poly`: for box covers, polynomial hypotheses on vertices.
-/

@[expose] public section

namespace MinimalityExtra

open Minimality

open scoped RealInnerProductSpace
open Finset

theorem hullComb_of_mem_convexHull {V : Finset ℝ³} {p : ℝ³}
    (hp : p ∈ convexHull ℝ (V : Set ℝ³)) : HullComb V p := by
  obtain ⟨w, h0, h1, h2⟩ := Finset.mem_convexHull.1 hp
  refine ⟨w, h0, h1, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ h1] at h2
  simpa using h2.symm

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
    (div_pos (by linarith only [hμL]) (by linarith)) (div_pos (by linarith) (by linarith))
  have hηL : η * (2 * L) ≤ L - μ := (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have hηH : η * (2 * H) ≤ H - w := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hη1 : η < 1 := by
    by_contra h
    push Not at h
    nlinarith only [hμL, hμ, hη0, hηL, h]
  refine isRupert_of_box_frame V hsol e e' hee he'e' hee' (frameMat_mem_SO3 f g hff hgg hfg)
    a b μ w ((1 - η) * x + η * ⟪f, c⟫) ((1 - η) * y + η * ⟪g, c⟫) ((1 - η) * L) ((1 - η) * H)
    (mul_pos (by linarith) hL) (mul_pos (by linarith) hH) (by linarith only [hμL, hηL]) (by linarith only [hwH, hηH]) hbox ?_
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

/-- In the outer view (directions `f`, `g`) the chord `p q` runs along `f` with length `D`, and the
chord `y z` runs along `g` with length `H`.  If some shadow is in a box `E × W` with
`E H + W D < D H`, the solid is Rupert. -/
theorem isRupert_of_perpendicular_shadow_chords (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (e e' f g : ℝ³) (hee : ⟪e, e⟫ = 1) (he'e' : ⟪e', e'⟫ = 1) (hee' : ⟪e, e'⟫ = 0)
    (hff : ⟪f, f⟫ = 1) (hgg : ⟪g, g⟫ = 1) (hfg : ⟪f, g⟫ = 0)
    (a b E W : ℝ)
    (hbox : ∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + E ∧ b ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ b + W)
    (p q y z : ℝ³) (hp : HullComb V p) (hq : HullComb V q) (hy : HullComb V y) (hz : HullComb V z)
    (D H : ℝ) (hqg : ⟪g, q - p⟫ = 0) (hzf : ⟪f, z - y⟫ = 0)
    (hqf : ⟪f, q - p⟫ = D) (hzg : ⟪g, z - y⟫ = H) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (h : E * H + W * D < D * H) :
    IsRupert V := by
  have hne : V.Nonempty := by
    have := hsol.mono interior_subset
    simpa using (convexHull_nonempty_iff.1 this)
  obtain ⟨v₀, hv₀⟩ := hne
  have hE : 0 ≤ E := by have := hbox v₀ hv₀; linarith [this.1, this.2.1]
  have hW : 0 ≤ W := by have := hbox v₀ hv₀; linarith [this.2.2.1, this.2.2.2]
  have hDH : 0 < D * H := lt_of_le_of_lt (add_nonneg (mul_nonneg hE hH) (mul_nonneg hW hD)) h
  have hD0 : 0 < D := pos_of_mul_pos_left hDH hH
  have hH0 : 0 < H := pos_of_mul_pos_right hDH hD
  have hlt : E / D < (H - W) / H := by
    rw [div_lt_div_iff₀ hD0 hH0]; linarith only [h]
  obtain ⟨s, hs1, hs2⟩ := exists_between hlt
  have hs0 : 0 < s := lt_of_le_of_lt (div_nonneg hE hD) hs1
  have hsD : E < s * D := (div_lt_iff₀ hD0).1 hs1
  have hsH : s * H < H - W := (lt_div_iff₀ hH0).1 hs2
  have hs_lt : s < 1 := by
    have : (H - W) / H ≤ 1 := (div_le_one hH0).2 (by linarith)
    linarith
  have h1s : 0 ≤ 1 - s := by linarith
  refine isRupert_of_hull_rectangle V hsol e e' f g hee he'e' hee' hff hgg hfg a b E W
    ((1 - s) * ⟪f, y⟫ + s * ⟪f, p⟫) ((1 - s) * ⟪g, y⟫ + s * ⟪g, p⟫) (s * D) ((1 - s) * H)
    hsD (by linarith only [hsH]) hbox ?_
  intro σ t hσ ht
  have hσ01 : 0 ≤ σ ∧ σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by rcases ht with rfl | rfl <;> norm_num
  -- the point `(1 - s) ((1 - t) y + t z) + s ((1 - σ) p + σ q)`
  have h₁ := hullComb_three hy hz hy (a := 1 - t) (b := t) (c := 0) (by linarith [ht01.2]) ht01.1
    le_rfl (by ring)
  have h₂ := hullComb_three hp hq hp (a := 1 - σ) (b := σ) (c := 0) (by linarith [hσ01.2])
    hσ01.1 le_rfl (by ring)
  have h₃ := hullComb_three h₁ h₂ h₁ (a := 1 - s) (b := s) (c := 0) h1s hs0.le le_rfl (by ring)
  refine ⟨_, h₃, ?_, ?_⟩
  · simp only [inner_add_right, real_inner_smul_right]
    rw [inner_sub_right] at hzf hqf
    linear_combination (1 - s) * t * hzf + s * σ * hqf
  · simp only [inner_add_right, real_inner_smul_right]
    rw [inner_sub_right] at hqg hzg
    linear_combination (1 - s) * t * hzg + s * σ * hqg

/-- **Two perpendicular chords.** `p q` and `y z` are perpendicular chords of the solid, and some
shadow is in a box `E × W` with `E |z - y| + W |q - p| < |q - p| |z - y|`.
Then the solid is Rupert. -/
theorem isRupert_of_perpendicular_chords (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (p q y z : ℝ³) (hp : p ∈ convexHull ℝ (V : Set ℝ³)) (hq : q ∈ convexHull ℝ (V : Set ℝ³))
    (hy : y ∈ convexHull ℝ (V : Set ℝ³)) (hz : z ∈ convexHull ℝ (V : Set ℝ³))
    (hperp : ⟪q - p, z - y⟫ = 0)
    (e e' : ℝ³) (hee : ⟪e, e⟫ = 1) (he'e' : ⟪e', e'⟫ = 1) (hee' : ⟪e, e'⟫ = 0)
    (a b E W : ℝ)
    (hbox : ∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + E ∧ b ≤ ⟪e', v⟫ ∧ ⟪e', v⟫ ≤ b + W)
    (h : E * ‖z - y‖ + W * ‖q - p‖ < ‖q - p‖ * ‖z - y‖) :
    IsRupert V := by
  set D := ‖q - p‖ with hD
  set H := ‖z - y‖ with hH
  have hD0 : D ≠ 0 := by
    intro h0
    have : q - p = 0 := norm_eq_zero.1 (hD ▸ h0)
    have hne : V.Nonempty := by simpa using (convexHull_nonempty_iff.1 ⟨p, hp⟩)
    obtain ⟨v₀, hv₀⟩ := hne
    have hE : 0 ≤ E := by have := hbox v₀ hv₀; linarith [this.1, this.2.1]
    rw [h0, mul_zero, zero_mul, add_zero] at h
    exact absurd h (not_lt.2 (mul_nonneg hE (norm_nonneg _)))
  have hH0 : H ≠ 0 := by
    intro h0
    have hne : V.Nonempty := by simpa using (convexHull_nonempty_iff.1 ⟨p, hp⟩)
    obtain ⟨v₀, hv₀⟩ := hne
    have hW : 0 ≤ W := by have := hbox v₀ hv₀; linarith [this.2.2.1, this.2.2.2]
    rw [h0, mul_zero, mul_zero, zero_add] at h
    exact absurd h (not_lt.2 (mul_nonneg hW (norm_nonneg _)))
  have hunit : ∀ x : ℝ³, ‖x‖ ≠ 0 → ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := by
    intro x hx
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have halong : ∀ x : ℝ³, ‖x‖ ≠ 0 → ⟪‖x‖⁻¹ • x, x⟫ = ‖x‖ := by
    intro x hx
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hperp' : ⟪z - y, q - p⟫ = 0 := by rw [real_inner_comm]; exact hperp
  refine isRupert_of_perpendicular_shadow_chords V hsol e e' (D⁻¹ • (q - p)) (H⁻¹ • (z - y))
    hee he'e' hee' (hunit _ hD0) (hunit _ hH0) ?_ a b E W hbox p q y z
    (hullComb_of_mem_convexHull hp) (hullComb_of_mem_convexHull hq)
    (hullComb_of_mem_convexHull hy) (hullComb_of_mem_convexHull hz) D H ?_ ?_
    (halong _ hD0) (halong _ hH0) (norm_nonneg _) (norm_nonneg _) h
  · rw [real_inner_smul_left, real_inner_smul_right, hperp, mul_zero, mul_zero]
  · rw [real_inner_smul_left, hperp', mul_zero]
  · rw [real_inner_smul_left, hperp, mul_zero]

/-- **The form for box covers.** `p q` is a segment between two vertices, and the second chord runs
from the vertex `y` to the point of the segment `u v` with the same level along `p q`
(`A = ⟪q - p, v - y⟫` and `B = ⟪q - p, y - u⟫` are not negative).  The directions `e`, `e'` of the
box need not be unit vectors, and `s` is any number between `0` and `1`.  All hypotheses are
polynomial inequalities. -/
theorem isRupert_of_perpendicular_chords_poly (V : Finset ℝ³)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (p q y u v : ℝ³) (hp : p ∈ V) (hq : q ∈ V) (hy : y ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (A B : ℝ) (hA : ⟪q - p, v - y⟫ = A) (hB : ⟪q - p, y - u⟫ = B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hAB : 0 < A + B)
    (e e' : ℝ³) (hee' : ⟪e, e'⟫ = 0) (a b E W s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hbox : ∀ x ∈ V, a ≤ ⟪e, x⟫ ∧ ⟪e, x⟫ ≤ a + E ∧ b ≤ ⟪e', x⟫ ∧ ⟪e', x⟫ ≤ b + W)
    (hE : E ^ 2 < s ^ 2 * ⟪q - p, q - p⟫ * ⟪e, e⟫)
    (hW : W ^ 2 * (A + B) ^ 2
      < (1 - s) ^ 2 * ⟪A • (u - y) + B • (v - y), A • (u - y) + B • (v - y)⟫ * ⟪e', e'⟫) :
    IsRupert V := by
  set h : ℝ³ := A • (u - y) + B • (v - y) with hh
  set N := A + B with hN
  set z : ℝ³ := (A / N) • u + (B / N) • v with hz
  have hzy : z - y = N⁻¹ • h := by
    have : y = (A / N) • y + (B / N) • y := by
      rw [← add_smul, ← add_div, ← hN, div_self hAB.ne', one_smul]
    rw [hz, hh]
    conv_lhs => rw [this]
    simp only [div_eq_inv_mul, mul_smul, smul_add, smul_sub]
    abel
  have hperp : ⟪q - p, z - y⟫ = 0 := by
    have huy : ⟪q - p, u - y⟫ = -B := by rw [← neg_sub y u, inner_neg_right, hB]
    rw [hzy, hh, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, huy, hA]
    ring
  have hzmem : z ∈ convexHull ℝ (V : Set ℝ³) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_coe.2 hu))
      (subset_convexHull ℝ _ (mem_coe.2 hv)) (div_nonneg hA0 hAB.le) (div_nonneg hB0 hAB.le)
      (by rw [← add_div, ← hN, div_self hAB.ne'])
  have hE0 : 0 ≤ E := by have := hbox p hp; linarith [this.1, this.2.1]
  have hW0 : 0 ≤ W := by have := hbox p hp; linarith [this.2.2.1, this.2.2.2]
  simp only [real_inner_self_eq_norm_sq] at hE hW
  -- square roots
  have hE' : E < s * ‖q - p‖ * ‖e‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, mul_pow]; exact hE)
  have hW' : W * N < (1 - s) * ‖h‖ * ‖e'‖ := by
    have : 0 ≤ 1 - s := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, mul_pow, mul_pow]; exact hW)
  have he : 0 < ‖e‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero] at hE'; linarith
  have he' : 0 < ‖e'‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero] at hW'
    exact absurd hW' (not_lt.2 (mul_nonneg hW0 hAB.le))
  have hD : 0 < ‖q - p‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero, zero_mul] at hE'; linarith
  have hHn : ‖z - y‖ = ‖h‖ / N := by
    rw [hzy, norm_smul, norm_inv, Real.norm_of_nonneg hAB.le, inv_mul_eq_div]
  have h1 : ‖e‖⁻¹ * E < s * ‖q - p‖ := by
    rw [inv_mul_eq_div, div_lt_iff₀ he]; exact hE'
  have h2 : ‖e'‖⁻¹ * W < (1 - s) * ‖z - y‖ := by
    rw [inv_mul_eq_div, div_lt_iff₀ he', hHn,
      show (1 - s) * (‖h‖ / N) * ‖e'‖ = (1 - s) * ‖h‖ * ‖e'‖ / N by ring, lt_div_iff₀ hAB]
    exact hW'
  have hH : 0 < ‖z - y‖ := by
    have h3 : 0 ≤ ‖e'‖⁻¹ * W := mul_nonneg (inv_nonneg.2 he'.le) hW0
    exact pos_of_mul_pos_right (lt_of_le_of_lt h3 h2) (by linarith only [hs1])
  have hunit : ∀ x : ℝ³, 0 < ‖x‖ → ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := by
    intro x hx
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine isRupert_of_perpendicular_chords V hsol p q y z
    (subset_convexHull ℝ _ (mem_coe.2 hp)) (subset_convexHull ℝ _ (mem_coe.2 hq))
    (subset_convexHull ℝ _ (mem_coe.2 hy)) hzmem hperp (‖e‖⁻¹ • e) (‖e'‖⁻¹ • e')
    (hunit _ he) (hunit _ he') (by rw [real_inner_smul_left, real_inner_smul_right, hee',
      mul_zero, mul_zero]) (‖e‖⁻¹ * a) (‖e'‖⁻¹ * b) (‖e‖⁻¹ * E) (‖e'‖⁻¹ * W) ?_ ?_
  · intro x hx
    obtain ⟨b1, b2, b3, b4⟩ := hbox x hx
    have i1 : 0 ≤ ‖e‖⁻¹ := inv_nonneg.2 he.le
    have i2 : 0 ≤ ‖e'‖⁻¹ := inv_nonneg.2 he'.le
    simp only [real_inner_smul_left, ← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left b1 i1, mul_le_mul_of_nonneg_left b2 i1,
      mul_le_mul_of_nonneg_left b3 i2, mul_le_mul_of_nonneg_left b4 i2⟩
  · have k1 := mul_lt_mul_of_pos_right h1 hH
    have k2 := mul_lt_mul_of_pos_right h2 hD
    linear_combination k1 + k2

end MinimalityExtra
