module

public import MinimalityExtra
public import MinimalityExtra.AcuteCorner

@[expose] public section

/-!
# The depths of a quadrilateral shadow alternate

Proofs of `QuadrilateralShadowAlternates` and `QuadrilateralShadowWithTwoSides` of `MinimalityExtra.lean`.

A cycle of four different depths has one peak, unless the two opposite pairs are separated (`NonAlt` in
`AcuteCorner.lean`). If all other vertices are strictly inside the shadow, then every small tilt is allowed. If `c` is
level with `p`, the tilt from `u` to `u + ε (p - c)` puts `p` above `c`. So ties do not help to alternate. If other
vertices lie over the sides `cp` and `cr`, then the tilt must move them inside. It is `τ (p - c) + σ (r - c)`, where `σ`
and `τ` are the signs that say if these vertices are above or below the sides.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.AcuteCorner

namespace Minimality.QuadrilateralShadow

/-- The tests of the four sides of `c p q r` at a point that projects to the point with weights `m`. -/
theorem side_dets {c p q r u v : ℝ³} {a b g t m₀ m₁ m₂ m₃ : ℝ}
    (e : q - c = a • (p - c) + b • (r - c) + g • u) (hm : m₀ + m₁ + m₂ + m₃ = 1)
    (hv : v + t • u = m₀ • c + m₁ • p + m₂ • q + m₃ • r) :
    det3 (p - c) (v - c) u = (m₂ * b + m₃) * det3 (p - c) (r - c) u ∧
    det3 (q - p) (v - p) u = (m₀ * b + m₃ * (a + b - 1)) * det3 (p - c) (r - c) u ∧
    det3 (r - q) (v - q) u = (m₀ * a + m₁ * (a + b - 1)) * det3 (p - c) (r - c) u ∧
    det3 (c - r) (v - r) u = (m₁ + m₂ * a) * det3 (p - c) (r - c) u := by
  obtain ⟨P, rfl⟩ : ∃ P, p = c + P := ⟨p - c, by abel⟩
  obtain ⟨R, rfl⟩ : ∃ R, r = c + R := ⟨r - c, by abel⟩
  simp only [add_sub_cancel_left] at e ⊢
  obtain rfl : q = c + (a • P + b • R + g • u) := by rw [← e]; abel
  obtain rfl : m₀ = 1 - m₁ - m₂ - m₃ := by linarith
  obtain rfl : v = c + ((m₁ + m₂ * a) • P + (m₃ + m₂ * b) • R + (m₂ * g - t) • u) := by
    linear_combination (norm := module) hv
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem or_swap4 {A B C D : Prop} (h : A ∨ B ∨ C ∨ D) : B ∨ A ∨ D ∨ C := by tauto

/-- `NonAlt` for the depths of `c`, `p`, `q`, `r`. -/
theorem nonAlt_iff {c p q r w : ℝ³} : NonAlt (fun i => ⟪(![c, p, q, r] : ZMod 4 → ℝ³) i, w⟫) ↔
    (⟪c, w⟫ < ⟪p, w⟫ ∨ ⟪c, w⟫ < ⟪r, w⟫ ∨ ⟪q, w⟫ < ⟪p, w⟫ ∨ ⟪q, w⟫ < ⟪r, w⟫) ∧
      (⟪p, w⟫ < ⟪c, w⟫ ∨ ⟪r, w⟫ < ⟪c, w⟫ ∨ ⟪p, w⟫ < ⟪q, w⟫ ∨ ⟪r, w⟫ < ⟪q, w⟫) := Iff.rfl

/-- A quadrilateral shadow, seen after a small tilt toward `w`. -/
theorem hasInwardMotion_of_tilt {V : Finset ℝ³} {c p q r u w : ℝ³} {a b g : ℝ} (hc : c ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) (hr : r ∈ V) (hD : 0 < det3 (p - c) (r - c) u)
    (e : q - c = a • (p - c) + b • (r - c) + g • u) (ha : 0 < a) (hb : 0 < b) (hab : 1 < a + b)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r → TiltSign (p - c) (v - c) u w ∧
      TiltSign (q - p) (v - p) u w ∧ TiltSign (r - q) (v - q) u w ∧ TiltSign (c - r) (v - r) u w)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), NonAlt fun i => ⟪(![c, p, q, r] : ZMod 4 → ℝ³) i, u + ε • w⟫) :
    HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp [det3] at hD
  have hs : 0 < a + b - 1 := by linarith
  obtain ⟨-, c1, c2, -⟩ := side_dets (v := c) (t := 0) (m₀ := 1) (m₁ := 0) (m₂ := 0) (m₃ := 0) e
    (by norm_num) (by module)
  obtain ⟨-, -, p2, p3⟩ := side_dets (v := p) (t := 0) (m₀ := 0) (m₁ := 1) (m₂ := 0) (m₃ := 0) e
    (by norm_num) (by module)
  obtain ⟨q0, -, -, q3⟩ := side_dets (v := q) (t := 0) (m₀ := 0) (m₁ := 0) (m₂ := 1) (m₃ := 0) e
    (by norm_num) (by module)
  obtain ⟨-, r1, -, -⟩ := side_dets (v := r) (t := 0) (m₀ := 0) (m₁ := 0) (m₂ := 0) (m₃ := 1) e
    (by norm_num) (by module)
  refine hasInwardMotion_of_tilted_unimodal' V u w hu (k := 4) (by norm_num) ![c, p, q, r] ?_ ?_ ?_
    NonAlt isOpen_nonAlt (fun z s hs h => h.smul hs) h (fun z hz h => h.isCyclicUnimodal hz)
  · intro i; fin_cases i <;> assumption
  · intro i j hi hj
    have hcase : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 →
        (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨
          (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by decide
    left
    rcases hcase i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change 0 < det3 (p - c) (q - c) u; rw [q0]; exact mul_pos (by linarith) hD
    · exact hD
    · change 0 < det3 (q - p) (r - p) u; rw [r1]; exact mul_pos (by linarith) hD
    · change 0 < det3 (q - p) (c - p) u; rw [c1]; exact mul_pos (by linarith) hD
    · change 0 < det3 (r - q) (c - q) u; rw [c2]; exact mul_pos (by linarith) hD
    · change 0 < det3 (r - q) (p - q) u; rw [p2]; exact mul_pos (by linarith) hD
    · change 0 < det3 (c - r) (p - r) u; rw [p3]; exact mul_pos (by linarith) hD
    · change 0 < det3 (c - r) (q - r) u; rw [q3]; exact mul_pos (by linarith) hD
  · intro v hv hne i
    obtain ⟨t0, t1, t2, t3⟩ := hV v hv (hne 0) (hne 1) (hne 2) (hne 3)
    have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases all with rfl | rfl | rfl | rfl <;> assumption

/-- A point that projects into the interior passes all four tests. -/
theorem tiltSigns_of_interior {c p q r u v w : ℝ³} {a b g t : ℝ} (hD : 0 < det3 (p - c) (r - c) u)
    (e : q - c = a • (p - c) + b • (r - c) + g • u) (ha : 0 < a) (hb : 0 < b) (hab : 1 < a + b)
    (hv : v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) : TiltSign (p - c) (v - c) u w ∧
      TiltSign (q - p) (v - p) u w ∧ TiltSign (r - q) (v - q) u w ∧ TiltSign (c - r) (v - r) u w := by
  obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, ev⟩ := pos_weights4 hv
  obtain ⟨d0, d1, d2, d3⟩ := side_dets e hm ev
  have hs : 0 < a + b - 1 := by linarith
  refine ⟨.inl ?_, .inl ?_, .inl ?_, .inl ?_⟩
  · rw [d0]; positivity
  · rw [d1]; positivity
  · rw [d2]; positivity
  · rw [d3]; positivity

theorem swap_corners (c p q r : ℝ³) : ({c, p, q, r} : Set ℝ³) = {c, r, q, p} := by
  ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- **A quadrilateral shadow.** If the diagonal `cq` passes above `pr`, but `c` or `q` is not higher than
`p` or `r`, then there is a strictly inward motion. -/
theorem hasInwardMotion_of_shadow {V : Finset ℝ³} {c p q r u : ℝ³} (hc : c ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) (hr : r ∈ V) (hD : det3 (p - c) (r - c) u ≠ 0)
    (hx : ∃ y ∈ openSegment ℝ c q, ∃ t : ℝ, 0 ≤ t ∧ y - t • u ∈ openSegment ℝ p r)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r →
      ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}))
    (h : ⟪c, u⟫ ≤ ⟪p, u⟫ ∨ ⟪c, u⟫ ≤ ⟪r, u⟫ ∨ ⟪q, u⟫ ≤ ⟪p, u⟫ ∨ ⟪q, u⟫ ≤ ⟪r, u⟫) : HasInwardMotion V := by
  obtain ⟨_, ⟨l', l, hl', hl, hll, rfl⟩, t, ht, m', m, hm', hm, hmm, e⟩ := hx
  obtain ⟨eq', hab⟩ := coord_of_crossing hl' hl hll hmm e
  have hu : 0 < ⟪u, u⟫ := by
    rw [real_inner_self_pos]; rintro rfl; simp [det3] at hD
  have hcp : c ≠ p := by rintro rfl; simp [det3_expand] at hD
  have hcr : c ≠ r := by rintro rfl; simp [det3_expand] at hD
  have hqp : q ≠ p := by
    rintro rfl
    have h1 := (det3_coord (q - c) (r - c) u 1 0 0 (m' / l) (m / l) (t / l) 0 0 1)
    simp only [one_smul, zero_smul, add_zero, zero_add, ← eq'] at h1
    have h2 : det3 (q - c) (q - c) u = 0 := by simp only [det3_expand]; ring
    rw [h2] at h1
    exact hD ((mul_eq_zero.1 h1.symm).resolve_left (by have : 0 < m / l := by positivity
                                                       simp [this.ne']))
  have hqr : q ≠ r := by
    rintro rfl
    have h1 := (det3_coord (p - c) (q - c) u 0 1 0 (m' / l) (m / l) (t / l) 0 0 1)
    simp only [one_smul, zero_smul, add_zero, zero_add, ← eq'] at h1
    have h2 : det3 (q - c) (q - c) u = 0 := by simp only [det3_expand]; ring
    rw [h2] at h1
    exact hD ((mul_eq_zero.1 h1.symm).resolve_left (by have : 0 < m' / l := by positivity
                                                       simp [this.ne']))
  -- a tilt that puts one of `p`, `r` above one of `c`, `q`
  obtain ⟨w, hw⟩ : ∃ w : ℝ³, ∀ ε : ℝ, 0 < ε → ⟪c, u + ε • w⟫ < ⟪p, u + ε • w⟫ ∨
      ⟪c, u + ε • w⟫ < ⟪r, u + ε • w⟫ ∨ ⟪q, u + ε • w⟫ < ⟪p, u + ε • w⟫ ∨ ⟪q, u + ε • w⟫ < ⟪r, u + ε • w⟫ := by
    have key : ∀ x y : ℝ³, x ≠ y → ⟪x, u⟫ ≤ ⟪y, u⟫ → ∀ ε : ℝ, 0 < ε →
        ⟪x, u + ε • (y - x)⟫ < ⟪y, u + ε • (y - x)⟫ := by
      intro x y hxy hle ε hε
      have h1 := mul_pos hε (real_inner_self_pos.2 (sub_ne_zero.2 hxy.symm))
      rw [← sub_pos, ← inner_sub_left, inner_add_right, real_inner_smul_right, inner_sub_left]
      linarith
    rcases h with h | h | h | h
    · exact ⟨_, fun ε hε => .inl (key _ _ hcp h ε hε)⟩
    · exact ⟨_, fun ε hε => .inr (.inl (key _ _ hcr h ε hε))⟩
    · exact ⟨_, fun ε hε => .inr (.inr (.inl (key _ _ hqp h ε hε)))⟩
    · exact ⟨_, fun ε hε => .inr (.inr (.inr (key _ _ hqr h ε hε)))⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (⟪c, u + ε • w⟫ < ⟪p, u + ε • w⟫ ∨
      ⟪c, u + ε • w⟫ < ⟪r, u + ε • w⟫ ∨ ⟪q, u + ε • w⟫ < ⟪p, u + ε • w⟫ ∨ ⟪q, u + ε • w⟫ < ⟪r, u + ε • w⟫) ∧
      (⟪p, u + ε • w⟫ < ⟪c, u + ε • w⟫ ∨ ⟪r, u + ε • w⟫ < ⟪c, u + ε • w⟫ ∨
      ⟪p, u + ε • w⟫ < ⟪q, u + ε • w⟫ ∨ ⟪r, u + ε • w⟫ < ⟪q, u + ε • w⟫) := by
    have hcont : Continuous fun ε : ℝ => ⟪u, u + ε • w⟫ := by fun_prop
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪u, u + ε • w⟫ :=
      (hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hu))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with ε h2 hε
    exact ⟨hw ε hε, exists_lower_of_crossing hl' hl hll hm' hm hmm (mul_nonneg ht h2.le)
      (height_of_crossing e _) (hw ε hε)⟩
  rcases lt_or_gt_of_ne hD with hD | hD
  · have hD' : 0 < det3 (r - c) (p - c) u := by linarith [det3_swap (r - c) (p - c) u]
    have eq'' : q - c = (m / l) • (r - c) + (m' / l) • (p - c) + (t / l) • u := by rw [eq']; abel
    refine hasInwardMotion_of_tilt (w := w) hc hr hq hp hD' eq'' (by positivity) (by positivity)
      (by linarith) (fun v hv v1 v2 v3 v4 => ?_) ?_
    · obtain ⟨s, hs⟩ := hV v hv v1 v4 v3 v2
      rw [swap_corners] at hs
      exact tiltSigns_of_interior hD' eq'' (by positivity) (by positivity) (by linarith) hs
    · filter_upwards [hev] with ε h
      exact nonAlt_iff.2 ⟨or_swap4 h.1, or_swap4 h.2⟩
  · refine hasInwardMotion_of_tilt (w := w) hc hp hq hr hD eq' (by positivity) (by positivity) hab
      (fun v hv v1 v2 v3 v4 => ?_)
      (hev.mono fun _ h => nonAlt_iff.2 h)
    obtain ⟨s, hs⟩ := hV v hv v1 v2 v3 v4
    exact tiltSigns_of_interior hD eq' (by positivity) (by positivity) hab hs

theorem eventually_nonAlt {z : ℝ → ZMod 4 → ℝ} (hz : Continuous z) (h : NonAlt (z 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), NonAlt (z ε) := by
  have h0 : z 0 ∈ {z | NonAlt z} := by simpa using h
  exact Eventually.filter_mono nhdsWithin_le_nhds
    (hz.continuousAt.preimage_mem_nhds (isOpen_nonAlt.mem_nhds h0))

/-- **Vertices over two sides**, for a positively oriented corner. -/
theorem hasInwardMotion_of_twoSides {V : Finset ℝ³} {c p q r u : ℝ³} {a b g σ τ : ℝ} (hc : c ∈ V)
    (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hD : 0 < det3 (p - c) (r - c) u)
    (e : q - c = a • (p - c) + b • (r - c) + g • u) (ha : 0 < a) (hb : 0 < b) (hab : 1 < a + b)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r →
      (∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) ∨
      (∃ t : ℝ, 0 < σ * t ∧ v + t • u ∈ openSegment ℝ c p) ∨
      (∃ t : ℝ, 0 < τ * t ∧ v + t • u ∈ openSegment ℝ c r) ∨
      (∃ t : ℝ, 0 < σ * t ∧ 0 < τ * t ∧ v + t • u = c))
    (h : NonAlt fun i => ⟪(![c, p, q, r] : ZMod 4 → ℝ³) i, u⟫) : HasInwardMotion V := by
  have hs : 0 < a + b - 1 := by linarith
  have hz := eventually_nonAlt
    (z := fun ε i => ⟪(![c, p, q, r] : ZMod 4 → ℝ³) i, u + ε • (τ • (p - c) + σ • (r - c))⟫)
    (continuous_pi fun i => by fun_prop) (by simpa only [zero_smul, add_zero] using h)
  refine hasInwardMotion_of_tilt hc hp hq hr hD e ha hb hab (fun v hv v1 v2 v3 v4 => ?_) hz
  -- the tests for a point over the side `cp` or `cr`
  have E0 : ∀ m₀ m₁ t : ℝ, v + t • u = m₀ • c + m₁ • p + (0 : ℝ) • q + (0 : ℝ) • r → m₀ + m₁ = 1 →
      det3 (p - c) (v - c) (τ • (p - c) + σ • (r - c)) = σ * t * det3 (p - c) (r - c) u := by
    intro m₀ m₁ t ev hm
    obtain rfl : m₀ = 1 - m₁ := by linarith
    have : v - c = m₁ • (p - c) + (0 : ℝ) • (r - c) + (-t) • u := by
      linear_combination (norm := module) ev
    rw [this]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have E3 : ∀ m₀ m₃ t : ℝ, v + t • u = m₀ • c + (0 : ℝ) • p + (0 : ℝ) • q + m₃ • r → m₀ + m₃ = 1 →
      det3 (c - r) (v - r) (τ • (p - c) + σ • (r - c)) = τ * t * det3 (p - c) (r - c) u := by
    intro m₀ m₃ t ev hm
    obtain rfl : m₃ = 1 - m₀ := by linarith
    have h1 : v - r = (0 : ℝ) • (p - c) + (-m₀) • (r - c) + (-t) • u := by
      linear_combination (norm := module) ev
    have h2 : c - r = -(r - c) := by abel
    rw [h1, h2]
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  rcases hV v hv v1 v2 v3 v4 with ⟨t, ht⟩ | ⟨t, ht, m₀, m₁, h0, h1, hm, ev⟩ |
    ⟨t, ht, m₀, m₃, h0, h3, hm, ev⟩ | ⟨t, ht, ht', ev⟩
  · exact tiltSigns_of_interior hD e ha hb hab ht
  · have ev' : v + t • u = m₀ • c + m₁ • p + (0 : ℝ) • q + (0 : ℝ) • r := by rw [← ev]; module
    obtain ⟨d0, d1, d2, d3⟩ := side_dets e (by linarith) ev'
    refine ⟨.inr ⟨by rw [d0]; ring, ?_⟩, .inl ?_, .inl ?_, .inl ?_⟩
    · rw [E0 _ _ _ ev' hm]; positivity
    · rw [d1]; exact mul_pos (by linarith [mul_pos h0 hb]) hD
    · rw [d2]; positivity
    · rw [d3]; exact mul_pos (by linarith) hD
  · have ev' : v + t • u = m₀ • c + (0 : ℝ) • p + (0 : ℝ) • q + m₃ • r := by rw [← ev]; module
    obtain ⟨d0, d1, d2, d3⟩ := side_dets e (by linarith) ev'
    refine ⟨.inl ?_, .inl ?_, .inl ?_, .inr ⟨by rw [d3]; ring, ?_⟩⟩
    · rw [d0]; exact mul_pos (by linarith) hD
    · rw [d1]; positivity
    · rw [d2]; exact mul_pos (by linarith [mul_pos h0 ha]) hD
    · rw [E3 _ _ _ ev' hm]; positivity
  · have ev' : v + t • u = (1 : ℝ) • c + (0 : ℝ) • p + (0 : ℝ) • q + (0 : ℝ) • r := by rw [ev]; module
    obtain ⟨d0, d1, d2, d3⟩ := side_dets e (by norm_num) ev'
    refine ⟨.inr ⟨by rw [d0]; ring, ?_⟩, .inl ?_, .inl ?_, .inr ⟨by rw [d3]; ring, ?_⟩⟩
    · rw [E0 _ _ _ ev' (by norm_num)]; positivity
    · rw [d1]; exact mul_pos (by linarith) hD
    · rw [d2]; exact mul_pos (by linarith) hD
    · rw [E3 _ _ _ ev' (by norm_num)]; positivity

end Minimality.QuadrilateralShadow

namespace MinimalityExtra

open Minimality.QuadrilateralShadow

theorem quadrilateralShadowAlternates : QuadrilateralShadowAlternates := by
  intro V a b c d u ha hb hc hd hi hx hV hN
  by_contra h
  have hD := det3_ne_zero_of_affineIndependent hi
  rw [add_sub_cancel_left] at hD
  refine hN (hasInwardMotion_of_shadow ha hb hc hd hD hx hV ?_).isLocallyRupert
  simp only [max_lt_iff, lt_min_iff, not_and_or, not_lt] at h
  tauto

theorem quadrilateralShadowWithTwoSides : QuadrilateralShadowWithTwoSides := by
  intro V a b c d u σ τ ha hb hc hd hi hx hV hN
  by_contra h
  have hD := det3_ne_zero_of_affineIndependent hi
  rw [add_sub_cancel_left] at hD
  simp only [max_le_iff, le_min_iff, not_or, not_and_or, not_le] at h
  have hz : NonAlt fun i => ⟪(![a, b, c, d] : ZMod 4 → ℝ³) i, u⟫ := by
    refine nonAlt_iff.2 ⟨?_, ?_⟩
    · rcases h.1 with (h | h) | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]
    · rcases h.2 with (h | h) | h | h
      exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr h))]
  obtain ⟨_, ⟨l', l, hl', hl, hll, rfl⟩, t, m', m, hm', hm, hmm, e⟩ := hx
  obtain ⟨eq', hab⟩ := coord_of_crossing hl' hl hll hmm e
  refine hN (HasInwardMotion.isLocallyRupert ?_)
  rcases lt_or_gt_of_ne hD with hD | hD
  · refine hasInwardMotion_of_twoSides (a := m / l) (b := m' / l) (g := t / l) (σ := τ) (τ := σ) ha hd hc hb
      (by linarith [det3_swap (d - a) (b - a) u]) (by rw [eq']; abel) (by positivity) (by positivity)
      (by linarith) (fun v hv v1 v2 v3 v4 => ?_)
      (nonAlt_iff.2 ⟨or_swap4 (nonAlt_iff.1 hz).1, or_swap4 (nonAlt_iff.1 hz).2⟩)
    rw [swap_corners]
    rcases hV v hv v1 v4 v3 v2 with h | h | h | ⟨t, h1, h2, h3⟩
    exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr ⟨t, h2, h1, h3⟩))]
  · exact hasInwardMotion_of_twoSides ha hb hc hd hD eq' (by positivity) (by positivity) hab hV hz

end MinimalityExtra

end
