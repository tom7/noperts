module

public import MinimalityExtra
public import MinimalityExtra.QuadrilateralShadow

/-!
# A level side of the shadow

Proofs of `QuadrilateralShadowWithLevelSideIsLocallyRupert`, `AltitudeViewWithQuadrilateralShadowIsLocallyRupert` and
`LevelSideWithHigherNeighborIsLocallyRupert` of `MinimalityExtra.lean`.

Let `ab` be a side of the shadow along `u` that is perpendicular to `u`. If the view is tilted toward `w`, then the vertices over `ab` move to
the inner side of `ab`, or all to the outer side. This depends only on the part of `w` perpendicular to `ab`. The part of `w` along
`ab` is free, and its sign says which one of `a` and `b` gets higher.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.AcuteCorner Minimality.QuadrilateralShadow

namespace Minimality.LevelSide

/-! ### Heights after a small tilt -/

/-- The point `y` is higher than `x` after every small tilt toward `w`. -/
theorem eventually_lt {x y u w : ℝ³} (h : ⟪x, u⟫ < ⟪y, u⟫ ∨ ⟪x, u⟫ = ⟪y, u⟫ ∧ ⟪x, w⟫ < ⟪y, w⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x, u + ε • w⟫ < ⟪y, u + ε • w⟫ := by
  rcases h with h | ⟨h, h'⟩
  · have hx : Continuous fun ε : ℝ => ⟪x, u + ε • w⟫ := by fun_prop
    have hy : Continuous fun ε : ℝ => ⟪y, u + ε • w⟫ := by fun_prop
    exact nhdsWithin_le_nhds (hx.continuousAt.eventually_lt hy.continuousAt (by simpa using h))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [inner_add_right, real_inner_smul_right, h]
    linarith [mul_lt_mul_of_pos_left h' (Set.mem_Ioi.1 hε)]

/-- A linear function on a convex quadrilateral `c`, `p`, `q`, `r` with the values `0`, `1`, `a + b * δ`, `δ`:
The diagonal `pr` is not above `cq`. -/
theorem planar {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 < a + b) :
    δ < 0 ∨ 1 < a + b * δ ∨ δ < a + b * δ := by
  by_contra! h
  obtain ⟨h0, h1, h2⟩ := h
  rcases le_total δ 1 with h | h
  · nlinarith [mul_nonneg ha.le (sub_nonneg.2 h), mul_nonneg h0 (sub_nonneg.2 hab.le)]
  · nlinarith [mul_nonneg hb.le (sub_nonneg.2 h)]

/-! ### Quadrilaterals -/

/-- A tilt with a given sign of the slope of `cp`. The points over `cp` move as for the tilt toward `σ (r - c)`. -/
theorem exists_tilt {c p r u : ℝ³} (hD : 0 < det3 (p - c) (r - c) u) (σ s : ℝ) :
    ∃ w : ℝ³, ⟪p - c, w⟫ = s ∧ ∀ (v : ℝ³) (m t : ℝ), v - c = m • (p - c) + (-t) • u →
      det3 (p - c) (v - c) w = σ * t * det3 (p - c) (r - c) u := by
  have h0 : p - c ≠ 0 := by intro h; simp [h, det3_expand] at hD
  have h1 : ⟪p - c, p - c⟫ ≠ 0 := (real_inner_self_pos.2 h0).ne'
  refine ⟨((s - σ * ⟪p - c, r - c⟫) / ⟪p - c, p - c⟫) • (p - c) + σ • (r - c), ?_, fun v m t e => ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, div_mul_cancel₀ _ h1]; ring
  · rw [e]; simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **A level side**, for a positively oriented quadrilateral. -/
theorem hasInwardMotion_of_levelSide {V : Finset ℝ³} {c p q r u : ℝ³} {a b g σ : ℝ} (hc : c ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) (hr : r ∈ V) (hD : 0 < det3 (p - c) (r - c) u)
    (e : q - c = a • (p - c) + b • (r - c) + g • u) (ha : 0 < a) (hb : 0 < b) (hab : 1 < a + b) (hl : ⟪p - c, u⟫ = 0)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r →
      (∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) ∨
      (∃ t : ℝ, 0 < σ * t ∧ v + t • u ∈ openSegment ℝ c p)) : HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp [det3] at hD
  have hcp : ⟪c, u⟫ = ⟪p, u⟫ := by rw [inner_sub_left] at hl; linarith
  -- every tilt that moves the points over `cp` inside is allowed
  have main : ∀ w : ℝ³, (∀ (v : ℝ³) (m t : ℝ), v - c = m • (p - c) + (-t) • u →
        det3 (p - c) (v - c) w = σ * t * det3 (p - c) (r - c) u) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), NonAlt fun i => ⟪(![c, p, q, r] : ZMod 4 → ℝ³) i, u + ε • w⟫) → HasInwardMotion V := by
    intro w hw hz
    refine hasInwardMotion_of_tilt hc hp hq hr hD e ha hb hab (fun v hv v1 v2 v3 v4 => ?_) hz
    rcases hV v hv v1 v2 v3 v4 with ⟨t, ht⟩ | ⟨t, ht, m₀, m₁, h0, h1, hm, ev⟩
    · exact tiltSigns_of_interior hD e ha hb hab ht
    · have ev' : v + t • u = m₀ • c + m₁ • p + (0 : ℝ) • q + (0 : ℝ) • r := by rw [← ev]; module
      obtain ⟨d0, d1, d2, d3⟩ := side_dets e (by linarith) ev'
      refine ⟨.inr ⟨by rw [d0]; ring, ?_⟩, .inl ?_, .inl ?_, .inl ?_⟩
      · obtain rfl : m₀ = 1 - m₁ := by linarith
        rw [hw v m₁ t (by linear_combination (norm := module) -ev)]; positivity
      · rw [d1]; exact mul_pos (by linarith [mul_pos h0 hb]) hD
      · rw [d2]; exact mul_pos (by linarith [mul_pos h0 ha, mul_pos h1 (by linarith : 0 < a + b - 1)]) hD
      · rw [d3]; exact mul_pos (by linarith) hD
  by_cases h : ⟪r, u⟫ ≤ ⟪c, u⟫ ∧ ⟪c, u⟫ ≤ ⟪q, u⟫
  · -- put `p` above `c`
    obtain ⟨w, hs, hw⟩ := exists_tilt hD σ 1
    refine main w hw ?_
    have k1 := eventually_lt (x := c) (y := p) (u := u) (w := w) (.inr ⟨hcp, by rw [inner_sub_left] at hs; linarith⟩)
    have k2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪r, u + ε • w⟫ < ⟪c, u + ε • w⟫ ∨ ⟪p, u + ε • w⟫ < ⟪q, u + ε • w⟫ ∨
        ⟪r, u + ε • w⟫ < ⟪q, u + ε • w⟫ := by
      rcases h.1.lt_or_eq with h1 | h1
      · exact (eventually_lt (.inl h1)).mono fun _ => .inl
      rcases h.2.lt_or_eq with h2 | h2
      · exact (eventually_lt (.inl (hcp ▸ h2))).mono fun _ => .inr ∘ .inl
      -- all four corners are level
      have g0 : g = 0 := by
        have := congrArg (fun x => ⟪x, u⟫) e
        simp only [inner_add_left, real_inner_smul_left, hl, inner_sub_left, h1, h2, sub_self, mul_zero, zero_add] at this
        exact (mul_eq_zero.1 this.symm).resolve_right (real_inner_self_pos.2 hu).ne'
      have e' := congrArg (fun x => ⟪x, w⟫) e
      simp only [g0, zero_smul, add_zero, inner_add_left, real_inner_smul_left, hs, mul_one] at e'
      rw [inner_sub_left] at hs e'
      rcases planar (δ := ⟪r - c, w⟫) ha hb hab with h3 | h3 | h3
      · rw [inner_sub_left] at h3
        exact (eventually_lt (.inr ⟨h1, by linarith⟩)).mono fun _ => .inl
      · exact (eventually_lt (.inr ⟨by rw [← hcp, h2], by linarith⟩)).mono fun _ => .inr ∘ .inl
      · rw [← e', inner_sub_left] at h3
        exact (eventually_lt (.inr ⟨by rw [h1, h2], by linarith⟩)).mono fun _ => .inr ∘ .inr
    filter_upwards [k1, k2] with ε k1 k2
    exact nonAlt_iff.2 ⟨.inl k1, .inr k2⟩
  · -- put `c` above `p`
    obtain ⟨w, hs, hw⟩ := exists_tilt hD σ (-1)
    refine main w hw ?_
    have k1 := eventually_lt (x := p) (y := c) (u := u) (w := w) (.inr ⟨hcp.symm, by rw [inner_sub_left] at hs; linarith⟩)
    have k2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪c, u + ε • w⟫ < ⟪r, u + ε • w⟫ ∨ ⟪q, u + ε • w⟫ < ⟪p, u + ε • w⟫ := by
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact (eventually_lt (.inl h)).mono fun _ => .inl
      · exact (eventually_lt (.inl (hcp ▸ h))).mono fun _ => .inr
    filter_upwards [k1, k2] with ε k1 k2
    exact nonAlt_iff.2 ⟨.inr (k2.imp id .inl), .inl k1⟩

/-! ### Any number of corners -/

/-- The entry `i` of a cycle is lower than one of its neighbors. -/
def Low {k : ℕ} (z : ZMod k → ℝ) (i : ZMod k) : Prop := z i < z (i - 1) ∨ z i < z (i + 1)

/-- Of any two entries that are not neighbors, one is lower than one of its neighbors. -/
def OnePeak {k : ℕ} (z : ZMod k → ℝ) : Prop := ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → Low z i ∨ Low z j

theorem isOpen_onePeak {k : ℕ} [NeZero k] : IsOpen {z : ZMod k → ℝ | OnePeak z} := by
  have h : ∀ i j : ZMod k, IsOpen {z : ZMod k → ℝ | z i < z j} := fun i j =>
    isOpen_lt (continuous_apply i) (continuous_apply j)
  simp only [OnePeak, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      ((h i (i - 1)).union (h i (i + 1))).union ((h j (j - 1)).union (h j (j + 1)))

theorem OnePeak.isCyclicUnimodal {k : ℕ} [NeZero k] (n1 : (1 : ZMod k) ≠ 0) {z : ZMod k → ℝ} (hz : Function.Injective z)
    (h : OnePeak z) : IsCyclicUnimodal z := by
  obtain ⟨m, hm⟩ := Finite.exists_max z
  have a1 : ∀ i : ZMod k, i - 1 ≠ i := fun i e => n1 (by simpa using e)
  have a2 : ∀ i : ZMod k, i + 1 ≠ i := fun i e => n1 (by simpa using e)
  refine ⟨hz, card_eq_one.2 ⟨m, ?_⟩⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · by_contra hi
    by_cases h3 : i = m + 1
    · rw [h3, add_sub_cancel_right] at h1
      exact (hm _).not_gt h1
    by_cases h4 : m = i + 1
    · rw [← h4] at h2
      exact (hm _).not_gt h2
    rcases h m i hi h3 h4 with (h5 | h5) | (h5 | h5)
    exacts [(hm _).not_gt h5, (hm _).not_gt h5, h1.not_gt h5, h2.not_gt h5]
  · rintro rfl
    exact ⟨(hm _).lt_of_ne (hz.ne (a1 i)), (hm _).lt_of_ne (hz.ne (a2 i))⟩

/-- How the points over a level side `y` move if the view is tilted. The part of the tilt along `y` does not matter. -/
theorem det3_tilt {y x u : ℝ³} (hl : ⟪y, u⟫ = 0) (α σ : ℝ) :
    det3 y x (α • y + σ • cross y u) = ⟪y, y⟫ * (σ * ⟪x, u⟫) := by
  have : det3 y x (α • y + σ • cross y u) = ⟪y, y⟫ * (σ * ⟪x, u⟫) - σ * ⟪y, x⟫ * ⟪y, u⟫ := by
    simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [this, hl, mul_zero, sub_zero]

theorem inner_tilt (y u : ℝ³) (α σ : ℝ) : ⟪y, α • y + σ • cross y u⟫ = α * ⟪y, y⟫ := by
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem det3_eq (a b c : ℝ³) : MinimalityExtra.det3 a b c = det3 a b c := by
  simp only [MinimalityExtra.det3, det3_expand]

/-- **A level side with a higher neighbor.** -/
theorem hasInwardMotion_of_higherNeighbor {V : Finset ℝ³} {u : ℝ³} {σ : ℝ} {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} (hk : 3 ≤ k)
    (n1 : (1 : ZMod k) ≠ 0) (hinj : Function.Injective r) (hr : ∀ i, r i ∈ V)
    (hs : ∀ i, i ≠ 0 → ∀ v ∈ V, v ≠ r i → v ≠ r (i + 1) → 0 < det3 (r (i + 1) - r i) (v - r i) u)
    (h0 : ∀ v ∈ V, v ≠ r 0 → v ≠ r 1 →
      0 < det3 (r 1 - r 0) (v - r 0) u ∨ det3 (r 1 - r 0) (v - r 0) u = 0 ∧ 0 < σ * ⟪v - r 0, u⟫)
    (hl : ⟪r 1 - r 0, u⟫ = 0) (hn : ⟪r 0, u⟫ < ⟪r (-1), u⟫ ∨ ⟪r 1, u⟫ < ⟪r 2, u⟫)
    (hp : ∀ i j, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ → ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫ →
      ⟪r (j - 1), u⟫ ≤ ⟪r j, u⟫ → ⟪r (j + 1), u⟫ ≤ ⟪r j, u⟫ → False) : HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp at hn
  have hy : 0 < ⟪r 1 - r 0, r 1 - r 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne n1))
  have hl' : ⟪r 0, u⟫ = ⟪r 1, u⟫ := by rw [inner_sub_left] at hl; linarith
  -- the tilt: neither end of the level side is a peak
  obtain ⟨α, k0, k1⟩ : ∃ α : ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), Low (fun i => ⟪r i, u + ε • (α • (r 1 - r 0) + σ • cross (r 1 - r 0) u)⟫) 0) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), Low (fun i => ⟪r i, u + ε • (α • (r 1 - r 0) + σ • cross (r 1 - r 0) u)⟫) 1) := by
    have a1 : (0 : ZMod k) - 1 = -1 := zero_sub 1
    have a2 : (0 : ZMod k) + 1 = 1 := zero_add 1
    have a3 : (1 : ZMod k) - 1 = 0 := sub_self 1
    have a4 : (1 : ZMod k) + 1 = 2 := one_add_one_eq_two
    simp only [Low, a1, a2, a3, a4]
    rcases hn with hn | hn
    · have := inner_tilt (r 1 - r 0) u (-1) σ
      rw [inner_sub_left] at this
      exact ⟨-1, (eventually_lt (.inl hn)).mono fun _ => .inl,
        (eventually_lt (.inr ⟨hl'.symm, by linarith⟩)).mono fun _ => .inl⟩
    · have := inner_tilt (r 1 - r 0) u 1 σ
      rw [inner_sub_left] at this
      exact ⟨1, (eventually_lt (.inr ⟨hl', by linarith⟩)).mono fun _ => .inr,
        (eventually_lt (.inl hn)).mono fun _ => .inr⟩
  set w := α • (r 1 - r 0) + σ • cross (r 1 - r 0) u with hw
  have side : ∀ i, ∀ v ∈ V, v ≠ r i → v ≠ r (i + 1) → TiltSign (r (i + 1) - r i) (v - r i) u w := by
    intro i v hv v1 v2
    by_cases hi : i = 0
    · subst hi
      rw [zero_add] at v2 ⊢
      refine (h0 v hv v1 v2).imp id fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
      rw [hw, det3_tilt hl]; exact mul_pos hy h2
    · exact .inl (hs i hi v hv v1 v2)
  have keep : ∀ i, ¬ (⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ ∧ ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Low (fun i => ⟪r i, u + ε • w⟫) i := by
    intro i h
    rw [not_and_or, not_le, not_le] at h
    rcases h with h | h
    · exact (eventually_lt (.inl h)).mono fun _ => .inl
    · exact (eventually_lt (.inl h)).mono fun _ => .inr
  refine hasInwardMotion_of_tilted_unimodal' V u w hu hk r hr
    (fun i j h1 h2 => side i _ (hr j) (hinj.ne h1) (hinj.ne h2)) (fun y hy h i => side i y hy (h i) (h (i + 1)))
    OnePeak isOpen_onePeak (fun z c hc h i j a b d => ?_) ?_ (fun z hz h => h.isCyclicUnimodal n1 hz)
  · simpa only [Low, mul_lt_mul_iff_right₀ hc] using h i j a b d
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1
    swap
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ h
    obtain ⟨a, b, c⟩ := h
    suffices H : (∀ᶠ ε in 𝓝[>] (0 : ℝ), Low (fun i => ⟪r i, u + ε • w⟫) i) ∨
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Low (fun i => ⟪r i, u + ε • w⟫) j by
      rcases H with H | H
      · exact H.mono fun _ h _ _ _ => .inl h
      · exact H.mono fun _ h _ _ _ => .inr h
    by_cases i0 : i = 0
    · exact .inl (i0 ▸ k0)
    by_cases i1 : i = 1
    · exact .inl (i1 ▸ k1)
    by_cases j0 : j = 0
    · exact .inr (j0 ▸ k0)
    by_cases j1 : j = 1
    · exact .inr (j1 ▸ k1)
    by_cases h1 : ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ ∧ ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫
    · exact .inr (keep j fun h2 => hp i j i0 i1 j0 j1 a b c h1.1 h1.2 h2.1 h2.2)
    · exact .inl (keep i h1)

end Minimality.LevelSide

namespace MinimalityExtra

open Minimality.LevelSide

theorem quadrilateralShadowWithLevelSideIsLocallyRupert : QuadrilateralShadowWithLevelSideIsLocallyRupert := by
  intro V a b c d u σ ha hb hc hd hi hx hl hV
  have hD := det3_ne_zero_of_affineIndependent hi
  rw [add_sub_cancel_left] at hD
  obtain ⟨_, ⟨l', l, hl', hl0, hll, rfl⟩, t, m', m, hm', hm, hmm, e⟩ := hx
  obtain ⟨eq', hab⟩ := coord_of_crossing hl' hl0 hll hmm e
  refine HasInwardMotion.isLocallyRupert ?_
  rcases lt_or_gt_of_ne hD with hD | hD
  · -- look from the other side
    refine hasInwardMotion_of_levelSide (u := -u) (a := m' / l) (b := m / l) (g := -(t / l)) (σ := -σ) ha hb hc hd ?_
      (by rw [eq']; module) (by positivity) (by positivity) hab (by rw [inner_neg_right, hl, neg_zero]) fun v hv v1 v2 v3 v4 => ?_
    · have : Minimality.det3 (b - a) (d - a) (-u) = -Minimality.det3 (b - a) (d - a) u := by
        simp only [det3_expand, PiLp.neg_apply]; ring
      linarith
    · rcases hV v hv v1 v2 v3 v4 with ⟨s, h⟩ | ⟨s, h1, h⟩
      · exact .inl ⟨-s, by rwa [neg_smul_neg]⟩
      · exact .inr ⟨-s, by rwa [neg_mul_neg], by rwa [neg_smul_neg]⟩
  · exact hasInwardMotion_of_levelSide ha hb hc hd hD eq' (by positivity) (by positivity) hab hl hV

theorem altitudeViewWithQuadrilateralShadowIsLocallyRupert : AltitudeViewWithQuadrilateralShadowIsLocallyRupert := by
  intro V a b c d e f ha hb hc hd hf hl hi hx hV
  refine quadrilateralShadowWithLevelSideIsLocallyRupert V a b c d (e - f) (-1) ha hb hc hd hi hx
    (by rw [real_inner_comm, hl]) fun v hv v1 v2 v3 v4 => ?_
  by_cases h : v = e
  · refine .inr ⟨-1, by norm_num, ?_⟩
    rw [h, neg_one_smul, neg_sub, add_sub_cancel]
    exact hf
  · exact .inl (hV v hv v1 v2 v3 v4 h)

theorem levelSideWithHigherNeighborIsLocallyRupert : LevelSideWithHigherNeighborIsLocallyRupert := by
  intro V u σ k r hk hinj hr hs h0 hl hn hp
  have : NeZero k := ⟨by omega⟩
  have n1 : (1 : ZMod k) ≠ 0 := by
    have : Fact (1 < k) := ⟨by omega⟩
    exact one_ne_zero
  simp only [IsStrictSide, det3_eq] at hs h0
  exact (hasInwardMotion_of_higherNeighbor hk n1 hinj hr hs h0 hl hn hp).isLocallyRupert

end MinimalityExtra

end
