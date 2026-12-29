module

public import MinimalityExtra
public import MinimalityExtra.ScreenAxis

/-!
# A level line from a vertex to the opposite edge

A view is good if the level of a corner `T` of the outline meets the outline only in `T` and in the opposite edge `rs`
(`levelLineIsLocallyRupert`, and `levelLineOfRimIsLocallyRupert` for a list of the corners). The motion is a turn about the axis through `T`
that is perpendicular to `rs` on the screen, so the main step (`hasInwardMotion_of_strict`) is an application of the
theorem on such turns, `Minimality.ScreenAxis.hasInwardMotion_of_screenAxis`. A small tilt of the view removes the
ties and the case where the axis meets the edge (`hasInwardMotion`).

A unimodal view has such a level (`exists_levelLine_of_unimodalOutline`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LevelLine

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring))

theorem det_eq_inner (d w u : ℝ³) : det3 d w u = ⟪cross u d, w⟫ := by coords

/-- Cramer's rule in the picture along `u`. -/
theorem cramer_inner (a b d u m : ℝ³) :
    det3 d b u * ⟪m, a⟫ = det3 d a u * ⟪m, b⟫ + det3 a b u * ⟪m, d⟫ - det3 a b d * ⟪m, u⟫ := by coords

theorem cramer_inner' (a b w u m : ℝ³) :
    det3 a b u * ⟪m, w⟫ = det3 w b u * ⟪m, a⟫ + det3 a w u * ⟪m, b⟫ + det3 a b w * ⟪m, u⟫ := by coords

theorem cramer_det (a b d w u : ℝ³) :
    det3 a b u * det3 d w u = det3 w b u * det3 d a u + det3 a w u * det3 d b u := by coords

/-- Twice the area of a triangle in the picture along `u`, from the next corner. -/
private theorem area_next (a b c u : ℝ³) : det3 (b - a) (c - a) u = det3 (c - b) (a - b) u := by coords

private theorem area_neg_view (a b u : ℝ³) : det3 a b (-u) = det3 b a u := by coords

private theorem area_neg_base (a b w u : ℝ³) : det3 (a - b) w (-u) = det3 (b - a) w u := by coords

private theorem area_swap (a b u : ℝ³) : det3 b a u = -det3 a b u := by coords

private theorem det3_self (a u : ℝ³) : det3 a a u = 0 := by coords

theorem inner_cross_cross (m u d w : ℝ³) (h : ⟪m, u⟫ = 0) : ⟪m, cross (cross u d) w⟫ = ⟪m, d⟫ * ⟪u, w⟫ := by
  have e : ⟪m, cross (cross u d) w⟫ = ⟪m, d⟫ * ⟪u, w⟫ - ⟪m, u⟫ * ⟪d, w⟫ := by coords
  rw [e, h, zero_mul, sub_zero]

theorem inner_cross_cross' (m u d w : ℝ³) (h : ⟪m, u⟫ = 0) : ⟪m, cross (cross d u) w⟫ = -(⟪m, d⟫ * ⟪u, w⟫) := by
  have e : ⟪m, cross (cross d u) w⟫ = -(⟪m, d⟫ * ⟪u, w⟫) + ⟪m, u⟫ * ⟪d, w⟫ := by coords
  rw [e, h, zero_mul, add_zero]

theorem cross_ne_zero {d w u : ℝ³} (h : det3 d w u ≠ 0) : cross u d ≠ 0 := by
  intro h0; rw [det_eq_inner, h0, inner_zero_left] at h; exact h rfl

/-- A vector orthogonal to `u` and `d` is a multiple of `u × d`. -/
theorem eq_smul_cross {m u d : ℝ³} (hz : cross u d ≠ 0) (hu : ⟪m, u⟫ = 0) (hd : ⟪m, d⟫ = 0) :
    ∃ c : ℝ, m = c • cross u d := by
  have e : ⟪cross u d, cross u d⟫ • m = ⟪m, cross u d⟫ • cross u d + ⟪m, u⟫ • (⟪d, d⟫ • u - ⟪u, d⟫ • d) +
      ⟪m, d⟫ • (⟪u, u⟫ • d - ⟪u, d⟫ • u) := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords
  rw [hu, hd, zero_smul, zero_smul, add_zero, add_zero] at e
  have hz' : ⟪cross u d, cross u d⟫ ≠ 0 := inner_self_ne_zero.2 hz
  exact ⟨(⟪cross u d, cross u d⟫)⁻¹ * ⟪m, cross u d⟫, by rw [mul_smul, ← e, inv_smul_smul₀ hz']⟩

/-- A vector whose shadow is parallel to the shadow of `d` is in the plane of `u` and `d`. -/
theorem exists_comb {d w u : ℝ³} (hz : cross u d ≠ 0) (h : det3 d w u = 0) :
    ∃ t c : ℝ, w = c • d + t • u := by
  have e : ⟪cross u d, cross u d⟫ • w = det3 u w (cross u d) • d + det3 w d (cross u d) • u +
      det3 d w u • cross u d := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords
  have hz' : ⟪cross u d, cross u d⟫ ≠ 0 := inner_self_ne_zero.2 hz
  rw [h, zero_smul, add_zero] at e
  refine ⟨(⟪cross u d, cross u d⟫)⁻¹ * det3 w d (cross u d), (⟪cross u d, cross u d⟫)⁻¹ * det3 u w (cross u d), ?_⟩
  rw [mul_smul, mul_smul, ← smul_add, ← e, inv_smul_smul₀ hz']

variable {V : Finset ℝ³} {u d s T : ℝ³} {σ : ℝ}

/-- A linear function that is constant on a finite set is constant on its hull. -/
theorem inner_eq_of_hull {A : Finset ℝ³} {φ x : ℝ³} {c : ℝ} (h : ∀ v ∈ A, ⟪φ, v⟫ = c)
    (hx : x ∈ convexHull ℝ (A : Set ℝ³)) : ⟪φ, x⟫ = c := by
  have h1 := Minimality.EdgeShadow.le_of_mem_convexHull hx fun v hv => (h v hv).le
  have h2 := Minimality.EdgeShadow.le_of_mem_convexHull (n := -φ) (m := -c) hx
    fun v hv => by rw [inner_neg_left, h v hv]
  rw [inner_neg_left] at h2
  linarith

/-- The direction in which a corner moves. On the side of `d`, the depth relative to `T` has the sign of `σ`, and on
the other side it has the opposite sign. -/
theorem side_sign (hr : s + d ∈ V) (hs : s ∈ V) (hT : T ∈ V)
    (hlow : ∀ v ∈ V, 0 ≤ det3 d (v - s) u) (hhigh : ∀ v ∈ V, det3 d (v - T) u ≤ 0)
    (hcl : ∀ v ∈ V, v = T ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - s) (T - s) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < det3 (T - (s + d)) (v - (s + d)) u ∧ σ * ⟪u, v - T⟫ < 0))
    {m : ℝ³} (hmu : ⟪m, u⟫ = 0) (hmd : ⟪m, d⟫ ≠ 0) {v : ℝ³} (hv : v ∈ V) (hmax : ∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) :
    v = T ∨ 0 < ⟪m, d⟫ * (σ * ⟪u, v - T⟫) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmd
  have hl := hlow v hv
  have hh : det3 d (v - s) u ≤ det3 d (T - s) u := by
    have e : det3 d (v - s) u - det3 d (T - s) u = det3 d (v - T) u := by coords
    linarith [hhigh v hv]
  have hmT : ⟪m, T - s⟫ ≤ ⟪m, v - s⟫ := by rw [inner_sub_right, inner_sub_right]; linarith [hmax T hT]
  rcases hcl v hv with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · obtain ⟨w, hw, hlt⟩ := h m hm0 hmu
    exact absurd (hmax w hw) (not_le.2 hlt)
  · refine Or.inr (mul_pos (lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hmd.symm) h2)
    have e := cramer_inner (v - s) (T - s) d u m
    rw [hmu, mul_zero, sub_zero] at e
    have h0 : 0 ≤ ⟪m, v - s⟫ := by rw [inner_sub_right]; linarith [hmax s hs]
    linarith only [e, mul_neg_of_pos_of_neg h1 hneg, mul_le_mul_of_nonneg_left hmT hl, mul_nonneg (sub_nonneg.2 hh) h0]
  · refine Or.inr (mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hmd) h2)
    have e : det3 d (T - s) u * ⟪m, v - (s + d)⟫ = det3 d (v - s) u * ⟪m, T - (s + d)⟫ -
        det3 (T - (s + d)) (v - (s + d)) u * ⟪m, d⟫ - det3 (v - (s + d)) (T - (s + d)) d * ⟪m, u⟫ := by coords
    rw [hmu, mul_zero, sub_zero] at e
    have h0 : 0 ≤ ⟪m, v - (s + d)⟫ := by rw [inner_sub_right]; linarith [hmax _ hr]
    have h3 : ⟪m, T - (s + d)⟫ ≤ ⟪m, v - (s + d)⟫ := by
      rw [inner_sub_right, inner_sub_right]; linarith [hmax T hT]
    linarith only [e, mul_pos h1 hpos, mul_le_mul_of_nonneg_left h3 hl, mul_nonneg (sub_nonneg.2 hh) h0]

/-- **The strict case.** The lowest vertices are on the line `s + ℝ d`, the highest ones on the line `T + ℝ d`, and the axis
of the turn does not meet the first line. -/
theorem hasInwardMotion_of_strict (hr : s + d ∈ V) (hs : s ∈ V) (hT : T ∈ V) (hdet : 0 < det3 d (T - s) u)
    (hax : ⟪cross (cross u d) d, T - s⟫ ≠ 0)
    (hlow : ∀ v ∈ V, 0 ≤ det3 d (v - s) u ∧ (det3 d (v - s) u = 0 → ∃ c : ℝ, v = s + c • d))
    (hhigh : ∀ v ∈ V, det3 d (v - T) u ≤ 0 ∧ (det3 d (v - T) u = 0 → ∃ c : ℝ, v = T + c • d))
    (hcl : ∀ v ∈ V, v = T ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - s) (T - s) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < det3 (T - (s + d)) (v - (s + d)) u ∧ σ * ⟪u, v - T⟫ < 0)) :
    Minimality.HasInwardMotion V := by
  classical
  have hz := cross_ne_zero hdet.ne'
  have hu : u ≠ 0 := by
    rintro rfl
    exact hdet.ne' (by simp [det3])
  have side := fun {m : ℝ³} (hmu : ⟪m, u⟫ = 0) (hmd : ⟪m, d⟫ ≠ 0) {v : ℝ³} (hv : v ∈ V) hmax =>
    side_sign hr hs hT (fun v hv => (hlow v hv).1) (fun v hv => (hhigh v hv).1) hcl hmu hmd hv hmax
  have hsw : cross d u = -cross u d := by ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords
  set φ := cross (cross u d) d with hφ
  have hφd : ⟪φ, d⟫ = 0 := by rw [hφ]; coords
  have hφn : ⟪φ, cross u d⟫ = 0 := by rw [hφ]; coords
  -- the lowest and the highest vertices
  set A := V.filter fun v => det3 d (v - s) u = 0 with hA
  set B := V.filter fun v => det3 d (v - T) u = 0 with hB
  have hφA : ∀ v ∈ A, ⟪φ, v⟫ = ⟪φ, s⟫ := fun v hv => by
    obtain ⟨c, hc⟩ := (hlow v (mem_filter.1 hv).1).2 (mem_filter.1 hv).2
    rw [hc, inner_add_right, real_inner_smul_right, hφd, mul_zero, add_zero]
  have hφB : ∀ v ∈ B, ⟪φ, v⟫ = ⟪φ, T⟫ := fun v hv => by
    obtain ⟨c, hc⟩ := (hhigh v (mem_filter.1 hv).1).2 (mem_filter.1 hv).2
    rw [hc, inner_add_right, real_inner_smul_right, hφd, mul_zero, add_zero]
  rw [inner_sub_right] at hax
  have hsep : ∀ x ∈ convexHull ℝ (A : Set ℝ³), ∀ y ∈ convexHull ℝ (B : Set ℝ³), ∀ t : ℝ,
      x + t • cross u d ≠ y := fun x hx y hy t h => by
    have h1 := inner_eq_of_hull hφA hx
    have h2 := inner_eq_of_hull hφB hy
    rw [← h, inner_add_right, real_inner_smul_right, hφn, mul_zero, add_zero, h1] at h2
    exact hax (by rw [h2, sub_self])
  have hAm : ∀ v ∈ V, ⟪cross u d, v⟫ ≤ ⟪cross u d, s⟫ → v ∈ A := fun v hv h => by
    refine mem_filter.2 ⟨hv, le_antisymm ?_ (hlow v hv).1⟩
    rw [det_eq_inner, inner_sub_right]; linarith
  have hBm : ∀ v ∈ V, ⟪cross u d, T⟫ ≤ ⟪cross u d, v⟫ → v ∈ B := fun v hv h => by
    refine mem_filter.2 ⟨hv, le_antisymm (hhigh v hv).1 ?_⟩
    rw [det_eq_inner, inner_sub_right]; linarith
  have hflat : ⟪cross u d, s⟫ ≠ ⟪cross u d, T⟫ := by
    rw [det_eq_inner, inner_sub_right] at hdet; intro h; linarith
  have hmd : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • cross u d) → ⟪m, d⟫ ≠ 0 := fun m hmu hm h => by
    obtain ⟨c, hc⟩ := eq_smul_cross hz hmu h
    exact hm c hc
  rcases le_total σ 0 with hσ | hσ
  · refine Minimality.ScreenAxis.hasInwardMotion_of_screenAxis (A := A) (B := B) (n := cross u d) (o := T) hu
      ⟨s, hs, T, hT, hflat⟩ (fun m hmu hm v hv hmax => (side hmu (hmd m hmu hm) hv hmax).imp id fun h => ?_)
      (fun v hv h => Or.inl (hAm v hv (h s hs))) (fun v hv h => Or.inl (hBm v hv (h T hT))) hsep
    refine lt_of_eq_of_lt (inner_cross_cross m u d (v - T) hmu) ?_
    by_contra! hc
    linarith only [h, mul_nonneg (neg_nonneg.2 hσ) hc]
  · refine Minimality.ScreenAxis.hasInwardMotion_of_screenAxis (A := B) (B := A) (n := cross d u) (o := T) hu
      ⟨s, hs, T, hT, by rw [hsw, inner_neg_left, inner_neg_left]; exact fun h => hflat (neg_injective h)⟩
      (fun m hmu hm v hv hmax => (side hmu (hmd m hmu fun c hc => hm (-c) (by rw [hc, hsw, smul_neg, neg_smul, neg_neg]))
        hv hmax).imp id fun h => ?_)
      (fun v hv h => Or.inl (hBm v hv ?_)) (fun v hv h => Or.inl (hAm v hv ?_)) ?_
    · refine lt_of_eq_of_lt (inner_cross_cross' m u d (v - T) hmu) ?_
      by_contra! hc
      linarith only [h, mul_nonneg hσ hc]
    · have := h T hT; rw [hsw, inner_neg_left, inner_neg_left] at this; linarith
    · have := h s hs; rw [hsw, inner_neg_left, inner_neg_left] at this; linarith
    · intro x hx y hy t h
      exact hsep y hy x hx t (by rw [← h, hsw, smul_neg, neg_add_cancel_right])

/-- A point strictly inside the shadow stays there if the view changes a little. -/
theorem inside_eventually {v : ℝ³} (z : ℝ³)
    (h : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ m : ℝ³, m ≠ 0 → ⟪m, u + ε • z⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫ := by
  have loc : ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ q : ℝ × ℝ³ in 𝓝 ((0 : ℝ), m),
      ⟪q.2, u + q.1 • z⟫ = 0 → ∃ w ∈ V, ⟪q.2, v⟫ < ⟪q.2, w⟫ := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    by_cases hmu : ⟪m, u⟫ = 0
    · obtain ⟨w, hw, hlt⟩ := h m hm0 hmu
      have h1 : Continuous fun q : ℝ × ℝ³ => ⟪q.2, v⟫ := by fun_prop
      have h2 : Continuous fun q : ℝ × ℝ³ => ⟪q.2, w⟫ := by fun_prop
      exact (h1.continuousAt.eventually_lt h2.continuousAt hlt).mono fun q hq _ => ⟨w, hw, hq⟩
    · have hc : Continuous fun q : ℝ × ℝ³ => ⟪q.2, u + q.1 • z⟫ := by fun_prop
      exact (hc.continuousAt.eventually_ne (by simpa using hmu)).mono fun q hq h0 => absurd h0 hq
  refine ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε m => ⟪m, u + ε • z⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) loc).mono fun ε hε m hm hmu => ?_
  have hn : 0 < ‖m‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hm)
  obtain ⟨w, hw, hlt⟩ := hε (‖m‖⁻¹ • m) (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)])
    (by rw [real_inner_smul_left, hmu, mul_zero])
  rw [real_inner_smul_left, real_inner_smul_left] at hlt
  exact ⟨w, hw, lt_of_mul_lt_mul_left hlt hn.le⟩

/-- **The general case**, by a small tilt of the view towards `u × d`. -/
theorem hasInwardMotion (hr : s + d ∈ V) (hs : s ∈ V) (hT : T ∈ V) (hdet : 0 < det3 d (T - s) u)
    (hlow : ∀ v ∈ V, 0 ≤ det3 d (v - s) u ∧
      (det3 d (v - s) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v + t • u = s + c • d))
    (hhigh : ∀ v ∈ V, det3 d (v - T) u ≤ 0 ∧
      (det3 d (v - T) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v - t • u = T + c • d))
    (hcl : ∀ v ∈ V, v = T ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - s) (T - s) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < det3 (T - (s + d)) (v - (s + d)) u ∧ σ * ⟪u, v - T⟫ < 0)) :
    Minimality.HasInwardMotion V := by
  classical
  set z := cross u d with hz
  have hz0 : z ≠ 0 := cross_ne_zero hdet.ne'
  have hzz : 0 < ⟪z, z⟫ := real_inner_self_pos.2 hz0
  have hd0 : d ≠ 0 := by rintro rfl; exact hdet.ne' (by simp [det3])
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd0
  have pos : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε := fun g hg h0 =>
    (hg.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have cdet : ∀ a b : ℝ³, Continuous fun ε : ℝ => det3 a b (u + ε • z) := fun a b => by
    simp only [det3]; fun_prop
  have cdep : ∀ a : ℝ³, Continuous fun ε : ℝ => σ * ⟪u + ε • z, a⟫ := fun a => by fun_prop
  have tilt : ∀ (ε t c : ℝ), det3 d (c • d - t • u) (u + ε • z) = ε * t * ⟪z, z⟫ := fun ε t c => by
    rw [hz]; coords
  have ev0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ev1 := pos _ (cdet d (T - s)) (by simpa using hdet)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪cross (cross (u + ε • z) d) d, T - s⟫ ≠ 0 := by
    have e : ∀ ε : ℝ, ⟪cross (cross (u + ε • z) d) d, T - s⟫ =
        ⟪cross z d, T - s⟫ - ε * (⟪d, d⟫ * det3 d (T - s) u) := fun ε => by rw [hz]; coords
    have hp := mul_pos hdd hdet
    by_cases h0 : ⟪cross z d, T - s⟫ = 0
    · filter_upwards [ev0] with ε hε
      rw [e, h0, zero_sub, neg_ne_zero]
      exact (mul_pos hε hp).ne'
    · have hc : Continuous fun ε : ℝ => ⟪cross z d, T - s⟫ - ε * (⟪d, d⟫ * det3 d (T - s) u) := by fun_prop
      have h1 := hc.continuousAt.eventually_ne (x := 0) (y := 0) (by rwa [zero_mul, sub_zero])
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds]
        with ε hε
      rw [e]; exact hε
  have ev3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, 0 ≤ det3 d (v - s) (u + ε • z) ∧
      (det3 d (v - s) (u + ε • z) = 0 → ∃ c : ℝ, v = s + c • d) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    rcases (hlow v hv).1.eq_or_lt with h | h
    · obtain ⟨t, c, ht, hv'⟩ := (hlow v hv).2 h.symm
      have e : v - s = c • d - t • u := by
        rw [← add_right_cancel_iff (a := t • u), ← sub_eq_zero]
        rw [← sub_eq_zero] at hv'
        rw [← hv']; abel
      filter_upwards [ev0] with ε hε
      rw [e, tilt]
      refine ⟨by positivity, fun h0 => ⟨c, ?_⟩⟩
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact (mul_eq_zero.1 h1).resolve_left hε.ne'
        · exact absurd h1 hzz.ne'
      rw [ht0, zero_smul, add_zero] at hv'
      exact hv'
    · filter_upwards [pos _ (cdet d (v - s)) (by simpa using h)] with ε hε
      exact ⟨hε.le, fun h0 => absurd h0 hε.ne'⟩
  have ev4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, det3 d (v - T) (u + ε • z) ≤ 0 ∧
      (det3 d (v - T) (u + ε • z) = 0 → ∃ c : ℝ, v = T + c • d) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    rcases (hhigh v hv).1.eq_or_lt with h | h
    · obtain ⟨t, c, ht, hv'⟩ := (hhigh v hv).2 h
      have e : v - T = c • d - (-t) • u := by rw [← sub_eq_zero] at hv' ⊢; rw [← hv', neg_smul]; abel
      filter_upwards [ev0] with ε hε
      rw [e, tilt]
      refine ⟨by linarith only [mul_nonneg (mul_nonneg hε.le ht) hzz.le], fun h0 => ⟨c, ?_⟩⟩
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hε.ne')
        · exact absurd h1 hzz.ne'
      rw [ht0, zero_smul, sub_zero] at hv'
      exact hv'
    · filter_upwards [pos _ (cdet d (v - T)).neg (by simpa using h)] with ε hε
      have hε' : det3 d (v - T) (u + ε • z) < 0 := neg_pos.1 hε
      exact ⟨hε'.le, fun h0 => absurd h0 hε'.ne⟩
  have ev5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, v = T ∨
      (∀ m : ℝ³, m ≠ 0 → ⟪m, u + ε • z⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - s) (T - s) (u + ε • z) ∧ 0 < σ * ⟪u + ε • z, v - T⟫) ∨
      (0 < det3 (T - (s + d)) (v - (s + d)) (u + ε • z) ∧ σ * ⟪u + ε • z, v - T⟫ < 0) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    rcases hcl v hv with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact ((inside_eventually z h).filter_mono nhdsWithin_le_nhds).mono fun _ h => Or.inr (Or.inl h)
    · filter_upwards [pos _ (cdet (v - s) (T - s)) (by simpa using h1), pos _ (cdep (v - T)) (by simpa using h2)]
        with ε e1 e2
      exact Or.inr (Or.inr (Or.inl ⟨e1, e2⟩))
    · filter_upwards [pos _ (cdet (T - (s + d)) (v - (s + d))) (by simpa using h1),
        pos _ (cdep (v - T)).neg (by simpa using h2)] with ε e1 e2
      exact Or.inr (Or.inr (Or.inr ⟨e1, neg_pos.1 e2⟩))
  obtain ⟨ε, h1, h2, h3, h4, h5⟩ := (ev1.and (ev2.and (ev3.and (ev4.and ev5)))).exists
  exact hasInwardMotion_of_strict hr hs hT h1 h2 h3 h4 h5

/-- `hasInwardMotion` in terms of the ends `r`, `s` of the edge. -/
theorem hasInwardMotion_of_levelLine {r : ℝ³} (hr : r ∈ V) (hs : s ∈ V) (hT : T ∈ V)
    (hdet : 0 < det3 (r - s) (T - s) u)
    (hlow : ∀ v ∈ V, 0 ≤ det3 (r - s) (v - s) u ∧
      (det3 (r - s) (v - s) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v + t • u = s + c • (r - s)))
    (hhigh : ∀ v ∈ V, det3 (r - s) (v - T) u ≤ 0 ∧
      (det3 (r - s) (v - T) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v - t • u = T + c • (r - s)))
    (hcl : ∀ v ∈ V, v = T ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - s) (T - s) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < det3 (T - r) (v - r) u ∧ σ * ⟪u, v - T⟫ < 0)) :
    Minimality.HasInwardMotion V := by
  have e : s + (r - s) = r := by abel
  exact hasInwardMotion (d := r - s) (by rwa [e]) hs hT hdet hlow hhigh (by rwa [e])

/-- The corners of the outline turn counterclockwise around `y 0`. -/
private theorem corners_turn {k : ℕ} {y : ℕ → ℝ³} (hV : ∀ i < k, y i ∈ V) (hinj : ∀ i < k, ∀ j < k, y i = y j → i = j)
    (hsup : ∀ i < k, ∀ v ∈ V, v ≠ y i → v ≠ y (i + 1) → 0 < det3 (y (i + 1) - y i) (v - y i) u)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < k) : 0 < det3 (y i - y 0) (y j - y 0) u := by
  have hne : ∀ i < k, ∀ j < k, i ≠ j → y i ≠ y j := fun i hi j hj h e => h (hinj i hi j hj e)
  have hT := hV 0 (by omega)
  have hE1 : ∀ v ∈ V, v ≠ y 0 → v ≠ y 1 → 0 < det3 (y 1 - y 0) (v - y 0) u := hsup 0 (by omega)
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
    intro hj
    rw [area_next]
    exact hsup i (by omega) (y 0) hT (hne 0 (by omega) i (by omega) (by omega)) (hne 0 (by omega) _ hj (by omega))
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : 0 < det3 (y j - y 0) (y (j + 1) - y 0) u := by
      rw [area_next]
      exact hsup j (by omega) (y 0) hT (hne 0 (by omega) j (by omega) (by omega)) (hne 0 (by omega) _ hj (by omega))
    have pj := hE1 (y j) (hV j (by omega)) (hne _ (by omega) _ (by omega) (by omega))
      (hne _ (by omega) _ (by omega) (by omega))
    have pj1 := hE1 (y (j + 1)) (hV _ hj) (hne _ (by omega) _ (by omega) (by omega))
      (hne _ (by omega) _ (by omega) (by omega))
    have pi : 0 ≤ det3 (y 1 - y 0) (y i - y 0) u := by
      rcases eq_or_ne i 1 with rfl | h
      · exact (det3_self _ _).ge
      · exact (hE1 (y i) (hV i (by omega)) (hne _ (by omega) _ (by omega) (by omega))
          (hne _ (by omega) _ (by omega) (by omega))).le
    have e : det3 (y 1 - y 0) (y j - y 0) u * det3 (y i - y 0) (y (j + 1) - y 0) u =
        det3 (y 1 - y 0) (y i - y 0) u * det3 (y j - y 0) (y (j + 1) - y 0) u +
        det3 (y 1 - y 0) (y (j + 1) - y 0) u * det3 (y i - y 0) (y j - y 0) u := by coords
    exact (mul_pos_iff_of_pos_left pj).1 (by rw [e]; linarith only [mul_nonneg pi h2.le, mul_pos pj1 h1])

/-- **The corners of the outline are given.** -/
theorem hasInwardMotion_of_rim {k a : ℕ} {y : ℕ → ℝ³} (ha : 1 ≤ a) (hak : a + 1 < k) (hyk : y k = y 0)
    (hV : ∀ i < k, y i ∈ V) (hinj : ∀ i < k, ∀ j < k, y i = y j → i = j)
    (hsup : ∀ i < k, ∀ v ∈ V, v ≠ y i → v ≠ y (i + 1) → 0 < det3 (y (i + 1) - y i) (v - y i) u)
    (hleft : ∀ i, 1 ≤ i → i ≤ a → σ * ⟪u, y i - y 0⟫ < 0)
    (hright : ∀ i, a < i → i < k → 0 < σ * ⟪u, y i - y 0⟫)
    (ht1 : det3 (y (a + 1) - y a) (y 1 - y 0) u ≤ 0)
    (ht2 : det3 (y (a + 1) - y a) (y (k - 1) - y 0) u ≤ 0) :
    Minimality.HasInwardMotion V := by
  classical
  have hne : ∀ i < k, ∀ j < k, i ≠ j → y i ≠ y j := fun i hi j hj h e => h (hinj i hi j hj e)
  have hk1 : y (k - 1 + 1) = y 0 := by rw [Nat.sub_add_cancel (by omega), hyk]
  have hT := hV 0 (by omega)
  have hs := hV a (by omega)
  have hr := hV (a + 1) hak
  -- the two edges at `y 0`
  have hE1 : ∀ v ∈ V, v ≠ y 0 → v ≠ y 1 → 0 < det3 (y 1 - y 0) (v - y 0) u := hsup 0 (by omega)
  have hE2 : ∀ v ∈ V, v ≠ y (k - 1) → v ≠ y 0 → 0 < det3 (v - y 0) (y (k - 1) - y 0) u := fun v hv h1 h2 => by
    have h := hsup (k - 1) (by omega) v hv h1 (by rwa [hk1])
    rwa [hk1, area_next] at h
  have fan := fun i j hi hij hj => corners_turn hV hinj hsup (i := i) (j := j) hi hij hj
  have hdet : 0 < det3 (y (a + 1) - y a) (y 0 - y a) u :=
    hsup a (by omega) _ hT (hne _ (by omega) _ (by omega) (by omega)) (hne _ (by omega) _ hak (by omega))
  -- `y 0` is a farthest corner, and at most one other vertex is equally far
  have hE := fan 1 (k - 1) one_pos (by omega) (by omega)
  have key := fun v => cramer_det (y 1 - y 0) (y (k - 1) - y 0) (y (a + 1) - y a) (v - y 0) u
  have hw1 : ∀ v ∈ V, 0 ≤ det3 (y 1 - y 0) (v - y 0) u ∧ (det3 (y 1 - y 0) (v - y 0) u = 0 → v = y 0 ∨ v = y 1) := by
    intro v hv
    by_cases h0 : v = y 0
    · exact ⟨by rw [h0, sub_self]; simp [det3], fun _ => Or.inl h0⟩
    by_cases h1 : v = y 1
    · exact ⟨by rw [h1, det3_self], fun _ => Or.inr h1⟩
    · have := hE1 v hv h0 h1
      exact ⟨this.le, fun h => absurd h this.ne'⟩
  have hw2 : ∀ v ∈ V, 0 ≤ det3 (v - y 0) (y (k - 1) - y 0) u ∧
      (det3 (v - y 0) (y (k - 1) - y 0) u = 0 → v = y 0 ∨ v = y (k - 1)) := by
    intro v hv
    by_cases h0 : v = y 0
    · exact ⟨by rw [h0, sub_self]; simp [det3], fun _ => Or.inl h0⟩
    by_cases h1 : v = y (k - 1)
    · exact ⟨by rw [h1, det3_self], fun _ => Or.inr h1⟩
    · have := hE2 v hv h1 h0
      exact ⟨this.le, fun h => absurd h this.ne'⟩
  have hfar : ∀ v ∈ V, det3 (y (a + 1) - y a) (v - y 0) u ≤ 0 := fun v hv => by
    by_contra! hc
    linarith only [key v, mul_pos hE hc, mul_nonneg (hw1 v hv).1 (neg_nonneg.2 ht2), mul_nonneg (hw2 v hv).1 (neg_nonneg.2 ht1)]
  obtain ⟨q, hq⟩ : ∃ q, ∀ v ∈ V, det3 (y (a + 1) - y a) (v - y 0) u = 0 → v = y 0 ∨ v = q := by
    rcases ht2.eq_or_lt with h2 | h2
    · have h1 : det3 (y (a + 1) - y a) (y 1 - y 0) u ≠ 0 := fun h1 => by
        have h := key (y a)
        rw [h1, h2, mul_zero, mul_zero, add_zero] at h
        have e : det3 (y (a + 1) - y a) (y a - y 0) u = -det3 (y (a + 1) - y a) (y 0 - y a) u := by coords
        rw [e] at h
        linarith only [h, mul_pos hE hdet]
      refine ⟨y (k - 1), fun v hv h => (hw2 v hv).2 ?_⟩
      have := key v
      rw [h, h2, mul_zero, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right h1
    · refine ⟨y 1, fun v hv h => (hw1 v hv).2 (le_antisymm ?_ (hw1 v hv).1)⟩
      have := key v
      rw [h, mul_zero] at this
      by_contra! hc
      linarith only [this, mul_pos hc (neg_pos.2 h2), mul_nonneg (hw2 v hv).1 (neg_nonneg.2 ht1)]
  have hbase : ∀ v ∈ V, 0 ≤ det3 (y (a + 1) - y a) (v - y a) u ∧
      (det3 (y (a + 1) - y a) (v - y a) u = 0 → v = y a ∨ v = y (a + 1)) := by
    intro v hv
    by_cases h0 : v = y a
    · exact ⟨by rw [h0, sub_self]; simp [det3], fun _ => Or.inl h0⟩
    by_cases h1 : v = y (a + 1)
    · exact ⟨by rw [h1, det3_self], fun _ => Or.inr h1⟩
    · have := hsup a (by omega) v hv h0 h1
      exact ⟨this.le, fun h => absurd h this.ne'⟩
  -- the three kinds of vertices
  have hcl : ∀ v ∈ V, v = y 0 ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < det3 (v - y a) (y 0 - y a) u ∧ 0 < σ * ⟪u, v - y 0⟫) ∨
      (0 < det3 (y 0 - y (a + 1)) (v - y (a + 1)) u ∧ σ * ⟪u, v - y 0⟫ < 0) := by
    intro v hv
    by_cases hrim : ∃ i < k, v = y i
    · obtain ⟨i, hi, rfl⟩ := hrim
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact Or.inl rfl
      rcases le_or_gt i a with hia | hia
      · refine Or.inr (Or.inr (Or.inr ⟨?_, hleft i hi0 hia⟩))
        rw [area_next]; exact fan i (a + 1) hi0 (by omega) hak
      · refine Or.inr (Or.inr (Or.inl ⟨?_, hright i hia hi⟩))
        rw [← area_next]; exact fan a i (by omega) hia hi
    · push Not at hrim
      refine Or.inr (Or.inl fun m hm hmu => ?_)
      by_contra! hc
      -- a corner that is extreme in the direction `m`, and its neighbors
      obtain ⟨j, hj, hjm⟩ := (range k).exists_max_image (fun i => ⟪m, y i⟫) ⟨0, mem_range.2 (by omega)⟩
      rw [mem_range] at hj
      have hjm' : ∀ i < k, ⟪m, y i⟫ ≤ ⟪m, y j⟫ := fun i hi => hjm i (mem_range.2 hi)
      obtain ⟨p, hp, hpj⟩ : ∃ p < k, y (p + 1) = y j := by
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact ⟨k - 1, by omega, hk1⟩
        · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h0]⟩
      obtain ⟨n, hn, hnj⟩ : ∃ n < k, y (j + 1) = y n := by
        rcases Nat.lt_or_ge (j + 1) k with h | h
        · exact ⟨j + 1, h, rfl⟩
        · exact ⟨0, by omega, by rw [show j + 1 = k by omega, hyk]⟩
      have d1 := hsup j hj v hv (hrim j hj) (by rw [hnj]; exact hrim n hn)
      have d2 := hsup p hp v hv (hrim p hp) (by rw [hpj]; exact hrim j hj)
      rw [hnj] at d1
      rw [hpj, area_next] at d2
      have m1 : ⟪m, y n - y j⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hjm' n hn]
      have m2 : ⟪m, y p - y j⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hjm' p hp]
      have m3 : 0 ≤ ⟪m, v - y j⟫ := by rw [inner_sub_right]; linarith [hc _ (hV j hj)]
      have hpos : 0 < det3 (y n - y j) (y p - y j) u := by
        have := hsup j hj (y p) (hV p hp) (fun h => by rw [h, sub_self] at d2; simp [det3] at d2) (fun h => by
          rw [h, hnj, area_swap] at d2; linarith)
        rwa [hnj] at this
      -- `m` is zero on both edges, so it is zero
      have c1 := cramer_inner' (y n - y j) (y p - y j) (v - y j) u m
      rw [hmu, mul_zero, add_zero] at c1
      have z1 : ⟪m, y n - y j⟫ = 0 := by
        by_contra hne0
        linarith only [c1, mul_pos d2 (neg_pos.2 (lt_of_le_of_ne m1 hne0)), mul_nonneg d1.le (neg_nonneg.2 m2), mul_nonneg hpos.le m3]
      have z2 : ⟪m, y p - y j⟫ = 0 := by
        by_contra hne0
        linarith only [c1, mul_pos d1 (neg_pos.2 (lt_of_le_of_ne m2 hne0)), mul_nonneg d2.le (neg_nonneg.2 m1), mul_nonneg hpos.le m3]
      have c2 := cramer_inner m (y p - y j) (y n - y j) u m
      rw [hmu, z1, z2, mul_zero, mul_zero, mul_zero, add_zero, sub_zero] at c2
      exact hm (inner_self_eq_zero.1 ((mul_eq_zero.1 c2).resolve_left hpos.ne'))
  have hz := cross_ne_zero hdet.ne'
  have e1 : y a + (1 : ℝ) • (y (a + 1) - y a) = y (a + 1) := by rw [one_smul]; abel
  have e2 : y (a + 1) + (1 : ℝ) • (y a - y (a + 1)) = y a := by rw [one_smul]; abel
  -- the equally far vertex decides from which side we look
  have hq' : ∃ t c : ℝ, det3 (y (a + 1) - y a) (q - y 0) u = 0 → q - y 0 = c • (y (a + 1) - y a) + t • u := by
    by_cases h : det3 (y (a + 1) - y a) (q - y 0) u = 0
    · obtain ⟨t, c, h⟩ := exists_comb hz h
      exact ⟨t, c, fun _ => h⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  obtain ⟨t, c, htc⟩ := hq'
  rcases le_total 0 t with ht | ht
  · refine hasInwardMotion_of_levelLine (σ := σ) hr hs hT hdet (fun v hv => ⟨(hbase v hv).1, fun h => ?_⟩)
      (fun v hv => ⟨hfar v hv, fun h => ?_⟩) hcl
    · rcases (hbase v hv).2 h with rfl | rfl
      · exact ⟨0, 0, le_rfl, by simp⟩
      · exact ⟨0, 1, le_rfl, by rw [e1, zero_smul, add_zero]⟩
    · rcases hq v hv h with rfl | rfl
      · exact ⟨0, 0, le_rfl, by simp⟩
      · refine ⟨t, c, ht, ?_⟩
        have h' := htc h
        rw [← sub_eq_zero] at h' ⊢
        rw [← h']; abel
  · have n1 : ∀ v, det3 (y a - y (a + 1)) (v - y (a + 1)) (-u) = det3 (y (a + 1) - y a) (v - y a) u := fun v => by
      rw [area_neg_view, ← area_next]
    have n4 : ∀ w : ℝ³, σ * ⟪-u, w⟫ = -(σ * ⟪u, w⟫) := fun w => by rw [inner_neg_left, mul_neg]
    refine hasInwardMotion_of_levelLine (u := -u) (σ := σ) hs hr hT (by rw [n1]; exact hdet)
      (fun v hv => ⟨by rw [n1]; exact (hbase v hv).1, fun h => ?_⟩)
      (fun v hv => ⟨by rw [area_neg_base]; exact hfar v hv, fun h => ?_⟩) (fun v hv => ?_)
    · rw [n1] at h
      rcases (hbase v hv).2 h with rfl | rfl
      · exact ⟨0, 1, le_rfl, by rw [e2, zero_smul, add_zero]⟩
      · exact ⟨0, 0, le_rfl, by simp⟩
    · rw [area_neg_base] at h
      rcases hq v hv h with rfl | rfl
      · exact ⟨0, 0, le_rfl, by simp⟩
      · refine ⟨-t, -c, neg_nonneg.2 ht, ?_⟩
        have h' := htc h
        rw [← sub_eq_zero] at h' ⊢
        rw [← h']; module
    · rcases hcl v hv with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl fun m hm hmu => h m hm (by simpa using hmu))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [area_neg_view]; exact h1, by rw [n4]; linarith⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [area_neg_view]; exact h1, by rw [n4]; linarith⟩))

/-- **A unimodal outline has a level line.** The corners `y 0, y 1, …` of the outline, with period `k` and counterclockwise, become
less deep from `y 0` to `y q`, and then deeper up to `y k = y 0`. No two corners on the two sides have the same depth. Then there
are a corner `y p` and an edge that satisfy the hypotheses of `LevelLineOfRimIsLocallyRupert`, for the list that starts at `y p`.

Raise a level from the deepest corner to the least deep one. It meets one edge on each side. At the start the two edges go apart, at the
end they come together. When this changes, the level is at a corner, and this corner is the farthest one from the edge on the
other side. -/
theorem exists_levelLine_of_unimodalOutline {k q : ℕ} {y : ℕ → ℝ³} (hq : 0 < q) (hqk : q < k) (hper : ∀ n, y (n + k) = y n)
    (hup : ∀ i j, i < j → j ≤ q → ⟪u, y i⟫ < ⟪u, y j⟫) (hdown : ∀ i j, q ≤ i → i < j → j ≤ k → ⟪u, y j⟫ < ⟪u, y i⟫)
    (hne : ∀ i j, 0 < i → i < q → q < j → j < k → ⟪u, y i⟫ ≠ ⟪u, y j⟫)
    (hbot : 0 < det3 (y 1 - y 0) (y (k - 1) - y 0) u) (htop : 0 < det3 (y (q + 1) - y q) (y (q - 1) - y q) u) :
    ∃ (p a : ℕ) (σ : ℝ), 1 ≤ a ∧ a + 1 < k ∧
      (∀ i, 1 ≤ i → i ≤ a → σ * ⟪u, y (p + i) - y p⟫ < 0) ∧
      (∀ i, a < i → i < k → 0 < σ * ⟪u, y (p + i) - y p⟫) ∧
      det3 (y (p + (a + 1)) - y (p + a)) (y (p + 1) - y p) u ≤ 0 ∧
      det3 (y (p + (a + 1)) - y (p + a)) (y (p + (k - 1)) - y p) u ≤ 0 := by
  classical
  have hyk : y k = y 0 := by simpa using hper 0
  have hper' : ∀ n, k ≤ n → y n = y (n - k) := fun n hn => by rw [← hper (n - k), Nat.sub_add_cancel hn]
  -- the pairs of edges that some level meets, and that go apart
  set S := (range q ×ˢ range k).filter fun e => q ≤ e.2 ∧ ⟪u, y e.1⟫ < ⟪u, y e.2⟫ ∧
    ⟪u, y (e.2 + 1)⟫ < ⟪u, y (e.1 + 1)⟫ ∧ 0 < det3 (y (e.1 + 1) - y e.1) (y e.2 - y (e.2 + 1)) u with hS
  have hmem : ∀ i j, (i, j) ∈ S ↔ (i < q ∧ j < k) ∧ q ≤ j ∧ ⟪u, y i⟫ < ⟪u, y j⟫ ∧
      ⟪u, y (j + 1)⟫ < ⟪u, y (i + 1)⟫ ∧ 0 < det3 (y (i + 1) - y i) (y j - y (j + 1)) u := fun i j => by
    simp [hS]
  have hstart : (0, k - 1) ∈ S := by
    rw [hmem, Nat.sub_add_cancel (by omega), hyk]
    refine ⟨⟨hq, by omega⟩, by omega, ?_, hup 0 1 one_pos hq, hbot⟩
    rw [← hyk]; exact hdown _ _ (by omega) (by omega) le_rfl
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := S.exists_max_image (fun e => e.1 + (k - e.2)) ⟨_, hstart⟩
  obtain ⟨⟨hi, hj⟩, hqj, h1, h2, h3⟩ := (hmem i j).1 hij
  rcases lt_trichotomy ⟪u, y (i + 1)⟫ ⟪u, y j⟫ with h | h | h
  · -- the next corner is on the first side
    have hi1 : i + 1 < q := by
      by_contra hc
      have e : i + 1 = q := by omega
      rw [e] at h
      rcases hqj.eq_or_lt with rfl | h'
      · exact lt_irrefl _ h
      · exact lt_asymm h (hdown q j le_rfl h' hj.le)
    have h4 : det3 (y (i + 1 + 1) - y (i + 1)) (y j - y (j + 1)) u ≤ 0 := by
      by_contra! hc
      have := hmax (i + 1, j) ((hmem _ _).2 ⟨⟨hi1, hj⟩, hqj, h, h2.trans (hup _ _ (by omega) (by omega)), hc⟩)
      simp only at this
      omega
    refine ⟨i + 1, j - (i + 1), -1, by omega, by omega, fun n hn hn' => ?_, fun n hn hn' => ?_, ?_, ?_⟩
    · have : ⟪u, y (i + 1)⟫ < ⟪u, y (i + 1 + n)⟫ := by
        rcases le_or_gt (i + 1 + n) q with hc | hc
        · exact hup _ _ (by omega) hc
        · rcases (show i + 1 + n ≤ j by omega).eq_or_lt with h' | h'
          · rw [h']; exact h
          · exact h.trans (hdown _ _ hc.le h' hj.le)
      rw [inner_sub_right]; linarith only [this]
    · have : ⟪u, y (i + 1 + n)⟫ < ⟪u, y (i + 1)⟫ := by
        rcases le_or_gt k (i + 1 + n) with hc | hc
        · rw [hper' _ hc]; exact hup _ _ (by omega) (by omega)
        · rcases (show j + 1 ≤ i + 1 + n by omega).eq_or_lt with h' | h'
          · rw [← h']; exact h2
          · exact (hdown _ _ (by omega) h' hc.le).trans h2
      rw [inner_sub_right]; linarith
    · rw [show i + 1 + (j - (i + 1) + 1) = j + 1 by omega, show i + 1 + (j - (i + 1)) = j by omega]
      refine le_of_eq_of_le ?_ h4
      coords
    · rw [show i + 1 + (j - (i + 1) + 1) = j + 1 by omega, show i + 1 + (j - (i + 1)) = j by omega,
        show i + 1 + (k - 1) = i + k by omega, hper]
      refine le_of_eq_of_le ?_ (neg_nonpos.2 h3.le)
      coords
  · -- both at the top: there the edges come together
    exfalso
    have hjq : j = q := by
      by_contra hc
      have hj' : ⟪u, y j⟫ < ⟪u, y q⟫ := hdown q j le_rfl (by omega) hj.le
      rcases (show i + 1 ≤ q by omega).eq_or_lt with h' | h'
      · rw [h'] at h; exact hj'.ne' h
      · exact hne (i + 1) j (by omega) h' (by omega) hj h
    subst hjq
    have hiq : i + 1 = j := by
      by_contra hc
      exact (hup (i + 1) j (by omega) le_rfl).ne h
    have e : j - 1 = i := by omega
    rw [e] at htop
    rw [hiq] at h3
    have e : det3 (y j - y i) (y j - y (j + 1)) u = -det3 (y (j + 1) - y j) (y i - y j) u := by coords
    linarith
  · -- the next corner is on the second side
    have hqj' : q < j := by
      by_contra hc
      have e : j = q := by omega
      rw [e] at h
      rcases (show i + 1 ≤ q by omega).eq_or_lt with h' | h'
      · rw [h'] at h; exact lt_irrefl _ h
      · exact lt_asymm h (hup _ _ h' le_rfl)
    have hj1 : j - 1 + 1 = j := by omega
    have h4 : det3 (y (i + 1) - y i) (y (j - 1) - y j) u ≤ 0 := by
      by_contra! hc
      have := hmax (i, j - 1) ((hmem _ _).2 ⟨⟨hi, by omega⟩, by omega,
        h1.trans (hdown _ _ (by omega) (by omega) hj.le), by rw [hj1]; exact h, by rw [hj1]; exact hc⟩)
      simp only at this
      omega
    have t1 : y (j + (k - j + i + 1)) = y (i + 1) := by
      rw [show j + (k - j + i + 1) = i + 1 + k by omega, hper]
    have t2 : y (j + (k - j + i)) = y i := by rw [show j + (k - j + i) = i + k by omega, hper]
    refine ⟨j, k - j + i, 1, by omega, by omega, fun n hn hn' => ?_, fun n hn hn' => ?_, ?_, ?_⟩
    · have : ⟪u, y (j + n)⟫ < ⟪u, y j⟫ := by
        rcases le_or_gt (j + n) k with hc | hc
        · exact hdown _ _ hqj (by omega) hc
        · rw [hper' (j + n) hc.le]
          rcases (show j + n - k ≤ i by omega).eq_or_lt with h' | h'
          · rw [h']; exact h1
          · exact (hup _ _ h' hi.le).trans h1
      rw [inner_sub_right]; linarith only [this]
    · have : ⟪u, y j⟫ < ⟪u, y (j + n)⟫ := by
        rw [hper' (j + n) (by omega)]
        rcases (show i + 1 ≤ j + n - k by omega).eq_or_lt with h' | h'
        · rw [← h']; exact h
        · rcases le_or_gt (j + n - k) q with hc | hc
          · exact h.trans (hup _ _ h' hc)
          · exact hdown _ _ hc.le (by omega) hj.le
      rw [inner_sub_right]; linarith only [this]
    · rw [t1, t2]
      refine le_of_eq_of_le ?_ (neg_nonpos.2 h3.le)
      coords
    · rw [t1, t2, show j + (k - 1) = j - 1 + k by omega, hper]
      exact h4

end MinimalityExtra.LevelLine

namespace MinimalityExtra

theorem levelLineIsLocallyRupert : LevelLineIsLocallyRupert :=
  fun _ _ _ _ _ _ hr hs hT hdet hlow hhigh hcl =>
    (LevelLine.hasInwardMotion_of_levelLine hr hs hT hdet hlow hhigh hcl).isLocallyRupert

theorem levelLineOfRimIsLocallyRupert : LevelLineOfRimIsLocallyRupert :=
  fun _ _ _ _ _ _ ha hak hyk hV hinj hsup hl hr h1 h2 =>
    (LevelLine.hasInwardMotion_of_rim ha hak hyk hV hinj hsup hl hr h1 h2).isLocallyRupert

end MinimalityExtra
