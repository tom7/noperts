module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadowLevel
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# A turn about an axis parallel to the screen

Look at the solid along `u` and turn it a little about the line `o + ℝ n`, where `n` is a direction on the screen. If every
vertex on the outline moves strictly into the shadow, except `o` and the lowest and highest vertices, then the solid is
locally Rupert, up to a condition on the lowest and highest vertices (`screenAxisIsLocallyRupert`). The case where `n` is the normal of a
face and `o` is the vertex farthest from it is `faceAxisIsLocallyRupert`.

The motion is the turn plus `δ` times a second motion. The second motion moves a point `x` by `⟪b, x⟫ - β` in the direction `n`, where
the plane `⟪b, x⟫ = β` contains the direction `n` and separates the lowest vertices from the highest ones
(`exists_separating`), and it moves `o` into the shadow (`exists_inward`). For a small `δ > 0` the motion is strictly inward
at the view `u`, except at vertices that are not on the outline after a small tilt of the view. The tilt is much smaller
than `δ` (`hasInwardMotion_of_rows_or_hidden`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.ScreenAxis

/-- **Rows at a view, with hidden points.** A motion is tested at the view `u`. A vertex `x` may fail the test for a normal `m`
if there is a point `y = x + s u` of the solid such that the tilt of the view from `u` to `u + ε z` moves `y` outward relative to `x`,
in the direction `m`. Then `x` is not on the outline of the tilted view near `m`. -/
theorem hasInwardMotion_of_rows_or_hidden {V : Finset ℝ³} {u z ω τ p₁ p₂ p₃ : ℝ³} (hu : u ≠ 0)
    (h1 : p₁ ∈ V) (h2 : p₂ ∈ V) (h3 : p₃ ∈ V) (hdet : det3 (p₂ - p₁) (p₃ - p₁) u ≠ 0)
    (h : ∀ x ∈ V, ∀ m : ℝ³, ‖m‖ = 1 → ⟪m, u⟫ = 0 → (∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫) →
      ⟪m, cross ω x + τ⟫ < 0 ∨ ∃ s : ℝ, x + s • u ∈ convexHull ℝ (V : Set ℝ³) ∧ s * ⟪m, z⟫ < 0) :
    HasInwardMotion V := by
  classical
  have loc : ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ q : ℝ × ℝ³ in 𝓝 ((0 : ℝ), m), ∀ x ∈ V, 0 < q.1 →
      ⟪q.2, u + q.1 • z⟫ = 0 → (∀ y ∈ V, ⟪q.2, y⟫ ≤ ⟪q.2, x⟫) → ⟪q.2, cross ω x + τ⟫ < 0 := by
    intro m hm
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, m) < 0 → ∀ᶠ q in 𝓝 ((0 : ℝ), m), g q < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hmu : ⟪m, u⟫ = 0
    swap
    · have hc : Continuous fun q : ℝ × ℝ³ => ⟪q.2, u + q.1 • z⟫ := by fun_prop
      exact (hc.continuousAt.eventually_ne (by simpa using hmu)).mono fun q hq _ h0 => absurd h0 hq
    by_cases hmax : ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫
    swap
    · push Not at hmax
      obtain ⟨y, hy, hlt⟩ := hmax
      exact (pos (fun q => ⟪q.2, x⟫ - ⟪q.2, y⟫) (by fun_prop) (by simpa using hlt)).mono
        fun q hq _ _ hm => absurd (hm y hy) (by linarith)
    rcases h x hx m (by simpa using hm) hmu hmax with hlt | ⟨s, hs, hlt⟩
    · exact (pos (fun q => ⟪q.2, cross ω x + τ⟫) (by fun_prop) hlt).mono fun q hq _ _ _ => hq
    · refine (pos (fun q => s * ⟪q.2, z⟫) (by fun_prop) hlt).mono fun q hq h0 hw hm => ?_
      have k := EdgeShadow.le_of_mem_convexHull hs hm
      rw [inner_add_right, real_inner_smul_right] at k hw
      have e : s * ⟪q.2, u⟫ = -(q.1 * (s * ⟪q.2, z⟫)) := by linear_combination s * hw
      linarith [mul_neg_of_pos_of_neg h0 hq]
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε m => ∀ x ∈ V, 0 < ε → ⟪m, u + ε • z⟫ = 0 → (∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫) →
      ⟪m, cross ω x + τ⟫ < 0) loc)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, u + ε • z ≠ 0 := by
    have hc : Continuous fun ε : ℝ => u + ε • z := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hu)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝 0, det3 (p₂ - p₁) (p₃ - p₁) (u + ε • z) ≠ 0 := by
    have hc : Continuous fun ε : ℝ => det3 (p₂ - p₁) (p₃ - p₁) (u + ε • z) := by
      simp only [det3]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hdet)
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ := (((ev.and (ev1.and ev2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact EdgeShadow.hasInwardMotion_of_normals hε2 h1 h2 h3 hε3 fun x hx m hm hw hmax =>
    hε1 m (by simpa using hm) x hx hε hw hmax

/-- Two finite sets whose hulls have disjoint shadows along `n` are separated by a plane that contains the direction `n`. -/
theorem exists_separating (A B : Finset ℝ³) (n : ℝ³)
    (h : ∀ x ∈ convexHull ℝ (A : Set ℝ³), ∀ y ∈ convexHull ℝ (B : Set ℝ³), ∀ t : ℝ, x + t • n ≠ y) :
    ∃ (b : ℝ³) (β : ℝ), ⟪b, n⟫ = 0 ∧ (∀ x ∈ A, β < ⟪b, x⟫) ∧ ∀ x ∈ B, ⟪b, x⟫ < β := by
  set P : ℝ³ →ₗ[ℝ] ℝ³ := LinearMap.id - ((innerSL ℝ n : ℝ³ →ₗ[ℝ] ℝ).smulRight ((⟪n, n⟫)⁻¹ • n)) with hP
  have hPa : ∀ x, P x = x - (⟪n, x⟫ * (⟪n, n⟫)⁻¹) • n := fun x => by simp [hP, smul_smul]
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  have cpt : ∀ S : Finset ℝ³, IsCompact (P '' convexHull ℝ (S : Set ℝ³)) := fun S =>
    (S.finite_toSet.isCompact_convexHull ℝ).image hPc
  have cvx : ∀ S : Finset ℝ³, Convex ℝ (P '' convexHull ℝ (S : Set ℝ³)) := fun S =>
    (convex_convexHull ℝ _).linear_image P
  have hdisj : Disjoint (P '' convexHull ℝ (B : Set ℝ³)) (P '' convexHull ℝ (A : Set ℝ³)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, hxy⟩
    refine h x hx y hy (⟪n, y⟫ * (⟪n, n⟫)⁻¹ - ⟪n, x⟫ * (⟪n, n⟫)⁻¹) ?_
    rw [hPa, hPa, sub_eq_sub_iff_add_eq_add] at hxy
    rw [sub_smul, add_sub, hxy, add_sub_cancel_right]
  obtain ⟨f, r, s, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (cvx B) (cpt B) (cvx A) (cpt A).isClosed hdisj
  obtain ⟨b, hb⟩ : ∃ b : ℝ³, ∀ x, ⟪b, x⟫ = f (P x) := by
    refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (f.comp ⟨P, hPc⟩), fun x => ?_⟩
    simp
  refine ⟨b, r, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have : P n = 0 := by
      rw [hPa]
      by_cases hn : n = 0
      · simp [hn]
      · rw [mul_inv_cancel₀ (inner_self_ne_zero.2 hn), one_smul, sub_self]
    rw [hb, this, map_zero]
  · rw [hb]; exact h2.trans (h3 _ ⟨x, subset_convexHull ℝ _ hx, rfl⟩)
  · rw [hb]; exact h1 _ ⟨x, subset_convexHull ℝ _ hx, rfl⟩

/-- For `b` orthogonal to `n` there is a turn that moves each point `X` by `⟪b, X⟫` in the direction `n`. -/
theorem exists_turn {n b : ℝ³} (hn : n ≠ 0) (hb : ⟪b, n⟫ = 0) :
    ∃ ω : ℝ³, ∀ X, ⟪n, cross ω X⟫ = ⟪b, X⟫ := by
  have hN : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.2 hn
  refine ⟨(⟪n, n⟫)⁻¹ • cross b n, fun X => ?_⟩
  have e : ⟪n, cross ((⟪n, n⟫)⁻¹ • cross b n) X⟫ = (⟪n, n⟫)⁻¹ * (⟪n, n⟫ * ⟪b, X⟫ - ⟪b, n⟫ * ⟪n, X⟫) := by
    generalize (⟪n, n⟫)⁻¹ = c
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, hb, zero_mul, sub_zero, inv_mul_cancel_left₀ hN]

/-- A point `o` of a finite set can be moved strictly into the shadow with any speed `g` in the direction `n`, if there are points
on the correct side of `o`. -/
theorem exists_inward (V : Finset ℝ³) (n o : ℝ³) (g : ℝ)
    (hup : 0 ≤ g → ∃ v ∈ V, 0 < ⟪n, v - o⟫) (hdn : g ≤ 0 → ∃ v ∈ V, ⟪n, v - o⟫ < 0) :
    ∃ k : ℝ³, ⟪n, k⟫ = g ∧ ∀ m : ℝ³, (∀ v ∈ V, ⟪m, v⟫ ≤ ⟪m, o⟫) → (∃ v ∈ V, ⟪m, v⟫ ≠ ⟪m, o⟫) → ⟪m, k⟫ < 0 := by
  set c := ∑ v ∈ V, (v - o) with hc
  -- positive multiples of `c` and of one more point
  obtain ⟨s, r, w, hs, hr, hw, he⟩ : ∃ (s r : ℝ) (w : ℝ³), 0 < s ∧ 0 ≤ r ∧ w ∈ V ∧ s * ⟪n, c⟫ + r * ⟪n, w - o⟫ = g := by
    have key : ∃ s : ℝ, 0 < s ∧ (0 ≤ g ∧ 0 ≤ g - s * ⟪n, c⟫ ∨ g ≤ 0 ∧ g - s * ⟪n, c⟫ ≤ 0) := by
      rcases lt_trichotomy g 0 with h | h | h
      · refine ⟨-g / (|⟪n, c⟫| + 1), div_pos (by linarith) (by positivity), Or.inr ⟨h.le, ?_⟩⟩
        have h1 : -g / (|⟪n, c⟫| + 1) * (|⟪n, c⟫| + 1) = -g := div_mul_cancel₀ _ (by positivity)
        have h2 : 0 < -g / (|⟪n, c⟫| + 1) := div_pos (by linarith) (by positivity)
        nlinarith [neg_abs_le ⟪n, c⟫]
      · rcases le_total ⟪n, c⟫ 0 with h' | h'
        · exact ⟨1, one_pos, Or.inl ⟨h.ge, by linarith⟩⟩
        · exact ⟨1, one_pos, Or.inr ⟨h.le, by linarith⟩⟩
      · refine ⟨g / (|⟪n, c⟫| + 1), div_pos h (by positivity), Or.inl ⟨h.le, ?_⟩⟩
        have h1 : g / (|⟪n, c⟫| + 1) * (|⟪n, c⟫| + 1) = g := div_mul_cancel₀ _ (by positivity)
        have h2 : 0 < g / (|⟪n, c⟫| + 1) := div_pos h (by positivity)
        nlinarith [le_abs_self ⟪n, c⟫]
    obtain ⟨s, hs, ⟨hg, h⟩ | ⟨hg, h⟩⟩ := key
    · obtain ⟨w, hw, hw0⟩ := hup hg
      exact ⟨s, _, w, hs, div_nonneg h hw0.le, hw, by rw [div_mul_cancel₀ _ hw0.ne']; ring⟩
    · obtain ⟨w, hw, hw0⟩ := hdn hg
      exact ⟨s, _, w, hs, div_nonneg_of_nonpos h hw0.le, hw, by rw [div_mul_cancel₀ _ hw0.ne]; ring⟩
  refine ⟨s • c + r • (w - o), by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he], ?_⟩
  rintro m hm ⟨v, hv, hne⟩
  have h1 : ⟪m, c⟫ < 0 := by
    rw [hc, inner_sum]
    refine Finset.sum_neg' (fun y hy => ?_) ⟨v, hv, ?_⟩
    · rw [inner_sub_right]; linarith [hm y hy]
    · rw [inner_sub_right]; linarith [lt_of_le_of_ne (hm v hv) hne]
  have h2 : ⟪m, w - o⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hm w hw]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [mul_neg_of_pos_of_neg hs h1, mul_nonpos_of_nonneg_of_nonpos hr h2]

section Main

variable {V : Finset ℝ³} {u n o : ℝ³}

/-- If the turn is strictly inward, the shadow is not on a line `m = const`. -/
theorem not_flat (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    {m : ℝ³} (hm : m ≠ 0) (hmu : ⟪m, u⟫ = 0) (C : ℝ) : ∃ v ∈ V, ⟪m, v⟫ ≠ C := by
  by_contra! hC
  obtain ⟨v, hv, w, hw, hvw⟩ := hflat
  have hmn : ∀ c : ℝ, m ≠ c • n := by
    rintro c rfl
    have h1 := (hC v hv).trans (hC w hw).symm
    rw [real_inner_smul_left, real_inner_smul_left] at h1
    exact hvw (mul_left_cancel₀ (fun h => hm (by rw [h, zero_smul])) h1)
  have key : ∀ y ∈ V, y = o := by
    intro y hy
    rcases hturn m hmu hmn y hy fun x hx => by rw [hC x hx, hC y hy] with h | h
    · exact h
    rcases hturn (-m) (by rw [inner_neg_left, hmu, neg_zero])
      (fun c hc => hmn (-c) (by rw [neg_smul, ← hc, neg_neg])) y hy
      fun x hx => by rw [inner_neg_left, inner_neg_left, hC x hx, hC y hy] with h' | h'
    · exact h'
    · rw [inner_neg_left] at h'; linarith
  exact hvw (by rw [key v hv, key w hw])

theorem exists_perp (u : ℝ³) : ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, u⟫ = 0 := by
  by_cases h : u 0 = 0
  · refine ⟨!₂[1, 0, 0], fun h0 => by simpa using congrArg (fun z : ℝ³ => z 0) h0, ?_⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three, h]
  · refine ⟨!₂[-u 1, u 0, 0], fun h0 => h (by simpa using congrArg (fun z : ℝ³ => z 1) h0), ?_⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The shadow has three corners that are not on a line. -/
theorem exists_det_ne (hu : u ≠ 0) (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0) :
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, det3 (y - x) (z - x) u ≠ 0 := by
  by_contra! hdet
  obtain ⟨v, hv, -⟩ := id hflat
  obtain ⟨m, hm, hmu⟩ := exists_perp u
  obtain ⟨w, hw, hvw⟩ := not_flat hflat hturn hm hmu ⟪m, v⟫
  have hc : cross (w - v) u ≠ 0 := by
    intro hc
    have h1 := eq_smul_of_cross_eq_zero hu (show cross u (w - v) = 0 by
      rw [show cross u (w - v) = -cross (w - v) u by ext i; fin_cases i <;> simp [cross] <;> ring, hc, neg_zero])
    have h2 : ⟪m, w - v⟫ = 0 := by rw [h1, real_inner_smul_right, hmu, mul_zero]
    rw [inner_sub_right] at h2
    exact hvw (sub_eq_zero.1 h2)
  obtain ⟨z, hz, hne⟩ := not_flat hflat hturn hc (inner_cross_right _ _) ⟪cross (w - v) u, v⟫
  have e : ⟪cross (w - v) u, z - v⟫ = -det3 (w - v) (z - v) u := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet v hv w hw z hz, neg_zero, inner_sub_right] at e
  exact hne (sub_eq_zero.1 e)

theorem hasInwardMotion_of_screenAxis {A B : Finset ℝ³} (hu : u ≠ 0)
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    (hlow : ∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) →
      v ∈ A ∨ (v ≠ o ∧ ∃ t : ℝ, 0 < t ∧ v + t • u ∈ convexHull ℝ (V : Set ℝ³)))
    (htop : ∀ v ∈ V, (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) →
      v ∈ B ∨ (v ≠ o ∧ ∃ t : ℝ, 0 < t ∧ v - t • u ∈ convexHull ℝ (V : Set ℝ³)))
    (hsep : ∀ x ∈ convexHull ℝ (A : Set ℝ³), ∀ y ∈ convexHull ℝ (B : Set ℝ³), ∀ t : ℝ, x + t • n ≠ y) :
    HasInwardMotion V := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨v, _, w, _, h⟩ := hflat
    simp at h
  obtain ⟨b, β, hbn, hA, hB⟩ := exists_separating A B n hsep
  obtain ⟨ω', hω'⟩ := exists_turn hn hbn
  -- the velocity of `o` in the second motion
  obtain ⟨k, hkn, hk⟩ : ∃ k : ℝ³, ⟪n, k⟫ = ⟪b, o⟫ - β ∧ (o ∈ V → ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 →
      (∀ v ∈ V, ⟪m, v⟫ ≤ ⟪m, o⟫) → ⟪m, k⟫ < 0) := by
    by_cases ho : o ∈ V
    · obtain ⟨k, h1, h2⟩ := exists_inward V n o (⟪b, o⟫ - β)
        (fun hg => by
          by_contra! hc
          rcases htop o ho fun w hw => by linarith [hc w hw, inner_sub_right (𝕜 := ℝ) n w o] with h | h
          · linarith [hB o h]
          · exact h.1 rfl)
        (fun hg => by
          by_contra! hc
          rcases hlow o ho fun w hw => by linarith [hc w hw, inner_sub_right (𝕜 := ℝ) n w o] with h | h
          · linarith [hA o h]
          · exact h.1 rfl)
      exact ⟨k, h1, fun _ m hm hmu hmax => h2 m hmax (not_flat hflat hturn hm hmu _)⟩
    · refine ⟨((⟪b, o⟫ - β) * (⟪n, n⟫)⁻¹) • n, ?_, fun h => absurd h ho⟩
      rw [real_inner_smul_right, mul_assoc, inv_mul_cancel₀ (inner_self_ne_zero.2 hn), mul_one]
  -- its speed in the direction `n`
  have hg : ∀ (c : ℝ) (x : ℝ³), ⟪c • n, cross ω' (x - o) + k⟫ = c * (⟪b, x⟫ - β) := by
    intro c x
    rw [real_inner_smul_left, inner_add_right, hω', hkn, inner_sub_right]; ring
  have loc : ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ q : ℝ × ℝ³ in 𝓝 ((0 : ℝ), m), ∀ x ∈ V, 0 < q.1 →
      ⟪q.2, u⟫ = 0 → (∀ y ∈ V, ⟪q.2, y⟫ ≤ ⟪q.2, x⟫) →
      ⟪q.2, cross n (x - o)⟫ + q.1 * ⟪q.2, cross ω' (x - o) + k⟫ < 0 ∨
        ∃ s : ℝ, x + s • u ∈ convexHull ℝ (V : Set ℝ³) ∧ s * ⟪q.2, n⟫ < 0 := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, m) < 0 → ∀ᶠ q in 𝓝 ((0 : ℝ), m), g q < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hmu : ⟪m, u⟫ = 0
    swap
    · have hc : Continuous fun q : ℝ × ℝ³ => ⟪q.2, u⟫ := by fun_prop
      exact (hc.continuousAt.eventually_ne hmu).mono fun q hq _ h0 => absurd h0 hq
    by_cases hmax : ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫
    swap
    · push Not at hmax
      obtain ⟨y, hy, hlt⟩ := hmax
      exact (pos (fun q => ⟪q.2, x⟫ - ⟪q.2, y⟫) (by fun_prop) (by simpa using hlt)).mono
        fun q hq _ _ hm => absurd (hm y hy) (by linarith)
    by_cases hxo : x = o
    · subst hxo
      refine (pos (fun q => ⟪q.2, k⟫) (by fun_prop) (hk hx m hm0 hmu hmax)).mono fun q hq h0 _ _ => Or.inl ?_
      have e : ∀ a : ℝ³, cross a (x - x) = 0 := fun a => by ext i; fin_cases i <;> simp [cross]
      rw [e, e, inner_zero_right, zero_add, zero_add]
      exact mul_neg_of_pos_of_neg h0 hq
    by_cases hmn : ∀ c : ℝ, m ≠ c • n
    · refine (pos (fun q => ⟪q.2, cross n (x - o)⟫ + q.1 * ⟪q.2, cross ω' (x - o) + k⟫) (by fun_prop) ?_).mono
        fun q hq _ _ _ => Or.inl hq
      simpa using (hturn m hmu hmn x hx hmax).resolve_left hxo
    push Not at hmn
    obtain ⟨c, rfl⟩ := hmn
    -- the lowest and the highest vertices move at most inward, and the second motion decides
    have main : c * (⟪b, x⟫ - β) < 0 → ∀ᶠ q : ℝ × ℝ³ in 𝓝 ((0 : ℝ), c • n), 0 < q.1 →
        ⟪q.2, u⟫ = 0 → (∀ y ∈ V, ⟪q.2, y⟫ ≤ ⟪q.2, x⟫) →
        ⟪q.2, cross n (x - o)⟫ + q.1 * ⟪q.2, cross ω' (x - o) + k⟫ < 0 := by
      intro hlt
      refine (pos (fun q => ⟪q.2, cross ω' (x - o) + k⟫) (by fun_prop) (by rw [hg]; exact hlt)).mono
        fun q hq h0 hqu hqm => ?_
      have h1 : ⟪q.2, cross n (x - o)⟫ ≤ 0 := by
        by_cases hqn : ∀ c : ℝ, q.2 ≠ c • n
        · exact ((hturn q.2 hqu hqn x hx hqm).resolve_left hxo).le
        · push Not at hqn
          obtain ⟨c', hc'⟩ := hqn
          rw [hc', real_inner_smul_left, real_inner_comm, inner_cross_left, mul_zero]
      linarith [mul_neg_of_pos_of_neg h0 hq]
    have hid : ∀ s : ℝ, x + s • u ∈ convexHull ℝ (V : Set ℝ³) → s * c < 0 → ∀ᶠ q : ℝ × ℝ³ in 𝓝 ((0 : ℝ), c • n),
        ∃ s : ℝ, x + s • u ∈ convexHull ℝ (V : Set ℝ³) ∧ s * ⟪q.2, n⟫ < 0 := by
      intro s hs hsc
      refine (pos (fun q => s * ⟪q.2, n⟫) (by fun_prop) ?_).mono fun q hq => ⟨s, hs, hq⟩
      rw [real_inner_smul_left, ← mul_assoc]
      exact mul_neg_of_neg_of_pos hsc (real_inner_self_pos.2 hn)
    have hc0 : c ≠ 0 := by rintro rfl; simp at hm0
    simp only [real_inner_smul_left] at hmax
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · rcases hlow x hx fun w hw => (mul_le_mul_left_of_neg hc).1 (hmax w hw) with h | ⟨-, t, ht, h⟩
      · exact (main (mul_neg_of_neg_of_pos hc (sub_pos.2 (hA x h)))).mono fun q hq h0 h1 h2 => Or.inl (hq h0 h1 h2)
      · exact (hid t h (mul_neg_of_pos_of_neg ht hc)).mono fun q hq _ _ _ => Or.inr hq
    · rcases htop x hx fun w hw => le_of_mul_le_mul_left (hmax w hw) hc with h | ⟨-, t, ht, h⟩
      · exact (main (mul_neg_of_pos_of_neg hc (sub_neg.2 (hB x h)))).mono fun q hq h0 h1 h2 => Or.inl (hq h0 h1 h2)
      · exact (hid (-t) (by rwa [neg_smul, ← sub_eq_add_neg]) (mul_neg_of_neg_of_pos (neg_lt_zero.2 ht) hc)).mono
          fun q hq _ _ _ => Or.inr hq
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun δ m => ∀ x ∈ V, 0 < δ → ⟪m, u⟫ = 0 → (∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫) →
      ⟪m, cross n (x - o)⟫ + δ * ⟪m, cross ω' (x - o) + k⟫ < 0 ∨
        ∃ s : ℝ, x + s • u ∈ convexHull ℝ (V : Set ℝ³) ∧ s * ⟪m, n⟫ < 0) loc)
  obtain ⟨δ, hδ1, hδ⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨p₁, h1, p₂, h2, p₃, h3, hdet⟩ := exists_det_ne hu hflat hturn
  refine hasInwardMotion_of_rows_or_hidden (ω := n + δ • ω') (τ := δ • k - cross (n + δ • ω') o) (z := n)
    hu h1 h2 h3 hdet fun x hx m hm hmu hmax => ?_
  have e : cross (n + δ • ω') x + (δ • k - cross (n + δ • ω') o) =
      cross n (x - o) + δ • (cross ω' (x - o) + k) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [e, inner_add_right, real_inner_smul_right]
  exact hδ1 m (by simpa using hm) x hx hδ hmu hmax

end Main

end Minimality.ScreenAxis

namespace MinimalityExtra

theorem screenAxisIsLocallyRupert : ScreenAxisIsLocallyRupert :=
  fun _ _ _ _ _ _ hu hflat hturn hlow htop hsep =>
    (Minimality.ScreenAxis.hasInwardMotion_of_screenAxis hu hflat hturn hlow htop hsep).isLocallyRupert

theorem faceAxisIsLocallyRupert : FaceAxisIsLocallyRupert := by
  intro V C u n T σ hu hT hfar hturn hlow hfoot
  -- there is a second vertex
  obtain ⟨v, hv, hvT⟩ : ∃ v ∈ V, v ≠ T := by
    by_contra! h
    rcases hlow T hT fun w hw => by rw [h w hw] with h1 | ⟨t, ht, h1⟩
    · exact hfoot 0 (by simpa using subset_convexHull ℝ _ h1)
    · have hV : (V : Set ℝ³) = {T} := by
        ext x; exact ⟨fun hx => h x hx, fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact hT⟩
      rw [hV, convexHull_singleton, Set.mem_singleton_iff, add_eq_left, smul_eq_zero] at h1
      exact h1.elim ht.ne' hu
  have hT' : ∀ w ∈ V, (∀ x ∈ V, ⟪n, x⟫ ≤ ⟪n, w⟫) → w ∈ ({T} : Finset ℝ³) := fun w hw hmax => by
    by_contra hwT
    exact (hmax T hT).not_gt (hfar w hw (by simpa using hwT))
  have hC : ∀ w ∈ V, (∀ x ∈ V, ⟪n, w⟫ ≤ ⟪n, x⟫) →
      w ∈ C ∨ (w ≠ T ∧ ∃ t : ℝ, 0 < t ∧ w + t • u ∈ convexHull ℝ (V : Set ℝ³)) := fun w hw hmin => by
    refine (hlow w hw hmin).imp id fun h => ⟨?_, h⟩
    rintro rfl
    exact (hmin v hv).not_gt (hfar v hv hvT)
  have hTn : ∀ y ∈ convexHull ℝ ((({T} : Finset ℝ³)) : Set ℝ³), y = T := fun y hy => by simpa using hy
  rcases le_total 0 σ with hσ | hσ
  · refine screenAxisIsLocallyRupert V C {T} u n T hu ⟨v, hv, T, hT, (hfar v hv hvT).ne⟩
      (fun m hm hmn w hw hmax => (hturn m hm hmn w hw hmax).imp id fun h => ?_) hC
      (fun w hw hmax => Or.inl (hT' w hw hmax)) ?_
    · exact neg_of_mul_neg_right h hσ
    · rintro x hx y hy t rfl
      exact hfoot (-t) (by rwa [← hTn _ hy, neg_smul, add_neg_cancel_right])
  · -- the other sense: look from behind, and turn the picture upside down
    refine screenAxisIsLocallyRupert V {T} C (-u) (-n) T (neg_ne_zero.2 hu)
      ⟨v, hv, T, hT, by simpa using (hfar v hv hvT).ne⟩ (fun m hm hmn w hw hmax => ?_)
      (fun w hw hmin => Or.inl (hT' w hw (by simpa using hmin)))
      (fun w hw hmax => by simpa using hC w hw (by simpa using hmax)) ?_
    · refine (hturn m (by simpa using hm) (fun c hc => hmn (-c) (by simpa using hc)) w hw hmax).imp id fun h => ?_
      have e : cross (-n) (w - T) = -cross n (w - T) := by
        ext i; fin_cases i <;> simp [cross] <;> ring
      rw [e, inner_neg_right, neg_lt_zero]
      exact pos_of_mul_neg_right h hσ
    · rintro x hx y hy t rfl
      rw [hTn _ hx, smul_neg, ← neg_smul] at hy
      exact hfoot (-t) hy

end MinimalityExtra
