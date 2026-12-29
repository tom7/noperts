module

public import MinimalityExtra.EdgeShadow
import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# A triangular shadow along an edge, with level corners

`EdgeShadow.lean` treats a solid whose shadow along the edge `pq` is a triangle `pab`, when `a` and `b` have different
heights. Here `a` and `b` have the same height, and `q` is higher.

Tilt the view from `d = q - p` to `d + ε v`, where `v` is a direction in the angle of the triangle at `p`, seen from `p`. Then
both sides at `p` show the upper boundary of the solid, and `ab` shows nothing but `a` and `b`. So
all vertices of the rim except `a` and `b` are higher than `a` and `b`. The motion turns the solid so that
high points move in a direction `u` in the same angle (this is inward for them), and adds a small motion of the
plane, of size `ε`, which takes care of `a` and `b`.

* If the angle at `a` is obtuse, or a vertex lies over `a`, then `u = v` works, with `v` on the side of `b`.
* If the angles at `a` and `b` are acute, and no vertex is over `a` or `b`, then `v` points slightly to the side of `a`, and `u` to
  the side of `b`. Then the shadow of `ab` becomes shorter.
* If the angle at `a` is a right angle, and no vertex is over `a`, then the motion of the plane is not small: It turns the shadow about `b`.

There are often two peaks here, so the unimodality criterion does not apply.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.EdgeShadow

/-! ### Motions tested on normals -/

/-- A motion at the view `w` is inward if it moves each vertex against all the outer normals of the shadow there. -/
theorem hasInwardMotion_of_normals {V : Finset ℝ³} {w ω τ x y z : ℝ³} (hw : w ≠ 0) (hx : x ∈ V) (hy : y ∈ V)
    (hz : z ∈ V) (hdet : det3 (y - x) (z - x) w ≠ 0)
    (h : ∀ x ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ⟪n, w⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) → ⟪n, cross ω x + τ⟫ < 0) :
    HasInwardMotion V := by
  classical
  wlog hpos : 0 < det3 (y - x) (z - x) w generalizing y z
  · refine this hz hy ?_ ?_
    · rw [det3_swap]; exact neg_ne_zero.2 hdet
    · rw [det3_swap]; linarith [lt_of_le_of_ne (not_lt.1 hpos) hdet]
  obtain ⟨R, hR, r, hr, hRw⟩ := exists_rotation_to_ez_pos w hw
  set P : ℝ³ → ℝ² := fun y => proj_xy (R.toEuclideanLin y) with hP
  set S := proj_xy '' convexHull ℝ ((V.image R.toEuclideanLin : Finset ℝ³) : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hmem : ∀ y ∈ V, P y ∈ S := fun y hy =>
    ⟨R.toEuclideanLin y, subset_convexHull ℝ _ (by simp; exact ⟨y, hy, rfl⟩), rfl⟩
  have hint : (interior S).Nonempty := by
    -- the center of the triangle `xyz`
    have hsub : ∀ a b : ℝ³, P a - P b = P (a - b) := fun a b => proj_rot_sub R a b
    have e0 : 0 < cross2 (P y - P x) (P z - P x) := by
      rw [hsub, hsub]; exact cross2_proj_rot_pos hR hr hRw hpos
    refine ⟨(1 / 3 : ℝ) • (P x + P y + P z), interior_mono (convexHull_min ?_ hSc)
      (mem_interior_tri (a := P x) (b := P y) (c := P z) e0 ?_ ?_ ?_)⟩
    · rintro _ ⟨i, rfl⟩
      have hcase : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases hcase i with rfl | rfl | rfl
      exacts [hmem x hx, hmem y hy, hmem z hz]
    all_goals
      simp only [cross2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 ⊢
      linarith only [e0]
  refine hasInwardMotion_of_firstOrderInward_image V R hR (R.toEuclideanLin ω) (R.toEuclideanLin τ) ?_
  intro x' hx'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  have hvel : screenVel (R.toEuclideanLin ω) (R.toEuclideanLin τ) (R.toEuclideanLin x) =
      P (cross ω x + τ) := by
    simp only [screenVel, crossMatrix_apply, hP, map_add, cross_toEuclideanLin hR]
  rw [hvel]
  refine isInwardAt_of_forall_normal hSc hint (subset_closure (hmem x hx)) _ fun m hm hmS => ?_
  -- the normal `m` in space
  set n := (so3Isometry hR).symm (liftH m) with hn
  have hin : ∀ y, ⟪n, y⟫ = ⟪m, P y⟫ := by
    intro y
    have h1 : R.toEuclideanLin n = liftH m := by
      rw [← so3Isometry_apply hR, hn, LinearIsometryEquiv.apply_symm_apply]
    rw [← inner_toEuclideanLin_SO3 hR, h1, inner_liftH]
  have hn0 : n ≠ 0 := by
    rintro h0
    apply hm
    have h1 : liftH m = 0 := by simpa [hn] using h0
    ext i; fin_cases i
    · simpa [liftH] using congrArg (fun t : ℝ³ => t 0) h1
    · simpa [liftH] using congrArg (fun t : ℝ³ => t 1) h1
  have hnn : 0 < ‖n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hn0)
  have key := h x hx (‖n‖⁻¹ • n) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn0)])
    (by
      rw [real_inner_smul_left, hin]
      have : P w = 0 := by
        simp only [hP, hRw]; ext i; fin_cases i <;> simp [proj_xy, ez]
      rw [this, inner_zero_right, mul_zero])
    (fun y hy => by
      rw [real_inner_smul_left, real_inner_smul_left, hin, hin]
      refine mul_le_mul_of_nonneg_left ?_ hnn.le
      have := hmS _ (hmem y hy)
      rw [inner_sub_right] at this
      linarith)
  rw [real_inner_smul_left, hin] at key
  exact neg_of_mul_neg_right key hnn.le

/-! ### Motions at slightly tilted views -/

/-- The velocity of `a + X`, tested on a normal of the view `w`. -/
theorem inner_tiltVel (n w u d X t : ℝ³) (ε ρ : ℝ) (hn : ⟪n, w⟫ = 0) :
    ⟪n, cross (cross w u + (ε * ρ) • d) X + ε • t⟫ =
      ⟪X, w⟫ * ⟪n, u⟫ + ε * (ρ * ⟪n, cross d X⟫ + ⟪n, t⟫) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hn ⊢
  linear_combination (-(X 0 * u 0 + X 1 * u 1 + X 2 * u 2)) * hn

theorem le_of_mem_convexHull {V : Finset ℝ³} {n y : ℝ³} {m : ℝ} (hy : y ∈ convexHull ℝ (V : Set ℝ³))
    (h : ∀ z ∈ V, ⟪n, z⟫ ≤ m) : ⟪n, y⟫ ≤ m := by
  have : convexHull ℝ (V : Set ℝ³) ⊆ {z | ⟪n, z⟫ ≤ m} :=
    convexHull_min (fun z hz => h z hz) (convex_halfSpace_le (innerSL ℝ n).isLinear m)
  exact this hy

/-- **Motions near a view.** The view `d` is tilted to `d + ε v`. The motion moves the point `x` by
`⟪x - a, d + ε v⟫ u + ε (ρ d × (x - a) + t)`. For each vertex `x` and each normal `n` of `d` one of five reasons shows
that near `n` the motion is inward at `x`, or that `x` is not on the rim there. Then `V` has an inward
first-order motion. -/
theorem hasInwardMotion_of_tilt {V : Finset ℝ³} {a d u v t p₁ p₂ p₃ : ℝ³} {ρ : ℝ} (hd : d ≠ 0)
    (h1 : p₁ ∈ V) (h2 : p₂ ∈ V) (h3 : p₃ ∈ V) (hdet : det3 (p₂ - p₁) (p₃ - p₁) d ≠ 0)
    (h : ∀ x ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ⟪n, d⟫ = 0 →
      (∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫) ∨
      (∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, y - x = s • d ∧ s * ⟪n, v⟫ < 0) ∨
      (0 < ⟪x - a, d⟫ ∧ ⟪n, u⟫ < 0) ∨
      (⟪x - a, d⟫ = 0 ∧ ⟪x - a, v⟫ * ⟪n, u⟫ + (ρ * ⟪n, cross d (x - a)⟫ + ⟪n, t⟫) < 0) ∨
      (u = v ∧ 0 < ⟪x - a, d⟫ ∧ ρ * ⟪n, cross d (x - a)⟫ + ⟪n, t⟫ < 0 ∧
        ∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, y - x = s • d ∧ s < 0)) :
    HasInwardMotion V := by
  classical
  -- the statement near one normal
  have loc : ∀ n ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ∀ x ∈ V, 0 < z.1 →
      ⟪z.2, d + z.1 • v⟫ = 0 → (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) →
      ⟪x - a, d + z.1 • v⟫ * ⟪z.2, u⟫ + z.1 * (ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫) < 0 := by
    intro n hn
    have hn1 : ‖n‖ = 1 := by simpa using hn
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, n) < 0 → ∀ᶠ z in 𝓝 ((0 : ℝ), n), g z < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hnd : ⟪n, d⟫ = 0
    swap
    · have : ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ⟪z.2, d + z.1 • v⟫ ≠ 0 := by
        have hc : Continuous fun z : ℝ × ℝ³ => ⟪z.2, d + z.1 • v⟫ := by fun_prop
        exact hc.continuousAt.eventually_ne (by simpa using hnd)
      exact this.mono fun z hz _ h0 => absurd h0 hz
    -- how `n` and `d` are related at the tilted view
    have hnv : ∀ z : ℝ × ℝ³, ⟪z.2, d + z.1 • v⟫ = 0 → ⟪z.2, d⟫ = -(z.1 * ⟪z.2, v⟫) := by
      intro z hz
      rw [inner_add_right, real_inner_smul_right] at hz
      linarith
    have hull : ∀ (z : ℝ × ℝ³) (y : ℝ³) (s : ℝ), y ∈ convexHull ℝ (V : Set ℝ³) → y - x = s • d →
        ⟪z.2, d + z.1 • v⟫ = 0 → (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) → 0 ≤ z.1 * (s * ⟪z.2, v⟫) := by
      intro z y s hy hs h0 hmax
      have h1 := le_of_mem_convexHull hy hmax
      have h2 : ⟪z.2, y - x⟫ = s * ⟪z.2, d⟫ := by rw [hs, real_inner_smul_right]
      rw [inner_sub_right, hnv z h0] at h2
      linarith
    rcases h x hx n hn1 hnd with ⟨y, hy, hlt⟩ | ⟨y, hy, s, hs, hlt⟩ | ⟨hz, hu⟩ | ⟨hz, hlt⟩ | ⟨rfl, hz, hlt, y, hy, s, hs, hs0⟩
    · have := pos (fun z => ⟪z.2, x⟫ - ⟪z.2, y⟫) (by fun_prop) (by simpa using hlt)
      exact this.mono fun z hz _ _ hmax => absurd (hmax y hy) (by linarith)
    · have := pos (fun z => s * ⟪z.2, v⟫) (by fun_prop) hlt
      refine this.mono fun z hz h0 hw hmax => ?_
      have := hull z y s hy hs hw hmax
      nlinarith only [hz, h0, this]
    · refine (pos (fun z => ⟪x - a, d + z.1 • v⟫ * ⟪z.2, u⟫ +
        z.1 * (ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫)) (by fun_prop) ?_).mono fun z hz _ _ _ => hz
      simp only [zero_smul, add_zero, zero_mul]
      exact mul_neg_of_pos_of_neg hz hu
    · refine (pos (fun z => ⟪x - a, v⟫ * ⟪z.2, u⟫ +
        (ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫)) (by fun_prop) hlt).mono fun z hz' h0 _ _ => ?_
      rw [inner_add_right, hz, real_inner_smul_right]
      have := mul_neg_of_pos_of_neg h0 hz'
      linarith
    · have e1 := pos (fun z => -⟪x - a, d + z.1 • u⟫) (by fun_prop) (by simpa using hz)
      have e2 := pos (fun z => ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫) (by fun_prop) hlt
      refine (e1.and e2).mono fun z hz' h0 hw hmax => ?_
      have h1 := hull z y s hy hs hw hmax
      have h2 : ⟪z.2, u⟫ ≤ 0 := by
        by_contra hc
        push Not at hc
        have := mul_neg_of_pos_of_neg h0 (mul_neg_of_neg_of_pos hs0 hc)
        linarith
      have h3 := mul_neg_of_pos_of_neg h0 hz'.2
      have h4 : 0 < ⟪x - a, d + z.1 • u⟫ := by linarith [hz'.1]
      have := mul_nonpos_of_nonneg_of_nonpos h4.le h2
      linarith
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε n => ∀ x ∈ V, 0 < ε → ⟪n, d + ε • v⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) →
      ⟪x - a, d + ε • v⟫ * ⟪n, u⟫ + ε * (ρ * ⟪n, cross d (x - a)⟫ + ⟪n, t⟫) < 0) loc)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, d + ε • v ≠ 0 := by
    have hc : Continuous fun ε : ℝ => d + ε • v := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hd)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝 0, det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) ≠ 0 := by
    have hc : Continuous fun ε : ℝ => det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) := by
      simp only [det3]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hdet)
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ := (((ev.and (ev1.and ev2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set ω := cross (d + ε • v) u + (ε * ρ) • d with hω
  refine hasInwardMotion_of_normals (ω := ω) (τ := ε • t - cross ω a) hε2 h1 h2 h3 hε3 fun x hx n hn hw hmax => ?_
  have e : cross ω x + (ε • t - cross ω a) = cross ω (x - a) + ε • t := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [e, hω, inner_tiltVel _ _ _ _ _ _ _ _ hw]
  exact hε1 n (by simpa using hn) x hx hε hw hmax

/-! ### The triangle -/

/-- A linear function has values `0`, `X`, `W` at the corners of a triangle. If it is maximal at a point that is not
on the side opposite to the third corner, then `W` is the maximum. -/
theorem max_corner {r s X W : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hrs : r + s ≤ 1) (h0 : 0 ≤ r * X + s * W)
    (h1 : X ≤ r * X + s * W) : 0 ≤ W ∧ X ≤ W := by
  constructor
  · by_contra hc
    push Not at hc
    have k := mul_neg_of_pos_of_neg hs hc
    have hX : 0 < X := by
      by_contra hX
      push Not at hX
      linarith [mul_nonpos_of_nonneg_of_nonpos hr hX]
    linarith [mul_nonneg (show 0 ≤ 1 - r by linarith) hX.le]
  · by_contra hc
    push Not at hc
    have k := mul_lt_mul_of_pos_left hc hs
    have hX : X < 0 := by
      by_contra hX
      push Not at hX
      linarith [mul_nonneg (show 0 ≤ 1 - r - s by linarith) hX]
    linarith [mul_nonpos_of_nonneg_of_nonpos hr hX.le, mul_neg_of_pos_of_neg hs hX]

/-- A normal at the corner `a + α e + f` is negative on the directions `g e - f` in the angle there. -/
theorem neg_at_corner {α g X Y : ℝ} (h : X ≠ 0 ∨ Y ≠ 0) (k1 : 0 ≤ α * X + Y) (k2 : X ≤ α * X + Y)
    (hg : -α < g ∧ g < 1 - α) : g * X - Y < 0 := by
  have h1 := mul_nonneg (sub_pos.2 hg.2).le k1
  have g2 : 0 < g + α := by linarith [hg.1]
  have h2 := mul_nonneg g2.le (sub_nonneg.2 k2)
  have e : g * X - Y = -((1 - α - g) * (α * X + Y)) - (g + α) * (α * X + Y - X) := by ring
  refine lt_of_le_of_ne (by linarith) fun h0 => ?_
  have h5 := (mul_eq_zero.1 (show (1 - α - g) * (α * X + Y) = 0 by linarith)).resolve_left (sub_pos.2 hg.2).ne'
  have h6 := (mul_eq_zero.1 (show (g + α) * (α * X + Y - X) = 0 by linarith)).resolve_left g2.ne'
  have hX0 : X = 0 := by linarith
  rcases h with h | h
  · exact h hX0
  · rw [hX0] at h5; exact h (by linarith)

/-- The shadow along `d` is the triangle with corners `a`, `a + e`, `a + α e + f`. The vertex `x` lies over the point
`a + (r + s α) e + s f`, at height `ζ`. The numbers `c`, `c'` give the tilt `v = c e - f` and the direction `u = c' e - f`; the
numbers `κ`, `η`, `η'` give the motion of the plane: It moves `a` by `-κ e + η f` and `a + e` by `-κ e + η' f`. -/
theorem hasInwardMotion_of_levelFrame {V : Finset ℝ³} {a d e f q p : ℝ³} {α β ζq ζp c c' κ η η' : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hed : ⟪e, d⟫ = 0) (hβ : β ≠ 0) (hf : f = β • cross d e)
    (ha : a ∈ V) (hb : a + e ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (hpa : p - a = α • e + f + ζp • d) (hqa : q - a = α • e + f + ζq • d) (hζq : 0 < ζq)
    (hdet : det3 (a - p) (a + e - p) d ≠ 0)
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (hV : ∀ x ∈ V, ∃ r s ζ : ℝ, x - a = (r + s * α) • e + s • f + ζ • d ∧ 0 ≤ r ∧ 0 ≤ s ∧ r + s ≤ 1 ∧
      (s = 0 → 0 ≤ ζ))
    (hc : -α < c ∧ c < 1 - α) (hc' : -α < c' ∧ c' < 1 - α)
    (hA : ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) → X ≤ 0 → α * X + Y ≤ 0 →
      ((∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d) → 0 ≤ c * X - Y) → -κ * X + η * Y < 0)
    (hB : ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) → 0 ≤ X → α * X + Y ≤ X →
      c * ⟪e, e⟫ * (c' * X - Y) + (-κ * X + η' * Y) < 0)
    (hcase : c' = c ∨ ∀ x ∈ V, ∀ r ζ : ℝ, x - a = r • e + ζ • d → 0 < ζ → r ≠ 0 ∧ r ≠ 1) :
    HasInwardMotion V := by
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have hfd : ⟪f, d⟫ = 0 := by rw [hf, real_inner_smul_left, inner_cross_left, mul_zero]
  have hfe : ⟪f, e⟫ = 0 := by rw [hf, real_inner_smul_left, inner_cross_right, mul_zero]
  have hde : ⟪d, e⟫ = 0 := by rw [real_inner_comm]; exact hed
  have hE : 0 < ⟪e, e⟫ := real_inner_self_pos.2 he
  refine hasInwardMotion_of_tilt (a := a) (d := d) (u := c' • e - f) (v := c • e - f) (t := (-κ) • e + η • f)
    (ρ := β * (η' - η)) hd hp ha hb hdet fun x hx n hn hnd => ?_
  by_cases hmax : ∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫
  · exact Or.inl hmax
  push Not at hmax
  right
  obtain ⟨r, s, ζ, hxa, hr, hs, hrs, hζ⟩ := hV x hx
  set X := ⟪n, e⟫ with hX
  set Y := ⟪n, f⟫ with hY
  -- `n` is not normal to both `e` and `f`
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hdt : det3 e (cross d e) d ≠ 0 := by
      have : det3 e (cross d e) d = ⟪e, e⟫ * ⟪d, d⟫ - ⟪e, d⟫ * ⟪e, d⟫ := by
        simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hed, mul_zero, sub_zero]
      exact (mul_pos hE hD).ne'
    obtain ⟨n1, n2, n3, h⟩ := exists_coords hdt n
    have h2 : ⟪n, cross d e⟫ = 0 := by
      have := hcon.2
      rw [hY, hf, real_inner_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hβ
    have h3 : ⟪n, n⟫ = 0 := by
      nth_rw 2 [h]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h2, hnd, ← hX, hcon.1]
      ring
    rw [inner_self_eq_zero.1 h3, norm_zero] at hn
    exact zero_ne_one hn
  have iv : ⟪n, c • e - f⟫ = c * X - Y := by rw [inner_sub_right, real_inner_smul_right]
  have iu : ⟪n, c' • e - f⟫ = c' * X - Y := by rw [inner_sub_right, real_inner_smul_right]
  -- the values at the vertices
  have val : ∀ (y : ℝ³) (k l m : ℝ), y - a = k • e + l • f + m • d → ⟪n, y⟫ = ⟪n, a⟫ + (k * X + l * Y) := by
    intro y k l m h
    have h1 : ⟪n, y - a⟫ = k * X + l * Y := by
      rw [h, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hnd, mul_zero, add_zero]
    rw [inner_sub_right] at h1
    linarith
  have vx := val x _ _ _ hxa
  have m0 := hmax a ha
  have m1 := hmax _ hb
  have m2 := hmax p hp
  rw [val (a + e) 1 0 0 (by module)] at m1
  rw [val p α 1 ζp (by rw [hpa, one_smul])] at m2
  rw [vx] at m0 m1 m2
  have hxd : ⟪x - a, d⟫ = ζ * ⟪d, d⟫ := by
    rw [hxa, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      hed, hfd]
    ring
  -- the point of the solid over `x` in the triangle `a`, `b`, `q`
  have hH : a + r • e + s • (q - a) ∈ convexHull ℝ (V : Set ℝ³) := by
    have h1 := (convex_convexHull ℝ (V : Set ℝ³)).sum_mem (t := Finset.univ) (w := ![1 - r - s, r, s])
      (z := ![a, a + e, q]) (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simpa))
    convert h1 using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hHx : a + r • e + s • (q - a) - x = (s * ζq - ζ) • d := by
    rw [show a + r • e + s • (q - a) - x = r • e + s • (q - a) - (x - a) by abel, hxa, hqa]; module
  rcases hs.lt_or_eq with hs0 | hs0
  · -- `x` is over the side `pa` or `pb`, or inside
    obtain ⟨k1, k2⟩ := max_corner (r := r) (s := s) (X := X) (W := α * X + Y) hr hs0 hrs (by linarith) (by linarith)
    rcases lt_or_ge ζ (s * ζq) with hlt | hge
    · left
      refine ⟨_, hH, _, hHx, ?_⟩
      rw [iv]
      exact mul_neg_of_pos_of_neg (by linarith) (neg_at_corner hXY k1 k2 hc)
    · right; left
      have := mul_pos hs0 hζq
      exact ⟨by rw [hxd]; exact mul_pos (by linarith) hD, by rw [iu]; exact neg_at_corner hXY k1 k2 hc'⟩
  · -- `x` is over the side `ab`
    subst hs0
    have hζ0 := hζ rfl
    simp only [zero_mul, add_zero, zero_smul] at hxa hrs hHx hH m0 m1 m2
    -- the motion of the plane at `x`
    have hsig : β * (η' - η) * ⟪n, cross d (x - a)⟫ + ⟪n, (-κ) • e + η • f⟫ =
        -κ * X + (η + r * (η' - η)) * Y := by
      have h1 : cross d (x - a) = r • cross d e := by
        rw [hxa]; ext i; fin_cases i <;> simp [cross] <;> ring
      have h2 : Y = β * ⟪n, cross d e⟫ := by rw [hY, hf, real_inner_smul_right]
      rw [h1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ← hX, ← hY, h2]
      ring
    rw [hsig, iv, iu, hxd]
    rcases hζ0.lt_or_eq with hpos | h0
    · have hzD := mul_pos hpos hD
      -- a normal at an inner point of the side
      have inner : r ≠ 0 → r ≠ 1 → 0 < c * X - Y := by
        intro h0 h1
        have r0 := lt_of_le_of_ne hr (Ne.symm h0)
        have r1 := lt_of_le_of_ne hrs h1
        have a1 : 0 ≤ X := nonneg_of_mul_nonneg_right (show 0 ≤ r * X by linarith) r0
        have a2 : X ≤ 0 := by
          by_contra hcon
          push Not at hcon
          linarith [mul_pos (sub_pos.2 r1) hcon]
        have a3 : X = 0 := le_antisymm a2 a1
        have a4 : Y ≠ 0 := hXY.resolve_left (fun h => h a3)
        rw [a3] at m2 ⊢
        have : Y < 0 := lt_of_le_of_ne (by linarith) a4
        linarith
      rcases lt_trichotomy (c * X - Y) 0 with hW | hW | hW
      · rcases hcase with rfl | hno
        · exact Or.inr (Or.inl ⟨hzD, hW⟩)
        · obtain ⟨h0, h1⟩ := hno x hx r ζ hxa hpos
          linarith [inner h0 h1]
      · rcases hcase with rfl | hno
        · refine Or.inr (Or.inr (Or.inr ⟨rfl, hzD, ?_, _, hH, _, hHx, by linarith⟩))
          by_cases r0 : r = 0
          · subst r0
            have := hA X Y hXY (by linarith) (by linarith) (fun _ => hW.ge)
            linarith
          by_cases r1 : r = 1
          · subst r1
            have := hB X Y hXY (by linarith) (by linarith)
            rw [hW] at this
            linarith
          · linarith [inner r0 r1]
        · obtain ⟨h0, h1⟩ := hno x hx r ζ hxa hpos
          linarith [inner h0 h1]
      · exact Or.inl ⟨_, hH, _, hHx, by rw [zero_sub]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hW⟩
    · -- `x` is `a` or `b`
      subst h0
      rw [zero_smul, add_zero] at hxa
      have hr01 : r = 0 ∨ r = 1 := by
        by_contra hcon
        push Not at hcon
        refine hline a ha x hx _ hb ?_ ?_ ?_ ?_
        · intro h
          rw [← h, sub_self] at hxa
          exact (smul_ne_zero hcon.1 he) hxa.symm
        · intro h; exact he (by simpa using h)
        · intro h
          have : (r - 1) • e = 0 := by rw [sub_smul, ← hxa, h]; module
          exact (smul_ne_zero (sub_ne_zero.2 hcon.2) he) this
        · rw [hxa, add_sub_cancel_left]; ext i; fin_cases i <;> simp [cross] <;> ring
      have hxv : ⟪x - a, c • e - f⟫ = r * (c * ⟪e, e⟫) := by
        rw [hxa, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm f e, hfe]; ring
      rcases hr01 with rfl | rfl
      · by_cases hup : ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d
        · by_cases hW : 0 ≤ c * X - Y
          · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
            have := hA X Y hXY (by linarith) (by linarith) (fun _ => hW)
            rw [hxv]; linarith
          · push Not at hW
            obtain ⟨y, hy, s, hs, hya⟩ := hup
            refine Or.inl ⟨y, subset_convexHull ℝ _ hy, s, ?_, mul_neg_of_pos_of_neg hs hW⟩
            rw [zero_smul, sub_eq_zero] at hxa
            rw [hxa, hya]
        · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
          have := hA X Y hXY (by linarith) (by linarith) (fun h => absurd h hup)
          rw [hxv]; linarith
      · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
        have := hB X Y hXY (by linarith) (by linarith)
        rw [hxv]; linarith

/-! ### The choice of the numbers -/

/-- What we know about the solid: The shadow along `d` is the triangle `pab`, no vertex is below the
side `ab`, the corners `a` and `b` have the same height, and `p` is higher. -/
structure LevelCorner (V : Finset ℝ³) (p a b d : ℝ³) : Prop where
  hp : p ∈ V
  ha : a ∈ V
  hb : b ∈ V
  hD : det3 (a - p) (b - p) d ≠ 0
  hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0
  hV : ∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • d ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z)
  level : ⟪b - a, d⟫ = 0
  high : 0 < ⟪p - a, d⟫

theorem LevelCorner.swap {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCorner V p a b d) : LevelCorner V p b a d where
  hp := h.hp
  ha := h.hb
  hb := h.ha
  hD := by rw [det3_swap]; exact neg_ne_zero.2 h.hD
  hline := h.hline
  hV v hv := by
    obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h.hV v hv
    exact ⟨y, x, z, by rw [h1]; module, h3, h2, by linarith, fun h => h5 (by linarith)⟩
  level := by have := h.level; rw [← neg_sub, inner_neg_left, this, neg_zero]
  high := by
    have h1 := h.level
    have h2 := h.high
    rw [inner_sub_left] at h1 h2 ⊢
    linarith

/-- The frame `e = b - a`, `f`, `d` of a level shadow. -/
theorem LevelCorner.frame {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCorner V p a b d) :
    ∃ α β ζ : ℝ, β ≠ 0 ∧ 0 < ζ ∧ p - a = α • (b - a) + β • cross d (b - a) + ζ • d ∧
      ⟪p - a, b - a⟫ = α * ⟪b - a, b - a⟫ ∧ 0 < ⟪b - a, b - a⟫ ∧ b - a ≠ 0 ∧ d ≠ 0 := by
  have hD := h.hD
  have hlev := h.level
  have hd : d ≠ 0 := by
    intro h0; apply hD; rw [h0]; simp [det3]
  have he : b - a ≠ 0 := by
    intro h0; apply hD
    rw [sub_eq_zero.1 h0, det3_expand]; ring
  have hDD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have hE : 0 < ⟪b - a, b - a⟫ := real_inner_self_pos.2 he
  have hdt : det3 (b - a) (cross d (b - a)) d ≠ 0 := by
    have : det3 (b - a) (cross d (b - a)) d =
        ⟪b - a, b - a⟫ * ⟪d, d⟫ - ⟪b - a, d⟫ * ⟪b - a, d⟫ := by
      generalize b - a = e
      simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [this, hlev, mul_zero, sub_zero]
    exact (mul_pos hE hDD).ne'
  obtain ⟨α, β, ζ, hpa⟩ := exists_coords hdt (p - a)
  have hed : ⟪d, b - a⟫ = 0 := by rw [real_inner_comm]; exact hlev
  refine ⟨α, β, ζ, ?_, ?_, hpa, ?_, hE, he, hd⟩
  · rintro rfl
    apply hD
    have e1 : a - p = (-α) • (b - a) + (-ζ) • d := by rw [← neg_sub, hpa]; module
    have e2 : b - p = (1 - α) • (b - a) + (-ζ) • d := by
      rw [show b - p = (b - a) + (a - p) by abel, e1]; module
    rw [e1, e2]
    generalize b - a = e
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have h1 := h.high
    rw [hpa] at h1
    simp only [inner_add_left, real_inner_smul_left, hlev, inner_cross_left] at h1
    by_contra hc
    push Not at hc
    nlinarith only [hDD, h1, hc]
  · rw [hpa]
    simp only [inner_add_left, real_inner_smul_left, hed, inner_cross_right]
    ring

theorem LevelCorner.coords {V : Finset ℝ³} {p a b d f : ℝ³} {α ζ : ℝ} (h : LevelCorner V p a b d)
    (hpa : p - a = α • (b - a) + f + ζ • d) : ∀ x ∈ V, ∃ r s ζ : ℝ,
      x - a = (r + s * α) • (b - a) + s • f + ζ • d ∧ 0 ≤ r ∧ 0 ≤ s ∧ r + s ≤ 1 ∧ (s = 0 → 0 ≤ ζ) := by
  intro v hv
  obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h.hV v hv
  refine ⟨y, 1 - x - y, z + (1 - x - y) * ζ, ?_, h3, by linarith, by linarith, fun h => ?_⟩
  · rw [show v - a = (v - p) + (p - a) by abel, h1,
      show x • (a - p) + y • (b - p) + z • d + (p - a) = (1 - x - y) • (p - a) + y • (b - a) + z • d by
        module, hpa]
    module
  · rw [h, zero_mul, add_zero]; exact h5 (by linarith)

/-- The angle at `b` is acute. The angle at `a` is obtuse, or a vertex lies over `a`. -/
theorem LevelCorner.hasInwardMotion_of_side {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCorner V p a b d)
    (hb : ⟪p - a, b - a⟫ < ⟪b - a, b - a⟫)
    (ha : ⟪p - a, b - a⟫ < 0 ∨ ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d) : HasInwardMotion V := by
  obtain ⟨α, β, ζ, hβ, hζ, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha hb
  set E := ⟪b - a, b - a⟫ with hEdef
  have hα1 : α < 1 := by by_contra hc; push Not at hc; nlinarith only [hb, hE, hc]
  obtain ⟨c, m, hc0, hc1, hc2, hm, hmA⟩ : ∃ c m : ℝ, 0 < c ∧ -α < c ∧ c < 1 - α ∧ 0 < m ∧
      ∀ X Y : ℝ, X ≤ 0 → α * X + Y ≤ 0 →
        ((∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d) → 0 ≤ c * X - Y) → Y ≤ m * X := by
    rcases ha with ha | ha
    · have hα0 : α < 0 := by by_contra hc; push Not at hc; nlinarith only [hE, ha, hc]
      exact ⟨-α + 1 / 2, -α, by linarith, by linarith, by linarith, by linarith, fun X Y _ h2 _ => by linarith⟩
    · refine ⟨(1 - α + max 0 (-α)) / 2, (1 - α + max 0 (-α)) / 2, ?_, ?_, ?_, ?_, fun X Y _ _ h3 => by linarith [h3 ha]⟩
      · linarith [le_max_left 0 (-α)]
      · linarith [le_max_right 0 (-α)]
      · have : max 0 (-α) < 1 - α := max_lt (by linarith) (by linarith)
        linarith
      · linarith [le_max_left 0 (-α)]
  set κ := 2 + (1 - α) + c * c * E with hκ
  have hκ0 : 0 < κ := by have := mul_pos (mul_pos hc0 hc0) hE; linarith
  refine hasInwardMotion_of_levelFrame (a := a) (d := d) (e := b - a) (q := p) (p := p) (α := α) (β := β)
    (ζq := ζ) (ζp := ζ) (c := c) (c' := c) (κ := κ) (η := 2 * κ / m) (η' := c * E + 1)
    hd he h.level hβ rfl h.ha (by rw [add_sub_cancel]; exact h.hb) h.hp h.hp hpa
    hpa hζ
    (by rw [add_sub_cancel]; exact h.hD) h.hline (h.coords hpa) ⟨hc1, hc2⟩ ⟨hc1, hc2⟩ ?_ ?_ (Or.inl rfl)
  · intro X Y hXY h1 h2 h3
    have h4 := hmA X Y h1 h2 h3
    have h5 : 2 * κ / m * Y ≤ 2 * κ * X := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * κ / m by positivity)
      rwa [show 2 * κ / m * (m * X) = 2 * κ * X by field_simp] at this
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith only [hκ0, h5, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      have := mul_neg_of_pos_of_neg (show 0 < 2 * κ / m by positivity) hY
      linarith
  · intro X Y hXY h1 h2
    have e1 : c * E * (c * X - Y) + (-κ * X + (c * E + 1) * Y) = Y - (2 + (1 - α)) * X := by rw [hκ]; ring
    rw [e1]
    rcases h1.lt_or_eq with h1 | h1
    · linarith only [h2, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      linarith

/-- The angles at `a` and `b` are acute, and no vertex lies over `a` or `b`. -/
theorem LevelCorner.hasInwardMotion_of_acute {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCorner V p a b d)
    (ha : 0 < ⟪p - a, b - a⟫) (hb : ⟪p - a, b - a⟫ < ⟪b - a, b - a⟫)
    (na : ¬ ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d)
    (nb : ¬ ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - b = s • d) : HasInwardMotion V := by
  obtain ⟨α, β, ζ, hβ, hζ, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha hb
  set E := ⟪b - a, b - a⟫ with hEdef
  have hα1 : α < 1 := by by_contra hc; push Not at hc; nlinarith only [hb, ha, hc]
  have hα0 : 0 < α := by by_contra hc; push Not at hc; nlinarith only [hb, ha, hα1, hc]
  set θ := α * (1 - α) * E / 16 with hθ
  have hθ0 : 0 < θ := by have := mul_pos (mul_pos hα0 (sub_pos.2 hα1)) hE; linarith
  refine hasInwardMotion_of_levelFrame (a := a) (d := d) (e := b - a) (q := p) (p := p) (α := α) (β := β)
    (ζq := ζ) (ζp := ζ) (c := -α / 2) (c' := (1 - α) / 2) (κ := -θ) (η := θ) (η' := -α / 2 * E + θ)
    hd he h.level hβ rfl h.ha (by rw [add_sub_cancel]; exact h.hb) h.hp h.hp hpa
    hpa hζ
    (by rw [add_sub_cancel]; exact h.hD) h.hline (h.coords hpa) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ?_ ?_ (Or.inr ?_)
  · intro X Y hXY h1 h2 _
    have e1 : - -θ * X + θ * Y = θ * (X + Y) := by ring
    rw [e1]
    refine mul_neg_of_pos_of_neg hθ0 ?_
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith only [hb, ha, h2, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      linarith
  · intro X Y hXY h1 h2
    have e1 : -α / 2 * E * ((1 - α) / 2 * X - Y) + (- -θ * X + (-α / 2 * E + θ) * Y) = θ * (Y - 3 * X) := by
      rw [hθ]; ring
    rw [e1]
    refine mul_neg_of_pos_of_neg hθ0 ?_
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith only [hb, ha, h2, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      linarith
  · intro x hx r ζ hxa hpos
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact na ⟨x, hx, ζ, hpos, by rw [hxa]; module⟩
    · rintro rfl
      exact nb ⟨x, hx, ζ, hpos, by rw [show x - b = (x - a) - (b - a) by abel, hxa]; module⟩

/-! ### A right angle -/

/-- The velocity of `o + X`, tested on a normal of the view `w`. -/
theorem inner_turnVel (n w u d X t : ℝ³) (ε ρ : ℝ) (hn : ⟪n, w⟫ = 0) :
    ⟪n, cross (cross w u + ρ • d) X + ε • t⟫ =
      ⟪X, w⟫ * ⟪n, u⟫ + ρ * ⟪n, cross d X⟫ + ε * ⟪n, t⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hn ⊢
  linear_combination (-(X 0 * u 0 + X 1 * u 1 + X 2 * u 2)) * hn

/-- **Motions near a view, with a turn.** The view `d` is tilted to `d + ε v`. The motion moves the point `x` by
`⟪x - o, d + ε v⟫ u + ρ d × (x - o) + ε t`. So it contains a turn in the plane of the shadow about the point `o`, and this turn does not
become small with `ε` (as it does in `hasInwardMotion_of_tilt`). For each vertex `x` and each normal `n` of `d` one of four
reasons shows that near `n` the motion is inward at `x`, or that `x` is not on the rim there. The last reason is for a vertex `x`
that moves along the rim at `ε = 0`, in the direction of another vertex `y`. (Or it does not move, if `σ = 0`.) -/
theorem hasInwardMotion_of_turn {V : Finset ℝ³} {o d u v t p₁ p₂ p₃ : ℝ³} {ρ : ℝ} (hd : d ≠ 0)
    (h1 : p₁ ∈ V) (h2 : p₂ ∈ V) (h3 : p₃ ∈ V) (hdet : det3 (p₂ - p₁) (p₃ - p₁) d ≠ 0)
    (h : ∀ x ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ⟪n, d⟫ = 0 →
      (∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫) ∨
      (∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, y - x = s • d ∧ s * ⟪n, v⟫ < 0) ∨
      ⟪x - o, d⟫ * ⟪n, u⟫ + ρ * ⟪n, cross d (x - o)⟫ < 0 ∨
      (⟪x - o, d⟫ = 0 ∧ ∃ y ∈ V, ∃ σ δ : ℝ, 0 ≤ σ ∧ ρ • cross d (x - o) = σ • (y - x) - δ • d ∧
        ⟪x - o, v⟫ * ⟪n, u⟫ + δ * ⟪n, v⟫ + ⟪n, t⟫ < 0)) :
    HasInwardMotion V := by
  classical
  -- the statement near one normal
  have loc : ∀ n ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ∀ x ∈ V, 0 < z.1 →
      ⟪z.2, d + z.1 • v⟫ = 0 → (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) →
      ⟪x - o, d + z.1 • v⟫ * ⟪z.2, u⟫ + ρ * ⟪z.2, cross d (x - o)⟫ + z.1 * ⟪z.2, t⟫ < 0 := by
    intro n hn
    have hn1 : ‖n‖ = 1 := by simpa using hn
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, n) < 0 → ∀ᶠ z in 𝓝 ((0 : ℝ), n), g z < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hnd : ⟪n, d⟫ = 0
    swap
    · have : ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ⟪z.2, d + z.1 • v⟫ ≠ 0 := by
        have hc : Continuous fun z : ℝ × ℝ³ => ⟪z.2, d + z.1 • v⟫ := by fun_prop
        exact hc.continuousAt.eventually_ne (by simpa using hnd)
      exact this.mono fun z hz _ h0 => absurd h0 hz
    have hnv : ∀ z : ℝ × ℝ³, ⟪z.2, d + z.1 • v⟫ = 0 → ⟪z.2, d⟫ = -(z.1 * ⟪z.2, v⟫) := by
      intro z hz
      rw [inner_add_right, real_inner_smul_right] at hz
      linarith
    rcases h x hx n hn1 hnd with ⟨y, hy, hlt⟩ | ⟨y, hy, s, hs, hlt⟩ | hlt | ⟨hz, y, hy, σ, δ, hσ, he, hlt⟩
    · have := pos (fun z => ⟪z.2, x⟫ - ⟪z.2, y⟫) (by fun_prop) (by simpa using hlt)
      exact this.mono fun z hz _ _ hmax => absurd (hmax y hy) (by linarith)
    · have := pos (fun z => s * ⟪z.2, v⟫) (by fun_prop) hlt
      refine this.mono fun z hz h0 hw hmax => ?_
      have h1 := le_of_mem_convexHull hy hmax
      have h2 : ⟪z.2, y - x⟫ = s * ⟪z.2, d⟫ := by rw [hs, real_inner_smul_right]
      rw [inner_sub_right, hnv z hw] at h2
      nlinarith only [hz, h0, h1, h2]
    · refine (pos (fun z => ⟪x - o, d + z.1 • v⟫ * ⟪z.2, u⟫ + ρ * ⟪z.2, cross d (x - o)⟫ + z.1 * ⟪z.2, t⟫)
        (by fun_prop) ?_).mono fun z hz _ _ _ => hz
      simpa only [zero_smul, add_zero, zero_mul] using hlt
    · refine (pos (fun z => ⟪x - o, v⟫ * ⟪z.2, u⟫ + δ * ⟪z.2, v⟫ + ⟪z.2, t⟫) (by fun_prop) hlt).mono
        fun z hz' h0 hw hmax => ?_
      have h4 : ρ * ⟪z.2, cross d (x - o)⟫ = σ * (⟪z.2, y⟫ - ⟪z.2, x⟫) + δ * (z.1 * ⟪z.2, v⟫) := by
        rw [← real_inner_smul_right, he, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
          hnv z hw]
        ring
      have h5 := mul_nonneg hσ (sub_nonneg.2 (hmax y hy))
      rw [h4, inner_add_right, hz, real_inner_smul_right]
      have := mul_neg_of_pos_of_neg h0 hz'
      linarith
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε n => ∀ x ∈ V, 0 < ε → ⟪n, d + ε • v⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) →
      ⟪x - o, d + ε • v⟫ * ⟪n, u⟫ + ρ * ⟪n, cross d (x - o)⟫ + ε * ⟪n, t⟫ < 0) loc)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, d + ε • v ≠ 0 := by
    have hc : Continuous fun ε : ℝ => d + ε • v := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hd)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝 0, det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) ≠ 0 := by
    have hc : Continuous fun ε : ℝ => det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) := by
      simp only [det3]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hdet)
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ := (((ev.and (ev1.and ev2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set ω := cross (d + ε • v) u + ρ • d with hω
  refine hasInwardMotion_of_normals (ω := ω) (τ := ε • t - cross ω o) hε2 h1 h2 h3 hε3 fun x hx n hn hw hmax => ?_
  have e : cross ω x + (ε • t - cross ω o) = cross ω (x - o) + ε • t := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [e, hω, inner_turnVel _ _ _ _ _ _ _ _ hw]
  exact hε1 n (by simpa using hn) x hx hε hw hmax

/-- The shadow has a right angle at `a`, and no other vertex is over `a`. We tilt the view such that both sides at `p` show the upper boundary.
The motion moves high points in the direction from `p` to `a`, and it turns the shadow about `b`, so that `a` moves
toward `p`. This does not move `a` across the side `pa`, because this side is not straight in the tilted view: The vertices next to `a` are
farther inside. -/
theorem LevelCorner.hasInwardMotion_of_right {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCorner V p a b d)
    (ha : ⟪p - a, b - a⟫ = 0) (na : ¬ ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d) : HasInwardMotion V := by
  obtain ⟨α, β, ζp, hβ, hζq, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha
  obtain rfl : α = 0 := (mul_eq_zero.1 ha).resolve_right hE.ne'
  have hV := h.coords hpa
  have hline := h.hline
  have hdet := h.hD
  have haV := h.ha
  have hbV := h.hb
  have hpV := h.hp
  have hqV := h.hp
  have hed := h.level
  have hqa : p - a = β • cross d (b - a) + ζp • d := by rw [hpa]; module
  have hba : b = a + (b - a) := by abel
  obtain ⟨ζq, hz⟩ : ∃ z, z = ζp := ⟨_, rfl⟩
  rw [← hz] at hζq hqa
  generalize b - a = e at *
  set f := β • cross d e with hf
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have hfd : ⟪f, d⟫ = 0 := by rw [hf, real_inner_smul_left, inner_cross_left, mul_zero]
  set G := β ^ 2 * ⟪d, d⟫ with hG
  have hG0 : 0 < G := by positivity
  set σ := ζq * ⟪d, d⟫ / (2 * (1 + G)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσG : 2 * (σ * (1 + G)) = ζq * ⟪d, d⟫ := by rw [hσ]; field_simp
  have hk : 0 < σ * ζq := mul_pos hσ0 hζq
  -- the turn
  have turn : ∀ (x : ℝ³) (r s ζ : ℝ), x - a = r • e + s • f + ζ • d →
      (-(β * σ)) • cross d (x - b) = (σ * (1 - r)) • f + (σ * s * G) • e - (σ * s * β ^ 2 * ⟪e, d⟫) • d := by
    intro x r s ζ hx
    have h1 : x - b = (r - 1) • e + s • f + ζ • d := by
      rw [hba, show x - (a + e) = (x - a) - e by abel, hx]; module
    have h2 : cross d (cross d e) = ⟪e, d⟫ • d - ⟪d, d⟫ • e := by
      ext i; fin_cases i <;> 
        simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk] <;> ring
    have h3 : ∀ g : ℝ³, cross d ((r - 1) • e + s • β • g + ζ • d) = (r - 1) • cross d e + (s * β) • cross d g := by
      intro g
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [h1, hf, h3, h2, hG]
    module
  refine hasInwardMotion_of_turn (o := b) (d := d) (u := -f) (v := (1 / 2 : ℝ) • e - f)
    (t := (-(σ * ζq / 4)) • e + (σ * ζq / 8) • f) (ρ := -(β * σ)) hd hpV haV hbV hdet fun x hx n hn hnd => ?_
  by_cases hmax : ∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫
  · exact Or.inl hmax
  push Not at hmax
  right
  obtain ⟨r, s, ζ, hxa, hr, hs, hrs, hζ⟩ := hV x hx
  rw [mul_zero, add_zero] at hxa
  set X := ⟪n, e⟫ with hX
  set Y := ⟪n, f⟫ with hY
  -- `n` is not normal to both `e` and `f`
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hdt : det3 e (cross d e) d ≠ 0 := by
      have : det3 e (cross d e) d = ⟪e, e⟫ * ⟪d, d⟫ - ⟪e, d⟫ * ⟪e, d⟫ := by
        simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hed, mul_zero, sub_zero]
      exact (mul_pos hE hD).ne'
    obtain ⟨n1, n2, n3, h⟩ := exists_coords hdt n
    have h2 : ⟪n, cross d e⟫ = 0 := by
      have := hcon.2
      rw [hY, hf, real_inner_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hβ
    have h3 : ⟪n, n⟫ = 0 := by
      nth_rw 2 [h]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h2, hnd, ← hX, hcon.1]
      ring
    rw [inner_self_eq_zero.1 h3, norm_zero] at hn
    exact zero_ne_one hn
  have iv : ⟪n, (1 / 2 : ℝ) • e - f⟫ = 1 / 2 * X - Y := by rw [inner_sub_right, real_inner_smul_right]
  have iu : ⟪n, -f⟫ = -Y := by rw [inner_neg_right]
  have it : ⟪n, (-(σ * ζq / 4)) • e + (σ * ζq / 8) • f⟫ = -(σ * ζq / 4) * X + σ * ζq / 8 * Y := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- the values at the vertices
  have val : ∀ (y : ℝ³) (k l m : ℝ), y - a = k • e + l • f + m • d → ⟪n, y⟫ = ⟪n, a⟫ + (k * X + l * Y) := by
    intro y k l m h
    have h1 : ⟪n, y - a⟫ = k * X + l * Y := by
      rw [h, inner_add_right, inner_add_right, real_inner_smul_right n e k, real_inner_smul_right n f l,
        real_inner_smul_right n d m, hnd, mul_zero, add_zero]
    rw [inner_sub_right] at h1
    linarith only [h1]
  have vx := val x _ _ _ hxa
  have m0 := hmax a haV
  have m1 := hmax b hbV
  have m2 := hmax p hpV
  rw [val b 1 0 0 (by rw [hba]; module)] at m1
  rw [val p 0 1 ζp (by rw [hpa, one_smul])] at m2
  rw [vx] at m0 m1 m2
  have hxd : ⟪x - b, d⟫ = ζ * ⟪d, d⟫ := by
    rw [hba, show x - (a + e) = (x - a) - e by abel, hxa]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hed, hfd]
    ring
  -- the motion for `ε = 0`
  have hturn : -(β * σ) * ⟪n, cross d (x - b)⟫ = σ * ((1 - r) * Y + s * G * X) := by
    rw [← real_inner_smul_right, turn x r s ζ hxa, hed]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hnd, ← hX, ← hY]
    ring
  -- the point of the solid over `x` in the triangle `a`, `b`, `p`
  have hH : a + r • e + s • (p - a) ∈ convexHull ℝ (V : Set ℝ³) := by
    have h1 := (convex_convexHull ℝ (V : Set ℝ³)).sum_mem (t := Finset.univ) (w := ![1 - r - s, r, s])
      (z := ![a, b, p]) (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simpa))
    convert h1 using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show r • b = r • a + r • e by rw [← smul_add, ← hba]]
    module
  have hHx : a + r • e + s • (p - a) - x = (s * ζq - ζ) • d := by
    rw [show a + r • e + s • (p - a) - x = r • e + s • (p - a) - (x - a) by abel, hxa, hqa]; module
  rcases hs.lt_or_eq with hs0 | hs0
  · -- `x` is over the side `pa` or `pb`, or inside
    obtain ⟨k1, k2⟩ := max_corner (r := r) (s := s) (X := X) (W := Y) hr hs0 hrs (by linarith only [m0]) (by linarith only [m1])
    rcases lt_or_ge ζ (s * ζq) with hlt | hge
    · left
      refine ⟨_, hH, _, hHx, ?_⟩
      rw [iv]
      exact mul_neg_of_pos_of_neg (by linarith only [hlt])
        (neg_at_corner (α := 0) hXY (by linarith only [k1]) (by linarith only [k2]) ⟨by norm_num, by norm_num⟩)
    · right; left
      rw [hxd, iu, hturn]
      rcases k1.lt_or_eq with hY0 | hY0
      · -- `x` is over the side `pb`
        have hrs1 : 1 - r = s := by
          by_contra hcon
          have h1 : 0 < 1 - r - s := lt_of_le_of_ne (by linarith only [hrs]) fun h0 => hcon (by linarith only [hrs, h0])
          have := mul_le_mul_of_nonneg_left k2 hr
          linarith only [m2, this, mul_pos h1 hY0]
        rw [hrs1]
        have h1 : s * ζq * ⟪d, d⟫ * Y ≤ ζ * ⟪d, d⟫ * Y := by gcongr
        have h2 : σ * (s * Y + s * G * X) ≤ σ * (s * Y + s * G * Y) := by gcongr
        have h3 : 0 < σ * (1 + G) * (s * Y) := by positivity
        have h4 : s * ζq * ⟪d, d⟫ * Y = 2 * (σ * (1 + G) * (s * Y)) := by linear_combination (-(s * Y)) * hσG
        linarith only [h1, h2, h3, h4]
      · -- `x` is over the side `pa`
        have hXn : X < 0 := lt_of_le_of_ne (by linarith only [k2, hY0]) (hXY.resolve_right (by rw [← hY0]; simp))
        rw [← hY0]
        have := mul_neg_of_pos_of_neg (show 0 < σ * (s * G) by positivity) hXn
        linarith only [this]
  · -- `x` is over the side `ab`
    subst hs0
    have hζ0 := hζ rfl
    simp only [zero_mul, add_zero, zero_smul] at hxa hrs hHx hH m0 m1 m2 hturn
    rcases hζ0.lt_or_eq with hpos | h0
    · rcases lt_or_ge 0 (1 / 2 * X - Y) with hW | hW
      · exact Or.inl ⟨_, hH, _, hHx, by rw [iv, zero_sub]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hW⟩
      · -- `x` is over `b`
        have r0 : 0 < r := lt_of_le_of_ne hr fun h0 => na ⟨x, hx, ζ, hpos, by rw [hxa, ← h0]; module⟩
        have a1 : 0 ≤ X := nonneg_of_mul_nonneg_right (show 0 ≤ r * X by linarith only [m0]) r0
        have hY0 : 0 < Y := by
          refine lt_of_le_of_ne (by linarith only [hW, a1]) fun h0 => ?_
          have : X = 0 := by linarith only [hW, a1, h0]
          rcases hXY with h | h
          · exact h this
          · exact h h0.symm
        have r1 : r = 1 := by
          by_contra hcon
          have : 0 < X := by
            by_contra hc
            have : X = 0 := le_antisymm (not_lt.1 hc) a1
            rw [this] at m2; linarith only [m2, hY0]
          linarith only [m1, mul_pos (sub_pos.2 (lt_of_le_of_ne hrs hcon)) this]
        right; left
        rw [hxd, iu, hturn, r1]
        have := mul_pos (mul_pos hpos hD) hY0
        linarith only [this]
    · -- `x` is `a` or `b`
      subst h0
      rw [zero_smul, add_zero] at hxa
      have hr01 : r = 0 ∨ r = 1 := by
        by_contra hcon
        push Not at hcon
        refine hline a haV x hx b hbV ?_ ?_ ?_ ?_
        · intro h
          rw [← h, sub_self] at hxa
          exact (smul_ne_zero hcon.1 he) hxa.symm
        · intro h; rw [hba] at h; exact he (by simpa using h)
        · intro h
          have : (r - 1) • e = 0 := by
            rw [sub_smul, ← hxa, h]; nth_rw 1 [hba]; module
          exact (smul_ne_zero (sub_ne_zero.2 hcon.2) he) this
        · rw [hxa, show b - a = e by rw [hba]; abel]; ext i; fin_cases i <;> simp [cross] <;> ring
      rcases hr01 with rfl | rfl
      · -- `a` moves toward `p`
        rcases (show Y ≤ 0 by linarith only [m2]).lt_or_eq with hY0 | hY0
        · right; left
          rw [hxd, hturn]
          linarith only [mul_neg_of_pos_of_neg hσ0 hY0]
        · have hXn : X < 0 := lt_of_le_of_ne (by linarith only [m1]) (hXY.resolve_right (by rw [hY0]; simp))
          right; right
          refine ⟨by rw [hxd]; ring, p, hqV, σ, σ * ζq, hσ0.le, ?_, ?_⟩
          · rw [turn x 0 0 0 (by rw [hxa]; module)]
            rw [zero_smul, sub_eq_zero] at hxa
            rw [hxa, hqa]; module
          · rw [iu, iv, it, hY0]
            linarith only [mul_neg_of_pos_of_neg hk hXn]
      · -- `b` does not move for `ε = 0`
        have hxb : x - b = 0 := by rw [hba, show x - (a + e) = (x - a) - e by abel, hxa]; module
        right; right
        refine ⟨by rw [hxb, inner_zero_left], x, hx, 0, 0, le_rfl, ?_, ?_⟩
        · rw [turn x 1 0 0 (by rw [hxa]; module)]; module
        · rw [hxb, inner_zero_left, it]
          have h1 : 0 ≤ X := by linarith only [m0]
          have h2 : Y - 2 * X < 0 := by
            rcases h1.lt_or_eq with h1 | h1
            · linarith only [m2, h1]
            · have : Y ≠ 0 := hXY.resolve_left (by rw [← h1]; simp)
              have := lt_of_le_of_ne (show Y ≤ 0 by linarith only [m2, h1]) this
              linarith only [m0, this]
          linarith only [mul_neg_of_pos_of_neg hk h2]

/-- **Level corners.** The shadow along `d` is the triangle `pab`, no vertex is below the side `ab`, and `a` and `b` have the
same height, below `p`. Then `V` has an inward first-order motion. -/
theorem LevelCorner.hasInwardMotion {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCorner V p a b d) : HasInwardMotion V := by
  have hE : 0 < ⟪b - a, b - a⟫ := by obtain ⟨_, _, _, _, _, _, _, hE, _⟩ := h.frame; exact hE
  -- the same numbers from the other side
  have s1 : ⟪p - b, b - a⟫ = ⟪p - a, b - a⟫ - ⟪b - a, b - a⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have s2 : ⟪p - b, a - b⟫ = ⟪b - a, b - a⟫ - ⟪p - a, b - a⟫ := by
    rw [← neg_sub b a, inner_neg_right, s1]; ring
  have s3 : ⟪a - b, a - b⟫ = ⟪b - a, b - a⟫ := by rw [← neg_sub b a, inner_neg_neg]
  by_cases ua : ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - a = s • d
  · rcases lt_or_ge ⟪p - a, b - a⟫ ⟪b - a, b - a⟫ with h1 | h1
    · exact h.hasInwardMotion_of_side h1 (Or.inr ua)
    · by_cases ub : ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - b = s • d
      · exact h.swap.hasInwardMotion_of_side (by linarith) (Or.inr ub)
      rcases h1.lt_or_eq with h1 | h1
      · exact h.swap.hasInwardMotion_of_side (by linarith) (Or.inl (by linarith))
      · exact h.swap.hasInwardMotion_of_right (by linarith) ub
  rcases lt_trichotomy ⟪p - a, b - a⟫ 0 with h0 | h0 | h0
  · exact h.hasInwardMotion_of_side (by linarith) (Or.inl h0)
  · exact h.hasInwardMotion_of_right h0 ua
  by_cases ub : ∃ y ∈ V, ∃ s : ℝ, 0 < s ∧ y - b = s • d
  · exact h.swap.hasInwardMotion_of_side (by linarith) (Or.inr ub)
  rcases lt_trichotomy ⟪p - a, b - a⟫ ⟪b - a, b - a⟫ with h1 | h1 | h1
  · exact h.hasInwardMotion_of_acute h0 h1 ua ub
  · exact h.swap.hasInwardMotion_of_right (by linarith) ub
  · exact h.swap.hasInwardMotion_of_side (by linarith) (Or.inl (by linarith))

/-- The same for an edge `pq`, where `q` is higher than `a` and `b`. -/
structure LevelShadow (V : Finset ℝ³) (p q a b : ℝ³) : Prop where
  hp : p ∈ V
  hq : q ∈ V
  ha : a ∈ V
  hb : b ∈ V
  hD : det3 (a - p) (b - p) (q - p) ≠ 0
  hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0
  hV : ∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • (q - p) ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z)
  level : ⟪b - a, q - p⟫ = 0
  high : 0 < ⟪q - a, q - p⟫

theorem LevelShadow.hasInwardMotion {V : Finset ℝ³} {p q a b : ℝ³} (h : LevelShadow V p q a b) : HasInwardMotion V := by
  refine LevelCorner.hasInwardMotion (p := q) (a := a) (b := b) (d := q - p)
    ⟨h.hq, h.ha, h.hb, ?_, h.hline, fun v hv => ?_, h.level, h.high⟩
  · have e : det3 (a - q) (b - q) (q - p) = det3 (a - p) (b - p) (q - p) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e]; exact h.hD
  · obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h.hV v hv
    refine ⟨x, y, z + (x + y) - 1, ?_, h2, h3, h4, fun e => by linarith [h5 e]⟩
    rw [show v - q = (v - p) - (q - p) by abel, h1]; module

/-! ### Two faces with all vertices -/

/-- The shadow along the edge at two faces `φ = 0` and `ψ = 0` is a triangle: `a` is on the first face, `b` is on the
second one, and no vertex is beyond the line `ab` in the shadow. A vertex over this line is on one of the two faces. -/
structure TriangularAt (V : Finset ℝ³) (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) (a b : ℝ³) : Prop where
  nonpos : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0
  φa : φ a = 0
  ψa : ψ a < 0
  ψb : ψ b = 0
  φb : φ b < 0
  le : ∀ v ∈ V, φ v * ψ a + ψ v * φ b ≤ φ b * ψ a
  eq : ∀ v ∈ V, φ v * ψ a + ψ v * φ b = φ b * ψ a → φ v = 0 ∨ ψ v = 0

namespace TriangularAt
variable {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {a b : ℝ³}

theorem amin (h : TriangularAt V φ ψ a b) : ∀ v ∈ V, ψ a ≤ ψ v := fun v hv => by
  have h1 := mul_nonneg_of_nonpos_of_nonpos (h.nonpos v hv).1 h.ψa.le
  have h2 := h.le v hv
  by_contra hc
  linarith only [h1, h2, mul_pos_of_neg_of_neg (show ψ v - ψ a < 0 by linarith) h.φb]

theorem bmin (h : TriangularAt V φ ψ a b) : ∀ v ∈ V, φ b ≤ φ v := fun v hv => by
  have h1 := mul_nonneg_of_nonpos_of_nonpos (h.nonpos v hv).2 h.φb.le
  have h2 := h.le v hv
  by_contra hc
  linarith only [h1, h2, mul_pos_of_neg_of_neg (show φ v - φ b < 0 by linarith) h.ψa]

theorem φ_zero (h : TriangularAt V φ ψ a b) : ∀ v ∈ V, ψ v = ψ a → φ v = 0 := fun v hv e => by
  have h2 := h.le v hv
  rw [e] at h2
  refine le_antisymm (h.nonpos v hv).1 ?_
  by_contra hc
  linarith only [h2, mul_pos_of_neg_of_neg (not_le.1 hc) h.ψa]

theorem ψ_zero (h : TriangularAt V φ ψ a b) : ∀ v ∈ V, φ v = φ b → ψ v = 0 := fun v hv e => by
  have h2 := h.le v hv
  rw [e] at h2
  refine le_antisymm (h.nonpos v hv).2 ?_
  by_contra hc
  linarith only [h2, mul_pos_of_neg_of_neg (not_le.1 hc) h.φb]

/-- Other farthest vertices do as well. -/
theorem of_eq (h : TriangularAt V φ ψ a b) {a' b' : ℝ³} (ha : a' ∈ V) (hb : b' ∈ V) (ea : ψ a' = ψ a)
    (eb : φ b' = φ b) : TriangularAt V φ ψ a' b' where
  nonpos := h.nonpos
  φa := h.φ_zero a' ha ea
  ψa := ea ▸ h.ψa
  ψb := h.ψ_zero b' hb eb
  φb := eb ▸ h.φb
  le v hv := by rw [ea, eb]; exact h.le v hv
  eq v hv := by rw [ea, eb]; exact h.eq v hv

end TriangularAt

theorem linear_sub_eq (χ : ℝ³ →ᵃ[ℝ] ℝ) (v o : ℝ³) : χ.linear (v - o) = χ v - χ o := by
  have := χ.linear_apply_vsub v o
  simpa only [vsub_eq_sub] using this

/-- If `a` and `b` are the lowest ones over their corners of the shadow, then no vertex is below `ab`. -/
theorem TriangularAt.coords {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {p a b d : ℝ³} (hd : d ≠ 0)
    (φp : φ p = 0) (ψp : ψ p = 0) (φd : φ.linear d = 0) (ψd : ψ.linear d = 0)
    (hS : TriangularAt V φ ψ a b)
    (alow : ∀ v ∈ V, ψ v = ψ a → ⟪a, d⟫ ≤ ⟪v, d⟫)
    (blow : ∀ v ∈ V, φ v = φ b → ⟪b, d⟫ ≤ ⟪v, d⟫) :
    det3 (a - p) (b - p) d ≠ 0 ∧
    (∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • d ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z)) ∧
    (∀ v ∈ V, ψ v = ψ a → ∃ z : ℝ, v - a = z • d) ∧
    ∀ v ∈ V, φ v = φ b → ∃ z : ℝ, v - b = z • d := by
  have hφ : ∀ v, φ v = φ.linear (v - p) := fun v => by
    rw [linear_sub_eq, φp, sub_zero]
  have hψ : ∀ v, ψ v = ψ.linear (v - p) := fun v => by
    rw [linear_sub_eq, ψp, sub_zero]
  have hψa := hS.ψa
  have hφb := hS.φb
  have hφa := hS.φa
  have hψb := hS.ψb
  have lφ : ∀ x y z : ℝ, φ.linear (x • (a - p) + y • (b - p) + z • d) = y * φ b := by
    intro x y z
    simp only [map_add, map_smul, ← hφ, hφa, φd, smul_eq_mul]; ring
  have lψ : ∀ x y z : ℝ, ψ.linear (x • (a - p) + y • (b - p) + z • d) = x * ψ a := by
    intro x y z
    simp only [map_add, map_smul, ← hψ, hψb, ψd, smul_eq_mul]; ring
  have hD : det3 (a - p) (b - p) d ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e1 := lφ (g 0) (g 1) (g 2)
    have e0 := lψ (g 0) (g 1) (g 2)
    rw [hg, map_zero] at e0 e1
    have g1 : g 1 = 0 := (mul_eq_zero.1 e1.symm).resolve_right hφb.ne
    have g0 : g 0 = 0 := (mul_eq_zero.1 e0.symm).resolve_right hψa.ne
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
    have g2 : g 2 = 0 := (smul_eq_zero.1 hg).resolve_right hd
    intro i; fin_cases i <;> assumption
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have overA : ∀ v ∈ V, ψ v = ψ a → ∃ z : ℝ, v - a = z • d := by
    intro v hv hva
    obtain ⟨x, y, z, h⟩ := exists_coords hD (v - p)
    have eφ : φ v = y * φ b := by rw [hφ, h, lφ]
    have eψ : ψ v = x * ψ a := by rw [hψ, h, lψ]
    have y0 : y = 0 := (mul_eq_zero.1 (eφ.symm.trans (hS.φ_zero v hv hva))).resolve_right
      hφb.ne
    have x1 : x = 1 := by
      have : (x - 1) * ψ a = 0 := by linarith only [hva, eψ]
      linarith [(mul_eq_zero.1 this).resolve_right hψa.ne]
    refine ⟨z, ?_⟩
    rw [x1, y0] at h
    calc v - a = (v - p) - (a - p) := by abel
      _ = _ := by rw [h]; module
  have overB : ∀ v ∈ V, φ v = φ b → ∃ z : ℝ, v - b = z • d := by
    intro v hv hvb
    obtain ⟨x, y, z, h⟩ := exists_coords hD (v - p)
    have eφ : φ v = y * φ b := by rw [hφ, h, lφ]
    have eψ : ψ v = x * ψ a := by rw [hψ, h, lψ]
    have x0 : x = 0 := (mul_eq_zero.1 (eψ.symm.trans (hS.ψ_zero v hv hvb))).resolve_right
      hψa.ne
    have y1 : y = 1 := by
      have : (y - 1) * φ b = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right hφb.ne]
    refine ⟨z, ?_⟩
    rw [x0, y1] at h
    calc v - b = (v - p) - (b - p) := by abel
      _ = _ := by rw [h]; module
  refine ⟨hD, fun v hv => ?_, overA, overB⟩
  obtain ⟨x, y, z, h⟩ := exists_coords hD (v - p)
  have eφ : φ v = y * φ b := by rw [hφ, h, lφ]
  have eψ : ψ v = x * ψ a := by rw [hψ, h, lψ]
  have hx0 : 0 ≤ x := by by_contra hc; nlinarith only [hψa, eψ, hc, (hS.nonpos v hv).2]
  have hy0 : 0 ≤ y := by by_contra hc; nlinarith only [hφb, eφ, hc, (hS.nonpos v hv).1]
  have hpos := mul_pos_of_neg_of_neg hφb hψa
  have hle := hS.le v hv
  have heq := hS.eq v hv
  have hz : ∀ e : ℝ³, v - e = z • d → ⟪e, d⟫ ≤ ⟪v, d⟫ → 0 ≤ z := by
    intro e he hle
    have h1 : ⟪v - e, d⟫ = z * ⟪d, d⟫ := by rw [he, real_inner_smul_left]
    rw [inner_sub_left] at h1
    by_contra hc
    nlinarith only [hdd, hle, h1, hc]
  refine ⟨x, y, z, h, hx0, hy0, ?_, fun hxy => ?_⟩
  · rw [eφ, eψ] at hle
    by_contra hc
    linarith only [hle, mul_pos (show 0 < x + y - 1 by linarith) hpos]
  · rcases heq (by rw [eφ, eψ]; linear_combination (φ b * ψ a) * hxy) with h0 | h0
    · have y0 : y = 0 := (mul_eq_zero.1 (eφ.symm.trans h0)).resolve_right hφb.ne
      have x1 : x = 1 := by linarith
      refine hz a ?_ (alow v hv (by rw [eψ, x1, one_mul]))
      rw [x1, y0] at h
      calc v - a = (v - p) - (a - p) := by abel
        _ = _ := by rw [h]; module
    · have x0 : x = 0 := (mul_eq_zero.1 (eψ.symm.trans h0)).resolve_right hψa.ne
      have y1 : y = 1 := by linarith
      refine hz b ?_ (blow v hv (by rw [eφ, y1, one_mul]))
      rw [x0, y1] at h
      calc v - b = (v - p) - (b - p) := by abel
        _ = _ := by rw [h]; module

/-- **A triangular shadow along the line of two faces with a common vertex.** The planes `φ = 0` and `ψ = 0` meet in a line of direction
`d`, and `p` is a vertex on it. The exception: All common vertices of the two faces and all vertices farthest from one of
them have the same height along `d`. -/
theorem TriangularAt.hasInwardMotion_of_corner {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {p d : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hp : p ∈ V) (hd : d ≠ 0)
    (φp : φ p = 0) (ψp : ψ p = 0) (φd : φ.linear d = 0) (ψd : ψ.linear d = 0)
    {a₀ b₀ : ℝ³} (ha₀ : a₀ ∈ V) (hb₀ : b₀ ∈ V) (hS₀ : TriangularAt V φ ψ a₀ b₀)
    (hex : ¬ ∃ h : ℝ, ∀ v ∈ V, (φ v = 0 ∧ ψ v = 0) ∨ (∀ u ∈ V, φ v ≤ φ u) ∨ (∀ u ∈ V, ψ v ≤ ψ u) → ⟪v, d⟫ = h) :
    HasInwardMotion V := by
  classical
  have hline := cross_ne_zero_of_convexIndependent hci
  -- the farthest vertices, and among them the lowest and the highest
  have far : ∀ (χ : ℝ³ →ᵃ[ℝ] ℝ) (d : ℝ³), ∃ a ∈ V, (∀ v ∈ V, χ a ≤ χ v) ∧
      ∀ v ∈ V, χ v = χ a → ⟪a, d⟫ ≤ ⟪v, d⟫ := by
    intro χ d
    obtain ⟨a₀, h0, hmin⟩ := exists_min_image V χ ⟨p, hp⟩
    obtain ⟨a, h1, h2⟩ := exists_min_image (V.filter fun v => χ v = χ a₀) (fun v => ⟪v, d⟫)
      ⟨a₀, by simp [h0]⟩
    obtain ⟨h1, h3⟩ := mem_filter.1 h1
    exact ⟨a, h1, fun v hv => h3 ▸ hmin v hv, fun v hv h => h2 v (mem_filter.2 ⟨hv, h.trans h3⟩)⟩
  obtain ⟨a, ha, amin, alow⟩ := far ψ d
  obtain ⟨b, hb, bmin, blow⟩ := far φ d
  obtain ⟨a', ha', amin', ahigh⟩ := far ψ (-d)
  obtain ⟨b', hb', bmin', bhigh⟩ := far φ (-d)
  have hS := hS₀.of_eq ha hb (le_antisymm (amin a₀ ha₀) (hS₀.amin a ha)) (le_antisymm (bmin b₀ hb₀) (hS₀.bmin b hb))
  have hS' := hS₀.of_eq ha' hb' (le_antisymm (amin' a₀ ha₀) (hS₀.amin a' ha')) (le_antisymm (bmin' b₀ hb₀) (hS₀.bmin b' hb'))
  have hd' : -d ≠ 0 := neg_ne_zero.2 hd
  have φd' : φ.linear (-d) = 0 := by rw [map_neg, φd, neg_zero]
  have ψd' : ψ.linear (-d) = 0 := by rw [map_neg, ψd, neg_zero]
  by_cases t : ⟪a - b, d⟫ = 0
  swap
  · obtain ⟨hD, hc, -, -⟩ := hS.coords hd φp ψp φd ψd alow blow
    exact hasInwardMotion_of_cornerShadow hp ha hb hD hline hc t
  by_cases t' : ⟪a' - b', -d⟫ = 0
  swap
  · obtain ⟨hD, hc, -, -⟩ := hS'.coords hd' φp ψp φd' ψd' ahigh bhigh
    exact hasInwardMotion_of_cornerShadow hp ha' hb' hD hline hc t'
  rw [inner_sub_left] at t t'
  -- a common vertex `v` higher than `a` and `b`, or lower than `a'` and `b'`
  by_cases hh : ∃ v ∈ V, φ v = 0 ∧ ψ v = 0 ∧ ⟪a, d⟫ < ⟪v, d⟫
  · obtain ⟨v, hv, φv, ψv, hh⟩ := hh
    obtain ⟨hD, hc, -, -⟩ := hS.coords hd φv ψv φd ψd alow blow
    exact LevelCorner.hasInwardMotion ⟨hv, ha, hb, hD, hline, hc, by rw [inner_sub_left]; linarith,
      by rw [inner_sub_left]; linarith⟩
  by_cases hh' : ∃ v ∈ V, φ v = 0 ∧ ψ v = 0 ∧ ⟪v, d⟫ < ⟪a', d⟫
  · obtain ⟨v, hv, φv, ψv, hh'⟩ := hh'
    obtain ⟨hD, hc, -, -⟩ := hS'.coords hd' φv ψv φd' ψd' ahigh bhigh
    exact LevelCorner.hasInwardMotion ⟨hv, ha', hb', hD, hline, hc, by rw [inner_sub_left]; linarith,
      by rw [inner_sub_left, inner_neg_right, inner_neg_right]; linarith⟩
  -- all are level
  push Not at hh hh'
  simp only [inner_neg_right] at t' ahigh bhigh
  have h1 := hh p hp φp ψp
  have h2 := hh' p hp φp ψp
  have h3 := alow a' ha' (le_antisymm (amin' a ha) (amin a' ha'))
  refine absurd ⟨⟪a, d⟫, fun v hv h => ?_⟩ hex
  rcases h with ⟨h, h'⟩ | h | h
  · linarith [hh v hv h h', hh' v hv h h']
  · have e := blow v hv (le_antisymm (h b hb) (bmin v hv))
    have e' := bhigh v hv (le_antisymm (h b' hb') (bmin' v hv))
    linarith
  · have e := alow v hv (le_antisymm (h a ha) (amin v hv))
    have e' := ahigh v hv (le_antisymm (h a' ha') (amin' v hv))
    linarith

/-- **A triangular shadow along the edge of two faces.** -/
theorem TriangularAt.hasInwardMotion {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {p q : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    (φp : φ p = 0) (φq : φ q = 0) (ψp : ψ p = 0) (ψq : ψ q = 0)
    {a₀ b₀ : ℝ³} (ha₀ : a₀ ∈ V) (hb₀ : b₀ ∈ V) (hS₀ : TriangularAt V φ ψ a₀ b₀) :
    HasInwardMotion V := by
  have hd : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hl : ∀ χ : ℝ³ →ᵃ[ℝ] ℝ, χ p = 0 → χ q = 0 → χ.linear (q - p) = 0 := fun χ h1 h2 => by
    rw [linear_sub_eq, h1, h2, sub_zero]
  refine hS₀.hasInwardMotion_of_corner hci hp hd φp ψp (hl φ φp φq) (hl ψ ψp ψq) ha₀ hb₀ ?_
  rintro ⟨h, hh⟩
  have h1 := hh p hp (Or.inl ⟨φp, ψp⟩)
  have h2 := hh q hq (Or.inl ⟨φq, ψq⟩)
  have h3 := real_inner_self_pos.2 hd
  rw [inner_sub_left, h1, h2, sub_self] at h3
  exact lt_irrefl _ h3

/-- If two faces with a common vertex `p` contain all the vertices, then the shadow is a triangle. -/
theorem TriangularAt.of_twoFaces {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {p : ℝ³} (hp : p ∈ V)
    (hV : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (φ v = 0 ∨ ψ v = 0)) (hφ : ∃ v ∈ V, φ v ≠ 0) (hψ : ∃ v ∈ V, ψ v ≠ 0) :
    ∃ a ∈ V, ∃ b ∈ V, TriangularAt V φ ψ a b := by
  obtain ⟨a, ha, amin⟩ := exists_min_image V ψ ⟨p, hp⟩
  obtain ⟨b, hb, bmin⟩ := exists_min_image V φ ⟨p, hp⟩
  obtain ⟨v, hv, h1⟩ := hφ
  obtain ⟨u, hu, h2⟩ := hψ
  have hψa : ψ a < 0 := (amin u hu).trans_lt (lt_of_le_of_ne (hV u hu).2.1 h2)
  have hφb : φ b < 0 := (bmin v hv).trans_lt (lt_of_le_of_ne (hV v hv).1 h1)
  refine ⟨a, ha, b, hb,
    ⟨fun v hv => ⟨(hV v hv).1, (hV v hv).2.1⟩, (hV a ha).2.2.resolve_right hψa.ne, hψa,
      (hV b hb).2.2.resolve_left hφb.ne, hφb, fun v hv => ?_, fun v hv _ => (hV v hv).2.2⟩⟩
  rcases (hV v hv).2.2 with h | h <;> rw [h]
  · linarith only [mul_nonneg (sub_nonneg.2 (amin v hv)) (neg_nonneg.2 hφb.le)]
  · linarith only [mul_nonneg (sub_nonneg.2 (bmin v hv)) (neg_nonneg.2 hψa.le)]

/-- **Two neighboring faces with all the vertices.** -/
theorem hasInwardMotion_of_twoFaces {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {p q : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    (φp : φ p = 0) (φq : φ q = 0) (ψp : ψ p = 0) (ψq : ψ q = 0)
    (hV : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (φ v = 0 ∨ ψ v = 0)) (hφ : ∃ v ∈ V, φ v ≠ 0) (hψ : ∃ v ∈ V, ψ v ≠ 0) :
    HasInwardMotion V := by
  obtain ⟨a, ha, b, hb, hS⟩ := TriangularAt.of_twoFaces hp hV hφ hψ
  exact hS.hasInwardMotion hci hp hq hpq φp φq ψp ψq ha hb

/-! ### The statements of `MinimalityExtra.lean` -/

theorem _root_.MinimalityExtra.triangularEdgeShadowIsLocallyRupert :
    MinimalityExtra.TriangularEdgeShadowIsLocallyRupert := by
  intro V p q a b hp hq ha hb hci hai hV hab
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)).1 hai
  have h3 : LinearIndependent ℝ ![a - p, b - p, q - p] := by
    have := hli.comp (fun i : Fin 3 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin 4 // x ≠ 0}))
      (fun i j hij => by simpa using hij)
    convert this using 1
    ext i : 1; fin_cases i <;> rfl
  have hD := det3_ne_zero_of_linearIndependent h3
  have hline := cross_ne_zero_of_convexIndependent hci
  have hc : ∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • (q - p) ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z) := by
    intro v hv
    obtain ⟨y, hy, t, hvt, ht⟩ := hV v hv
    rw [convexHull_insert (by simp), convexHull_pair] at hy
    simp only [convexJoin_singleton_left, Set.mem_iUnion₂] at hy
    obtain ⟨y', ⟨m, n, hm, hn, hmn, rfl⟩, ⟨r, s, hr, hs, hrs, rfl⟩⟩ := hy
    have hs' : s = 1 - r := by linarith
    have hn' : n = 1 - m := by linarith
    refine ⟨s * m, s * n, t, ?_, by positivity, by positivity, ?_, fun h => ht ?_⟩
    · rw [hvt, hs', hn']; module
    · nlinarith only [hm, hn, hmn, hr, hrs]
    · have : s = 1 := by rw [← mul_add, hmn, mul_one] at h; exact h
      have hr0 : r = 0 := by linarith
      exact ⟨m, n, hm, hn, hmn, by rw [this, hr0]; simp⟩
  by_cases t : ⟪a - b, q - p⟫ = 0
  · exact (LevelShadow.hasInwardMotion ⟨hp, hq, ha, hb, hD, hline, hc,
      by rw [← neg_sub, inner_neg_left, t, neg_zero], hab t⟩).isLocallyRupert
  · exact (hasInwardMotion_of_edgeShadow hp hq ha hb hD hline hc t).isLocallyRupert

theorem _root_.MinimalityExtra.twoFacesWithAllVerticesIsLocallyRupert :
    MinimalityExtra.TwoFacesWithAllVerticesIsLocallyRupert :=
  fun _ _ _ _ _ hci hp hq hpq φp φq ψp ψq hV hφ hψ =>
    (hasInwardMotion_of_twoFaces hci hp hq hpq φp φq ψp ψq hV hφ hψ).isLocallyRupert

end Minimality.EdgeShadow

end
