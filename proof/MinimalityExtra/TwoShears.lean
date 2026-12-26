module

public import MinimalityExtra
public import MinimalityExtra.SidePlanes

@[expose] public section

/-!
# Two shears make a turn

Proofs of `ViewIsFreeIffSomeMotionIsInward`, `TwoPerpendicularShearsMakeAFreeView`, `RightAngleOfShearsMakesAFreeView` and
`ShearsForAnOrderOfDepthsMakeAnAcuteAngle`.

- `Tube V u` is the set of all points over the shadow of `V`. Inward velocities can be added and multiplied by positive numbers (`add`, `smul`), and only
  their part on the screen matters (`congr`).
- `freeAt_of_movesInward`: After a small change of the translation, an inward velocity is strictly between the directions to two points of `V`. Otherwise
  a line through `x` in the direction of the velocity could be turned until all of `V` is on one side.
- `shear_add_shear`: The sum of two perpendicular shears is a turn.
- `opens_zero_of_signs`, `sign_const`: The sign of the shear is constant along an arc, unless no shear is needed.
- `Example`: A tetrahedron with an arc of more than 90 degrees.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoShears

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

local macro "vec" : tactic => `(tactic| (
  ext i
  fin_cases i <;> simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring))

variable {V : Finset ℝ³} {u : ℝ³} {f g : ℝ³ → ℝ³}

/-- The points over the shadow of `V`. -/
def Tube (V : Finset ℝ³) (u : ℝ³) : Set ℝ³ := {y | ∃ r : ℝ, y + r • u ∈ convexHull ℝ (V : Set ℝ³)}

theorem convex_tube : Convex ℝ (Tube V u) := by
  rintro x ⟨r, hr⟩ y ⟨r', hr'⟩ p q hp hq hpq
  refine ⟨p * r + q * r', ?_⟩
  have := convex_convexHull ℝ (V : Set ℝ³) hr hr' hp hq hpq
  convert this using 1
  module

theorem add_mem_interior {y : ℝ³} (hy : y ∈ interior (Tube V u)) (r : ℝ) : y + r • u ∈ interior (Tube V u) := by
  have ho : IsOpen {z : ℝ³ | z - r • u ∈ interior (Tube V u)} := isOpen_interior.preimage (by fun_prop)
  refine interior_maximal (fun z hz => ?_) ho (show y + r • u - r • u ∈ _ by simpa using hy)
  obtain ⟨q, hq⟩ := interior_subset hz
  exact ⟨q - r, by convert hq using 1; module⟩

/-! ### Adding velocities -/

theorem smul (h : MovesInward V u f) {c : ℝ} (hc : 0 < c) : MovesInward V u fun x => c • f x := by
  intro x hx
  obtain ⟨ε, h0, h1⟩ := h x hx
  refine ⟨ε / c, by positivity, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ _ hc.ne']

theorem add (hf : MovesInward V u f) (hg : MovesInward V u g) : MovesInward V u fun x => f x + g x := by
  intro x hx
  obtain ⟨a, a0, ha⟩ := hf x hx
  obtain ⟨b, b0, hb⟩ := hg x hx
  refine ⟨a * b / (a + b), by positivity, ?_⟩
  have := (convex_tube (V := V) (u := u)).interior ha hb (a := b / (a + b)) (b := a / (a + b)) (by positivity) (by positivity)
    (by field_simp; ring)
  have e : x + (a * b / (a + b)) • (f x + g x) = (b / (a + b)) • (x + a • f x) + (a / (a + b)) • (x + b • g x) := by
    have h1 : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
    have h2 : (b / (a + b)) • (x + a • f x) + (a / (a + b)) • (x + b • g x) =
        (b / (a + b) + a / (a + b)) • x + (a * b / (a + b)) • (f x + g x) := by module
    rw [h2, h1, one_smul]
  rw [e]; exact this

theorem congr (hf : MovesInward V u f) (h : ∀ x, ∃ r : ℝ, g x = f x + r • u) : MovesInward V u g := by
  intro x hx
  obtain ⟨a, a0, ha⟩ := hf x hx
  obtain ⟨r, hr⟩ := h x
  refine ⟨a, a0, ?_⟩
  have := add_mem_interior ha (a * r)
  have e : x + a • g x = x + a • f x + (a * r) • u := by rw [hr]; module
  rw [e]; exact this

/-- An inward velocity points against each outer normal of the shadow. -/
theorem inner_neg (hf : MovesInward V u f) {x m : ℝ³} (hx : x ∈ V) (hm : ⟪m, u⟫ = 0) (h0 : m ≠ 0)
    (hmax : ∀ y ∈ V, ⟪m, y - x⟫ ≤ 0) : ⟪m, f x⟫ < 0 := by
  obtain ⟨a, a0, ha⟩ := hf x hx
  have hle : ∀ y ∈ Tube V u, ⟪m, y⟫ ≤ ⟪m, x⟫ := by
    rintro y ⟨r, hr⟩
    have hs : (V : Set ℝ³) ⊆ {z | ⟪m, z⟫ ≤ ⟪m, x⟫} := fun z hz => by
      have := hmax z hz
      rw [inner_sub_right] at this
      exact sub_nonpos.1 this
    have := convexHull_min hs (convex_halfSpace_le (innerₛₗ ℝ m).isLinear _) hr
    simpa [inner_add_right, real_inner_smul_right, hm] using this
  have hc : Tendsto (fun δ : ℝ => x + a • f x + δ • m) (𝓝[>] 0) (𝓝 (x + a • f x)) := by
    have : Continuous fun δ : ℝ => x + a • f x + δ • m := by fun_prop
    have := this.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 ha)).and self_mem_nhdsWithin).exists
  have h2 : 0 < δ := h2
  have := hle _ h1
  simp only [inner_add_right, real_inner_smul_right] at this
  have := mul_pos h2 (real_inner_self_pos.2 h0)
  by_contra hn
  have := mul_nonneg a0.le (not_lt.1 hn)
  linarith

/-! ### Triangles -/

/-- A point strictly inside a triangle on the screen is over the interior of the shadow. -/
theorem mem_interior_of_triangle {a b c x : ℝ³} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (h1 : 0 < det3 (b - a) (x - a) u)
    (h2 : 0 < det3 (c - b) (x - b) u) (h3 : 0 < det3 (a - c) (x - c) u) : x ∈ interior (Tube V u) := by
  have ho : IsOpen {x : ℝ³ | 0 < det3 (b - a) (x - a) u ∧ 0 < det3 (c - b) (x - b) u ∧ 0 < det3 (a - c) (x - c) u} := by
    simp only [Set.ofPred_and]
    refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> (try unfold det3) <;> fun_prop
  refine interior_maximal ?_ ho ⟨h1, h2, h3⟩
  rintro y ⟨k1, k2, k3⟩
  set D := det3 (b - a) (c - a) u with hD
  have e : det3 (c - b) (y - b) u + det3 (a - c) (y - c) u + det3 (b - a) (y - a) u = D := by rw [hD]; coords
  have D0 : 0 < D := by linarith
  refine ⟨-(det3 (b - a) (c - a) (y - a) / D), ?_⟩
  have key : D • y = det3 (c - b) (y - b) u • a + det3 (a - c) (y - c) u • b + det3 (b - a) (y - a) u • c +
      det3 (b - a) (c - a) (y - a) • u := by rw [hD]; vec
  have hy : y + -(det3 (b - a) (c - a) (y - a) / D) • u = (det3 (c - b) (y - b) u / D) • a + (det3 (a - c) (y - c) u / D) • b +
      (det3 (b - a) (y - a) u / D) • c := by
    have : y = D⁻¹ • (D • y) := by rw [smul_smul, inv_mul_cancel₀ D0.ne', one_smul]
    rw [key] at this
    nth_rw 1 [this]
    simp only [div_eq_inv_mul]
    module
  rw [hy]
  refine (convex_convexHull ℝ (V : Set ℝ³)).sum_mem (t := Finset.univ) (w := ![det3 (c - b) (y - b) u / D, det3 (a - c) (y - c) u / D,
    det3 (b - a) (y - a) u / D]) (z := ![a, b, c]) ?_ ?_ ?_ |> fun h => by simpa [Fin.sum_univ_three] using h
  · intro i _; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_three, ← add_div, e, D0.ne']
  · intro i _; fin_cases i
    exacts [subset_convexHull ℝ _ ha, subset_convexHull ℝ _ hb, subset_convexHull ℝ _ hc]

theorem eventually_pos {A B : ℝ} (h : 0 < A) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < A + ε * B := by
  have hc : Continuous fun ε : ℝ => A + ε * B := by fun_prop
  exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds

theorem movesInward_of_freeAt {ω τ : ℝ³} (h : ∀ y ∈ V, TiltCert V u ω τ y) : MovesInward V u fun x => cross ω x + τ := by
  intro x hx
  set d := cross ω x + τ with hd
  rcases h x hx with ⟨p, hp, q, hq, h1, h2, h3⟩ | ⟨a, ha, b, hb, c, hc, -, h1, h2, h3⟩
  · obtain ⟨ε, k1, k0⟩ := ((eventually_pos (B := det3 (p - q) d u) h1).and self_mem_nhdsWithin).exists
    have k0 : 0 < ε := k0
    refine ⟨ε, k0, mem_interior_of_triangle hx hq hp ?_ ?_ ?_⟩
    · have : det3 (q - x) (x + ε • d - x) u = ε * det3 (q - x) d u := by coords
      rw [this]; exact mul_pos k0 h2
    · have : det3 (p - q) (x + ε • d - q) u = det3 (q - x) (p - x) u + ε * det3 (p - q) d u := by coords
      rwa [this]
    · have : det3 (x - p) (x + ε • d - p) u = ε * det3 (x - p) d u := by coords
      rw [this]; exact mul_pos k0 h3
  · obtain ⟨ε, ⟨k1, k2, k3⟩, k0⟩ := (((eventually_pos (B := det3 (b - a) d u) h1).and
      ((eventually_pos (B := det3 (c - b) d u) h2).and (eventually_pos (B := det3 (a - c) d u) h3))).and self_mem_nhdsWithin).exists
    refine ⟨ε, k0, mem_interior_of_triangle ha hb hc ?_ ?_ ?_⟩
    · have : det3 (b - a) (x + ε • d - a) u = det3 (b - a) (x - a) u + ε * det3 (b - a) d u := by coords
      rwa [this]
    · have : det3 (c - b) (x + ε • d - b) u = det3 (c - b) (x - b) u + ε * det3 (c - b) d u := by coords
      rwa [this]
    · have : det3 (a - c) (x + ε • d - c) u = det3 (a - c) (x - c) u + ε * det3 (a - c) d u := by coords
      rwa [this]

/-! ### An inward motion gives a free view -/

theorem exists_cross_ne (hu : u ≠ 0) : ∃ a : ℝ³, cross u a ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hu
  have a1 := congrArg (fun v : ℝ³ => v 1) (hc !₂[1, 0, 0])
  have a2 := congrArg (fun v : ℝ³ => v 2) (hc !₂[1, 0, 0])
  have b2 := congrArg (fun v : ℝ³ => v 2) (hc !₂[0, 1, 0])
  simp [cross] at a1 a2 b2
  ext i
  fin_cases i <;> simp [a1, a2, b2]

/-- A number between the slopes on the two sides. -/
theorem exists_slope {ι : Type*} (s : Finset ι) (D E : ι → ℝ) (h0 : ∀ i ∈ s, D i = 0 → E i = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 < D i → D j < 0 → D i * E j ≤ D j * E i) : ∃ l : ℝ, ∀ i ∈ s, E i - l * D i ≤ 0 := by
  classical
  by_cases hA : (s.filter fun i => 0 < D i).Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_max_image _ (fun i => E i / D i) hA
    obtain ⟨hi, pi⟩ := mem_filter.1 hi
    refine ⟨E i / D i, fun j hj => ?_⟩
    rcases lt_trichotomy (D j) 0 with n | z | p
    · have := h i hi j hj pi n
      have e : E j - E i / D i * D j = (D i * E j - D j * E i) / D i := by field_simp
      rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) pi.le
    · rw [z, h0 j hj z]; simp
    · have := (div_le_iff₀ p).1 (hm j (mem_filter.2 ⟨hj, p⟩))
      linarith
  · have hA : ∀ i ∈ s, D i ≤ 0 := fun i hi => not_lt.1 fun p => hA ⟨i, mem_filter.2 ⟨hi, p⟩⟩
    by_cases hB : (s.filter fun i => D i < 0).Nonempty
    · obtain ⟨i, hi, hm⟩ := exists_min_image _ (fun i => E i / D i) hB
      refine ⟨E i / D i, fun j hj => ?_⟩
      rcases (hA j hj).lt_or_eq with n | z
      · have := (le_div_iff_of_neg n).1 (hm j (mem_filter.2 ⟨hj, n⟩))
        linarith
      · rw [z, h0 j hj z]; simp
    · refine ⟨0, fun j hj => ?_⟩
      have z : D j = 0 := (hA j hj).eq_or_lt.resolve_right fun n => hB ⟨j, mem_filter.2 ⟨hj, n⟩⟩
      rw [z, h0 j hj z]; simp

/-- If `x` does not move exactly toward or away from another point, then its inward velocity is strictly between two points. -/
theorem exists_corner (hu : u ≠ 0) (hf : MovesInward V u f) {x : ℝ³} (hx : x ∈ V)
    (hg : ∀ y ∈ V, det3 (y - x) (f x) u = 0 → cross u (y - x) = 0) :
    ∃ y₀ ∈ V, ∃ y₁ ∈ V, 0 < det3 (y₁ - x) (y₀ - x) u ∧ 0 < det3 (y₁ - x) (f x) u ∧ 0 < det3 (x - y₀) (f x) u := by
  set d := f x with hd
  by_contra hn
  push Not at hn
  by_cases hz : cross u d = 0
  · obtain ⟨a, ha⟩ := exists_cross_ne hu
    have z : ∀ y ∈ V, ⟪cross u a, y - x⟫ = 0 := fun y hy => by
      have e : ⟪cross u a, y - x⟫ = -⟪a, cross u (y - x)⟫ := by coords
      rw [e, hg y hy ?_, inner_zero_right, neg_zero]
      have : det3 (y - x) d u = ⟪y - x, -cross u d⟫ := by coords
      rw [this, hz]; simp
    have e0 : ⟪cross u a, u⟫ = 0 := by coords
    have k1 := inner_neg hf hx e0 ha fun y hy => (z y hy).le
    have k2 := inner_neg hf hx (m := -cross u a) (by rw [inner_neg_left, e0, neg_zero]) (neg_ne_zero.2 ha)
      fun y hy => by rw [inner_neg_left, z y hy, neg_zero]
    rw [inner_neg_left] at k2
    linarith
  · obtain ⟨l, hl⟩ := exists_slope V (fun y => det3 (y - x) d u) (fun y => ⟪cross u d, cross u (y - x)⟫)
      (fun y hy h => by simp only [hg y hy h, inner_zero_right]) fun y₁ h₁ y₀ h₀ p n => by
        have key : det3 (y₁ - x) (y₀ - x) u * ⟪cross u d, cross u d⟫ =
            det3 (y₁ - x) d u * ⟪cross u d, cross u (y₀ - x)⟫ - det3 (y₀ - x) d u * ⟪cross u d, cross u (y₁ - x)⟫ := by coords
        have e : det3 (x - y₀) d u = -det3 (y₀ - x) d u := by coords
        by_contra hlt
        have p1 := sub_pos.2 (not_le.1 hlt)
        rw [← key] at p1
        have := hn y₀ h₀ y₁ h₁ (pos_of_mul_pos_left p1 real_inner_self_nonneg) p
        linarith
    have e : ∀ z : ℝ³, ⟪cross (cross u d) u - l • cross d u, z⟫ = ⟪cross u d, cross u z⟫ - l * det3 z d u := fun z => by coords
    have pd := real_inner_self_pos.2 hz
    have ed : ⟪cross (cross u d) u - l • cross d u, d⟫ = ⟪cross u d, cross u d⟫ := by
      rw [e]; have : det3 d d u = 0 := by coords
      rw [this]; ring
    have := inner_neg hf hx (m := cross (cross u d) u - l • cross d u) (by coords)
      (fun h => by rw [h, inner_zero_left] at ed; linarith) fun y hy => by rw [e]; exact hl y hy
    rw [← hd, ed] at this
    linarith

theorem eventually_ne_aux {A : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (h : A = 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), A + ε * g ε ≠ 0 := by
  by_cases hA : A = 0
  · filter_upwards [h hA, self_mem_nhdsWithin] with ε h1 h2
    rw [hA, zero_add]
    exact mul_ne_zero (ne_of_gt h2) h1
  · have hc : Continuous fun ε : ℝ => A + ε * g ε := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using hA)).filter_mono nhdsWithin_le_nhds

/-- The curve of small translations. -/
noncomputable def shift (ε : ℝ) : ℝ³ := !₂[ε, ε ^ 2, ε ^ 3]

theorem continuous_shift : Continuous shift := by unfold shift; fun_prop

/-- On this curve almost all translations are generic. -/
theorem eventually_generic (w d : ℝ³) (u : ℝ³) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 w (d + shift ε) u = 0 → cross u w = 0 := by
  by_cases h : cross u w = 0
  · exact Eventually.of_forall fun _ _ => h
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), det3 w d u + ε * (cross u w 0 + ε * (cross u w 1 + ε * cross u w 2)) ≠ 0 := by
    refine eventually_ne_aux (by fun_prop) fun _ => eventually_ne_aux (by fun_prop) fun h0 => ?_
    refine eventually_ne_aux (g := fun _ => cross u w 2) (by fun_prop) fun h1 => Eventually.of_forall fun _ h2 => h ?_
    ext i; fin_cases i
    exacts [h0, h1, h2]
  filter_upwards [key] with ε hε h0
  refine absurd ?_ hε
  rw [← h0]
  simp [det3, cross, shift]; ring

/-- A small translation keeps the motion inward. -/
theorem eventually_movesInward (hf : MovesInward V u f) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MovesInward V u fun x => f x + shift ε := by
  refine (eventually_all_finset V).2 fun x hx => ?_
  obtain ⟨a, a0, ha⟩ := hf x hx
  have hc : Continuous fun ε : ℝ => x + a • (f x + shift ε) := by have := continuous_shift; fun_prop
  have h0 : shift 0 = 0 := by ext i; fin_cases i <;> simp [shift]
  have := (hc.tendsto 0).eventually (isOpen_interior.mem_nhds (by simpa [h0] using ha))
  filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
  exact ⟨a, a0, hε⟩

theorem freeAt_of_movesInward (hu : u ≠ 0) {ω τ : ℝ³} (h : MovesInward V u fun x => cross ω x + τ) : FreeAt V u := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V, ∀ y ∈ V, det3 (y - x) (cross ω x + τ + shift ε) u = 0 → cross u (y - x) = 0 :=
    (eventually_all_finset V).2 fun x _ => (eventually_all_finset V).2 fun y _ => eventually_generic _ _ _
  obtain ⟨ε, h1, h2⟩ := ((eventually_movesInward h).and hg).exists
  refine ⟨ω, τ + shift ε, fun x hx => Or.inl ?_⟩
  simpa only [add_assoc] using exists_corner hu h1 hx (h2 x hx)

theorem _root_.MinimalityExtra.viewIsFreeIffSomeMotionIsInward : ViewIsFreeIffSomeMotionIsInward := fun _ _ hu =>
  ⟨fun ⟨ω, τ, h⟩ => ⟨ω, τ, movesInward_of_freeAt h⟩, fun ⟨_, _, h⟩ => freeAt_of_movesInward hu h⟩

/-! ### The sum of two shears -/

/-- Only the part of the direction on the screen matters. -/
theorem opens_add {h : ℝ³ → ℝ} {b : ℝ³} {s : ℝ} (H : OpensWithShear V u h b s) (r : ℝ) : OpensWithShear V u h (b + r • u) s := by
  obtain ⟨v, t, H⟩ := H
  refine ⟨v, t, congr H fun x => ⟨s * ⟪cross u b, x⟫ * r, ?_⟩⟩
  have : cross u (b + r • u) = cross u b := by vec
  rw [this]; module

/-- A tilt by depth and a translation are a rigid motion on the screen. -/
theorem freeAt_of_tilt (hu : u ≠ 0) {v t : ℝ³} (H : MovesInward V u fun x => ⟪u, x⟫ • v + t) : FreeAt V u := by
  refine freeAt_of_movesInward hu (ω := cross u v) (τ := t) (congr H fun x => ⟨-⟪v, x⟫, ?_⟩)
  vec

theorem freeAt_of_no_shear (hu : u ≠ 0) {b : ℝ³} {s : ℝ} (H : OpensWithShear V u (fun x => ⟪u, x⟫) b s) (h0 : s = 0 ∨ b = 0) :
    FreeAt V u := by
  obtain ⟨v, t, H⟩ := H
  refine freeAt_of_tilt hu (v := v) (t := t) (congr H fun x => ⟨0, ?_⟩)
  rcases h0 with rfl | rfl <;> simp

theorem eq_zero_of_inner {b c y : ℝ³} (hD : det3 b c u ≠ 0) (h1 : ⟪y, b⟫ = 0) (h2 : ⟪y, c⟫ = 0) (h3 : ⟪y, u⟫ = 0) : y = 0 := by
  have key : det3 b c u • y = ⟪y, b⟫ • cross c u + ⟪y, c⟫ • cross u b + ⟪y, u⟫ • cross b c := by vec
  rw [h1, h2, h3] at key
  simpa [hD] using key

/-- **Two perpendicular shears add up to a turn.** -/
theorem shear_add_shear {b c : ℝ³} (hu : u ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hb : ⟪b, u⟫ = 0) (hc : ⟪c, u⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (x : ℝ³) : (⟪c, c⟫ * ⟪cross u b, x⟫) • b + (⟪b, b⟫ * ⟪cross u c, x⟫) • c + (⟪b, b⟫ * ⟪c, c⟫) • cross u x = 0 := by
  have hD : det3 b c u ≠ 0 := by
    have e : det3 b c u ^ 2 = ⟪b, b⟫ * (⟪c, c⟫ * ⟪u, u⟫ - ⟪c, u⟫ ^ 2) - ⟪b, c⟫ * (⟪b, c⟫ * ⟪u, u⟫ - ⟪c, u⟫ * ⟪b, u⟫) +
        ⟪b, u⟫ * (⟪b, c⟫ * ⟪c, u⟫ - ⟪c, c⟫ * ⟪b, u⟫) := by coords
    rw [hb, hc, hbc] at e
    have := mul_pos (real_inner_self_pos.2 hb0) (mul_pos (real_inner_self_pos.2 hc0) (real_inner_self_pos.2 hu))
    intro h
    rw [h] at e
    linarith
  have e1 : ⟪cross u x, b⟫ = -⟪cross u b, x⟫ := by coords
  have e2 : ⟪cross u x, c⟫ = -⟪cross u c, x⟫ := by coords
  have e3 : ⟪cross u x, u⟫ = 0 := by coords
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  refine eq_zero_of_inner hD ?_ ?_ ?_ <;>
    simp only [inner_add_left, real_inner_smul_left, e1, e2, e3, hb, hc, hbc, hcb] <;> ring

theorem freeAt_of_two_shears {b c : ℝ³} {s s' : ℝ} (hu : u ≠ 0) (hb : ⟪b, u⟫ = 0) (hc : ⟪c, u⟫ = 0) (hbc : ⟪b, c⟫ = 0) (hs : 0 ≤ s * s')
    (H : OpensWithShear V u (fun x => ⟪u, x⟫) b s) (H' : OpensWithShear V u (fun x => ⟪u, x⟫) c s') : FreeAt V u := by
  by_cases h1 : s = 0 ∨ b = 0
  · exact freeAt_of_no_shear hu H h1
  by_cases h2 : s' = 0 ∨ c = 0
  · exact freeAt_of_no_shear hu H' h2
  push Not at h1 h2
  obtain ⟨s0, b0⟩ := h1
  obtain ⟨s0', c0⟩ := h2
  obtain ⟨v, t, H⟩ := H
  obtain ⟨v', t', H'⟩ := H'
  have hq : 0 < s / s' := by
    have : s / s' = s * s' / s' ^ 2 := by field_simp
    rw [this]; exact div_pos (lt_of_le_of_ne hs (mul_ne_zero s0 s0').symm) (by positivity)
  have pc := real_inner_self_pos.2 c0
  have pb := real_inner_self_pos.2 b0
  have key := add (smul H pc) (smul H' (mul_pos pb hq))
  set q := s / s' with hqd
  have hs' : q * s' = s := by rw [hqd]; field_simp
  refine freeAt_of_movesInward hu (ω := cross u (⟪c, c⟫ • v + (⟪b, b⟫ * q) • v') - (s * (⟪b, b⟫ * ⟪c, c⟫)) • u)
    (τ := ⟪c, c⟫ • t + (⟪b, b⟫ * q) • t') (congr key fun x => ⟨-⟪⟪c, c⟫ • v + (⟪b, b⟫ * q) • v', x⟫, ?_⟩)
  have e1 : ∀ (w : ℝ³) (k : ℝ), cross (cross u w - k • u) x = ⟪u, x⟫ • w - ⟪w, x⟫ • u - k • cross u x := fun w k => by vec
  have e2 := congrArg (fun z => s • z) (shear_add_shear hu b0 c0 hb hc hbc x)
  simp only [smul_zero] at e2
  rw [e1, ← sub_eq_zero, ← neg_eq_zero, ← e2, ← hs']
  module

theorem _root_.MinimalityExtra.twoPerpendicularShearsMakeAFreeView : TwoPerpendicularShearsMakeAFreeView := by
  intro V u b c s s' hu hb hbc hs H H'
  have hf : FreeAt V u := by
    refine freeAt_of_two_shears hu hb (c := c + (-(⟪c, u⟫ / ⟪u, u⟫)) • u) ?_ ?_ hs H (opens_add H' _)
    · have := (real_inner_self_pos.2 hu).ne'
      rw [inner_add_left, real_inner_smul_left]; field_simp; ring
    · rw [inner_add_right, real_inner_smul_right, hbc, hb]; ring
  exact ⟨hf, SidePlanes.isLocallyRupert_of_freeAt hu hf⟩

/-! ### Arcs -/

/-- Shears of both signs along one direction add up to no shear. -/
theorem opens_zero_of_signs {h : ℝ³ → ℝ} {b : ℝ³} {s s' : ℝ} (hs : 0 < s) (hs' : s' < 0) (H : OpensWithShear V u h b s)
    (H' : OpensWithShear V u h b s') : OpensWithShear V u h b 0 := by
  obtain ⟨v, t, H⟩ := H
  obtain ⟨v', t', H'⟩ := H'
  refine ⟨(-s') • v + s • v', (-s') • t + s • t', congr (add (smul H (neg_pos.2 hs')) (smul H' hs)) fun x => ⟨0, ?_⟩⟩
  module

/-- If the solid opens with a shear along `b l`, then it opens with the same shear along all directions close to it. -/
theorem isOpen_opens (h : ℝ³ → ℝ) {b : ℝ → ℝ³} (hb : Continuous b) (P : ℝ → Prop) :
    IsOpen {l | ∃ s, P s ∧ OpensWithShear V u h (b l) s} := by
  rw [isOpen_iff_mem_nhds]
  rintro l ⟨s, hs, v, t, H⟩
  have : ∀ᶠ m in 𝓝 l, MovesInward V u fun x => h x • v + t + (s * ⟪cross u (b m), x⟫) • b m := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    obtain ⟨a, a0, ha⟩ := H x hx
    have hc : Continuous fun m => x + a • (h x • v + t + (s * ⟪cross u (b m), x⟫) • b m) := by
      have : Continuous fun m => ⟪cross u (b m), x⟫ := by
        simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        fun_prop
      fun_prop
    filter_upwards [(hc.tendsto l).eventually (isOpen_interior.mem_nhds ha)] with m hm
    exact ⟨a, a0, hm⟩
  filter_upwards [this] with m hm
  exact ⟨s, hs, v, t, hm⟩

/-- Along an arc on which the solid opens, but always needs a shear, the shears at two directions have the same sign. -/
theorem sign_const {h : ℝ³ → ℝ} {b : ℝ → ℝ³} (hb : Continuous b) {I : Set ℝ} (hI : IsPreconnected I)
    (H : ∀ l ∈ I, ∃ s, OpensWithShear V u h (b l) s) (H0 : ∀ l ∈ I, ¬ OpensWithShear V u h (b l) 0) {l m : ℝ} (hl : l ∈ I) (hm : m ∈ I) :
    ∃ s s', 0 ≤ s * s' ∧ OpensWithShear V u h (b l) s ∧ OpensWithShear V u h (b m) s' := by
  obtain ⟨s, hs⟩ := H l hl
  obtain ⟨s', hs'⟩ := H m hm
  by_cases hn : 0 ≤ s * s'
  · exact ⟨s, s', hn, hs, hs'⟩
  exfalso
  have both : ∀ k ∈ I, ∀ r r', 0 < r → r' < 0 → OpensWithShear V u h (b k) r → OpensWithShear V u h (b k) r' → False :=
    fun k hk r r' h1 h2 h3 h4 => H0 k hk (opens_zero_of_signs h1 h2 h3 h4)
  have hI' := hI _ _ (isOpen_opens (V := V) (u := u) h hb fun s => 0 < s) (isOpen_opens (V := V) (u := u) h hb fun s => s < 0) fun k hk => by
    obtain ⟨r, hr⟩ := H k hk
    rcases lt_trichotomy r 0 with n | rfl | p
    · exact Or.inr ⟨r, n, hr⟩
    · exact absurd hr (H0 k hk)
    · exact Or.inl ⟨r, p, hr⟩
  have done : (I ∩ {l | ∃ s, 0 < s ∧ OpensWithShear V u h (b l) s}).Nonempty →
      (I ∩ {l | ∃ s, s < 0 ∧ OpensWithShear V u h (b l) s}).Nonempty → False := fun h1 h2 => by
    obtain ⟨k, hk, ⟨r, h1, h2⟩, ⟨r', h3, h4⟩⟩ := hI' h1 h2
    exact both k hk r r' h1 h3 h2 h4
  rcases mul_neg_iff.1 (not_le.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact done ⟨l, hl, s, h1, hs⟩ ⟨m, hm, s', h2, hs'⟩
  · exact done ⟨m, hm, s', h2, hs'⟩ ⟨l, hl, s, h1, hs⟩

theorem _root_.MinimalityExtra.rightAngleOfShearsMakesAFreeView : RightAngleOfShearsMakesAFreeView := by
  intro V u b₁ b₂ hu h1 h12 H
  have fin : FreeAt V u → FreeAt V u ∧ IsLocallyRupert V := fun hf => ⟨hf, SidePlanes.isLocallyRupert_of_freeAt hu hf⟩
  have mem : ∀ l ∈ Set.Icc (0 : ℝ) 1, (1 - l) • b₁ + l • b₂ ∈ segment ℝ b₁ b₂ := fun l hl =>
    ⟨1 - l, l, sub_nonneg.2 hl.2, hl.1, by ring, rfl⟩
  by_cases h0 : ∃ b ∈ segment ℝ b₁ b₂, OpensWithShear V u (fun x => ⟪u, x⟫) b 0
  · obtain ⟨b, -, hb⟩ := h0
    exact fin (freeAt_of_no_shear hu hb (Or.inl rfl))
  push Not at h0
  by_cases hz : b₁ = 0
  · obtain ⟨s, hs⟩ := H b₁ (left_mem_segment ℝ _ _)
    exact fin (freeAt_of_no_shear hu hs (Or.inr hz))
  -- the direction of the arc that is perpendicular to `b₁`
  have p1 := real_inner_self_pos.2 hz
  have pD : 0 < ⟪b₁, b₁⟫ - ⟪b₁, b₂⟫ := by linarith
  have hl : ⟪b₁, b₁⟫ / (⟪b₁, b₁⟫ - ⟪b₁, b₂⟫) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one pD]; linarith⟩
  obtain ⟨s, s', hs, k1, k2⟩ := sign_const (V := V) (u := u) (h := fun x => ⟪u, x⟫) (b := fun l => (1 - l) • b₁ + l • b₂) (by fun_prop)
    isPreconnected_Icc (fun l hl => H _ (mem l hl)) (fun l hl => h0 _ (mem l hl)) (Set.left_mem_Icc.2 zero_le_one) hl
  simp only [sub_zero, one_smul, zero_smul, add_zero] at k1
  refine twoPerpendicularShearsMakeAFreeView V u _ _ s s' hu h1 ?_ hs k1 k2
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  field_simp
  ring

/-! ### Linear images -/

/-- A linear map multiplies all determinants by the same number. -/
theorem exists_det (A : ℝ³ ≃ₗ[ℝ] ℝ³) : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ a b c : ℝ³, ⟪cross (A a) (A b), A c⟫ = κ * ⟪cross a b, c⟫ := by
  have hA : ∀ x : ℝ³, A x = x 0 • A !₂[1, 0, 0] + x 1 • A !₂[0, 1, 0] + x 2 • A !₂[0, 0, 1] := fun x => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i; fin_cases i <;> simp
  have key : ∀ a b c : ℝ³, ⟪cross (A a) (A b), A c⟫ = ⟪cross (A !₂[1, 0, 0]) (A !₂[0, 1, 0]), A !₂[0, 0, 1]⟫ * ⟪cross a b, c⟫ := by
    intro a b c
    rw [hA a, hA b, hA c]
    generalize A !₂[1, 0, 0] = p
    generalize A !₂[0, 1, 0] = q
    generalize A !₂[0, 0, 1] = r
    coords
  refine ⟨_, fun h0 => ?_, key⟩
  have := key (A.symm !₂[1, 0, 0]) (A.symm !₂[0, 1, 0]) (A.symm !₂[0, 0, 1])
  rw [h0, zero_mul] at this
  simp [cross] at this

theorem map_mem_interior (A : ℝ³ ≃ₗ[ℝ] ℝ³) {y : ℝ³} (hy : y ∈ interior (Tube V u)) : A y ∈ interior (Tube (V.image A) (A u)) := by
  have hc : Continuous A.symm := A.symm.toLinearMap.continuous_of_finiteDimensional
  refine interior_maximal ?_ (isOpen_interior.preimage hc) (show A.symm (A y) ∈ interior (Tube V u) by simpa using hy)
  intro z hz
  obtain ⟨r, hr⟩ := interior_subset hz
  refine ⟨r, ?_⟩
  have h1 : A (A.symm z + r • u) ∈ A '' convexHull ℝ (V : Set ℝ³) := ⟨_, hr, rfl⟩
  have h2 : A '' convexHull ℝ (V : Set ℝ³) = convexHull ℝ (A '' (V : Set ℝ³)) := A.toLinearMap.image_convexHull _
  rw [h2] at h1
  simpa using h1

/-- Linear maps preserve shears. The new depths are arbitrary numbers `h'` that agree with the old ones. -/
theorem opens_map (A : ℝ³ ≃ₗ[ℝ] ℝ³) {h' : ℝ³ → ℝ} {b : ℝ³} {s : ℝ} (H : OpensWithShear V u (fun x => h' (A x)) b s) :
    ∃ s', OpensWithShear (V.image A) (A u) h' (A b) s' := by
  obtain ⟨κ, hκ, hd⟩ := exists_det A
  obtain ⟨v, t, H⟩ := H
  refine ⟨s / κ, A v, A t, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  obtain ⟨a, a0, ha⟩ := H x hx
  refine ⟨a, a0, ?_⟩
  have := map_mem_interior A ha
  have e : s / κ * ⟪cross (A u) (A b), A x⟫ = s * ⟪cross u b, x⟫ := by rw [hd]; field_simp
  dsimp only
  rw [e]
  simp only [map_add, map_smul] at this
  exact this

theorem _root_.MinimalityExtra.shearsForAnOrderOfDepthsMakeAnAcuteAngle : ShearsForAnOrderOfDepthsMakeAnAcuteAngle := by
  intro V d b₁ b₂ R hd H A hA hn
  have hu : A d ≠ 0 := by simpa using hd
  have pu := real_inner_self_pos.2 hu
  by_contra hneg
  apply hn
  -- replace `A b₁` by its part on the screen
  set r := -(⟪A b₁, A d⟫ / ⟪A d, A d⟫) with hr
  set r' := -(⟪A b₂, A d⟫ / ⟪A d, A d⟫) with hr'
  refine (rightAngleOfShearsMakesAFreeView (V.image A) (A d) (A b₁ + r • A d) (A b₂ + r' • A d) hu ?_ ?_ ?_).2
  · rw [inner_add_left, real_inner_smul_left, hr]; field_simp; ring
  · have e : ⟪A b₁ + r • A d, A b₂ + r' • A d⟫ = (⟪A b₁, A b₂⟫ * ⟪A d, A d⟫ - ⟪A b₁, A d⟫ * ⟪A b₂, A d⟫) / ⟪A d, A d⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (A b₂) (A d), hr, hr']
      field_simp; ring
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) pu.le
  · rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
    obtain ⟨s, hs⟩ := H (fun x => ⟪A d, A x⟫) hA (p • b₁ + q • b₂) ⟨p, q, hp, hq, hpq, rfl⟩
    obtain ⟨s', hs'⟩ := opens_map A (h' := fun y => ⟪A d, y⟫) hs
    refine ⟨s', ?_⟩
    have := opens_add hs' (p * r + q * r')
    convert this using 1
    simp only [map_add, map_smul]
    module

/-! ### An example -/

namespace Example

/-- A tetrahedron. Along the third axis its shadow is the triangle of the first three points. -/
noncomputable def solid : Finset ℝ³ := {!₂[-2, 0, 0], !₂[0, 0, 0], !₂[1, 1, 1], !₂[0, 1 / 2, 5]}

/-- The directions between `(1, 7)` and `(-8, 1)`, an angle of more than 90 degrees, are all open. So the hypotheses of
`RightAngleOfShearsMakesAFreeView` can be satisfied. -/
theorem opens : (⟪(!₂[1, 7, 0] : ℝ³), !₂[0, 0, 1]⟫ = 0 ∧ ⟪(!₂[1, 7, 0] : ℝ³), !₂[-8, 1, 0]⟫ < 0) ∧
    ∀ b ∈ segment ℝ (!₂[1, 7, 0] : ℝ³) !₂[-8, 1, 0], ∃ s, OpensWithShear solid !₂[0, 0, 1] (fun x => ⟪!₂[0, 0, 1], x⟫) b s := by
  refine ⟨by constructor <;> norm_num [PiLp.inner_apply, Fin.sum_univ_three], ?_⟩
  rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
  obtain rfl : p = 1 - q := by linarith
  have hy : (0 : ℝ) < 7 - 6 * q := by linarith
  set B : ℝ³ := (1 - q) • !₂[1, 7, 0] + q • !₂[-8, 1, 0] with hB
  have B0 : B 0 = 1 - 9 * q := by simp [hB]; ring
  have B1 : B 1 = 7 - 6 * q := by simp [hB]; ring
  have B2 : B 2 = 0 := by simp [hB]
  have hc : ∀ x : ℝ³, ⟪cross !₂[0, 0, 1] B, x⟫ = -B 1 * x 0 + B 0 * x 1 := fun x => by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  -- the motion takes the corners in the directions `(4, 1)`, `(5 - 9 q, 8 - 6 q)` and `(-2, -1)`
  set s : ℝ := -1 / (2 * (7 - 6 * q)) with hs
  have hsB : s * (7 - 6 * q) = -1 / 2 := by rw [hs]; field_simp
  set t : ℝ³ := !₂[5 - 9 * q, 8 - 6 * q, 0] with ht
  have mA : (!₂[-2, 0, 0] : ℝ³) ∈ solid := by simp [solid]
  have mO : (!₂[0, 0, 0] : ℝ³) ∈ solid := by simp [solid]
  have mT : (!₂[1, 1, 1] : ℝ³) ∈ solid := by simp [solid]
  have inside : ∀ z : ℝ³, 0 < z 1 → z 0 < z 1 → 3 * z 1 < z 0 + 2 → z ∈ interior (Tube solid !₂[0, 0, 1]) := fun z h1 h2 h3 => by
    refine mem_interior_of_triangle mA mO mT ?_ ?_ ?_ <;> simp [det3] <;> linarith
  refine ⟨s, !₂[-2, -1, 0] - t - (s * (B 0 - B 1)) • B, t, ?_⟩
  intro x hx
  simp only [hc]
  simp only [solid, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine ⟨1 / 20, by norm_num, inside _ ?_ ?_ ?_⟩ <;>
      simp [PiLp.inner_apply, Fin.sum_univ_three, B0, B1, ht] <;> nlinarith only [hq, hsB]
  · refine ⟨1 / 20, by norm_num, inside _ ?_ ?_ ?_⟩ <;>
      simp [PiLp.inner_apply, Fin.sum_univ_three, ht] <;> linarith
  · refine ⟨1 / 20, by norm_num, inside _ ?_ ?_ ?_⟩ <;>
      simp [PiLp.inner_apply, Fin.sum_univ_three, B0, B1, ht] <;> ring_nf <;> norm_num
  · -- the last point is over the interior
    generalize hw : (⟪(!₂[0, 0, 1] : ℝ³), !₂[0, 1 / 2, 5]⟫ • (!₂[-2, -1, 0] - t - (s * (B 0 - B 1)) • B) + t +
      (s * (-B 1 * (!₂[0, 1 / 2, 5] : ℝ³) 0 + B 0 * (!₂[0, 1 / 2, 5] : ℝ³) 1)) • B) = w
    have hin := inside !₂[0, 1 / 2, 5] (by simp) (by simp) (by simp; norm_num)
    have hcont : Continuous fun ε : ℝ => (!₂[0, 1 / 2, 5] : ℝ³) + ε • w := by fun_prop
    have := ((hcont.tendsto 0).eventually (isOpen_interior.mem_nhds (by simpa using hin))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩

end Example

end MinimalityExtra.TwoShears
