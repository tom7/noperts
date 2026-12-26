module

public import MinimalityExtra.ParallelTrianglesPassages

/-!
# Reflections of a solid with a tip and two triangles, where the second triangle is distorted

The solid contains the tip `0`, a triangle `a`, `b`, `c`, and more points, which are given by their coordinates in the basis `a`, `b`, `c`. The copy is a reflection that exchanges `a` and `b` and fixes `c`.

- `isRupert_of_face_view`: a view where the three points `a`, `b`, `c` are the corners of a triangle that contains all other points. No reflection.
- `isRupert_of_reflection_at_face`: the contacts are `a`, `b`, `c`. The tip can move.
- `isRupert_of_reflection_at_edge`: the contacts are `0`, `b`, `c`. The tip is fixed. The view is nearly along `a`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.DistortedTriangle

open ContactPassage ContactMirror

variable {V : Finset ℝ³} {a b c : ℝ³}

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

/-! ## The reflection -/

/-- The reflection that exchanges `a` and `b` and fixes `c`. It keeps the planes that are parallel to the plane of `a`, `b`, `c`. The tip `0` goes to `ν (b - a)`. -/
theorem exists_reflection {ν : ℝ} (hc : ‖a - c‖ = ‖b - c‖) (hν : ν * ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - ‖a‖ ^ 2) :
    ∃ g : ℝ³ → ℝ³, Isometry g ∧ ∀ x y z : ℝ, g (x • a + y • b + z • c) = (y + (x + y + z - 1) * ν) • a + (x - (x + y + z - 1) * ν) • b + z • c := by
  let L := (ℝ ∙ (a - b))ᗮ.reflection
  have L0 : L (a - b) = -(a - b) := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have fix : ∀ u : ℝ³, ⟪a - b, u⟫ = 0 → L u = u := fun u h =>
    Submodule.reflection_mem_subspace_eq_self (by rwa [Submodule.mem_orthogonal_singleton_iff_inner_right])
  have hc' : ⟪a - c, a - c⟫ = ⟪b - c, b - c⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hν
  have L1 : L (a + b + ν • (a - b)) = a + b + ν • (a - b) := fix _ (by
    simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right] at hν ⊢
    rw [real_inner_comm a b] at *
    linear_combination hν)
  have L2 : L (c - (1 / 2 : ℝ) • (a + b)) = c - (1 / 2 : ℝ) • (a + b) := fix _ (by
    simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right] at hc' ⊢
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c] at *
    linear_combination (-1 / 2 : ℝ) * hc')
  refine ⟨fun x => ν • (b - a) + L x, (isometry_add_left _).comp L.isometry, fun x y z => ?_⟩
  have e : x • a + y • b + z • c = ((x - y) / 2 - (x + y + z) / 2 * ν) • (a - b) + ((x + y + z) / 2) • (a + b + ν • (a - b)) + z • (c - (1 / 2 : ℝ) • (a + b)) := by module
  change ν • (b - a) + L (x • a + y • b + z • c) = _
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, L0, L1, L2]
  module

/-! ## Views where `a`, `b`, `c` are corners -/

/-- Move the point `x a + y b + z c` along the view `α a + β b + γ c` until it is in the plane of `a`, `b`, `c`. If the three coordinates are now positive, then the point is strictly inside the shadow. -/
theorem under_face (hdet : det3 a b c ≠ 0) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {α β γ x y z : ℝ} (hs : α + β + γ = 1)
    (hx : 0 < x - (x + y + z - 1) * α) (hy : 0 < y - (x + y + z - 1) * β) (hz : 0 < z - (x + y + z - 1) * γ) :
    Under V (α • a + β • b + γ • c) (x • a + y • b + z • c) := by
  have hV := interior_nonempty h0 ha hb hc (by simpa using hdet)
  have hD : det3 (b - a) (c - a) (α • a + β • b + γ • c) = (α + β + γ) * det3 a b c := by coords
  refine ParallelTriangles.under_tri hV ha hb hc (by rw [hD, hs, one_mul]; exact hdet) (X := y - (x + y + z - 1) * β) (Y := z - (x + y + z - 1) * γ) (r := x + y + z - 1)
    ?_ hy hz ?_
  swap
  · have e : y - (x + y + z - 1) * β + (z - (x + y + z - 1) * γ) = 1 - (x - (x + y + z - 1) * α) := by linear_combination (-(x + y + z - 1)) * hs
    linarith
  obtain rfl : α = 1 - β - γ := by linarith
  module

/-- A view where all other points are strictly inside the triangle `a`, `b`, `c`. -/
theorem isRupert_of_face_view (hdet : det3 a b c ≠ 0) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {α β γ : ℝ} (hs : α + β + γ = 1)
    (h : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ ∃ x y z : ℝ, v = x • a + y • b + z • c ∧
      0 < x - (x + y + z - 1) * α ∧ 0 < y - (x + y + z - 1) * β ∧ 0 < z - (x + y + z - 1) * γ) : IsRupert V := by
  have hn : cross (b - a) (c - a) ≠ 0 := fun h => hdet (by
    have e : det3 a b c = ⟪a, cross (b - a) (c - a)⟫ := by coords
    rw [e, h, inner_zero_right])
  refine isRupert_of_triangle (g := id) (w := α • a + β • b + γ • c) isometry_id (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hc)
    (interior_nonempty h0 ha hb hc (by simpa using hdet)) hn fun v hv => ?_
  rcases h v hv with rfl | rfl | rfl | ⟨x, y, z, rfl, h1, h2, h3⟩
  · exact .inl (subset_convexHull ℝ _ (by simp))
  · exact .inl (subset_convexHull ℝ _ (by simp))
  · exact .inl (subset_convexHull ℝ _ (by simp))
  · exact .inr (under_face hdet h0 ha hb hc hs h1 h2 h3)

/-- **The reflection with the contacts `a`, `b`, `c`.** The three other points `A`, `B`, `C` have the coordinates `(a₀, a₁, a₂)`, `(b₀, b₁, b₂)`, `(c₀, c₁, c₂)`, and they are in one plane parallel to `a`, `b`, `c`. `X` is the
height of the image of `B` over the side `b c`, and `Y` is the height of `A`, both to the outside. -/
theorem isRupert_of_reflection_at_face (hdet : det3 a b c ≠ 0) {ν R X Y a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℝ} (hac : ‖a - c‖ = ‖b - c‖)
    (hν : ν * ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - ‖a‖ ^ 2) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hA : a₀ • a + a₁ • b + a₂ • c ∈ V)
    (h : ∀ v ∈ V, v = 0 ∨ v = a ∨ v = b ∨ v = c ∨ v = a₀ • a + a₁ • b + a₂ • c ∨ v = b₀ • a + b₁ • b + b₂ • c ∨ v = c₀ • a + c₁ • b + c₂ • c)
    (sA : a₀ + a₁ + a₂ = 1 + R) (sB : b₀ + b₁ + b₂ = 1 + R) (sC : c₀ + c₁ + c₂ = 1 + R) (hX : X = R - a₀ - b₁ - c₂) (hY : Y = X + b₁ - a₀ + R * ν)
    (pa : 0 < a₀) (pb : 0 ≤ b₁) (pc : 0 < c₂) (h1 : c₂ < a₂) (h2 : a₂ < 1 + c₂) (h3 : a₀ < c₀) (h4 : c₀ < 1 + a₀) (hX0 : 0 ≤ X)
    (r1 : X * (a₁ - a₀ + R * ν) < Y * (b₀ - a₀)) (r2 : X * (a₂ - c₂) < Y * (b₂ - c₂)) : IsRupert V := by
  obtain ⟨g, hg, hgx⟩ := exists_reflection hac hν
  have hR : 0 < R := by linarith only [hX, pa, pb, pc, hX0]
  -- The two rows give `X < Y`.
  have hXY : X < Y := by
    have e : X * (a₁ - a₀ + R * ν) + X * (a₂ - c₂) - (Y * (b₀ - a₀) + Y * (b₂ - c₂)) = X - Y := by
      have e1 : a₁ - a₀ + R * ν + (a₂ - c₂) = 1 + Y := by rw [hY, hX]; linarith only [sA]
      have e2 : b₀ - a₀ + (b₂ - c₂) = 1 + X := by rw [hX]; linarith only [sB]
      linear_combination X * e1 - Y * e2
    linarith
  have hY0 : 0 < Y := by linarith
  -- `t` is the weight of `A` for the image of `B`. It is a little more than `X / Y`.
  obtain ⟨t, ⟨t1, t2⟩, t3, t4⟩ : ∃ t, (t * (a₁ - a₀ + R * ν) < b₀ - a₀ ∧ t * (a₂ - c₂) < b₂ - c₂) ∧ X / Y < t ∧ t < 1 := by
    have near : ∀ P Q : ℝ, X * P < Y * Q → ∀ᶠ t in 𝓝[>] (X / Y), t * P < Q := fun P Q h => by
      have : ContinuousAt (fun t : ℝ => t * P) (X / Y) := by fun_prop
      refine (this.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      change X / Y * P < Q
      rw [div_mul_eq_mul_div, div_lt_iff₀ hY0]; linarith
    exact (((near _ _ r1).and (near _ _ r2)).and (Ioo_mem_nhdsGT ((div_lt_one hY0).2 hXY))).exists
  have t0 : 0 < t := (div_nonneg hX0 hY0.le).trans_lt t3
  rw [div_lt_iff₀ hY0] at t3
  obtain ⟨ε, e0, e1, e2, e3, e4, e5⟩ : ∃ ε, 0 < ε ∧ ε < a₀ ∧ ε < c₂ ∧ 2 * ε < t * Y - X ∧ 2 * ε < 1 + c₂ - a₂ ∧ 2 * ε < 1 + a₀ - c₀ := by
    have near : ∀ m P : ℝ, 0 < P → ∀ᶠ ε in 𝓝[>] (0 : ℝ), m * ε < P := fun m P h => by
      have : ContinuousAt (fun ε : ℝ => m * ε) 0 := by fun_prop
      exact (this.eventually (gt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := (((((near 1 a₀ pa).and (near 1 c₂ pc)).and (near 2 (t * Y - X)
      (by linarith only [t3]))).and (near 2 (1 + c₂ - a₂) (by linarith only [h2]))).and
      (near 2 (1 + a₀ - c₀) (by linarith))).and self_mem_nhdsWithin |>.exists
    exact ⟨ε, h6, by linarith, by linarith, h3, h4, h5⟩
  obtain ⟨β, hβ⟩ : ∃ β, R * β = a₀ - R * ν - ε := ⟨(a₀ - R * ν - ε) / R, mul_div_cancel₀ _ hR.ne'⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, R * γ = c₂ - ε := ⟨(c₂ - ε) / R, mul_div_cancel₀ _ hR.ne'⟩
  have hs : 1 - β - γ + β + γ = 1 := by ring
  have hα : R * (1 - β - γ) = R - (a₀ - R * ν - ε) - (c₂ - ε) := by rw [mul_sub, mul_sub, hβ, hγ, mul_one]
  have hn : cross (b - a) (c - a) ≠ 0 := fun h => hdet (by
    have e : det3 a b c = ⟪a, cross (b - a) (c - a)⟫ := by coords
    rw [e, h, inner_zero_right])
  have g0 := hgx 0 0 0
  have ga := hgx 1 0 0
  have gb := hgx 0 1 0
  have gc := hgx 0 0 1
  simp only [zero_smul, one_smul, zero_add, add_zero, sub_self, zero_mul, sub_zero] at g0 ga gb gc
  refine isRupert_of_triangle (w := (1 - β - γ) • a + β • b + γ • c) hg (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hc)
    (interior_nonempty h0 ha hb hc (by simpa using hdet)) hn fun v hv => ?_
  rcases h v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- the tip
    refine .inr ?_
    have := under_face hdet h0 ha hb hc hs (x := -ν) (y := ν) (z := 0) ?_ ?_ ?_
    · rw [g0]; convert this using 1; module
    · refine pos_of_mul_pos_right (a := R) ?_ hR.le
      have e : R * (-ν - (-ν + ν + 0 - 1) * (1 - β - γ)) = X + b₁ + 2 * ε := by linear_combination hα - hX
      rw [e]; linarith
    · refine pos_of_mul_pos_right (a := R) ?_ hR.le
      have e : R * (ν - (-ν + ν + 0 - 1) * β) = a₀ - ε := by linear_combination hβ
      rw [e]; linarith
    · refine pos_of_mul_pos_right (a := R) ?_ hR.le
      have e : R * (0 - (-ν + ν + 0 - 1) * γ) = c₂ - ε := by linear_combination hγ
      rw [e]; linarith
  · exact .inl (subset_convexHull ℝ _ (by simp [ga]))
  · exact .inl (subset_convexHull ℝ _ (by simp [gb]))
  · exact .inl (subset_convexHull ℝ _ (by simp [gc]))
  · refine .inr ?_
    rw [hgx, show a₀ + a₁ + a₂ - 1 = R by linarith only [sA]]
    refine under_face hdet h0 ha hb hc hs ?_ ?_ ?_
    · rw [show a₁ + R * ν + (a₀ - R * ν) + a₂ - 1 = R by linarith only [sA], hα]; linarith
    · rw [show a₁ + R * ν + (a₀ - R * ν) + a₂ - 1 = R by linarith only [sA], hβ]; linarith only [e0]
    · rw [show a₁ + R * ν + (a₀ - R * ν) + a₂ - 1 = R by linarith only [sA], hγ]; linarith
  · -- the image of `B` is in the triangle `b`, `c`, `A`, or in the triangle `a`, `b`, `c`
    refine .inr ?_
    rw [hgx, show b₀ + b₁ + b₂ - 1 = R by linarith only [sB]]
    obtain ⟨s, hs'⟩ : ∃ s, s = 1 - t := ⟨_, rfl⟩
    have s0 : 0 < s := by linarith
    have s1 : s ≤ 1 := by linarith
    have sε := mul_pos s0 e0
    have tε := mul_pos t0 e0
    obtain rfl : t = 1 - s := by linarith only [hs']
    obtain ⟨x, hx⟩ : ∃ x, s * x = b₁ + R * ν - (1 - s) * a₀ := ⟨(b₁ + R * ν - (1 - s) * a₀) / s, mul_div_cancel₀ _ s0.ne'⟩
    obtain ⟨y, hy⟩ : ∃ y, s * y = b₀ - R * ν - (1 - s) * a₁ := ⟨(b₀ - R * ν - (1 - s) * a₁) / s, mul_div_cancel₀ _ s0.ne'⟩
    obtain ⟨z, hz⟩ : ∃ z, s * z = b₂ - (1 - s) * a₂ := ⟨(b₂ - (1 - s) * a₂) / s, mul_div_cancel₀ _ s0.ne'⟩
    have sum : x + y + z - 1 = R := by
      have : s * (x + y + z - 1 - R) = 0 := by linear_combination hx + hy + hz + sB - (1 - s) * sA
      linarith only [(mul_eq_zero.1 this).resolve_left s0.ne']
    have hU : Under V ((1 - β - γ) • a + β • b + γ • c) (x • a + y • b + z • c) := by
      refine under_face hdet h0 ha hb hc hs ?_ ?_ ?_
      · rw [sum, hα]
        refine pos_of_mul_pos_right (a := s) ?_ s0.le
        have e : s * (x - (R - (a₀ - R * ν - ε) - (c₂ - ε))) = (1 - s) * Y - X - 2 * ε + 2 * ((1 - s) * ε) := by
          linear_combination hx - (1 - s) * hY + s * hX
        rw [e]; linarith only [e3, tε]
      · rw [sum, hβ]
        refine pos_of_mul_pos_right (a := s) ?_ s0.le
        have e : s * (y - (a₀ - R * ν - ε)) = b₀ - a₀ - (1 - s) * (a₁ - a₀ + R * ν) + s * ε := by linear_combination hy
        rw [e]; linarith only [sε, t1]
      · rw [sum, hγ]
        refine pos_of_mul_pos_right (a := s) ?_ s0.le
        have e : s * (z - (c₂ - ε)) = b₂ - c₂ - (1 - s) * (a₂ - c₂) + s * ε := by linear_combination hz
        rw [e]; linarith only [sε, t2]
    have := hU.combo (subset_convexHull ℝ _ hA) s0 s1
    convert this using 1
    linear_combination (norm := module) (-hx) • a - hy • b - hz • c
  · refine .inr ?_
    rw [hgx, show c₀ + c₁ + c₂ - 1 = R by linarith only [sC]]
    refine under_face hdet h0 ha hb hc hs ?_ ?_ ?_
    · rw [show c₁ + R * ν + (c₀ - R * ν) + c₂ - 1 = R by linarith only [sC], hα]; linarith
    · rw [show c₁ + R * ν + (c₀ - R * ν) + c₂ - 1 = R by linarith only [sC], hβ]; linarith
    · rw [show c₁ + R * ν + (c₀ - R * ν) + c₂ - 1 = R by linarith only [sC], hγ]; linarith

/-! ## Views nearly along `a` -/

theorem under_quad_aux (hdet : det3 a b c ≠ 0) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {X₀ X Y : ℝ} (hA : X₀ • a + X • b + Y • c ∈ V) (hX : 0 < X)
    (hY : 0 < Y) (r : ℝ) {x y : ℝ} (hy : 0 < y) (h1 : y * (1 - X) < Y * (1 - x)) (hle : y * X ≤ x * Y) : Under V a (r • a + x • b + y • c) := by
  obtain ⟨z, hz⟩ := interior_nonempty h0 ha hb hc (by simpa using hdet)
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hdet z
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ < y ∧ δ * (X + Y) < Y * (1 - x) - y * (1 - X) := by
    have h : 0 < (Y * (1 - x) - y * (1 - X)) / (X + Y) := div_pos (by linarith) (by linarith)
    refine ⟨min y ((Y * (1 - x) - y * (1 - X)) / (X + Y)) / 2, half_pos (lt_min hy h), ?_, ?_⟩
    · linarith [min_le_left y ((Y * (1 - x) - y * (1 - X)) / (X + Y))]
    · rw [← lt_div_iff₀ (by linarith only [hX, hy, h1, hle])]
      linarith [min_le_right y ((Y * (1 - x) - y * (1 - X)) / (X + Y))]
  obtain ⟨t, ht⟩ : ∃ t, t * Y = y - δ := ⟨(y - δ) / Y, div_mul_cancel₀ _ hY.ne'⟩
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [ht]; linarith only [d1]) hY.le
  have dX := mul_pos d0 hX
  have c1 : 0 < x - t * X := pos_of_mul_pos_left (b := Y) (by
    have e : (x - t * X) * Y = x * Y - y * X + δ * X := by linear_combination (-X) * ht
    rw [e]; linarith) hY.le
  have c2 : 0 < 1 - (x - t * X) - δ - t := pos_of_mul_pos_left (b := Y) (by
    have e : (1 - (x - t * X) - δ - t) * Y = Y * (1 - x) - y * (1 - X) - δ * (X + Y) + δ := by linear_combination (X - 1) * ht
    rw [e]; linarith) hY.le
  refine under_of_combo (k := ![0, b, c, X₀ • a + X • b + Y • c]) (c := ![1 - (x - t * X) - δ - t, x - t * X, δ, t]) (a := ![1 - z1 - z2, z1, z2, 0]) (r := -z0) (s := t * X₀ - r)
    ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ h0, subset_convexHull ℝ _ hb, subset_convexHull ℝ _ hc, subset_convexHull ℝ _ hA]
  · intro i; fin_cases i
    exacts [c2, c1, d0, t0]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hz']; module
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (norm := module) (-ht) • c

/-- Seen along `a`, the point with the screen coordinates `(x, y)` is strictly inside the quadrilateral `(0, 0)`, `(1, 0)`, `(X, Y)`, `(0, 1)`. -/
theorem under_quad (hdet : det3 a b c ≠ 0) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {X₀ X Y : ℝ} (hA : X₀ • a + X • b + Y • c ∈ V) (hX : 0 < X)
    (hY : 0 < Y) (r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : y * (1 - X) < Y * (1 - x)) (h2 : x * (1 - Y) < X * (1 - y)) : Under V a (r • a + x • b + y • c) := by
  rcases le_total (y * X) (x * Y) with h | h
  · exact under_quad_aux hdet h0 ha hb hc hA hX hY r hy h1 h
  · rw [add_right_comm]
    refine under_quad_aux ?_ h0 ha hc hb (X₀ := X₀) (X := Y) (Y := X) (by rwa [add_right_comm]) hY hX r hx h2 h
    rwa [show det3 a c b = -det3 a b c by coords, neg_ne_zero]

/-- **The reflection with the contacts `0`, `b`, `c`.** The solid can have any number of further points `x a + y b + z c`. One of them is `X₀ a + X b + Y c`. Seen along `a`, the image `(x, z)` of each of them has to be strictly inside the
quadrilateral `(0, 0)`, `(1, 0)`, `(X, Y)`, `(0, 1)`. -/
theorem isRupert_of_reflection_at_edge (hdet : det3 a b c ≠ 0) (hab : ‖a‖ = ‖b‖) (hac : ⟪a, c⟫ = ⟪b, c⟫) (h0 : (0 : ℝ³) ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    {X₀ X Y : ℝ} (hA : X₀ • a + X • b + Y • c ∈ V) (hX : 0 < X) (hY : 0 < Y)
    (h : ∀ v ∈ V, v = 0 ∨ v = a ∨ v = b ∨ v = c ∨ ∃ x y z : ℝ, v = x • a + y • b + z • c ∧ 0 < x ∧ 0 < z ∧ z * (1 - X) < Y * (1 - x) ∧ x * (1 - Y) < X * (1 - z)) :
    IsRupert V := by
  let g := (ℝ ∙ (a - b))ᗮ.reflection
  have g0 : g a = b := Submodule.reflection_sub hab
  have g1 : g b = a := by rw [← g0]; exact Submodule.reflection_reflection _ _
  have g2 : g c = c := Submodule.reflection_mem_subspace_eq_self (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hac, sub_self])
  have hV := interior_nonempty h0 ha hb hc (by simpa using hdet)
  have ht := tendsto_view a (-(b + c))
  have H : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ v ∈ V, g v ∈ convexHull ℝ {0, b, c} ∨ g v = a ∨ Under V (a + e • -(b + c)) (g v) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    rcases h v hv with rfl | rfl | rfl | rfl | ⟨x, y, z, rfl, x0, z0, h1, h2⟩
    · exact .of_forall fun _ => .inl (subset_convexHull ℝ _ (by simp))
    · exact .of_forall fun _ => .inl (subset_convexHull ℝ _ (by simp [g0]))
    · exact .of_forall fun _ => .inr (.inl g1)
    · exact .of_forall fun _ => .inl (subset_convexHull ℝ _ (by simp [g2]))
    · have := under_quad hdet h0 ha hb hc hA hX hY y x0 z0 h1 h2
      have e : g (x • a + y • b + z • c) = y • a + x • b + z • c := by
        simp only [map_add, map_smul, g0, g1, g2]; module
      rw [← e] at this
      exact (this.eventually ht tendsto_const_nhds).mono fun _ h => .inr (.inr h)
  obtain ⟨e, h1, e0, e1⟩ := (H.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine isRupert_of_triangle (w := a + e • -(b + c)) g.isometry (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hc) hV (fun h => hdet ?_)
    fun v hv => ?_
  · have e : det3 a b c = ⟪a, cross (b - 0) (c - 0)⟫ := by coords
    rw [e, h, inner_zero_right]
  · rcases h1 v hv with h | h | h
    · exact .inl h
    · refine .inr ?_
      have hD : det3 (b - 0) (c - 0) (a + e • -(b + c)) = det3 a b c := by coords
      exact ParallelTriangles.under_tri hV h0 hb hc (by rwa [hD]) (X := e) (Y := e) (r := 1) (by rw [h]; module) e0 e0 (by linarith)
    · exact .inr h

/-! ## Three indices -/

theorem sum_distinct {M : Type*} [AddCommMonoid M] {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Fin 3 → M) : ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)

theorem eq_or_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  revert i j k l; decide

theorem det3_ne_zero_of_distinct {p : Fin 3 → ℝ³} (h : LinearIndependent ℝ p) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : det3 (p i) (p j) (p k) ≠ 0 := by
  refine det3_ne_zero ?_
  have hinj : Function.Injective ![i, j, k] := by
    revert i j k; decide
  convert h.comp _ hinj using 1
  ext l; fin_cases l <;> rfl

/-! ## The solid with six points `p i`, `∑ j, q i j • p j` and the tip -/

section Points

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3}

/-- The solid of `MinimalityExtra.tipAndTwoTriangles`. -/
noncomputable def points (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Finset ℝ³ := {0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j

theorem tip_mem : (0 : ℝ³) ∈ points p q := by simp [points]

theorem first_mem (i : Fin 3) : p i ∈ points p q := by
  fin_cases i <;> simp [points]

theorem second_mem (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) : q l i • p i + q l j • p j + q l k • p k ∈ points p q := by
  rw [← sum_distinct hij hjk hik fun m => q l m • p m]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))

theorem cases_of_mem (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {v : ℝ³} (hv : v ∈ points p q) :
    v = 0 ∨ v = p i ∨ v = p j ∨ v = p k ∨ ∃ l, v = q l i • p i + q l j • p j + q l k • p k := by
  have h : v = 0 ∨ (∃ l, v = p l) ∨ ∃ l, v = ∑ m, q l m • p m := by
    simp only [points, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with (h | h | h | h) | ⟨l, h⟩
    exacts [.inl h, .inr (.inl ⟨0, h⟩), .inr (.inl ⟨1, h⟩), .inr (.inl ⟨2, h⟩), .inr (.inr ⟨l, h.symm⟩)]
  rcases h with h | ⟨l, h⟩ | ⟨l, h⟩
  · exact .inl h
  · rcases eq_or_of_distinct hij hjk hik l with rfl | rfl | rfl <;> simp [h]
  · exact .inr (.inr (.inr (.inr ⟨l, by rw [h, sum_distinct hij hjk hik]⟩)))

/-- The case where the shadow is a triangle. -/
theorem isRupert_of_large_diagonal {R : ℝ} (hli : LinearIndependent ℝ p) (hs : ∀ i, ∑ j, q i j = 1 + R) (hd : ∀ i, 0 < q i i) (ho : ∀ i j, i ≠ j → q j j < q i j)
    (hR : R < q 0 0 + q 1 1 + q 2 2) : IsRupert (points p q) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hS : 0 < q 0 0 + q 1 1 + q 2 2 := by linarith [hd 0, hd 1, hd 2]
  have key : ∀ l m, 0 < q l m - R * (q m m / (q 0 0 + q 1 1 + q 2 2)) := fun l m => by
    have h1 : R * (q m m / (q 0 0 + q 1 1 + q 2 2)) < q m m := by
      rw [← mul_div_assoc, div_lt_iff₀ hS, mul_comm]
      exact mul_lt_mul_of_pos_left hR (hd m)
    have h2 : q m m ≤ q l m := by
      rcases eq_or_ne l m with rfl | h
      · exact le_rfl
      · exact (ho l m h).le
    linarith
  have key0 : ∀ m, 0 < q m m / (q 0 0 + q 1 1 + q 2 2) := fun m => div_pos (hd m) hS
  refine isRupert_of_face_view (α := q 0 0 / (q 0 0 + q 1 1 + q 2 2)) (β := q 1 1 / (q 0 0 + q 1 1 + q 2 2)) (γ := q 2 2 / (q 0 0 + q 1 1 + q 2 2))
    (det3_ne_zero_of_distinct hli h01 h12 h02) tip_mem (first_mem 0) (first_mem 1) (first_mem 2) (by field_simp) fun v hv => ?_
  rcases cases_of_mem h01 h12 h02 hv with h | h | h | h | ⟨l, h⟩
  · refine .inr (.inr (.inr ⟨0, 0, 0, by simp [h], ?_, ?_, ?_⟩)) <;> simpa using key0 _
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · have hR' : q l 0 + q l 1 + q l 2 - 1 = R := by have := hs l; rw [Fin.sum_univ_three] at this; linarith
    exact .inr (.inr (.inr ⟨_, _, _, h, by rw [hR']; exact key l 0, by rw [hR']; exact key l 1, by rw [hR']; exact key l 2⟩))

/-- `isRupert_of_reflection_at_face` for this solid. If `X < 0`, then the shadow along a view between the three `p i` is a triangle. If `0 ≤ X`, then the two rows give `X < Y`. -/
theorem isRupert_of_face_reflection (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {R ν X Y : ℝ} (hli : LinearIndependent ℝ p) (hs : ∀ i, ∑ j, q i j = 1 + R)
    (hd : ∀ i, 0 < q i i) (ho : ∀ i j, i ≠ j → q j j < q i j) (h1 : q i k < 1 + q k k) (h2 : q k i < 1 + q i i) (hp : ‖p i - p k‖ = ‖p j - p k‖)
    (hν : ν * ‖p j - p i‖ ^ 2 = ‖p j‖ ^ 2 - ‖p i‖ ^ 2) (hX : X = R - (q 0 0 + q 1 1 + q 2 2)) (hY : Y = X + q j j - q i i + R * ν)
    (r1 : X * (q i j - q i i + R * ν) < Y * (q j i - q i i)) (r2 : X * (q i k - q k k) < Y * (q j k - q k k)) : IsRupert (points p q) := by
  rcases lt_or_ge X 0 with hX0 | hX0
  · exact isRupert_of_large_diagonal hli hs hd ho (by linarith)
  have hs' : ∀ l, q l i + q l j + q l k = 1 + R := fun l => by rw [← hs l, sum_distinct hij hjk hik]
  have hX' : X = R - q i i - q j j - q k k := by
    have := sum_distinct hij hjk hik fun l => q l l
    rw [Fin.sum_univ_three] at this
    linarith only [hX, this]
  refine isRupert_of_reflection_at_face (det3_ne_zero_of_distinct hli hij hjk hik) hp hν tip_mem (first_mem i) (first_mem j) (first_mem k) (second_mem hij hjk hik i)
    (fun v hv => ?_) (hs' i) (hs' j) (hs' k) hX' hY (hd i) (hd j).le (hd k) (ho i k hik) h1 (ho k i hik.symm) h2 hX0 r1 r2
  rcases cases_of_mem hij hjk hik hv with h | h | h | h | ⟨l, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · rcases eq_or_of_distinct hij hjk hik l with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

/-- `isRupert_of_reflection_at_edge` for this solid. The two triangles do not have to be parallel. -/
theorem isRupert_of_edge_reflection (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (hp : ‖p i‖ = ‖p j‖) (hp' : ⟪p i, p k⟫ = ⟪p j, p k⟫)
    (h0 : 0 < q i j) (h : ∀ l, 0 < q l i ∧ 0 < q l k ∧ q l k * (1 - q i j) < q i k * (1 - q l i) ∧ q l i * (1 - q i k) < q i j * (1 - q l k)) : IsRupert (points p q) := by
  refine isRupert_of_reflection_at_edge (det3_ne_zero_of_distinct hli hij hjk hik) hp hp' tip_mem (first_mem i) (first_mem j) (first_mem k) (second_mem hij hjk hik i) h0 (h i).2.1
    fun v hv => ?_
  rcases cases_of_mem hij hjk hik hv with h' | h' | h' | h' | ⟨l, h'⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr (.inl h')))
  · exact .inr (.inr (.inr (.inr ⟨_, _, _, h', h l⟩)))

/-- Lengths and products are equal for `p i` and `p j`. If `q j i ≤ q i j` and `q j k ≤ q i k`, then the reflected quadrilateral is in the other one. -/
theorem isRupert_of_larger (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (hp : ‖p i‖ = ‖p j‖) (hp' : ⟪p i, p k⟫ = ⟪p j, p k⟫)
    (h0 : ∀ i, 0 < q i i) (h1 : ∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1)
    (h2 : q k k * (1 - q j i) < q j k * (1 - q k i)) (h3 : q k i * (1 - q j k) < q j i * (1 - q k k))
    (hA : q j i ≤ q i j) (hD : q j k ≤ q i k) (hne : q j i ≠ q i j ∨ q j k ≠ q i k) : IsRupert (points p q) := by
  have hpos : ∀ i j, 0 < q i j := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact h0 i
    · exact (h0 i).trans (h1 i j h).1
  have o1 := h1 i j hij
  have o2 := h1 i k hik
  have o3 := h1 j i hij.symm
  have o4 := h1 j k hjk
  have o5 := h1 k i hik.symm
  refine isRupert_of_edge_reflection hij hjk hik hli hp hp' (hpos i j) fun l => ⟨hpos l i, hpos l k, ?_⟩
  rcases eq_or_of_distinct hij hjk hik l with rfl | rfl | rfl
  · exact ⟨mul_lt_mul_of_pos_left (by linarith) (hpos _ _), mul_lt_mul_of_pos_right o1.1 (by linarith only [o2])⟩
  · rcases hne with h | h
    · have hA' := lt_of_le_of_ne hA h
      exact ⟨mul_lt_mul' hD (by linarith) (by linarith) (hpos _ _), mul_lt_mul hA' (by linarith) (by linarith) (hpos _ _).le⟩
    · have hD' := lt_of_le_of_ne hD h
      exact ⟨mul_lt_mul hD' (by linarith) (by linarith) (hpos _ _).le, mul_lt_mul' hA (by linarith) (by linarith) (hpos _ _)⟩
  · have o6 : q l l < 1 := by linarith only [hA, o1, h2, h3, hD, o2, o5]
    exact ⟨(mul_le_mul_of_nonneg_left (by linarith) (hpos _ _).le).trans_lt (h2.trans_le (mul_le_mul_of_nonneg_right hD (by linarith))),
      (mul_le_mul_of_nonneg_left (by linarith) (hpos _ _).le).trans_lt (h3.trans_le (mul_le_mul_of_nonneg_right hA (by linarith)))⟩

/-- Equal lengths and equal products at the tip, equal row sums and equal column sums. If the solid is not Rupert, then either it is symmetric, or the three differences `q i (i + 1) - q (i + 1) i` have one sign and the
three differences `q i (i + 2) - q (i + 1) (i + 2)` have the other sign. -/
theorem symmetric_or_turned (hli : LinearIndependent ℝ p) (hp : ∀ i j, ‖p i‖ = ‖p j‖) (hp' : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ⟪p i, p k⟫ = ⟪p j, p k⟫)
    (h0 : ∀ i, 0 < q i i) (h1 : ∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1)
    (h2 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i) ∧ q k i * (1 - q j k) < q j i * (1 - q k k))
    (hr : ∀ i j, ∑ l, q i l = ∑ l, q j l) (hc : ∀ i j, ∑ l, q l i = ∑ l, q l j) (hN : ¬ IsRupert (points p q)) :
    (∃ x z, ∀ i j, q i j = if i = j then z else x) ∨ (∀ i, q (i + 1) i < q i (i + 1) ∧ q i (i + 2) < q (i + 1) (i + 2)) ∨
      ∀ i, q i (i + 1) < q (i + 1) i ∧ q (i + 1) (i + 2) < q i (i + 2) := by
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → q j i ≤ q i j → q j k ≤ q i k → q j i = q i j ∧ q j k = q i k := fun i j k hij hjk hik hA hD => by
    by_contra h
    exact hN (isRupert_of_larger hij hjk hik hli (hp i j) (hp' i j k hij hjk hik) h0 h1 (h2 i j k hij hjk hik).1 (h2 i j k hij hjk hik).2 hA hD (not_and_or.1 h))
  have r1 := hr 0 1
  have r2 := hr 1 2
  have c1 := hc 0 1
  have c2 := hc 1 2
  simp only [Fin.sum_univ_three] at r1 r2 c1 c2
  have k01 := key 0 1 2 (by decide) (by decide) (by decide)
  have k12 := key 1 2 0 (by decide) (by decide) (by decide)
  have k20 := key 2 0 1 (by decide) (by decide) (by decide)
  have k10 := key 1 0 2 (by decide) (by decide) (by decide)
  have k21 := key 2 1 0 (by decide) (by decide) (by decide)
  have k02 := key 0 2 1 (by decide) (by decide) (by decide)
  -- The three differences `q i (i + 1) - q (i + 1) i` are equal.
  have e1 : q 0 1 - q 1 0 = q 1 2 - q 2 1 := by linarith only [r1, r2, c1, c2]
  have e2 : q 1 2 - q 2 1 = q 2 0 - q 0 2 := by linarith
  rcases lt_trichotomy (q 1 0) (q 0 1) with h | h | h
  · refine .inr (.inl fun i => ?_)
    have a1 : q 0 2 < q 1 2 := lt_of_not_ge fun h' => h.ne (k01 h.le h').1
    have a2 : q 1 0 < q 2 0 := lt_of_not_ge fun h' => absurd (k12 (by linarith) h').1 (by intro h''; linarith)
    have a3 : q 2 1 < q 0 1 := lt_of_not_ge fun h' => absurd (k20 (by linarith) h').1 (by intro h''; linarith)
    fin_cases i
    exacts [⟨h, a1⟩, ⟨show q 2 1 < q 1 2 by linarith, a2⟩, ⟨show q 0 2 < q 2 0 by linarith, a3⟩]
  · left
    have a1 : q 0 2 = q 1 2 := (le_total (q 0 2) (q 1 2)).elim (fun h' => (k10 h.ge h').2) fun h' => (k01 h.le h').2.symm
    have a2 : q 1 0 = q 2 0 := (le_total (q 1 0) (q 2 0)).elim (fun h' => (k21 (by linarith) h').2) fun h' => (k12 (by linarith) h').2.symm
    have a3 : q 2 1 = q 0 1 := (le_total (q 2 1) (q 0 1)).elim (fun h' => (k02 (by linarith) h').2) fun h' => (k20 (by linarith) h').2.symm
    refine ⟨q 0 1, q 0 0, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · refine .inr (.inr fun i => ?_)
    have a1 : q 1 2 < q 0 2 := lt_of_not_ge fun h' => h.ne (k10 h.le h').1
    have a2 : q 2 0 < q 1 0 := lt_of_not_ge fun h' => absurd (k21 (by linarith) h').1 (by intro h''; linarith)
    have a3 : q 0 1 < q 2 1 := lt_of_not_ge fun h' => absurd (k02 (by linarith) h').1 (by intro h''; linarith)
    fin_cases i
    exacts [⟨h, a1⟩, ⟨show q 1 2 < q 2 1 by linarith, a2⟩, ⟨show q 2 0 < q 0 2 by linarith, a3⟩]

/-! ## Examples with all hypotheses -/

theorem example_linearIndependent : LinearIndependent ℝ fun i : Fin 3 => (EuclideanSpace.single i 1 : ℝ³) := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  convert this using 1; ext i; simp

theorem example_norm : ‖(EuclideanSpace.single 0 1 : ℝ³) - EuclideanSpace.single 2 1‖ = ‖(EuclideanSpace.single 1 1 : ℝ³) - EuclideanSpace.single 2 1‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The coordinate vectors, and a second triangle with different diagonal coefficients: `7/25`, `3/10`, `3/10`. Here `X = 1/50` and `Y = 1/25`. -/
theorem example_face_reflection : IsRupert (points (fun i => EuclideanSpace.single i 1) ![![28 / 100, 81 / 100, 81 / 100], ![8 / 10, 3 / 10, 8 / 10], ![8 / 10, 8 / 10, 3 / 10]]) := by
  refine isRupert_of_face_reflection (i := 0) (j := 1) (k := 2) (R := 9 / 10) (ν := 0) (X := 2 / 100) (Y := 4 / 100) (by decide) (by decide) (by decide) example_linearIndependent
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num
  · norm_num
  · norm_num
  · exact example_norm
  · simp
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- The same solid, with the other reflection. -/
theorem example_edge_reflection : IsRupert (points (fun i => EuclideanSpace.single i 1) ![![28 / 100, 81 / 100, 81 / 100], ![8 / 10, 3 / 10, 8 / 10], ![8 / 10, 8 / 10, 3 / 10]]) := by
  refine isRupert_of_edge_reflection (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) example_linearIndependent (by simp)
    (by simp [EuclideanSpace.inner_single_left]) (by norm_num) fun l => ?_
  fin_cases l <;> norm_num

/-- A second triangle that is not similar to the first one, with equal row sums and equal column sums. -/
theorem example_equal_sums : IsRupert (points (fun i => EuclideanSpace.single i 1) ![![29 / 100, 81 / 100, 80 / 100], ![81 / 100, 30 / 100, 79 / 100], ![80 / 100, 79 / 100, 31 / 100]]) := by
  by_contra hN
  have := symmetric_or_turned example_linearIndependent (by simp) (fun i j k _ hjk hik => by simp [EuclideanSpace.inner_single_left, hjk, hik]) ?_ ?_ ?_ ?_ ?_ hN
  · rcases this with ⟨x, z, h⟩ | h | h
    · have h1 := h 0 1
      have h2 := h 0 2
      norm_num at h1 h2
      linarith
    · have := (h 0).1
      norm_num at this
    · have := (h 0).1
      norm_num at this
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num
  · intro i j k h h' h''
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | exact absurd rfl h' | exact absurd rfl h'' | norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three]

end Points

end MinimalityExtra.DistortedTriangle

end
