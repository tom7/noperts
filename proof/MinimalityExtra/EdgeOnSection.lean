module

public import MinimalityExtra
public import MinimalityExtra.SectionShadow
public import MinimalityExtra.AcuteCorner
public import Mathlib.Order.CountableDenseLinearOrder

/-!
# A shadow laid along an edge, in a plane section through this edge

Proofs of `ShadowInQuadrilateralSectionIsRupert` and `EdgeLongerThanShadowIsRupert`.

- `combo_of_turns`, `mem_of_sides`: A point to the left of the four sides is in the hull of the corners (no convexity needed).
- `mem_of_level`: The same for a trapezoid.
- `isRupert_of_eventually`: Rupert, if all slightly enlarged copies of the shadow are in the section.
- `isRupert_of_edge_two_bounds`: The general quadrilateral without the shift, if `y` is farther from the edge than `x`: two inequalities for each
  pair of vertices. The other case is its mirror image (exchange the ends of the edge, and `x` and `y`).
- `edgeMap_example`: An integer solid with 7 vertices, not a box, that satisfies the hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace EdgeOnSection

open MinimalityExtra MinimalityExtra.SectionShadow

/-- Four points with positive turns (the first may be zero) have the origin in their hull. -/
theorem combo_of_turns {a b x y : Fin 2 → ℝ} (h1 : 0 ≤ a 0 * b 1 - a 1 * b 0) (h2 : 0 < b 0 * y 1 - b 1 * y 0)
    (h3 : 0 < y 0 * x 1 - y 1 * x 0) (h4 : 0 < x 0 * a 1 - x 1 * a 0) :
    ∃ α β γ δ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + β + γ + δ = 1 ∧
      ∀ i, α * a i + β * b i + γ * x i + δ * y i = 0 := by
  rcases le_or_gt 0 (y 0 * a 1 - y 1 * a 0) with h | h
  · have hs : 0 < (b 0 * y 1 - b 1 * y 0) + (y 0 * a 1 - y 1 * a 0) + (a 0 * b 1 - a 1 * b 0) := by linarith
    refine ⟨(b 0 * y 1 - b 1 * y 0) / _, (y 0 * a 1 - y 1 * a 0) / _, 0, (a 0 * b 1 - a 1 * b 0) / _,
      div_nonneg h2.le hs.le, div_nonneg h hs.le, le_rfl, div_nonneg h1 hs.le, ?_, ?_⟩
    · rw [add_zero, ← add_div, ← add_div, div_self hs.ne']
    · intro i; fin_cases i <;> simp <;> field_simp <;> ring
  · have hs : 0 < (y 0 * x 1 - y 1 * x 0) + (a 0 * y 1 - a 1 * y 0) + (x 0 * a 1 - x 1 * a 0) := by linarith
    refine ⟨(y 0 * x 1 - y 1 * x 0) / _, 0, (a 0 * y 1 - a 1 * y 0) / _, (x 0 * a 1 - x 1 * a 0) / _,
      div_nonneg h3.le hs.le, le_rfl, div_nonneg (by linarith) hs.le, div_nonneg h4.le hs.le, ?_, ?_⟩
    · rw [add_zero, ← add_div, ← add_div, div_self hs.ne']
    · intro i; fin_cases i <;> simp <;> field_simp <;> ring

/-- A convex set contains each point of the plane that is to the left of the four sides `p`, `p + c f`, `y`, `x`. -/
theorem mem_of_sides {K : Set ℝ³} (hK : Convex ℝ K) {f g p : ℝ³} {c x₀ x₁ y₀ y₁ X Y : ℝ} (hc : 0 ≤ c) (h1 : p ∈ K)
    (h2 : p + c • f ∈ K) (h3 : p + x₀ • f + x₁ • g ∈ K) (h4 : p + y₀ • f + y₁ • g ∈ K) (hY : 0 ≤ Y)
    (hl : x₀ * Y < x₁ * X) (hr : y₁ * (X - c) < (y₀ - c) * Y) (ht : (y₀ - x₀) * (Y - x₁) < (y₁ - x₁) * (X - x₀)) :
    p + X • f + Y • g ∈ K := by
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hs, h⟩ := combo_of_turns (a := ![-X, -Y]) (b := ![c - X, -Y])
    (x := ![x₀ - X, x₁ - Y]) (y := ![y₀ - X, y₁ - Y]) (by simp; linarith only [mul_nonneg hc hY]) (by simp; linarith)
    (by simp; linarith) (by simp; linarith)
  have k0 := h 0
  have k1 := h 1
  simp at k0 k1
  have hm := hK.sum_mem (t := Finset.univ) (w := ![α, β, γ, δ])
    (z := ![p, p + c • f, p + x₀ • f + x₁ • g, p + y₀ • f + y₁ • g])
    (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_four] using hs) (by intro i _; fin_cases i <;> simpa)
  convert hm using 1
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  have e0 : X = β * c + γ * x₀ + δ * y₀ := by linear_combination -k0 - X * hs
  have e1 : Y = γ * x₁ + δ * y₁ := by linear_combination -k1 - Y * hs
  have ep : p = (α + β + γ + δ) • p := by rw [hs, one_smul]
  conv_lhs => rw [ep, e0, e1]
  module

/-- The same with `x` and `y` at the same height `h`. -/
theorem mem_of_level {K : Set ℝ³} (hK : Convex ℝ K) {f g p : ℝ³} {c h x₀ y₀ X Y : ℝ} (h1 : p ∈ K)
    (h2 : p + c • f ∈ K) (h3 : p + x₀ • f + h • g ∈ K) (h4 : p + y₀ • f + h • g ∈ K) (hY : 0 ≤ Y) (hYh : Y < h)
    (hl : x₀ / h * Y < X) (hr : X < c - (c - y₀) / h * Y) : p + X • f + Y • g ∈ K := by
  have hh : 0 < h := by linarith
  have a0 : 0 ≤ Y / h := div_nonneg hY hh.le
  have a1 : 0 ≤ 1 - Y / h := by rw [sub_nonneg, div_le_one hh]; exact hYh.le
  have hL := hK h1 h3 a1 a0 (by ring)
  have hR := hK h2 h4 a1 a0 (by ring)
  set l := x₀ / h * Y with hl'
  set r := c - (c - y₀) / h * Y with hr'
  have hd : 0 < r - l := by linarith
  have hm := hK hL hR (div_nonneg (by linarith only [hr] : 0 ≤ r - X) hd.le) (div_nonneg (by linarith : 0 ≤ X - l) hd.le)
    (by field_simp; ring)
  convert hm using 1
  have eL : (1 - Y / h) • p + (Y / h) • (p + x₀ • f + h • g) = p + l • f + Y • g := by
    have : Y / h * h = Y := by field_simp
    have e : l = Y / h * x₀ := by rw [hl']; ring
    rw [e, show Y • g = (Y / h * h) • g by rw [this]]; module
  have eR : (1 - Y / h) • (p + c • f) + (Y / h) • (p + y₀ • f + h • g) = p + r • f + Y • g := by
    have : Y / h * h = Y := by field_simp
    have e : r = (1 - Y / h) * c + Y / h * y₀ := by rw [hr']; ring
    rw [e, show Y • g = (Y / h * h) • g by rw [this]]; module
  rw [eL, eR]
  have eX : X = (r - X) / (r - l) * l + (X - l) / (r - l) * r := by field_simp; ring
  have e1 : (r - X) / (r - l) + (X - l) / (r - l) = 1 := by field_simp; ring
  generalize (r - X) / (r - l) = A at *
  generalize (X - l) / (r - l) = B at *
  have ep : p + X • f + Y • g = (A + B) • p + X • f + ((A + B) * Y) • g := by rw [e1]; module
  rw [ep, eX]
  module

/-- Rupert, if the shadow is in a section also after each small enlargement from the point `o`. -/
theorem isRupert_of_eventually {V : Finset ℝ³} {e f : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (o p : ℝ³)
    (h : ∀ v ∈ V, ∀ᶠ s : ℝ in 𝓝[>] 1,
      p + (s * ⟪e 0, v - o⟫) • f 0 + (s * ⟪e 1, v - o⟫) • f 1 ∈ convexHull ℝ (V : Set ℝ³)) : IsRupert V := by
  obtain ⟨s, hs, hs1⟩ := (((eventually_all_finset V).2 h).and self_mem_nhdsWithin).exists
  refine isRupert_of_enlarged he hf hV hs1 (screen f p - s • screen e o) fun v hv => ⟨_, hs v hv, ?_⟩
  ext i
  simp only [screen_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right, inner_sub_right,
    inner_smul_right]
  fin_cases i
  · simp [hf.1, inner_01 hf]; ring
  · simp [hf.1, inner_10 hf]; ring

/-- A strict linear inequality at `s = 1` holds for all `s` near 1. -/
theorem near_one {a b a' b' : ℝ} (h : a * 1 + b < a' * 1 + b') : ∀ᶠ s : ℝ in 𝓝[>] 1, a * s + b < a' * s + b' := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h

end EdgeOnSection

namespace MinimalityExtra

open EdgeOnSection SectionShadow

/-- Proof of `ShadowInQuadrilateralSectionIsRupert`. -/
theorem shadowInQuadrilateralSectionIsRupert : ShadowInQuadrilateralSectionIsRupert := by
  intro V e f o p c x₀ x₁ y₀ y₁ he hf hV hc h1 h2 h3 h4 h
  refine isRupert_of_eventually he hf hV o p fun v hv => ?_
  obtain ⟨k0, kl, kr, kt⟩ := h v hv
  set X := ⟪e 0, v - o⟫
  set Y := ⟪e 1, v - o⟫
  filter_upwards [self_mem_nhdsWithin,
    near_one (a := x₀ * Y) (b := 0) (a' := x₁ * X) (b' := 0) (by linarith),
    near_one (a := y₁ * X) (b := -(y₁ * c)) (a' := (y₀ - c) * Y) (b' := 0) (by linarith),
    near_one (a := (y₀ - x₀) * Y) (b := -((y₀ - x₀) * x₁)) (a' := (y₁ - x₁) * X) (b' := -((y₁ - x₁) * x₀)) (by linarith)]
    with s hs kl kr kt
  have hs0 : (0 : ℝ) ≤ s := by have : (1 : ℝ) < s := hs; linarith
  exact mem_of_sides (convex_convexHull ℝ _) hc h1 h2 h3 h4 (mul_nonneg hs0 k0) (by linarith) (by linarith) (by linarith)

end MinimalityExtra

namespace EdgeOnSection

open MinimalityExtra.SectionShadow

/-- One number `t` between finitely many lower and upper bounds. -/
theorem exists_shift {V : Finset ℝ³} {L U : ℝ³ → ℝ} (h : ∀ v ∈ V, ∀ w ∈ V, L v < U w) :
    ∃ t, ∀ v ∈ V, L v < t ∧ t < U v := by
  classical
  obtain ⟨t, h1, h2⟩ := Order.exists_between_finsets (V.image L) (V.image U) (by simpa using h)
  exact ⟨t, fun v hv => ⟨h1 _ (mem_image_of_mem _ hv), h2 _ (mem_image_of_mem _ hv)⟩⟩

/-- Moving the point `o` along `e 0` shifts the first coordinate only. -/
theorem shift_coord {e : Fin 2 → ℝ³} (he : Orthonormal ℝ e) (o v : ℝ³) (t : ℝ) :
    ⟪e 0, v - (o - t • e 0)⟫ = t + ⟪e 0, v - o⟫ ∧ ⟪e 1, v - (o - t • e 0)⟫ = ⟪e 1, v - o⟫ := by
  rw [show v - (o - t • e 0) = t • e 0 + (v - o) by abel, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_self_one he, inner_10 he]
  constructor <;> ring

end EdgeOnSection

namespace MinimalityExtra

open EdgeOnSection SectionShadow

/-- Proof of `EdgeLongerThanShadowIsRupert`. -/
theorem edgeLongerThanShadowIsRupert : EdgeLongerThanShadowIsRupert := by
  intro V e f o p c h x₀ y₀ he hf hV h1 h2 h3 h4 hd hw
  obtain ⟨t, ht⟩ := exists_shift (V := V) (L := fun v => x₀ / h * ⟪e 1, v - o⟫ - ⟪e 0, v - o⟫)
    (U := fun w => c - (c - y₀) / h * ⟪e 1, w - o⟫ - ⟪e 0, w - o⟫) (fun v hv w hw' => by
      have := hw v hv w hw'
      rw [show w - v = (w - o) - (v - o) by abel, inner_sub_right] at this
      linarith)
  refine isRupert_of_eventually he hf hV (o - t • e 0) p fun v hv => ?_
  obtain ⟨k0, k1⟩ := hd v hv
  obtain ⟨kl, kr⟩ := ht v hv
  obtain ⟨s0, s1⟩ := shift_coord he o v t
  rw [s0, s1]
  set X := ⟪e 0, v - o⟫
  set Y := ⟪e 1, v - o⟫
  filter_upwards [self_mem_nhdsWithin,
    near_one (a := Y) (b := 0) (a' := 0) (b' := h) (by linarith),
    near_one (a := x₀ / h * Y) (b := 0) (a' := t + X) (b' := 0) (by linarith),
    near_one (a := t + X) (b := 0) (a' := -((c - y₀) / h * Y)) (b' := c) (by linarith)] with s hs kt kl kr
  have hs0 : (0 : ℝ) ≤ s := by have : (1 : ℝ) < s := hs; linarith only [this]
  exact mem_of_level (convex_convexHull ℝ _) h1 h2 h3 h4 (mul_nonneg hs0 k0) (by linarith only [kt]) (by linarith only [kl]) (by linarith)

/-- The general case with `t` eliminated, if `y` is farther from the edge than `x`: two inequalities for each pair of points. -/
theorem isRupert_of_edge_two_bounds {V : Finset ℝ³} {e f : Fin 2 → ℝ³} {o p : ℝ³} {c x₀ x₁ y₀ y₁ : ℝ} (he : Orthonormal ℝ e)
    (hf : Orthonormal ℝ f) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hc : 0 ≤ c) (hx : 0 < x₁) (hxy : x₁ < y₁)
    (h1 : p ∈ convexHull ℝ (V : Set ℝ³)) (h2 : p + c • f 0 ∈ convexHull ℝ (V : Set ℝ³))
    (h3 : p + x₀ • f 0 + x₁ • f 1 ∈ convexHull ℝ (V : Set ℝ³)) (h4 : p + y₀ • f 0 + y₁ • f 1 ∈ convexHull ℝ (V : Set ℝ³))
    (h0 : ∀ v ∈ V, 0 ≤ ⟪e 1, v - o⟫)
    (hw : ∀ v ∈ V, ∀ w ∈ V,
      ⟪e 0, w - v⟫ + x₀ / x₁ * ⟪e 1, v - o⟫ + (c - y₀) / y₁ * ⟪e 1, w - o⟫ < c ∧
      ⟪e 0, w - v⟫ + x₀ + (y₀ - x₀) / (y₁ - x₁) * (⟪e 1, v - o⟫ - x₁) + (c - y₀) / y₁ * ⟪e 1, w - o⟫ < c) : IsRupert V := by
  obtain ⟨t, ht⟩ := exists_shift (V := V)
    (L := fun v => max (x₀ / x₁ * ⟪e 1, v - o⟫) (x₀ + (y₀ - x₀) / (y₁ - x₁) * (⟪e 1, v - o⟫ - x₁)) - ⟪e 0, v - o⟫)
    (U := fun w => c - (c - y₀) / y₁ * ⟪e 1, w - o⟫ - ⟪e 0, w - o⟫) (fun v hv w hw' => by
      have := hw v hv w hw'
      rw [show w - v = (w - o) - (v - o) by abel, inner_sub_right] at this
      rw [sub_lt_iff_lt_add]
      exact max_lt (by linarith only [this]) (by linarith))
  refine shadowInQuadrilateralSectionIsRupert V e f (o - t • e 0) p c x₀ x₁ y₀ y₁ he hf hV hc h1 h2 h3 h4 fun v hv => ?_
  obtain ⟨kl, kr⟩ := ht v hv
  obtain ⟨s0, s1⟩ := shift_coord he o v t
  rw [s0, s1]
  set X := ⟪e 0, v - o⟫
  set Y := ⟪e 1, v - o⟫
  rw [sub_lt_iff_lt_add, max_lt_iff] at kl
  have hy : 0 < y₁ := hx.trans hxy
  have hd : 0 < y₁ - x₁ := sub_pos.2 hxy
  refine ⟨h0 v hv, ?_, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left kl.1 hx
    rwa [show x₁ * (x₀ / x₁ * Y) = x₀ * Y by field_simp] at this
  · have := mul_lt_mul_of_pos_left (show t + X - c < -((c - y₀) / y₁ * Y) by linarith) hy
    rwa [show y₁ * -((c - y₀) / y₁ * Y) = (y₀ - c) * Y by field_simp; ring] at this
  · have := mul_lt_mul_of_pos_left (show (y₀ - x₀) / (y₁ - x₁) * (Y - x₁) < t + X - x₀ by linarith) hd
    rwa [show (y₁ - x₁) * ((y₀ - x₀) / (y₁ - x₁) * (Y - x₁)) = (y₀ - x₀) * (Y - x₁) by field_simp] at this

end MinimalityExtra

namespace EdgeOnSection

/-! ### An example -/

/-- A solid with 7 vertices close to a box with the edges 22, 27, 30. -/
noncomputable def exV : Finset ℝ³ :=
  {!₂[22, 0, 30], !₂[0, 0, 0], !₂[0, 27, 30], !₂[18, 24, 2], !₂[0, 0, 30], !₂[20, 25, 27], !₂[18, 5, 5]}

theorem ex_card : exV.card = 7 := by
  have h : ∀ a b c a' b' c' : ℝ, (!₂[a, b, c] : ℝ³) = !₂[a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c'
    refine ⟨fun h => ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h⟩, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩; rfl
  unfold exV
  repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, h]; norm_num)]
  rfl

theorem ex_solid : (interior (convexHull ℝ (exV : Set ℝ³))).Nonempty := by
  have h : AffineIndependent ℝ ![(!₂[0, 0, 0] : ℝ³), !₂[22, 0, 30], !₂[0, 27, 30], !₂[0, 0, 30]] := by
    apply Noperts.affineIndependent_of_det3_ne_zero
    simp [Noperts.det3, Matrix.det_fin_three]
  have h2 := (interior_convexHull_nonempty_iff_affineSpan_eq_top (s := Set.range ![(!₂[0, 0, 0] : ℝ³), !₂[22, 0, 30],
    !₂[0, 27, 30], !₂[0, 0, 30]])).2 (h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp))
  refine h2.mono (interior_mono (convexHull_mono ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [exV]

/-- The axes of the shadow: Look along the edge from `(0, 0, 0)` to `(0, 0, 30)`. -/
theorem ex_e : Orthonormal ℝ ![(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0]] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The axes of the section: the direction of the same edge, and the direction to the side of the vertex `(18, 24, 2)`. -/
theorem ex_f : Orthonormal ℝ ![(!₂[0, 0, 1] : ℝ³), !₂[3 / 5, 4 / 5, 0]] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem ex_corner : (!₂[18, 24, 273 / 10] : ℝ³) ∈ convexHull ℝ (exV : Set ℝ³) := by
  have hc := convex_convexHull ℝ (exV : Set ℝ³)
  have m : ∀ v ∈ exV, v ∈ convexHull ℝ (exV : Set ℝ³) := fun v hv => subset_convexHull ℝ _ hv
  have h := hc.sum_mem (t := Finset.univ) (w := ![2 / 45, 1 / 18, 9 / 10])
    (z := ![!₂[0, 0, 30], !₂[0, 27, 30], !₂[20, 25, 27]]) (by intro i _; fin_cases i <;> simp <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) (by intro i _; fin_cases i <;> exact m _ (by simp [exV]))
  convert h using 1
  ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

theorem ex_coord (v w : ℝ³) : ⟪(![(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0]] : Fin 2 → ℝ³) 0, w - v⟫ = w 0 - v 0 ∧
    ⟪(![(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0]] : Fin 2 → ℝ³) 1, w - v⟫ = w 1 - v 1 := by
  constructor <;> simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem ex_bounds {v : ℝ³} (hv : v ∈ exV) : 0 ≤ v 0 ∧ v 0 ≤ 22 ∧ 0 ≤ v 1 ∧ v 1 ≤ 27 := by
  simp only [exV, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> norm_num

/-- **An integer solid with 7 vertices to which the theorem applies.** The edge has the length 30, and the shadow is in a rectangle with
the sides 22 (along the edge) and 27. The opposite side of the quadrilateral goes from `(18, 24, 2)` to `(18, 24, 27.3)`, at the
distance 30. -/
theorem edgeMap_example : exV.card = 7 ∧ IsRupert exV := by
  have m : ∀ v ∈ exV, v ∈ convexHull ℝ (exV : Set ℝ³) := fun v hv => subset_convexHull ℝ _ hv
  refine ⟨ex_card, MinimalityExtra.edgeLongerThanShadowIsRupert exV _ _ 0 0 30 30 2 (273 / 10) ex_e ex_f ex_solid ?_ ?_ ?_ ?_ ?_ ?_⟩
  · convert m !₂[0, 0, 0] (by simp [exV]) using 1
    ext i; fin_cases i <;> simp
  · convert m !₂[0, 0, 30] (by simp [exV]) using 1
    ext i; fin_cases i <;> simp
  · convert m !₂[18, 24, 2] (by simp [exV]) using 1
    ext i; fin_cases i <;> simp <;> norm_num
  · convert ex_corner using 1
    ext i; fin_cases i <;> simp <;> norm_num
  · intro v hv
    obtain ⟨-, -, h2, h3⟩ := ex_bounds hv
    rw [(ex_coord 0 v).2]
    simp only [PiLp.zero_apply]
    constructor <;> linarith
  · intro v hv w hw
    obtain ⟨h0, h1, h2, h3⟩ := ex_bounds hv
    obtain ⟨k0, k1, k2, k3⟩ := ex_bounds hw
    rw [(ex_coord v w).1, (ex_coord 0 v).2, (ex_coord 0 w).2]
    simp only [PiLp.zero_apply]
    linarith

end EdgeOnSection
