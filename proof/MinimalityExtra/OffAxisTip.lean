module

public import MinimalityExtra.ContactMirror
public import MinimalityExtra.TwoShears
public import MinimalityExtra.EdgeWall
public import MinimalityExtra.RightAngledComparison

/-!
# A tip off the axis

The six vertices are the unit vectors `e₀`, `e₁`, `e₂` and the points `(d, x, x)`, `(x, d, x)`, `(x, x, d)`. The tip `T` is a point of the tetrahedron with the corners `0`, `e₀`, `e₁`, `e₂`. The view is `(2 b, -1, -1)`, tilted a little.

- `X`, `Y`: the screen coordinates. `under_of_screen`: a point is strictly inside the shadow if its screen coordinates are a combination with positive coefficients.
- `under_trapezoid`: the shadow of the six vertices contains the trapezoid with the corners `e₁`, `e₂`, `(x, x, d)`, `(x, d, x)`.
- `six`: after a small tilt, one motion moves all six vertices strictly inside, except those that are strictly inside already.
- `under_exchanged`: if `T 0 < T 1`, then the mirror image of `T` in the plane between `e₀` and `e₁` is strictly inside the shadow.
- `under_tip`: a tip closer to `e₀` is itself strictly inside.
- `tipOffTheAxisIsRupert`, `tipAwayFromTheApexIsLocallyRupert`, `nopertOverSixSymmetricVerticesIsSymmetric`: the theorems.
- `tipWithSmallNegativeCoordinatesIsRupert`: the exchange also works if coordinates of `T` are negative, within explicit
  bounds.
- `nopertOverSixSymmetricVerticesHasItsTipOnTheAxis`: for a solid with the ten faces and positive normals of the type of the
  Septopert, these bounds hold if one coordinate of the tip is negative.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra.OffAxisTip

open ContactPassage

/-! ## The screen -/

/-- The first screen coordinate of the view `(2 b, -1, -1)`. -/
def X (b : ℝ) (v : ℝ³) : ℝ := v 0 + b * (v 1 + v 2)

/-- The second screen coordinate. -/
def Y (v : ℝ³) : ℝ := v 2 - v 1

/-- The view, tilted by `e`. -/
noncomputable def view (b e : ℝ) : ℝ³ := !₂[2 * b, -1, -1] + (e * (1 + 2 * b ^ 2)) • !₂[0, 1, -1]

variable {b : ℝ} {V : Finset ℝ³}

theorem view_ne_zero (hb : 0 < b) (e : ℝ) : view b e ≠ 0 := fun h => by
  have := congrArg (fun v : ℝ³ => v 0) h
  simp [view] at this
  exact hb.ne' this

/-- Two points with the same screen coordinates differ by a multiple of the view. -/
theorem same (hb : 0 < b) {u v : ℝ³} (hX : X b u = X b v) (hY : Y u = Y v) : ∃ r : ℝ, u + r • view b 0 = v := by
  refine ⟨(v 0 - u 0) / (2 * b), ?_⟩
  have e : (v 0 - u 0) / (2 * b) * (2 * b) = v 0 - u 0 := div_mul_cancel₀ _ (by positivity)
  have e' : (v 0 - u 0) / (2 * b) = u 1 - v 1 := by
    rw [div_eq_iff (by positivity)]
    unfold X Y at *
    linear_combination -hX + b * hY
  unfold X Y at *
  ext i; fin_cases i
  · simp [view]; linarith only [e]
  · simp [view]; linarith
  · simp [view]; linarith only [hY, e']

theorem X_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (k : ι → ℝ³) : X b (∑ i ∈ s, c i • k i) = ∑ i ∈ s, c i * X b (k i) := by
  simp only [X, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 2 <;> exact sum_congr rfl fun i _ => by ring

theorem Y_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (k : ι → ℝ³) : Y (∑ i ∈ s, c i • k i) = ∑ i ∈ s, c i * Y (k i) := by
  simp only [Y, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]

/-- `under_of_combo` in screen coordinates. -/
theorem under_of_screen {ι : Type*} [Fintype ι] (hb : 0 < b) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {k : ι → ℝ³} (hk : ∀ i, k i ∈ V) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hc1 : ∑ i, c i = 1) {y : ℝ³} (hX : X b y = ∑ i, c i * X b (k i)) (hY : Y y = ∑ i, c i * Y (k i))
    (ha : ∀ z : ℝ³, ∃ a : ι → ℝ, ∑ i, a i = 1 ∧ X b z = ∑ i, a i * X b (k i) ∧ Y z = ∑ i, a i * Y (k i)) : Under V (view b 0) y := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨a, ha1, h1, h2⟩ := ha z
  obtain ⟨r, hr⟩ := same hb (h1.trans (X_sum _ _ _).symm) (h2.trans (Y_sum _ _ _).symm)
  obtain ⟨s, hs⟩ := same hb (hX.trans (X_sum _ _ _).symm) (hY.trans (Y_sum _ _ _).symm)
  exact under_of_combo (fun i => subset_convexHull ℝ _ (hk i)) hc hc1 ha1 hz hr hs

/-- Every point of the screen is an affine combination of the shadows of the unit vectors. -/
theorem unit_coords (h1 : b < 1 / 2) (z : ℝ³) : ∃ a0 a1 a2 : ℝ, a0 + a1 + a2 = 1 ∧ X b z = a0 + a1 * b + a2 * b ∧ Y z = -a1 + a2 ∧
    a0 = z 0 - (1 - z 0 - z 1 - z 2) * (b / (1 - b)) ∧ a1 = z 1 + (1 - z 0 - z 1 - z 2) * (1 / (2 * (1 - b))) ∧ a2 = z 2 + (1 - z 0 - z 1 - z 2) * (1 / (2 * (1 - b))) := by
  have : 1 - b ≠ 0 := by linarith
  refine ⟨_, _, _, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · field_simp; ring
  · unfold X; field_simp; ring
  · unfold Y; ring

/-- A combination with positive coefficients of the three unit vectors is strictly inside. -/
theorem under_triangle (hb : 0 < b) (h1 : b < 1 / 2) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v0 : !₂[1, 0, 0] ∈ V) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V)
    {y : ℝ³} {c0 c1 c2 : ℝ} (h0 : 0 < c0) (h1' : 0 < c1) (h2 : 0 < c2) (hc : c0 + c1 + c2 = 1) (hX : X b y = c0 + c1 * b + c2 * b) (hY : Y y = -c1 + c2) : Under V (view b 0) y := by
  refine under_of_screen (k := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]) (c := ![c0, c1, c2]) hb hV ?_ ?_ ?_ ?_ ?_ fun z => ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_three] using hc
  · rw [hX]; simp [Fin.sum_univ_three, X]
  · rw [hY]; simp [Fin.sum_univ_three, Y]
  · obtain ⟨a0, a1, a2, e, eX, eY, -⟩ := unit_coords h1 z
    refine ⟨![a0, a1, a2], ?_, ?_, ?_⟩
    · simpa [Fin.sum_univ_three] using e
    · rw [eX]; simp [Fin.sum_univ_three, X]
    · rw [eY]; simp [Fin.sum_univ_three, Y]

/-- The shadows of two unit vectors and two opposite points are the corners of a trapezoid. -/
theorem under_trapezoid {d x P s : ℝ} (hb : 0 < b) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V)
    (v4 : !₂[x, d, x] ∈ V) (v5 : !₂[x, x, d] ∈ V) (hP : P = x + b * (d + x) - b) (P0 : 0 < P) {y : ℝ³} (s0 : 0 < s) (s1 : s < 1)
    (hX : X b y = b + s * P) (hY1 : Y y < 1 - (1 - (x - d)) * s) (hY2 : -(1 - (1 - (x - d)) * s) < Y y) : Under V (view b 0) y := by
  set H := 1 - (1 - (x - d)) * s with hH
  have H0 : 0 < H := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = Y y / H := ⟨_, rfl⟩
  have et : Y y = t * H := by rw [ht, div_mul_cancel₀ _ H0.ne']
  have t1 : t < 1 := by rw [ht, div_lt_one H0]; exact hY1
  have t2 : -1 < t := by rw [ht, lt_div_iff₀ H0]; linarith
  refine under_of_screen (k := ![!₂[0, 1, 0], !₂[0, 0, 1], !₂[x, x, d], !₂[x, d, x]]) (c := ![(1 - s) * (1 - t) / 2, (1 - s) * (1 + t) / 2, s * (1 - t) / 2, s * (1 + t) / 2]) hb hV ?_ ?_ ?_ ?_ ?_ fun z => ?_
  · intro i; fin_cases i <;> assumption
  · have a1 : 0 < 1 - s := by linarith
    have a2 : 0 < 1 - t := by linarith
    have a3 : 0 < 1 + t := by linarith
    intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_four]; ring
  · rw [hX, hP]; simp [Fin.sum_univ_four, X]; ring
  · rw [et, hH]; simp [Fin.sum_univ_four, Y]; ring
  · obtain ⟨r, hr⟩ : ∃ r, r = (X b z - b) / P := ⟨_, rfl⟩
    have er : X b z = b + r * P := by rw [hr, div_mul_cancel₀ _ P0.ne']; ring
    refine ⟨![(1 - r - (Y z - r * (x - d))) / 2, (1 - r + (Y z - r * (x - d))) / 2, 0, r], ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_four]; ring
    · rw [er, hP]; simp [Fin.sum_univ_four, X]; ring
    · simp [Fin.sum_univ_four]; simp only [Y]; simp; ring

/-! ## The motion of the six vertices -/

/-- The velocity of the motion that opens the six vertices, at the view tilted by `e`. -/
noncomputable def vel (b c h e : ℝ) (y : ℝ³) : ℝ³ := cross !₂[-c, 1 - c * b, -1 - c * b] y + (!₂[-1, -c / 2, c / 2] + (e * h) • !₂[1, 0, 0])

theorem X_step (l c h : ℝ) (y : ℝ³) : X b (y + l • vel b c h 0 y) = X b y - l * (1 + (2 * b * y 0 - y 1 - y 2)) := by
  simp [X, vel, cross]; ring

theorem Y_step (l c h : ℝ) (y : ℝ³) : Y (y + l • vel b c h 0 y) = Y y + l * c * (1 + (2 * b * y 0 - y 1 - y 2)) := by
  simp [Y, vel, cross]; ring

theorem tendsto_view (b : ℝ) : Tendsto (view b) (𝓝[>] 0) (𝓝 (view b 0)) := by
  have : Continuous (view b) := by unfold view; fun_prop
  exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_step (b l c h : ℝ) (y : ℝ³) : Tendsto (fun e => y + l • vel b c h e y) (𝓝[>] 0) (𝓝 (y + l • vel b c h 0 y)) := by
  have : Continuous (fun e => y + l • vel b c h e y) := by unfold vel; fun_prop
  exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The motion at the second unit vector: Up to a multiple of the view it is `e` times a fixed vector. -/
theorem step_one (b l c h e : ℝ) : !₂[0, 1, 0] + l • vel b c h e !₂[0, 1, 0] =
    ((1 - l * e) • !₂[0, 1, 0] + (l * e) • (!₂[0, 1, 0] + !₂[h, -(c * (1 + 2 * b ^ 2)) / 2, c * (1 + 2 * b ^ 2) / 2])) + (l * c / 2) • view b e := by
  ext i; fin_cases i <;> simp [vel, view, cross] <;> ring

theorem step_two (b l c h e : ℝ) : !₂[0, 0, 1] + l • vel b c h e !₂[0, 0, 1] =
    ((1 - l * e) • !₂[0, 0, 1] + (l * e) • (!₂[0, 0, 1] + !₂[h, c * (1 + 2 * b ^ 2) / 2, -(c * (1 + 2 * b ^ 2)) / 2])) + (-(l * c / 2)) • view b e := by
  ext i; fin_cases i <;> simp [vel, view, cross] <;> ring

theorem _root_.MinimalityExtra.ContactPassage.Under.unshift {w y : ℝ³} (h : Under V w y) (r : ℝ) : Under V w (y + r • w) := by
  refine Under.shift (r := -r) ?_
  rwa [neg_smul, add_neg_cancel_right]

/-- The velocity as a rotation and a translation. -/
theorem step_eq (b c h e l : ℝ) (y : ℝ³) : y + (cross (l • !₂[-c, 1 - c * b, -1 - c * b]) y + l • (!₂[-1, -c / 2, c / 2] + (e * h) • !₂[1, 0, 0])) = y + l • vel b c h e y := by
  ext i; fin_cases i <;> simp [vel, cross] <;> ring

/-- The opposite point of the first unit vector is hidden. -/
theorem under_opposite {d x P : ℝ} (hb : 0 < b) (hdx : d < x) (hq : 0 < d + 2 * b * x - b) (hP : P = x + b * (d + x) - b) (hqP : d + 2 * b * x - b < P)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V) (v4 : !₂[x, d, x] ∈ V) (v5 : !₂[x, x, d] ∈ V) :
    Under V (view b 0) !₂[d, x, x] := by
  have P0 : 0 < P := hq.trans hqP
  have s0 := div_pos hq P0
  have s1 := (div_lt_one P0).2 hqP
  have k : (1 - (x - d)) * ((d + 2 * b * x - b) / P) < 1 := by nlinarith only [hdx, s0, s1]
  refine under_trapezoid (s := (d + 2 * b * x - b) / P) hb hV v1 v2 v4 v5 hP P0 s0 s1 ?_ ?_ ?_
  · rw [div_mul_cancel₀ _ P0.ne']; simp [X]; ring
  all_goals
    rw [show Y !₂[d, x, x] = 0 by simp [Y]]
    linarith only [k]

/-- The other two opposite points are the left ends of a step to the inside. -/
theorem under_outer {d x P c l h : ℝ} (hb : 0 < b) (hdx : d < x) (hm : 0 < 1 + 2 * b * x - d - x) (hP : P = x + b * (d + x) - b) (P0 : 0 < P)
    (c0 : 0 < c) (hcP : c * P < 1 - (x - d)) (l0 : 0 < l) (hl : l * (1 + 2 * b * x - d - x) < P)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V) (v4 : !₂[x, d, x] ∈ V) (v5 : !₂[x, x, d] ∈ V) :
    Under V (view b 0) (!₂[x, d, x] + l • vel b c h 0 !₂[x, d, x]) ∧ Under V (view b 0) (!₂[x, x, d] + l • vel b c h 0 !₂[x, x, d]) := by
  obtain ⟨M, hM⟩ : ∃ M, M = l * (1 + 2 * b * x - d - x) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact mul_pos l0 hm
  rw [← hM] at hl
  obtain ⟨g, hg⟩ : ∃ g, g = M / P := ⟨_, rfl⟩
  have eg : g * P = M := by rw [hg, div_mul_cancel₀ _ P0.ne']
  have g0 : 0 < g := by rw [hg]; exact div_pos M0 P0
  have g1 : g < 1 := by rw [hg]; exact (div_lt_one P0).2 hl
  have k : c * M < (1 - (x - d)) * g := by rw [← eg]; linarith only [mul_pos g0 (sub_pos.2 hcP)]
  have k0 : 0 < c * M := mul_pos c0 M0
  have k1 : (1 - (x - d)) * g < 1 - (x - d) := by nlinarith only [c0, hcP, hl, eg, g1]
  constructor
  · have eY : Y (!₂[x, d, x] + l • vel b c h 0 !₂[x, d, x]) = x - d + c * M := by rw [Y_step, hM]; simp [Y]; ring
    refine under_trapezoid (s := 1 - g) hb hV v1 v2 v4 v5 hP P0 (by linarith) (by linarith only [g0]) ?_ ?_ ?_
    · rw [X_step, sub_mul, eg, hM, hP]; simp [X]; ring
    all_goals rw [eY]; linarith only [k, hdx, k0]
  · have eY : Y (!₂[x, x, d] + l • vel b c h 0 !₂[x, x, d]) = d - x + c * M := by rw [Y_step, hM]; simp [Y]; ring
    refine under_trapezoid (s := 1 - g) hb hV v1 v2 v4 v5 hP P0 (by linarith) (by linarith) ?_ ?_ ?_
    · rw [X_step, sub_mul, eg, hM, hP]; simp [X]; ring
    all_goals rw [eY]; linarith only [hdx, k, k0]

/-- The first unit vector moves inward, also if it is a corner. -/
theorem under_first {c l h : ℝ} (hb : 0 < b) (hb1 : b < 1 / 2) (c0 : 0 < c) (c1 : c < 1) (l0 : 0 < l) (l1 : 2 * l < 1 - b)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v0 : !₂[1, 0, 0] ∈ V) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V) :
    Under V (view b 0) (!₂[1, 0, 0] + l • vel b c h 0 !₂[1, 0, 0]) := by
  have b1 : 0 < 1 - b := by linarith
  have k0 : 0 < l * (1 + 2 * b) := by positivity
  have k1 : l * (1 + 2 * b) / (1 - b) < 1 := (div_lt_one b1).2 (by nlinarith only [hb, hb1, l1])
  have k2 : l * (1 + 2 * b) * c < l * (1 + 2 * b) / (1 - b) := by
    rw [lt_div_iff₀ b1]; linarith only [mul_pos k0 (show 0 < 1 - c * (1 - b) by nlinarith only [hb, c0, c1])]
  have k3 : 0 < l * (1 + 2 * b) * c := by positivity
  refine under_triangle (c0 := 1 - l * (1 + 2 * b) / (1 - b)) (c1 := (l * (1 + 2 * b) / (1 - b) - l * (1 + 2 * b) * c) / 2) (c2 := (l * (1 + 2 * b) / (1 - b) + l * (1 + 2 * b) * c) / 2)
    hb hb1 hV v0 v1 v2 (by linarith) (by linarith) (by linarith) (by ring) ?_ ?_
  · rw [X_step]; simp [X]; field_simp; ring
  · rw [Y_step]; simp [Y]; ring

/-- The velocities at the two unit vectors at equal depth, divided by the tilt. -/
theorem under_pair {d x P c : ℝ} (hb : 0 < b) (hb1 : b < 1 / 2) (hdx : d < x) (hP : P = x + b * (d + x) - b) (P0 : 0 < P) (c0 : 0 < c) (c1 : c < 1 / 2)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V) (v4 : !₂[x, d, x] ∈ V) (v5 : !₂[x, x, d] ∈ V) :
    Under V (view b 0) (!₂[0, 1, 0] + !₂[c * P / 2, -(c * (1 + 2 * b ^ 2)) / 2, c * (1 + 2 * b ^ 2) / 2]) ∧
      Under V (view b 0) (!₂[0, 0, 1] + !₂[c * P / 2, c * (1 + 2 * b ^ 2) / 2, -(c * (1 + 2 * b ^ 2)) / 2]) := by
  have b2 : b ^ 2 < 1 / 4 := by nlinarith
  have bb : 0 < b ^ 2 := by positivity
  have hca : c * (1 + 2 * b ^ 2) < 3 / 4 := by nlinarith only [c1, b2]
  have hca' : (1 - (x - d)) * (c / 2) < c * (1 + 2 * b ^ 2) := by linarith only [c0, mul_pos c0 bb, mul_pos c0 (sub_pos.2 hdx)]
  have hc4 : (1 - (x - d)) * (c / 2) < 1 / 4 := by linarith only [c1, mul_pos c0 (sub_pos.2 hdx)]
  constructor
  all_goals
    refine under_trapezoid (s := c / 2) hb hV v1 v2 v4 v5 hP P0 (by linarith only [c0]) (by linarith only [c1, b2, bb]) ?_ ?_ ?_
    · simp [X]; ring
    all_goals simp [Y]; linarith

/-- **The six vertices have an inward motion.** -/
theorem six {d x : ℝ} (hb : 0 < b) (hb1 : b < 1 / 2) (hdx : d < x) (hxd : x < 1 + d) (hm : 0 < 1 + 2 * b * x - d - x) (hq : 0 < d + 2 * b * x - b)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v0 : !₂[1, 0, 0] ∈ V) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V)
    (v4 : !₂[x, d, x] ∈ V) (v5 : !₂[x, x, d] ∈ V) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ ω τ : ℝ³, ∀ y ∈ ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d]} : Finset ℝ³),
      Under V (view b e) y ∨ Under V (view b e) (y + (cross ω y + τ)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = x + b * (d + x) - b := ⟨_, rfl⟩
  have hPq : (d + 2 * b * x - b) + (x - d) * (1 - b) = P := by rw [hP]; ring
  have hr : 0 < (x - d) * (1 - b) := mul_pos (by linarith only [hdx]) (by linarith)
  have P0 : 0 < P := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - (x - d)) / (2 * (1 + P)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact div_pos (by linarith only [hxd]) (by linarith only [hb, hb1, hq, hP, hr])
  have hcP : c * (2 * (1 + P)) = 1 - (x - d) := by rw [hc, div_mul_cancel₀]; positivity
  have cP0 : 0 < c * P := mul_pos c0 P0
  have c1 : c < 1 / 2 := by linarith only [hdx, hcP, cP0]
  obtain ⟨l, l0, l1, l2⟩ : ∃ l : ℝ, 0 < l ∧ 2 * l < 1 - b ∧ l * (1 + 2 * b * x - d - x) < P := by
    obtain ⟨m, m0, m1⟩ := exists_between (lt_min (show 0 < (1 - b) / 2 by linarith only [hb1]) (div_pos P0 hm))
    exact ⟨m, m0, by linarith only [m1, min_le_left ((1 - b) / 2) (P / (1 + 2 * b * x - d - x))],
      (lt_div_iff₀ hm).1 (m1.trans_le (min_le_right _ _))⟩
  have u3 := under_opposite hb hdx hq hP (by linarith only [hP, hr]) hV v1 v2 v4 v5
  obtain ⟨u4, u5⟩ := under_outer (h := c * P / 2) hb hdx hm hP P0 c0 (by linarith) l0 l2 hV v1 v2 v4 v5
  have u0 := under_first (h := c * P / 2) hb hb1 c0 (by linarith) l0 l1 hV v0 v1 v2
  obtain ⟨u1, u2⟩ := under_pair hb hb1 hdx hP P0 c0 c1 hV v1 v2 v4 v5
  have tv := tendsto_view b
  filter_upwards [u3.eventually tv tendsto_const_nhds, u4.eventually tv (tendsto_step b l c _ _), u5.eventually tv (tendsto_step b l c _ _), u0.eventually tv (tendsto_step b l c _ _),
    u1.eventually tv tendsto_const_nhds, u2.eventually tv tendsto_const_nhds, Ioo_mem_nhdsGT one_pos] with e w3 w4 w5 w0 w1 w2 he
  have le0 : 0 < l * e := mul_pos l0 he.1
  have le1 : l * e ≤ 1 := by nlinarith only [hb, hdx, c0, hcP, cP0, l0, l1, le0, he.2]
  refine ⟨l • !₂[-c, 1 - c * b, -1 - c * b], l • (!₂[-1, -c / 2, c / 2] + (e * (c * P / 2)) • !₂[1, 0, 0]), ?_⟩
  simp only [step_eq, forall_mem_insert, mem_singleton, forall_eq]
  refine ⟨.inr w0, .inr ?_, .inr ?_, .inl w3, .inr w4, .inr w5⟩
  · rw [step_one]; exact (w1.combo (subset_convexHull ℝ _ v1) le0 le1).unshift _
  · rw [step_two]; exact (w2.combo (subset_convexHull ℝ _ v2) le0 le1).unshift _

/-! ## The tip -/

/-- **The exchanged tip is strictly inside.** -/
theorem under_exchanged (hb : 0 < b) (h1 : b < 1 / 2) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v0 : !₂[1, 0, 0] ∈ V) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V)
    {T : ℝ³} (hT : T ∈ V) (hs : T 0 + T 1 + T 2 < 1) (hi : 0 < 2 * (1 - b) * T 0 + (1 - T 0 - T 1 - T 2))
    (hk : 0 < 2 * (1 - b) * T 2 + (1 - T 0 - T 1 - T 2)) (hij : 0 < 2 * (1 - b) * (T 0 + T 1) + (1 - 2 * b) * (1 - T 0 - T 1 - T 2))
    (h01 : T 0 < T 1) : Under V (view b 0) !₂[T 1, T 0, T 2] := by
  have b1 : 0 < 1 - b := by linarith
  obtain ⟨a0, a1, a2, e, eX, eY, e0, e1, e2⟩ := unit_coords h1 T
  obtain ⟨n, hn⟩ : ∃ n, n = (1 - T 0 - T 1 - T 2) * (1 / (2 * (1 - b))) := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; exact mul_pos (by linarith only [hs]) (by positivity)
  have ek : (1 - T 0 - T 1 - T 2) * (b / (1 - b)) = 2 * b * n := by rw [hn]; field_simp
  rw [ek] at e0
  rw [← hn] at e1 e2
  have en : n * (2 * (1 - b)) = 1 - T 0 - T 1 - T 2 := by rw [hn]; field_simp
  have t0 : 0 < T 0 + n := by
    refine pos_of_mul_pos_left (b := 2 * (1 - b)) ?_ (by linarith)
    linear_combination hi - en
  have t2 : 0 < T 2 + n := by
    refine pos_of_mul_pos_left (b := 2 * (1 - b)) ?_ (by linarith)
    linear_combination hk - en
  have t01 : 0 < T 1 + T 0 + n * (1 - 2 * b) := by
    refine pos_of_mul_pos_left (b := 2 * (1 - b)) ?_ (by linarith)
    linear_combination hij - (1 - 2 * b) * en
  have p1 : 0 < T 1 + n := by linarith only [h01, t0]
  have hU : (T 0 + n) / (T 1 + n) * (T 1 + n) = T 0 + n := div_mul_cancel₀ _ p1.ne'
  have U0 : 0 < (T 0 + n) / (T 1 + n) := div_pos t0 p1
  have U1 : (T 0 + n) / (T 1 + n) < 1 := (div_lt_one p1).2 (by linarith only [h01])
  have hR : 0 < T 1 - 2 * b * n - (T 0 + n) / (T 1 + n) * (T 0 - 2 * b * n) := by
    refine pos_of_mul_pos_left (b := T 1 + n) ?_ p1.le
    have : (T 1 - 2 * b * n - (T 0 + n) / (T 1 + n) * (T 0 - 2 * b * n)) * (T 1 + n) = (T 1 - T 0) * (T 1 + T 0 + n * (1 - 2 * b)) := by
      linear_combination (-(T 0 - 2 * b * n)) * hU
    rw [this]
    exact mul_pos (by linarith only [h01]) t01
  have ev : ∀ᶠ q in 𝓝 ((T 0 + n) / (T 1 + n)), 0 < T 1 - 2 * b * n - q * (T 0 - 2 * b * n) := by
    have : Continuous fun q : ℝ => T 1 - 2 * b * n - q * (T 0 - 2 * b * n) := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds hR)
  obtain ⟨q, q1, q2, q3⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT U0)).exists
  have q4 : q * (T 1 + n) < T 0 + n := by rwa [lt_div_iff₀ p1] at q3
  refine under_of_screen (k := ![T, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]) (c := ![q, T 1 - 2 * b * n - q * a0, T 0 + n - q * a1, T 2 + n - q * a2]) hb hV ?_ ?_ ?_ ?_ ?_ fun z => ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i
    · exact q2
    · simpa [e0] using q1
    · simpa [e1] using q4
    · have : 0 < (1 - q) * (T 2 + n) := mul_pos (by linarith only [U1, q3]) t2
      simp [e2]; linarith only [this]
  · simp [Fin.sum_univ_four]; linear_combination (1 - q) * e - e0 - e1 - e2
  · simp [Fin.sum_univ_four, eX]; simp only [X] at *; simp; ring
  · simp [Fin.sum_univ_four, eY]; simp only [Y] at *; simp; ring
  · obtain ⟨a0, a1, a2, e, eX, eY, -⟩ := unit_coords h1 z
    refine ⟨![0, a0, a1, a2], ?_, ?_, ?_⟩
    · simpa [Fin.sum_univ_four] using e
    · rw [eX]; simp [Fin.sum_univ_four, X]
    · rw [eY]; simp [Fin.sum_univ_four, Y]

/-- A tip that is closer to the first unit vector is hidden. -/
theorem under_tip (hb : 0 < b) (h1 : b < 1 / 2) (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (v0 : !₂[1, 0, 0] ∈ V) (v1 : !₂[0, 1, 0] ∈ V) (v2 : !₂[0, 0, 1] ∈ V)
    {T : ℝ³} (h0 : ∀ i, 0 ≤ T i) (hs : T 0 + T 1 + T 2 < 1) (h : b * (1 - T 0 - T 1 - T 2) < (1 - b) * T 0) : Under V (view b 0) T := by
  have b1 : 0 < 1 - b := by linarith
  obtain ⟨a0, a1, a2, e, eX, eY, e0, e1, e2⟩ := unit_coords h1 T
  have n0 : 0 < (1 - T 0 - T 1 - T 2) * (1 / (2 * (1 - b))) := mul_pos (by linarith only [hs]) (by positivity)
  refine under_triangle hb h1 hV v0 v1 v2 ?_ (by linarith only [e1, n0, h0 1]) (by linarith only [e2, n0, h0 2]) e eX eY
  rw [e0, ← mul_div_assoc, sub_pos, div_lt_iff₀ b1]
  linarith only [h]

/-! ## The solids -/

/-- Six vertices and a tip. -/
noncomputable def sol (d x : ℝ) (T : ℝ³) : Finset ℝ³ := {!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T}

theorem sol_interior (d x : ℝ) {T : ℝ³} (hs : T 0 + T 1 + T 2 < 1) : (interior (convexHull ℝ (sol d x T : Set ℝ³))).Nonempty := by
  refine ContactMirror.interior_nonempty (a := !₂[1, 0, 0]) (b := !₂[0, 1, 0]) (c := !₂[0, 0, 1]) (d := T) (by simp [sol]) (by simp [sol]) (by simp [sol]) (by simp [sol]) ?_
  have : det3 (!₂[0, 1, 0] - !₂[1, 0, 0]) (!₂[0, 0, 1] - !₂[1, 0, 0]) (T - !₂[1, 0, 0]) = T 0 + T 1 + T 2 - 1 := by
    simp [det3]; ring
  rw [this]
  linarith

theorem isometry_swap : Isometry fun y : ℝ³ => (!₂[y 1, y 0, y 2] : ℝ³) := by
  refine Isometry.of_dist_eq fun y z => ?_
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [add_comm]

/-- Exchange the first two coordinates. The coordinates of the tip can be negative: The three bounds say that the exchanged
tip is inside the shadow. -/
theorem isRupert_of_lt {d x : ℝ} {T : ℝ³} (hb : 0 < b) (hb1 : b < 1 / 2) (hdx : d < x) (hxd : x < 1 + d) (hm : 0 < 1 + 2 * b * x - d - x) (hq : 0 < d + 2 * b * x - b)
    (hs : T 0 + T 1 + T 2 < 1) (hi : 0 < 2 * (1 - b) * T 0 + (1 - T 0 - T 1 - T 2))
    (hk : 0 < 2 * (1 - b) * T 2 + (1 - T 0 - T 1 - T 2)) (hij : 0 < 2 * (1 - b) * (T 0 + T 1) + (1 - 2 * b) * (1 - T 0 - T 1 - T 2))
    (h01 : T 0 < T 1) : IsRupert (sol d x T) := by
  have hV := sol_interior d x hs
  have hT := under_exchanged hb hb1 hV (by simp [sol]) (by simp [sol]) (by simp [sol]) (by simp [sol]) hs hi hk hij h01
  obtain ⟨e, ⟨ω, τ, h⟩, h'⟩ := ((six hb hb1 hdx hxd hm hq hV (by simp [sol]) (by simp [sol]) (by simp [sol]) (by simp [sol]) (by simp [sol])).and
    (hT.eventually (tendsto_view b) tendsto_const_nhds)).exists
  have mem : ∀ y ∈ ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d]} : Finset ℝ³), y ∈ sol d x T := fun y hy => by
    simp only [sol, mem_insert, mem_singleton] at hy ⊢; clear * - hy; tauto
  refine isRupert_of_motion isometry_swap (view_ne_zero hb e) (ω := ω) (τ := τ) fun y hy => ?_
  have k : ∀ y ∈ ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d]} : Finset ℝ³),
      Under (sol d x T) (view b e) y ∨ (y ∈ convexHull ℝ (sol d x T : Set ℝ³) ∧ Under (sol d x T) (view b e) (y + (cross ω y + τ))) := fun y hy =>
    (h y hy).imp_right fun h => ⟨subset_convexHull ℝ _ (mem y hy), h⟩
  simp only [sol, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k _ (by simp)
  · exact k _ (by simp)
  · exact k _ (by simp)
  · exact k _ (by simp)
  · exact k _ (by simp)
  · exact k _ (by simp)
  · exact .inl h'

/-- `isRupert_of_lt` for a tip with coordinates that are not negative. -/
theorem isRupert_of_lt_of_nonneg {d x : ℝ} {T : ℝ³} (hb : 0 < b) (hb1 : b < 1 / 2) (hdx : d < x) (hxd : x < 1 + d) (hm : 0 < 1 + 2 * b * x - d - x) (hq : 0 < d + 2 * b * x - b)
    (h0 : ∀ i, 0 ≤ T i) (hs : T 0 + T 1 + T 2 < 1) (h01 : T 0 < T 1) : IsRupert (sol d x T) := by
  have F : 0 < 1 - T 0 - T 1 - T 2 := by linarith only [hs]
  have b1 : (0 : ℝ) < 2 * (1 - b) := by linarith only [hb1]
  have b2 : (0 : ℝ) < 1 - 2 * b := by linarith only [hb1]
  have t : 0 < T 0 + T 1 := by linarith only [h0 0, h01]
  exact isRupert_of_lt hb hb1 hdx hxd hm hq hs (by linarith only [mul_nonneg b1.le (h0 0), F])
    (by linarith only [mul_nonneg b1.le (h0 2), F]) (add_pos (mul_pos b1 t) (mul_pos b2 F)) h01

/-- Points strictly inside the shadow, in the words of `TwoShears`. -/
theorem tube {w y : ℝ³} (h : Under V w y) : y ∈ interior (TwoShears.Tube V w) := by
  obtain ⟨t, ht⟩ := h
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ TwoShears.Tube V w := fun z hz => ⟨0, by rwa [zero_smul, add_zero]⟩
  have := TwoShears.add_mem_interior (interior_mono hsub ht) (-t)
  rwa [neg_smul, add_neg_cancel_right] at this

/-- If the tip is hidden, too, then the solid is locally Rupert. -/
theorem isLocallyRupert_of_hidden {d x : ℝ} {T : ℝ³} (hb : 0 < b) (hb1 : b < 1 / 2) (hdx : d < x) (hxd : x < 1 + d) (hm : 0 < 1 + 2 * b * x - d - x) (hq : 0 < d + 2 * b * x - b)
    (h0 : ∀ i, 0 ≤ T i) (hs : T 0 + T 1 + T 2 < 1) (h : b * (1 - T 0 - T 1 - T 2) < (1 - b) * T 0) : IsLocallyRupert (sol d x T) := by
  have hV := sol_interior d x hs
  have hT := under_tip hb hb1 hV (by simp [sol]) (by simp [sol]) (by simp [sol]) h0 hs h
  obtain ⟨e, ⟨ω, τ, h⟩, h'⟩ := ((six hb hb1 hdx hxd hm hq hV (by simp [sol]) (by simp [sol]) (by simp [sol]) (by simp [sol]) (by simp [sol])).and
    (hT.eventually (tendsto_view b) tendsto_const_nhds)).exists
  have hu := view_ne_zero hb e
  have key : ∀ y ∈ sol d x T, Under (sol d x T) (view b e) y ∨ Under (sol d x T) (view b e) (y + (cross ω y + τ)) := fun y hy => by
    by_cases hyT : y = T
    · rw [hyT]; exact .inl h'
    · refine h y ?_
      simp only [sol, mem_insert, mem_singleton] at hy ⊢; clear * - hyT hy; tauto
  refine SidePlanes.isLocallyRupert_of_freeAt hu (TwoShears.freeAt_of_movesInward hu (ω := ω) (τ := τ) fun y hy => ?_)
  rcases key y hy with k | k
  · have hc : Tendsto (fun ε : ℝ => y + ε • (cross ω y + τ)) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous (fun ε : ℝ => y + ε • (cross ω y + τ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((k.eventually tendsto_const_nhds hc).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, tube h1⟩
  · exact ⟨1, one_pos, tube (by rwa [one_smul])⟩

/-! ## The third turn -/

/-- The third turn that moves the coordinates by one place. -/
def Q : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem Q_mem : Q ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Q, Matrix.det_fin_three]

theorem Q_apply (y : ℝ³) : Q.toEuclideanLin y = !₂[y 1, y 2, y 0] := by
  ext i; fin_cases i <;> simp [Q, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

theorem sol_turn (d x : ℝ) (T : ℝ³) : (sol d x T).image Q.toEuclideanLin = sol d x !₂[T 1, T 2, T 0] := by
  simp only [sol, image_insert, image_singleton, Q_apply]
  ext y
  simp
  tauto

theorem isRupert_turn {d x : ℝ} {T : ℝ³} (h : IsRupert (sol d x !₂[T 1, T 2, T 0])) : IsRupert (sol d x T) :=
  isRupert_of_isRupert_image_rotation Q Q_mem _ (by rwa [sol_turn])

theorem isLocallyRupert_turn {d x : ℝ} {T : ℝ³} (h : IsLocallyRupert (sol d x !₂[T 1, T 2, T 0])) : IsLocallyRupert (sol d x T) :=
  isLocallyRupert_of_isLocallyRupert_image_rotation Q Q_mem _ (by rwa [sol_turn])

/-! ## The theorems -/

/-- Beyond this bound the edge wall applies. -/
theorem wall_or {d x : ℝ} (h0 : 0 < d) (h1 : d < x) : x + d < x ^ 2 + 2 * d * x ∨ (d < 1 ∧ x < 1 + d) := by
  rcases lt_or_ge d 1 with a | a
  · rcases lt_or_ge x (1 + d) with c | c
    · exact .inr ⟨a, c⟩
    · left; nlinarith only [h0, h1, a, c, mul_pos h0 h0]
  · left; nlinarith

theorem exists_b {d x : ℝ} (h0 : 0 < d) (h1 : d < x) (hd : d < 1) : ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧ 0 < 1 + 2 * b * x - d - x ∧ 0 < d + 2 * b * x - b := by
  rcases lt_or_ge x (1 / 2) with a | a
  · exact ⟨d, h0, by linarith only [h1, a], by nlinarith only [h0, h1, a], by nlinarith only [h0, h1]⟩
  · have x0 : 0 < x := by linarith
    obtain ⟨b, b1, b2⟩ := exists_between (max_lt (show (0 : ℝ) < 1 / 2 by norm_num) (show (d + x - 1) / (2 * x) < 1 / 2 by rw [div_lt_iff₀ (by positivity)]; linarith))
    have b3 := (le_max_right _ _).trans_lt b1
    have b0 := (le_max_left _ _).trans_lt b1
    rw [div_lt_iff₀ (by positivity)] at b3
    exact ⟨b, b0, b2, by linarith, by nlinarith only [h0, a, b0]⟩

theorem isRupert {d x : ℝ} {T : ℝ³} (h0 : 0 < d) (h1 : d < x) (hT : ∀ i, 0 ≤ T i) (hs : T 0 + T 1 + T 2 < 1) (hne : ¬ (T 0 = T 1 ∧ T 1 = T 2)) : IsRupert (sol d x T) := by
  rcases wall_or h0 h1 with w | ⟨a, c⟩
  · exact (everyTipBeyondTheEdgeWallIsLocallyRupert d x T h0 h1 w hT hs).isRupert
  obtain ⟨b, b0, b1, hm, hq⟩ := exists_b h0 h1 a
  rcases lt_or_ge (T 0) (T 1) with k | k
  · exact isRupert_of_lt_of_nonneg b0 b1 h1 c hm hq hT hs k
  rcases lt_or_ge (T 1) (T 2) with k' | k'
  · exact isRupert_turn (isRupert_of_lt_of_nonneg b0 b1 h1 c hm hq (fun i => by fin_cases i <;> simp [hT]) (by simp; linarith only [hs])
      (by simpa using k'))
  · have k3 : T 2 < T 0 := lt_of_not_ge fun h => hne ⟨by linarith only [k, k', h], by linarith only [k, k', h]⟩
    exact isRupert_turn (isRupert_turn (isRupert_of_lt_of_nonneg b0 b1 h1 c hm hq (fun i => by fin_cases i <;> simp [hT]) (by simp; linarith) (by simpa using k3)))

theorem hidden_zero {d x : ℝ} {T : ℝ³} (h0 : 0 < d) (h1 : d < x) (hd : d < 1) (hxd : x < 1 + d) (hT : ∀ i, 0 ≤ T i) (hs : T 0 + T 1 + T 2 < 1) (hp : 0 < T 0)
    (h : (d + x - 1) * (1 - T 0 - T 1 - T 2) < (1 + x - d) * T 0) : IsLocallyRupert (sol d x T) := by
  have x0 : 0 < x := by linarith only [h0, h1]
  have cont : ∀ β : ℝ, β < 1 / 2 → 0 < d + 2 * β * x - β → β * (1 - T 0 - T 1 - T 2) < (1 - β) * T 0 →
      ∀ᶠ b in 𝓝[>] β, b < 1 / 2 ∧ 0 < d + 2 * b * x - b ∧ b * (1 - T 0 - T 1 - T 2) < (1 - b) * T 0 := fun β k1 k2 k3 => by
    refine Eventually.filter_mono nhdsWithin_le_nhds ((gt_mem_nhds k1).and (Eventually.and ?_ ?_))
    · have : Continuous fun b : ℝ => d + 2 * b * x - b := by fun_prop
      exact this.continuousAt.eventually (lt_mem_nhds k2)
    · have c1 : Continuous fun b : ℝ => b * (1 - T 0 - T 1 - T 2) := by fun_prop
      have c2 : Continuous fun b : ℝ => (1 - b) * T 0 := by fun_prop
      exact c1.continuousAt.eventually_lt c2.continuousAt k3
  rcases lt_or_ge (d + x) 1 with a | a
  · obtain ⟨b, ⟨b1, hq, k⟩, b0⟩ := ((cont 0 (by norm_num) (by linarith) (by linarith)).and self_mem_nhdsWithin).exists
    have b0 : 0 < b := b0
    exact isLocallyRupert_of_hidden b0 b1 h1 hxd (by nlinarith) hq hT hs k
  · obtain ⟨β, hβ⟩ : ∃ β, β = (d + x - 1) / (2 * x) := ⟨_, rfl⟩
    have e : β * (2 * x) = d + x - 1 := by rw [hβ, div_mul_cancel₀]; positivity
    have β0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (by linarith) (by positivity)
    have β1 : β < 1 / 2 := by rw [hβ, div_lt_iff₀ (by positivity)]; linarith only [hd]
    obtain ⟨b, ⟨b1, hq, k⟩, b0⟩ := ((cont β β1 (by nlinarith only [h0, h1, hd, hxd, a, e]) (by
      refine lt_of_mul_lt_mul_right (a := 2 * x) ?_ (by positivity)
      linear_combination h + (1 - T 1 - T 2) * e)).and self_mem_nhdsWithin).exists
    have b0 : β < b := b0
    exact isLocallyRupert_of_hidden (β0.trans_lt b0) b1 h1 hxd (by nlinarith) hq hT hs k

theorem isLocallyRupert {d x : ℝ} {T : ℝ³} (h0 : 0 < d) (h1 : d < x) (hT : ∀ i, 0 ≤ T i) (hs : T 0 + T 1 + T 2 < 1) (i : Fin 3) (hp : 0 < T i)
    (h : (d + x - 1) * (1 - T 0 - T 1 - T 2) < (1 + x - d) * T i) : IsLocallyRupert (sol d x T) := by
  rcases wall_or h0 h1 with w | ⟨a, c⟩
  · exact everyTipBeyondTheEdgeWallIsLocallyRupert d x T h0 h1 w hT hs
  fin_cases i
  · exact hidden_zero h0 h1 a c hT hs hp h
  · refine isLocallyRupert_turn (hidden_zero h0 h1 a c (fun i => by fin_cases i <;> simp [hT]) (by simp; linarith) (by simpa using hp) ?_)
    simp at h ⊢; linarith
  · refine isLocallyRupert_turn (isLocallyRupert_turn (hidden_zero h0 h1 a c (fun i => by fin_cases i <;> simp [hT]) (by simp; linarith) (by simpa using hp) ?_))
    simp at h ⊢; linarith

theorem _root_.MinimalityExtra.tipOffTheAxisIsRupert : TipOffTheAxisIsRupert := fun _ _ _ h0 h1 hT hs hne => isRupert h0 h1 hT hs hne

theorem _root_.MinimalityExtra.tipAwayFromTheApexIsLocallyRupert : TipAwayFromTheApexIsLocallyRupert := fun _ _ _ i h0 h1 hT hs hp h => isLocallyRupert h0 h1 hT hs i hp h

theorem _root_.MinimalityExtra.nopertOverSixSymmetricVerticesIsSymmetric : NopertOverSixSymmetricVerticesIsSymmetric := by
  intro d x T h0 h1 hT hs hR
  have e : T 0 = T 1 ∧ T 1 = T 2 := by
    by_contra hne
    exact hR (isRupert h0 h1 hT hs hne)
  refine ⟨e.1, e.2, ?_, fun hp => ?_⟩
  · by_contra w
    exact hR (everyTipBeyondTheEdgeWallIsLocallyRupert d x T h0 h1 (not_le.1 w) hT hs).isRupert
  · by_contra w
    refine hR (isLocallyRupert h0 h1 hT hs 0 hp ?_).isRupert
    rw [← e.2, ← e.1]
    linarith

/-! ## A negative coordinate -/

/-- One negative coordinate, here the first one. -/
theorem isRupert_of_neg {d x : ℝ} {T : ℝ³} (d0 : 0 < d) (hd : d ≤ x - 1 / 2) (x1 : x < 1) (hs : T 0 + T 1 + T 2 < 1) (n : T 0 < 0)
    (h1 : -T 0 < T 1) (h2 : -T 0 < T 2) (u : T 2 * 3 < 1 - T 0 - T 1 - T 2) : IsRupert (sol d x T) := by
  refine isRupert_of_lt (b := 2 / 5) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) hs ?_ ?_ ?_ (by linarith)
  all_goals linarith

/-- A solid with seven named vertices is `sol`. -/
theorem image_seven (d x : ℝ) (T : ℝ³) :
    univ.image ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], T] = sol d x T := by
  ext y
  simp only [mem_image, mem_univ, true_and, sol, mem_insert, mem_singleton, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Matrix.cons_val_zero, Matrix.cons_val_succ, eq_comm]

theorem _root_.MinimalityExtra.tipWithSmallNegativeCoordinatesIsRupert : TipWithSmallNegativeCoordinatesIsRupert :=
  fun _ _ _ _ hb hb1 hdx hxd hm hq hs hi hk hij h01 => isRupert_of_lt hb hb1 hdx hxd hm hq hs hi hk hij h01

theorem _root_.MinimalityExtra.nopertOverSixSymmetricVerticesHasItsTipOnTheAxis :
    NopertOverSixSymmetricVerticesHasItsTipOnTheAxis := by
  intro d x T y faces pos hs hR
  have hR' : ¬ IsRupert (sol d x T) := hR
  have e3 : ∀ i : Fin 3, ![y 0, y 1, y 2] i - 0 = EuclideanSpace.single i (1 : ℝ) := fun i => by
    rw [sub_zero]; fin_cases i <;> ext j <;> fin_cases j <;> simp [y, EuclideanSpace.single]
  have hNL : ¬ IsLocallyRupert (univ.image y) := fun h => hR' (by rw [← image_seven]; exact h.isRupert)
  have B := boundsForAnArbitraryTipFromTheRightAngledTip y 0 (fun i => T i) (fun i l => if i = l then d else x) (fun _ => 2 * x + d - 1) (fun _ => 1)
    faces pos hNL (fun i j h => by rw [e3, e3]; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, PiLp.inner_apply] at h ⊢)
    (by
      simp only [e3]
      rw [sub_zero]; ext j; fin_cases j <;> simp [y, EuclideanSpace.single, Fin.sum_univ_three])
    (by simpa [Fin.sum_univ_three] using hs)
    (fun i => by
      simp only [e3]
      rw [sub_zero]; fin_cases i <;> ext j <;> fin_cases j <;> simp [y, EuclideanSpace.single, Fin.sum_univ_three])
    (fun i => by fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
    (fun l => by rw [e3]; fin_cases l <;> simp [EuclideanSpace.single])
  obtain ⟨Bpos, ⟨Bsum, -⟩, Bang, Bk⟩ := B
  have R0 : 0 < 2 * x + d - 1 := (Bpos 0).1
  have d0 : 0 < d := by simpa using (Bpos 0).2 0
  have hd : d ≤ x - 1 / 2 := by
    have : 3 * (d / (2 * x + d - 1)) ≤ 1 := by simpa [Fin.sum_univ_three] using Bsum
    rw [← mul_div_assoc, div_le_one R0] at this
    linarith
  have F0 : 0 < 1 - T 0 - T 1 - T 2 := by linarith only [hs]
  have F : (1 - ∑ l : Fin 3, T l) = 1 - T 0 - T 1 - T 2 := by rw [Fin.sum_univ_three]; ring
  -- The two bounds for the coordinate `T k`.
  have two : ∀ k : Fin 3, x / (2 * x + d - 1) + (x / (2 * x + d - 1) * 3 - 1) * (T k / (1 - T 0 - T 1 - T 2)) ≤ 1 ∧
      (2 * x + d - 1) * (T k / (1 - T 0 - T 1 - T 2)) < 1 - x := fun k => by
    obtain ⟨i, j, hij, hjk, hik⟩ : ∃ i j : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by revert k; decide
    have := Bk i j k hij hjk hik
    simp only [F, ite_eq_right hik] at this
    norm_num at this
    exact this
  have ang : ∀ i j : Fin 3, i ≠ j → T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2 ≤ T i + T j := fun i j h => by
    simpa [Fin.sum_univ_three] using (Bang i j h).1
  have x1 : x < 1 := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, 0 ≤ T k := by
      by_contra h
      simp only [not_exists, not_le] at h
      have := ang 0 1 (by decide)
      nlinarith only [this, h 0, h 1, sq_nonneg (T 0), sq_nonneg (T 1), sq_nonneg (T 2)]
    have := (two k).2
    have := mul_nonneg R0.le (div_nonneg hk F0.le)
    linarith
  -- A negative coordinate gives a passage.
  have neg : ∀ i j k : Fin 3, i ≠ j → i ≠ k → T i < 0 → -T i < T j ∧ T k * 3 < 1 - T 0 - T 1 - T 2 := fun i j k hij hik n => by
    have sq : 0 < T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2 := by
      have h : 0 < T i ^ 2 := by nlinarith only [n]
      fin_cases i <;> simp at h <;> positivity
    have big : ∀ l, i ≠ l → -T i < T l := fun l h => by linarith only [ang i l h, sq]
    refine ⟨big j hij, ?_⟩
    have s0 : 0 < T k / (1 - T 0 - T 1 - T 2) := div_pos (by linarith only [big k hik, n]) F0
    have u := (two k).1
    have v : x + (x - d + 1) * (T k / (1 - T 0 - T 1 - T 2)) ≤ 2 * x + d - 1 := by
      have e : x / (2 * x + d - 1) * (2 * x + d - 1) = x := div_mul_cancel₀ _ R0.ne'
      linear_combination mul_le_mul_of_nonneg_right u R0.le - (1 + 3 * (T k / (1 - T 0 - T 1 - T 2))) * e
    have : T k / (1 - T 0 - T 1 - T 2) < 1 / 3 := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (not_lt.1 h) (show 0 ≤ x - d + 1 by linarith only [hd])
      linarith only [this, v, x1, hd]
    rw [div_lt_iff₀ F0] at this
    linarith only [this]
  have h0 : ∀ i, 0 ≤ T i := by
    intro i
    by_contra n
    rw [not_le] at n
    apply hR'
    fin_cases i
    · exact isRupert_of_neg d0 hd x1 hs n (neg 0 1 2 (by decide) (by decide) n).1 (neg 0 2 1 (by decide) (by decide) n).1
        (neg 0 1 2 (by decide) (by decide) n).2
    · refine isRupert_turn (isRupert_of_neg d0 hd x1 (by simp; linarith only [hs]) (by simpa using n) ?_ ?_ ?_)
      · simpa using (neg 1 2 0 (by decide) (by decide) n).1
      · simpa using (neg 1 0 2 (by decide) (by decide) n).1
      · have := (neg 1 2 0 (by decide) (by decide) n).2
        simp; linarith only [this]
    · refine isRupert_turn (isRupert_turn (isRupert_of_neg d0 hd x1 (by simp; linarith only [hs]) (by simpa using n) ?_ ?_ ?_))
      · simpa using (neg 2 0 1 (by decide) (by decide) n).1
      · simpa using (neg 2 1 0 (by decide) (by decide) n).1
      · have := (neg 2 0 1 (by decide) (by decide) n).2
        simp; linarith only [this]
  have N := nopertOverSixSymmetricVerticesIsSymmetric d x T d0 (by linarith only [hd]) h0 hs hR
  exact ⟨N.1, N.2.1, h0 0, d0, hd, x1, N.2.2.1, N.2.2.2⟩

end MinimalityExtra.OffAxisTip
