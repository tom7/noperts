module

public import MinimalityExtra
public import MinimalityExtra.ParallelogramSection
public import MinimalityExtra.QuadOutline
public import MinimalityExtra.ClosingRotations
public import MinimalityExtra.CompactFamily
public import MinimalityExtra.MirrorSection

/-!
# A roof over a tetragon

Proof of `RoofIsRupert`.

- `outline_of`: outlines from inequalities between the coordinates of the shadow.
- `front`, `side`: what two families of quadrilateral outlines say about the heights.
- `metric`: their limits. The diagonals of the base are perpendicular, and the roof is high.
- `isRupert_of_metric`: The section through the ridge holds the shadow along the edge `04`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace Roof

variable {e f g : ℝ³} {r a b d L q X Y : ℝ}

theorem dual (h : LinearIndependent ℝ ![e, f, g]) (p q s : ℝ) : ∃ m : ℝ³, ⟪m, e⟫ = p ∧ ⟪m, f⟫ = q ∧ ⟪m, g⟫ = s := by
  obtain ⟨n, hn⟩ := Robust.exists_dual h
  have k : ∀ i j, ⟪n i, ![e, f, g] j⟫ = if j = i then 1 else 0 := hn
  have k0 := fun i => k i 0
  have k1 := fun i => k i 1
  have k2 := fun i => k i 2
  simp only [Matrix.cons_val] at k0 k1 k2
  refine ⟨p • n 0 + q • n 1 + s • n 2, ?_, ?_, ?_⟩ <;> simp [inner_add_left, real_inner_smul_left, k0, k1, k2]

/-- The shadow along `L e + q f + g`, on the plane of the base. -/
def hor (r L X : ℝ) : Fin 7 → ℝ := ![1, X, -1, -r - L, r - L, 0, 0]
def ver (q Y : ℝ) : Fin 7 → ℝ := ![0, Y - 1, 0, -q, -q, 1, -1]

theorem exists_normal (h : LinearIndependent ℝ ![e, f, g]) (hX : X = d * (L + a)) (hY : Y = d * (b + q)) (p s : ℝ) :
    ∃ m : ℝ³, ⟪m, L • e + q • f + g⟫ = 0 ∧ ∀ k, ⟪m, roof e f g r a b d k⟫ = p * hor r L X k + s * ver q Y k := by
  obtain ⟨m, h1, h2, h3⟩ := dual h p s (-(p * L + s * q))
  refine ⟨m, ?_, fun k => ?_⟩
  · simp only [inner_add_right, inner_smul_right, h1, h2, h3]; ring
  · fin_cases k <;> simp [roof, hor, ver, inner_add_right, inner_sub_right, inner_smul_right, h1, h2, h3, hX, hY] <;> ring

theorem view_ne_zero (h : LinearIndependent ℝ ![e, f, g]) : L • e + q • f + g ≠ 0 := by
  obtain ⟨m, h1, h2, h3⟩ := dual h 0 0 1
  intro h0
  have := congrArg (fun v => ⟪m, v⟫) h0
  simp [inner_add_right, inner_smul_right, h1, h2, h3] at this

theorem outline_of (h : LinearIndependent ℝ ![e, f, g]) (hX : X = d * (L + a)) (hY : Y = d * (b + q)) (c : Fin 4 → Fin 7) (p s : Fin 4 → ℝ)
    (h0 : ∀ i, p i * hor r L X (c (i + 1)) + s i * ver q Y (c (i + 1)) = p i * hor r L X (c i) + s i * ver q Y (c i))
    (h1 : ∀ i j, j ≠ c i → j ≠ c (i + 1) → p i * hor r L X j + s i * ver q Y j < p i * hor r L X (c i) + s i * ver q Y (c i)) :
    HasOutline (roof e f g r a b d) (L • e + q • f + g) c := by
  refine ⟨view_ne_zero h, fun i => ?_⟩
  obtain ⟨m, k0, k⟩ := exists_normal (r := r) h hX hY (p i) (s i)
  refine ⟨m, k0, ?_, fun j n1 n2 => ?_⟩
  · rw [inner_sub_right, k, k, h0, sub_self]
  · rw [inner_sub_right, k, k, sub_neg]; exact h1 i j n1 n2

theorem injective (h : LinearIndependent ℝ ![e, f, g]) (hr : 0 < r) (hd : 0 < d) : Function.Injective (roof e f g r a b d) := by
  obtain ⟨m, a1, a2, a3⟩ := dual h 1 0 0
  obtain ⟨n, b1, b2, b3⟩ := dual h 0 1 0
  obtain ⟨o, c1, c2, c3⟩ := dual h 0 0 1
  intro i j hij
  have h1 := congrArg (fun v => ⟪m, v⟫) hij
  have h2 := congrArg (fun v => ⟪n, v⟫) hij
  have h3 := congrArg (fun v => ⟪o, v⟫) hij
  revert h1 h2 h3
  clear hij
  fin_cases i <;> fin_cases j <;>
    simp [roof, inner_add_right, inner_sub_right, inner_smul_right, a1, a2, a3, b1, b2, b3, c1, c2, c3] <;> intros <;> linarith

/-! ### The outlines -/

theorem outline_front (h : LinearIndependent ℝ ![e, f, g]) (hr : 0 < r) (hd : 0 < d) (q0 : -1 < q) (q1 : q < 1) (l0 : 1 + q < r + L) (l1 : 1 - q < r + L)
    (l2 : r - L < 1 + q) (l3 : r - L < 1 - q) (m0 : L + a < b + q) (m1 : -(L + a) < b + q) (hY : d * (b + q) ≤ 1) :
    HasOutline (roof e f g r a b d) (L • e + q • f + g) ![0, 5, 3, 6] := by
  have y0 : 0 < d * (b + q) := mul_pos hd (by linarith)
  have x0 : d * (L + a) < d * (b + q) := mul_lt_mul_of_pos_left m0 hd
  have x1 : -(d * (L + a)) < d * (b + q) := by rw [← mul_neg]; exact mul_lt_mul_of_pos_left m1 hd
  obtain ⟨X, hX⟩ : ∃ X, X = d * (L + a) := ⟨_, rfl⟩
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = d * (b + q) := ⟨_, rfl⟩
  rw [← hY'] at hY y0 x0 x1
  rw [← hX] at x0 x1
  have z1 := mul_pos (by linarith : 0 < 1 + q) (by linarith : 0 < X + Y)
  have z2 := mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < X + Y)
  have z3 := mul_nonneg (by linarith : 0 ≤ 1 + q) (by linarith : 0 ≤ 1 - Y)
  have z4 := mul_nonneg (by linarith : 0 ≤ r + L) (by linarith : 0 ≤ 1 - Y)
  have z5 := mul_pos (by linarith : 0 < r + L - (1 - q)) y0
  have z6 := mul_pos hr (by linarith : 0 < 1 + q)
  have z7 := mul_pos hr (by linarith : 0 < 1 - q)
  refine outline_of h hX hY' _ ![1, -(1 + q), -(1 - q), 1] ![1, r + L, -(r + L), -1] ?_ ?_
  · intro i; fin_cases i <;> simp [hor, ver] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hor, ver] <;> nlinarith

theorem outline_side (h : LinearIndependent ℝ ![e, f, g]) (hr : 0 < r) (l0 : 1 < r + L) (l1 : r ≤ L) (hX2 : 2 < d * (L + a))
    (y0 : 0 < d * (b + 0)) (hY : d * (b + 0) ≤ 1) :
    HasOutline (roof e f g r a b d) (L • e + (0 : ℝ) • f + g) ![1, 5, 3, 6] := by
  obtain ⟨X, hX⟩ : ∃ X, X = d * (L + a) := ⟨_, rfl⟩
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = d * (b + 0) := ⟨_, rfl⟩
  rw [← hY'] at hY y0
  rw [← hX] at hX2
  have z1 := mul_nonneg (by linarith : 0 ≤ 2 - Y) (by linarith : 0 ≤ L - r)
  have z2 := mul_nonneg y0.le (by linarith : 0 ≤ L - r)
  have z3 := mul_nonneg (by linarith : 0 ≤ 2 - Y) (by linarith : 0 ≤ r + L)
  have z4 := mul_pos y0 (by linarith : 0 < r + L)
  refine outline_of h hX hY' _ ![2 - Y, -1, -1, Y] ![X, r + L, -(r + L), -X] ?_ ?_
  · intro i; fin_cases i <;> simp [hor, ver] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hor, ver] <;> nlinarith

/-! ### The heights -/

theorem front (h : LinearIndependent ℝ ![e, f, g]) (hr : 0 < r) (hd : 0 < d) (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d)))
    (q0 : -1 < q) (q1 : q < 1) (l0 : 1 + q < r + L) (l1 : 1 - q < r + L)
    (l2 : r - L < 1 + q) (l3 : r - L < 1 - q) (m0 : L + a < b + q) (m1 : -(L + a) < b + q) (hY : d * (b + q) ≤ 1) :
    (⟪f, L • e + q • f + g⟫ ≤ ⟪e, L • e + q • f + g⟫ ∧ -⟪f, L • e + q • f + g⟫ ≤ ⟪e, L • e + q • f + g⟫) ∧
      ⟪f, L • e + q • f + g⟫ ≤ ⟪-(r • e) + g, L • e + q • f + g⟫ := by
  have k := quadrilateralOutlineAlternates _ _ _ (injective h hr hd) (by decide) (outline_front h hr hd q0 q1 l0 l1 l2 l3 m0 m1 hY) hN
  have hu := real_inner_self_pos.2 (view_ne_zero (L := L) (q := q) h)
  have hs : (r + L) * ⟪e, L • e + q • f + g⟫ + ⟪-(r • e) + g, L • e + q • f + g⟫ + q * ⟪f, L • e + q • f + g⟫ =
      ⟪L • e + q • f + g, L • e + q • f + g⟫ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← inner_add_left]; congr 1; module
  simp only [roof, Matrix.cons_val, max_le_iff, le_min_iff, inner_neg_left] at k
  generalize L • e + q • f + g = u at *
  rcases k with ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩
  · exact ⟨⟨k1, k2⟩, k3⟩
  · exfalso
    have p1 : ⟪e, u⟫ ≤ 0 := by linarith
    have p2 := mul_nonneg (by linarith : 0 ≤ r + L) (neg_nonneg.2 p1)
    rcases le_total 0 ⟪f, u⟫ with p | p <;> nlinarith

theorem side (h : LinearIndependent ℝ ![e, f, g]) (hr : 0 < r) (hd : 0 < d) (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d)))
    (l0 : 1 < r + L) (l1 : r ≤ L) (hX2 : 2 < d * (L + a)) (y0 : 0 < d * (b + 0)) (hY : d * (b + 0) ≤ 1) :
    0 ≤ ⟪-(r • e) + g, L • e + (0 : ℝ) • f + g⟫ ∨
      ⟪-f + d • (a • e + b • f - g), L • e + (0 : ℝ) • f + g⟫ ≤ ⟪f, L • e + (0 : ℝ) • f + g⟫ ∧
      ⟪-f + d • (a • e + b • f - g), L • e + (0 : ℝ) • f + g⟫ ≤ -⟪f, L • e + (0 : ℝ) • f + g⟫ := by
  have k := quadrilateralOutlineAlternates _ _ _ (injective h hr hd) (by decide) (outline_side h hr l0 l1 hX2 y0 hY) hN
  simp only [roof, Matrix.cons_val, max_le_iff, le_min_iff, inner_neg_left (𝕜 := ℝ) f] at k
  rcases k with ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩
  · left; linarith
  · exact .inr ⟨k1, k3⟩

/-! ### Limits -/

theorem limit {φ : ℝ → ℝ} (hφ : Continuous φ) {c : ℝ} (hc : 0 < c) (h : ∀ ε, 0 < ε → ε < c → 0 ≤ φ ε) : 0 ≤ φ 0 := by
  refine ge_of_tendsto (hφ.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε using h ε hε.1 hε.2

theorem pos_of_large {p : ℝ} (hp : 0 < p) (s : ℝ) : ∀ᶠ L : ℝ in atTop, 0 < L * p + s :=
  (tendsto_atTop_add_const_right _ s (tendsto_id.atTop_mul_const hp)).eventually_gt_atTop 0

theorem sign_of_large {p s : ℝ} (h : ∀ᶠ L : ℝ in atTop, 0 ≤ L * p + s) : 0 ≤ p := by
  by_contra hp
  obtain ⟨L, h1, h2⟩ := (h.and (pos_of_large (neg_pos.2 (not_le.1 hp)) (-s))).exists
  linarith

/-- The hypotheses about the shape. -/
structure Shape (r a b d : ℝ) : Prop where
  r0 : 9 / 10 ≤ r
  r1 : r ≤ 1
  hb : 21 / 10 + |a| ≤ b
  d0 : 0 < d
  d1 : d * (b + 1) ≤ 1

/-- The hypotheses can be satisfied. -/
theorem shape_example : Shape 1 0 3 (1 / 6) := by constructor <;> norm_num

theorem front_limits (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) :
    (0 ≤ 1 - r + ⟪e, g⟫) ∧
    (⟪f, g⟫ ≤ 1 - r + ⟪e, g⟫ - (1 - r) * ⟪e, f⟫ ∧ -⟪f, g⟫ ≤ 1 - r + ⟪e, g⟫ + (1 - r) * ⟪e, f⟫) ∧
    (⟪f, g⟫ + ⟪f, f⟫ ≤ 2 - r + ⟪e, g⟫ + ⟪e, f⟫ - (2 - r) * ⟪e, f⟫) ∧
    (-⟪f, g⟫ + ⟪f, f⟫ ≤ 2 - r + ⟪e, g⟫ - ⟪e, f⟫ + (2 - r) * ⟪e, f⟫) ∧
    3 * r + ⟪f, f⟫ ≤ ⟪g, g⟫ + (3 - r) * ⟪e, g⟫ - (3 + r) * ⟪e, f⟫ := by
  obtain ⟨r0, r1, hb, d0, d1⟩ := H
  have a0 := le_abs_self a
  have a1 := neg_abs_le a
  have hdq : ∀ q : ℝ, q < 1 → d * (b + q) ≤ 1 := fun q hq => (mul_le_mul_of_nonneg_left (by linarith) d0.le).trans d1
  have K : ∀ L q : ℝ, -1 < q → q < 1 → 1 + q < r + L → 1 - q < r + L → r - L < 1 + q → r - L < 1 - q → L + a < b + q → -(L + a) < b + q →
      (0 ≤ (L + ⟪e, g⟫ + q * ⟪e, f⟫) - (L * ⟪e, f⟫ + q * ⟪f, f⟫ + ⟪f, g⟫) ∧
      0 ≤ (L + ⟪e, g⟫ + q * ⟪e, f⟫) + (L * ⟪e, f⟫ + q * ⟪f, f⟫ + ⟪f, g⟫)) ∧
      0 ≤ (-(r * (L + ⟪e, g⟫ + q * ⟪e, f⟫)) + (L * ⟪e, g⟫ + q * ⟪f, g⟫ + ⟪g, g⟫)) - (L * ⟪e, f⟫ + q * ⟪f, f⟫ + ⟪f, g⟫) := by
    intro L q q0 q1 l0 l1 l2 l3 m0 m1
    have k := front h (by linarith) d0 hN q0 q1 l0 l1 l2 l3 m0 m1 (hdq q q1)
    simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left, inner_smul_right, he, real_inner_comm e f, real_inner_comm e g,
      real_inner_comm f g] at k
    obtain ⟨⟨k1, k2⟩, k3⟩ := k
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have A1 := limit (φ := fun ε => ((1 - r + ε) + ⟪e, g⟫ + 0 * ⟪e, f⟫) - ((1 - r + ε) * ⟪e, f⟫ + 0 * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop) (c := 1 / 2) (by norm_num)
    fun ε h0 h1 => (K (1 - r + ε) 0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).1.1
  have A2 := limit (φ := fun ε => ((1 - r + ε) + ⟪e, g⟫ + 0 * ⟪e, f⟫) + ((1 - r + ε) * ⟪e, f⟫ + 0 * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop) (c := 1 / 2) (by norm_num)
    fun ε h0 h1 => (K (1 - r + ε) 0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).1.2
  have A3 := limit (φ := fun ε => ((2 - r - ε / 2) + ⟪e, g⟫ + (1 - ε) * ⟪e, f⟫) - ((2 - r - ε / 2) * ⟪e, f⟫ + (1 - ε) * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop)
    (c := 1 / 10) (by norm_num)
    fun ε h0 h1 => (K (2 - r - ε / 2) (1 - ε) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).1.1
  have A4 := limit (φ := fun ε => ((2 - r - ε / 2) + ⟪e, g⟫ + (-(1 - ε)) * ⟪e, f⟫) + ((2 - r - ε / 2) * ⟪e, f⟫ + (-(1 - ε)) * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop)
    (c := 1 / 10) (by norm_num)
    fun ε h0 h1 => (K (2 - r - ε / 2) (-(1 - ε)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).1.2
  have A5 := limit (φ := fun ε => (-(r * (3 + ⟪e, g⟫ + (1 - ε) * ⟪e, f⟫)) + (3 * ⟪e, g⟫ + (1 - ε) * ⟪f, g⟫ + ⟪g, g⟫)) -
      (3 * ⟪e, f⟫ + (1 - ε) * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop) (c := 1 / 10) (by norm_num)
    fun ε h0 h1 => (K 3 (1 - ε) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).2
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The side view toward the end `e` of the diagonal. -/
theorem side_limit (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) (hE : ⟪e, g⟫ < r) :
    0 ≤ 2 * ⟪e, f⟫ - d * (a + b * ⟪e, f⟫ - ⟪e, g⟫) ∧ 0 ≤ -(d * (a + b * ⟪e, f⟫ - ⟪e, g⟫)) := by
  obtain ⟨r0, r1, hb, d0, d1⟩ := H
  have a2 := abs_nonneg a
  have y0 : 0 < d * (b + 0) := mul_pos d0 (by linarith)
  have hY : d * (b + 0) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) d0.le).trans d1
  have K : ∀ᶠ L : ℝ in atTop, (0 ≤ L * (2 * ⟪e, f⟫ - d * (a + b * ⟪e, f⟫ - ⟪e, g⟫)) + (2 * ⟪f, g⟫ - d * (a * ⟪e, g⟫ + b * ⟪f, g⟫ - ⟪g, g⟫))) ∧
      0 ≤ L * (-(d * (a + b * ⟪e, f⟫ - ⟪e, g⟫))) + (-(d * (a * ⟪e, g⟫ + b * ⟪f, g⟫ - ⟪g, g⟫))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), pos_of_large d0 (d * a - 2), pos_of_large (sub_pos.2 hE) (r * ⟪e, g⟫ - ⟪g, g⟫)] with L l1 l2 l3
    have k := side h (by linarith) d0 hN (L := L) (by linarith) (by linarith) (by linarith) y0 hY
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left, inner_smul_right, he, real_inner_comm e f, real_inner_comm e g,
      real_inner_comm f g] at k
    rcases k with k | ⟨k1, k2⟩
    · exfalso; linarith
    · constructor <;> linarith
  exact ⟨sign_of_large (K.mono fun _ k => k.1), sign_of_large (K.mono fun _ k => k.2)⟩

/-- The mirror image of the labels. -/
theorem image_neg (e f g : ℝ³) (r a b d : ℝ) : univ.image (roof (-e) f g r (-a) b d) = univ.image (roof e f g r a b d) := by
  have : roof (-e) f g r (-a) b d = roof e f g r a b d ∘ (Equiv.swap (0 : Fin 7) 2 * Equiv.swap 3 4 : Equiv.Perm (Fin 7)) := by
    funext i
    fin_cases i
    · change -e = -e; rfl
    · change -f + d • (-a • -e + b • f - g) = -f + d • (a • e + b • f - g); module
    · change - -e = e; simp
    · change -(r • -e) + g = r • e + g; module
    · change r • -e + g = -(r • e) + g; module
    · rfl
    · rfl
  rw [this, ← Finset.image_image, Finset.image_univ_equiv]

/-- What the outlines say about lengths and angles. -/
theorem metric (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) :
    ⟪e, f⟫ = 0 ∧ ⟪e, g⟫ = a ∧ |⟪e, g⟫| + |⟪f, g⟫| ≤ 1 - r ∧ ⟪f, f⟫ + |⟪e, g⟫| + |⟪f, g⟫| ≤ 2 - r ∧
      3 * r + ⟪f, f⟫ + (3 - r) * |⟪e, g⟫| ≤ ⟪g, g⟫ := by
  have h' : LinearIndependent ℝ ![-e, f, g] := by
    have := h.units_smul ![-1, 1, 1]
    convert this using 1
    funext i; fin_cases i <;> simp
  have H' : Shape r (-a) b d := ⟨H.r0, H.r1, by rw [abs_neg]; exact H.hb, H.d0, H.d1⟩
  have hN' : ¬ IsLocallyRupert (univ.image (roof (-e) f g r (-a) b d)) := by rwa [image_neg]
  have he' : ⟪-e, -e⟫ = 1 := by rw [inner_neg_neg, he]
  have A := front_limits h H he hN
  have A' := front_limits h' H' he' hN'
  have B := side_limit h H he hN (by have := A'.1; rw [inner_neg_left] at this; linarith [H.r0])
  have B' := side_limit h' H' he' hN' (by have := A.1; rw [inner_neg_left]; linarith [H.r0])
  simp only [inner_neg_left] at A' B'
  obtain ⟨-, ⟨p1, p2⟩, p3, p4, p5⟩ := A
  obtain ⟨-, ⟨p1', p2'⟩, p3', p4', p5'⟩ := A'
  obtain ⟨s1, s2⟩ := B
  obtain ⟨s1', s2'⟩ := B'
  have D0 : ⟪e, f⟫ = 0 := by linarith
  rw [D0] at p1 p2 p3 p4 p5 p1' p2' p3' p4' p5' s1 s2 s1' s2'
  have E0 : d * (a - ⟪e, g⟫) = 0 := by linarith
  have E1 : a - ⟪e, g⟫ = 0 := (mul_eq_zero.1 E0).resolve_left H.d0.ne'
  refine ⟨D0, by linarith, ?_, ?_, ?_⟩
  · rcases abs_cases ⟪e, g⟫ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases ⟪f, g⟫ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith
  · rcases abs_cases ⟪e, g⟫ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases ⟪f, g⟫ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith
  · rcases abs_cases ⟪e, g⟫ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith

/-! ### The section -/

/-- A unit vector perpendicular to two perpendicular vectors. -/
theorem exists_perp {u v : ℝ³} (hu : ⟪u, u⟫ = 1) (hv : 0 < ⟪v, v⟫) (h : ⟪u, v⟫ = 0) : ∃ n : ℝ³, ⟪n, n⟫ = 1 ∧ ⟪n, u⟫ = 0 ∧ ⟪n, v⟫ = 0 := by
  have hc : ⟪Minimality.cross u v, Minimality.cross u v⟫ = ⟪v, v⟫ := by
    have : ⟪Minimality.cross u v, Minimality.cross u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
      simp [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K]; ring
    rw [this, hu, h]; ring
  refine ⟨(√⟪v, v⟫)⁻¹ • Minimality.cross u v, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  · rw [real_inner_smul_left, Minimality.inner_cross_left, mul_zero]
  · rw [real_inner_smul_left, Minimality.inner_cross_right, mul_zero]

theorem orthonormal_pair {u v : ℝ³} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (h : ⟪u, v⟫ = 0) : Orthonormal ℝ ![u, v] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu, hv, h, real_inner_comm u v, -inner_self_eq_norm_sq_to_K]

/-- The shadow along `04` is the tetragon with the diagonals of the base. -/
theorem shadow_le {n : ℝ³} {t : ℝ} (H : Shape r a b d) (hn : ⟪n, g⟫ = (1 - r) * ⟪n, e⟫) (h1 : |⟪n, e⟫| ≤ t) (h2 : |⟪n, f⟫| ≤ t) (j : Fin 7) :
    |⟪n, roof e f g r a b d j⟫| ≤ t := by
  obtain ⟨r0, r1, hb, d0, d1⟩ := H
  have a0 := le_abs_self a
  have a1 := neg_abs_le a
  rw [abs_le] at *
  obtain ⟨u1, u2⟩ := h1
  obtain ⟨v1, v2⟩ := h2
  have t0 : 0 ≤ t := by linarith
  have c1 : 0 ≤ 1 - d * b := by nlinarith
  fin_cases j <;> simp [roof, inner_add_right, inner_sub_right, inner_smul_right, hn]
  · exact ⟨u1, u2⟩
  · have w1 := mul_nonneg c1 (by linarith : 0 ≤ t - ⟪n, f⟫)
    have w2 := mul_nonneg c1 (by linarith : 0 ≤ t + ⟪n, f⟫)
    have w3 : |(a - (1 - r)) * ⟪n, e⟫| ≤ b * t := by
      rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨u1, u2⟩) (abs_nonneg _) (by linarith [abs_nonneg a])
    rw [abs_le] at w3
    have w4 := mul_le_mul_of_nonneg_left w3.1 d0.le
    have w5 := mul_le_mul_of_nonneg_left w3.2 d0.le
    constructor <;> nlinarith
  · constructor <;> linarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · exact ⟨v1, v2⟩
  · constructor <;> linarith

/-- The solid is not flat. -/
theorem interior_nonempty (h : LinearIndependent ℝ ![e, f, g]) :
    (interior (convexHull ℝ ((univ.image (roof e f g r a b d) : Finset ℝ³) : Set ℝ³))).Nonempty := by
  have hD := Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent h
  have m : ∀ i, roof e f g r a b d i ∈ univ.image (roof e f g r a b d) := fun i => mem_image_of_mem _ (mem_univ i)
  refine MirrorSection.interior_nonempty_of_det (m 6) (m 5) (m 0) (m 4) ?_
  have : Minimality.det3 (roof e f g r a b d 5 - roof e f g r a b d 6) (roof e f g r a b d 0 - roof e f g r a b d 6)
      (roof e f g r a b d 4 - roof e f g r a b d 6) = -2 * Minimality.det3 e f g := by
    simp [roof, Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [this]
  exact mul_ne_zero (by norm_num) hD

/-- The axes of the screen along `c`, turned by 45 degrees. -/
theorem exists_screen {c : ℝ³} {J K Z : ℝ} (he : ⟪e, e⟫ = 1) (hc : ⟪c, c⟫ = K) (hJ : ⟪e, c⟫ = J) (hK : K = Z ^ 2 + J ^ 2) (hZ : 27 / 10 ≤ Z ^ 2)
    (hf : ⟪e, f⟫ = 0) (hB : ⟪f, f⟫ ≤ 11 / 10) (hJF : |J * ⟪c, f⟫| ≤ 2 / 100) :
    ∃ n₀ n₁ : ℝ³, Orthonormal ℝ ![n₀, n₁] ∧ (⟪n₀, c⟫ = 0 ∧ |⟪n₀, e⟫| ≤ 3 / 4 ∧ |⟪n₀, f⟫| ≤ 3 / 4) ∧
      ⟪n₁, c⟫ = 0 ∧ |⟪n₁, e⟫| ≤ 3 / 4 ∧ |⟪n₁, f⟫| ≤ 3 / 4 := by
  have hJ2 := sq_nonneg J
  have K0 : 27 / 10 ≤ K := by linarith
  have hS : 0 < K * Z ^ 2 := by positivity
  set S := √(K * Z ^ 2) with hSd
  have S2 : S ^ 2 = K * Z ^ 2 := Real.sq_sqrt hS.le
  have S0 : 0 < S := Real.sqrt_pos.2 hS
  have S1 : 27 / 10 ≤ S := by nlinarith
  have SZ : Z ^ 2 ≤ S := by nlinarith
  set A : ℝ³ := S⁻¹ • (K • e - J • c) with hA
  have Ae : ⟪A, e⟫ = Z ^ 2 / S := by
    rw [hA, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, he, real_inner_comm, hJ, hK]; field_simp; ring
  have Ac : ⟪A, c⟫ = 0 := by
    rw [hA, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hc, hJ]; ring
  have Af : ⟪A, f⟫ = -(J * ⟪c, f⟫) / S := by
    rw [hA, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hf]; field_simp; ring
  have AA : ⟪A, A⟫ = 1 := by
    have : ⟪A, A⟫ = S⁻¹ * (K * ⟪A, e⟫ - J * ⟪A, c⟫) := by
      conv_lhs => rw [hA, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
    rw [this, Ae, Ac]; field_simp; linarith
  obtain ⟨n, nn, nA, nc⟩ := exists_perp AA (by rw [hc]; linarith) Ac
  have ne : ⟪n, e⟫ = 0 := by
    have : S * ⟪n, A⟫ = K * ⟪n, e⟫ - J * ⟪n, c⟫ := by
      rw [hA, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]; field_simp
    rw [nA, nc] at this
    have : K * ⟪n, e⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have nf : |⟪n, f⟫| ≤ 1049 / 1000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have := real_inner_mul_inner_self_le n f
    rw [nn] at this
    nlinarith
  have Af' : |⟪A, f⟫| ≤ 75 / 10000 := by
    rw [Af, abs_div, abs_neg, abs_of_pos S0, div_le_iff₀ S0]; linarith
  have Ae' : |⟪A, e⟫| ≤ 1 := by
    rw [Ae, abs_of_nonneg (by positivity), div_le_one S0]; exact SZ
  set t := √(1 / 2) with ht
  have t2 : t * t = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t1 : t ≤ 7072 / 10000 := by nlinarith
  have An : ⟪A, n⟫ = 0 := by rw [real_inner_comm]; exact nA
  have bd : ∀ x y : ℝ, |x| + |y| ≤ 10565 / 10000 → |t * (x + y)| ≤ 3 / 4 ∧ |t * (x - y)| ≤ 3 / 4 := by
    intro x y hxy
    rw [abs_mul, abs_mul, abs_of_nonneg t0]
    have h1 := abs_add_le x y
    have h2 := abs_sub x y
    constructor <;> nlinarith [abs_nonneg (x + y), abs_nonneg (x - y)]
  have be := bd ⟪A, e⟫ ⟪n, e⟫ (by rw [ne, abs_zero]; linarith)
  have bf := bd ⟪A, f⟫ ⟪n, f⟫ (by linarith)
  refine ⟨t • (A + n), t • (A - n), orthonormal_pair ?_ ?_ ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [real_inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, AA, nn, nA, An, Ac, nc]
  · linarith
  · linarith
  · ring
  · ring
  · exact be.1
  · exact bf.1
  · ring
  · exact be.2
  · exact bf.2

/-- The section, from the lengths and angles alone. For example, `r = 1`, `a = 0`, `b = 3`, `d = 1 / 6` and perpendicular vectors with `⟪e, e⟫ = 1`, `⟪f, f⟫ = 1 / 4`, `⟪g, g⟫ = 6`
satisfy the hypotheses. With `⟪g, g⟫ < 1` they fail (`h3`), and then the section is indeed too small: The last hypothesis is needed for this section. -/
theorem isRupert_of_metric (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1) (hD : ⟪e, f⟫ = 0)
    (h1 : |⟪e, g⟫| + |⟪f, g⟫| ≤ 1 - r) (h2 : ⟪f, f⟫ ≤ 2 - r) (h3 : 3 * r + ⟪f, f⟫ + (3 - r) * |⟪e, g⟫| ≤ ⟪g, g⟫) :
    IsRupert (univ.image (roof e f g r a b d)) := by
  have H0 := H
  obtain ⟨r0, r1, hb, d0, d1⟩ := H
  have E0 := abs_nonneg ⟪e, g⟫
  have F0 := abs_nonneg ⟪f, g⟫
  have B0 := real_inner_self_nonneg (x := f)
  have E2 : ⟪e, g⟫ ^ 2 ≤ |⟪e, g⟫| := by rw [← sq_abs]; nlinarith
  have E3 := mul_nonneg (by linarith : 0 ≤ 1 - r) E0
  have hZ2 : 27 / 10 ≤ ⟪g, g⟫ - ⟪e, g⟫ ^ 2 := by nlinarith
  set Z := √(⟪g, g⟫ - ⟪e, g⟫ ^ 2) with hZ
  have Z2 : Z ^ 2 = ⟪g, g⟫ - ⟪e, g⟫ ^ 2 := Real.sq_sqrt (by linarith)
  have Z0 : 0 ≤ Z := Real.sqrt_nonneg _
  have Z1 : 1643 / 1000 ≤ Z := by nlinarith
  obtain ⟨c, hcd⟩ : ∃ c, c = g - (1 - r) • e := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = ⟪e, g⟫ - (1 - r) := ⟨_, rfl⟩
  have ec : ⟪e, c⟫ = J := by rw [hcd, inner_sub_right, inner_smul_right, he, hJ]; ring
  have cc : ⟪c, c⟫ = Z ^ 2 + J ^ 2 := by
    rw [hcd]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, he, real_inner_comm e g, Z2, hJ]; ring
  have cf : ⟪c, f⟫ = ⟪f, g⟫ := by rw [hcd, inner_sub_left, real_inner_smul_left, hD, real_inner_comm]; ring
  have J1 : |J| ≤ 2 / 10 := by rw [hJ, abs_le]; have := abs_le.1 (le_refl |⟪e, g⟫|); constructor <;> linarith
  obtain ⟨n₀, n₁, hn, ⟨c0, e0, f0⟩, c1, e1, f1⟩ := exists_screen (f := f) he cc ec rfl (by linarith) hD (by linarith) (by
    rw [cf, abs_mul]
    calc |J| * |⟪f, g⟫| ≤ 2 / 10 * (1 / 10) := mul_le_mul J1 (by linarith) F0 (by norm_num)
      _ ≤ _ := by norm_num)
  have g0 : ⟪n₀, g⟫ = (1 - r) * ⟪n₀, e⟫ := by rw [hcd, inner_sub_right, inner_smul_right] at c0; linarith
  have g1 : ⟪n₁, g⟫ = (1 - r) * ⟪n₁, e⟫ := by rw [hcd, inner_sub_right, inner_smul_right] at c1; linarith
  have w0 := shadow_le H0 g0 e0 f0
  have w1 := shadow_le H0 g1 e1 f1
  have hZp : 0 < Z := by linarith
  have k1 : |J / Z| ≤ 122 / 1000 := by rw [abs_div, abs_of_pos hZp, div_le_iff₀ hZp]; linarith
  have hm : ∀ i, roof e f g r a b d i ∈ convexHull ℝ ((univ.image (roof e f g r a b d) : Finset ℝ³) : Set ℝ³) :=
    fun i => subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_univ i)))
  have m0 : e ∈ _ := hm 0
  have m2 : -e ∈ _ := hm 2
  have m3 : -(r • e) + g ∈ _ := hm 3
  have m4 : r • e + g ∈ _ := hm 4
  have hZc : Z • ((J / Z) • e + Z⁻¹ • (c - J • e)) = c := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hZp.ne', mul_inv_cancel₀ hZp.ne']; module
  refine parallelogramSectionIsRupert _ ![n₀, n₁] ![e, Z⁻¹ • (c - J • e)] ((1 - 2 * r) • e) (2 * r) Z (J / Z) hn
    (orthonormal_pair he ?_ ?_) (interior_nonempty h) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, he, cc, ec, real_inner_comm e c]; field_simp; ring
  · simp only [inner_sub_right, inner_smul_right, he, ec]; ring
  · convert (convex_convexHull ℝ _) m0 m2 (by linarith : 0 ≤ 1 - r) (by linarith : 0 ≤ r) (by ring) using 1; module
  · convert m0 using 1; simp only [Matrix.cons_val]; module
  · simp only [Matrix.cons_val]; rw [hZc, hcd]; convert m3 using 1; module
  · simp only [Matrix.cons_val]; rw [hZc, hcd]; convert m4 using 1; module
  · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Matrix.cons_val]
    intro i j
    have := abs_le.1 (w1 i)
    have := abs_le.1 (w1 j)
    rw [inner_sub_right]; linarith
  · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Matrix.cons_val]
    intro i j
    have p1 := abs_le.1 (w0 i)
    have p2 := abs_le.1 (w0 j)
    have p3 : |J / Z * (⟪n₁, roof e f g r a b d j⟫ - ⟪n₁, roof e f g r a b d i⟫)| ≤ 122 / 1000 * (3 / 2) := by
      rw [abs_mul]
      refine mul_le_mul k1 ?_ (abs_nonneg _) (by norm_num)
      have q1 := abs_le.1 (w1 i)
      have q2 := abs_le.1 (w1 j)
      rw [abs_le]; constructor <;> linarith
    rw [abs_le] at p3
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right]
    linarith

theorem isRupert_of_unit (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1) : IsRupert (univ.image (roof e f g r a b d)) := by
  by_cases hN : IsLocallyRupert (univ.image (roof e f g r a b d))
  · exact hN.isRupert
  · obtain ⟨h1, -, h2, h3, h4⟩ := metric h H he hN
    exact isRupert_of_metric h H he h1 h2 (by linarith [abs_nonneg ⟪e, g⟫, abs_nonneg ⟪f, g⟫]) h4

end Roof

/-- Proof of `RoofIsRupert`. -/
theorem roofIsRupert : RoofIsRupert := by
  classical
  intro e f g r a b d h r0 r1 hb d0 d1
  have he : e ≠ 0 := h.ne_zero 0
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have h' : LinearIndependent ℝ ![‖e‖⁻¹ • e, ‖e‖⁻¹ • f, ‖e‖⁻¹ • g] := by
    have := h.units_smul fun _ => Units.mk0 ‖e‖⁻¹ (inv_ne_zero hn)
    convert this using 1
    funext i; fin_cases i <;> simp [Units.smul_def]
  have k := CompactFamily.isRupert_image_smul hn (Roof.isRupert_of_unit h' ⟨r0, r1, hb, d0, d1⟩ (by
    rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp))
  rw [image_image] at k
  convert k using 2
  funext i
  have e1 : ∀ v : ℝ³, ‖e‖ • ‖e‖⁻¹ • v = v := fun v => by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have e2 : ∀ (s : ℝ) (v : ℝ³), ‖e‖ • s • v = s • ‖e‖ • v := fun s v => smul_comm _ _ _
  fin_cases i <;> simp [roof, smul_sub, e1, e2]

end MinimalityExtra
