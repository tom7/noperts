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
- `exists_screen`, `isRupert_of_metric`: The section through the ridge holds the shadow along `g`, turned by the right angle.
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
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hor, ver] <;> linarith only [hX2, y0, hY, z3, z1, l0, hr, z4, z2]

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
    rcases le_total 0 ⟪f, u⟫ with p | p <;> nlinarith only [q0, q1, hu, hs, k2, k4, p2, p]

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
  r0 : √3 / 2 < r
  r1 : r ≤ 1
  hb : 1 < r * (b - |a| + 1)
  d0 : 0 < d
  d1 : d * (b + 1) ≤ 1

theorem Shape.r2 (H : Shape r a b d) : 3 / 4 < r ^ 2 := by
  have h1 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 0 ≤ √3 := Real.sqrt_nonneg 3
  nlinarith [H.r0]

theorem Shape.r3 (H : Shape r a b d) : 866 / 1000 < r := by
  have h2 : 0 ≤ √3 / 2 := by positivity
  nlinarith [H.r2, H.r0]

theorem Shape.hb' (H : Shape r a b d) : 1 - r + |a| < b := by
  have h1 : 0 < b - |a| + 1 := by
    by_contra h
    have := mul_nonneg (by linarith [H.r3] : 0 ≤ r) (by linarith : 0 ≤ -(b - |a| + 1))
    linarith [H.hb]
  nlinarith only [h1, H.hb, sq_nonneg (1 - r)]

theorem Shape.neg (H : Shape r a b d) : Shape r (-a) b d := ⟨H.r0, H.r1, by rw [abs_neg]; exact H.hb, H.d0, H.d1⟩

/-- The hypotheses can be satisfied, also with a short displacement. -/
theorem shape_example : Shape 1 (1 / 20) (1 / 10) (1 / 2) := by
  have h1 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : |(1 / 20 : ℝ)| = 1 / 20 := abs_of_pos (by norm_num)
  refine ⟨by linarith, le_rfl, by rw [h2]; norm_num, by norm_num, by norm_num⟩

/-- `front` in the products of `e`, `f`, `g`. -/
theorem front_products (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) (q0 : -1 < q) (q1 : q < 1) (l0 : 1 + q < r + L) (l1 : 1 - q < r + L)
    (l2 : r - L < 1 + q) (l3 : r - L < 1 - q) (m0 : L + a < b + q) (m1 : -(L + a) < b + q) :
    (0 ≤ (L + ⟪e, g⟫ + q * ⟪e, f⟫) - (L * ⟪e, f⟫ + q * ⟪f, f⟫ + ⟪f, g⟫) ∧
      0 ≤ (L + ⟪e, g⟫ + q * ⟪e, f⟫) + (L * ⟪e, f⟫ + q * ⟪f, f⟫ + ⟪f, g⟫)) ∧
      0 ≤ (-(r * (L + ⟪e, g⟫ + q * ⟪e, f⟫)) + (L * ⟪e, g⟫ + q * ⟪f, g⟫ + ⟪g, g⟫)) - (L * ⟪e, f⟫ + q * ⟪f, f⟫ + ⟪f, g⟫) := by
  have k := front h (by linarith [H.r3]) H.d0 hN q0 q1 l0 l1 l2 l3 m0 m1 ((mul_le_mul_of_nonneg_left (by linarith) H.d0.le).trans H.d1)
  simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left, inner_smul_right, he, real_inner_comm e f, real_inner_comm e g,
    real_inner_comm f g] at k
  obtain ⟨⟨k1, k2⟩, k3⟩ := k
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- The limit `q = 0`, `L = 1 - r`. -/
theorem front_limits (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) :
    ⟪f, g⟫ ≤ 1 - r + ⟪e, g⟫ - (1 - r) * ⟪e, f⟫ ∧ -⟪f, g⟫ ≤ 1 - r + ⟪e, g⟫ + (1 - r) * ⟪e, f⟫ := by
  have hb := H.hb'
  have r1 := H.r1
  have r3 := H.r3
  have a0 := le_abs_self a
  have a1 := neg_abs_le a
  have K := fun ε (h0 : 0 < ε) (h1 : ε < b - |a| - (1 - r)) => front_products h H he hN (L := 1 - r + ε) (q := 0) (by linarith) (by linarith) (by linarith)
    (by linarith only [h0]) (by linarith) (by linarith) (by linarith) (by linarith)
  have A1 := limit (φ := fun ε => ((1 - r + ε) + ⟪e, g⟫ + 0 * ⟪e, f⟫) - ((1 - r + ε) * ⟪e, f⟫ + 0 * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop)
    (by linarith : 0 < b - |a| - (1 - r)) fun ε h0 h1 => (K ε h0 h1).1.1
  have A2 := limit (φ := fun ε => ((1 - r + ε) + ⟪e, g⟫ + 0 * ⟪e, f⟫) + ((1 - r + ε) * ⟪e, f⟫ + 0 * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop)
    (by linarith : 0 < b - |a| - (1 - r)) fun ε h0 h1 => (K ε h0 h1).1.2
  constructor <;> linarith

/-- The limits `q = 1`, `L = 2 - r` and `q = 1`, `L = b + 1 - a`. -/
theorem height_limits (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) (hD : ⟪e, f⟫ = 0) (hE : ⟪e, g⟫ = a) :
    ⟪f, f⟫ + ⟪f, g⟫ ≤ 2 - r + a ∧ r * (b + 1) - (b + 1 - a) * a + ⟪f, f⟫ ≤ ⟪g, g⟫ := by
  have hb := H.hb'
  have r1 := H.r1
  have r3 := H.r3
  have a0 := le_abs_self a
  have a1 := neg_abs_le a
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (b - |a| - (1 - r)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact lt_min one_pos (by linarith)
  have c1 : c ≤ 1 := by rw [hc]; exact min_le_left _ _
  have c2 : c ≤ b - |a| - (1 - r) := by rw [hc]; exact min_le_right _ _
  have A3 := limit (φ := fun ε => ((2 - r - ε / 2) + ⟪e, g⟫ + (1 - ε) * ⟪e, f⟫) - ((2 - r - ε / 2) * ⟪e, f⟫ + (1 - ε) * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop) c0
    fun ε h0 h1 => (front_products h H he hN (L := 2 - r - ε / 2) (q := 1 - ε) (by linarith) (by linarith only [h0]) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)).1.1
  have A5 := limit (φ := fun ε => (-(r * ((b + 1 - a - 2 * ε) + ⟪e, g⟫ + (1 - ε) * ⟪e, f⟫)) + ((b + 1 - a - 2 * ε) * ⟪e, g⟫ + (1 - ε) * ⟪f, g⟫ + ⟪g, g⟫)) -
      ((b + 1 - a - 2 * ε) * ⟪e, f⟫ + (1 - ε) * ⟪f, f⟫ + ⟪f, g⟫)) (by fun_prop) c0
    fun ε h0 h1 => (front_products h H he hN (L := b + 1 - a - 2 * ε) (q := 1 - ε) (by linarith only [c1, h0, h1]) (by linarith only [h0])
      (by linarith only [a0, c2, h1]) (by linarith only [a0, c1, c2, h1]) (by linarith only [r1, a0, c1, c2, h1]) (by linarith)
      (by linarith only [h0]) (by linarith only [r1, a0, a1, c1, c2, h0, h1])).2
  simp only [hD, hE] at A3 A5
  constructor <;> linarith

/-- The side view toward the end `e` of the diagonal. -/
theorem side_limit (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1)
    (hN : ¬ IsLocallyRupert (univ.image (roof e f g r a b d))) (hE : ⟪e, g⟫ < r) :
    0 ≤ 2 * ⟪e, f⟫ - d * (a + b * ⟪e, f⟫ - ⟪e, g⟫) ∧ 0 ≤ -(d * (a + b * ⟪e, f⟫ - ⟪e, g⟫)) := by
  have hb := H.hb'
  have r1 := H.r1
  have r3 := H.r3
  obtain ⟨-, -, -, d0, d1⟩ := H
  have a2 := abs_nonneg a
  have y0 : 0 < d * (b + 0) := mul_pos d0 (by linarith)
  have hY : d * (b + 0) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith only [d0, d1, y0]) d0.le).trans d1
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
    ⟪e, f⟫ = 0 ∧ ⟪e, g⟫ = a ∧ |a| + |⟪f, g⟫| ≤ 1 - r ∧ ⟪f, f⟫ + |a| + ⟪f, g⟫ ≤ 2 - r ∧
      r * (b + 1) + (b + 1 + |a|) * |a| + ⟪f, f⟫ ≤ ⟪g, g⟫ := by
  have h' : LinearIndependent ℝ ![-e, f, g] := by
    have := h.units_smul ![-1, 1, 1]
    convert this using 1
    funext i; fin_cases i <;> simp
  have hN' : ¬ IsLocallyRupert (univ.image (roof (-e) f g r (-a) b d)) := by rwa [image_neg]
  have he' : ⟪-e, -e⟫ = 1 := by rw [inner_neg_neg, he]
  have r3 := H.r3
  have A := front_limits h H he hN
  have A' := front_limits h' H.neg he' hN'
  simp only [inner_neg_left] at A'
  obtain ⟨p1, p2⟩ := A
  obtain ⟨p1', p2'⟩ := A'
  have B := side_limit h H he hN (by linarith)
  have B' := side_limit h' H.neg he' hN' (by rw [inner_neg_left]; linarith)
  simp only [inner_neg_left] at B'
  obtain ⟨s1, s2⟩ := B
  obtain ⟨s1', s2'⟩ := B'
  have D0 : ⟪e, f⟫ = 0 := by linarith only [s1, s2, s1', s2']
  rw [D0] at p1 p2 p1' p2' s1 s2 s1' s2'
  have E0 : d * (a - ⟪e, g⟫) = 0 := by linarith only [s1, s1']
  have E1 : a - ⟪e, g⟫ = 0 := (mul_eq_zero.1 E0).resolve_left H.d0.ne'
  have E2 : ⟪e, g⟫ = a := by linarith
  have C := height_limits h H he hN D0 E2
  have C' := height_limits h' H.neg he' hN' (by rw [inner_neg_left, D0, neg_zero]) (by rw [inner_neg_left, E2])
  rw [E2] at p1 p2 p1' p2'
  refine ⟨D0, E2, ?_, ?_, ?_⟩
  · rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases ⟪f, g⟫ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith only [p1',
      p2', p1, p2]
  · rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith
  · rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> linarith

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

/-- The shadow along `g` is the tetragon with the diagonals of the base. -/
theorem shadow_lt {n : ℝ³} {t : ℝ} (H : Shape r a b d) (hn : ⟪n, g⟫ = 0) (h1 : |⟪n, e⟫| < t) (h2 : |⟪n, f⟫| < t) (j : Fin 7) :
    |⟪n, roof e f g r a b d j⟫| < t := by
  have hb := H.hb'
  have r1 := H.r1
  have r3 := H.r3
  have d0 := H.d0
  have a0 := abs_nonneg a
  have c1 : 0 ≤ 1 - d * b := by linarith [H.d1]
  have hr : |r * ⟪n, e⟫| < t := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans_lt h1
  fin_cases j <;> simp only [roof, inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right, hn, add_zero, sub_zero, abs_neg, Fin.mk_one, Fin.zero_eta,
    Fin.reduceFinMk, Matrix.cons_val]
  · exact h1
  · have e1 : -⟪n, f⟫ + d * (a * ⟪n, e⟫ + b * ⟪n, f⟫) = (1 - d * b) * -⟪n, f⟫ + d * (a * ⟪n, e⟫) := by ring
    have w1 : |a * ⟪n, e⟫| < b * t := by
      rw [abs_mul]; exact mul_lt_mul'' (by linarith) h1 a0 (abs_nonneg _)
    rw [e1]
    calc _ ≤ (1 - d * b) * |⟪n, f⟫| + d * |a * ⟪n, e⟫| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul d, abs_neg, abs_of_nonneg c1, abs_of_pos d0]
      _ < (1 - d * b) * t + d * (b * t) := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le c1) (mul_lt_mul_of_pos_left w1 d0)
      _ = t := by ring
  · exact h1
  · exact hr
  · exact hr
  · exact h2
  · exact h2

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

/-- The axes of the plane perpendicular to `g`: the shadow of `e`, and the direction perpendicular to `e` and `g`. -/
theorem exists_axes {Z : ℝ} (he : ⟪e, e⟫ = 1) (hZ : 1 ≤ Z ^ 2) (hC : ⟪g, g⟫ = Z ^ 2 + ⟪e, g⟫ ^ 2) (hf : ⟪e, f⟫ = 0) :
    ∃ A N : ℝ³, (⟪A, A⟫ = 1 ∧ ⟪N, N⟫ = 1 ∧ ⟪A, N⟫ = 0) ∧ (⟪A, g⟫ = 0 ∧ ⟪N, g⟫ = 0) ∧ (0 ≤ ⟪A, e⟫ ∧ ⟪A, e⟫ ≤ 1) ∧ ⟪N, e⟫ = 0 ∧
      |⟪A, f⟫| ≤ |⟪e, g⟫| * |⟪f, g⟫| ∧ ⟪N, f⟫ ^ 2 ≤ ⟪f, f⟫ := by
  obtain ⟨J, hJ⟩ : ∃ J, J = ⟪e, g⟫ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ⟪g, g⟫ := ⟨_, rfl⟩
  rw [← hJ, ← hK] at hC
  have hJ2 := sq_nonneg J
  have K0 : 1 ≤ K := by linarith
  have hS : 0 < K * Z ^ 2 := by positivity
  set S := √(K * Z ^ 2) with hSd
  have S2 : S ^ 2 = K * Z ^ 2 := Real.sq_sqrt hS.le
  have S0 : 0 < S := Real.sqrt_pos.2 hS
  have SZ : Z ^ 2 ≤ S := by nlinarith only [hC, S2, S0]
  have S1 : 1 ≤ S := hZ.trans SZ
  set A : ℝ³ := S⁻¹ • (K • e - J • g) with hA
  have Ae : ⟪A, e⟫ = Z ^ 2 / S := by
    rw [hA, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, he, real_inner_comm, ← hJ, hC]; field_simp; ring
  have Ac : ⟪A, g⟫ = 0 := by
    rw [hA, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hK, ← hJ]; ring
  have Af : ⟪A, f⟫ = -(J * ⟪f, g⟫) / S := by
    rw [hA, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hf, real_inner_comm f g]; field_simp; ring
  have AA : ⟪A, A⟫ = 1 := by
    have : ⟪A, A⟫ = S⁻¹ * (K * ⟪A, e⟫ - J * ⟪A, g⟫) := by
      conv_lhs => rw [hA, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
    rw [this, Ae, Ac]; field_simp; linarith only [S2]
  obtain ⟨n, nn, nA, nc⟩ := exists_perp AA (by rw [← hK]; linarith) Ac
  have ne : ⟪n, e⟫ = 0 := by
    have : S * ⟪n, A⟫ = K * ⟪n, e⟫ - J * ⟪n, g⟫ := by
      rw [hA, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]; field_simp
    rw [nA, nc] at this
    have : K * ⟪n, e⟫ = 0 := by linarith only [this]
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  refine ⟨A, n, ⟨AA, nn, by rw [real_inner_comm]; exact nA⟩, ⟨Ac, nc⟩, ⟨?_, ?_⟩, ne, ?_, ?_⟩
  · rw [Ae]; positivity
  · rw [Ae, div_le_one S0]; exact SZ
  · rw [Af, abs_div, abs_neg, abs_of_pos S0, abs_mul, ← hJ]; exact div_le_self (by positivity) S1
  · have := real_inner_mul_inner_self_le n f
    rw [nn] at this
    linarith

/-- The angle: `s = sin t`, `c = cos t`, and `B = ⟪f, f⟫`. -/
theorem exists_angle {B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 3) :
    ∃ s c : ℝ, 0 < s ∧ 0 ≤ c ∧ s ^ 2 = (1 + B) / 4 ∧ c ^ 2 = (3 - B) / 4 :=
  ⟨√((1 + B) / 4), √((3 - B) / 4), Real.sqrt_pos.2 (by linarith), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩

/-- The bounds for the turned diagonal `f`: `p` and `v` are its coordinates before the turn, almost 0 and at most `√B`. -/
theorem turned {B s c v p k Z : ℝ} (s0 : 0 < s) (c0 : 0 ≤ c) (s2 : s ^ 2 = (1 + B) / 4) (c2 : c ^ 2 = (3 - B) / 4) (hB : 0 ≤ B) (hv : v ^ 2 ≤ B)
    (hr : 866 / 1000 < r) (ha : 0 ≤ a) (ha1 : a ≤ 1 - r) (hB' : B ≤ 3 - 2 * r - 2 * a) (hp : |p| ≤ a * (1 - r)) (hZ : 0 < Z)
    (hZ2 : 1 + B + 9 / 5 * a < Z ^ 2) (hk : k * Z = a) :
    s < Z / 2 ∧ k * s ≤ a / 2 ∧ |s * p + c * v| < Z / 2 ∧ |c * p - s * v - k * (s * p + c * v)| < r := by
  have hP : |p| ≤ 14 / 100 * a := hp.trans (by nlinarith only [hr, ha])
  have P0 := abs_nonneg p
  have k0 : 0 ≤ k := by by_contra h; nlinarith only [ha, hZ, hk, h]
  have s1 : s < Z / 2 := by nlinarith only [s0, s2, ha, hZ, hZ2]
  have s3 : s ≤ 1 := by nlinarith only [s0, s2, c2]
  have c3 : c ≤ 1 := by nlinarith only [s0, c0, s2, c2]
  have ks : k * s ≤ a / 2 := by nlinarith only [s0, ha, hZ, hk, s1]
  have hc : |c * v| ≤ s := by
    apply abs_le_of_sq_le_sq _ s0.le
    have := mul_le_mul_of_nonneg_left hv (sq_nonneg c)
    rw [mul_pow, s2]
    rw [c2] at this ⊢
    linarith only [this, sq_nonneg (1 - B)]
  have hs : |s * v| ≤ 3 / 16 + 25 / 48 * B := by
    rw [abs_le]
    constructor <;> linarith only [s2, hv, sq_nonneg (3 * s - 2 * v), sq_nonneg (3 * s + 2 * v)]
  have hsp : |s * p| ≤ s * |p| := by rw [abs_mul, abs_of_pos s0]
  have hcp : |c * p| ≤ |p| := by rw [abs_mul, abs_of_nonneg c0]; exact mul_le_of_le_one_left P0 c3
  have hx : |s * p + c * v| ≤ s * (1 + |p|) := by linarith only [hc, hsp, abs_add_le (s * p) (c * v)]
  refine ⟨s1, ks, hx.trans_lt ?_, ?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, s2]
    have q1 : (1 + |p|) ^ 2 ≤ 1 + 3 / 10 * a := by nlinarith only [hr, ha, ha1, hp, hP, P0]
    have q2 := mul_le_mul_of_nonneg_left q1 (by linarith only [hB] : 0 ≤ (1 + B) / 4)
    nlinarith
  · have y1 : |k * (s * p + c * v)| ≤ a / 2 * (1 + |p|) := by
      rw [abs_mul, abs_of_nonneg k0]
      calc _ ≤ k * (s * (1 + |p|)) := mul_le_mul_of_nonneg_left hx k0
        _ = k * s * (1 + |p|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ks (by positivity)
    have y2 := abs_sub (c * p - s * v) (k * (s * p + c * v))
    have y3 := abs_sub (c * p) (s * v)
    have y4 : a / 2 * |p| ≤ |p| := mul_le_of_le_one_left P0 (by linarith)
    linarith

/-- The section, from the lengths and angles alone, for `0 ≤ a`. For example, `r = 1`, `a = 0`, `b = 3`, `d = 1 / 6` and perpendicular vectors with `⟪e, e⟫ = 1`,
`⟪f, f⟫ = 1 / 4`, `⟪g, g⟫ = 6` satisfy the hypotheses. With `⟪g, g⟫ < 1` they fail (`h3`), and then the section is indeed too small: The last hypothesis is needed for this section. -/
theorem isRupert_of_metric (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (ha : 0 ≤ a) (he : ⟪e, e⟫ = 1) (hD : ⟪e, f⟫ = 0) (hE : ⟪e, g⟫ = a)
    (h1 : a + |⟪f, g⟫| ≤ 1 - r) (h2 : ⟪f, f⟫ + a + ⟪f, g⟫ ≤ 2 - r) (h3 : r * (b + 1) + (b + 1 + a) * a + ⟪f, f⟫ ≤ ⟪g, g⟫) :
    IsRupert (univ.image (roof e f g r a b d)) := by
  have hb := H.hb
  have hb' := H.hb'
  have r1 := H.r1
  have r3 := H.r3
  have r2 := H.r2
  rw [abs_of_nonneg ha] at hb hb'
  have F0 := abs_nonneg ⟪f, g⟫
  have F1 := neg_abs_le ⟪f, g⟫
  have B0 := real_inner_self_nonneg (x := f)
  have ba := mul_nonneg (by linarith only [ha, hb', r1] : 0 ≤ b) ha
  have ra := mul_nonneg (by linarith only [r3] : 0 ≤ r - 866 / 1000) ha
  have hZ2 : 1 + ⟪f, f⟫ + 9 / 5 * a < ⟪g, g⟫ - a ^ 2 := by linarith
  set Z := √(⟪g, g⟫ - a ^ 2) with hZ
  have Z2 : Z ^ 2 = ⟪g, g⟫ - a ^ 2 := Real.sq_sqrt (by linarith only [ha, h3, hb, B0, ba, ra])
  have Zp : 0 < Z := Real.sqrt_pos.2 (by linarith only [ha, h3, hb, B0, ba, ra])
  rw [← Z2] at hZ2
  obtain ⟨A, N, ⟨AA, NN, AN⟩, ⟨Ag, Ng⟩, ⟨Ae0, Ae1⟩, Ne, Af, Nf⟩ := exists_axes (f := f) he (by linarith) (by rw [Z2, hE]; ring) hD
  rw [hE, abs_of_nonneg ha] at Af
  obtain ⟨s, c, s0, c0, s2, c2⟩ := exists_angle B0 (by linarith only [ha, h1, h2, r3, F1])
  have hk : a / Z * Z = a := div_mul_cancel₀ _ Zp.ne'
  obtain ⟨t1, t2, t3, t4⟩ := turned s0 c0 s2 c2 B0 Nf r3 ha (by linarith only [h1, F0]) (by linarith only [h1, h2, F1])
    (Af.trans (mul_le_mul_of_nonneg_left (by linarith only [ha, h1]) ha)) Zp hZ2 hk
  have cr : c < r := lt_of_pow_lt_pow_left₀ 2 (by linarith only [r3]) (by linarith only [r2, B0, c2])
  have k0 : 0 ≤ a / Z := by positivity
  have NA : ⟪N, A⟫ = 0 := by rw [real_inner_comm]; exact AN
  have sc : s * s + c * c = 1 := by linarith only [s2, c2]
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = s • A + c • N := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = c • A - s • N := ⟨_, rfl⟩
  have i1 : ∀ v, ⟪n₁, v⟫ = s * ⟪A, v⟫ + c * ⟪N, v⟫ := fun v => by rw [hn₁, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have i0 : ∀ v, ⟪n₀, v⟫ = c * ⟪A, v⟫ - s * ⟪N, v⟫ := fun v => by rw [hn₀, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hn : Orthonormal ℝ ![n₀, n₁] := by
    refine orthonormal_pair ?_ ?_ ?_
    · rw [i0, hn₀]; simp only [inner_sub_right, inner_smul_right, AA, NN, AN, NA]; linarith only [s2, c2]
    · rw [i1, hn₁]; simp only [inner_add_right, inner_smul_right, AA, NN, AN, NA]; linarith only [s2, c2]
    · rw [i0, hn₁]; simp only [inner_add_right, inner_smul_right, AA, NN, AN, NA]; ring
  have w1 := shadow_lt (e := e) (f := f) (g := g) (n := n₁) (t := Z / 2) H (by rw [i1, Ag, Ng]; ring)
    (by rw [i1, Ne, mul_zero, add_zero, abs_of_nonneg (by positivity)]; exact (mul_le_of_le_one_right s0.le Ae1).trans_lt t1) (by rw [i1]; exact t3)
  have w0 := shadow_lt (e := e) (f := f) (g := g) (n := n₀ - (a / Z) • n₁) (t := r) H
    (by rw [inner_sub_left, real_inner_smul_left, i0, i1, Ag, Ng]; ring)
    (by
      rw [inner_sub_left, real_inner_smul_left, i0, i1, Ne]
      have e1 : c * ⟪A, e⟫ - s * 0 - a / Z * (s * ⟪A, e⟫ + c * 0) = (c - a / Z * s) * ⟪A, e⟫ := by ring
      have x0 : 0 ≤ a / Z * s := mul_nonneg k0 s0.le
      rw [e1, abs_mul, abs_of_nonneg Ae0]
      exact (mul_le_of_le_one_right (abs_nonneg _) Ae1).trans_lt (abs_lt.2 ⟨by linarith only [h1, r3, F0, c0, t2],
        by linarith only [cr, x0]⟩))
    (by rw [inner_sub_left, real_inner_smul_left, i0, i1]; exact t4)
  have hm : ∀ i, roof e f g r a b d i ∈ convexHull ℝ ((univ.image (roof e f g r a b d) : Finset ℝ³) : Set ℝ³) :=
    fun i => subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_univ i)))
  have m0 : e ∈ _ := hm 0
  have m2 : -e ∈ _ := hm 2
  have m3 : -(r • e) + g ∈ _ := hm 3
  have m4 : r • e + g ∈ _ := hm 4
  have hZc : Z • ((a / Z) • e + Z⁻¹ • (g - a • e)) = g := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ Zp.ne', mul_inv_cancel₀ Zp.ne']; module
  refine parallelogramSectionIsRupert _ ![n₀, n₁] ![e, Z⁻¹ • (g - a • e)] (-(r • e)) (2 * r) Z (a / Z) hn
    (orthonormal_pair he ?_ ?_) (interior_nonempty h) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, he, hE, real_inner_comm e g]
    have : ⟪g, g⟫ = Z ^ 2 + a ^ 2 := by linarith only [Z2]
    rw [this]; field_simp; ring
  · simp only [inner_sub_right, inner_smul_right, he, hE]; ring
  · convert (convex_convexHull ℝ _) m0 m2 (by linarith only [r1] : 0 ≤ (1 - r) / 2) (by linarith only [r3] : 0 ≤ (1 + r) / 2) (by ring) using 1; module
  · simp only [Matrix.cons_val]
    convert (convex_convexHull ℝ _) m0 m2 (by linarith only [r3] : 0 ≤ (1 + r) / 2) (by linarith only [r1] : 0 ≤ (1 - r) / 2)
      (by ring) using 1; module
  · simp only [Matrix.cons_val]; rw [hZc]; exact m3
  · simp only [Matrix.cons_val]; rw [hZc]; convert m4 using 1; module
  · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Matrix.cons_val]
    intro i j
    have := abs_lt.1 (w1 i)
    have := abs_lt.1 (w1 j)
    rw [inner_sub_right]; linarith
  · simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, Matrix.cons_val]
    intro i j
    have := abs_lt.1 (w0 i)
    have := abs_lt.1 (w0 j)
    rw [inner_sub_right]; linarith

theorem isRupert_of_unit (h : LinearIndependent ℝ ![e, f, g]) (H : Shape r a b d) (he : ⟪e, e⟫ = 1) : IsRupert (univ.image (roof e f g r a b d)) := by
  by_cases hN : IsLocallyRupert (univ.image (roof e f g r a b d))
  · exact hN.isRupert
  · obtain ⟨h1, h2, h3, h4, h5⟩ := metric h H he hN
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at h3 h4 h5
      exact isRupert_of_metric h H ha he h1 h2 h3 h4 h5
    · rw [abs_of_nonpos ha] at h3 h4 h5
      have h' : LinearIndependent ℝ ![-e, f, g] := by
        have := h.units_smul ![-1, 1, 1]
        convert this using 1
        funext i; fin_cases i <;> simp
      rw [← image_neg]
      exact isRupert_of_metric h' H.neg (by linarith) (by rw [inner_neg_neg, he]) (by rw [inner_neg_left, h1, neg_zero]) (by rw [inner_neg_left, h2]) h3 h4 h5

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
