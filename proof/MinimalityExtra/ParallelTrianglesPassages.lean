module

public import MinimalityExtra.ParallelTrianglesViews

/-!
# Two finite passages of a solid with two parallel triangles and a tip

The solid is `ParallelTriangles.solid a b c h₀ h₁ h₂ m`, and the three products of `a`, `b`, `c` are equal to `-t`.

- `isRupert_of_turn`: turn the copy about the axis `c`. The solid and the copy are seen along two different directions that are perpendicular to `c`.
- `isRupert_of_chord`: `ContactMirror.isRupert_of_chord` for the chord from `a` to `b` and the vertices `c` and `H - m c`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ParallelTriangles

open ContactPassage ContactMirror AffineFamily

variable {a b c e w : ℝ³} {h₀ h₁ h₂ m t : ℝ} {V : Finset ℝ³}

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

/-! ## Points on the screen -/

/-- Points with the same place on the screen differ by a multiple of the direction of the view. -/
theorem screen_eq (hec : ⟪e, c⟫ = 0) (he : e ≠ 0) (hc : c ≠ 0) {x y : ℝ³} (h1 : ⟪e, x⟫ = ⟪e, y⟫) (h2 : ⟪c, x⟫ = ⟪c, y⟫) : ∃ r : ℝ, x = y + r • cross e c := by
  have k1 : ∀ z, det3 z c (cross e c) = ⟪e, z⟫ * ⟪c, c⟫ - ⟪c, z⟫ * ⟪e, c⟫ := fun z => by coords
  have k2 : ∀ z, det3 e z (cross e c) = ⟪c, z⟫ * ⟪e, e⟫ - ⟪e, z⟫ * ⟪e, c⟫ := fun z => by coords
  have k3 : det3 e c (cross e c) = ⟪e, e⟫ * ⟪c, c⟫ := by rw [k1, hec, mul_zero, sub_zero]
  have k4 : det3 e c (cross e c) ≠ 0 := by rw [k3]; exact mul_ne_zero (real_inner_self_pos.2 he).ne' (real_inner_self_pos.2 hc).ne'
  have k6 : det3 (x - y) c (cross e c) = 0 := by rw [k1, inner_sub_right, inner_sub_right, h1, h2]; ring
  have k7 : det3 e (x - y) (cross e c) = 0 := by rw [k2, inner_sub_right, inner_sub_right, h1, h2]; ring
  have k5 := cramer e c (cross e c) (x - y)
  rw [k6, k7, zero_smul, zero_smul, zero_add, zero_add] at k5
  refine ⟨(det3 e c (cross e c))⁻¹ * det3 e c (x - y), ?_⟩
  rw [mul_smul, ← k5, inv_smul_smul₀ k4]; abel

/-- A point strictly inside a triangle of the screen. -/
theorem under_tri {k₀ k₁ k₂ y : ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (m0 : k₀ ∈ V) (m1 : k₁ ∈ V) (m2 : k₂ ∈ V) (hD : det3 (k₁ - k₀) (k₂ - k₀) w ≠ 0)
    {X Y r : ℝ} (hy : y = k₀ + X • (k₁ - k₀) + Y • (k₂ - k₀) + r • w) (hX : 0 < X) (hY : 0 < Y) (hXY : X + Y < 1) : Under V w y := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hD (z - k₀)
  refine under_of_combo (k := ![k₀, k₁, k₂]) (c := ![1 - X - Y, X, Y]) (a := ![1 - z0 - z1, z0, z1]) (r := -z2) (s := -r) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ m0, subset_convexHull ℝ _ m1, subset_convexHull ℝ _ m2]
  · intro i; fin_cases i
    exacts [show 0 < 1 - X - Y by linarith, hX, hY]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [sub_eq_iff_eq_add.1 hz']; module
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hy]; module

/-- A point strictly inside a convex quadrilateral of the screen. The corner `k₂` has the coordinates `(A, B)` with respect to `k₀`, `k₁`, `k₃`. -/
theorem under_quad4 {k₀ k₁ k₂ k₃ y : ℝ³} (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (m0 : k₀ ∈ V) (m1 : k₁ ∈ V) (m2 : k₂ ∈ V) (m3 : k₃ ∈ V)
    (hD : det3 (k₁ - k₀) (k₃ - k₀) w ≠ 0) {A B s X Y r : ℝ} (h2 : k₂ = k₀ + A • (k₁ - k₀) + B • (k₃ - k₀) + s • w) (hy : y = k₀ + X • (k₁ - k₀) + Y • (k₃ - k₀) + r • w)
    (hA : 0 < A) (hB : 0 < B) (hAB : 1 < A + B) (hX : 0 < X) (hY : 0 < Y) (e1 : B * X + (1 - A) * Y < B) (e2 : (1 - B) * X + A * Y < A) : Under V w y := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨z0, z1, z2, hz'⟩ := exists_coord hD (z - k₀)
  have hS : 0 < A + B - 1 := by linarith
  obtain ⟨q, t1, t2⟩ : ∃ q, max 0 ((X + Y - 1) / (A + B - 1)) < q ∧ q < min (X / A) (Y / B) := by
    refine exists_between (max_lt (lt_min (by positivity) (by positivity)) (lt_min ?_ ?_))
    · rw [div_lt_div_iff₀ hS hA]; linarith
    · rw [div_lt_div_iff₀ hS hB]; linarith
  rw [max_lt_iff, div_lt_iff₀ hS] at t1
  rw [lt_min_iff, lt_div_iff₀ hA, lt_div_iff₀ hB] at t2
  refine under_of_combo (k := ![k₀, k₁, k₃, k₂]) (c := ![1 - X - Y + q * (A + B - 1), X - q * A, Y - q * B, q]) (a := ![1 - z0 - z1, z0, z1, 0]) (r := -z2) (s := q * s - r) ?_ ?_ ?_ ?_ hz ?_ ?_
  · intro i; fin_cases i
    exacts [subset_convexHull ℝ _ m0, subset_convexHull ℝ _ m1, subset_convexHull ℝ _ m3, subset_convexHull ℝ _ m2]
  · intro i; fin_cases i
    exacts [show 0 < 1 - X - Y + q * (A + B - 1) by linarith [t1.2], show 0 < X - q * A by linarith [t2.1], show 0 < Y - q * B by linarith [t2.2], t1.1]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [sub_eq_iff_eq_add.1 hz']; module
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hy, h2]; module

/-! ## A small turn of the screen -/

/-- The image of `c + y` after a turn about `c` in the plane of the screen spanned by `e` and `c`. The angle is small with `k`. -/
noncomputable def turned (e c : ℝ³) (k : ℝ) (y : ℝ³) : ℝ³ :=
  c + (y - (2 * ⟪e, y⟫ / ⟪e, e⟫) • e + (2 * (⟪e, y⟫ - k * ⟪c, y⟫) / (⟪e, e⟫ + k ^ 2 * ⟪c, c⟫)) • (e + k • c))

/-- The turn is an isometry, as a product of two reflections. -/
theorem isometry_turned (hec : ⟪e, c⟫ = 0) (he : e ≠ 0) (k : ℝ) : Isometry (turned e c k) := by
  have h0 := real_inner_self_pos.2 he
  have R : ∀ n y : ℝ³, (ℝ ∙ n)ᗮ.reflection y = y - (2 * ⟪n, y⟫ / ⟪n, n⟫) • n := fun n y => by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, real_inner_self_eq_norm_sq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    module
  have e1 : turned e c k = fun y => c + (ℝ ∙ (e + k • c))ᗮ.reflection ((ℝ ∙ e)ᗮ.reflection y) := by
    funext y
    rw [R, R, turned]
    have k1 : ⟪e + k • c, e + k • c⟫ = ⟪e, e⟫ + k ^ 2 * ⟪c, c⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e c, hec]; ring
    have k2 : ⟪e + k • c, y - (2 * ⟪e, y⟫ / ⟪e, e⟫) • e⟫ = -(⟪e, y⟫ - k * ⟪c, y⟫) := by
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e c, hec]
      field_simp; ring
    rw [k1, k2, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
  rw [e1]
  exact (IsometryEquiv.addLeft c).isometry.comp ((LinearIsometryEquiv.isometry _).comp (LinearIsometryEquiv.isometry _))

theorem tendsto_turned (he : e ≠ 0) (y : ℝ³) : Tendsto (fun k => turned e c k y) (𝓝[>] 0) (𝓝 (c + y)) := by
  have h0 := real_inner_self_pos.2 he
  have : ContinuousAt (fun k => turned e c k y) 0 := by
    unfold turned
    have : ⟪e, e⟫ + (0 : ℝ) ^ 2 * ⟪c, c⟫ ≠ 0 := by simpa using h0.ne'
    fun_prop (disch := assumption)
  have h1 := this.tendsto
  rw [show turned e c 0 y = c + y by simp [turned]] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem inner_e_turned (hec : ⟪e, c⟫ = 0) (he : e ≠ 0) (k : ℝ) (y : ℝ³) :
    ⟪e, turned e c k y⟫ = -⟪e, y⟫ + 2 * (⟪e, y⟫ - k * ⟪c, y⟫) / (⟪e, e⟫ + k ^ 2 * ⟪c, c⟫) * ⟪e, e⟫ := by
  have h0 := (real_inner_self_pos.2 he).ne'
  simp only [turned, inner_add_right, inner_sub_right, real_inner_smul_right, hec]
  rw [div_mul_cancel₀ _ h0]; ring

theorem inner_c_turned (hec : ⟪e, c⟫ = 0) (k : ℝ) (y : ℝ³) :
    ⟪c, turned e c k y⟫ = ⟪c, c⟫ + ⟪c, y⟫ + 2 * (⟪e, y⟫ - k * ⟪c, y⟫) / (⟪e, e⟫ + k ^ 2 * ⟪c, c⟫) * (k * ⟪c, c⟫) := by
  simp only [turned, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm e c, hec]; ring

/-! ## The copy turned about the axis `c` -/

/-- A vector perpendicular to `c` with given products with `a` and `b`. -/
theorem exists_horizontal (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (x y : ℝ) :
    ∃ e : ℝ³, ⟪e, a⟫ = x ∧ ⟪e, b⟫ = y ∧ ⟪e, c⟫ = 0 ∧
      det3 a b c ^ 2 * ⟪e, e⟫ = (‖b‖ ^ 2 * ‖c‖ ^ 2 - t ^ 2) * x ^ 2 + 2 * (t ^ 2 + t * ‖c‖ ^ 2) * (x * y) + (‖a‖ ^ 2 * ‖c‖ ^ 2 - t ^ 2) * y ^ 2 := by
  have k1 : ⟪x • cross b c + y • cross c a, a⟫ = det3 a b c * x := by coords
  have k2 : ⟪x • cross b c + y • cross c a, b⟫ = det3 a b c * y := by coords
  have k3 : ⟪x • cross b c + y • cross c a, c⟫ = 0 := by coords
  have k4 : ⟪x • cross b c + y • cross c a, x • cross b c + y • cross c a⟫ = (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ ^ 2) * x ^ 2 +
      2 * (⟪b, c⟫ * ⟪a, c⟫ - ⟪a, b⟫ * ⟪c, c⟫) * (x * y) + (⟪a, a⟫ * ⟪c, c⟫ - ⟪a, c⟫ ^ 2) * y ^ 2 := by coords
  refine ⟨(det3 a b c)⁻¹ • (x • cross b c + y • cross c a), ?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, k1, inv_mul_cancel_left₀ hdet]
  · rw [real_inner_smul_left, k2, inv_mul_cancel_left₀ hdet]
  · rw [real_inner_smul_left, k3, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_right, k4, hab, hbc, hac, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp; ring

/-- A stronger, simpler form of the last hypothesis of `isRupert_of_turn`. -/
theorem turn_test {A B C u v : ℝ} (ht : 0 ≤ t) (huv : u < v) (hv : v + u ≤ 2) (hC : 0 < C) (h : (B + t) * (1 - v ^ 2) < (A + t) * (1 - u ^ 2)) :
    (B - A) * (1 - u ^ 2) * C < (v - u) * (((B + t) * C - t * (C + t)) * (v + u) + 2 * (t * (C + t))) := by
  have hg : 0 ≤ t * (C + t) := by positivity
  linarith [mul_pos hC (sub_pos.2 h), mul_nonneg hg (mul_nonneg (sub_nonneg.2 huv.le) (sub_nonneg.2 hv))]

/-- Two horizontal vectors of the same length: The first one is for the solid, the second one, `q` times shorter than in the picture of the copy, for the copy. -/
theorem exists_pair (hdet : det3 a b c ≠ 0) (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hle : ‖a‖ ≤ ‖b‖)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) (hN : (‖b‖ ^ 2 - ‖a‖ ^ 2) * (1 - u ^ 2) * ‖c‖ ^ 2 < (v - u) * (((‖b‖ ^ 2 + t) * ‖c‖ ^ 2 - t * (‖c‖ ^ 2 + t)) * (v + u) + 2 * (t * (‖c‖ ^ 2 + t)))) :
    ∃ (e e' : ℝ³) (q : ℝ), ⟪e, a⟫ = 1 ∧ ⟪e, b⟫ = u ∧ ⟪e, c⟫ = 0 ∧ ⟪e', a⟫ = q * v ∧ ⟪e', b⟫ = q ∧ ⟪e', c⟫ = 0 ∧ ‖e‖ = ‖e'‖ ∧ q < 1 ∧ u < q * v := by
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_horizontal hdet hab hbc hac 1 u
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_horizontal hdet hab hbc hac v 1
  have hD : 0 < det3 a b c ^ 2 := by positivity
  have hv0 : 0 < v := by linarith
  have hC : 0 < ‖c‖ ^ 2 := by
    have : c ≠ 0 := fun h => hdet (by rw [h]; simp [det3])
    have := norm_pos_iff.2 this; positivity
  have ga := sq_lt (det3_rotate (det3_swap hdet)) (t := t) (a := a) (b := c) (c := b) hac
  have gb := sq_lt (det3_rotate hdet) (t := t) (a := b) (b := c) (c := a) hbc
  have hab2 : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hf : 0 < ‖f‖ := norm_pos_iff.2 fun h => by rw [h, inner_zero_left] at f2; exact zero_ne_one f2
  rw [real_inner_self_eq_norm_sq] at e4 f4
  have hg : 0 ≤ t * (‖c‖ ^ 2 + t) := by positivity
  have n1 : ‖e‖ ^ 2 < ‖f‖ ^ 2 := by
    refine lt_of_mul_lt_mul_left ?_ hD.le
    rw [e4, f4]
    linarith
  have n2 : u ^ 2 * ‖f‖ ^ 2 < v ^ 2 * ‖e‖ ^ 2 := by
    refine lt_of_mul_lt_mul_left (a := det3 a b c ^ 2) ?_ hD.le
    have s1 : det3 a b c ^ 2 * (u ^ 2 * ‖f‖ ^ 2) = u ^ 2 * (det3 a b c ^ 2 * ‖f‖ ^ 2) := by ring
    have s2 : det3 a b c ^ 2 * (v ^ 2 * ‖e‖ ^ 2) = v ^ 2 * (det3 a b c ^ 2 * ‖e‖ ^ 2) := by ring
    rw [s1, s2, e4, f4]
    have p1 : 0 < v ^ 2 - u ^ 2 := by nlinarith
    have p2 : 0 ≤ v ^ 2 * (1 - u ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    have p3 := mul_nonneg p2 (mul_nonneg (sub_nonneg.2 hab2) hC.le)
    have p4 := mul_pos p1 (sub_pos.2 ga)
    have p5 : 0 ≤ 2 * (t ^ 2 + t * ‖c‖ ^ 2) * (u * v * (v - u)) := mul_nonneg (by nlinarith) (mul_nonneg (mul_nonneg hu hv0.le) (by linarith))
    linarith
  refine ⟨e, (‖e‖ / ‖f‖) • f, ‖e‖ / ‖f‖, e1, e2, e3, by rw [real_inner_smul_left, f1], by rw [real_inner_smul_left, f2, mul_one], by rw [real_inner_smul_left, f3, mul_zero], ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hf.ne']
  · rw [div_lt_one hf]; exact lt_of_pow_lt_pow_left₀ 2 hf.le n1
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hf]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow]; linarith

set_option maxHeartbeats 1000000 in
/-- **The copy turned about the axis `c`.** The three products are `-t`. On the screen, `c` is vertical. The horizontal coordinates of `a`, `b` are `1`, `u` for the solid, and `q v`, `q` for the copy. The number `H`
is the height of the two upper vertices of the small triangle, if the height is `0` at `a` and `b` and `1` at `c`. After the turn, a small rotation of the screen about `c` moves all vertices except `c` strictly inside. -/
theorem isRupert_of_turn (hdet : det3 a b c ≠ 0) (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hle : ‖a‖ ≤ ‖b‖)
    (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h0' : h₀ < 1) (h2' : h₂ < 1) (hR : 0 ≤ h₀ + h₁ + h₂ - m - 1) (h0m : 1 ≤ h₀ + m) (h01 : 1 - h₀ ≤ h₁ - m)
    {u v H : ℝ} (hH : H = h₂ - t * (h₀ + h₁ + h₂ - m - 1) / (‖c‖ ^ 2 + t)) (hHm : m < H) (hu : 0 ≤ u) (huv : u < v) (hv : v < 1)
    (hv1 : h₁ + (h₀ - m) * v + H * v ≤ 1) (hv2 : h₁ + (h₀ - m) * v ≤ h₀ + (h₁ - m) * u)
    (hN : (‖b‖ ^ 2 - ‖a‖ ^ 2) * (1 - u ^ 2) * ‖c‖ ^ 2 < (v - u) * (((‖b‖ ^ 2 + t) * ‖c‖ ^ 2 - t * (‖c‖ ^ 2 + t)) * (v + u) + 2 * (t * (‖c‖ ^ 2 + t)))) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  obtain ⟨e, e', q, ea, eb, ec, fa, fb, fc, hn, hq1, huq⟩ := exists_pair hdet ht hab hbc hac hle hu huv hv hN
  have hv0 : 0 < v := by linarith
  have hq0 : 0 < q := by by_contra! h; linarith [mul_nonpos_of_nonpos_of_nonneg h hv0.le]
  have hc0 : c ≠ 0 := fun h => hdet (by rw [h]; simp [det3])
  have he0 : e ≠ 0 := fun h => by rw [h, inner_zero_left] at ea; exact zero_ne_one ea
  have hC := real_inner_self_pos.2 hc0
  have hE := real_inner_self_pos.2 he0
  rw [← real_inner_self_eq_norm_sq] at hH
  obtain ⟨C, hCd⟩ : ∃ C, C = ⟪c, c⟫ := ⟨_, rfl⟩
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  -- the reflection that exchanges `e` and `e'`
  let g := (ℝ ∙ (e - e'))ᗮ.reflection
  have ge : g e = e' := Submodule.reflection_sub hn
  have gc : g c = c := Submodule.reflection_mem_subspace_eq_self (by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, ec, fc, sub_self])
  have gin : ∀ x y, ⟪x, g y⟫ = ⟪g x, y⟫ := fun x y => by
    rw [← LinearIsometryEquiv.inner_map_map g x (g y)]
    congr 1
    exact Submodule.reflection_reflection _ y
  have gx : ∀ y, ⟪e, g y⟫ = ⟪e', y⟫ := fun y => by rw [gin, ge]
  have gy : ∀ y, ⟪c, g y⟫ = ⟪c, y⟫ := fun y => by rw [gin, gc]
  have hV := solid_interior (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) (m := m) hdet
  have m0 : (0 : ℝ³) ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have ma : a ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mb : b ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mc : c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mD : h₀ • a + (h₁ - m) • b + h₂ • c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have hu1 : 0 < 1 - u := by linarith
  have hCt : 0 < C + t := by rw [hCd]; linarith
  have hHC : H * (C + t) = h₂ * (C + t) - t * (h₀ + h₁ + h₂ - m - 1) := by rw [hH, ← hCd]; field_simp
  have hH1 : H < 1 := by
    have : 0 ≤ t * (h₀ + h₁ + h₂ - m - 1) / (⟪c, c⟫ + t) := by rw [← hCd]; positivity
    linarith
  -- area
  have area : ∀ x y : ℝ³, det3 x y (cross e c) = ⟪e, x⟫ * ⟪c, y⟫ - ⟪c, x⟫ * ⟪e, y⟫ := fun x y => by coords
  have D1 : det3 (a - b) (c - b) (cross e c) ≠ 0 := by
    rw [area, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right, ea, eb, ec, ca, cb, ← hCd]
    have := mul_pos hu1 hCt
    intro h; linarith
  have D2 : det3 (a - 0) (c - 0) (cross e c) ≠ 0 := by
    rw [sub_zero, sub_zero, area, ea, ec, ca, ← hCd, mul_zero, sub_zero, one_mul]; rw [hCd]; exact hC.ne'
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = h₀ + (h₁ - m) * u := ⟨_, rfl⟩
  have hB0 : 0 ≤ (h₁ - m) * u := mul_nonneg (by linarith) hu
  -- coordinates of the points in the quadrilateral
  have coord : ∀ y : ℝ³, ∃ r : ℝ, y = b + ((⟪e, y⟫ - u + u * ((⟪c, y⟫ + t) / (C + t))) / (1 - u)) • (a - b) + ((⟪c, y⟫ + t) / (C + t)) • (c - b) + r • cross e c := fun y => by
    refine screen_eq ec he0 hc0 ?_ ?_
    · simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ea, eb, ec]; field_simp; ring
    · simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ca, cb, ← hCd]; field_simp; ring
  have quad : ∀ y : ℝ³, ∀ s Y : ℝ, ⟪e, y⟫ = s → ⟪c, y⟫ + t = Y * (C + t) → 0 < Y → u < s → H * s + (1 - X₀) * Y < H → (1 - H) * s + X₀ * Y < X₀ →
      Under (solid a b c h₀ h₁ h₂ m) (cross e c) y := by
    intro y s Y hs hY Y0 us k1 k2
    obtain ⟨r, hr⟩ := coord y
    obtain ⟨r', hr'⟩ := coord (h₀ • a + (h₁ - m) • b + h₂ • c)
    have i1 : ⟪e, h₀ • a + (h₁ - m) • b + h₂ • c⟫ = X₀ := by simp only [inner_add_right, real_inner_smul_right, ea, eb, ec, hX₀]; ring
    have i2 : (⟪c, h₀ • a + (h₁ - m) • b + h₂ • c⟫ + t) / (C + t) = H := by
      rw [div_eq_iff hCt.ne', hHC]; simp only [inner_add_right, real_inner_smul_right, ca, cb, ← hCd]; ring
    rw [i1, i2] at hr'
    rw [hs, hY, mul_div_cancel_right₀ _ hCt.ne'] at hr
    have uY := mul_nonneg hu Y0.le
    have uH := mul_nonneg hu (show 0 ≤ H by linarith)
    refine under_quad4 hV mb ma mD mc D1 hr' hr (div_pos (by linarith [mul_nonneg hu1.le (show 0 ≤ 1 - H by linarith)]) hu1) (by linarith) ?_ (div_pos (by linarith) hu1) Y0 ?_ ?_
    · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hu1]; linarith
    · rw [← sub_pos, show H - (H * ((s - u + u * Y) / (1 - u)) + (1 - (X₀ - u + u * H) / (1 - u)) * Y) = (H - (H * s + (1 - X₀) * Y)) / (1 - u) by field_simp; ring]
      exact div_pos (by linarith) hu1
    · rw [← sub_pos, show (X₀ - u + u * H) / (1 - u) - ((1 - H) * ((s - u + u * Y) / (1 - u)) + (X₀ - u + u * H) / (1 - u) * Y) = (X₀ - ((1 - H) * s + X₀ * Y)) / (1 - u) by field_simp; ring]
      exact div_pos (by linarith) hu1
  -- the three vertices of the small triangle
  have Av := mul_pos (show 0 < h₀ - m by linarith) hv0
  have s0 : 0 < h₁ + (h₀ - m) * v := by linarith
  have av : v < h₁ - m + h₀ * v := by linarith [mul_pos (sub_pos.2 h0') (sub_pos.2 hv)]
  have mv : 0 < m * (1 - v) := mul_pos hm (by linarith)
  have xy : ∀ x : ℝ, 0 < x → q * x < x := fun x hx => by linarith [mul_pos (sub_pos.2 hq1) hx]
  have x1 := xy _ s0
  have x2 := xy _ (show 0 < h₁ - m + h₀ * v by linarith)
  have x3 := xy _ (show 0 < h₁ + h₀ * v by linarith [mul_pos hm hv0])
  have y2 := mul_lt_mul_of_pos_left av hq0
  have hH0 : 0 < H := by linarith
  have mq := mul_pos hq0 mv
  have a0 : q * (h₁ + (h₀ - m) * v) < X₀ := by linarith
  have a1 : q * (h₁ - m + h₀ * v) < X₀ := by linarith
  have b0 := mul_pos hH0 (sub_pos.2 a0)
  have b1 := mul_pos (sub_pos.2 hH1) (sub_pos.2 a0)
  have c0 := mul_pos hH0 (sub_pos.2 a1)
  have c1 := mul_pos (sub_pos.2 hH1) (sub_pos.2 a1)
  have Q0 : Under (solid a b c h₀ h₁ h₂ m) (cross e c) (g ((h₀ - m) • a + h₁ • b + h₂ • c)) := by
    refine quad _ (q * (h₁ + (h₀ - m) * v)) H ?_ ?_ hH0 ?_ ?_ ?_
    · rw [gx]; simp only [inner_add_right, real_inner_smul_right, fa, fb, fc]; ring
    · rw [gy, hHC]; simp only [inner_add_right, real_inner_smul_right, ca, cb, ← hCd]; ring
    · linarith
    · linarith
    · linarith
  have Q1 : Under (solid a b c h₀ h₁ h₂ m) (cross e c) (g (h₀ • a + (h₁ - m) • b + h₂ • c)) := by
    refine quad _ (q * (h₁ - m + h₀ * v)) H ?_ ?_ hH0 ?_ ?_ ?_
    · rw [gx]; simp only [inner_add_right, real_inner_smul_right, fa, fb, fc]; ring
    · rw [gy, hHC]; simp only [inner_add_right, real_inner_smul_right, ca, cb, ← hCd]; ring
    · linarith
    · linarith
    · linarith
  have Q2 : Under (solid a b c h₀ h₁ h₂ m) (cross e c) (g (h₀ • a + h₁ • b + (h₂ - m) • c)) := by
    have k0 : H * (h₁ + h₀ * v) ≤ H - (1 - X₀) * (H - m) := by
      linarith [mul_nonneg hm.le (show 0 ≤ 1 - (h₁ + (h₀ - m) * v) - H * v by linarith), mul_nonneg (sub_nonneg.2 hHm.le) (show 0 ≤ X₀ - (h₁ + (h₀ - m) * v) by linarith)]
    have k1 : H * (q * (h₁ + h₀ * v)) + (1 - X₀) * (H - m) < H := by linarith [mul_pos hH0 (sub_pos.2 x3)]
    refine quad _ (q * (h₁ + h₀ * v)) (H - m) ?_ ?_ (by linarith) ?_ k1 ?_
    · rw [gx]; simp only [inner_add_right, real_inner_smul_right, fa, fb, fc]; ring
    · rw [gy, sub_mul, hHC]; simp only [inner_add_right, real_inner_smul_right, ca, cb, ← hCd]; ring
    · linarith [mul_pos hq0 hm]
    · have k2 : 0 < X₀ + H - 1 := by linarith
      refine lt_of_mul_lt_mul_left (a := H) ?_ hH0.le
      linarith [mul_pos (sub_pos.2 hH1) (sub_pos.2 k1), mul_pos k2 hm]
  -- the small rotation of the screen
  have F : ∀ y : ℝ³, Under (solid a b c h₀ h₁ h₂ m) (cross e c) (g y) → ∀ᶠ k in 𝓝[>] (0 : ℝ), Under (solid a b c h₀ h₁ h₂ m) (cross e c) (turned e c k (g y - c)) := fun y hy => by
    have := tendsto_turned (c := c) he0 (g y - c)
    rw [add_sub_cancel] at this
    exact hy.eventually tendsto_const_nhds this
  have side : ∀ y : ℝ³, ⟪c, y⟫ = -t → u < ⟪e', y⟫ → ⟪e', y⟫ < 1 → ∀ᶠ k in 𝓝[>] (0 : ℝ), Under (solid a b c h₀ h₁ h₂ m) (cross e c) (turned e c k (g y - c)) := fun y y1 y2 y3 => by
    have T := tendsto_turned (c := c) he0 (g y - c)
    rw [add_sub_cancel] at T
    have T1 : Tendsto (fun k => ⟪e, turned e c k (g y - c)⟫) (𝓝[>] 0) (𝓝 ⟪e', y⟫) := by rw [← gx]; exact tendsto_const_nhds.inner T
    have T2 : Tendsto (fun k => (⟪c, turned e c k (g y - c)⟫ + t) / (C + t)) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_const_nhds (x := c)).inner T).add_const t |>.div_const (C + t)
      rwa [gy, y1, neg_add_cancel, zero_div] at this
    have T3 := T1.add (T2.const_mul u)
    have T4 := T1.add T2
    rw [mul_zero, add_zero] at T3
    rw [add_zero] at T4
    filter_upwards [T3.eventually_const_lt y2, T4.eventually_lt_const y3, self_mem_nhdsWithin] with k k1 k2 (k3 : 0 < k)
    obtain ⟨r, hr⟩ := coord (turned e c k (g y - c))
    refine under_tri hV mb ma mc D1 hr (div_pos (by linarith) hu1) (div_pos ?_ hCt) ?_
    · rw [inner_c_turned ec, inner_sub_right, inner_sub_right, gx, gy, y1, ec, sub_zero]
      have p1 : 0 < ⟪e', y⟫ - k * (-t - ⟪c, c⟫) := by linarith [mul_pos k3 (show 0 < t + ⟪c, c⟫ by linarith)]
      have p2 : 0 < 2 * (⟪e', y⟫ - k * (-t - ⟪c, c⟫)) / (⟪e, e⟫ + k ^ 2 * ⟪c, c⟫) * (k * ⟪c, c⟫) := by positivity
      linarith
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hu1]; linarith
  have tip : ∀ᶠ k in 𝓝[>] (0 : ℝ), Under (solid a b c h₀ h₁ h₂ m) (cross e c) (turned e c k (g 0 - c)) := by
    have T : Tendsto (fun k : ℝ => 2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * ⟪e, e⟫ + (2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * (k * C) + 2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * ⟪e, e⟫ * t) / C) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun k : ℝ => 2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * ⟪e, e⟫ + (2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * (k * C) + 2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * ⟪e, e⟫ * t) / C) 0 := by
        have : ⟪e, e⟫ + (0 : ℝ) ^ 2 * C ≠ 0 := by simpa using hE.ne'
        fun_prop (disch := assumption)
      have h := this.tendsto
      simp only [zero_mul, mul_zero, zero_div, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [T.eventually_lt_const one_pos, self_mem_nhdsWithin] with k k1 (k3 : 0 < k)
    have hC' : 0 < C := by rw [hCd]; exact hC
    have p1 : 0 < 2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) := by positivity
    obtain ⟨r, hr⟩ : ∃ r : ℝ, turned e c k (g 0 - c) = 0 + (2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * ⟪e, e⟫) • (a - 0) +
        ((2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * (k * C) + 2 * (k * C) / (⟪e, e⟫ + k ^ 2 * C) * ⟪e, e⟫ * t) / C) • (c - 0) + r • cross e c := by
      refine screen_eq ec he0 hc0 ?_ ?_
      · rw [inner_e_turned ec he0]
        simp only [map_zero, inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right, ea, ec, ← hCd]; ring
      · rw [inner_c_turned ec]
        simp only [map_zero, inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right, ca, ec, ← hCd]; field_simp; ring
    exact under_tri hV m0 ma mc D2 hr (by positivity) (by positivity) k1
  obtain ⟨k, ⟨⟨⟨⟨⟨I0, Ia⟩, Ib⟩, J0⟩, J1⟩, J2⟩⟩ := (((((tip.and (side a ca (by rw [fa]; exact huq) (by rw [fa]; linarith [xy v hv0]))).and
    (side b cb (by rw [fb]; linarith [mul_pos hq0 (sub_pos.2 hv)]) (by rw [fb]; exact hq1))).and (F _ Q0)).and (F _ Q1)).and (F _ Q2)).exists
  have hiso : Isometry fun x => turned e c k (g x - c) := (isometry_turned ec he0 k).comp ((IsometryEquiv.subRight c).isometry.comp g.isometry)
  refine isRupert_of_any_segment (w := cross e c) hiso (p := c) (q := c) hV (subset_convexHull ℝ _ mc) (subset_convexHull ℝ _ mc) fun y hy => ?_
  simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr I0
  · exact .inr Ia
  · exact .inr Ib
  · refine .inl ?_
    have : turned e y k (g y - y) = y := by rw [gc, sub_self]; simp [turned]
    rw [this]; exact left_mem_segment ℝ _ _
  · exact .inr J0
  · exact .inr J1
  · exact .inr J2

/-! ## The chord from `a` to `b` -/

theorem linearIndependent_of_det3 {x y z : ℝ³} (h : det3 x y z ≠ 0) : LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have h3 := congrArg (fun v : ℝ³ => v 0) hg
  have h4 := congrArg (fun v : ℝ³ => v 1) hg
  have h5 := congrArg (fun v : ℝ³ => v 2) hg
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h3 h4 h5
  intro i
  refine (mul_eq_zero.1 (?_ : g i * det3 x y z = 0)).resolve_right h
  simp only [det3]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (y 1 * z 2 - y 2 * z 1) * h3 + (y 2 * z 0 - y 0 * z 2) * h4 + (y 0 * z 1 - y 1 * z 0) * h5
  · linear_combination (z 1 * x 2 - z 2 * x 1) * h3 + (z 2 * x 0 - z 0 * x 2) * h4 + (z 0 * x 1 - z 1 * x 0) * h5
  · linear_combination (x 1 * y 2 - x 2 * y 1) * h3 + (x 2 * y 0 - x 0 * y 2) * h4 + (x 0 * y 1 - x 1 * y 0) * h5

/-- **The chord from `a` to `b`** and the vertices `c` and `H - m c`. Let `U = (‖a‖² + ‖b‖² + 2 t) / 4` and `4 U d = ‖b‖² - ‖a‖²`. The number `L` is determined by the direction of the view. The hypothesis
`h₀ - h₁ < L < (h₀ - m) + (h₁ - m)` says that the three other vertices are strictly inside. -/
theorem isRupert_of_long_chord (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t)
    (hm : 1 / 2 ≤ m) (h2 : m < h₂) (h0' : h₀ < 1) (h10 : h₁ ≤ h₀) {U d L : ℝ}
    (hU : U = (‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t) / 4) (hdU : 4 * (U * d) = ‖b‖ ^ 2 - ‖a‖ ^ 2) (hd : U * d ≠ 0)
    (hL : L * ((h₀ - h₁) * (‖c‖ ^ 2 + t + U * (1 - d ^ 2)) - (h₀ + h₁ + h₂ - m - 1) * d * (‖c‖ ^ 2 + t)) =
      (h₀ + h₁ + h₂ - m - 1) * ((h₀ - h₁) * (‖c‖ ^ 2 + t) - (h₀ + h₁ + h₂ - m - 1) * d * ‖c‖ ^ 2))
    (hL1 : h₀ - h₁ < L) (hL2 : L < h₀ + h₁ - 2 * m) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨R, hRd⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by linarith
  rw [← hRd] at hL
  obtain ⟨M, hM⟩ : ∃ M : ℝ³, M = (1 / 2 : ℝ) • (a + b) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ³, C = (1 / 2 : ℝ) • (a - b) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ³, p = c - M := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ³, s = R • c + (h₀ - h₁) • C := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ³, A = h₀ • a + h₁ • b + (h₂ - m) • c - M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = h₀ + h₁ - 1 - L := ⟨_, rfl⟩
  have hW : r • p + A = s - L • p := by rw [hA, hs, hp, hr, hC, hM, hRd]; module
  have ba : ⟪b, a⟫ = -t := by rw [real_inner_comm, hab]
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  have CC : ⟪C, C⟫ = U := by
    rw [hC, hU]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hab, ba]; simp only [real_inner_self_eq_norm_sq]; ring
  have Cc : ⟪C, c⟫ = 0 := by rw [hC]; simp only [inner_sub_left, real_inner_smul_left, hac, hbc]; ring
  have Cp : ⟪C, p⟫ = U * d := by
    rw [hp, inner_sub_right, Cc, hC, hM]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, ba, real_inner_self_eq_norm_sq]; linarith
  have pp : ⟪p, p⟫ = ‖c‖ ^ 2 + t + U := by
    rw [hp, hM, hU]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab, ba, hac, hbc, ca, cb]; simp only [real_inner_self_eq_norm_sq]; ring
  have cp : ⟪c, p⟫ = ‖c‖ ^ 2 + t := by
    rw [hp, hM]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right, ca, cb, real_inner_self_eq_norm_sq]; ring
  have Cs : ⟪C, s⟫ = (h₀ - h₁) * U := by rw [hs, inner_add_right, real_inner_smul_right, real_inner_smul_right, Cc, CC]; ring
  have sp : ⟪s, p⟫ = R * (‖c‖ ^ 2 + t) + (h₀ - h₁) * (U * d) := by rw [hs, inner_add_left, real_inner_smul_left, real_inner_smul_left, cp, Cp]
  have ss : ⟪s, s⟫ = R ^ 2 * ‖c‖ ^ 2 + (h₀ - h₁) ^ 2 * U := by
    nth_rewrite 1 [hs]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Cs, hs, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm C c, Cc, real_inner_self_eq_norm_sq]; ring
  obtain ⟨W, hWd⟩ : ∃ W : ℝ³, W = s - L • p := ⟨_, rfl⟩
  have Wp : ⟪W, p⟫ = ⟪s, p⟫ - L * ⟪p, p⟫ := by rw [hWd, inner_sub_left, real_inner_smul_left]
  have Ws : ⟪W, s⟫ = ⟪s, s⟫ - L * ⟪s, p⟫ := by rw [hWd, inner_sub_left, real_inner_smul_left, real_inner_comm s p]
  have key : U * d * ⟪W, s⟫ = (h₀ - h₁) * U * ⟪W, p⟫ := by
    rw [Wp, Ws, sp, ss, pp]; linear_combination U * hL
  have hW0 : W ≠ 0 := fun h => by
    have e1 : det3 W b c = (h₀ - h₁ + L) / 2 * det3 a b c := by rw [hWd, hs, hp, hC, hM]; coords
    rw [h, show det3 0 b c = 0 by simp [det3]] at e1
    exact mul_ne_zero (show (h₀ - h₁ + L) / 2 ≠ 0 by linarith) hdet e1.symm
  have hWp : ⟪W, p⟫ ≠ 0 := fun h => by
    rw [h, mul_zero] at key
    have h' := (mul_eq_zero.1 key).resolve_left hd
    refine hW0 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    nth_rewrite 2 [hWd]
    rw [inner_sub_right, real_inner_smul_right, h, h', mul_zero, sub_zero]
  have np : ⟪C - (U * d / ⟪W, p⟫) • W, p⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, Cp, div_mul_cancel₀ _ hWp, sub_self]
  have ns : ⟪C - (U * d / ⟪W, p⟫) • W, s⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, Cs, div_mul_eq_mul_div, key, mul_div_cancel_right₀ _ hWp, sub_self]
  have hAW : A = s - (L + r) • p := by linear_combination (norm := module) hW
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have dA : det3 C p A = -(R / 2) * det3 a b c := by rw [hA, hp, hC, hM, hRd]; coords
  have hli : LinearIndependent ℝ ![C, p, A] := linearIndependent_of_det3 (by rw [dA]; exact mul_ne_zero (by linarith) hdet)
  have e1 : M + p = c := by rw [hp]; abel
  have e2 : M + A = h₀ • a + h₁ • b + (h₂ - m) • c := by rw [hA]; abel
  have e3 : M + C = a := by rw [hM, hC]; module
  have e4 : M - C = b := by rw [hM, hC]; module
  refine ContactMirror.isRupert_of_chord (M := M) hli hr0 (div_ne_zero hd hWp) (by rw [hW, ← hWd]; exact np) (by rw [hW, ← hWd, hAW, inner_sub_right, real_inner_smul_right, np, ns]; simp)
    (by rw [e1]; simp [solid]) (by rw [e2]; simp [solid]) (by rw [e3]; simp [solid]) (by rw [e4]; simp [solid]) fun y hy => ?_
  rw [e1, e2, e3, e4, hW]
  simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
  have am : |m| = m := abs_of_pos (by linarith)
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine .inr (.inr (.inr (.inr ⟨1 - L / R, -(1 / R), (h₀ - h₁) / R, ?_, ?_, ?_⟩)))
    · rw [hs, hp]; match_scalars <;> field_simp <;> ring
    · have k1 : L / R < 1 := by rw [div_lt_one hR0]; linarith
      have k2 : (h₀ - h₁) / R < 1 := by rw [div_lt_one hR0]; linarith
      rw [abs_of_nonneg (div_nonneg (by linarith) hR0.le)]
      linarith [mul_pos hr0 (sub_pos.2 k2)]
    · rw [abs_of_nonneg (div_nonneg (by linarith) hR0.le)]
      have := div_lt_div_of_pos_right hL1 hR0
      linarith
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inl rfl
  · refine .inr (.inr (.inr (.inr ⟨m - r, 1, -m, ?_, ?_, ?_⟩)))
    · rw [← hW, hA, hp, hC, hM]; module
    · rw [abs_neg, am]; linarith [mul_pos (show 0 < m by linarith) (sub_pos.2 hr1)]
    · rw [abs_neg, am]; linarith
  · refine .inr (.inr (.inr (.inr ⟨m - r, 1, m, ?_, ?_, ?_⟩)))
    · rw [← hW, hA, hp, hC, hM]; module
    · rw [am]; linarith [mul_pos (show 0 < m by linarith) (sub_pos.2 hr1)]
    · rw [am]; linarith
  · exact .inr (.inl rfl)

end MinimalityExtra.ParallelTriangles

end
