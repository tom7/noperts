module

public import CompactSeptopert.Leaf

@[expose] public section

/-!
# The leaf on a box: finitely many inequalities

The view is a combination of four corner views `N c`. The quaternion is `t + r (1, a, b)`. For a fixed view the gap is
the quadratic form `form` in `(t, r)` and in `(1, a, b)`. It is bounded below on a box by finitely many of its values:

* In the view it is concave (`gap_view`).
* In `a` and in `b` it is quadratic. The leaf requires that the square coefficients aren't positive. Then it is concave in each of them, and the corners
  of the rectangle suffice (`formX_box`). This costs almost nothing: nearly all boxes have a witness with this property.
* The pairs `(t, r)` of a box are the combinations `α (t₀, r₀) + β (t₁, r₁)` with `α, β ≥ 0`. A quadratic form is not negative on them if
  its three coefficients in `α`, `β` are not negative: the values at the two ends, and the polar form (`formX_ray`).
  If `r₀ = 0` the polar form is the condition on the derivative at the identity. If `r₀ r₁ > 0`, it follows from the other two.

The inequalities of the cell come in as additional terms, with multipliers (`formX`).
-/

namespace CompactSeptopert

open scoped Matrix

/-- The gap for a fixed view: `W` is the matrix `∑ d_k s_kᵀ`, `h` the sum of the outer supports, and `t2`, `tr`, `r2` stand for `t²`, `t r`, `r²`.
The vector part is `r (e, a, b)`. -/
def form (W : Fin 3 → Fin 3 → ℝ) (h t2 tr r2 e a b : ℝ) : ℝ :=
  t2 * (e ^ 2 * (W 0 0 + W 1 1 + W 2 2 - h)) +
  tr * (2 * e * ((W 1 0 - W 0 1) * b + (W 0 2 - W 2 0) * a + (W 2 1 - W 1 2) * e)) +
  r2 * (e ^ 2 * (W 0 0 - W 1 1 - W 2 2 - h) + a ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h) + b ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h) +
    2 * (e * a * (W 0 1 + W 1 0) + e * b * (W 0 2 + W 2 0) + a * b * (W 1 2 + W 2 1)))

theorem le_gap {ι : Type*} [Fintype ι] (c : ι → Fin 3 → ℝ) (s : ι → Fin 7) (n : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (h t r e a b : ℝ)
    (hW : ∀ i l, W i l = ∑ k, (n ⨯₃ c k) i * vR (s k) l) (hh : ∑ k, H (n ⨯₃ c k) ≤ h) (he : e ≠ 0) :
    form W h (t ^ 2) (t * r) (r ^ 2) e a b ≤ e ^ 2 * gap c s n t (r • ev 0 (a / e) (b / e)) := by
  have hu : r • ev 0 (a / e) (b / e) = (r / e) • ![e, a, b] := by
    funext i; fin_cases i <;> simp [ev] <;> field_simp
  have h1 : ∑ k, (n ⨯₃ c k) ⬝ᵥ turn t (r • ev 0 (a / e) (b / e)) (vR (s k)) =
      (t ^ 2 - (r / e) ^ 2 * (e ^ 2 + a ^ 2 + b ^ 2)) * (W 0 0 + W 1 1 + W 2 2) +
      2 * (r / e) ^ 2 * (e ^ 2 * W 0 0 + a ^ 2 * W 1 1 + b ^ 2 * W 2 2 + e * a * (W 0 1 + W 1 0) + e * b * (W 0 2 + W 2 0) +
        a * b * (W 1 2 + W 2 1)) +
      2 * t * (r / e) * ((W 1 0 - W 0 1) * b + (W 0 2 - W 2 0) * a + (W 2 1 - W 1 2) * e) := by
    simp only [hW, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu]
    generalize n ⨯₃ c k = d
    generalize vR (s k) = x
    simp [turn, dotProduct, Fin.sum_univ_three, crossProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  have h2 : qsq t (r • ev 0 (a / e) (b / e)) = t ^ 2 + (r / e) ^ 2 * (e ^ 2 + a ^ 2 + b ^ 2) := by
    rw [hu]; simp [qsq, dotProduct, Fin.sum_univ_three]; ring
  have h3 := qsq_nonneg t (r • ev 0 (a / e) (b / e))
  have h4 : e ^ 2 * (qsq t (r • ev 0 (a / e) (b / e)) * ∑ k, H (n ⨯₃ c k)) ≤ e ^ 2 * (qsq t (r • ev 0 (a / e) (b / e)) * h) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh h3) (sq_nonneg e)
  unfold gap
  rw [mul_sub]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left h4 _)
  rw [h1, h2]
  unfold form
  field_simp
  ring

/-- The form, with the sign `σ` of `t r`, plus the contribution of the multipliers: `x2` for `t²`, and affine functions of `a`, `b` for `t r` and `r²`. -/
def formX (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (t2 tr r2 e a b : ℝ) : ℝ :=
  form W h t2 (σ * tr) r2 e a b + (t2 * x2 + tr * (y 0 + y 1 * a + y 2 * b) + r2 * (z 0 + z 1 * a + z 2 * b))

/-- A function `F₀ + x (F₁ - F₀) - x (1 - x) g` with `g ≤ 0` isn't negative on `[0, 1]` if it isn't negative at the ends. -/
theorem chord {x F₀ F₁ g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h0 : 0 ≤ F₀) (h1 : 0 ≤ F₁) (hg : g ≤ 0) : 0 ≤ (1 - x) * F₀ + x * F₁ - x * (1 - x) * g := by
  have h2 : 0 ≤ 1 - x := by linarith
  have h3 := mul_nonneg (mul_nonneg hx h2) (neg_nonneg.mpr hg)
  have := mul_nonneg h2 h0
  have := mul_nonneg hx h1
  linarith

/-- The corners `c` of the rectangle suffice. -/
theorem formX_box (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (t2 tr r2 e : ℝ) (hr : 0 ≤ r2) {a₀ a₁ b₀ b₁ a b : ℝ}
    (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hb : b₀ ≤ b) (hb' : b ≤ b₁) (hA : W 1 1 - W 0 0 - W 2 2 - h ≤ 0) (hB : W 2 2 - W 0 0 - W 1 1 - h ≤ 0)
    (hF : ∀ c < 4, 0 ≤ formX σ W h x2 y z t2 tr r2 e (if c % 2 = 0 then a₀ else a₁) (if c < 2 then b₀ else b₁)) : 0 ≤ formX σ W h x2 y z t2 tr r2 e a b := by
  have par : ∀ {l u v : ℝ}, l ≤ v → v ≤ u → ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ v = l + x * (u - l) := by
    intro l u v h1 h2
    rcases eq_or_lt_of_le (h1.trans h2) with h3 | h3
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨(v - l) / (u - l), by apply div_nonneg <;> linarith, (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      have : u - l ≠ 0 := by linarith
      field_simp; ring
  obtain ⟨x, hx, hx', rfl⟩ := par ha ha'
  obtain ⟨x', hy, hy', rfl⟩ := par hb hb'
  have g0 := hF 0 (by norm_num); have g1 := hF 1 (by norm_num); have g2 := hF 2 (by norm_num); have g3 := hF 3 (by norm_num)
  norm_num at g0 g1 g2 g3
  have gA : (a₁ - a₀) ^ 2 * (r2 * (W 1 1 - W 0 0 - W 2 2 - h)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos hr hA)
  have gB : (b₁ - b₀) ^ 2 * (r2 * (W 2 2 - W 0 0 - W 1 1 - h)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos hr hB)
  refine (chord hy hy' (chord hx hx' g0 g1 gA) (chord hx hx' g2 g3 gA) gB).trans_eq ?_
  unfold formX form; ring

/-- The form on the combinations of two pairs `(t, r)`. -/
theorem formX_ray (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (e a b t₀ r₀ t₁ r₁ α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h0 : 0 ≤ formX σ W h x2 y z (t₀ * t₀) (t₀ * r₀) (r₀ * r₀) e a b) (h1 : 0 ≤ formX σ W h x2 y z (t₁ * t₁) (t₁ * r₁) (r₁ * r₁) e a b)
    (h2 : 0 ≤ formX σ W h x2 y z (t₀ * t₁ + t₁ * t₀) (t₀ * r₁ + t₁ * r₀) (r₀ * r₁ + r₁ * r₀) e a b) :
    0 ≤
      formX σ W h x2 y z ((α * t₀ + β * t₁) ^ 2) ((α * t₀ + β * t₁) * (α * r₀ + β * r₁)) ((α * r₀ + β * r₁) ^ 2) e a b := by
  have : formX σ W h x2 y z ((α * t₀ + β * t₁) ^ 2) ((α * t₀ + β * t₁) * (α * r₀ + β * r₁)) ((α * r₀ + β * r₁) ^ 2) e a b =
      α ^ 2 * formX σ W h x2 y z (t₀ * t₀) (t₀ * r₀) (r₀ * r₀) e a b + β ^ 2 * formX σ W h x2 y z (t₁ * t₁) (t₁ * r₁) (r₁ * r₁) e a b +
      α * β * formX σ W h x2 y z (t₀ * t₁ + t₁ * t₀) (t₀ * r₁ + t₁ * r₀) (r₀ * r₁ + r₁ * r₀) e a b := by
    unfold formX form; ring
  rw [this]
  have e0 := mul_nonneg (sq_nonneg α) h0
  have e1 := mul_nonneg (sq_nonneg β) h1
  have e2 := mul_nonneg (mul_nonneg hα hβ) h2
  linarith

end CompactSeptopert

end
