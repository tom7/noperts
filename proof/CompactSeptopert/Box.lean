module

public import CompactSeptopert.Leaf

@[expose] public section

/-!
# The leaf on a box: finitely many inequalities

The view is a combination of four corner views `N c`. The quaternion is `t + r (1, a, b)`. For a fixed view the gap is
the quadratic form `form` in `(t, r)` and in `(1, a, b)`. It is bounded below on a box by finitely many of its values:

* In the view it is concave (`gap_view`).
* In `a` and in `b` it is quadratic. Only a positive square coefficient costs something, a quarter of its product with the squared
  width (`formX_box`). This is a case of the general principle `chord_box`.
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

theorem comb_nonneg {x y P R F₀₀ F₀₁ F₁₀ F₁₁ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (h00 : P ≤ F₀₀) (h01 : P ≤ F₀₁)
    (h10 : P ≤ F₁₀) (h11 : P ≤ F₁₁) (hR : R ≤ P) :
    0 ≤ (1 - x) * (1 - y) * F₀₀ + (1 - x) * y * F₀₁ + x * (1 - y) * F₁₀ + x * y * F₁₁ - R := by
  have hx1 : 0 ≤ 1 - x := by linarith
  have hy1 : 0 ≤ 1 - y := by linarith
  have l00 := mul_le_mul_of_nonneg_left h00 (mul_nonneg hx1 hy1)
  have l01 := mul_le_mul_of_nonneg_left h01 (mul_nonneg hx1 hy)
  have l10 := mul_le_mul_of_nonneg_left h10 (mul_nonneg hx hy1)
  have l11 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hx hy)
  have hs : (1 - x) * (1 - y) * P + (1 - x) * y * P + x * (1 - y) * P + x * y * P = P := by ring
  linarith

theorem bump_le {x g z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h1 : 0 ≤ z * g) (h2 : g ≤ z * g) : 4 * (x * (1 - x)) * g ≤ z * g := by
  have h3 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
  have h4 : 0 ≤ 4 * (x * (1 - x)) := mul_nonneg (by norm_num) (mul_nonneg hx (by linarith))
  calc _ ≤ 4 * (x * (1 - x)) * (z * g) := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 1 * (z * g) := mul_le_mul_of_nonneg_right h3 h1
    _ = _ := one_mul _

/-- **The general principle.** If a function is, in each variable separately, bounded below on the box by the chord between its values at the two ends minus a penalty, then it is
bounded below on the box by its least value at the corners minus all penalties. -/
theorem chord_box {k : ℕ} (F : (Fin k → ℝ) → ℝ) (lo hi pen : Fin k → ℝ) (m : ℝ)
    (hF : ∀ i x, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) → ∃ w, 0 ≤ w ∧ w ≤ 1 ∧
      (1 - w) * F (Function.update x i (lo i)) + w * F (Function.update x i (hi i)) - pen i ≤ F x)
    (hm : ∀ x, (∀ j, x j = lo j ∨ x j = hi j) → m ≤ F x) {x : Fin k → ℝ} (hx : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) : m - ∑ i, pen i ≤ F x := by
  classical
  have key : ∀ (s : Finset (Fin k)) (x : Fin k → ℝ), (∀ j, lo j ≤ x j ∧ x j ≤ hi j) → (∀ j ∉ s, x j = lo j ∨ x j = hi j) → m - ∑ i ∈ s, pen i ≤ F x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x _ h; simpa using hm x fun j => h j (Finset.notMem_empty j)
    | insert i s hi' ih =>
      intro x hx h
      have hl := (hx i).1.trans (hx i).2
      have u : ∀ v, (v = lo i ∨ v = hi i) → m - ∑ i ∈ s, pen i ≤ F (Function.update x i v) := by
        intro v hv
        refine ih _ (fun j => ?_) fun j hj => ?_
        · rcases eq_or_ne j i with rfl | hji
          · rw [Function.update_self]; rcases hv with rfl | rfl <;> constructor <;> linarith
          · rw [Function.update_of_ne hji]; exact hx j
        · rcases eq_or_ne j i with rfl | hji
          · rw [Function.update_self]; exact hv
          · rw [Function.update_of_ne hji]; exact h j (by simp [hji, hj])
      obtain ⟨w, h0, h1, hw⟩ := hF i x hx
      have e0 := mul_le_mul_of_nonneg_left (u _ (Or.inl rfl)) (by linarith : 0 ≤ 1 - w)
      have e1 := mul_le_mul_of_nonneg_left (u _ (Or.inr rfl)) h0
      rw [Finset.sum_insert hi']
      linarith
  exact key Finset.univ x hx fun j hj => absurd (Finset.mem_univ j) hj

/-- The form, with the sign `σ` of `t r`, plus the contribution of the multipliers: `x2` for `t²`, and affine functions of `a`, `b` for `t r` and `r²`. -/
def formX (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (t2 tr r2 e a b : ℝ) : ℝ :=
  form W h t2 (σ * tr) r2 e a b + (t2 * x2 + tr * (y 0 + y 1 * a + y 2 * b) + r2 * (z 0 + z 1 * a + z 2 * b))

/-- The bound for `a` and `b`. The hypothesis is about the corners `c` of the rectangle and the four choices `k` of penalties; the right choice depends on the signs of the square
coefficients. -/
theorem formX_box (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (t2 tr r2 e m : ℝ) (hr : 0 ≤ r2) {a₀ a₁ b₀ b₁ a b : ℝ}
    (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hb : b₀ ≤ b) (hb' : b ≤ b₁)
    (hF : ∀ k < 4, ∀ c < 4, r2 * (((k % 2 : ℕ) : ℝ) * ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h)) + ((k / 2 : ℕ) : ℝ) * ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))) + 4 * m ≤
        4 * formX σ W h x2 y z t2 tr r2 e (if c % 2 = 0 then a₀ else a₁) (if c < 2 then b₀ else b₁)) : m ≤ formX σ W h x2 y z t2 tr r2 e a b := by
  have par : ∀ {l u v : ℝ}, l ≤ v → v ≤ u → ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ v = l + x * (u - l) := by
    intro l u v h1 h2
    rcases eq_or_lt_of_le (h1.trans h2) with h3 | h3
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨(v - l) / (u - l), by apply div_nonneg <;> linarith, (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      have : u - l ≠ 0 := by linarith
      field_simp; ring
  obtain ⟨x, hx, hx', rfl⟩ := par ha ha'
  obtain ⟨x', hy, hy', rfl⟩ := par hb hb'
  have pick : ∀ g : ℝ, ∃ j < 2, 0 ≤ ((j : ℕ) : ℝ) * g ∧ g ≤ ((j : ℕ) : ℝ) * g := by
    intro g
    rcases le_total 0 g with h | h
    · exact ⟨1, by norm_num, by simpa using h, by simp⟩
    · exact ⟨0, by norm_num, by simp, by simpa using h⟩
  obtain ⟨j, hj, hz1, hz2⟩ := pick ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h))
  obtain ⟨j', hj', hz1', hz2'⟩ := pick ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))
  have key : 4 * (formX σ W h x2 y z t2 tr r2 e (a₀ + x * (a₁ - a₀)) (b₀ + x' * (b₁ - b₀)) - m) =
      (1 - x) * (1 - x') * (4 * formX σ W h x2 y z t2 tr r2 e a₀ b₀ - 4 * m) + (1 - x) * x' * (4 * formX σ W h x2 y z t2 tr r2 e a₀ b₁ - 4 * m) +
      x * (1 - x') * (4 * formX σ W h x2 y z t2 tr r2 e a₁ b₀ - 4 * m) + x * x' * (4 * formX σ W h x2 y z t2 tr r2 e a₁ b₁ - 4 * m) -
      r2 * (4 * (x * (1 - x)) * ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h)) +
        4 * (x' * (1 - x')) * ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))) := by
    unfold formX form; ring
  have g := fun c hc => hF (j + 2 * j') (by omega) c hc
  rw [show (j + 2 * j') % 2 = j by omega, show (j + 2 * j') / 2 = j' by omega] at g
  have g0 := g 0 (by norm_num); have g1 := g 1 (by norm_num); have g2 := g 2 (by norm_num); have g3 := g 3 (by norm_num)
  norm_num at g0 g1 g2 g3
  suffices 0 ≤ 4 * (formX σ W h x2 y z t2 tr r2 e (a₀ + x * (a₁ - a₀)) (b₀ + x' * (b₁ - b₀)) - m) by linarith
  rw [key]
  exact comb_nonneg hx hx' hy hy' (by linarith) (by linarith) (by linarith) (by linarith)
    (mul_le_mul_of_nonneg_left (add_le_add (bump_le hx hx' hz1 hz2) (bump_le hy hy' hz1' hz2')) hr)

/-- The form on the combinations of two pairs `(t, r)`. -/
theorem formX_ray (σ : ℝ) (W : Fin 3 → Fin 3 → ℝ) (h x2 : ℝ) (y z : Fin 3 → ℝ) (e a b t₀ r₀ t₁ r₁ α β m : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h0 : m ≤ formX σ W h x2 y z (t₀ * t₀) (t₀ * r₀) (r₀ * r₀) e a b) (h1 : m ≤ formX σ W h x2 y z (t₁ * t₁) (t₁ * r₁) (r₁ * r₁) e a b)
    (h2 : m ≤ formX σ W h x2 y z (t₀ * t₁ + t₁ * t₀) (t₀ * r₁ + t₁ * r₀) (r₀ * r₁ + r₁ * r₀) e a b) :
    (α ^ 2 + β ^ 2 + α * β) * m ≤
      formX σ W h x2 y z ((α * t₀ + β * t₁) ^ 2) ((α * t₀ + β * t₁) * (α * r₀ + β * r₁)) ((α * r₀ + β * r₁) ^ 2) e a b := by
  have : formX σ W h x2 y z ((α * t₀ + β * t₁) ^ 2) ((α * t₀ + β * t₁) * (α * r₀ + β * r₁)) ((α * r₀ + β * r₁) ^ 2) e a b =
      α ^ 2 * formX σ W h x2 y z (t₀ * t₀) (t₀ * r₀) (r₀ * r₀) e a b + β ^ 2 * formX σ W h x2 y z (t₁ * t₁) (t₁ * r₁) (r₁ * r₁) e a b +
      α * β * formX σ W h x2 y z (t₀ * t₁ + t₁ * t₀) (t₀ * r₁ + t₁ * r₀) (r₀ * r₁ + r₁ * r₀) e a b := by
    unfold formX form; ring
  rw [this]
  have e0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg α)
  have e1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
  have e2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα hβ)
  linarith

end CompactSeptopert

end
