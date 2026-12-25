module

public import CompactSeptopert.Leaf

@[expose] public section

/-!
# The leaf on a box: finitely many inequalities

The view is a combination of four corner views `N c`. The quaternion is `t + r (1, a, b)`. For a fixed view the gap is
the quadratic form `form` in `(t, r)` and in `(1, a, b)`. It is bounded below on a box by finitely many of its values:

* In the view it is concave (`gap_view`).
* In `a` and in `b` it is quadratic. Only a positive square coefficient costs something, a quarter of its product with the squared
  width (`form_box`).
* The pairs `(t, r)` of a box are the combinations `α (t₀, r₀) + β (t₁, r₁)` with `α, β ≥ 0`. A quadratic form is not negative on them if
  its three coefficients in `α`, `β` are not negative: the values at the two ends, and the polar form (`form_ray`).
  If `r₀ = 0` the polar form is the condition on the derivative at the identity. If `r₀ r₁ > 0`, it follows from the other two.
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

/-- The bound for `a` and `b`. Here `4 form ≥ …` at the corners, with the four choices of penalties; the right choice depends on the signs of
the square coefficients. -/
theorem form_box (W : Fin 3 → Fin 3 → ℝ) (h t2 tr r2 e : ℝ) (hr : 0 ≤ r2) {a₀ a₁ b₀ b₁ a b : ℝ}
    (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hb : b₀ ≤ b) (hb' : b ≤ b₁)
    (hF : ∀ a' ∈ ({a₀, a₁} : Set ℝ), ∀ b' ∈ ({b₀, b₁} : Set ℝ), ∀ y ∈ ({0, 1} : Set ℝ), ∀ z ∈ ({0, 1} : Set ℝ),
      r2 * (y * ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h)) + z * ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))) ≤
        4 * form W h t2 tr r2 e a' b') : 0 ≤ form W h t2 tr r2 e a b := by
  have par : ∀ {l u v : ℝ}, l ≤ v → v ≤ u → ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ v = l + x * (u - l) := by
    intro l u v h1 h2
    rcases eq_or_lt_of_le (h1.trans h2) with h3 | h3
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨(v - l) / (u - l), by apply div_nonneg <;> linarith, (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      have : u - l ≠ 0 := by linarith
      field_simp; ring
  obtain ⟨x, hx, hx', rfl⟩ := par ha ha'
  obtain ⟨y, hy, hy', rfl⟩ := par hb hb'
  have pick : ∀ g : ℝ, ∃ z ∈ ({0, 1} : Set ℝ), 0 ≤ z * g ∧ g ≤ z * g := by
    intro g
    rcases le_total 0 g with h | h
    · exact ⟨1, by simp, by linarith, by linarith⟩
    · exact ⟨0, by simp, by linarith, by linarith⟩
  obtain ⟨z, hz, hz1, hz2⟩ := pick ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h))
  obtain ⟨z', hz', hz1', hz2'⟩ := pick ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))
  have key : 4 * form W h t2 tr r2 e (a₀ + x * (a₁ - a₀)) (b₀ + y * (b₁ - b₀)) =
      (1 - x) * (1 - y) * (4 * form W h t2 tr r2 e a₀ b₀) + (1 - x) * y * (4 * form W h t2 tr r2 e a₀ b₁) +
      x * (1 - y) * (4 * form W h t2 tr r2 e a₁ b₀) + x * y * (4 * form W h t2 tr r2 e a₁ b₁) -
      r2 * (4 * (x * (1 - x)) * ((a₁ - a₀) ^ 2 * (W 1 1 - W 0 0 - W 2 2 - h)) +
        4 * (y * (1 - y)) * ((b₁ - b₀) ^ 2 * (W 2 2 - W 0 0 - W 1 1 - h))) := by
    unfold form; ring
  refine nonneg_of_mul_nonneg_right ?_ (four_pos : (0 : ℝ) < 4)
  rw [key]
  exact comb_nonneg hx hx' hy hy' (hF a₀ (Or.inl rfl) b₀ (Or.inl rfl) z hz z' hz') (hF a₀ (Or.inl rfl) b₁ (Or.inr rfl) z hz z' hz')
    (hF a₁ (Or.inr rfl) b₀ (Or.inl rfl) z hz z' hz') (hF a₁ (Or.inr rfl) b₁ (Or.inr rfl) z hz z' hz')
    (mul_le_mul_of_nonneg_left (add_le_add (bump_le hx hx' hz1 hz2) (bump_le hy hy' hz1' hz2')) hr)

/-- The form on the combinations of two pairs `(t, r)`. -/
theorem form_ray (W : Fin 3 → Fin 3 → ℝ) (h e a b t₀ r₀ t₁ r₁ α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h0 : 0 ≤ form W h (t₀ ^ 2) (t₀ * r₀) (r₀ ^ 2) e a b) (h1 : 0 ≤ form W h (t₁ ^ 2) (t₁ * r₁) (r₁ ^ 2) e a b)
    (h2 : 0 ≤ form W h (2 * t₀ * t₁) (t₀ * r₁ + t₁ * r₀) (2 * r₀ * r₁) e a b) :
    0 ≤ form W h ((α * t₀ + β * t₁) ^ 2) ((α * t₀ + β * t₁) * (α * r₀ + β * r₁)) ((α * r₀ + β * r₁) ^ 2) e a b := by
  have : form W h ((α * t₀ + β * t₁) ^ 2) ((α * t₀ + β * t₁) * (α * r₀ + β * r₁)) ((α * r₀ + β * r₁) ^ 2) e a b =
      α ^ 2 * form W h (t₀ ^ 2) (t₀ * r₀) (r₀ ^ 2) e a b + β ^ 2 * form W h (t₁ ^ 2) (t₁ * r₁) (r₁ ^ 2) e a b +
      α * β * form W h (2 * t₀ * t₁) (t₀ * r₁ + t₁ * r₀) (2 * r₀ * r₁) e a b := by
    unfold form; ring
  rw [this]
  positivity

/-- **The box.** Contacts `c k`, `s k` with `∑ c k = 0`, not all parallel; corner views `N i`; the box `[a₀, a₁] × [b₀, b₁]` (for the vector part
`(e, a, b)`), and the ends `(t₀, r₀)`, `(t₁, r₁)`. The hypothesis `hF` is a finite list of inequalities: for each corner view, each end or the
polar form (`ray`), each corner of the rectangle, and each choice of the penalties `y`, `z`. -/
theorem good_of_box {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → Fin 3 → ℝ) (s : ι → Fin 7) (hc : ∑ k, c k = 0)
    (hpar : ∃ k l, c k ⨯₃ c l ≠ 0)
    (N : κ → Fin 3 → ℝ) (W : κ → Fin 3 → Fin 3 → ℝ) (h : κ → ℝ)
    (hW : ∀ v i l, W v i l = ∑ k, (N v ⨯₃ c k) i * vR (s k) l) (hh : ∀ v, ∑ k, H (N v ⨯₃ c k) ≤ h v)
    {e a₀ a₁ b₀ b₁ t₀ r₀ t₁ r₁ : ℝ} (he : e ≠ 0) (hrr : 0 ≤ r₀ * r₁)
    (hF : ∀ v, ∀ ray ∈ ({(t₀ ^ 2, t₀ * r₀, r₀ ^ 2), (t₁ ^ 2, t₁ * r₁, r₁ ^ 2),
        (2 * t₀ * t₁, t₀ * r₁ + t₁ * r₀, 2 * r₀ * r₁)} : Set (ℝ × ℝ × ℝ)),
      ∀ a' ∈ ({a₀, a₁} : Set ℝ), ∀ b' ∈ ({b₀, b₁} : Set ℝ), ∀ y ∈ ({0, 1} : Set ℝ), ∀ z ∈ ({0, 1} : Set ℝ),
      ray.2.2 * (y * ((a₁ - a₀) ^ 2 * (W v 1 1 - W v 0 0 - W v 2 2 - h v)) +
          z * ((b₁ - b₀) ^ 2 * (W v 2 2 - W v 0 0 - W v 1 1 - h v))) ≤
        4 * form (W v) (h v) ray.1 ray.2.1 ray.2.2 e a' b')
    {n : Fin 3 → ℝ} (hn : n ≠ 0) (w : κ → ℝ) (hw : ∀ v, 0 ≤ w v) (hnw : n = ∑ v, w v • N v)
    {a b α β : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hb : b₀ ≤ b) (hb' : b ≤ b₁) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Good n (α * t₀ + β * t₁) ((α * r₀ + β * r₁) • ev 0 (a / e) (b / e)) := by
  refine good_of_gap c s hc ?_ ?_
  · by_contra hcon
    push Not at hcon
    obtain ⟨k, l, hkl⟩ := hpar
    apply hkl
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra hall; push Not at hall; exact hn (funext hall)
    -- both are parallel to `n`
    have p : ∀ x : Fin 3 → ℝ, n ⨯₃ x = 0 → ∀ i, n j * x i = x j * n i := by
      intro x hx i
      have e0 := congrFun hx 0
      have e1 := congrFun hx 1
      have e2 := congrFun hx 2
      simp [crossProduct] at e0 e1 e2
      fin_cases j <;> fin_cases i <;> simp <;> linarith
    have u := p _ (hcon k)
    have v := p _ (hcon l)
    have z : ∀ i i', n j * n j * (c k i * c l i' - c k i' * c l i) = 0 := by
      intro i i'
      linear_combination (n j * c l i') * u i + (c k j * n i) * v i' - (n j * c l i) * u i' - (c k j * n i') * v i
    have z' : ∀ i i', c k i * c l i' - c k i' * c l i = 0 := fun i i' =>
      (mul_eq_zero.mp (z i i')).resolve_left (mul_ne_zero hj hj)
    funext i
    fin_cases i <;> simp [crossProduct, z']
  · have hg : ∀ v, 0 ≤ gap c s (N v) (α * t₀ + β * t₁) ((α * r₀ + β * r₁) • ev 0 (a / e) (b / e)) := by
      intro v
      have hf := form_ray (W v) (h v) e a b t₀ r₀ t₁ r₁ α β hα hβ
        (form_box (W v) (h v) _ _ _ e (sq_nonneg r₀) ha ha' hb hb' (hF v (_, _, _) (by simp)))
        (form_box (W v) (h v) _ _ _ e (sq_nonneg r₁) ha ha' hb hb' (hF v (_, _, _) (by simp)))
        (form_box (W v) (h v) _ _ _ e (by linarith) ha ha' hb hb' (hF v (_, _, _) (by simp)))
      have := hf.trans (le_gap c s (N v) (W v) (h v) _ _ e a b (hW v) (hh v) he)
      exact nonneg_of_mul_nonneg_right this (by positivity)
    rw [hnw]
    exact (Finset.sum_nonneg fun v _ => mul_nonneg (hw v) (hg v)).trans (gap_view _ w (fun v _ => hw v) N c s _ _)

end CompactSeptopert

end
