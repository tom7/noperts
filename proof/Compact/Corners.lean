module

public import Compact.Gap

@[expose] public section

/-!
# The leaf on a box: finitely many inequalities

The view is a combination of four corner views `N c`. For a fixed view the gap is the quadratic form `FR` in the quaternion `(t, u)`. It isn't negative on a box if finitely
many of its values aren't:

* In the view it is concave (`gap_view`).
* In each of the three coordinates of a chart it is concave if its square coefficient isn't positive. That of `t` never is, and the leaf requires it for the
  coordinates of `u` that vary in the chart. This costs almost nothing: nearly all boxes have a witness with this property. (In chart `i + 1` there is no condition for `u i`, which
  is constant. At the half-turn around the axis `i` the form is this coefficient, so it has to be positive.) So the eight corners suffice (`box3`, `box_form`).

The inequalities of the cell come in as an additional linear function of `(t, u)`. It has a term `-κ |t|`; here `|t|` is replaced by the affine function of `t` with the
same values at the two ends (`exists_abs_le`).
-/

namespace Compact

open scoped Matrix

/-- The gap for a fixed view: `W` is the matrix `∑ d_k s_kᵀ`, and `h` the sum of the outer supports. -/
def FR (W : Fin 3 → Fin 3 → ℝ) (h t u0 u1 u2 : ℝ) : ℝ :=
  t * t * (W 0 0 + (W 1 1 + W 2 2) - h) + (u0 * u0 * (W 0 0 - (W 1 1 + W 2 2) - h) + (u1 * u1 * (W 1 1 - (W 0 0 + W 2 2) - h) + u2 * u2 * (W 2 2 - (W 0 0 + W 1 1) - h))) +
  2 * (t * u0 * (W 2 1 - W 1 2) + (t * u1 * (W 0 2 - W 2 0) + t * u2 * (W 1 0 - W 0 1)) + (u0 * u1 * (W 0 1 + W 1 0) + (u0 * u2 * (W 0 2 + W 2 0) + u1 * u2 * (W 1 2 + W 2 1))))

theorem le_gap {J ι : Type*} [Fintype J] [Nonempty J] {V : J → Fin 3 → ℝ} [Fintype ι] (c : ι → Fin 3 → ℝ) (s : ι → J) (n : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (h t : ℝ) (u : Fin 3 → ℝ)
    (hW : ∀ i l, W i l = ∑ k, (n ⨯₃ c k) i * V (s k) l) (hh : ∑ k, H V (n ⨯₃ c k) ≤ h) : FR W h t (u 0) (u 1) (u 2) ≤ gap V c s n t u := by
  have h1 : ∑ k, (n ⨯₃ c k) ⬝ᵥ turn t u (V (s k)) = FR W 0 t (u 0) (u 1) (u 2) := by
    unfold FR
    simp only [hW, sub_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    generalize n ⨯₃ c k = d
    generalize V (s k) = x
    simp [turn, dotProduct, Fin.sum_univ_three, crossProduct]
    ring
  have h2 := mul_le_mul_of_nonneg_left hh (qsq_nonneg t u)
  have h3 : FR W h t (u 0) (u 1) (u 2) = FR W 0 t (u 0) (u 1) (u 2) - qsq t u * h := by unfold FR qsq; simp only [dotProduct, Fin.sum_univ_three]; ring
  unfold gap
  rw [h1, h3]
  linarith

/-- A function `F₀ + x (F₁ - F₀) - x (1 - x) g` with `g ≤ 0` isn't negative on `[0, 1]` if it isn't negative at the ends. -/
theorem chord {x F₀ F₁ g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h0 : 0 ≤ F₀) (h1 : 0 ≤ F₁) (hg : g ≤ 0) : 0 ≤ (1 - x) * F₀ + x * F₁ - x * (1 - x) * g := by
  have h2 : 0 ≤ 1 - x := by linarith
  have h3 := mul_nonneg (mul_nonneg hx h2) (neg_nonneg.mpr hg)
  have := mul_nonneg h2 h0
  have := mul_nonneg hx h1
  linarith

theorem exists_lerp {l u v : ℝ} (h1 : l ≤ v) (h2 : v ≤ u) : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ v = l + x * (u - l) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h3 | h3
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · refine ⟨(v - l) / (u - l), by apply div_nonneg <;> linarith, (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    have : u - l ≠ 0 := by linarith
    field_simp; ring

/-- A function that is quadratic in each coordinate, with square coefficients that aren't positive, isn't negative on a box if it isn't negative at the eight corners. -/
theorem box3 (φ : ℝ → ℝ → ℝ → ℝ) {g₀ g₁ g₂ : ℝ} (hg₀ : g₀ ≤ 0) (hg₁ : g₁ ≤ 0) (hg₂ : g₂ ≤ 0)
    (e₀ : ∀ a b s y z, φ (a + s * (b - a)) y z = (1 - s) * φ a y z + s * φ b y z - s * (1 - s) * ((b - a) ^ 2 * g₀))
    (e₁ : ∀ a b s x z, φ x (a + s * (b - a)) z = (1 - s) * φ x a z + s * φ x b z - s * (1 - s) * ((b - a) ^ 2 * g₁))
    (e₂ : ∀ a b s x y, φ x y (a + s * (b - a)) = (1 - s) * φ x y a + s * φ x y b - s * (1 - s) * ((b - a) ^ 2 * g₂))
    {x₀ x₁ y₀ y₁ z₀ z₁ x y z : ℝ} (hx : x₀ ≤ x) (hx' : x ≤ x₁) (hy : y₀ ≤ y) (hy' : y ≤ y₁) (hz : z₀ ≤ z) (hz' : z ≤ z₁)
    (h : ∀ r < 8, 0 ≤ φ (if r % 2 = 0 then x₀ else x₁) (if r / 2 % 2 = 0 then y₀ else y₁) (if r / 4 % 2 = 0 then z₀ else z₁)) : 0 ≤ φ x y z := by
  obtain ⟨a, ha, ha', rfl⟩ := exists_lerp hx hx'
  obtain ⟨b, hb, hb', rfl⟩ := exists_lerp hy hy'
  obtain ⟨c, hc, hc', rfl⟩ := exists_lerp hz hz'
  have n : ∀ {l u g : ℝ}, g ≤ 0 → (u - l) ^ 2 * g ≤ 0 := fun hg => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hg
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num); have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  have k : ∀ {Y Z : ℝ}, 0 ≤ φ x₀ Y Z → 0 ≤ φ x₁ Y Z → 0 ≤ φ (x₀ + a * (x₁ - x₀)) Y Z := fun h h' => by rw [e₀]; exact chord ha ha' h h' (n hg₀)
  have k' : ∀ {X Z : ℝ}, 0 ≤ φ X y₀ Z → 0 ≤ φ X y₁ Z → 0 ≤ φ X (y₀ + b * (y₁ - y₀)) Z := fun h h' => by rw [e₁]; exact chord hb hb' h h' (n hg₁)
  rw [e₂]
  exact chord hc hc' (k' (k h0 h1) (k h2 h3)) (k' (k h4 h5) (k h6 h7)) (n hg₂)

/-- The affine function that agrees with `|t|` at the ends of an interval is at least `|t|` between them. -/
theorem exists_abs_le {l u : ℝ} (h : l ≤ u) : ∃ A B : ℝ, A + B * l = |l| ∧ A + B * u = |u| ∧ ∀ t, l ≤ t → t ≤ u → |t| ≤ A + B * t := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨|l|, 0, by simp, by simp, fun t h1 h2 => by rw [le_antisymm h2 h1]; simp⟩
  · have hd : 0 < u - l := by linarith
    have hB : (|u| - |l|) / (u - l) * (u - l) = |u| - |l| := div_mul_cancel₀ _ hd.ne'
    set B := (|u| - |l|) / (u - l)
    refine ⟨|l| - B * l, B, by ring, by linarith, fun t h1 h2 => ?_⟩
    obtain ⟨x, hx, hx', rfl⟩ := exists_lerp h1 h2
    have e : |l| - B * l + B * (l + x * (u - l)) = (1 - x) * |l| + x * |u| := by linear_combination x * hB
    rw [e, show l + x * (u - l) = (1 - x) * l + x * u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ 1 - x)]

/-- The form, lowered by `|u|²`, plus a linear function. -/
def GR (W : Fin 3 → Fin 3 → ℝ) (h : ℝ) (l : Fin 4 → ℝ) (κ A B t u0 u1 u2 : ℝ) : ℝ :=
  l 0 * t + (l 1 * u0 + (l 2 * u1 + l 3 * u2)) - (A + B * t) * κ + 32768 * (FR W h t u0 u1 u2 - (u0 * u0 + (u1 * u1 + u2 * u2)))

theorem box_form {c : ℕ} (hc : c < 4) (W : Fin 3 → Fin 3 → ℝ) (h : ℝ) (l : Fin 4 → ℝ) (κ A B : ℝ) (ht : W 0 0 + (W 1 1 + W 2 2) - h ≤ 0) (h0 : c ≠ 1 → W 0 0 - (W 1 1 + W 2 2) - h - 1 ≤ 0)
    (h1 : c ≠ 2 → W 1 1 - (W 0 0 + W 2 2) - h - 1 ≤ 0) (h2 : c ≠ 3 → W 2 2 - (W 0 0 + W 1 1) - h - 1 ≤ 0)
    {x₀ x₁ y₀ y₁ z₀ z₁ x y z : ℝ} (hx : x₀ ≤ x) (hx' : x ≤ x₁) (hy : y₀ ≤ y) (hy' : y ≤ y₁) (hz : z₀ ≤ z) (hz' : z ≤ z₁)
    (hF : ∀ r < 8, ∀ X Y Z : ℝ, X = (if r % 2 = 0 then x₀ else x₁) → Y = (if r / 2 % 2 = 0 then y₀ else y₁) → Z = (if r / 4 % 2 = 0 then z₀ else z₁) →
      0 ≤ GR W h l κ A B (tq c 16384 X Y Z) (uq c 16384 X Y Z 0) (uq c 16384 X Y Z 1) (uq c 16384 X Y Z 2)) :
    0 ≤ GR W h l κ A B (tq c 16384 x y z) (uq c 16384 x y z 0) (uq c 16384 x y z 1) (uq c 16384 x y z 2) := by
  have n : ∀ {g : ℝ}, g ≤ 0 → 32768 * g ≤ 0 := fun hg => mul_nonpos_of_nonneg_of_nonpos (by norm_num) hg
  have hF' := fun r hr => hF r hr _ _ _ rfl rfl rfl
  interval_cases c
  · exact box3 (fun x y z => GR W h l κ A B 16384 x y z) (n (h0 (by decide))) (n (h1 (by decide))) (n (h2 (by decide)))
      (fun a b s y z => by unfold GR FR; ring) (fun a b s x z => by unfold GR FR; ring)
      (fun a b s x y => by unfold GR FR; ring) hx hx' hy hy' hz hz' hF'
  · exact box3 (fun x y z => GR W h l κ A B x 16384 y z) (n ht) (n (h1 (by decide))) (n (h2 (by decide))) (fun a b s y z => by unfold GR FR; ring) (fun a b s x z => by unfold GR FR; ring)
      (fun a b s x y => by unfold GR FR; ring) hx hx' hy hy' hz hz' hF'
  · exact box3 (fun x y z => GR W h l κ A B y x 16384 z) (n (h0 (by decide))) (n ht) (n (h2 (by decide))) (fun a b s y z => by unfold GR FR; ring) (fun a b s x z => by unfold GR FR; ring)
      (fun a b s x y => by unfold GR FR; ring) hx hx' hy hy' hz hz' hF'
  · exact box3 (fun x y z => GR W h l κ A B z x y 16384) (n (h0 (by decide))) (n (h1 (by decide))) (n ht) (fun a b s y z => by unfold GR FR; ring) (fun a b s x z => by unfold GR FR; ring)
      (fun a b s x y => by unfold GR FR; ring) hx hx' hy hy' hz hz' hF'

end Compact

end
