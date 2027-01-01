module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-!
# An inequality in six numbers: the two corners

The numbers `p`, `q`, `r`, `s`, `D`, `e` describe a shape, and `z`, `F`, `X`, `E` are four unknowns with five linear inequalities. The target is a
linear form in the
unknowns. It is a combination of the five inequalities with nonnegative multipliers, in one of two ways (`goal_of_first`, `goal_of_second`).
The multipliers are nonnegative if some polynomials are positive: `value₁`, `slope₁` for the first way, and `value₂`, `slope₂`, `edge₂`,
`height₂` for the second.
These polynomials are affine in `(e, j)`, and the second four also in `D`. So it is enough to test them at the ends.
-/

@[expose] public section

namespace SixNumbers.Shape

/-! ## The numbers -/

/-- Abbreviations for the numbers of the problem. -/
def b (r s : ℝ) : ℝ := 1 - s + r * s
@[inherit_doc b] def J (q r s : ℝ) : ℝ := r * s + q
@[inherit_doc b] def G (q r : ℝ) : ℝ := r + q - r * q
@[inherit_doc b] def h (q s : ℝ) : ℝ := q - (1 - s)
@[inherit_doc b] def M (p q s : ℝ) : ℝ := s * q - p * (1 - s)
@[inherit_doc b] def N (p q r s D : ℝ) : ℝ := J q r s * (D + h q s) + (p - s) * r * h q s
/-- The number `w - r (e - j) / b`, multiplied by `b`. -/
def C (r s e j : ℝ) : ℝ := b r s * (1 - r) - r * e + r * j

/-- The value at the first corner, with positive factors. -/
def value₁ (p q r s e j : ℝ) : ℝ := (b r s * (b r s + e) + s * C r s e j) * M p q s - p * s * b r s * (e - r * j)
/-- The slope at the first corner, with positive factors. -/
def slope₁ (p q r s e j : ℝ) : ℝ := q * b r s * M p q s - p * s * (r * h q s * e) + p * s * (r * j * J q r s)
/-- The slope at the second corner, with positive factors. -/
def slope₂ (p q r s D e j : ℝ) : ℝ := (b r s + e) * (p * D * G q r + r * b r s * M p q s) - p * N p q r s D * (e - r * j)
/-- The value at the second corner, with positive factors. -/
def value₂ (p q r s D e j : ℝ) : ℝ := b r s * slope₂ p q r s D e j + N p q r s D * M p q s * C r s e j
/-- A multiplier for the second corner. -/
def edge₂ (p q r s D e j : ℝ) : ℝ := C r s e j * N p q r s D + r * (b r s + e) * b r s ^ 2
/-- A part of the multiplier of `z` for the second corner. -/
def height₂ (p q r s D e j : ℝ) : ℝ := p * C r s e j * N p q r s D + b r s * r * (b r s + e) * (p * D + M p q s)

/-- The target, multiplied by `r`. Here `Y = b + y`. -/
def target (r s e j y z F X E : ℝ) : ℝ :=
  C r s e j * E + b r s * (b r s + e) * (X + y * F) - b r s * (e - r * j) * (b r s + y) + (C r s e j * y - b r s * (e - r * j)) * z

variable {p q r s D e j y z F X E : ℝ}

/-! ## The two combinations -/

/-- The first combination; `x` is `(k - ρ) / p`. -/
theorem target_first (x : ℝ) : p * J q r s * target r s e j y z F X E =
    p * J q r s * (b r s + z) * ((b r s * (b r s + e) + s * C r s e j) * x - b r s * (e - r * j)) +
    p * y * (b r s + z) * (G q r * e + q * b r s * x - (e - r * j) * J q r s) +
    (J q r s * (b r s * (b r s + e) + s * C r s e j) + b r s * y * q) *
      ((p - s - (p + q - 1 - p * x) * s) * X + (1 + (p + q - 1 - p * x)) * E - p * x * (b r s + z)) +
    b r s * p * y * ((G q r - (b r s + e) * r) * z + (b r s + e) * J q r s * F - J q r s * X + r * E - G q r * e) +
    (J q r s * ((1 + (p + q - 1 - p * x)) * (b r s * (b r s + e)) + (s * (p + q - 1 - p * x) - (p - s)) * C r s e j) +
      b r s * y * ((1 + (p + q - 1 - p * x)) * q + p * r)) * (s * X - E) := by
  simp only [target, C, b, J, G]; ring

/-- The second combination, for `ρ = (p - s) / s`. -/
theorem target_second : p * N p q r s D * target r s e j y z F X E =
    b r s * value₂ p q r s D e j + b r s * y * slope₂ p q r s D e j +
    p * b r s * (b r s + e) * (b r s + y) *
      ((r * (p + q - 1) - J q r s * (1 - r) - (p + q - 1 + D) * r) * z + J q r s * (p + q - 1 + D - (p - s) * (1 - r)) * F - r * (p - s) * X - r * E +
        r * (p + q - 1) * b r s + J q r s * (1 - r) * (p + q - 1) - (p + q - 1 + D) * G q r) +
    p * b r s * (b r s + e) * (N p q r s D + r * (p - s) * (b r s + y)) * (X - b r s * F) +
    (edge₂ p q r s D e j + b r s * r * (b r s + e) * y) * (p * E - M p q s * (b r s + z)) +
    (value₂ p q r s D e j + y * height₂ p q r s D e j + p * b r s * (b r s + e) * J q r s * (1 - r) * (b r s + y - D)) * z := by
  simp only [target, value₂, slope₂, edge₂, height₂, N, M, h, C, b, J, G]; ring

/-! ## Signs of the simple numbers -/

theorem b_pos (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) : 0 < b r s := by rw [b]; nlinarith [mul_pos hr hs]

theorem J_pos (hr : 0 < r) (hs : 0 < s) (hq : 0 < q) : 0 < J q r s := by rw [J]; positivity

theorem G_pos (hr : 0 < r) (hr1 : r < 1) (hq : 0 < q) : 0 < G q r := by rw [G]; nlinarith [mul_pos hq (sub_pos.2 hr1)]

theorem b_mul_add (hs1 : s < 1) (hs : 0 < s) (he : 0 < e) (hr : 0 < r) (hj : 0 ≤ j) : 0 < b r s * (b r s + e) + s * C r s e j := by
  have := b_pos hr hs hs1
  have e1 : b r s * (b r s + e) + s * C r s e j = b r s + (1 - s) * e + s * r * j := by simp only [C, b]; ring
  rw [e1]
  have := mul_pos (sub_pos.2 hs1) he
  have : 0 ≤ s * r * j := by positivity
  linarith

/-- The first combination has nonnegative multipliers. -/
theorem target_pos_of_first {ρ : ℝ} (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hr : 0 < r) (hq : 0 < q) (he : 0 < e) (hj : 0 ≤ j) (hy : 0 ≤ y) (hz : 0 ≤
    z)
    (hρ : (p - s) / s ≤ ρ) (h1 : 0 < (b r s * (b r s + e) + s * C r s e j) * ((p + q - 1 - ρ) / p) - b r s * (e - r * j))
    (h2 : 0 < G q r * e + q * b r s * ((p + q - 1 - ρ) / p) - (e - r * j) * J q r s)
    (c1 : 0 ≤ s * X - E) (c2 : 0 ≤ (p - s - ρ * s) * X + (1 + ρ) * E - (p + q - 1 - ρ) * (b r s + z))
    (c3 : 0 ≤ (G q r - (b r s + e) * r) * z + (b r s + e) * J q r s * F - J q r s * X + r * E - G q r * e) : 0 < target r s e j y z F X E := by
  have p0 : 0 < p := hs.trans hsp
  have b0 := b_pos hr hs (hsp.trans hp)
  have J0 := J_pos hr hs hq
  have K := b_mul_add (hsp.trans hp) hs he hr hj
  have ρ0 : 0 < ρ := (div_pos (sub_pos.2 hsp) hs).trans_le hρ
  have ρ1 : 0 ≤ s * ρ - (p - s) := by rw [div_le_iff₀ hs] at hρ; linarith
  have e1 : p * ((p + q - 1 - ρ) / p) = p + q - 1 - ρ := by field_simp
  have id := target_first (p := p) (q := q) (r := r) (s := s) (e := e) (j := j) (y := y) (z := z) (F := F) (X := X) (E := E) ((p + q - 1 - ρ) / p)
  rw [e1, show p + q - 1 - (p + q - 1 - ρ) = ρ by ring] at id
  have m : 0 ≤ (1 + ρ) * (b r s * (b r s + e)) + (s * ρ - (p - s)) * C r s e j := by
    rcases le_total 0 (C r s e j) with k | k
    · have := mul_nonneg ρ1 k; positivity
    · have e2 : (1 + ρ) * (b r s * (b r s + e)) + (s * ρ - (p - s)) * C r s e j =
        (1 + ρ) * (b r s * (b r s + e) + s * C r s e j) + p * (-C r s e j) := by ring
      rw [e2]
      have := mul_pos (by linarith : 0 < 1 + ρ) K
      have := mul_nonneg p0.le (neg_nonneg.2 k)
      linarith
  refine pos_of_mul_pos_right (a := p * J q r s) ?_ (by positivity)
  rw [id]
  have t1 : 0 < p * J q r s * (b r s + z) * ((b r s * (b r s + e) + s * C r s e j) * ((p + q - 1 - ρ) / p) - b r s * (e - r * j)) :=
      mul_pos (by positivity) h1
  have t2 := mul_nonneg (by positivity : 0 ≤ p * y * (b r s + z)) h2.le
  have t3 := mul_nonneg (by positivity : 0 ≤ J q r s * (b r s * (b r s + e) + s * C r s e j) + b r s * y * q) c2
  have t4 := mul_nonneg (by positivity : 0 ≤ b r s * p * y) c3
  have t5 := mul_nonneg (add_nonneg (mul_nonneg J0.le m) (by positivity : 0 ≤ b r s * y * ((1 + ρ) * q + p * r))) c1
  linarith

/-- The second combination has nonnegative multipliers. -/
theorem target_pos_of_second (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hr : 0 < r) (hr1 : r < 1) (hq : 0 < q) (hh : 0 < h q s) (hD : 0 < D) (he : 0 <
    e) (hy : 0 ≤ y)
    (hyD : D ≤ b r s + y) (hz : 0 ≤ z)
    (h1 : 0 < value₂ p q r s D e j) (h2 : 0 < slope₂ p q r s D e j) (h3 : 0 < edge₂ p q r s D e j) (h4 : 0 < height₂ p q r s D e j)
    (c2 : 0 ≤ (p - s - (p - s) / s * s) * X + (1 + (p - s) / s) * E - (p + q - 1 - (p - s) / s) * (b r s + z)) (c4 : 0 ≤ X - b r s * F)
    (c5 : 0 ≤ (r * (p + q - 1) - J q r s * (1 - r) - (p + q - 1 + D) * r) * z + J q r s * (p + q - 1 + D - (p - s) * (1 - r)) * F - r * (p - s) * X -
        r * E +
        r * (p + q - 1) * b r s + J q r s * (1 - r) * (p + q - 1) - (p + q - 1 + D) * G q r) : 0 < target r s e j y z F X E := by
  have p0 : 0 < p := hs.trans hsp
  have b0 := b_pos hr hs (hsp.trans hp)
  have J0 := J_pos hr hs hq
  have a0 := sub_pos.2 hsp
  have w0 := sub_pos.2 hr1
  have N0 : 0 < N p q r s D := by rw [N]; positivity
  have c2' : 0 ≤ p * E - M p q s * (b r s + z) := by
    have := mul_nonneg hs.le c2
    convert this using 1
    rw [M]; field_simp; ring
  refine pos_of_mul_pos_right (a := p * N p q r s D) ?_ (by positivity)
  rw [target_second]
  have t1 := mul_pos b0 h1
  have t2 := mul_nonneg (mul_nonneg b0.le hy) h2.le
  have t3 := mul_nonneg (by positivity : 0 ≤ p * b r s * (b r s + e) * (b r s + y)) c5
  have t4 := mul_nonneg (by positivity : 0 ≤ p * b r s * (b r s + e) * (N p q r s D + r * (p - s) * (b r s + y))) c4
  have t5 := mul_nonneg (add_nonneg h3.le (by positivity : 0 ≤ b r s * r * (b r s + e) * y)) c2'
  have t6 := mul_nonneg (add_nonneg (add_nonneg h1.le (mul_nonneg hy h4.le))
    (mul_nonneg (by positivity : 0 ≤ p * b r s * (b r s + e) * J q r s * (1 - r)) (sub_nonneg.2 hyD))) hz
  linarith

/-! ## From the ends to the interior -/

/-- An affine function is positive between two points where it is positive. -/
theorem pos_between {f : ℝ → ℝ} (hf : ∀ x, f x = f 0 + x * (f 1 - f 0)) {u x : ℝ} (hu : 0 < f u) (h1 : 0 < f 1) (hux : u ≤ x) (hx : x ≤ 1) : 0 < f x
    := by
  rcases hx.eq_or_lt with rfl | hx
  · exact h1
  · have e : (1 - u) * f x = (1 - x) * f u + (x - u) * f 1 := by rw [hf u, hf x]; ring
    have : 0 < (1 - u) * f x := by rw [e]; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hx) hu) (mul_nonneg (sub_nonneg.2 hux) h1.le)
    exact pos_of_mul_pos_right this (by linarith)

/-- A function of `(e, j)` that is affine and increasing in `j` is positive at `(e, j)`, if it is positive at `(0, 0)` and `(v,
i)` and `e / v * i ≤ j`. -/
theorem pos_of_ray {f : ℝ → ℝ → ℝ} (a₁ a₂ : ℝ) (hf : ∀ e j, f e j = f 0 0 + a₁ * e + a₂ * j) (ha : 0 ≤ a₂) {v i : ℝ} (hv : 0 < v) (he : 0 ≤ e) (hev :
    e ≤ v)
    (hij : e * i ≤ v * j) (h0 : 0 < f 0 0) (h1 : 0 < f v i) : 0 < f e j := by
  have e1 : v * f e j = (v - e) * f 0 0 + e * f v i + a₂ * (v * j - e * i) := by rw [hf v i, hf e j]; ring
  have h2 := mul_nonneg ha (sub_nonneg.2 hij)
  refine pos_of_mul_pos_right (a := v) ?_ hv.le
  rw [e1]
  rcases he.eq_or_lt with rfl | he
  · have := mul_pos (sub_pos.2 hv) h0; linarith
  · have := mul_pos he h1; have := mul_nonneg (sub_nonneg.2 hev) h0.le; linarith

theorem M_add_pos (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (hp : 0 < p) : 0 < p * b r s + M p q s := by
  rw [b, M]; have := mul_pos hs hq; have := mul_pos hp (mul_pos hr hs); linarith

/-- The first corner: from `(v, i)` to `(e, j)`. -/
theorem first_of_ray (hs : 0 < s) (hp : 0 < p) (hs1 : s < 1) (hq : 0 < q) (hr : 0 < r) {v i : ℝ} (hv : 0 < v) (he : 0 ≤ e) (hev : e ≤ v) (hij : e * i
    ≤ v * j)
    (hM : 0 < M p q s) (h1 : 0 < value₁ p q r s v i) (h2 : 0 < slope₁ p q r s v i) : 0 < value₁ p q r s e j ∧ 0 < slope₁ p q r s e j := by
  have b0 := b_pos hr hs hs1
  have J0 := J_pos hr hs hq
  constructor
  · refine pos_of_ray (f := value₁ p q r s) ((b r s - s * r) * M p q s - p * s * b r s) (s * r * (p * b r s + M p q s)) (fun e j =>
        by simp only [value₁, C]; ring)
      (mul_nonneg (by positivity) (M_add_pos hs hq hr hp).le) hv he hev hij ?_ h1
    have : value₁ p q r s 0 0 = b r s * M p q s := by simp only [value₁, C, b]; ring
    rw [this]; positivity
  · refine pos_of_ray (f := slope₁ p q r s) (-(p * s * (r * h q s))) (p * s * (r * J q r s)) (fun e j =>
        by simp only [slope₁]; ring) (by positivity) hv he hev hij ?_ h2
    have : slope₁ p q r s 0 0 = q * b r s * M p q s := by simp only [slope₁]; ring
    rw [this]; positivity

/-- The second corner: from `(v, i)` to `(e, j)`. -/
theorem second_of_ray (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : 0 < q) (hr : 0 < r) (hr1 : r < 1) (hh : 0 < h q s) (hD : 1 - s < D) {v i : ℝ} (hv
    : 0 < v) (he : 0 ≤ e)
    (hev : e ≤ v) (hij : e * i ≤ v * j)
    (k1 : 0 < p * D * G q r + r * b r s * M p q s) (k2 : 0 < b r s * (p * D * G q r + r * b r s * M p q s) + N p q r s D * M p q s * (1 - r))
    (h1 : 0 < value₂ p q r s D v i) (h2 : 0 < slope₂ p q r s D v i) (h3 : 0 < edge₂ p q r s D v i) (h4 : 0 < height₂ p q r s D v i) :
    0 < value₂ p q r s D e j ∧ 0 < slope₂ p q r s D e j ∧ 0 < edge₂ p q r s D e j ∧ 0 < height₂ p q r s D e j := by
  have p0 : 0 < p := hs.trans hsp
  have b0 := b_pos hr hs (hsp.trans hp)
  have J0 := J_pos hr hs hq
  have w0 := sub_pos.2 hr1
  have a0 := sub_pos.2 hsp
  have D0 : 0 < D := by linarith [hsp.trans hp]
  have N0 : 0 < N p q r s D := by rw [N]; positivity
  have m0 := M_add_pos hs hq hr p0
  have m1 : 0 < p * D + M p q s := by rw [M]; nlinarith [mul_pos hs hq, mul_pos p0 (sub_pos.2 hD)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine pos_of_ray (f := value₂ p q r s D) (b r s * (p * D * G q r + r * b r s * M p q s - p * N p q r s D) - N p q r s D * M p q s * r)
      (r * N p q r s D * (p * b r s + M p q s)) (fun e j => by simp only [value₂, slope₂, C]; ring) (by positivity) hv he hev hij ?_ h1
    have : value₂ p q r s D 0 0 = b r s * (b r s * (p * D * G q r + r * b r s * M p q s) + N p q r s D * M p q s * (1 - r)) := by
        simp only [value₂, slope₂, C]; ring
    rw [this]; positivity
  · refine pos_of_ray (f := slope₂ p q r s D) (p * D * G q r + r * b r s * M p q s - p * N p q r s D) (p * N p q r s D * r)
      (fun e j => by simp only [slope₂]; ring) (by positivity) hv he hev hij ?_ h2
    have : slope₂ p q r s D 0 0 = b r s * (p * D * G q r + r * b r s * M p q s) := by simp only [slope₂]; ring
    rw [this]; positivity
  · refine pos_of_ray (f := edge₂ p q r s D) (r * b r s ^ 2 - r * N p q r s D) (r * N p q r s D) (fun e j =>
        by simp only [edge₂, C]; ring) (by positivity) hv he hev hij ?_ h3
    have : edge₂ p q r s D 0 0 = b r s * (1 - r) * N p q r s D + r * b r s * b r s ^ 2 := by simp only [edge₂, C]; ring
    rw [this]; positivity
  · refine pos_of_ray (f := height₂ p q r s D) (b r s * r * (p * D + M p q s) - p * r * N p q r s D) (p * r * N p q r s D) (fun e j =>
        by simp only [height₂, C]; ring)
      (by positivity) hv he hev hij ?_ h4
    have : height₂ p q r s D 0 0 = p * (b r s * (1 - r)) * N p q r s D + b r s * r * b r s * (p * D + M p q s) := by simp only [height₂, C]; ring
    rw [this]; positivity

/-- The four tests are affine in `D`. -/
theorem second_of_ends {u v i : ℝ} (hu : u ≤ D) (hD : D ≤ 1)
    (h0 : 0 < value₂ p q r s u v i ∧ 0 < slope₂ p q r s u v i ∧ 0 < edge₂ p q r s u v i ∧ 0 < height₂ p q r s u v i)
    (h1 : 0 < value₂ p q r s 1 v i ∧ 0 < slope₂ p q r s 1 v i ∧ 0 < edge₂ p q r s 1 v i ∧ 0 < height₂ p q r s 1 v i) :
    0 < value₂ p q r s D v i ∧ 0 < slope₂ p q r s D v i ∧ 0 < edge₂ p q r s D v i ∧ 0 < height₂ p q r s D v i :=
  ⟨pos_between (f := fun D => value₂ p q r s D v i) (fun D => by simp only [value₂, slope₂, N]; ring) h0.1 h1.1 hu hD,
    pos_between (f := fun D => slope₂ p q r s D v i) (fun D => by simp only [slope₂, N]; ring) h0.2.1 h1.2.1 hu hD,
    pos_between (f := fun D => edge₂ p q r s D v i) (fun D => by simp only [edge₂, N]; ring) h0.2.2.1 h1.2.2.1 hu hD,
    pos_between (f := fun D => height₂ p q r s D v i) (fun D => by simp only [height₂, N]; ring) h0.2.2.2 h1.2.2.2 hu hD⟩

/-! ## The second branch of the maximum -/

/-- If `ρ` is the second of the two numbers, the first corner works. -/
theorem first_of_branch (hs : 0 < s) (hsp : s < p) (hp : p < 1) (hq : 0 < q) (hr : 0 < r) (hr1 : r < 1) (hD : 0 < D) (he : 0 < e) (hj : 0 ≤ j)
    (hρ : (p - s) / s ≤ (p - s) * (p + q - 1 + D) / (p - s + s * D + p * e)) :
    0 < (b r s * (b r s + e) + s * C r s e j) * ((p + q - 1 - (p - s) * (p + q - 1 + D) / (p - s + s * D + p * e)) / p) - b r s * (e - r * j) ∧
    0 < G q r * e + q * b r s * ((p + q - 1 - (p - s) * (p + q - 1 + D) / (p - s + s * D + p * e)) / p) - (e - r * j) * J q r s := by
  have p0 : 0 < p := hs.trans hsp
  have s1 := hsp.trans hp
  have b0 := b_pos hr hs s1
  have J0 := J_pos hr hs hq
  have a0 := sub_pos.2 hsp
  have t0 := sub_pos.2 s1
  have n0 : 0 < p - s + s * D + p * e := by positivity
  have d : 0 ≤ s * (p + q - 1) - (p - s) - p * e := by
    rw [div_le_div_iff₀ hs n0] at hρ
    have : p - s + s * D + p * e ≤ (p + q - 1 + D) * s := le_of_mul_le_mul_left (by linarith) a0
    linarith
  have x0 : e < (p + q - 1 - (p - s) * (p + q - 1 + D) / (p - s + s * D + p * e)) / p := by
    rw [lt_div_iff₀ p0, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ n0]
    have i : s * ((p + q - 1 - e * p) * (p - s + s * D + p * e) - (p - s) * (p + q - 1 + D)) =
        (1 - s) * p * e * (p - s + s * D + p * e) + (s * (p + q - 1) - (p - s) - p * e) * (s * D + p * e) := by ring
    have : 0 < s * ((p + q - 1 - e * p) * (p - s + s * D + p * e) - (p - s) * (p + q - 1 + D)) := by rw [i]; positivity
    exact sub_pos.1 (pos_of_mul_pos_right this hs.le)
  generalize (p + q - 1 - (p - s) * (p + q - 1 + D) / (p - s + s * D + p * e)) / p = x at x0
  have y0 := he.trans x0
  constructor
  · have e1 : (b r s * (b r s + e) + s * C r s e j) * x - b r s * (e - r * j) = b r s * (x - e) + ((1 - s) * e + s * r * j) * x + b r s * r * j := by
        simp only [C, b]; ring
    rw [e1]
    have := mul_pos b0 (sub_pos.2 x0)
    positivity
  · have e1 : G q r * e + q * b r s * x - (e - r * j) * J q r s = q * b r s * (x - e) + (1 - s) * (q * (1 - r) + r) * e + r * j * J q r s := by
        simp only [G, J, b]; ring
    rw [e1]
    have := mul_pos (mul_pos hq b0) (sub_pos.2 x0)
    have := sub_pos.2 hr1
    positivity

/-- The first corner on the first branch, from the polynomials. -/
theorem first_of_polynomials (hs : 0 < s) (hp : 0 < p) (h1 : 0 < value₁ p q r s e j) (h2 : 0 < slope₁ p q r s e j) :
    0 < (b r s * (b r s + e) + s * C r s e j) * ((p + q - 1 - (p - s) / s) / p) - b r s * (e - r * j) ∧
    0 < G q r * e + q * b r s * ((p + q - 1 - (p - s) / s) / p) - (e - r * j) * J q r s := by
  have hx : (p + q - 1 - (p - s) / s) / p = M p q s / (p * s) := by rw [M]; field_simp; ring
  rw [hx]
  constructor
  · have : (b r s * (b r s + e) + s * C r s e j) * (M p q s / (p * s)) - b r s * (e - r * j) = value₁ p q r s e j / (p * s) := by
        rw [value₁]; field_simp
    rw [this]; positivity
  · have : G q r * e + q * b r s * (M p q s / (p * s)) - (e - r * j) * J q r s = slope₁ p q r s e j / (p * s) := by
      rw [slope₁]; field_simp; simp only [G, J, h]; ring
    rw [this]; positivity

end SixNumbers.Shape
