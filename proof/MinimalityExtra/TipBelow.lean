module

public import MinimalityExtra.TipPiercing

/-!
# The angles at the tip, without positive products of the normals

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The coordinates of `x 3`, `x 4`, `x 5` are taken from the tip `x 6` in the basis `x 0 - x 6`, `x 1 - x 6`, `x 2 - x 6`, and those off the
diagonal are less than `1`. If the solid is not locally Rupert, then no angle at the tip is acute.

- `rim5_pairs`, `rim6_pairs`: an outline with five or six corners in which no two corners that are not neighbors are both peaks.
- `Numbers`: the equations and inequalities between the coordinates and the values of the normals.
- `Numbers.order5`, `Numbers.order6`: the order of `x 5`, `x 4`, `x 3` on the outline in the view along the edge to `x 0`.
- `Solid.five`, `Solid.six_corners`: the views next to an edge at the tip in which the outline has five and six corners.
- `Solid.no_acute`: Take the largest of the three products of the edges at the tip. If it is positive, then a view next to one of its two edges has one hill.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipPiercing

/-! ## Outlines with five and six corners -/

/-- An outline with five corners. For each pair of corners that are not neighbors, not both are peaks. -/
theorem rim5_pairs {x : Fin 7 → ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (ac : ⟪x e - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x b - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x b - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → False)
    (ad : ⟪x e - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x b - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → ⟪x e - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → False)
    (bd : ⟪x a - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → ⟪x e - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → False)
    (be : ⟪x a - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → ⟪x a - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → False)
    (ce : ⟪x b - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → ⟪x a - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → False) :
    IsLocallyRupert (Finset.univ.image x) := by
  simp only [← heights] at ac ad bd be ce
  refine rim (v := v) hx hu 5 (by norm_num) (![a, b, c, d, e] : Fin 5 → Fin 7) hn ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact ac
    | exact ad
    | exact bd
    | exact be
    | exact ce
    | exact fun k1 k2 k3 k4 => ac k3 k4 k1 k2
    | exact fun k1 k2 k3 k4 => ad k3 k4 k1 k2
    | exact fun k1 k2 k3 k4 => bd k3 k4 k1 k2
    | exact fun k1 k2 k3 k4 => be k3 k4 k1 k2
    | exact fun k1 k2 k3 k4 => ce k3 k4 k1 k2

/-- An outline with six corners `a`, ..., `f`. If neither `a` nor `f` is a peak, then three pairs of corners are left. -/
theorem rim6_pairs {x : Fin 7 → ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e f : Fin 7) (hn : Function.Injective ![a, b, c, d, e, f])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e f) (h6 : Side x u v f a)
    (pa : ⟪x a - x 6, u⟫ < ⟪x b - x 6, u⟫) (pf : ⟪x f - x 6, u⟫ < ⟪x e - x 6, u⟫)
    (bd : ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → False)
    (be : ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → False)
    (ce : ⟪x d - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → False) :
    IsLocallyRupert (Finset.univ.image x) := by
  simp only [← heights] at bd be ce
  have qa := lt_of_not_ge fun h => not_le.2 pa ((heights _ _).1 h)
  have qf := lt_of_not_ge fun h => not_le.2 pf ((heights _ _).1 h)
  refine rim (v := v) hx hu 6 (by norm_num) (![a, b, c, d, e, f] : Fin 6 → Fin 7) hn ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5, h6]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 qa k2
    | exact fun k1 k2 k3 k4 => not_le.2 qa k4
    | exact fun k1 k2 k3 k4 => not_le.2 qf k1
    | exact fun k1 k2 k3 k4 => not_le.2 qf k3
    | exact fun k1 k2 k3 k4 => bd k2 k3
    | exact fun k1 k2 k3 k4 => bd k4 k1
    | exact fun k1 k2 k3 k4 => be k2 k3
    | exact fun k1 k2 k3 k4 => be k4 k1
    | exact fun k1 k2 k3 k4 => ce k2 k3
    | exact fun k1 k2 k3 k4 => ce k4 k1

/-! ## Points in a square -/

/-- A line through the corner `(1, 0)` and the point `(x₂, z₂)`, and a point `(x, z)` below it. -/
theorem below_line {c r x₂ z₂ x z : ℝ} (hc : 0 < c) (hz : 0 < z₂) (h : c * x₂ + r * z₂ = c) (h' : c * x + r * z ≤ c) : (1 - x₂) * z ≤ (1 - x) * z₂ := by
  have : 0 ≤ c * ((1 - x) * z₂ - (1 - x₂) * z) := by
    have e : c * ((1 - x) * z₂ - (1 - x₂) * z) = z₂ * (c - (c * x + r * z)) := by linear_combination z * h
    rw [e]; exact mul_nonneg hz.le (sub_nonneg.2 h')
  linarith [nonneg_of_mul_nonneg_right this hc]

/-- Two corners of a convex outline from `(1, 0)` to `(0, 1)`. The second one is higher. -/
theorem second_higher {x₂ z₂ x₀ z₀ : ℝ} (hz : z₀ < 1) (h : 1 < x₀ + z₀) (h1 : (1 - x₂) * z₀ ≤ (1 - x₀) * z₂) (h2 : (1 - z₀) * x₂ ≤ (1 - z₂) * x₀) (h0 : 0 < z₀) : z₂ ≤ z₀ := by
  by_contra! k
  have a : (x₀ - x₂) * z₀ ≤ (1 - x₀) * (z₂ - z₀) := by linarith
  have b : (z₂ - z₀) * x₀ ≤ (1 - z₀) * (x₀ - x₂) := by linarith
  have c := mul_le_mul_of_nonneg_left a (sub_pos.2 hz).le
  have d := mul_le_mul_of_nonneg_left b h0.le
  have e := mul_pos (sub_pos.2 k) (sub_pos.2 h)
  linarith

theorem coefficient_pos {p r c y z : ℝ} (hc : 0 < c) (hr : r < c) (h0 : 0 < z) (h1 : z < 1) (hy : 0 < y) (h : p * y + r * z = c) : 0 < p := by
  have : 0 < p * y := by linarith [mul_pos (sub_pos.2 hr) h0, mul_pos hc (sub_pos.2 h1)]
  exact pos_of_mul_pos_left this hy.le

/-- Two corners of a convex outline that starts at `(1, 0)`, and the line through them, which is above `(1, 0)`. -/
theorem order_on_line {p r c x₂ z₂ x₁ z₁ : ℝ} (hp : 0 < p) (hr : 0 < r) (hpc : p < c) (h2 : p * x₂ + r * z₂ = c) (h1 : p * x₁ + r * z₁ = c) (h : (1 - x₂) * z₁ ≤ (1 - x₁) * z₂) : z₂ ≤ z₁ ∧ x₁ ≤ x₂ := by
  have a : z₂ ≤ z₁ := by
    have e : p * ((1 - x₁) * z₂ - (1 - x₂) * z₁) = (c - p) * (z₁ - z₂) := by linear_combination z₁ * h2 - z₂ * h1
    have : 0 ≤ (c - p) * (z₁ - z₂) := by rw [← e]; exact mul_nonneg hp.le (sub_nonneg.2 h)
    linarith [nonneg_of_mul_nonneg_right this (sub_pos.2 hpc)]
  refine ⟨a, ?_⟩
  have : 0 ≤ p * (x₂ - x₁) := by
    have e : p * (x₂ - x₁) = r * (z₁ - z₂) := by linear_combination h2 - h1
    rw [e]; exact mul_nonneg hr.le (sub_nonneg.2 a)
  linarith [nonneg_of_mul_nonneg_right this hp]

/-! ## The numbers of the solid -/

/-- The equations and inequalities between the coordinates `q` and the values `b`, `H`, `φ` of the normals on the edges at the tip, and two inequalities that hold if the solid is not locally Rupert (`s0`, `two`) or by assumption (the numbers off the diagonal are
less than `1`). -/
structure Numbers (q b : Fin 3 → Fin 3 → ℝ) (H φ : Fin 3 → ℝ) : Prop where
  p : ∀ i j, 0 < q i j
  l : ∀ i j, i ≠ j → q i j < 1
  s0 : 1 < q 0 1 + q 0 2
  R0 : 0 < q 0 0 + q 0 1 + q 0 2 - 1
  R2 : 0 < q 2 0 + q 2 1 + q 2 2 - 1
  c02 : (q 0 0 + q 0 1 + q 0 2 - 1) * q 2 2 < q 0 2 * (q 2 0 + q 2 1 + q 2 2 - 1)
  c10 : (q 1 0 + q 1 1 + q 1 2 - 1) * q 0 0 < q 1 0 * (q 0 0 + q 0 1 + q 0 2 - 1)
  c20 : (q 2 0 + q 2 1 + q 2 2 - 1) * q 0 0 < q 2 0 * (q 0 0 + q 0 1 + q 0 2 - 1)
  two : q 0 0 * (q 1 0 + q 1 1 + q 1 2 - 1) + q 1 1 * (q 0 0 + q 0 1 + q 0 2 - 1) < (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 1 + q 1 2 - 1)
  g01 : q 1 0 + q 1 1 * b 0 1 + q 1 2 * b 0 2 = 1
  g02 : q 2 0 + q 2 1 * b 0 1 + q 2 2 * b 0 2 = 1
  g10 : q 0 0 * b 1 0 + q 0 1 + q 0 2 * b 1 2 = 1
  g12 : q 2 0 * b 1 0 + q 2 1 + q 2 2 * b 1 2 = 1
  g11 : q 1 0 * b 1 0 + q 1 1 + q 1 2 * b 1 2 < 1
  g20 : q 0 0 * b 2 0 + q 0 1 * b 2 1 + q 0 2 = 1
  g21 : q 1 0 * b 2 0 + q 1 1 * b 2 1 + q 1 2 = 1
  g22 : q 2 0 * b 2 0 + q 2 1 * b 2 1 + q 2 2 < 1
  bl : ∀ i j, i ≠ j → b i j < 1
  h0 : q 0 0 * H 0 + q 0 1 * H 1 + q 0 2 * H 2 = 1
  h1 : q 1 0 * H 0 + q 1 1 * H 1 + q 1 2 * H 2 = 1
  h2 : q 2 0 * H 0 + q 2 1 * H 1 + q 2 2 * H 2 = 1
  hl : ∀ i, H i < 1
  f0 : q 0 0 * φ 0 + q 0 1 + q 0 2 = 1
  f01 : q 1 0 * φ 0 + q 1 1 + q 1 2 < 1
  f02 : q 2 0 * φ 0 + q 2 1 + q 2 2 < 1
  f2 : q 2 0 + q 2 1 + q 2 2 * φ 2 = 1
  f20 : q 0 0 + q 0 1 + q 0 2 * φ 2 < 1
  f21 : q 1 0 + q 1 1 + q 1 2 * φ 2 < 1

/-- From two comparisons with the sums, a comparison of products. -/
theorem products_lt {A B a b c d : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hd : 0 < d) (h1 : A * a < b * B) (h2 : B * d < c * A) : a * d < b * c := by
  have := mul_lt_mul'' h1 h2 (mul_pos hA ha).le (mul_pos hB hd).le
  have h : 0 < A * B * (b * c - a * d) := by linarith
  linarith only [pos_of_mul_pos_right h (mul_pos hA hB).le]

variable {q b : Fin 3 → Fin 3 → ℝ} {H φ : Fin 3 → ℝ}

theorem Numbers.φ0_neg (N : Numbers q b H φ) : φ 0 < 0 := by
  by_contra! k
  linarith [mul_nonneg (N.p 0 0).le k, N.f0, N.s0]

theorem Numbers.b12_pos (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) : 0 < b 1 2 := by
  have : 0 < b 1 2 * q 0 2 := by linarith [mul_nonneg (N.p 0 0).le (neg_nonneg.2 hb), N.g10, N.l 0 1 (by decide)]
  exact pos_of_mul_pos_left this (N.p 0 2).le

/-- Below the side from `x 1` to `x 5`. -/
theorem Numbers.side1 (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) : (1 - q 2 1) * q 0 2 ≤ (1 - q 0 1) * q 2 2 ∧ (1 - q 2 1) * q 1 2 ≤ (1 - q 1 1) * q 2 2 := by
  have a := mul_le_mul_of_nonneg_left N.f20.le (neg_nonneg.2 hb)
  have a' := mul_le_mul_of_nonneg_left N.f21.le (neg_nonneg.2 hb)
  have e : (1 - b 1 0) * q 2 1 + (b 1 2 - b 1 0 * φ 2) * q 2 2 = 1 - b 1 0 := by linear_combination N.g12 - b 1 0 * N.f2
  exact ⟨below_line (c := 1 - b 1 0) (by linarith) (N.p 2 2) e (by linarith [N.g10]), below_line (c := 1 - b 1 0) (by linarith) (N.p 2 2) e (by linarith [N.g11])⟩

/-- Below the side from `x 3` to `x 2`. -/
theorem Numbers.side2 (N : Numbers q b H φ) (hb : 0 < b 2 0) : (1 - q 0 2) * q 2 1 ≤ (1 - q 2 2) * q 0 1 ∧ (1 - q 0 2) * q 1 1 ≤ (1 - q 1 2) * q 0 1 := by
  have f := N.φ0_neg
  have a := mul_le_mul_of_nonneg_left N.f02.le hb.le
  have a' := mul_le_mul_of_nonneg_left N.f01.le hb.le
  have c := mul_le_mul_of_nonneg_left N.g22.le (neg_pos.2 f).le
  have e : (b 2 0 - φ 0) * q 0 2 + (b 2 0 - φ 0 * b 2 1) * q 0 1 = b 2 0 - φ 0 := by linear_combination b 2 0 * N.f0 - φ 0 * N.g20
  have g : -φ 0 * (q 1 0 * b 2 0 + q 1 1 * b 2 1 + q 1 2) = -φ 0 := by rw [N.g21, mul_one]
  exact ⟨below_line (by linarith) (N.p 0 1) e (by linarith only [a, c]), below_line (by linarith) (N.p 0 1) e (by linarith)⟩

theorem Numbers.order5 (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) (hb' : 0 < b 2 0) : q 2 2 ≤ q 0 2 :=
  second_higher (N.l 0 2 (by decide)) N.s0 (N.side1 hb).1 (N.side2 hb').1 (N.p 0 2)

/-- The order of the three corners `x 5`, `x 4`, `x 3`. -/
theorem Numbers.order6 (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) (hb' : 0 < b 2 0) (hH : H 0 ≤ 0) : (q 2 2 ≤ q 1 2 ∧ q 1 1 ≤ q 2 1) ∧ q 0 1 ≤ q 1 1 ∧ q 1 2 ≤ q 0 2 := by
  have n := neg_nonneg.2 hH
  constructor
  · have k1 := mul_le_mul_of_nonneg_left (N.bl 0 1 (by decide)).le n
    have k2 := mul_le_mul_of_nonneg_left (N.bl 0 2 (by decide)).le n
    have e2 : (H 1 - H 0 * b 0 1) * q 2 1 + (H 2 - H 0 * b 0 2) * q 2 2 = 1 - H 0 := by linear_combination N.h2 - H 0 * N.g02
    have e1 : (H 1 - H 0 * b 0 1) * q 1 1 + (H 2 - H 0 * b 0 2) * q 1 2 = 1 - H 0 := by linear_combination N.h1 - H 0 * N.g01
    have hp := coefficient_pos (by linarith) (by linarith only [k2, N.hl 2]) (N.p 1 2) (N.l 1 2 (by decide)) (N.p 1 1) e1
    have hr := coefficient_pos (by linarith only [hH]) (by linarith [N.hl 1]) (N.p 2 1) (N.l 2 1 (by decide)) (N.p 2 2)
      (by linarith only [e2] : (H 2 - H 0 * b 0 2) * q 2 2 + (H 1 - H 0 * b 0 1) * q 2 1 = 1 - H 0)
    exact order_on_line hp hr (by linarith [N.hl 1]) e2 e1 (N.side1 hb).2
  · have k1 := mul_le_mul_of_nonneg_left (N.bl 2 1 (by decide)).le n
    have k2 := mul_lt_mul_of_pos_left (N.hl 1) hb'
    have k3 := mul_lt_mul_of_pos_left (N.hl 2) hb'
    have e0 : (b 2 0 * H 1 - H 0 * b 2 1) * q 0 1 + (b 2 0 * H 2 - H 0) * q 0 2 = b 2 0 - H 0 := by linear_combination b 2 0 * N.h0 - H 0 * N.g20
    have e1 : (b 2 0 * H 1 - H 0 * b 2 1) * q 1 1 + (b 2 0 * H 2 - H 0) * q 1 2 = b 2 0 - H 0 := by linear_combination b 2 0 * N.h1 - H 0 * N.g21
    have hp := coefficient_pos (by linarith) (by linarith) (N.p 0 2) (N.l 0 2 (by decide)) (N.p 0 1) e0
    have hr := coefficient_pos (by linarith) (by linarith) (N.p 0 1) (N.l 0 1 (by decide)) (N.p 0 2)
      (by linarith only [e0] : (b 2 0 * H 2 - H 0) * q 0 2 + (b 2 0 * H 1 - H 0 * b 2 1) * q 0 1 = b 2 0 - H 0)
    exact order_on_line hr hp (by linarith) (by linarith : (b 2 0 * H 2 - H 0) * q 0 2 + (b 2 0 * H 1 - H 0 * b 2 1) * q 0 1 = b 2 0 - H 0) (by linarith) (N.side2 hb').2

theorem Numbers.H1_pos (N : Numbers q b H φ) (hH : H 0 ≤ 0) : 0 < H 1 := by
  have a := mul_nonneg (N.p 0 0).le (neg_nonneg.2 hH)
  have c := mul_lt_mul_of_pos_left (N.hl 2) (N.p 0 2)
  have : 0 < H 1 * q 0 1 := by linarith [N.h0, N.l 0 2 (by decide)]
  exact pos_of_mul_pos_left this (N.p 0 1).le

theorem Numbers.m02 (N : Numbers q b H φ) : q 0 0 * q 2 2 < q 0 2 * q 2 0 := by
  linarith [products_lt N.R0 N.R2 (N.p 2 2) (N.p 0 0) N.c02 N.c20]

/-- The three points `x 3`, `x 4`, `x 5` have the orientation of `x 0`, `x 1`, `x 2`, seen from the tip. -/
theorem Numbers.det_pos (N : Numbers q b H φ) :
    0 < q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) - q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) + q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0) := by
  set Δ := q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) - q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) + q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0) with hΔ
  have e : Δ * (1 - H 1) = (1 - (q 1 0 * b 1 0 + q 1 1 + q 1 2 * b 1 2)) * (q 0 2 * q 2 0 - q 0 0 * q 2 2) := by
    rw [hΔ]
    linear_combination (q 1 2 * q 2 0 - q 1 0 * q 2 2) * (N.g10 - N.h0) + (q 0 0 * q 2 2 - q 0 2 * q 2 0) * (- N.h1) + (q 0 2 * q 1 0 - q 0 0 * q 1 2) * (N.g12 - N.h2)
  have : 0 < Δ * (1 - H 1) := by rw [e]; exact mul_pos (sub_pos.2 N.g11) (sub_pos.2 N.m02)
  exact pos_of_mul_pos_left this (sub_pos.2 (N.hl 1)).le

/-- The corner `x 4` between `x 5` and `x 3` is not lower than both. -/
theorem Numbers.no_valley (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) (hb' : 0 < b 2 0) (hH : H 0 ≤ 0) {W J K : ℝ} (hW : 0 < W) (hJ : 0 < J)
    (h1 : q 1 0 * W + q 1 1 * J + q 1 2 * K ≤ q 2 0 * W + q 2 1 * J + q 2 2 * K) (h2 : q 1 0 * W + q 1 1 * J + q 1 2 * K ≤ q 0 0 * W + q 0 1 * J + q 0 2 * K) : False := by
  obtain ⟨⟨o1, -⟩, -, o2⟩ := N.order6 hb hb' hH
  have D := mul_pos N.det_pos (by linarith [mul_pos hW (N.H1_pos hH), mul_nonneg hJ.le (neg_nonneg.2 hH)] : 0 < W * H 1 - J * H 0)
  have a := mul_nonneg (sub_nonneg.2 o1) (sub_nonneg.2 h2)
  have c := mul_nonneg (sub_nonneg.2 o2) (sub_nonneg.2 h1)
  have e : (q 1 2 - q 2 2) * (q 0 0 * W + q 0 1 * J + q 0 2 * K - (q 1 0 * W + q 1 1 * J + q 1 2 * K)) + (q 0 2 - q 1 2) * (q 2 0 * W + q 2 1 * J + q 2 2 * K - (q 1 0 * W + q 1 1 * J + q 1 2 * K)) +
      (q 0 0 * (q 1 1 * q 2 2 - q 1 2 * q 2 1) - q 0 1 * (q 1 0 * q 2 2 - q 1 2 * q 2 0) + q 0 2 * (q 1 0 * q 2 1 - q 1 1 * q 2 0)) * (W * H 1 - J * H 0) = 0 := by
    linear_combination W * (-(q 1 0 * q 2 2 - q 1 2 * q 2 0) * N.h0 + (q 0 0 * q 2 2 - q 0 2 * q 2 0) * N.h1 - (q 0 0 * q 1 2 - q 0 2 * q 1 0) * N.h2) -
      J * ((q 1 1 * q 2 2 - q 1 2 * q 2 1) * N.h0 - (q 0 1 * q 2 2 - q 0 2 * q 2 1) * N.h1 + (q 0 1 * q 1 2 - q 0 2 * q 1 1) * N.h2)
  linarith

/-- The height of `x 3` over `x 2` in the view along the edge to `x 0`. -/
theorem Numbers.above (N : Numbers q b H φ) {W J K : ℝ} (hW : 0 < W) (hJ : 0 < J) (hK : K ≤ J) : K < q 0 0 * W + q 0 1 * J + q 0 2 * K := by
  linarith [mul_pos (N.p 0 0) hW, mul_nonneg (sub_pos.2 (N.l 0 2 (by decide))).le (sub_nonneg.2 hK), mul_pos hJ (sub_pos.2 N.s0)]

/-- If `x 5` is not higher than `x 1`, then `x 3` is lower than `x 5`. -/
theorem Numbers.falls (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) (hb' : 0 < b 2 0) {W J K : ℝ} (hW : 0 < W) (hJ : 0 < J) (h : q 2 0 * W + q 2 1 * J + q 2 2 * K ≤ J) :
    q 0 0 * W + q 0 1 * J + q 0 2 * K < q 2 0 * W + q 2 1 * J + q 2 2 * K := by
  have o := N.order5 hb hb'
  have hM : 0 < W - J * b 1 0 := by linarith [mul_nonneg hJ.le (neg_nonneg.2 hb)]
  have e2 : q 2 0 * W + q 2 1 * J + q 2 2 * K = J + (q 2 0 * (W - J * b 1 0) + q 2 2 * (K - J * b 1 2)) := by linear_combination J * N.g12
  have e0 : q 0 0 * W + q 0 1 * J + q 0 2 * K = J + (q 0 0 * (W - J * b 1 0) + q 0 2 * (K - J * b 1 2)) := by linear_combination J * N.g10
  rw [e2] at h ⊢
  rw [e0]
  generalize W - J * b 1 0 = M at *
  generalize K - J * b 1 2 = L at *
  have h' : q 2 0 * M + q 2 2 * L ≤ 0 := by linarith
  have a := mul_nonneg (sub_nonneg.2 o) (neg_nonneg.2 h')
  have c := mul_pos hM (sub_pos.2 N.m02)
  have : 0 < q 2 2 * (q 2 0 * M + q 2 2 * L - (q 0 0 * M + q 0 2 * L)) := by linarith
  linarith [pos_of_mul_pos_right this (N.p 2 2).le]

/-- If `x 5` is not higher than `x 1` and `x 4`, then the view along the edge to `x 1` can be used. -/
theorem Numbers.other (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) (hb' : 0 < b 2 0) (hH : H 0 ≤ 0) {W J K : ℝ} (hW : 0 < W) (hJ : 0 < J) (h1 : q 2 0 * W + q 2 1 * J + q 2 2 * K ≤ J)
    (h2 : q 2 0 * W + q 2 1 * J + q 2 2 * K ≤ q 1 0 * W + q 1 1 * J + q 1 2 * K) : q 2 0 < q 1 0 ∧ 0 < b 0 1 := by
  obtain ⟨⟨o1, o2⟩, -, -⟩ := N.order6 hb hb' hH
  have hM : 0 < W - J * b 1 0 := by linarith [mul_nonneg hJ.le (neg_nonneg.2 hb)]
  have e2 : q 2 0 * W + q 2 1 * J + q 2 2 * K = J + (q 2 0 * (W - J * b 1 0) + q 2 2 * (K - J * b 1 2)) := by linear_combination J * N.g12
  have e1 : q 1 0 * W + q 1 1 * J + q 1 2 * K < J + (q 1 0 * (W - J * b 1 0) + q 1 2 * (K - J * b 1 2)) := by
    linarith only [mul_lt_mul_of_pos_left N.g11 hJ]
  rw [e2] at h1 h2
  have h3 := h2.trans_lt e1
  generalize W - J * b 1 0 = M at *
  generalize K - J * b 1 2 = L at *
  have h' : q 2 0 * M + q 2 2 * L ≤ 0 := by linarith
  have k : q 2 0 * q 1 2 < q 1 0 * q 2 2 := by
    have a := mul_nonneg (sub_nonneg.2 o1) (neg_nonneg.2 h')
    have c := mul_pos (N.p 2 2) (sub_pos.2 h3)
    have : 0 < M * (q 1 0 * q 2 2 - q 2 0 * q 1 2) := by linarith only [a, c]
    linarith only [pos_of_mul_pos_right this hM.le]
  have k1 : q 2 0 < q 1 0 := by
    have : 0 < q 2 2 * (q 1 0 - q 2 0) := by linarith [mul_nonneg (N.p 2 0).le (sub_nonneg.2 o1)]
    linarith only [pos_of_mul_pos_right this (N.p 2 2).le]
  refine ⟨k1, ?_⟩
  have e : b 0 1 * (q 2 1 * q 1 2 - q 1 1 * q 2 2) = (q 1 2 - q 2 2) * (1 - q 2 0) + q 2 2 * (q 1 0 - q 2 0) := by linear_combination q 1 2 * N.g02 - q 2 2 * N.g01
  have : 0 < b 0 1 * (q 2 1 * q 1 2 - q 1 1 * q 2 2) := by
    rw [e]; linarith only [o1, k]
  exact pos_of_mul_pos_left this (by linarith [mul_nonneg (sub_nonneg.2 o1) (N.p 2 1).le, mul_nonneg (sub_nonneg.2 o2) (N.p 2 2).le])

/-- The heights in the view along the edge to `x 1`. -/
theorem Numbers.other_heights (N : Numbers q b H φ) (hb : b 1 0 ≤ 0) (hb' : 0 < b 2 0) (hH : H 0 ≤ 0) (h21 : b 2 1 ≤ 0) {W J K : ℝ} (hW : 0 < W) (hJ : 0 < J) (hK : K ≤ J) :
    q 0 0 * J + q 0 1 * W + q 0 2 * K < q 1 0 * J + q 1 1 * W + q 1 2 * K ∧ K < q 0 0 * J + q 0 1 * W + q 0 2 * K := by
  obtain ⟨-, o3, o4⟩ := N.order6 hb hb' hH
  have p00 := N.p 0 0
  have R : q 0 0 + q 0 1 + q 0 2 - 1 ≤ q 1 0 + q 1 1 + q 1 2 - 1 := by
    by_contra! k
    have a := mul_pos (sub_pos.2 k) (sub_pos.2 N.s0)
    have c := mul_nonneg (sub_nonneg.2 o3) N.R0.le
    have d := mul_pos (sub_pos.2 (N.l 0 2 (by decide))) N.R0
    linarith [N.two]
  have k : q 0 0 < q 1 0 := by
    have a := mul_nonneg (sub_nonneg.2 R) p00.le
    have : 0 < (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 - q 0 0) := by linarith [N.c10]
    linarith [pos_of_mul_pos_right this N.R0.le]
  have b20 := N.bl 2 0 (by decide)
  constructor
  · have a := mul_pos (sub_pos.2 b20) (sub_pos.2 k)
    have c := mul_nonneg (neg_nonneg.2 h21) (sub_nonneg.2 o3)
    have d : q 0 2 - q 1 2 < q 1 0 - q 0 0 := by linarith [N.g20, N.g21]
    linarith [mul_nonneg (sub_nonneg.2 hK) (sub_nonneg.2 o4), mul_pos hJ (sub_pos.2 d), mul_nonneg hW.le (sub_nonneg.2 o3)]
  · have d : 1 - q 0 2 < q 0 0 := by linarith [N.g20, mul_pos (sub_pos.2 b20) p00, mul_nonneg (neg_nonneg.2 h21) (N.p 0 1).le]
    linarith only [mul_nonneg (sub_nonneg.2 hK) (sub_pos.2 (N.l 0 2 (by decide))).le, mul_pos hJ (sub_pos.2 d), mul_pos hW (N.p 0 1)]

/-! ## The views -/

variable {x : Fin 7 → ℝ³} {t f g : Fin 3 → ℝ³}

/-- The values of the normals, as `Numbers`. -/
theorem Solid.numbers (S : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (hq : ∀ i j, i ≠ j → q i j < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    Numbers q (fun i j => ⟪g i, ![x 0, x 1, x 2] j - x 6⟫) (fun j => ⟪h, ![x 0, x 1, x 2] j - x 6⟫) (fun j => ⟪f j, ![x 0, x 1, x 2] j - x 6⟫) := by
  obtain ⟨⟨p1, p2, p3⟩, ⟨p4, p5, p6⟩, p7, p8, p9⟩ := S.pos
  obtain ⟨⟨R0, -, R2⟩, ⟨-, c02⟩, ⟨c10, -⟩, c20, -⟩ := S.excess
  obtain ⟨-, ⟨d0, -, d2⟩, -, ⟨k1, k2⟩, -, k5, k6⟩ := S.next
  have g01 := (same S.g0 (i := 0) (j := 4) (by decide) (by decide)).trans S.ng0
  have g02 := (same S.g0 (i := 0) (j := 5) (by decide) (by decide)).trans S.ng0
  have g10 := (same S.g1 (i := 1) (j := 3) (by decide) (by decide)).trans S.ng1
  have g12 := (same S.g1 (i := 1) (j := 5) (by decide) (by decide)).trans S.ng1
  have g11 := (less S.g1 (i := 1) (j := 4) (by decide) (by decide)).trans_eq S.ng1
  have g20 := (same S.g2 (i := 2) (j := 3) (by decide) (by decide)).trans S.ng2
  have g21 := (same S.g2 (i := 2) (j := 4) (by decide) (by decide)).trans S.ng2
  have g22 := (less S.g2 (i := 2) (j := 5) (by decide) (by decide)).trans_eq S.ng2
  have h1 := (same hh (i := 3) (j := 4) (by decide) (by decide)).trans n
  have h2 := (same hh (i := 3) (j := 5) (by decide) (by decide)).trans n
  have h0 := n
  have l0 := (less hh (i := 3) (j := 0) (by decide) (by decide)).trans_eq n
  have l1 := (less hh (i := 3) (j := 1) (by decide) (by decide)).trans_eq n
  have l2 := (less hh (i := 3) (j := 2) (by decide) (by decide)).trans_eq n
  have b01 := (less S.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq S.ng0
  have b02 := (less S.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq S.ng0
  have b10 := (less S.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq S.ng1
  have b12 := (less S.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq S.ng1
  have b20 := (less S.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq S.ng2
  have b21 := (less S.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq S.ng2
  rw [S.a0, comb] at g10 g20 h0
  rw [S.a1, comb] at g01 g11 g21 h1
  rw [S.a2, comb] at g02 g12 g22 h2
  rw [S.ng0, mul_one] at g01 g02
  rw [S.ng1, mul_one] at g10 g11 g12
  rw [S.ng2, mul_one] at g20 g21 g22
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> assumption, hq, S.one hN, R0, R2, c02, c10, c20, S.two hN, g01, g02, g10, g12, g11, g20, g21, g22,
    fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption, h0, h1, h2, fun i => by fin_cases i <;> assumption,
    d0, k1, k2, d2, k5, k6⟩

/-- The sides of the outline between `x 1` and `x 3` that are not in `Solid.sides`. -/
theorem Solid.top_sides (S : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (u v : ℝ³) :
    ((0 < ⟪f 2, u⟫ ∨ ⟪f 2, u⟫ = 0 ∧ 0 < ⟪f 2, v⟫) → (⟪g 1, u⟫ < 0 ∨ ⟪g 1, u⟫ = 0 ∧ ⟪g 1, v⟫ < 0) → Side x u v 1 5) ∧
    ((0 < ⟪h, u⟫ ∨ ⟪h, u⟫ = 0 ∧ 0 < ⟪h, v⟫) → (⟪g 1, u⟫ < 0 ∨ ⟪g 1, u⟫ = 0 ∧ ⟪g 1, v⟫ < 0) → Side x u v 5 3) ∧
    ((0 < ⟪g 0, u⟫ ∨ ⟪g 0, u⟫ = 0 ∧ 0 < ⟪g 0, v⟫) → (⟪h, u⟫ < 0 ∨ ⟪h, u⟫ = 0 ∧ ⟪h, v⟫ < 0) → Side x u v 5 4) ∧
    ((0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ = 0 ∧ 0 < ⟪g 2, v⟫) → (⟪h, u⟫ < 0 ∨ ⟪h, u⟫ = 0 ∧ ⟪h, v⟫ < 0) → Side x u v 4 3) := by
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := S.pos
  obtain ⟨⟨R0, R1, R2⟩, ⟨c01, c02⟩, ⟨c10, c12⟩, c20, c21⟩ := S.excess
  have m01 := products_lt R0 R1 p11 p00 c01 c10
  have m02 := products_lt R0 R2 p22 p00 c02 c20
  have m12 := products_lt R1 R2 p22 p11 c12 c21
  have e2 := S.next.1.2.2
  have d2 := S.next.2.1.2.2
  have g12 := (same S.g1 (i := 1) (j := 5) (by decide) (by decide)).trans S.ng1
  have b10 := (less S.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq S.ng1
  rw [S.a2, comb, S.ng1, mul_one] at g12
  have s15 : x 5 - x 1 = q 2 0 • (x 0 - x 6) + (q 2 1 - 1) • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := by
    rw [show x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) by abel, S.a2]; module
  refine ⟨fun a b => ⟨_, _, _, _, S.f2, S.g1, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, hh, S.g1, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, S.g0, hh, by decide, ?_, a, b⟩,
    fun a b => ⟨_, _, _, _, S.g2, hh, by decide, ?_, a, b⟩⟩
  · refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq S.f2 (by decide) (by decide)) (inner_eq S.g1 (by decide) (by decide)) ?_
    rw [s15, (det_comb _ _ _ _ _ _).1, e2, S.ng1, one_mul, mul_one]
    refine mul_pos ?_ (mul_pos p20 hD)
    have : 0 < (⟪g 1, x 2 - x 6⟫ - ⟪f 2, x 2 - x 6⟫) * q 2 2 := by linarith only [d2, g12, mul_pos p20 (sub_pos.2 b10)]
    exact pos_of_mul_pos_left this p22.le
  · refine orient (p := x 1 - x 5) (q := x 6 - x 5) (inner_eq hh (by decide) (by decide)) (inner_eq S.g1 (by decide) (by decide)) (mul_pos ?_ ?_)
    · rw [inner_eq S.g1 (i := 5) (j := 1) (by decide) (by decide), mul_zero, sub_zero]
      exact mul_pos_of_neg_of_neg (inner_lt hh (by decide) (by decide)) (inner_lt S.g1 (by decide) (by decide))
    · have e : det3 (x 1 - x 5) (x 6 - x 5) (x 3 - x 5) = det3 (x 1 - x 6) (-(x 5 - x 6)) (x 3 - x 6) := by simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      have e' : det3 (x 1 - x 6) (-(x 5 - x 6)) (x 3 - x 6) = (q 2 0 * q 0 2 - q 2 2 * q 0 0) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
        rw [S.a0, S.a2]; generalize x 0 - x 6 = a; generalize x 1 - x 6 = b; generalize x 2 - x 6 = c
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e, e']
      exact mul_pos (by linarith only [m02]) hD
  · refine orient (p := x 6 - x 5) (q := x 0 - x 5) (inner_eq S.g0 (by decide) (by decide)) (inner_eq hh (by decide) (by decide)) (mul_pos ?_ ?_)
    · rw [inner_eq S.g0 (i := 5) (j := 0) (by decide) (by decide), zero_mul, sub_zero]
      exact mul_pos_of_neg_of_neg (inner_lt S.g0 (by decide) (by decide)) (inner_lt hh (by decide) (by decide))
    · have e : det3 (x 6 - x 5) (x 0 - x 5) (x 4 - x 5) = det3 (-(x 5 - x 6)) (x 0 - x 6) (x 4 - x 6) := by simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      have e' : det3 (-(x 5 - x 6)) (x 0 - x 6) (x 4 - x 6) = (q 1 2 * q 2 1 - q 1 1 * q 2 2) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
        rw [S.a1, S.a2]; generalize x 0 - x 6 = a; generalize x 1 - x 6 = b; generalize x 2 - x 6 = c
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e, e']
      exact mul_pos (by linarith) hD
  · refine orient (p := x 6 - x 4) (q := x 2 - x 4) (inner_eq S.g2 (by decide) (by decide)) (inner_eq hh (by decide) (by decide)) (mul_pos ?_ ?_)
    · rw [inner_eq S.g2 (i := 4) (j := 2) (by decide) (by decide), zero_mul, sub_zero]
      exact mul_pos_of_neg_of_neg (inner_lt S.g2 (by decide) (by decide)) (inner_lt hh (by decide) (by decide))
    · have e : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 4) = det3 (-(x 4 - x 6)) (x 2 - x 6) (x 3 - x 6) := by simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      have e' : det3 (-(x 4 - x 6)) (x 2 - x 6) (x 3 - x 6) = (q 0 1 * q 1 0 - q 0 0 * q 1 1) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
        rw [S.a0, S.a1]; generalize x 0 - x 6 = a; generalize x 1 - x 6 = b; generalize x 2 - x 6 = c
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [e, e']
      exact mul_pos (by linarith) hD

/-- The signs of the normals for the view along the edge to `x 0`, tilted away from the other two edges. -/
theorem Solid.tilt_signs (S : Solid x q t f g) (hs : 1 < q 0 1 + q 0 2) {τ : ℝ} (hτ : 0 < τ) {v : ℝ³} (hv : v = -(x 1 - x 6) - τ • (x 2 - x 6)) :
    x 0 - x 6 ≠ 0 ∧ ⟪f 0, x 0 - x 6⟫ < 0 ∧ (⟪t 2, x 0 - x 6⟫ = 0 ∧ 0 < ⟪t 2, v⟫) ∧ (⟪t 1, x 0 - x 6⟫ = 0 ∧ 0 < ⟪t 1, v⟫) ∧ ⟪t 0, x 0 - x 6⟫ < 0 := by
  obtain ⟨-, ⟨e3, e4⟩, e5, e6⟩ := S.tip
  obtain ⟨-, ⟨d0, -, -⟩, -⟩ := S.next
  refine ⟨fun h => ?_, ?_, ⟨e5, ?_⟩, ⟨e3, ?_⟩, by rw [S.nt0]; norm_num⟩
  · have := S.nt0; rw [h, inner_zero_right] at this; norm_num at this
  · by_contra! k
    linarith only [hs, d0, mul_nonneg S.pos.1.1.le k]
  · rw [hv, inner_sub_right, inner_neg_right, real_inner_smul_right, e6, S.nt2]; linarith
  · rw [hv, inner_sub_right, inner_neg_right, real_inner_smul_right, e4, S.nt1]; linarith

/-- The heights of `x 3`, `x 4`, `x 5` along a direction. -/
theorem Solid.heights_eq (S : Solid x q t f g) (u : ℝ³) : ⟪x 3 - x 6, u⟫ = q 0 0 * ⟪x 0 - x 6, u⟫ + q 0 1 * ⟪x 1 - x 6, u⟫ + q 0 2 * ⟪x 2 - x 6, u⟫ ∧
    ⟪x 4 - x 6, u⟫ = q 1 0 * ⟪x 0 - x 6, u⟫ + q 1 1 * ⟪x 1 - x 6, u⟫ + q 1 2 * ⟪x 2 - x 6, u⟫ ∧ ⟪x 5 - x 6, u⟫ = q 2 0 * ⟪x 0 - x 6, u⟫ + q 2 1 * ⟪x 1 - x 6, u⟫ + q 2 2 * ⟪x 2 - x 6, u⟫ :=
  ⟨by rw [S.a0, comb'], by rw [S.a1, comb'], by rw [S.a2, comb']⟩

/-- **The outline with five corners** `x 6`, `x 1`, `x 5`, `x 3`, `x 2`, next to the edge from the tip to `x 0`. -/
theorem Solid.five (S : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hs : 1 < q 0 1 + q 0 2) {τ : ℝ} (hτ : 0 < τ) {v : ℝ³}
    (hv : v = -(x 1 - x 6) - τ • (x 2 - x 6)) (h1 : ⟪g 1, x 0 - x 6⟫ < 0 ∨ ⟪g 1, x 0 - x 6⟫ = 0 ∧ ⟪g 1, v⟫ < 0) (h2 : 0 < ⟪g 2, x 0 - x 6⟫) (h3 : 0 < ⟪h, x 0 - x 6⟫ ∨ ⟪h, x 0 - x 6⟫ = 0 ∧ 0 < ⟪h, v⟫)
    (k0 : 0 < ⟪x 1 - x 6, x 0 - x 6⟫ ∨ 0 < ⟪x 2 - x 6, x 0 - x 6⟫)
    (k : ⟪x 2 - x 6, x 0 - x 6⟫ < ⟪x 3 - x 6, x 0 - x 6⟫ ∧ (⟪x 5 - x 6, x 0 - x 6⟫ ≤ ⟪x 1 - x 6, x 0 - x 6⟫ → ⟪x 3 - x 6, x 0 - x 6⟫ < ⟪x 5 - x 6, x 0 - x 6⟫) ∨
      ⟪x 1 - x 6, x 0 - x 6⟫ < ⟪x 5 - x 6, x 0 - x 6⟫ ∧ ⟪x 5 - x 6, x 0 - x 6⟫ < ⟪x 3 - x 6, x 0 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨hu, a1, a2, a3, a4⟩ := S.tilt_signs hs hτ hv
  obtain ⟨-, -, m3, -, -, -, m7, m8⟩ := S.sides hD (x 0 - x 6) v
  obtain ⟨n1, n2, -, -⟩ := S.top_sides hD hh (x 0 - x 6) v
  refine rim5_pairs (v := v) S.injective hu 6 1 5 3 2 (by decide) (m7 (.inr a2) (.inl a4)) (n1 (.inl (by rw [S.nf2]; norm_num)) h1) (n2 h3 h1) (m3 (.inl h2) (.inl a1)) (m8 (.inr a3) (.inl a4)) ?_ ?_ ?_ ?_ ?_
  · rw [sub_self, inner_zero_left]; intro c1 c2 _ _; rcases k0 with k0 | k0 <;> linarith
  · rw [sub_self, inner_zero_left]; intro c1 c2 _ _; rcases k0 with k0 | k0 <;> linarith
  · intro _ c2 c3 c4
    rcases k with ⟨-, k⟩ | ⟨k, -⟩
    · linarith only [c3, k c2]
    · linarith
  · intro _ c2 c3 c4
    rcases k with ⟨k, -⟩ | ⟨k, -⟩ <;> linarith
  · intro _ c2 c3 c4
    rcases k with ⟨k, -⟩ | ⟨-, k⟩ <;> linarith

/-- **The outline with six corners** `x 6`, `x 1`, `x 5`, `x 4`, `x 3`, `x 2`, next to the edge from the tip to `x 0`. -/
theorem Solid.six_corners (S : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hs : 1 < q 0 1 + q 0 2) {τ : ℝ} (hτ : 0 < τ) {v : ℝ³}
    (hv : v = -(x 1 - x 6) - τ • (x 2 - x 6)) (h1 : ⟪g 1, x 0 - x 6⟫ < 0 ∨ ⟪g 1, x 0 - x 6⟫ = 0 ∧ ⟪g 1, v⟫ < 0) (h2 : 0 < ⟪g 2, x 0 - x 6⟫) (h3 : ⟪h, x 0 - x 6⟫ < 0 ∨ ⟪h, x 0 - x 6⟫ = 0 ∧ ⟪h, v⟫ < 0)
    (k0 : 0 < ⟪x 1 - x 6, x 0 - x 6⟫) (k1 : ⟪x 2 - x 6, x 0 - x 6⟫ < ⟪x 3 - x 6, x 0 - x 6⟫)
    (k2 : ⟪x 5 - x 6, x 0 - x 6⟫ ≤ ⟪x 1 - x 6, x 0 - x 6⟫ → ⟪x 5 - x 6, x 0 - x 6⟫ ≤ ⟪x 4 - x 6, x 0 - x 6⟫ → False)
    (k3 : ⟪x 4 - x 6, x 0 - x 6⟫ ≤ ⟪x 5 - x 6, x 0 - x 6⟫ → ⟪x 4 - x 6, x 0 - x 6⟫ ≤ ⟪x 3 - x 6, x 0 - x 6⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨hu, a1, a2, a3, a4⟩ := S.tilt_signs hs hτ hv
  obtain ⟨-, -, m3, -, -, -, m7, m8⟩ := S.sides hD (x 0 - x 6) v
  obtain ⟨n1, -, n3, n4⟩ := S.top_sides hD hh (x 0 - x 6) v
  refine rim6_pairs (v := v) S.injective hu 6 1 5 4 3 2 (by decide) (m7 (.inr a2) (.inl a4)) (n1 (.inl (by rw [S.nf2]; norm_num)) h1) (n3 (.inl (by rw [S.ng0]; norm_num)) h3) (n4 (.inl h2) h3)
    (m3 (.inl h2) (.inl a1)) (m8 (.inr a3) (.inl a4)) (by rwa [sub_self, inner_zero_left]) k1 k2 (fun c1 c2 => ?_) k3
  rcases le_total ⟪x 5 - x 6, x 0 - x 6⟫ ⟪x 4 - x 6, x 0 - x 6⟫ with c | c
  · exact k2 c1 c
  · exact k3 c c2

/-- A tilt for which the sixth face at the outline is not edge-on. -/
theorem exists_generic_tilt {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : ∃ τ : ℝ, 0 < τ ∧ -a - τ * b ≠ 0 := by
  by_cases k : -a - b = 0
  · refine ⟨2, by norm_num, fun h' => ?_⟩
    have hb : b = 0 := by linarith
    have ha : a = 0 := by linarith
    rcases h with h | h
    exacts [h ha, h hb]
  · exact ⟨1, one_pos, by rwa [one_mul]⟩

/-- The largest product at the tip is not positive, for one order of the vertices and one orientation. -/
theorem Solid.no_acute_aux (S : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hq : ∀ i j, i ≠ j → q i j < 1)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hb : 0 < ⟪g 2, x 0 - x 6⟫) (h1 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 1 - x 6⟫) (h2 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 1 - x 6⟫) :
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 := by
  by_contra! hJ
  wlog n : ⟪h, x 3 - x 6⟫ = 1 generalizing h
  · obtain ⟨m, a, c⟩ := normal_top ⟨h, hh⟩ 3 (by decide) (by decide)
    exact this a c
  have N := S.numbers hh n hq hN
  have s0 := N.s0
  by_cases b10 : 0 < ⟪g 1, x 0 - x 6⟫
  · linarith only [hJ, (S.tip_view s0 b10 hb hN).1]
  rw [not_lt] at b10
  obtain ⟨y3, y4, y5⟩ := S.heights_eq (x 0 - x 6)
  have W : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 (S.tilt_signs s0 one_pos rfl).1
  have c1 := real_inner_comm (x 0 - x 6) (x 1 - x 6)
  have c2 := real_inner_comm (x 0 - x 6) (x 2 - x 6)
  have c3 := real_inner_comm (x 1 - x 6) (x 2 - x 6)
  have b12 : 0 < ⟪g 1, x 2 - x 6⟫ := N.b12_pos b10
  have above := N.above W hJ h1
  have falls := N.falls (K := ⟪x 0 - x 6, x 2 - x 6⟫) b10 hb W hJ
  rw [← c1, ← c2] at above falls
  rw [← y3] at above falls
  rw [← y5] at falls
  have gv : ∀ τ : ℝ, 0 < τ → (⟪g 1, x 0 - x 6⟫ < 0 ∨ ⟪g 1, x 0 - x 6⟫ = 0 ∧ ⟪g 1, -(x 1 - x 6) - τ • (x 2 - x 6)⟫ < 0) := fun τ hτ => by
    rcases b10.lt_or_eq with k | k
    · exact .inl k
    · refine .inr ⟨k, ?_⟩
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right, S.ng1]
      linarith only [mul_pos hτ b12]
  have hJ' : 0 < ⟪x 1 - x 6, x 0 - x 6⟫ := by rwa [c1]
  have five := fun (τ : ℝ) (hτ : 0 < τ) k => hN (S.five hD hh s0 hτ rfl (gv τ hτ) hb k (.inl hJ') (.inl ⟨above, falls⟩))
  by_cases H0 : 0 < ⟪h, x 0 - x 6⟫
  · exact five 1 one_pos (.inl H0)
  rw [not_lt] at H0
  have H1 : 0 < ⟪h, x 1 - x 6⟫ := N.H1_pos H0
  obtain ⟨τ, hτ, hne⟩ := exists_generic_tilt (a := ⟪h, x 1 - x 6⟫) (b := ⟪h, x 2 - x 6⟫) (.inl H1.ne')
  have hv : ⟪h, -(x 1 - x 6) - τ • (x 2 - x 6)⟫ = -⟪h, x 1 - x 6⟫ - τ * ⟪h, x 2 - x 6⟫ := by rw [inner_sub_right, inner_neg_right, real_inner_smul_right]
  have h3 : ⟪h, x 0 - x 6⟫ < 0 ∨ ⟪h, x 0 - x 6⟫ = 0 ∧ ⟪h, -(x 1 - x 6) - τ • (x 2 - x 6)⟫ < 0 := by
    rcases H0.lt_or_eq with k | k
    · exact .inl k
    · rcases lt_or_gt_of_ne hne with k' | k'
      · exact .inr ⟨k, by rwa [hv]⟩
      · exact (five τ hτ (.inr ⟨k, by rwa [hv]⟩)).elim
  refine hN (S.six_corners hD hh s0 hτ rfl (gv τ hτ) hb h3 hJ' above (fun k1 k2 => ?_) fun k1 k2 => ?_)
  · rw [y5, c1, c2] at k1 k2
    rw [y4, c1, c2] at k2
    obtain ⟨-, b01⟩ := N.other b10 hb H0 W hJ k1 k2
    change 0 < ⟪g 0, x 1 - x 6⟫ at b01
    by_cases b21 : 0 < ⟪g 2, x 1 - x 6⟫
    · have := (S.cycle.tip_view (S.cycle.one (not_cycle hN)) b21 b01 (not_cycle hN)).2
      change ⟪x 1 - x 6, x 0 - x 6⟫ ≤ 0 at this
      linarith only [hJ, c1, this]
    rw [not_lt] at b21
    obtain ⟨-, z3, z4⟩ := S.cycle.heights_eq (x 1 - x 6)
    have W1 : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_pos.2 (S.cycle.tilt_signs (S.cycle.one (not_cycle hN)) one_pos rfl).1
    obtain ⟨k3, k4⟩ := N.other_heights b10 hb H0 b21 W1 hJ h2
    obtain ⟨w3, w4, -⟩ := S.heights_eq (x 1 - x 6)
    rw [← c3, ← w3] at k3 k4
    rw [← w4] at k3
    refine not_cycle hN (S.cycle.five (h := h) (τ := 1) ?_ (relabel hh _ (by decide)) (S.cycle.one (not_cycle hN)) one_pos rfl ?_ b01 (.inl H1) (.inr hJ) (.inr ⟨k4, k3⟩))
    · have : det3 (x 1 - x 6) (x 2 - x 6) (x 0 - x 6) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by simp only [det3]; ring
      exact lt_of_lt_of_eq hD this.symm
    · change ⟪g 2, x 1 - x 6⟫ < 0 ∨ ⟪g 2, x 1 - x 6⟫ = 0 ∧ ⟪g 2, -(x 2 - x 6) - (1 : ℝ) • (x 0 - x 6)⟫ < 0
      rcases b21.lt_or_eq with k | k
      · exact .inl k
      · refine .inr ⟨k, ?_⟩
        rw [inner_sub_right, inner_neg_right, real_inner_smul_right, S.ng2]; linarith only [hb]
  · rw [y4, y5, c1, c2] at k1
    rw [y4, y3, c1, c2] at k2
    exact N.no_valley b10 hb H0 W hJ k1 k2

/-- The same for both orientations. -/
theorem Solid.no_acute_of_pos (S : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hq : ∀ i j, i ≠ j → q i j < 1)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hb : 0 < ⟪g 2, x 0 - x 6⟫) (h1 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 1 - x 6⟫) (h2 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 1 - x 6⟫) :
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 := by
  rcases lt_or_gt_of_ne S.det_ne with hD | hD
  · have := S.neg.no_acute_aux (by simp only [neg_sub', det_neg]; linarith) (neg_normal hh) hq (fun k => hN (of_neg k)) (by simpa only [neg_sub', inner_neg_neg] using hb)
      (by simpa only [neg_sub', inner_neg_neg] using h1) (by simpa only [neg_sub', inner_neg_neg] using h2)
    simpa only [neg_sub', inner_neg_neg] using this
  · exact S.no_acute_aux hD hh hq hN hb h1 h2

/-- The largest product is not positive. -/
theorem Solid.no_acute_of_max (S : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hq : ∀ i j, i ≠ j → q i j < 1)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (h1 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 1 - x 6⟫) (h2 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ ⟪x 0 - x 6, x 1 - x 6⟫) :
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 := by
  by_cases hb : 0 < ⟪g 2, x 0 - x 6⟫
  · exact S.no_acute_of_pos hh hq hN hb h1 h2
  · rw [not_lt] at hb
    have g20 := (same S.g2 (i := 2) (j := 3) (by decide) (by decide)).trans S.ng2
    rw [S.a0, comb, S.ng2, mul_one] at g20
    have hb' : 0 < ⟪g 2, x 1 - x 6⟫ := by
      have : 0 < ⟪g 2, x 1 - x 6⟫ * q 0 1 := by linarith [mul_nonneg S.pos.1.1.le (neg_nonneg.2 hb), hq 0 2 (by decide)]
      exact pos_of_mul_pos_left this S.pos.1.2.1.le
    have c := real_inner_comm (x 0 - x 6) (x 1 - x 6)
    have := S.swap.no_acute_of_pos (h := h) (relabel hh _ (by decide)) (fun i j hij => hq _ _ (by revert hij; revert i j; decide)) (not_swap hN) hb' (h2.trans_eq c.symm) (h1.trans_eq c.symm)
    exact c.symm.trans_le this

/-- **No angle at the tip is acute.** -/
theorem Solid.no_acute (S : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hq : ∀ i j, i ≠ j → q i j < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 := by
  have c1 := real_inner_comm (x 0 - x 6) (x 1 - x 6)
  have c2 := real_inner_comm (x 0 - x 6) (x 2 - x 6)
  have c3 := real_inner_comm (x 1 - x 6) (x 2 - x 6)
  have perm : ∀ i j : Fin 3, i ≠ j → (![1, 2, 0] : Fin 3 → Fin 3) i ≠ (![1, 2, 0] : Fin 3 → Fin 3) j := by decide
  have A := S.no_acute_of_max hh hq hN
  have B : ⟪x 1 - x 6, x 0 - x 6⟫ ≤ ⟪x 1 - x 6, x 2 - x 6⟫ → ⟪x 2 - x 6, x 0 - x 6⟫ ≤ ⟪x 1 - x 6, x 2 - x 6⟫ → ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 :=
    S.cycle.no_acute_of_max (h := h) (relabel hh _ (by decide)) (fun i j hij => hq _ _ (perm i j hij)) (not_cycle hN)
  have C : ⟪x 2 - x 6, x 1 - x 6⟫ ≤ ⟪x 2 - x 6, x 0 - x 6⟫ → ⟪x 0 - x 6, x 1 - x 6⟫ ≤ ⟪x 2 - x 6, x 0 - x 6⟫ → ⟪x 2 - x 6, x 0 - x 6⟫ ≤ 0 :=
    S.cycle.cycle.no_acute_of_max (h := h) (relabel (s := {3, 4, 5}) (relabel (s' := {3, 4, 5}) hh ![1, 2, 0, 4, 5, 3, 6] (by decide)) ![1, 2, 0, 4, 5, 3, 6] (by decide)) (fun i j hij => hq _ _ (perm (![1, 2, 0] i) (![1, 2, 0] j) (perm i j hij))) (not_cycle (not_cycle hN))
  rcases le_total ⟪x 0 - x 6, x 2 - x 6⟫ ⟪x 0 - x 6, x 1 - x 6⟫ with a | a <;> rcases le_total ⟪x 1 - x 6, x 2 - x 6⟫ ⟪x 0 - x 6, x 1 - x 6⟫ with b | b <;>
    rcases le_total ⟪x 1 - x 6, x 2 - x 6⟫ ⟪x 0 - x 6, x 2 - x 6⟫ with c | c
  · have := A a b; exact ⟨this, by linarith, by linarith⟩
  · have := A a b; exact ⟨this, by linarith, by linarith⟩
  · have := B (by linarith) (by linarith); exact ⟨by linarith, by linarith, this⟩
  · have := B (by linarith) (by linarith); exact ⟨by linarith, by linarith, this⟩
  · have := C (by linarith) (by linarith); exact ⟨by linarith, by linarith, by linarith⟩
  · have := A (by linarith) b; exact ⟨this, by linarith, by linarith⟩
  · have := C (by linarith) (by linarith); exact ⟨by linarith, by linarith, by linarith⟩
  · have := B (by linarith) (by linarith); exact ⟨by linarith, by linarith, this⟩

/-- If the products of the normals are positive, then the coordinates off the diagonal are less than `1`. -/
theorem Solid.coordinates_lt_one (S : Solid x q t f g) (P : Pos x g) (i j : Fin 3) (hij : i ≠ j) : q i j < 1 := by
  obtain ⟨k, h1, h2⟩ : ∃ k, j ≠ k ∧ i ≠ k := by revert hij; revert i j; decide
  exact six_of (N := fun _ => True) (fun _ => trivial) (fun _ => trivial) (C := fun _ q => q 0 1 < 1) (fun S P _ => S.lt_one' P) S P trivial i j k hij h1 h2

/-! ## Two examples -/

theorem normal_of_values {y : Fin 7 → ℝ³} {s : Finset (Fin 7)} {m : ℝ³} (h : ℝ) (hs : ∀ j, (j ∈ s → ⟪m, y j⟫ = h) ∧ (j ∉ s → ⟪m, y j⟫ < h)) : IsOuterNormal y s m :=
  fun i hi j => ⟨fun hj => ((hs j).1 hj).trans ((hs i).1 hi).symm, fun hj => ((hs j).2 hj).trans_eq ((hs i).1 hi).symm⟩

/-- A solid with an acute angle at the tip, in which the normal of the face `x 1`, `x 3`, `x 5` has a negative product with the edge to `x 2`. -/
noncomputable def acuteTip : Fin 7 → ℝ³ := ![!₂[10000, 0, 0], !₂[1000, 10000, 0], !₂[0, 0, 10000], !₂[7457, 9170, 7250], !₂[9425, 650, 9520], !₂[8256, 7960, 3310], !₂[0, 0, 0]]

/-- The coordinates of `acuteTip`. -/
noncomputable def acuteTipCoordinates : Fin 3 → Fin 3 → ℝ := ![![327/500, 917/1000, 29/40], ![117/125, 13/200, 119/125], ![373/500, 199/250, 331/1000]]

theorem acuteTip_coordinates : Coordinates acuteTip acuteTipCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [acuteTip, acuteTipCoordinates] <;> norm_num

theorem acuteTip_lt_one : ∀ i j, i ≠ j → acuteTipCoordinates i j < 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [acuteTipCoordinates]; norm_num)

/-- The ten faces of `acuteTip`. -/
theorem acuteTip_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal acuteTip s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-10, 1, 0], normal_of_values 0 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[0, -1, 0], normal_of_values 0 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, 0, -1], normal_of_values 0 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[-1070, 1197, 1090], normal_of_values 10900000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[130, -1789, 130], normal_of_values 1300000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[3310, 2979, -5420], normal_of_values 33100000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[7362770, 1469963, 344340], normal_of_values 73627700000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1204270, 3123333, -714980], normal_of_values 32437600000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[261410, 2233939, 8158020], normal_of_values 81580200000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[726310, 191353, 88524], normal_of_values 7812599680 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩

/-- One of the products of the normals is negative. -/
theorem acuteTip_negative : ∃ m, IsOuterNormal acuteTip {1, 3, 5} m ∧ ⟪m, acuteTip 2 - acuteTip 6⟫ < 0 :=
  ⟨!₂[1204270, 3123333, -714980], normal_of_values 32437600000 (by intro j; fin_cases j <;> simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num), by simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three]⟩

theorem acuteTip_acute : 0 < ⟪acuteTip 0 - acuteTip 6, acuteTip 1 - acuteTip 6⟫ := by
  simp [acuteTip, PiLp.inner_apply, Fin.sum_univ_three]

/-- A solid with an acute angle at the tip. In the views next to the edge to `x 0` the outline has six corners, and both `x 1` and `x 4` are peaks. So the view next to the edge to `x 1` is needed (`valleyTip_heights`). -/
noncomputable def valleyTip : Fin 7 → ℝ³ := ![!₂[10000, 0, 0], !₂[1000, 10000, 0], !₂[-10000, -1000, 20000], !₂[-8971, 2524, 19320], !₂[854, 3515, 18500], !₂[725, 9196, 9080], !₂[0, 0, 0]]

/-- The coordinates of `valleyTip`. -/
noncomputable def valleyTipCoordinates : Fin 3 → Fin 3 → ℝ := ![![17/500, 349/1000, 483/500], ![483/500, 111/250, 37/40], ![43/100, 193/200, 227/500]]

theorem valleyTip_coordinates : Coordinates valleyTip valleyTipCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [valleyTip, valleyTipCoordinates] <;> norm_num

theorem valleyTip_lt_one : ∀ i j, i ≠ j → valleyTipCoordinates i j < 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [valleyTipCoordinates]; norm_num)

/-- The ten faces of `valleyTip`. -/
theorem valleyTip_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal valleyTip s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-200, 20, -99], normal_of_values 0 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[0, -20, -1], normal_of_values 0 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[0, 0, -1], normal_of_values 0 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[-12600, 2620, -5489], normal_of_values 13600000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[14800, -31180, 13241], normal_of_values 148000000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[45400, 40860, 4993], normal_of_values 454000000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[138209800, 88541820, 51504991], normal_of_values 1382098000000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[-3271800, 5326480, 372549], normal_of_values 49993000000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[246200, 648580, 3733729], normal_of_values 71564000000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[-292300, 5791080, 3496479], normal_of_values 84790883500 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩

/-- One of the products of the normals is negative. -/
theorem valleyTip_negative : ∃ m, IsOuterNormal valleyTip {1, 3, 5} m ∧ ⟪m, valleyTip 0 - valleyTip 6⟫ < 0 :=
  ⟨!₂[-3271800, 5326480, 372549], normal_of_values 49993000000 (by intro j; fin_cases j <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num), by simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three]⟩

theorem valleyTip_acute : 0 < ⟪valleyTip 0 - valleyTip 6, valleyTip 1 - valleyTip 6⟫ := by
  simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three]

/-- Two peaks, `x 1` and `x 4`, with the lower corner `x 5` between them. -/
theorem valleyTip_heights : ⟪valleyTip 5 - valleyTip 6, valleyTip 0⟫ < ⟪valleyTip 1 - valleyTip 6, valleyTip 0⟫ ∧ ⟪valleyTip 5 - valleyTip 6, valleyTip 0⟫ < ⟪valleyTip 4 - valleyTip 6, valleyTip 0⟫ ∧
    ⟪valleyTip 3 - valleyTip 6, valleyTip 0⟫ < ⟪valleyTip 4 - valleyTip 6, valleyTip 0⟫ ∧ 0 < ⟪valleyTip 1 - valleyTip 6, valleyTip 0⟫ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [valleyTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.TipPiercing
