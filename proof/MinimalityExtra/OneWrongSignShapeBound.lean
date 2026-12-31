module

public import MinimalityExtra.OneWrongSignTwoViews
public import MinimalityExtra.RowsOfAQuadrilateralView

/-!
# One wrong sign for the type of the Septopert: shape inequalities for the view at the wrong sign

The solid and the letters are as in `OneWrongSignTwoViews`; the row next to the tip is the one of `RowsOfAQuadrilateralView`. The numbers of the view `U = u I - v J + K` are `I · U` and `-J · U`, the numbers
`a, b, d` are `-I · J`, `-I · K`, `-J · K`, and `n = J · J + d`, `R = K · K - u b + v d + u a + v J · J + d`.

- `view_floor`, `second_row`, `second_lt`, `second_first_bound`, `second_other_bound`, `first_bound`, `first_bound_row`: algebra, bounds on the two numbers of the view
  by the one linear form `R`. `second_lt` is the bound `-J · U < (1 - β) R`.
- `shape_facts`, `product_le`: facts of the shape.
- `numbers`, `rows`: the facts of the shape and the rows at the tip of a solid that is not locally Rupert.
- the statements.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignShapeBound

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews

/-! ## The bounds -/

/-- **The floor of the linear form**, from one view through two piercing points and `a ≤ Q n`. Here `s (1 - α - β) = β - α Q`. -/
theorem view_floor {α β u Q s a b d JJ KK : ℝ} (α0 : 0 ≤ α) (αβ : α + β < 1) (k : 0 ≤ α - u * (1 - α - β)) (hs : s * (1 - α - β) = β - α * Q)
    (b0 : 0 ≤ b) (ha : a ≤ Q * (JJ + d)) (view : 0 ≤ α * (a - b) - β * (JJ + d) + (1 - α - β) * (KK + d)) :
    s * (JJ + d) ≤ KK + d ∧ (s + u * Q) * (JJ + d) ≤ KK + d + u * (a - b) := by
  have C0 : 0 < 1 - α - β := by linarith only [αβ]
  have e : a - b ≤ Q * (JJ + d) := by linarith only [ha, b0]
  constructor
  · refine le_of_mul_le_mul_left ?_ C0
    have h := mul_le_mul_of_nonneg_left e α0
    linear_combination view + h + (JJ + d) * hs
  · refine le_of_mul_le_mul_left ?_ C0
    have h := mul_le_mul_of_nonneg_left e k
    linear_combination view + h + (JJ + d) * hs

/-- **The second number of the view** by the row of an altitude, `R1 (i k j)`. Here `δ (1 - v + u) = p` and `x = 1 - v + u - p`. -/
theorem second_row {u v x p δ a b d JJ KK : ℝ} (A0 : 0 < 1 - v + u) (hx : x = 1 - v + u - p) (hδ : δ * (1 - v + u) = p)
    (row : x * (u * a + (1 - v) * d) ≤ p * ((1 - v) * KK - u * b)) :
    u * a + v * JJ + d ≤ v * (JJ + d) + δ * ((1 - v) * (KK + d) + u * (a - b)) := by
  refine le_of_mul_le_mul_left ?_ A0
  subst hx
  linear_combination row - ((1 - v) * (KK + d) + u * (a - b)) * hδ

/-- **The second number of the view is smaller than `(1 - β) R`.** Here `n`, `r` stand for `J · J + d` and `K · K + d`, and `e` for `a - b`. -/
theorem second_lt {α β δ v Z j n r w : ℝ} (β0 : 0 < β) (αβ : α + β < 1) (δ0 : 0 ≤ δ) (δα : δ ≤ α) (v0 : 0 ≤ v) (v1 : v < 1) (n0 : 0 < n)
    (hZ : Z * (1 - β) = β) (h1 : Z * n ≤ r) (h2 : Z * n ≤ r + w) (hj : j ≤ v * n + δ * ((1 - v) * r + w)) :
    j < (1 - β) * (v * n + r + w) := by
  have b1 : 0 < 1 - β - δ := by linarith only [αβ, δα]
  have Z0 : 0 < Z := pos_of_mul_pos_left (hZ ▸ β0) (by linarith only [b1, δ0])
  have k1 := mul_le_mul_of_nonneg_left h2 b1.le
  have k2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg v0 δ0)
  have k3 : 0 < (1 - v) * Z * (1 - β - δ) * n := mul_pos (mul_pos (mul_pos (sub_pos.2 v1) Z0) b1) n0
  have e : (1 - β - δ) * (Z * n) + v * δ * (Z * n) - v * β * n = (1 - v) * Z * (1 - β - δ) * n := by linear_combination v * n * hZ
  linear_combination k1 + k2 + k3 + hj - e

/-- **The first bound for the second number of the view.** -/
theorem second_first_bound {δ v s t j n r w : ℝ} (δ0 : 0 ≤ δ) (v0 : 0 ≤ v) (vt : 0 < v + t) (n0 : 0 ≤ n) (h1 : s * n ≤ r) (h2 : t * n ≤ r + w)
    (hj : j ≤ v * n + δ * ((1 - v) * r + w)) : j ≤ (δ + v * max 0 (1 - δ - δ * s) / (v + t)) * (v * n + r + w) := by
  have M0 : 0 ≤ max 0 (1 - δ - δ * s) := le_max_left _ _
  have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (1 - δ - δ * s)) (mul_nonneg v0 n0)
  have k2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg v0 δ0)
  have k3 : j - δ * (v * n + r + w) ≤ v * n * max 0 (1 - δ - δ * s) := by linear_combination hj + k1 + k2
  have k4 : v * n * max 0 (1 - δ - δ * s) ≤ v * max 0 (1 - δ - δ * s) / (v + t) * (v * n + r + w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ vt]
    have := mul_le_mul_of_nonneg_left (show (v + t) * n ≤ v * n + r + w by linear_combination h2) (mul_nonneg v0 M0)
    linear_combination this
  linear_combination k3 + k4

/-- **The second bound for the second number of the view**, from the two other altitudes, `R1 (i j k)` and `R1 (k j i)`. -/
theorem second_other_bound {α u v Q t a d JJ R : ℝ} (u0 : 0 ≤ u) (Q0 : 0 ≤ Q) (uQ : u * Q ≤ 1 - v) (hα : α * (1 - v + u) = u)
    (A0 : 0 < 1 - v + u) (vt : 0 < v + t) (floor : (v + t) * (JJ + d) ≤ R) (ha : a ≤ Q * JJ) (hd : d ≤ (u - v) * JJ) :
    u * a + v * JJ + d ≤ α * (1 + Q) / (v + t) * R := by
  have α0 : 0 ≤ α := nonneg_of_mul_nonneg_left (by rw [hα]; exact u0) A0
  have k1 : u * a + v * JJ + d ≤ α * (1 + Q) * (JJ + d) := by
    refine le_of_mul_le_mul_left ?_ A0
    have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg A0.le u0)
    have h2 := mul_le_mul_of_nonneg_left hd (sub_nonneg.2 uQ)
    linear_combination h1 + h2 - (1 + Q) * (JJ + d) * hα
  rw [div_mul_eq_mul_div, le_div_iff₀ vt]
  have h1 := mul_le_mul_of_nonneg_right k1 vt.le
  have h2 := mul_le_mul_of_nonneg_left floor (mul_nonneg α0 (add_nonneg zero_le_one Q0))
  linear_combination h1 + h2

/-- **The first number of the view** is at most a multiple of the linear form. -/
theorem first_bound {α β u v Q Z a b d II JJ KK R : ℝ} (hα : α * (1 - v + u) = u) (u0 : 0 ≤ u) (β0 : 0 ≤ β) (C0 : 0 ≤ (1 - v + u) * (1 - α - β))
    (C1 : (1 - v + u) * (1 - α - β) ≤ 1) (vZ : 0 < v + Z) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (a0 : 0 ≤ a) (ha : a ≤ Q * (JJ + d)) (v1 : v ≤ 1 + u) (n0 : 0 ≤ JJ + d)
    (hR : R = KK - u * b + v * d + u * a + v * JJ + d) (floor : (v + Z) * (JJ + d) ≤ R)
    (view : 0 ≤ -α * (b + II) + β * (a - d) + (1 - α - β) * (KK + b)) :
    u * II + v * a - b ≤ ((1 - v + u) * (1 - α - β)
      + max 0 (max 0 (1 - (1 + u) * ((1 - v + u) * (1 - α - β))) * Q - (1 - v + u) * (1 - α - β) * v) / (v + Z)) * R := by
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - v + u) * (1 - α - β) := ⟨_, rfl⟩
  rw [← hC] at C0 C1 ⊢
  have eC : C = 1 - v - (1 - v + u) * β := by rw [hC]; linear_combination -hα
  have step : u * II + v * a - b ≤ C * (KK - u * b + u * a + d) + (1 - (1 + u) * C) * a + (1 + u) * (C - 1) * b - (C + (1 - v + u) * β) * d := by
    have h := mul_nonneg (show 0 ≤ 1 - v + u by linarith only [v1]) view
    have e : C * (KK - u * b + u * a + d) + (1 - (1 + u) * C) * a + (1 + u) * (C - 1) * b - (C + (1 - v + u) * β) * d - (u * II + v * a - b)
        = (1 - v + u) * (-α * (b + II) + β * (a - d) + (1 - α - β) * (KK + b)) := by
      linear_combination -a * eC + (b + II) * hα + (KK + b) * hC
    linarith only [h, e]
  obtain ⟨M, hM⟩ : ∃ M, M = max 0 (1 - (1 + u) * C) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max 0 (M * Q - C * v) := ⟨_, rfl⟩
  rw [← hM, ← hN]
  have N0 : 0 ≤ N := hN ▸ le_max_left _ _
  have h1 : (1 - (1 + u) * C) * a ≤ M * (Q * (JJ + d)) :=
    (mul_le_mul_of_nonneg_right (hM ▸ le_max_right _ _) a0).trans (mul_le_mul_of_nonneg_left ha (hM ▸ le_max_left _ _))
  have h2 : (1 + u) * (C - 1) * b ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith only [u0]) (by linarith only [C1])) b0
  have h3 : 0 ≤ (C + (1 - v + u) * β) * d :=
    mul_nonneg (add_nonneg C0 (mul_nonneg (by linarith only [v1]) β0)) d0
  have h4 : (JJ + d) * (M * Q - C * v) ≤ N / (v + Z) * R := by
    have k1 := mul_le_mul_of_nonneg_left (show M * Q - C * v ≤ N from hN ▸ le_max_right _ _) n0
    have k2 := mul_le_mul_of_nonneg_left floor N0
    rw [div_mul_eq_mul_div, le_div_iff₀ vZ]
    have k3 := mul_le_mul_of_nonneg_right k1 vZ.le
    linear_combination k3 + k2
  have e : C * (KK - u * b + u * a + d) = C * R - C * v * (JJ + d) := by rw [hR]; ring
  linear_combination step + h1 + h2 + h3 + h4 + e

/-- The bound for the first number of the view is smaller than one. -/
theorem first_bound_lt_one {C u v Q Z : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (C0 : 0 ≤ C) (C1 : C < 1) (Q0 : 0 ≤ Q) (QZ : Q < Z) :
    C + max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) / (v + Z) < 1 := by
  have vZ : 0 < v + Z := by linarith only [v0, Q0, QZ]
  have M : max 0 (1 - (1 + u) * C) ≤ 1 - C := by
    refine max_le (by linarith only [C1]) ?_
    have := mul_nonneg u0 C0
    linarith only [this]
  have N : max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) < (1 - C) * (v + Z) := by
    refine max_lt (mul_pos (sub_pos.2 C1) vZ) ?_
    have h1 := mul_le_mul_of_nonneg_right M Q0
    have h2 := mul_lt_mul_of_pos_left (show Q < v + Z by linarith only [QZ, v0]) (sub_pos.2 C1)
    have := mul_nonneg C0 v0
    linarith only [h1, h2, this]
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ vZ]
  exact N

/-- Numbers that satisfy the hypotheses of `floor_bound`, `first_bound`, `second_bounds` and, apart from the view and the shape inequality,
`rows_contradiction`: `α = β = 1/4`, `u = 1/3`, `v = Q = p = 0`, `x = 4/3`, `Z = 1/3`, `D = 1/2`, `a = b = d = 0`, `I I = J J = K K = R = 1`. -/
example : (1 / 4 : ℝ) + 1 / 4 < 1 ∧ (1 / 4 : ℝ) * (1 - 0 + 1 / 3) = 1 / 3 ∧ (1 / 3 : ℝ) * (1 - 1 / 4) = 1 / 4 ∧ (4 / 3 : ℝ) = 1 - 0 + 1 / 3 - 0
    ∧ (1 : ℝ) = 1 - 1 / 3 * 0 + 0 * 0 + 1 / 3 * 0 + 0 * 1 + 0 ∧ (0 + 1 / 3 : ℝ) * (1 + 0) ≤ 1
    ∧ (0 : ℝ) ≤ -(1 / 4) * (0 + 1) + 1 / 4 * (0 - 0) + (1 - 1 / 4 - 1 / 4) * (1 + 0)
    ∧ (0 : ℝ) ≤ 1 / 4 * (0 - 0) - 1 / 4 * (1 + 0) + (1 - 1 / 4 - 1 / 4) * (1 + 0) := by
  norm_num

/-! ## Two facts of the shape -/

/-- **Two facts of the shape.** `X = (u, x, 1)`, `Y = (1, l, k)`, `Z = (1, t o, o)` are the rows, divided by one entry, and `x + v`, `k + w`, `1 + g o`
are their right sides in the equations of the normals. `a`, `b` are the wrong sign and one right sign, `h₁ h₂ h₃` are the values of the face `X Y Z`
on the edges at the tip. -/
theorem shape_facts {u v w x l k t g o a b h₁ h₂ h₃ : ℝ} (u0 : 0 < u) (v0 : 0 ≤ v) (v1 : v < 1) (w0 : 0 ≤ w) (w1 : w < 1)
    (g0 : 0 < g) (o0 : 0 < o) (l0 : 0 < l) (k0 : 0 < k) (S0 : 0 ≤ o * (1 + t - g) - 1) (kt : l < k * t)
    (a0 : a ≤ 0) (face : l * a + k * (g - t * a) = k + w - 1) (above : u + x * a + (g - t * a) < x + v) (b0 : 0 ≤ b)
    (above' : w - l * b + t * o * b + o < 1 + g * o) (z : t * o < 1 + g * o)
    (sum : u / (1 - v + u) + l / (1 + l - w) + 1 / (1 + t - g) ≤ 1)
    (e1 : u * h₁ + x * h₂ + h₃ = x + v) (e2 : h₁ + l * h₂ + k * h₃ = k + w) (e3 : h₁ + t * o * h₂ + o * h₃ = 1 + g * o)
    (h1 : h₁ < 1) (h23 : h₃ ≤ h₂) :
    (o * (1 + t - g) - 1) * (1 - w) < l ∧ u * g * o < x + v - u := by
  obtain ⟨S, hS⟩ : ∃ S, S = o * (1 + t - g) - 1 := ⟨_, rfl⟩
  rw [← hS] at S0 ⊢
  have t0 : 0 < t := pos_of_mul_pos_right (l0.trans kt) k0.le
  have A0 : 0 < 1 - v + u := by linarith only [v1, u0]
  have B0 : 0 < 1 + l - w := by linarith only [w1, l0]
  have H0 : 0 < 1 + t - g := pos_of_mul_pos_right (show 0 < o * (1 + t - g) by linarith only [hS, S0]) o0.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = t - g := ⟨_, rfl⟩
  have eH : 1 + t - g = 1 + ρ := by rw [hρ]; ring
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - v) * ρ - u := ⟨_, rfl⟩
  have csum : l * (1 - v + u + u * (1 + ρ)) ≤ E * (1 - w) := by
    have e : 1 - (u / (1 - v + u) + l / (1 + l - w) + 1 / (1 + t - g))
        = (E * (1 - w) - l * (1 - v + u + u * (1 + ρ))) / ((1 - v + u) * (1 + l - w) * (1 + ρ)) := by
      have h1' := A0.ne'
      have h2' := B0.ne'
      have h3' : 1 + ρ ≠ 0 := eH ▸ H0.ne'
      rw [eH, hE]
      field_simp
      ring
    have h : 0 ≤ (E * (1 - w) - l * (1 - v + u + u * (1 + ρ))) / ((1 - v + u) * (1 + l - w) * (1 + ρ)) := by rw [← e]; linarith only [sum]
    have pos : 0 < (1 - v + u) * (1 + l - w) * (1 + ρ) := mul_pos (mul_pos A0 B0) (eH ▸ H0)
    rw [le_div_iff₀ pos, zero_mul] at h
    linarith only [h]
  have ρ1 : 0 < 1 + ρ := eH ▸ H0
  have E0 : 0 < E := by
    refine pos_of_mul_pos_left (b := 1 - w) ?_ (sub_pos.2 w1).le
    exact (mul_pos l0 (add_pos A0 (mul_pos u0 ρ1))).trans_le csum
  have ρ0 : 0 < ρ := by
    refine pos_of_mul_pos_right (a := 1 - v) ?_ (sub_pos.2 v1).le
    linarith only [E0, hE, u0]
  have uρ : u < ρ := by
    have := mul_nonneg v0 ρ0.le
    linarith only [E0, hE, this]
  have oρ : o * ρ < 1 := by rw [hρ]; linear_combination z
  have eS : S = o * ρ + o - 1 := by rw [hS, hρ]; ring
  have ρS : ρ * S < 1 := by
    have h := mul_lt_mul_of_pos_left oρ ρ0
    have := mul_le_mul_of_nonneg_left oρ.le ρ0.le
    have e : ρ * S = ρ * (o * ρ) + o * ρ - ρ := by rw [eS]; ring
    linarith only [e, h, oρ]
  have o1 : o < 1 + S := by
    have := mul_pos o0 ρ0
    linarith only [this, eS]
  have uo : u * o < 1 := by
    have h := mul_lt_mul_of_pos_right uρ o0
    linear_combination h + oρ
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - v - u * S := ⟨_, rfl⟩
  have D0 : 0 < D := by
    have h1' : ρ * (u * S) ≤ u := by
      have := mul_le_mul_of_nonneg_left ρS.le u0.le
      linear_combination this
    have : ρ * 0 < ρ * D := by
      have e : ρ * D = E + (u - ρ * (u * S)) := by rw [hD, hE]; ring
      linarith only [e, E0, h1']
    exact lt_of_mul_lt_mul_left this ρ0.le
  -- the height of the cap side
  have g1 : g < 1 ∧ 1 - w ≤ k * (1 - g) := by
    have h : 0 ≤ (l - k * t) * a := mul_nonneg_of_nonpos_of_nonpos (by linarith only [kt]) a0
    have h' : 1 - w ≤ k * (1 - g) := by linear_combination h + face
    refine ⟨?_, h'⟩
    have : 0 < k * (1 - g) := (sub_pos.2 w1).trans_le h'
    exact sub_pos.1 (pos_of_mul_pos_right this k0.le)
  obtain ⟨g1, k1⟩ := g1
  have yg : 0 < x + v - u - g := by
    rcases le_or_gt x t with h | h
    · have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) a0
      linarith only [this, above]
    · linarith only [h, hρ, uρ, v0]
  have ko : o < k := by
    by_contra! h
    have h1' : 0 ≤ (t * o - l) * b := by
      refine mul_nonneg (sub_nonneg.2 ?_) b0
      have := mul_le_mul_of_nonneg_left h t0.le
      linarith only [this, kt]
    have h2 : (1 - g) * o < 1 - w := by linear_combination above' + h1'
    have h3 : (1 - g) * k ≤ (1 - g) * o := mul_le_mul_of_nonneg_left h (sub_pos.2 g1).le
    linarith only [h2, h3, k1]
  -- the determinant and the two heights
  obtain ⟨det, hdet⟩ : ∃ d, d = u * (l * o - k * (t * o)) - x * (o - k) + (t * o - l) := ⟨_, rfl⟩
  have det0 : 0 < det := by
    have key : (1 - h₁) * det = (x + v - (u + x * a + (g - t * a))) * (o * (k * t - l)) := by
      have c : (h₁ - 1) * det = (x + v - (u + x * a + (g - t * a))) * (l * o - k * (t * o)) := by
        rw [hdet]
        linear_combination (l * o - k * (t * o)) * e1 + (t * o - x * o) * e2 + (x * k - l) * e3
          + (x * o - t * o) * face
      linear_combination -c
    have : 0 < (1 - h₁) * det := key ▸ mul_pos (sub_pos.2 above) (mul_pos o0 (sub_pos.2 kt))
    exact pos_of_mul_pos_right this (sub_pos.2 h1).le
  obtain ⟨d, hd⟩ : ∃ d, d = l - w - S := ⟨_, rfl⟩
  have height : (h₂ - h₃) * det = (1 - (1 - v + u - x) - u * g * o) * d - D * (k + w - 1 - g * o) := by
    rw [hdet, hd, hD, hS]
    linear_combination (k - o - t * o + l) * e1 + (u * o - 1 - x + u * (t * o)) * e2 + (1 - u * k - u * l + x) * e3
  have y1 : g * (1 - u * o) ≤ 1 - (1 - v + u - x) - u * g * o := by linear_combination yg.le
  have m0 : 0 < 1 - (1 - v + u - x) - u * g * o := (mul_pos g0 (sub_pos.2 uo)).trans_le y1
  have NZ : g * (k - o) ≤ k + w - 1 - g * o := by linear_combination k1
  have NZ0 : 0 < k + w - 1 - g * o := (mul_pos g0 (sub_pos.2 ko)).trans_le NZ
  have hd1 : D * (k + w - 1 - g * o) ≤ (1 - (1 - v + u - x) - u * g * o) * d := by
    have := mul_nonneg (sub_nonneg.2 h23) det0.le
    linarith only [this, height]
  have d0 : 0 < d := pos_of_mul_pos_right ((mul_pos D0 NZ0).trans_le hd1) m0.le
  -- the entry z_j
  have zS : S * (1 - w) < l := by
    have := mul_nonneg S0 w0
    linarith only [d0, hd, this, w0]
  refine ⟨zS, ?_⟩
  have h := mul_lt_mul_of_pos_left uo g0
  linear_combination h + yg

/-- The numbers of `shape_facts` for the solid of the example in `LocallyRupertForAViewAtAWrongSignAndASharpShapeInequality`. -/
example : (1 / 19 : ℝ) < 1 ∧ (5 / 8 : ℝ) < 19 / 16 * (15 / 11) ∧ (0 : ℝ) ≤ 11 / 19 * (1 + 15 / 11 - 1 / 11) - 1 ∧
    (5 / 8 : ℝ) * (-1 / 7) + 19 / 16 * (1 / 11 - 15 / 11 * (-1 / 7)) = 19 / 16 + 1 / 16 - 1 ∧
    (2 / 19 : ℝ) + 1 * (-1 / 7) + (1 / 11 - 15 / 11 * (-1 / 7)) < 1 + 1 / 19 ∧
    (1 / 16 : ℝ) - 5 / 8 * (7 / 142) + 15 / 11 * (11 / 19) * (7 / 142) + 11 / 19 < 1 + 1 / 11 * (11 / 19) ∧
    (15 / 11 : ℝ) * (11 / 19) < 1 + 1 / 11 * (11 / 19) ∧
    (2 / 19 : ℝ) / (1 - 1 / 19 + 2 / 19) + 5 / 8 / (1 + 5 / 8 - 1 / 16) + 1 / (1 + 15 / 11 - 1 / 11) ≤ 1 ∧
    (2 / 19 : ℝ) * (288 / 823) + 1 * (448 / 823) + 388 / 823 = 1 + 1 / 19 ∧
    (288 / 823 : ℝ) + 5 / 8 * (448 / 823) + 19 / 16 * (388 / 823) = 19 / 16 + 1 / 16 ∧
    (288 / 823 : ℝ) + 15 / 11 * (11 / 19) * (448 / 823) + 11 / 19 * (388 / 823) = 1 + 1 / 11 * (11 / 19) ∧
    (288 / 823 : ℝ) < 1 ∧ (388 / 823 : ℝ) ≤ 448 / 823 := by
  norm_num
/-- **The first number of the view by the row next to the tip** `N1 (k i j)`, with the number `c`. -/
theorem first_bound_row {u v c o Q t a b d II JJ KK R : ℝ} (u0 : 0 < u) (c0 : 0 < c) (o0 : 0 ≤ o) (Q0 : 0 ≤ Q) (uo : u * o ≤ 1)
    (vt : 0 < v + t) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (n0 : 0 ≤ JJ + d) (ha : a ≤ Q * (JJ + d))
    (hR : R = KK - u * b + v * d + u * a + v * JJ + d) (floor : (v + t) * (JJ + d) ≤ R)
    (row : 0 ≤ -b + (o - Q) * d + o * KK - c * II - c * (o - Q) * a + c * o * b) :
    u * II + v * a - b ≤ (u * o / c + max 0 (max 0 (v - u * (o - Q) - u * (u * o / c)) * Q - u * o / c * v) / (v + t)) * R := by
  obtain ⟨C, hC⟩ : ∃ C, C = u * o / c := ⟨_, rfl⟩
  have Cc : C * c = u * o := by rw [hC, div_mul_cancel₀ _ c0.ne']
  have C0 : 0 ≤ C := hC ▸ div_nonneg (mul_nonneg u0.le o0) c0.le
  rw [← hC]
  obtain ⟨M, hM⟩ : ∃ M, M = max 0 (v - u * (o - Q) - u * C) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max 0 (M * Q - C * v) := ⟨_, rfl⟩
  rw [← hM, ← hN]
  have N0 : 0 ≤ N := hN ▸ le_max_left _ _
  have step : u * II + v * a - b ≤ C * (R - v * (JJ + d)) + (v - u * (o - Q) - u * C) * a := by
    refine le_of_mul_le_mul_left ?_ c0
    have h1 := mul_le_mul_of_nonneg_left row u0.le
    have h2 : 0 ≤ (1 - u * o) * (u + c) * b := mul_nonneg (mul_nonneg (sub_nonneg.2 uo) (add_nonneg u0.le c0.le)) b0
    have h3 : 0 ≤ u * Q * d := mul_nonneg (mul_nonneg u0.le Q0) d0
    have e : c * (C * (R - v * (JJ + d)) + (v - u * (o - Q) - u * C) * a) = u * o * (R - v * (JJ + d) - u * a) + c * (v - u * (o - Q)) * a := by
      linear_combination (R - v * (JJ + d) - u * a) * Cc
    rw [e, hR]
    linear_combination h1 + h2 + h3
  have h1 : (v - u * (o - Q) - u * C) * a ≤ M * (Q * (JJ + d)) :=
    (mul_le_mul_of_nonneg_right (hM ▸ le_max_right _ _) a0).trans (mul_le_mul_of_nonneg_left ha (hM ▸ le_max_left _ _))
  have h4 : (JJ + d) * (M * Q - C * v) ≤ N / (v + t) * R := by
    have k1 := mul_le_mul_of_nonneg_left (show M * Q - C * v ≤ N from hN ▸ le_max_right _ _) n0
    have k2 := mul_le_mul_of_nonneg_left floor N0
    rw [div_mul_eq_mul_div, le_div_iff₀ vt]
    have k3 := mul_le_mul_of_nonneg_right k1 vt.le
    linear_combination k3 + k2
  linear_combination step + h1 + h4

/-! ## More facts of the shape -/

/-- **The products `u Q` and `u o`** are at most `1 - v` and `1`. -/
theorem product_le {α γ u v t g o Q : ℝ} (u0 : 0 < u) (v1 : v < 1) (hα : α * (1 - v + u) = u) (hγ : γ * (1 + t - g) = 1) (αγ : α + γ ≤ 1)
    (γ0 : 0 < γ) (hQ : Q = o * (1 + t - g) - 1) (Q0 : 0 ≤ Q) (v0 : 0 ≤ v) (o0 : 0 ≤ o) (z : t * o < 1 + g * o) : u * Q ≤ 1 - v ∧ u * o ≤ 1 := by
  have H0 : 0 < 1 + t - g := pos_of_mul_pos_right (by rw [hγ]; exact one_pos) γ0.le
  have h1 : α * (1 + t - g) ≤ t - g := by
    have := mul_le_mul_of_nonneg_right αγ H0.le
    linear_combination this - hγ
  have h2 : u ≤ (t - g) * (1 - v) := by
    have α1 : 0 < 1 - α := by linarith only [αγ, γ0]
    refine le_of_mul_le_mul_left ?_ α1
    have h5 := mul_le_mul_of_nonneg_right h1 (sub_pos.2 v1).le
    linear_combination h5 - hα
  have ρ0 : 0 < t - g := pos_of_mul_pos_left (u0.trans_le h2) (sub_pos.2 v1).le
  have oρ : o * (t - g) ≤ 1 := by linear_combination z.le
  have Qρ : Q * (t - g) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left oρ ρ0.le
    have e : Q * (t - g) = (t - g) * (o * (t - g)) + o * (t - g) - (t - g) := by rw [hQ]; ring
    linear_combination this + oρ + e
  have h3 := mul_le_mul_of_nonneg_right h2 Q0
  have h4 := mul_le_mul_of_nonneg_left Qρ (sub_pos.2 v1).le
  refine ⟨by linear_combination h3 + h4, ?_⟩
  have h5 : u ≤ t - g := by
    have := mul_nonneg ρ0.le v0
    linear_combination h2 + this
  have h6 := mul_le_mul_of_nonneg_right h5 o0
  linear_combination h6 + oρ

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- **The facts of the shape of the solid.** `h` is the normal of the face `x 3`, `x 4`, `x 5`, of any length. -/
theorem facts (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫) :
    1 ≤ q i i + q i j ∧ 1 ≤ q i i + q i k ∧ 1 ≤ q k k + q k j ∧ 1 < q j i + q j k
      ∧ (q k k + q k j - 1) / q k i < q j j / (q j i + q j k - 1)
      ∧ 0 < 1 - (q i i + q i k - 1) / q i k - q i i / q i k * ((1 - q k i) / q k k) * (q k k / q k i) := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ b, q k b - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := eRi ▸ N.height i
  have Rj := eRj ▸ N.height j
  have Rk := eRk ▸ N.height k
  have qii := N.pos i i
  have qik := N.pos i k
  have qji := N.pos j i
  have qjj := N.pos j j
  have qki := N.pos k i
  have qkk := N.pos k k
  have two : ∀ a b d : Fin 3, a ≠ b → b ≠ d → a ≠ d → 0 ≤ ⟪G b, P x a⟫ → 1 ≤ q a a + q a b := by
    intro a b d h1 h2 h3 n
    by_contra s
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below a b d h1 h2 h3 (not_le.1 s) (G b) (S.normal b) (.inl n))
  have Pij := two i j k hij hjk hik ji
  have Pik := two i k j hik hjk.symm hij ki
  have Pkj := two k j i hjk.symm hij.symm hik.symm jk
  -- the face `x 3`, `x 4`, `x 5`
  have hQ : ∀ a : Fin 3, ⟪h, TwoShears.Q x a⟫ = ⟪h, TwoShears.Q x i⟫ := by
    have m : ∀ a : Fin 3, ⟪h, TwoShears.Q x a⟫ = ⟪h, x 3 - x 6⟫ := fun a => by
      fin_cases a
      · rfl
      · exact same hh (i := 3) (j := 4) (by decide) (by decide)
      · exact same hh (i := 3) (j := 5) (by decide) (by decide)
    exact fun a => (m a).trans (m i).symm
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪h, TwoShears.Q x i⟫ := ⟨_, rfl⟩
  have m3 : ⟪h, TwoShears.Q x i⟫ = ⟪h, x 3 - x 6⟫ := (hQ 0).symm.trans rfl
  have C0 : 0 < C := by
    have := less hh (i := 3) (j := 6) (by decide) (by decide)
    rw [sub_self, inner_zero_right] at this
    rwa [hC, m3]
  have under : ⟪h, P x i⟫ < C := by
    have : ∀ a : Fin 3, ⟪h, P x a⟫ < ⟪h, x 3 - x 6⟫ := fun a => by
      fin_cases a
      · exact less hh (i := 3) (j := 0) (by decide) (by decide)
      · exact less hh (i := 3) (j := 1) (by decide) (by decide)
      · exact less hh (i := 3) (j := 2) (by decide) (by decide)
    rw [hC, m3]
    exact this i
  have eh : ∀ a : Fin 3, q a i * (⟪h, P x i⟫ / C) + q a j * (⟪h, P x j⟫ / C) + q a k * (⟪h, P x k⟫ / C) = 1 := fun a => by
    have e : ⟪h, TwoShears.Q x a⟫ = q a i * ⟪h, P x i⟫ + q a j * ⟪h, P x j⟫ + q a k * ⟪h, P x k⟫ := by
      rw [Q_expand S a hij hjk hik, TipPiercing.comb]
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, ← e, hQ a, ← hC, div_self C0.ne']
  -- the faces with one vertex next to the tip
  have fc : ∀ a b : Fin 3, a ≠ b → q b i * ⟪G a, P x i⟫ + q b j * ⟪G a, P x j⟫ + q b k * ⟪G a, P x k⟫ = 1 := fun a b h => by
    have h1 := N.face a b h
    rwa [sum_three' _ hij hjk hik] at h1
  have op : ∀ a : Fin 3, q a i * ⟪G a, P x i⟫ + q a j * ⟪G a, P x j⟫ + q a k * ⟪G a, P x k⟫ < 1 := fun a => by
    have h1 := N.opposite a
    rwa [sum_three' _ hij hjk hik] at h1
  have fij := fc i j hij
  have fik := fc i k hik
  have fkj := fc k j hjk.symm
  have oi := op i
  have ok := op k
  simp only [S.one, mul_one] at fij fik fkj oi ok
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = q j j / q j i := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = q j k / q j i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - q j k) / q j i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = q k k / q k i := ⟨_, rfl⟩
  have h1 := qik.ne'
  have h2 := qji.ne'
  have h3 := qki.ne'
  have h4 := qkk.ne'
  have eto : t * o = q k j / q k i := by rw [ht, ho]; field_simp
  have ego : 1 + g * o = 1 / q k i := by rw [hg, ho]; field_simp; ring
  have ekw : κ + w = 1 / q j i := by rw [hκ, hw]; field_simp; ring
  have exv : X + v = 1 / q i k := by rw [hX, hv]; field_simp; ring
  have ci1 : c i < 1 := by
    have := cpos j
    have := cpos k
    linarith only [csum, cpos j, cpos k]
  have cj1 : c j < 1 := by
    have := cpos i
    have := cpos k
    linarith only [csum, cpos i, cpos k]
  rw [cv, eRi, div_lt_one Ri] at ci1
  rw [cv, eRj, div_lt_one Rj] at cj1
  have Rij : q i i * (q k i + q k j + q k k - 1) < q k i * (q i i + q i j + q i k - 1) := by
    rw [← eRi, ← eRk]; exact N.pierce i k hik
  have pjk := N.pierce j k hjk
  have pkj := N.pierce k j hjk.symm
  rw [eRj, eRk] at pjk pkj
  have det : q j j * q k k < q j k * q k j := by
    have m := mul_lt_mul'' pjk pkj (mul_pos qjj Rk).le (mul_pos qkk Rj).le
    refine lt_of_mul_lt_mul_right (a := (q j i + q j j + q j k - 1) * (q k i + q k j + q k k - 1)) ?_ (mul_pos Rj Rk).le
    linear_combination m
  have eα : u / (1 - v + u) = c i := by
    have e : 1 - v + u = (q i i + q i j + q i k - 1) / q i k := by rw [hv, hu]; field_simp; ring
    rw [e, hu, cv, eRi]
    field_simp
  have eβ : l / (1 + l - w) = c j := by
    have e : 1 + l - w = (q j i + q j j + q j k - 1) / q j i := by rw [hl, hw]; field_simp; ring
    rw [e, hl, cv, eRj]
    field_simp
  have eγ : 1 / (1 + t - g) = c k := by
    have e : 1 + t - g = (q k i + q k j + q k k - 1) / q k k := by rw [ht, hg]; field_simp; ring
    rw [e, cv, eRk, one_div_div]
  have eS : o * (1 + t - g) - 1 = (q k k + q k j - 1) / q k i := by rw [ho, ht, hg]; field_simp; ring
  have eT : (l - v * w) / (1 + u * w) = (q j j * q i k - (1 - q i j) * (1 - q j k)) / (q i k * q j i + q i i * (1 - q j k)) := by
    have h5 : q i k * q j i + q i i * (1 - q j k) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos qik qji) (mul_nonneg qii.le (sub_pos.2 (S.below j k hjk)).le)).ne'
    rw [hl, hv, hw, hu]
    field_simp
  have en : ⟪G i, P x k⟫ = g - t * ⟪G i, P x j⟫ := by
    rw [hg, ht]; field_simp; linear_combination fik
  have key := shape_facts (u := u) (v := v) (w := w) (x := X) (l := l) (k := κ) (t := t) (g := g) (o := o)
    (a := ⟪G i, P x j⟫) (b := ⟪G k, P x j⟫) (h₁ := ⟪h, P x i⟫ / C) (h₂ := ⟪h, P x j⟫ / C) (h₃ := ⟪h, P x k⟫ / C)
    (hu ▸ div_pos qii qik) (hv ▸ div_nonneg (sub_pos.2 (S.below i j hij)).le qik.le)
    (by rw [hv, div_lt_one qik]; linarith only [ci1]) (hw ▸ div_nonneg (sub_pos.2 (S.below j k hjk)).le qji.le)
    (by rw [hw, div_lt_one qji]; linarith only [cj1]) (hg ▸ div_pos (sub_pos.2 (S.below k i hik.symm)) qkk) (ho ▸ div_pos qkk qki)
    (hl ▸ div_pos qjj qji) (hκ ▸ div_pos (N.pos j k) qji)
    (eS ▸ div_nonneg (by linarith only [Pkj]) qki.le)
    (by
      have e : κ * t = q j k * q k j / (q j i * q k k) := by rw [hκ, ht]; field_simp
      have e' : l = q j j * q k k / (q j i * q k k) := by rw [hl]; field_simp
      rw [e, e']; exact div_lt_div_of_pos_right det (mul_pos qji qkk))
    ij ?face ?above kj ?above' ?z (by rw [eα, eβ, eγ]; exact csum) ?e1 ?e2 ?e3
    (by rw [div_lt_one C0]; exact under) (div_le_div_of_nonneg_right side C0.le)
  · have wl : 0 < 1 - w := by
      rw [sub_pos, hw, div_lt_one qji]; linarith only [cj1]
    have jik : 1 < q j i + q j k := by linarith only [cj1]
    refine ⟨Pij, Pik, Pkj, jik, ?_, ?_⟩
    · have eZ : q j j / (q j i + q j k - 1) = l / (1 - w) := by
        have e : 1 - w = (q j i + q j k - 1) / q j i := by rw [hw]; field_simp; ring
        rw [e, hl, div_div_div_cancel_right₀ qji.ne']
      rw [eZ, ← eS, lt_div_iff₀ wl]
      exact key.1
    · have e : X + v - u = 1 - (q i i + q i k - 1) / q i k := by rw [hX, hv, hu]; field_simp; ring
      rw [← hu, ← hg, ← ho, ← e, sub_pos]
      exact key.2
  case face =>
    rw [← en, ekw.trans rfl |> fun e => show κ + w - 1 = 1 / q j i - 1 by rw [e], hl, hκ]
    field_simp
    linear_combination fij
  case above =>
    rw [← en, exv, hu, hX, lt_div_iff₀ qik]
    have e : (q i i / q i k + q i j / q i k * ⟪G i, P x j⟫ + ⟪G i, P x k⟫) * q i k
        = q i i + q i j * ⟪G i, P x j⟫ + q i k * ⟪G i, P x k⟫ := by field_simp
    rw [e]; exact oi
  case above' =>
    have en' : ⟪G k, P x i⟫ = w - l * ⟪G k, P x j⟫ := by
      rw [hw, hl]; field_simp; linear_combination fkj
    rw [← en', eto, ego, ho, lt_div_iff₀ qki]
    have e : (⟪G k, P x i⟫ + q k j / q k i * ⟪G k, P x j⟫ + q k k / q k i) * q k i
        = q k i * ⟪G k, P x i⟫ + q k j * ⟪G k, P x j⟫ + q k k := by field_simp
    rw [e]; exact ok
  case z =>
    rw [eto, ego]; exact div_lt_div_of_pos_right (S.below k j hjk.symm) qki
  case e1 =>
    rw [exv, hu, hX]; linear_combination (norm := (field_simp; ring)) (1 / q i k) * eh i
  case e2 =>
    rw [ekw, hl, hκ]; linear_combination (norm := (field_simp; ring)) (1 / q j i) * eh j
  case e3 =>
    rw [ego, eto, ho]; linear_combination (norm := (field_simp; ring)) (1 / q k i) * eh k

/-- **The numbers of the shape** of a solid that is not locally Rupert, with `α`, `β` the first two piercing numbers. -/
structure Numbers (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (u v X p t g o Q α β δ : ℝ) : Prop where
  u0 : 0 < u
  v0 : 0 ≤ v
  v1 : v < 1
  uv : v ≤ u
  p0 : 0 ≤ p
  pu : p ≤ u
  X0 : 0 < X
  eX : X = 1 - v + u - p
  t0 : 0 ≤ t
  g0 : 0 < g
  o0 : 0 < o
  Q0 : 0 ≤ Q
  α0 : 0 < α
  β0 : 0 < β
  αβ : α + β < 1
  eα : α * (1 - v + u) = u
  eδ : δ * (1 - v + u) = p
  δ0 : 0 ≤ δ
  δα : δ ≤ α
  QZ : Q < q j j / (q j i + q j k - 1)
  eZ : q j j / (q j i + q j k - 1) * (1 - β) = β
  D0 : 0 < 1 - p - u * g * o
  uQ : u * Q ≤ 1 - v
  uo : u * o ≤ 1

theorem numbers (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫) {u v X p t g o Q α β δ : ℝ}
    (hu : u = q i i / q i k) (hv : v = (1 - q i j) / q i k) (hX : X = q i j / q i k) (hp : p = (q i i + q i k - 1) / q i k)
    (ht : t = q k j / q k k) (hg : g = (1 - q k i) / q k k) (ho : o = q k k / q k i) (hQ : Q = (q k k + q k j - 1) / q k i)
    (hα : α = q i i / (q i i + q i j + q i k - 1)) (hβ : β = q j j / (q j i + q j j + q j k - 1)) (hδ : δ = p / (1 - v + u)) :
    Numbers q i j k u v X p t g o Q α β δ := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ b, q k b - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := eRi ▸ N.height i
  have Rj := eRj ▸ N.height j
  have qik := N.pos i k
  have qij := N.pos i j
  have qkk := N.pos k k
  have qki := N.pos k i
  obtain ⟨Pij, Pik, Pkj, jik, QZ, D0⟩ := facts S hN hij hjk hik ij ji jk ki kj h hh side
  have eci : α = c i := by rw [hα, cv, eRi]
  have ecj : β = c j := by rw [hβ, cv, eRj]
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  have ci1 : 0 < 1 - c i := by linarith only [csum, cj, ck]
  have jik0 : 0 < q j i + q j k - 1 := by linarith only [jik]
  have eα : α * (1 - v + u) = u := by
    have e : 1 - v + u = (q i i + q i j + q i k - 1) / q i k := by rw [hv, hu]; field_simp; ring
    rw [e, hu, hα]; field_simp
  have u0 : 0 < u := hu ▸ div_pos (N.pos i i) qik
  have v0 : 0 ≤ v := hv ▸ div_nonneg (sub_pos.2 (S.below i j hij)).le qik.le
  have v1 : v < 1 := by
    have h1 : 0 < 1 - v := by
      have e : 1 - v = (q i k - (1 - q i j)) / q i k := by rw [hv, one_sub_div qik.ne']
      rw [e]
      refine div_pos ?_ qik
      rw [cv, eRi] at ci1
      rw [one_sub_div Ri.ne'] at ci1
      have := (div_pos_iff_of_pos_right Ri).1 ci1
      linarith only [this]
    linarith only [h1]
  have uv : v ≤ u := by rw [hv, hu]; exact div_le_div_of_nonneg_right (by linarith only [Pij]) qik.le
  have p0 : 0 ≤ p := hp ▸ div_nonneg (by linarith only [Pik]) qik.le
  have pu : p ≤ u := by rw [hp, hu]; exact div_le_div_of_nonneg_right (by linarith only [S.below i k hik]) qik.le
  have A0 : 0 < 1 - v + u := by linarith only [v1, u0]
  have eδ : δ * (1 - v + u) = p := by rw [hδ, div_mul_cancel₀ _ A0.ne']
  have Q0 : 0 ≤ Q := hQ ▸ div_nonneg (by linarith only [Pkj]) qki.le
  have o0 : 0 < o := ho ▸ div_pos qkk qki
  have t0 : 0 ≤ t := ht ▸ (div_pos (N.pos k j) qkk).le
  have eγ : c k * (1 + t - g) = 1 := by
    have Rk := eRk ▸ N.height k
    have e : 1 + t - g = (q k i + q k j + q k k - 1) / q k k := by rw [ht, hg]; field_simp; ring
    rw [e, cv, eRk]; field_simp [Rk.ne']
  have eQ : Q = o * (1 + t - g) - 1 := by rw [hQ, ho, ht, hg]; field_simp; ring
  have z : t * o < 1 + g * o := by
    have e1 : t * o = q k j / q k i := by rw [ht, ho]; field_simp
    have e2 : 1 + g * o = 1 / q k i := by rw [hg, ho]; field_simp; ring
    rw [e1, e2]; exact div_lt_div_of_pos_right (S.below k j hjk.symm) qki
  have prod := product_le u0 v1 eα eγ (by linarith only [csum, cj, eci]) ck eQ Q0 v0 o0.le z
  refine { u0, v0, v1, uv, p0, pu, X0 := hX ▸ div_pos qij qik, eX := by rw [hX, hv, hu, hp]; field_simp; ring, t0,
           g0 := hg ▸ div_pos (sub_pos.2 (S.below k i hik.symm)) qkk, o0, Q0, α0 := eci ▸ ci, β0 := ecj ▸ cj,
           αβ := by linarith only [csum, ck, eci, ecj], eα, eδ, δ0 := hδ ▸ div_nonneg p0 A0.le, δα := ?_, QZ := hQ ▸ QZ, eZ := ?_,
           D0 := by rw [hp, hu, hg, ho]; exact D0,
           uQ := prod.1, uo := prod.2 }
  · exact le_of_mul_le_mul_right (by rw [eδ, eα]; exact pu) A0
  · have e : 1 - β = (q j i + q j k - 1) / (q j i + q j j + q j k - 1) := by
      rw [hβ, one_sub_div Rj.ne']; congr 1; ring
    rw [e, hβ, div_mul_div_cancel₀ jik0.ne']

/-- **The rows at the tip** of a solid that is not locally Rupert: two views through piercing points and three altitudes. -/
theorem rows (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) {u v X p t g o Q α β δ : ℝ}
    (M : Numbers q i j k u v X p t g o Q α β δ)
    (hu : u = q i i / q i k) (hv : v = (1 - q i j) / q i k) (hX : X = q i j / q i k) (hp : p = (q i i + q i k - 1) / q i k)
    (hQ : Q = (q k k + q k j - 1) / q k i)
    (hα : α = q i i / (q i i + q i j + q i k - 1)) (hβ : β = q j j / (q j i + q j j + q j k - 1))
    {II JJ KK a b d : ℝ} (hII : II = ⟪P x i, P x i⟫) (hJJ : JJ = ⟪P x j, P x j⟫) (hKK : KK = ⟪P x k, P x k⟫)
    (ha : a = -⟪P x i, P x j⟫) (hb : b = -⟪P x i, P x k⟫) (hd : d = -⟪P x j, P x k⟫) :
    0 < JJ ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d
      ∧ 0 ≤ -α * (b + II) + β * (a - d) + (1 - α - β) * (KK + b)
      ∧ 0 ≤ α * (a - b) - β * (JJ + d) + (1 - α - β) * (KK + d)
      ∧ a ≤ Q * JJ ∧ d ≤ (u - v) * JJ ∧ X * (u * a + (1 - v) * d) ≤ p * ((1 - v) * KK - u * b) := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eci : α = c i := by rw [hα, cv, eRi]
  have ecj : β = c j := by rw [hβ, cv, eRj]
  have qik := N.pos i k
  have qki := N.pos k i
  have qij := N.pos i j
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  have ci1 : 0 < 1 - c i := by linarith only [csum, cj, ck]
  have cj1 : 0 < 1 - c j := by linarith only [csum, ci, ck]
  have ck1 : 0 < 1 - c k := by linarith only [csum, ci, cj]
  -- the two views through piercing points
  have vI := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) cv S.below hN i j k hij hjk hik _ rfl
  have vJ := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) cv S.below hN j i k hij.symm hik hjk _ rfl
  change ⟪P x i, c i • P x i + c j • P x j + (1 - c i - c j) • P x k⟫ ≤ ⟪P x k, c i • P x i + c j • P x j + (1 - c i - c j) • P x k⟫ at vI
  change ⟪P x j, c j • P x j + c i • P x i + (1 - c j - c i) • P x k⟫ ≤ ⟪P x k, c j • P x j + c i • P x i + (1 - c j - c i) • P x k⟫ at vJ
  -- the three rows of the altitudes
  have cut : ∀ {a b d : Fin 3} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) (Γ : ℝ), 0 ≤ ⟪G b, P x a⟫ → q a a + q a b - 1 ≤ Γ * q a d →
      0 < 1 - c a → c b ≤ 1 →
      -⟪P x b, P x d⟫ + c a / (1 - c a) * (-⟪P x a, P x d⟫ + Γ * -⟪P x a, P x b⟫) ≤ Γ * ⟪P x b, P x b⟫ := by
    intro a b d hab hbd had Γ sign le a1 b1
    exact (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN a b d hab hbd had (P x) (fun _ => rfl)
      c cv (G a) (G b) (S.normal a) (S.normal b) Γ (.inl ⟨sign, le⟩) (c a / (1 - c a)) ((1 - c b) / c b)
      (.inl (div_mul_cancel₀ _ a1.ne').le) (div_nonneg (sub_nonneg.2 b1) (cpos b).le) (.inl (div_mul_cancel₀ _ (cpos b).ne').ge)).1
  have Rk := cut hjk.symm hij.symm hik.symm Q jk (by rw [hQ, div_mul_cancel₀ _ qki.ne']) ck1 (by linarith only [cj1])
  have Rd := cut hij hjk hik (u - v) ji
    (by
      have e : (u - v) * q i k = q i i + q i j - 1 := by rw [hu, hv]; field_simp; ring
      exact e.ge) ci1 (by linarith only [cj1])
  have Rx := cut hik hjk.symm hij (p / X) ki
    (by
      have e : p / X * q i j = q i i + q i k - 1 := by
        rw [hp, hX]; field_simp [qij.ne', qik.ne']
      exact e.ge) ci1 (by linarith only [ck1])
  have eA : c i / (1 - c i) * (1 - v) = u := by
    rw [div_mul_eq_mul_div, div_eq_iff ci1.ne', ← eci]; linear_combination M.eα
  -- in the numbers of the tip
  have a1 : 0 ≤ a := by rw [ha]; exact neg_nonneg.2 (by linarith only [S.acute hN i j hij])
  have b1 : 0 ≤ b := by rw [hb]; exact neg_nonneg.2 (by linarith only [S.acute hN i k hik])
  have d1 : 0 ≤ d := by rw [hd]; exact neg_nonneg.2 (by linarith only [S.acute hN j k hjk])
  have JJ0 : 0 < JJ := hJJ ▸ real_inner_self_pos.2 (S.edge_ne j)
  have ij' : ⟪P x i, P x j⟫ = -a := by rw [ha, neg_neg]
  have ik' : ⟪P x i, P x k⟫ = -b := by rw [hb, neg_neg]
  have jk' : ⟪P x j, P x k⟫ = -d := by rw [hd, neg_neg]
  have ji' : ⟪P x j, P x i⟫ = -a := by rw [real_inner_comm, ij']
  have ki' : ⟪P x k, P x i⟫ = -b := by rw [real_inner_comm, ik']
  have kj' : ⟪P x k, P x j⟫ = -d := by rw [real_inner_comm, jk']
  simp only [inner_add_right, real_inner_smul_right,
    ij', ik', jk', ji', ki', kj', ← hII, ← hJJ, ← hKK, neg_neg] at vI vJ Rk Rd Rx
  have Ak : 0 ≤ c k / (1 - c k) := div_nonneg ck.le ck1.le
  have Ai : 0 ≤ c i / (1 - c i) := div_nonneg ci.le ci1.le
  refine ⟨JJ0, a1, b1, d1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eci, ecj]; linear_combination vI
  · rw [eci, ecj]; linear_combination vJ
  · have h1 := mul_nonneg Ak (add_nonneg b1 (mul_nonneg M.Q0 d1))
    linear_combination Rk + h1
  · have h1 := mul_nonneg Ai (add_nonneg b1 (mul_nonneg (sub_nonneg.2 M.uv) a1))
    linear_combination Rd + h1
  · have X0 := M.X0
    have h1 := mul_le_mul_of_nonneg_left Rx (mul_nonneg (sub_pos.2 M.v1).le X0.le)
    have k1 : p / X * X = p := div_mul_cancel₀ _ X0.ne'
    have e1 : (1 - v) * X * (d + c i / (1 - c i) * (a + p / X * b)) = X * (u * a + (1 - v) * d) + u * p * b := by
      linear_combination (X * a + p / X * X * b) * eA + u * b * k1
    have e2 : (1 - v) * X * (p / X * KK) = p * ((1 - v) * KK) := by linear_combination (1 - v) * KK * k1
    linear_combination h1 + e2 - e1

/-- **The numbers of the view at a wrong sign**, and their bounds by the linear form `R`. -/
theorem bounds (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫)
    (V : ⟪TwoShears.Q x k - P x i, TwoShears.Q x i - P x j⟫ ≤ 0) {u v X p t g o Q α β δ s r C : ℝ}
    (M : Numbers q i j k u v X p t g o Q α β δ)
    (hu : u = q i i / q i k) (hv : v = (1 - q i j) / q i k) (hX : X = q i j / q i k) (hp : p = (q i i + q i k - 1) / q i k)
    (ht : t = q k j / q k k) (hg : g = (1 - q k i) / q k k) (hQ : Q = (q k k + q k j - 1) / q k i)
    (hα : α = q i i / (q i i + q i j + q i k - 1)) (hβ : β = q j j / (q j i + q j j + q j k - 1))
    (hs : s = (β - α * Q) / (1 - α - β)) (hr : r = s + u * Q) (hC : C = (1 - v + u) * (1 - α - β))
    {II JJ KK a b d R : ℝ} (hII : II = ⟪P x i, P x i⟫) (hJJ : JJ = ⟪P x j, P x j⟫) (hKK : KK = ⟪P x k, P x k⟫)
    (ha : a = -⟪P x i, P x j⟫) (hb : b = -⟪P x i, P x k⟫) (hd : d = -⟪P x j, P x k⟫) (hR : R = KK - u * b + v * d + u * a + v * JJ + d) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 < JJ + d ∧ a ≤ Q * (JJ + d) ∧ 0 < v + r ∧ 0 < R ∧ (v + r) * (JJ + d) ≤ R
      ∧ 0 ≤ g * (u * II + v * a - b) + (1 + t) * (u * a + v * JJ + d) - R
      ∧ u * II + v * a - b ≤ (C + max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) / (v + r)) * R
      ∧ u * a + v * JJ + d ≤ min (δ + v * max 0 (1 - δ - δ * s) / (v + r)) (α * (1 + Q) / (v + r)) * R := by
  have N := S.nums
  have qik := N.pos i k
  have qkk := N.pos k k
  obtain ⟨JJ0, a1, b1, d1, viewI, viewJ, haQ, hdP, row⟩ :=
    rows S hN hij hjk hik ji jk ki M hu hv hX hp hQ hα hβ hII hJJ hKK ha hb hd
  -- the view
  have eV : TwoShears.Q x i - P x j = q i k • (u • P x i - v • P x j + P x k) := by
    have a : q i k * u = q i i := by rw [hu, mul_div_cancel₀ _ qik.ne']
    have b : q i k * v = 1 - q i j := by rw [hv, mul_div_cancel₀ _ qik.ne']
    rw [Q_expand S i hij hjk hik, smul_add, smul_sub, smul_smul, smul_smul, a, b]
    module
  have eW : TwoShears.Q x k - P x i = (-q k k) • (g • P x i - t • P x j - P x k) := by
    have a : q k k * g = 1 - q k i := by rw [hg, mul_div_cancel₀ _ qkk.ne']
    have b : q k k * t = q k j := by rw [ht, mul_div_cancel₀ _ qkk.ne']
    rw [Q_expand S k hij hjk hik, smul_sub, smul_sub, smul_smul, smul_smul, neg_mul, a, neg_mul, b]
    module
  have V0 : 0 ≤ ⟪u • P x i - v • P x j + P x k, g • P x i - t • P x j - P x k⟫ := by
    rw [eW, eV, real_inner_smul_left, real_inner_smul_right, neg_mul, neg_nonpos, real_inner_comm] at V
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right V qkk) qik
  have ij' : ⟪P x i, P x j⟫ = -a := by rw [ha, neg_neg]
  have ik' : ⟪P x i, P x k⟫ = -b := by rw [hb, neg_neg]
  have jk' : ⟪P x j, P x k⟫ = -d := by rw [hd, neg_neg]
  have ji' : ⟪P x j, P x i⟫ = -a := by rw [real_inner_comm, ij']
  have ki' : ⟪P x k, P x i⟫ = -b := by rw [real_inner_comm, ik']
  have kj' : ⟪P x k, P x j⟫ = -d := by rw [real_inner_comm, jk']
  simp only [inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    ij', ik', jk', ji', ki', kj', ← hII, ← hJJ, ← hKK] at V0
  have view : 0 ≤ g * (u * II + v * a - b) + (1 + t) * (u * a + v * JJ + d) - (KK - u * b + v * d + u * a + v * JJ + d) := by
    linear_combination V0
  -- the floor
  have u0 := M.u0.le
  have v0 := M.v0
  have αβ := M.αβ
  have A0 : 0 < 1 - v + u := by linarith only [M.v1, u0]
  have C10 : 0 < 1 - α - β := by linarith only [αβ]
  have n0 : 0 < JJ + d := add_pos_of_pos_of_nonneg JJ0 d1
  have haN : a ≤ Q * (JJ + d) := haQ.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right d1) M.Q0)
  have es : s * (1 - α - β) = β - α * Q := by rw [hs, div_mul_cancel₀ _ C10.ne']
  have hk : 0 ≤ α - u * (1 - α - β) := by
    have e : α - u * (1 - α - β) = α * v + u * β := by linear_combination M.eα
    rw [e]; exact add_nonneg (mul_nonneg M.α0.le v0) (mul_nonneg u0 M.β0.le)
  obtain ⟨f1, f2⟩ := view_floor M.α0.le αβ hk es b1 haN viewJ
  rw [← hr] at f2
  -- `Z ≤ s ≤ r`
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q j j / (q j i + q j k - 1) := ⟨_, rfl⟩
  have eZ : Z * (1 - β) = β := hZ ▸ M.eZ
  have QZ : Q < Z := hZ ▸ M.QZ
  have Zs : Z ≤ s := by
    refine le_of_mul_le_mul_right ?_ C10
    have := mul_le_mul_of_nonneg_left QZ.le M.α0.le
    linear_combination this + eZ - es
  have Zr : Z ≤ r := hr ▸ Zs.trans (le_add_of_nonneg_right (mul_nonneg u0 M.Q0))
  have vr : 0 < v + r := by linarith only [v0, M.Q0, QZ, Zr]
  have floor : (v + r) * (JJ + d) ≤ R := by rw [hR]; linear_combination f2
  have R0 : 0 < R := (mul_pos vr n0).trans_le floor
  -- the two bounds
  have C0 : 0 ≤ (1 - v + u) * (1 - α - β) := mul_nonneg A0.le C10.le
  have C1 : (1 - v + u) * (1 - α - β) ≤ 1 := by
    have e : (1 - v + u) * (1 - α - β) = 1 - v - (1 - v + u) * β := by linear_combination -M.eα
    have := mul_nonneg A0.le M.β0.le
    linarith only [e, this, v0]
  have hi := first_bound M.eα u0 M.β0.le C0 C1 vr b1 d1 a1 haN (by linarith only [M.v1, u0]) n0.le hR floor viewI
  rw [← hC] at hi
  have ja := second_first_bound (δ := δ) (v := v) (s := s) (t := r) (j := u * a + v * JJ + d) M.δ0 v0 vr n0.le f1 f2
    (second_row A0 M.eX M.eδ row)
  have eR : v * (JJ + d) + (KK + d) + u * (a - b) = R := by rw [hR]; ring
  rw [eR] at ja
  have jb := second_other_bound u0 M.Q0 M.uQ M.eα A0 vr floor haQ hdP
  rw [← hR] at view
  refine ⟨a1, b1, d1, n0, haN, vr, R0, floor, view, hi, ?_⟩
  rw [min_mul_of_nonneg _ _ R0.le]
  exact le_min ja jb

/-- **The view at a wrong sign contradicts the sharp shape inequality.** -/
theorem view_contra (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫)
    (V : ⟪TwoShears.Q x k - P x i, TwoShears.Q x i - P x j⟫ ≤ 0)
    (shape : SharpShapeInequalityForTheViewAtAWrongSign q i j k) : False := by
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (q i i + q i k - 1) / q i k := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = q k k / q k i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = q i i / (q i i + q i j + q i k - 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = q j j / (q j i + q j j + q j k - 1) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = p / (1 - v + u) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (β - α * Q) / (1 - α - β) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s + u * Q := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - v + u) * (1 - α - β) := ⟨_, rfl⟩
  have M := numbers S hN hij hjk hik ij ji jk ki kj h hh side hu hv hX hp ht hg ho hQ hα hβ hδ
  have less := shape u v p t g o Q α β δ s r C hu hv hp ht hg ho hQ hα hβ hδ hs hr hC
  obtain ⟨a0, b0, d0, n0, ha, vr, R0, floor, view, hi, J⟩ :=
    bounds S hN hij hjk hik ji jk ki V M hu hv hX hp ht hg hQ hα hβ hs hr hC rfl rfl rfl rfl rfl rfl rfl
  have h2 := mul_le_mul_of_nonneg_left J (show 0 ≤ 1 + t by linarith only [M.t0])
  have h3 := mul_lt_mul_of_pos_right less R0
  have h1 := mul_le_mul_of_nonneg_left hi M.g0.le
  linarith only [view, h1, h2, h3]

/-- **The view at a wrong sign and the row next to the tip** contradict the sharp shape inequality with that row. -/
theorem view_contra_row (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫)
    (V : ⟪TwoShears.Q x k - P x i, TwoShears.Q x i - P x j⟫ ≤ 0)
    {c : ℝ} (c0 : 0 < c) (N1 : 0 ≤ ⟪P x k - c • P x i, TwoShears.Q x k - P x j⟫)
    (shape : SharpShapeInequalityWithARowForTheViewAtAWrongSign q i j k c) : False := by
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (q i i + q i k - 1) / q i k := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = q k k / q k i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = q i i / (q i i + q i j + q i k - 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = q j j / (q j i + q j j + q j k - 1) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = p / (1 - v + u) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (β - α * Q) / (1 - α - β) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s + u * Q := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - v + u) * (1 - α - β) := ⟨_, rfl⟩
  have M := numbers S hN hij hjk hik ij ji jk ki kj h hh side hu hv hX hp ht hg ho hQ hα hβ hδ
  have less := shape u v p t g o Q α β δ s r C _ _ hu hv hp ht hg ho hQ hα hβ hδ hs hr hC rfl rfl
  obtain ⟨a0, b0, d0, n0, ha, vr, R0, floor, view, hi, J⟩ :=
    bounds S hN hij hjk hik ji jk ki V M hu hv hX hp ht hg hQ hα hβ hs hr hC rfl rfl rfl rfl rfl rfl rfl
  have h2 := mul_le_mul_of_nonneg_left J (show 0 ≤ 1 + t by linarith only [M.t0])
  have h3 := mul_lt_mul_of_pos_right less R0
  have N := S.nums
  have qki := N.pos k i
  have eN : TwoShears.Q x k - P x j = q k i • (P x i - (o - Q) • P x j + o • P x k) := by
    have a : q k i * o = q k k := by rw [ho, mul_div_cancel₀ _ qki.ne']
    have b : q k i * (o - Q) = 1 - q k j := by
      rw [mul_sub, a, hQ, mul_div_cancel₀ _ qki.ne']; ring
    rw [Q_expand S k hij hjk hik, smul_add, smul_sub, smul_smul, smul_smul, a, b]
    module
  rw [eN, real_inner_smul_right] at N1
  have N2 := nonneg_of_mul_nonneg_right N1 qki
  have ij' : ⟪P x i, P x j⟫ = -(-⟪P x i, P x j⟫) := (neg_neg _).symm
  have row : 0 ≤ -(-⟪P x i, P x k⟫) + (o - Q) * -⟪P x j, P x k⟫ + o * ⟪P x k, P x k⟫ - c * ⟪P x i, P x i⟫
      - c * (o - Q) * -⟪P x i, P x j⟫ + c * o * -⟪P x i, P x k⟫ := by
    simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at N2
    linear_combination N2
  have hk := first_bound_row M.u0 c0 M.o0.le M.Q0 M.uo vr a0 b0 d0 n0.le ha rfl floor row
  have h1 := mul_le_mul_of_nonneg_left (le_min hi hk |>.trans_eq (min_mul_of_nonneg _ _ R0.le).symm) M.g0.le
  linarith only [view, h1, h2, h3]

/-- **The sharp shape inequality follows** from the one with a small first coordinate. -/
theorem sharp_of_small (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫)
    (small : (1 + q k j / q k k) * (q i i / q i k) * (1 + (q k k + q k j - 1) / q k i)
        ≤ (1 - (1 - q k i) / q k k) * ((1 - q i j) / q i k + q j j / (q j i + q j k - 1))) :
    SharpShapeInequalityForTheViewAtAWrongSign q i j k := by
  intro u v p t g o Q α β δ s r C hu hv hp ht hg ho hQ hα hβ hδ hs hr hC
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  have M := numbers S hN hij hjk hik ij ji jk ki kj h hh side hu hv hX hp ht hg ho hQ hα hβ hδ
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q j j / (q j i + q j k - 1) := ⟨_, rfl⟩
  have eZ : Z * (1 - β) = β := hZ ▸ M.eZ
  have QZ : Q < Z := hZ ▸ M.QZ
  have u0 := M.u0.le
  have v0 := M.v0
  have αβ := M.αβ
  have A0 : 0 < 1 - v + u := by linarith only [M.v1, u0]
  have C10 : 0 < 1 - α - β := by linarith only [αβ]
  have es : s * (1 - α - β) = β - α * Q := by rw [hs, div_mul_cancel₀ _ C10.ne']
  have Zs : Z ≤ s := by
    refine le_of_mul_le_mul_right ?_ C10
    have := mul_le_mul_of_nonneg_left QZ.le M.α0.le
    linear_combination this + eZ - es
  have Zr : Z ≤ r := hr ▸ Zs.trans (le_add_of_nonneg_right (mul_nonneg u0 M.Q0))
  have vZ : 0 < v + Z := by linarith only [v0, M.Q0, QZ]
  have C0 : 0 ≤ C := hC ▸ mul_nonneg A0.le C10.le
  have eC : C = 1 - v - (1 - v + u) * β := by rw [hC]; linear_combination -M.eα
  have I1 : C + max 0 (max 0 (1 - (1 + u) * C) * Q - C * v) / (v + r) < 1 := by
    have C1 : C < 1 := by
      have := mul_pos A0 M.β0
      linarith only [this, eC, v0]
    have := div_le_div_of_nonneg_left (le_max_left 0 (max 0 (1 - (1 + u) * C) * Q - C * v)) vZ (by linarith only [Zr] : v + Z ≤ v + r)
    linarith only [this, first_bound_lt_one u0 v0 C0 C1 M.Q0 QZ]
  have αu : α ≤ u := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 - v + u by linarith only [M.uv]) M.α0.le
    linarith only [this, M.eα]
  have h2 : (1 + t) * min (δ + v * max 0 (1 - δ - δ * s) / (v + r)) (α * (1 + Q) / (v + r)) ≤ 1 - g := by
    have T : α * (1 + Q) / (v + r) ≤ u * (1 + Q) / (v + Z) :=
      div_le_div₀ (mul_nonneg u0 (add_nonneg zero_le_one M.Q0)) (mul_le_mul_of_nonneg_right αu (add_nonneg zero_le_one M.Q0)) vZ
        (by linarith only [Zr])
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans T) (by linarith only [M.t0] : 0 ≤ 1 + t)).trans ?_
    rw [← ht, ← hu, ← hQ, ← hg, ← hv, ← hZ] at small
    rw [mul_div_assoc', div_le_iff₀ vZ]
    linear_combination small
  have h3 := mul_lt_mul_of_pos_left I1 M.g0
  linarith only [h2, h3]

/-- The normals of the faces at the three vertices, with the same signs. -/
theorem signs {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ}
    (hF : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (below : ∀ i l, i ≠ l → q i l < 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {F H M : ℝ³} (hF' : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F)
    (hH : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) H) (hM : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) M) :
    ∃ G, Normals x q G ∧ (∀ v, ⟪F, v⟫ ≤ 0 → ⟪G i, v⟫ ≤ 0) ∧ (∀ v, 0 ≤ ⟪H, v⟫ → 0 ≤ ⟪G j, v⟫) ∧ (∀ v, 0 ≤ ⟪M, v⟫ → 0 ≤ ⟪G k, v⟫) := by
  obtain ⟨n, ni, nj, nk⟩ : ∃ n : Fin 3 → ℝ³, n i = F ∧ n j = H ∧ n k = M :=
    ⟨fun l => if l = i then F else if l = j then H else M, ite_eq_left rfl, by simp only [ite_eq_right hij.symm, ite_eq_left],
      by simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm]⟩
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear * - hij hjk hik; revert i j k; decide
  have hn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l) := fun l => by
    rcases all l with e | e | e <;> rw [e]
    exacts [ni.symm ▸ hF', nj.symm ▸ hH, nk.symm ▸ hM]
  obtain ⟨G, S, e⟩ := exists_three_normals hF hq below n hn
  have le : ∀ l v, ⟪n l, v⟫ ≤ 0 → ⟪G l, v⟫ ≤ 0 := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (e l).1.le) s
  have ge : ∀ l v, 0 ≤ ⟪n l, v⟫ → 0 ≤ ⟪G l, v⟫ := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonneg (inv_nonneg.2 (e l).1.le) s
  exact ⟨G, S, fun v s => le i v (ni.symm ▸ s), fun v s => ge j v (nj.symm ▸ s), fun v s => ge k v (nk.symm ▸ s)⟩

/-- The side of the face `x 3`, `x 4`, `x 5`, from the tip. -/
theorem side_of {x : Fin 7 → ℝ³} {W : ℝ³} {j k : Fin 3} (side : ⟪W, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ ≤ 0) :
    ⟪W, P x k⟫ ≤ ⟪W, P x j⟫ := by
  have h : ⟪W, P x k - P x j⟫ ≤ 0 := by
    unfold P; rw [sub_sub_sub_cancel_right]; exact side
  rw [inner_sub_right] at h
  linarith only [h]

theorem _root_.MinimalityExtra.locallyRupertForAViewAtAWrongSignAndASharpShapeInequality :
    LocallyRupertForAViewAtAWrongSignAndASharpShapeInequality := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side V shape
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  exact view_contra S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side)
    (by rw [Q_sub_P, Q_sub_P]; exact V) shape

theorem _root_.MinimalityExtra.locallyRupertForASharpShapeInequalityAtAWrongSign : LocallyRupertForASharpShapeInequalityAtAWrongSign := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side other shape
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  rcases corner S hN (a := i) (o := j) (r := k) hij hik hjk (le _ ij) with V | V
  · exact view_contra S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side) V shape
  · have e : TwoShears.Q x i - TwoShears.Q x k = ![x 3, x 4, x 5] i - ![x 3, x 4, x 5] k := by
      unfold TwoShears.Q; rw [sub_sub_sub_cancel_right]
    rw [Q_sub_P, e] at V
    exact not_lt.2 V other

theorem _root_.MinimalityExtra.locallyRupertForAViewAtAWrongSignAndASharpShapeInequalityWithARow :
    LocallyRupertForAViewAtAWrongSignAndASharpShapeInequalityWithARow := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side V Hk c c0 cF cH shape
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  obtain ⟨n, ni, nj, nk⟩ : ∃ n : Fin 3 → ℝ³, n i = F ∧ n j = H ∧ n k = M :=
    ⟨fun l => if l = i then F else if l = j then H else M, ite_eq_left rfl, by simp only [ite_eq_right hij.symm, ite_eq_left],
      by simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm]⟩
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear * - hij hjk hik; revert i j k; decide
  have hn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l) := fun l => by
    rcases all l with e | e | e <;> rw [e]
    exacts [ni.symm ▸ hF', nj.symm ▸ hH, nk.symm ▸ hM]
  have Fi : 0 < ⟪F, P x i⟫ := by
    by_contra s
    have := le _ (not_lt.1 s)
    rw [S.one] at this
    exact absurd this (not_le.2 one_pos)
  have Fk : 0 < ⟪n i, P x k⟫ := ni.symm ▸ (mul_pos c0 Fi).trans_le cF
  have N1 := rowsOfAQuadrilateralViewWithAFreeNumber x q hF hq below hN k i j hik.symm hij hjk.symm n hn Fk (nj.symm ▸ Hk) c c0.le
    (ni.symm ▸ cF) (nj.symm ▸ cH)
  exact view_contra_row S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side)
    (by rw [Q_sub_P, Q_sub_P]; exact V) c0 (by rw [Q_sub_P]; exact N1) shape

theorem _root_.MinimalityExtra.locallyRupertForAViewAtAWrongSignAndASmallCoordinate : LocallyRupertForAViewAtAWrongSignAndASmallCoordinate := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side V small
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  exact view_contra S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side)
    (by rw [Q_sub_P, Q_sub_P]; exact V)
    (sharp_of_small S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side) small)

/-! ## The example -/

/-- The solid of the example. -/
noncomputable def shapeExample : Fin 7 → ℝ³ :=
  ![!₂[0, 1, 0], !₂[0, 0, 2], !₂[1, 0, 0], !₂[19/20, 1/4, 7/4], !₂[9/10, 17/20, 9/10], !₂[3/8, 19/20, 7/5], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def shapeExampleq : Fin 3 → Fin 3 → ℝ := ![![1/4, 7/8, 19/20], ![17/20, 9/20, 9/10], ![19/20, 7/10, 3/8]]

/-- Its normals of the faces with one of `x 0`, `x 1`, `x 2`. -/
noncomputable def shapeExampleG : Fin 3 → ℝ³ := ![!₂[44, 246, -3], !₂[70, 381, 647], !₂[505, 52, 7]]

/-- Its normal of the face `x 3`, `x 4`, `x 5`. -/
noncomputable def shapeExampleW : ℝ³ := !₂[308, 377, 248]

theorem shapeExample_normals (l : Fin 3) : IsOuterNormal shapeExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (shapeExampleG l) := by
  intro i hi j
  fin_cases l <;> fin_cases hi <;> fin_cases j <;> simp [shapeExample, shapeExampleG, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem shapeExample_far : IsOuterNormal shapeExample {3, 4, 5} shapeExampleW := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [shapeExample, shapeExampleW, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem shapeExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal shapeExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · refine ⟨!₂[0, -1, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three]

  · refine ⟨!₂[0, 0, -1], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three]

  · refine ⟨!₂[-1, 0, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three]

  · refine ⟨!₂[10, -33, 5], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[6, 6, -5], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[-52, 30, 15], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · exact ⟨_, shapeExample_normals 0⟩

  · exact ⟨_, shapeExample_normals 1⟩

  · exact ⟨_, shapeExample_normals 2⟩

  · exact ⟨_, shapeExample_far⟩


theorem shapeExample_coordinates (i : Fin 3) : ![shapeExample 3, shapeExample 4, shapeExample 5] i - shapeExample 6 = ∑ j, shapeExampleq i j • (![shapeExample 0, shapeExample 1, shapeExample 2] j - shapeExample 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [shapeExample, shapeExampleq, Fin.sum_univ_three] <;> norm_num

theorem shapeExample_entries (i l : Fin 3) (h : i ≠ l) : shapeExampleq i l < 1 := by
  fin_cases i <;> fin_cases l <;> first
  | exact absurd rfl h
  | (simp [shapeExampleq]; norm_num)

/-- The left side of the sharp shape inequality of the example is `321877 / 436696`, so the inequality holds. -/
theorem shapeExample_shape : SharpShapeInequalityForTheViewAtAWrongSign shapeExampleq 0 1 2 := by
  intro u v p t g o Q α β δ s r C hu hv hp ht hg ho hQ hα hβ hδ hs hr hC
  simp [shapeExampleq] at hu hv hp ht hg ho hQ hα hβ
  norm_num at hu hv hp ht hg ho hQ hα hβ
  subst hC hr hs hδ hu hv hp ht hg ho hQ hα hβ
  norm_num [min_def, max_def]

/-- The sharp shape inequality with the row also holds for the example, with `c = 1 / 6`. -/
theorem shapeExample_row : SharpShapeInequalityWithARowForTheViewAtAWrongSign shapeExampleq 0 1 2 (1 / 6) := by
  intro u v p t g o Q α β δ s r C Ck Bk hu hv hp ht hg ho hQ hα hβ hδ hs hr hC hCk hBk
  simp [shapeExampleq] at hu hv hp ht hg ho hQ hα hβ
  norm_num at hu hv hp ht hg ho hQ hα hβ
  subst hBk hCk hC hr hs hδ hu hv hp ht hg ho hQ hα hβ
  norm_num [min_def, max_def]

/-- All hypotheses of `LocallyRupertForAViewAtAWrongSignAndASharpShapeInequalityWithARow` hold, with `i = 0`, `j = 1`, `k = 2`, `c = 1 / 6`. -/
example : IsLocallyRupert (Finset.univ.image shapeExample) := by
  refine locallyRupertForAViewAtAWrongSignAndASharpShapeInequalityWithARow shapeExample shapeExampleq shapeExample_faces
    shapeExample_coordinates shapeExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ _ _ (shapeExample_normals 0)
    (shapeExample_normals 1) (shapeExample_normals 2) shapeExample_far ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (1 / 6) (by norm_num) ?_ ?_ shapeExample_row
  all_goals simp [shapeExample, shapeExampleG, shapeExampleW, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- All hypotheses of `LocallyRupertForAViewAtAWrongSignAndASharpShapeInequality` hold, with `i = 0`, `j = 1`, `k = 2`. -/
example : IsLocallyRupert (Finset.univ.image shapeExample) := by
  refine locallyRupertForAViewAtAWrongSignAndASharpShapeInequality shapeExample shapeExampleq shapeExample_faces shapeExample_coordinates
    shapeExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ _ _ (shapeExample_normals 0) (shapeExample_normals 1)
    (shapeExample_normals 2) shapeExample_far ?_ ?_ ?_ ?_ ?_ ?_ ?_ shapeExample_shape
  all_goals simp [shapeExample, shapeExampleG, shapeExampleW, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- They also satisfy the hypotheses of `LocallyRupertForASharpShapeInequalityAtAWrongSign`. -/
example : IsLocallyRupert (Finset.univ.image shapeExample) := by
  refine locallyRupertForASharpShapeInequalityAtAWrongSign shapeExample shapeExampleq shapeExample_faces shapeExample_coordinates
    shapeExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ _ _ (shapeExample_normals 0) (shapeExample_normals 1)
    (shapeExample_normals 2) shapeExample_far ?_ ?_ ?_ ?_ ?_ ?_ ?_ shapeExample_shape
  all_goals simp [shapeExample, shapeExampleG, shapeExampleW, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end OneWrongSignShapeBound

end MinimalityExtra
