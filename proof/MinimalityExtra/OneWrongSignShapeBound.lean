module

public import MinimalityExtra.OneWrongSignTwoViews

/-!
# One wrong sign for the type of the Septopert: one shape inequality for the view at the wrong sign

The solid and the letters are as in `OneWrongSignTwoViews`.

- `floor_bound`, `first_bound`, `second_bounds`: algebra, bounds on the two numbers of the view at the wrong sign by one linear form.
- `rows_contradiction`: algebra, the view and the rows contradict the shape inequality.
- `shape_facts`: two facts of the shape, from the faces and the signs.
- the three statements.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignShapeBound

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews

/-! ## The bounds -/

/-- **The floor of the linear form** `K K - u b + v d + u a + v J J + d`, from one view through two piercing points and `a ≤ Q n`. -/
theorem floor_bound {α β u v Q Z a b d JJ KK : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (αβ : α + β < 1) (hα : α * (1 - v + u) = u) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (hZ : Z * (1 - β) = β) (QZ : Q ≤ Z) (n0 : 0 ≤ JJ + d) (b0 : 0 ≤ b) (ha : a ≤ Q * (JJ + d)) (view : 0 ≤ α * (a - b) - β * (JJ + d) + (1 - α - β) * (KK +
      d)) :
    (v + Z) * (JJ + d) ≤ KK - u * b + v * d + u * a + v * JJ + d := by
  have C0 : 0 < 1 - α - β := by linarith only [αβ]
  have Z0 : 0 ≤ Z := nonneg_of_mul_nonneg_left (hZ ▸ β0) (by linarith only [α0, αβ])
  have key : Z * (JJ + d) ≤ KK + d + u * (a - b) := by
    refine le_of_mul_le_mul_left ?_ C0
    rcases le_total 0 (a - b) with e | e
    · have ez : a - b ≤ Z * (JJ + d) := by
        have := mul_le_mul_of_nonneg_right QZ n0
        linarith only [this, ha, b0]
      have h := mul_le_mul_of_nonneg_left ez α0
      have h' := mul_nonneg C0.le (mul_nonneg u0 e)
      linear_combination view + h + h' + (JJ + d) * hZ
    · have k : 0 ≤ α - u * (1 - α - β) := by
        have h : α - u * (1 - α - β) = α * v + u * β := by linear_combination hα
        rw [h]; exact add_nonneg (mul_nonneg α0 v0) (mul_nonneg u0 β0)
      have h1 := mul_nonpos_of_nonneg_of_nonpos k e
      have h2 : (1 - α - β) * Z ≤ β := by
        have := mul_nonneg α0 Z0
        linarith only [this, hZ]
      have h3 := mul_le_mul_of_nonneg_right h2 n0
      linear_combination h3 + view + h1
  linear_combination key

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

/-- **Three bounds for the second number of the view.** -/
theorem second_bounds {α β u v x p Q Z D a b d JJ KK R : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (αβ : α + β < 1) (hα : α * (1 - v + u) = u) (v0 : 0 ≤ v) (v1 : v < 1)
    (uv : v ≤ u) (p0 : 0 ≤ p) (pu : p ≤ u) (hx : x = 1 - v + u - p) (hZ : Z * (1 - β) = β) (Q0 : 0 ≤ Q) (D1 : D ≤ 1 - p) (D0 : 0 ≤ D)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (n0 : 0 ≤ JJ + d) (hd : d ≤ (u - v) * (JJ + d))
    (row : x * (u * a + (1 - v) * d) ≤ p * ((1 - v) * KK - u * b)) (ha : a ≤ Q * (JJ + d))
    (hR : R = KK - u * b + v * d + u * a + v * JJ + d) (floor : (v + Z) * (JJ + d) ≤ R) :
    (u * a + v * JJ + d) * (v + Z) ≤ (v + (1 - v) * p / x * Z) * R ∧ (u * a + v * JJ + d) * (v + Z) ≤ u * (1 + Q) * R
      ∧ D * (u * a + v * JJ + d) ≤ (1 - β) * R := by
  have x0 : 0 < x := by linarith only [hx, pu, v1]
  have Z0 : 0 ≤ Z := nonneg_of_mul_nonneg_left (hZ ▸ β0) (by linarith only [α0, αβ])
  have C0 : 0 < 1 - v := sub_pos.2 v1
  have u0 : 0 ≤ u := v0.trans uv
  have R0 : 0 ≤ R := (mul_nonneg (add_nonneg v0 Z0) n0).trans floor
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - v) * p / x := ⟨_, rfl⟩
  rw [← hc]
  have cx : c * x = (1 - v) * p := by rw [hc, div_mul_cancel₀ _ x0.ne']
  have c0 : 0 ≤ c := hc ▸ div_nonneg (mul_nonneg C0.le p0) x0.le
  have c1 : c ≤ 1 := by
    rw [hc, div_le_one x0]
    have := mul_le_mul_of_nonneg_left (show p ≤ 1 by linarith only [D0, D1]) C0.le
    linarith only [this, hx, pu]
  have jc : u * a + v * JJ + d ≤ v * (JJ + d) + c * (R - v * (JJ + d)) := by
    have h : x * (u * a + (1 - v) * d) ≤ x * (c * (R - v * (JJ + d))) := by
      have e : x * (c * (R - v * (JJ + d))) = p * ((1 - v) * (R - v * (JJ + d))) := by linear_combination (R - v * (JJ + d)) * cx
      rw [e]
      refine row.trans (mul_le_mul_of_nonneg_left ?_ p0)
      have h1 := mul_nonneg (mul_nonneg u0 v0) b0
      have h2 := mul_nonneg C0.le (add_nonneg (mul_nonneg u0 a0) d0)
      rw [hR]; linear_combination h1 + h2
    have := le_of_mul_le_mul_left h x0
    linear_combination this
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right jc (add_nonneg v0 Z0)
    have h2 := mul_le_mul_of_nonneg_left floor (mul_nonneg v0 (sub_nonneg.2 c1))
    linear_combination h1 + h2
  · have j1 : u * a + v * JJ + d ≤ u * (1 + Q) * (JJ + d) := by
      have h1 := mul_le_mul_of_nonneg_left ha u0
      have h2 := mul_le_mul_of_nonneg_left hd C0.le
      have h3 := mul_nonneg (mul_nonneg v0 (sub_nonneg.2 uv)) n0
      linear_combination h1 + h2 + h3
    have h1 := mul_le_mul_of_nonneg_right j1 (add_nonneg v0 Z0)
    have h2 := mul_le_mul_of_nonneg_left floor (mul_nonneg u0 (add_nonneg zero_le_one Q0))
    linear_combination h1 + h2
  · have A0 : 0 < 1 - v + u := by linarith only [v1, u0]
    have Dc : D * c ≤ (1 - v) * α := by
      have h1 : D * p ≤ α * x := by
        refine le_of_mul_le_mul_right ?_ A0
        have e : α * x * (1 - v + u) = u * x := by linear_combination x * hα
        rw [e]
        have h2 := mul_le_mul_of_nonneg_right D1 (mul_nonneg p0 A0.le)
        have h3 : (1 - p) * (1 - v + u) ≤ x := by
          have := mul_nonneg p0 (sub_nonneg.2 uv)
          linear_combination this - hx
        have h4 := mul_le_mul_of_nonneg_left h3 p0
        have h5 := mul_le_mul_of_nonneg_right pu x0.le
        linear_combination h2 + h4 + h5
      refine le_of_mul_le_mul_right ?_ x0
      have h6 := mul_le_mul_of_nonneg_left h1 C0.le
      linear_combination h6 + D * cx
    have D2 : D ≤ 1 := by linarith only [D1, p0]
    have h1 := mul_le_mul_of_nonneg_left jc D0
    have h2 := mul_le_mul_of_nonneg_right Dc (show 0 ≤ R - v * (JJ + d) by
      have := mul_nonneg Z0 n0
      linear_combination floor + this)
    have h3 := mul_le_mul_of_nonneg_right D2 (mul_nonneg v0 n0)
    have k : (1 - β) * v ≤ 1 - β - (1 - v) * α := by
      have := mul_nonneg C0.le (show 0 ≤ 1 - α - β by linarith only [αβ])
      linear_combination this
    have h4 : Z * (JJ + d) ≤ R - v * (JJ + d) := by linear_combination floor
    have h5 := mul_le_mul k h4 (mul_nonneg Z0 n0) (by
      have : 0 ≤ (1 - β) * v := mul_nonneg (by linarith only [α0, αβ]) v0
      linarith only [this, k])
    have e : (1 - β) * v * (Z * (JJ + d)) = β * (v * (JJ + d)) := by linear_combination v * (JJ + d) * hZ
    linear_combination h1 + h2 + h3 + h5 - e

/-- **The view and the rows contradict the shape inequality.** `i = I · U` and `j = -J · U` are the two numbers of the view `U = u I - v J + K`, the
numbers `a, b, d` are `-I · J`, `-I · K`, `-J · K`. -/
theorem rows_contradiction {α β u v x p t g Q Z D a b d II JJ KK : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (αβ : α + β < 1) (hα : α * (1 - v + u) = u)
    (v0 : 0 ≤ v) (v1 : v < 1) (uv : v ≤ u) (p0 : 0 ≤ p) (pu : p ≤ u) (hx : x = 1 - v + u - p) (hZ : Z * (1 - β) = β) (Q0 : 0 ≤ Q) (QZ : Q < Z)
    (D0 : 0 < D) (D1 : D ≤ 1 - p) (g0 : 0 ≤ g) (t0 : 0 ≤ 1 + t) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (n0 : 0 < JJ + d)
    (viewI : 0 ≤ -α * (b + II) + β * (a - d) + (1 - α - β) * (KK + b)) (viewJ : 0 ≤ α * (a - b) - β * (JJ + d) + (1 - α - β) * (KK + d))
    (ha : a ≤ Q * (JJ + d)) (hd : d ≤ (u - v) * (JJ + d)) (row : x * (u * a + (1 - v) * d) ≤ p * ((1 - v) * KK - u * b))
    (view : 0 ≤ g * (u * II + v * a - b) + (1 + t) * (u * a + v * JJ + d) - (KK - u * b + v * d + u * a + v * JJ + d))
    (shape : g * ((1 - v + u) * (1 - α - β)
        + max 0 (max 0 (1 - (1 + u) * ((1 - v + u) * (1 - α - β))) * Q - (1 - v + u) * (1 - α - β) * v) / (v + Z))
      + (1 + t) * min ((v + (1 - v) * p / x * Z) / (v + Z)) (min (u * (1 + Q) / (v + Z)) ((1 - β) / D)) < 1) : False := by
  have u0 : 0 ≤ u := v0.trans uv
  have vZ : 0 < v + Z := by linarith only [v0, Q0, QZ]
  obtain ⟨R, hR⟩ : ∃ R, R = KK - u * b + v * d + u * a + v * JJ + d := ⟨_, rfl⟩
  have floor : (v + Z) * (JJ + d) ≤ R := hR ▸ floor_bound α0 β0 αβ hα u0 v0 hZ QZ.le n0.le b0 ha viewJ
  have R0 : 0 < R := (mul_pos vZ n0).trans_le floor
  have C0 : 0 ≤ (1 - v + u) * (1 - α - β) := mul_nonneg (by linarith only [v1, u0]) (by linarith only [αβ])
  have C1 : (1 - v + u) * (1 - α - β) ≤ 1 := by
    have e : (1 - v + u) * (1 - α - β) = 1 - v - (1 - v + u) * β := by linear_combination -hα
    have := mul_nonneg (show 0 ≤ 1 - v + u by linarith only [v1, u0]) β0
    linarith only [e, this, v0]
  have hi := first_bound hα u0 β0 C0 C1 vZ b0 d0 a0 ha (by linarith only [v1, u0]) n0.le hR floor viewI
  obtain ⟨j1, j2, j3⟩ := second_bounds α0 β0 αβ hα v0 v1 uv p0 pu hx hZ Q0 D1 D0.le a0 b0 d0 n0.le hd row ha hR floor
  obtain ⟨j, hj⟩ : ∃ j, j = u * a + v * JJ + d := ⟨_, rfl⟩
  rw [← hj] at j1 j2 j3 view
  rw [← hR] at view
  have J : j ≤ min ((v + (1 - v) * p / x * Z) / (v + Z)) (min (u * (1 + Q) / (v + Z)) ((1 - β) / D)) * R := by
    rw [min_mul_of_nonneg _ _ R0.le, min_mul_of_nonneg _ _ R0.le]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_mul_eq_mul_div, le_div_iff₀ vZ]; exact j1
    · rw [div_mul_eq_mul_div, le_div_iff₀ vZ]; exact j2
    · rw [div_mul_eq_mul_div, le_div_iff₀ D0, mul_comm]; exact j3
  have h1 := mul_le_mul_of_nonneg_left hi g0
  have h2 := mul_le_mul_of_nonneg_left J t0
  have h3 := mul_lt_mul_of_pos_right shape R0
  linarith only [view, h1, h2, h3]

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

/-- The numbers of `shape_facts` for the solid of the example in `LocallyRupertForAViewAtAWrongSignAndAShapeInequality`. -/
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

/-- **The view at a wrong sign contradicts each of the two shape inequalities.** -/
theorem view_contra (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫)
    (V : ⟪TwoShears.Q x k - P x i, TwoShears.Q x i - P x j⟫ ≤ 0)
    (shape : ShapeInequalityForTheViewAtAWrongSign q i j k ∨
      (1 + q k j / q k k) * (q i i / q i k) * (1 + (q k k + q k j - 1) / q k i)
        ≤ (1 - (1 - q k i) / q k k) * ((1 - q i j) / q i k + q j j / (q j i + q j k - 1))) : False := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := eRi ▸ N.height i
  have Rj := eRj ▸ N.height j
  have qik := N.pos i k
  have qij := N.pos i j
  have qkk := N.pos k k
  have qki := N.pos k i
  obtain ⟨Pij, Pik, Pkj, jik, QZ, D0⟩ := facts S hN hij hjk hik ij ji jk ki kj h hh side
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  have ci1 : 0 < 1 - c i := by linarith only [csum, cj, ck]
  have cj1 : 0 < 1 - c j := by linarith only [csum, ci, ck]
  have ck1 : 0 < 1 - c k := by linarith only [csum, ci, cj]
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (q i i + q i k - 1) / q i k := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = q k k / q k i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q j j / (q j i + q j k - 1) := ⟨_, rfl⟩
  have jik0 : 0 < q j i + q j k - 1 := by linarith only [jik]
  have eα : c i * (1 - v + u) = u := by
    have e : 1 - v + u = (q i i + q i j + q i k - 1) / q i k := by rw [hv, hu]; field_simp; ring
    rw [e, hu, cv, eRi]; field_simp
  have eZ : Z * (1 - c j) = c j := by
    have e : 1 - c j = (q j i + q j k - 1) / (q j i + q j j + q j k - 1) := by
      rw [cv, eRj, one_sub_div Rj.ne']; congr 1; ring
    rw [e, hZ, cv, eRj, div_mul_div_cancel₀ jik0.ne']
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
  have ex : X = 1 - v + u - p := by rw [hX, hv, hu, hp]; field_simp; ring
  have X0 : 0 < X := hX ▸ div_pos qij qik
  have g0 : 0 < g := hg ▸ div_pos (sub_pos.2 (S.below k i hik.symm)) qkk
  have t0 : 0 ≤ t := ht ▸ (div_pos (N.pos k j) qkk).le
  have o0 : 0 < o := ho ▸ div_pos qkk qki
  have Q0 : 0 ≤ Q := hQ ▸ div_nonneg (by linarith only [Pkj]) qki.le
  rw [← hQ, ← hZ] at QZ
  rw [← hp, ← hu, ← hg, ← ho] at D0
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
      have e : p / X * q i j = q i i + q i k - 1 := by rw [hp, hX]; field_simp
      exact e.ge) ci1 (by linarith only [ck1])
  have eA : c i / (1 - c i) * (1 - v) = u := by
    rw [div_mul_eq_mul_div, div_eq_iff ci1.ne']; linear_combination eα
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
  -- in the numbers of the tip
  have a0 := S.acute hN i j hij
  have b0 := S.acute hN i k hik
  have d0 := S.acute hN j k hjk
  have JJ0 : 0 < ⟪P x j, P x j⟫ := real_inner_self_pos.2 (S.edge_ne j)
  obtain ⟨II, hII⟩ : ∃ s, s = ⟪P x i, P x i⟫ := ⟨_, rfl⟩
  obtain ⟨JJ, hJJ⟩ : ∃ s, s = ⟪P x j, P x j⟫ := ⟨_, rfl⟩
  obtain ⟨KK, hKK⟩ : ∃ s, s = ⟪P x k, P x k⟫ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ s, s = -⟪P x i, P x j⟫ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ s, s = -⟪P x i, P x k⟫ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ s, s = -⟪P x j, P x k⟫ := ⟨_, rfl⟩
  have ij' : ⟪P x i, P x j⟫ = -a := by rw [ha, neg_neg]
  have ik' : ⟪P x i, P x k⟫ = -b := by rw [hb, neg_neg]
  have jk' : ⟪P x j, P x k⟫ = -d := by rw [hd, neg_neg]
  have a1 : 0 ≤ a := by linarith only [ha, a0]
  have b1 : 0 ≤ b := by linarith only [hb, b0]
  have d1 : 0 ≤ d := by linarith only [hd, d0]
  have n0 : 0 < JJ + d := add_pos_of_pos_of_nonneg (hJJ ▸ JJ0) d1
  have ji' : ⟪P x j, P x i⟫ = -a := by rw [real_inner_comm, ij']
  have ki' : ⟪P x k, P x i⟫ = -b := by rw [real_inner_comm, ik']
  have kj' : ⟪P x k, P x j⟫ = -d := by rw [real_inner_comm, jk']
  simp only [inner_add_right, inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    ij', ik', jk', ji', ki', kj', ← hII, ← hJJ, ← hKK, neg_neg] at vI vJ V0 Rk Rd Rx
  have viewI : 0 ≤ -c i * (b + II) + c j * (a - d) + (1 - c i - c j) * (KK + b) := by linear_combination vI
  have viewJ : 0 ≤ c i * (a - b) - c j * (JJ + d) + (1 - c i - c j) * (KK + d) := by linear_combination vJ
  have Ak : 0 ≤ c k / (1 - c k) := div_nonneg ck.le ck1.le
  have Ai : 0 ≤ c i / (1 - c i) := div_nonneg ci.le ci1.le
  have haQ : a ≤ Q * (JJ + d) := by
    have h1 := mul_nonneg Ak (add_nonneg b1 (mul_nonneg Q0 d1))
    have h2 := mul_nonneg Q0 d1
    linear_combination Rk + h1 + h2
  have hdP : d ≤ (u - v) * (JJ + d) := by
    have h1 := mul_nonneg Ai (add_nonneg b1 (mul_nonneg (sub_nonneg.2 uv) a1))
    have h2 := mul_nonneg (sub_nonneg.2 uv) d1
    linear_combination Rd + h1 + h2
  have row : X * (u * a + (1 - v) * d) ≤ p * ((1 - v) * KK - u * b) := by
    have h1 := mul_le_mul_of_nonneg_left Rx (mul_nonneg (sub_pos.2 v1).le X0.le)
    have e1 : (1 - v) * X * (d + c i / (1 - c i) * (a + p / X * b)) = X * (u * a + (1 - v) * d) + u * p * b := by
      have k1 : p / X * X = p := div_mul_cancel₀ _ X0.ne'
      linear_combination (X * a + p / X * X * b) * eA + u * b * k1
    have e2 : (1 - v) * X * (p / X * KK) = p * ((1 - v) * KK) := by
      have k1 : p / X * X = p := div_mul_cancel₀ _ X0.ne'
      linear_combination (1 - v) * KK * k1
    linear_combination h1 + e2 - e1
  have view : 0 ≤ g * (u * II + v * a - b) + (1 + t) * (u * a + v * JJ + d) - (KK - u * b + v * d + u * a + v * JJ + d) := by
    linear_combination V0
  have D1 : 1 - p - u * g * o ≤ 1 - p := by
    have := mul_nonneg (mul_nonneg u0.le g0.le) o0.le
    linarith only [this]
  have main := rows_contradiction (x := X) (Z := Z) (D := 1 - p - u * g * o) (t := t) (g := g) ci.le cj.le
    (by linarith only [csum, ck]) eα v0 v1 uv p0 pu ex eZ Q0 QZ D0 D1 g0.le (by linarith only [t0]) a1 b1 d1 n0 viewI viewJ haQ hdP row view
  have eC : (1 - v + u) * (1 - c i - c j) = 1 - v - (1 - v + u) * c j := by linear_combination -eα
  apply main
  rcases shape with shape | small
  · have h := shape u v X p t g o Q (c j) Z (1 - v - (1 - v + u) * c j) hu hv hX hp ht hg ho hQ (by rw [cv, eRj]) hZ rfl
    rw [eC]; exact h
  · rw [← ht, ← hu, ← hQ, ← hg, ← hv, ← hZ] at small
    have C0 : 0 ≤ (1 - v + u) * (1 - c i - c j) := mul_nonneg (by linarith only [v1, u0]) (by linarith only [csum, ck])
    have C1 : (1 - v + u) * (1 - c i - c j) < 1 := by
      have := mul_pos (show 0 < 1 - v + u by linarith only [v1, u0]) cj
      have Z0 : 0 < v + Z := by linarith only [v0, Q0, QZ]
      rcases v0.lt_or_eq with h | h
      · linarith only [this, eC, h]
      · linarith only [this, eC, h]
    have I1 := first_bound_lt_one u0.le v0 C0 C1 Q0 QZ
    have vZ : 0 < v + Z := by linarith only [v0, Q0, QZ]
    have h1 : (1 + t) * min ((v + (1 - v) * p / X * Z) / (v + Z)) (min (u * (1 + Q) / (v + Z)) ((1 - c j) / (1 - p - u * g * o)))
        ≤ 1 - g := by
      refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [t0])).trans ?_
      rw [mul_div_assoc', div_le_iff₀ vZ]
      linear_combination small
    have h2 := mul_lt_mul_of_pos_left I1 g0
    linarith only [h1, h2]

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

theorem _root_.MinimalityExtra.locallyRupertForAViewAtAWrongSignAndAShapeInequality : LocallyRupertForAViewAtAWrongSignAndAShapeInequality := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side V shape
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  exact view_contra S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side)
    (by rw [Q_sub_P, Q_sub_P]; exact V) (.inl shape)

theorem _root_.MinimalityExtra.locallyRupertForAShapeInequalityAtAWrongSign : LocallyRupertForAShapeInequalityAtAWrongSign := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side other shape
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  rcases corner S hN (a := i) (o := j) (r := k) hij hik hjk (le _ ij) with V | V
  · exact view_contra S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side) V (.inl shape)
  · have e : TwoShears.Q x i - TwoShears.Q x k = ![x 3, x 4, x 5] i - ![x 3, x 4, x 5] k := by
      unfold TwoShears.Q; rw [sub_sub_sub_cancel_right]
    rw [Q_sub_P, e] at V
    exact not_lt.2 V other

theorem _root_.MinimalityExtra.locallyRupertForAViewAtAWrongSignAndASmallCoordinate : LocallyRupertForAViewAtAWrongSignAndASmallCoordinate := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side V small
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  exact view_contra S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk) (geM _ ki) (geM _ kj) W hW (side_of side)
    (by rw [Q_sub_P, Q_sub_P]; exact V) (.inr small)

/-! ## The example -/

/-- The solid of the example. -/
noncomputable def shapeExample : Fin 7 → ℝ³ := ![!₂[-5, 3, -1], !₂[-5, 6, -6], !₂[5, 0, 4], !₂[-1/2, 6, -2], !₂[-7/4, 27/5, 0], !₂[-23/4, 147/20, -13/4], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def shapeExampleq : Fin 3 → Fin 3 → ℝ := ![![1/10, 19/20, 19/20], ![4/5, 1/2, 19/20], ![19/20, 3/4, 11/20]]

/-- Its normals of the faces with one of `x 0`, `x 1`, `x 2`. -/
noncomputable def shapeExampleG : Fin 3 → ℝ³ := ![!₂[-39/4, 105/16, 255/16], !₂[27/5, 123/8, -243/40], !₂[42/5, 37/2, 54/5]]

/-- Its normal of the face `x 3`, `x 4`, `x 5`. -/
noncomputable def shapeExampleW : ℝ³ := !₂[39/20, 193/16, 387/80]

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

  · refine ⟨!₂[24, -10, -30], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[-12, -15, 15], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[-12, -25, -15], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[24, -5, -27], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[-15, 25/4, 135/4], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [shapeExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

  · refine ⟨!₂[-15, -15/4, -9/4], fun i hi j => ?_⟩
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

/-- The left side of the shape inequality of the example is `5080 / 14801`, so the inequality holds. -/
theorem shapeExample_shape : ShapeInequalityForTheViewAtAWrongSign shapeExampleq 0 1 2 := by
  intro u v x p t g o Q β Z C hu hv hx hp ht hg ho hQ hβ hZ hC
  simp [shapeExampleq] at hu hv hx hp ht hg ho hQ hβ hZ
  norm_num at hu hv hx hp ht hg ho hQ hβ hZ
  subst hC hu hv hx hp ht hg ho hQ hβ hZ
  norm_num [min_def, max_def]

/-- `ShapeInequalityForTwoViews` fails for the example. -/
example : ¬ ShapeInequalityForTwoViews shapeExampleq 0 1 2 := by
  intro h
  have := h _ (fun _ => rfl)
  simp [shapeExampleq, Fin.sum_univ_three] at this
  norm_num at this

/-- All hypotheses of `LocallyRupertForAViewAtAWrongSignAndAShapeInequality` hold, with `i = 0`, `j = 1`, `k = 2`. -/
example : IsLocallyRupert (Finset.univ.image shapeExample) := by
  refine locallyRupertForAViewAtAWrongSignAndAShapeInequality shapeExample shapeExampleq shapeExample_faces shapeExample_coordinates
    shapeExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ _ _ (shapeExample_normals 0) (shapeExample_normals 1)
    (shapeExample_normals 2) shapeExample_far ?_ ?_ ?_ ?_ ?_ ?_ ?_ shapeExample_shape
  all_goals simp [shapeExample, shapeExampleG, shapeExampleW, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- They also satisfy the hypotheses of `LocallyRupertForAShapeInequalityAtAWrongSign`. -/
example : IsLocallyRupert (Finset.univ.image shapeExample) := by
  refine locallyRupertForAShapeInequalityAtAWrongSign shapeExample shapeExampleq shapeExample_faces shapeExample_coordinates
    shapeExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ _ _ (shapeExample_normals 0) (shapeExample_normals 1)
    (shapeExample_normals 2) shapeExample_far ?_ ?_ ?_ ?_ ?_ ?_ ?_ shapeExample_shape
  all_goals simp [shapeExample, shapeExampleG, shapeExampleW, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end OneWrongSignShapeBound

end MinimalityExtra
