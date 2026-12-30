module

public import Mathlib

/-!
# Bipyramids over a pentagon with a face below an apex: the inequalities

The nine numbers of a bipyramid over a pentagon, `H = -q ≤ 0` and `s` for the face `016`. No geometry here.
The view `p - h e + η g` in the planes of the faces `045` and `125` is given by `k (h - 1) = (1 - J - c) η` and
`(b f - d m) + ((a-1) f - m (1-i)) h + (b (1-i) - d (a-1)) η = 0`.

- `View.hidden046`, `View.hidden126`, `View.hidden235`, `View.below`, `View.turn`: the signs at this view.
- `View.first`, `View.second`: the two bounds for the translated view.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.NonpositiveHeight

/-- The numbers of the shape: `q = -H ≥ 0` and `s = s₀`; `hk`, `hf` are the equations of the face `016`. -/
structure Shape (a b m i d f J c k q s : ℝ) : Prop where
  i0 : 0 < i
  iJ : i < J
  J1 : J < 1
  b0 : 0 < b
  c0 : 0 < c
  d0 : 0 < d
  k0 : 0 < k
  q0 : 0 ≤ q
  s0 : 0 < s
  s1 : s < 1
  hk : k = 1 + J * q - c * s
  hf : f = 1 + i * q + d * s
  di : d < i * b
  P0 : d * m < b * f
  narrow : b * s + q ≤ m
  delta : b * (J + c + k - 1) < c * (a - 1 + b - m)
  low : J * (f - d) ≤ (1 - i) * (1 - c - k)

section

variable {a b m i d f J c k q s : ℝ}

theorem Shape.J0 (W : Shape a b m i d f J c k q s) : 0 < J := W.i0.trans W.iJ
theorem Shape.j0 (W : Shape a b m i d f J c k q s) : 0 < 1 - i := by linarith [W.iJ, W.J1]
theorem Shape.z0 (W : Shape a b m i d f J c k q s) : 0 < 1 - s := sub_pos.2 W.s1

/-- `c + k - 1 = c (1 - s) + J q`. -/
theorem Shape.ck (W : Shape a b m i d f J c k q s) : 0 < c + k - 1 := by
  have e : c + k - 1 = c * (1 - s) + J * q := by rw [W.hk]; ring
  rw [e]; exact add_pos_of_pos_of_nonneg (mul_pos W.c0 W.z0) (mul_nonneg W.J0.le W.q0)

/-- The slack of `low`. -/
theorem Shape.slack (W : Shape a b m i d f J c k q s) : 0 ≤ J * (d - f) - (1 - i) * (c + k - 1) := by linarith [W.low]

theorem Shape.fd (W : Shape a b m i d f J c k q s) : 0 < d - f :=
  pos_of_mul_pos_right (a := J) (by linarith [W.slack, mul_pos W.j0 W.ck]) W.J0.le

theorem Shape.f1 (W : Shape a b m i d f J c k q s) : 1 < f := by
  rw [W.hf]; linarith [mul_nonneg W.i0.le W.q0, mul_pos W.d0 W.s0]

theorem Shape.sum0 (W : Shape a b m i d f J c k q s) : 0 < J + c + k - 1 := by linarith [W.ck, W.J0]

/-- A lower bound for `a - 1`. -/
theorem Shape.a_big (W : Shape a b m i d f J c k q s) : c * q + b * (J * (1 + q)) < c * (a - 1) := by
  have h1 := mul_le_mul_of_nonneg_left W.narrow W.c0.le
  have h2 := W.delta
  have e : b * (J + c + k - 1) = b * (J * (1 + q)) + c * b - c * (b * s) := by rw [W.hk]; ring
  linarith

theorem Shape.a1 (W : Shape a b m i d f J c k q s) : 0 < a - 1 := by
  refine pos_of_mul_pos_right (a := c) ?_ W.c0.le
  have := mul_pos W.b0 (mul_pos W.J0 (show 0 < 1 + q by linarith [W.q0]))
  linarith [W.a_big, mul_nonneg W.c0.le W.q0]

/-- A lower bound for `J d`. -/
theorem Shape.Jd (W : Shape a b m i d f J c k q s) : (1 - i) * (c * (1 - s)) + J * (1 + q) ≤ J * d * (1 - s) := by
  have h := W.slack
  have e : J * (d - f) - (1 - i) * (c + k - 1) = J * d * (1 - s) - ((1 - i) * (c * (1 - s)) + J * (1 + q)) := by rw [W.hk, W.hf]; ring
  linarith

theorem Shape.cj (W : Shape a b m i d f J c k q s) : c * (1 - i) < J * d := by
  have h := W.Jd
  have h2 : 0 < J * (1 + q) := mul_pos W.J0 (by linarith [W.q0])
  have : 0 < (J * d - c * (1 - i)) * (1 - s) := by linarith
  exact sub_pos.1 (pos_of_mul_pos_left this W.z0.le)

/-- The face `125` is hidden in the view from `3` to `6`. -/
theorem Shape.K0 (W : Shape a b m i d f J c k q s) : b * (1 - i) - d * (a - 1) < 0 := by
  have h1 := mul_lt_mul_of_pos_left W.a_big W.d0
  have h2 := mul_lt_mul_of_pos_left W.cj W.b0
  have h3 : 0 ≤ d * (c * q) + d * (b * (J * q)) := add_nonneg (mul_nonneg W.d0.le (mul_nonneg W.c0.le W.q0)) (mul_nonneg W.d0.le (mul_nonneg W.b0.le (mul_nonneg W.J0.le W.q0)))
  have h9 := mul_pos (mul_pos W.d0 W.b0) W.J0
  have : 0 < c * (d * (a - 1) - b * (1 - i)) := by linarith
  linarith [pos_of_mul_pos_right this W.c0.le]

/-- `u < 0`. -/
theorem Shape.u0 (W : Shape a b m i d f J c k q s) : 0 < (a - 1) * f - m * (1 - i) := by
  refine pos_of_mul_pos_right (a := d) ?_ W.d0.le
  have h1 := mul_lt_mul_of_pos_left W.P0 W.j0
  have h2 := mul_pos (show 0 < f by linarith [W.f1]) (sub_pos.2 W.K0)
  linarith

/-- `G < u`. -/
theorem Shape.Gu (W : Shape a b m i d f J c k q s) : (1 - i) * (b - m) < (a - 1) * (d - f) := by
  have h1 := mul_lt_mul_of_pos_right W.a_big W.fd
  have h2 := mul_le_mul_of_nonneg_left W.slack W.b0.le
  have h3 := mul_le_mul_of_nonneg_left W.narrow (mul_nonneg W.c0.le W.j0.le)
  have e : b * ((1 - i) * (c + k - 1)) = (1 - i) * (c * (b * (1 - s))) + b * (1 - i) * (J * q) := by rw [W.hk]; ring
  have h4 : 0 ≤ b * (1 - i) * (J * q) := mul_nonneg (mul_pos W.b0 W.j0).le (mul_nonneg W.J0.le W.q0)
  have h5 : 0 ≤ c * q * (d - f) + b * (J * q) * (d - f) := add_nonneg (mul_nonneg (mul_nonneg W.c0.le W.q0) W.fd.le) (mul_nonneg (mul_nonneg W.b0.le (mul_nonneg W.J0.le W.q0)) W.fd.le)
  have h7 := mul_pos (mul_pos W.b0 W.J0) W.fd
  have h8 := mul_pos (mul_pos W.b0 W.j0) W.J0
  have h6 : 0 ≤ c * (1 - i) * q := mul_nonneg (mul_pos W.c0 W.j0).le W.q0
  have : 0 < c * ((a - 1) * (d - f) - (1 - i) * (b - m)) := by linarith
  linarith [pos_of_mul_pos_right this W.c0.le]

/-- The face `126` is hidden in the view from `3` to `5`, and `v < 0`. -/
theorem Shape.N0 (W : Shape a b m i d f J c k q s) (am : m ≤ a) : b * (1 - f) + d * (m - a) < 0 := by
  linarith [mul_pos W.b0 (sub_pos.2 W.f1), mul_nonneg W.d0.le (sub_nonneg.2 am)]

/-- The denominator of `η`. -/
theorem Shape.Y0 (W : Shape a b m i d f J c k q s) : 0 < -k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i)) := by
  have h1 := mul_pos W.k0 (sub_pos.2 W.Gu)
  have h2 := mul_pos W.sum0 W.u0
  linarith

/-- The numerator of `η`. -/
theorem Shape.X0 (W : Shape a b m i d f J c k q s) : 0 < b * f - d * m + ((a - 1) * f - m * (1 - i)) := by linarith [W.P0, W.u0]

/-- `J η < k`. -/
theorem Shape.XY (W : Shape a b m i d f J c k q s) :
    J * (b * f - d * m + ((a - 1) * f - m * (1 - i))) < -k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i)) := by
  have co : 0 < (c - 1) * (f - 1 + i) + (J + k) * d := by
    linarith [mul_pos W.ck (show 0 < f - 1 + i by linarith [W.f1, W.i0]), mul_pos W.k0 (show 0 < d - f + (1 - i) by linarith [W.fd, W.j0]), mul_pos W.J0 W.d0]
  have co' : 0 < (c - 1) * f + k * d := by linarith [mul_pos W.ck (show 0 < f by linarith [W.f1]), mul_pos W.k0 W.fd]
  have h1 := mul_pos (sub_pos.2 W.delta) co'
  have h2 := mul_nonneg (mul_nonneg W.c0.le (sub_nonneg.2 W.narrow)) co.le
  have h3 := mul_nonneg W.b0.le W.slack
  have h4 := mul_nonneg (mul_nonneg W.b0.le (mul_nonneg W.J0.le W.q0)) co.le
  have h5 := mul_nonneg (mul_nonneg W.c0.le W.q0) co.le
  have e : c * ((-k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i))) - J * (b * f - d * m + ((a - 1) * f - m * (1 - i)))) =
      (c * (a - 1 + b - m) - b * (J + c + k - 1)) * ((c - 1) * f + k * d) + c * (m - (b * s + q)) * ((c - 1) * (f - 1 + i) + (J + k) * d) +
        b * (J * (d - f) - (1 - i) * (c + k - 1)) + b * (J * q) * ((c - 1) * (f - 1 + i) + (J + k) * d) + c * q * ((c - 1) * (f - 1 + i) + (J + k) * d) := by
    rw [W.hk, W.hf]; ring
  have : 0 < c * ((-k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i))) - J * (b * f - d * m + ((a - 1) * f - m * (1 - i)))) := by
    rw [e]; linarith
  exact sub_pos.1 (pos_of_mul_pos_right this W.c0.le)

/-- `(1 - i) (1 - k) + J q ≤ J (f - 1)`. -/
theorem Shape.f_big (W : Shape a b m i d f J c k q s) : (1 - i) * (1 - k) + J * q ≤ J * (f - 1) := by
  have h := mul_le_mul_of_nonneg_left W.Jd W.s0.le
  have e1 : J * (f - 1) * (1 - s) = s * (J * d * (1 - s)) + J * (i * q) * (1 - s) := by rw [W.hf]; ring
  have e2 : ((1 - i) * (1 - k) + J * q) * (1 - s) + s * (J * (1 + q)) = s * ((1 - i) * (c * (1 - s)) + J * (1 + q)) + J * (i * q) * (1 - s) := by rw [W.hk]; ring
  have h2 : 0 < s * (J * (1 + q)) := mul_pos W.s0 (mul_pos W.J0 (by linarith [W.q0]))
  have : 0 < (J * (f - 1) - ((1 - i) * (1 - k) + J * q)) * (1 - s) := by linarith
  linarith [pos_of_mul_pos_left this W.z0.le]

/-- `J (k (d - i) + (J + c - 1) (f - 1)) ≥ (1 - i) (J + c + k - 1)`. -/
theorem Shape.coef (W : Shape a b m i d f J c k q s) : (1 - i) * (J + c + k - 1) ≤ J * (k * (d - i) + (J + c - 1) * (f - 1)) := by
  have h1 := mul_nonneg W.k0.le W.slack
  have h2 := mul_le_mul_of_nonneg_left W.f_big W.sum0.le
  have h3 := mul_nonneg W.sum0.le (mul_nonneg W.J0.le W.q0)
  linarith

/-- In the plane of the faces: the face `045` has a smaller value at `1` than at `2`; the case `1 ≤ J + c`. -/
theorem Shape.order_of_ge (W : Shape a b m i d f J c k q s) (h : 1 ≤ J + c) : a * (k * (i - d) + f * (1 - J - c)) < (1 - b) * k + m * (1 - J - c) := by
  have S0 := W.sum0
  have c1 := W.coef
  have e0 : 0 < k * (d - i) + (J + c - 1) * (f - 1) :=
    pos_of_mul_pos_right (a := J) (by linarith [mul_pos W.j0 S0]) W.J0.le
  have h1 := mul_lt_mul_of_pos_right W.a_big e0
  have h2 := mul_le_mul_of_nonneg_left c1 W.b0.le
  have h3 := mul_pos (mul_pos W.b0 (sub_pos.2 W.iJ)) S0
  have h4 := mul_nonneg (mul_nonneg W.c0.le W.q0) e0.le
  have h5 := mul_nonneg (mul_nonneg W.b0.le (mul_nonneg W.J0.le W.q0)) e0.le
  have h6 := mul_pos W.c0 e0
  have h7 := mul_pos W.c0 S0
  have h8 := mul_nonneg (sub_nonneg.2 h) (sub_pos.2 W.delta).le
  have e : c * ((1 - b) * k + m * (1 - J - c) - a * (k * (i - d) + f * (1 - J - c))) =
      c * a * (k * (d - i) + (J + c - 1) * (f - 1)) + c * (J + c + k - 1) - b * (1 - J) * (J + c + k - 1) + (J + c - 1) * (c * (a - 1 + b - m) - b * (J + c + k - 1)) := by ring
  have : 0 < c * ((1 - b) * k + m * (1 - J - c) - a * (k * (i - d) + f * (1 - J - c))) := by rw [e]; linarith
  exact sub_pos.1 (pos_of_mul_pos_right this W.c0.le)

/-- The same in the case `J + c < 1`. -/
theorem Shape.order_of_lt (W : Shape a b m i d f J c k q s) (h : J + c < 1) : a * (k * (i - d) + f * (1 - J - c)) < (1 - b) * k + m * (1 - J - c) := by
  have w0 : 0 < 1 - J - c := by linarith
  have S0 := W.sum0
  have k1 : 0 ≤ c * s - (1 - k) := by have := W.hk; linarith [mul_nonneg W.J0.le W.q0]
  have A1 : J * (J + c + k - 1 - k) + (1 - i) * (J + c + k - 1) ≤ J * (k * (d - i) - f * (1 - J - c)) := by linarith [W.coef]
  have A2 : 0 ≤ J * (k * (d - i) - f * (1 - J - c)) - (J + c + k - 1 - J * k) := by
    linarith [mul_nonneg (sub_nonneg.2 W.iJ.le) S0.le]
  have A3 : 0 < J + c + k - 1 - J * k := by
    have h1 := mul_pos W.c0 W.z0
    have h2 := mul_nonneg W.J0.le k1
    have h3 := mul_pos (mul_pos W.J0 W.c0) W.s0
    have h4 := mul_pos (sub_pos.2 W.J1) (mul_pos W.c0 W.z0)
    have h5 := mul_nonneg (sub_pos.2 W.J1).le k1
    linarith
  have A0 : 0 < k * (d - i) - f * (1 - J - c) := pos_of_mul_pos_right (a := J) (by linarith) W.J0.le
  have h1 := mul_lt_mul_of_pos_right W.a_big A0
  have h2 := mul_nonneg W.b0.le A2
  have h3 := mul_le_mul_of_nonneg_left W.narrow (mul_pos W.c0 w0).le
  have h4 := mul_nonneg (mul_nonneg W.c0.le W.q0) A0.le
  have h5 := mul_nonneg (mul_nonneg W.b0.le (mul_nonneg W.J0.le W.q0)) A0.le
  have h6 := mul_nonneg (mul_pos W.c0 w0).le W.q0
  have h7 := mul_pos W.c0 W.k0
  have h8 := mul_pos W.c0 A0
  have e : b * (J + c + k - 1 - J * k) + c * (1 - J - c) * (b * s) - c * (b * k) = b * (J * q * (1 - J - c)) := by rw [W.hk]; ring
  have h9 := mul_nonneg W.b0.le (mul_nonneg (mul_nonneg W.J0.le W.q0) w0.le)
  have : 0 < c * ((1 - b) * k + m * (1 - J - c) - a * (k * (i - d) + f * (1 - J - c))) := by linarith
  exact sub_pos.1 (pos_of_mul_pos_right this W.c0.le)

theorem Shape.order (W : Shape a b m i d f J c k q s) : a * (k * (i - d) + f * (1 - J - c)) < (1 - b) * k + m * (1 - J - c) :=
  (le_or_gt 1 (J + c)).elim W.order_of_ge W.order_of_lt

end

/-- The view `p - h e + η g` in the planes of the faces `045` and `125`. -/
structure View (a b m i d f J c k h η : ℝ) : Prop where
  r1 : k * (h - 1) = (1 - J - c) * η
  r2 : b * f - d * m + ((a - 1) * f - m * (1 - i)) * h + (b * (1 - i) - d * (a - 1)) * η = 0

section

variable {a b m i d f J c k q s h η : ℝ}

theorem Shape.exists_view (W : Shape a b m i d f J c k q s) : ∃ h η, View a b m i d f J c k h η := by
  have Y := W.Y0.ne'
  have k0 := W.k0.ne'
  refine ⟨1 + (1 - J - c) / k * (k * (b * f - d * m + ((a - 1) * f - m * (1 - i))) / (-k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i)))),
    k * (b * f - d * m + ((a - 1) * f - m * (1 - i))) / (-k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i))), ?_, ?_⟩
  · field_simp; ring
  · generalize hY : -k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i)) = Y0 at *
    field_simp
    linear_combination (b * f - d * m + ((a - 1) * f - m * (1 - i))) * (-hY)

/-- The formula for `η`. -/
theorem View.formula (V : View a b m i d f J c k h η) :
    η * (-k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i))) = k * (b * f - d * m + ((a - 1) * f - m * (1 - i))) := by
  linear_combination -k * V.r2 + ((a - 1) * f - m * (1 - i)) * V.r1

theorem View.eta0 (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : 0 < η :=
  pos_of_mul_pos_left (V.formula ▸ mul_pos W.k0 W.X0) W.Y0.le

theorem View.eta_lt (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : J * η < k := by
  have h1 := mul_lt_mul_of_pos_left W.XY (V.eta0 W)
  rw [V.formula] at h1
  have : 0 < (k - J * η) * (b * f - d * m + ((a - 1) * f - m * (1 - i))) := by linarith
  exact sub_pos.1 (pos_of_mul_pos_left this W.X0.le)

/-- `1 - h + η > 0`. -/
theorem View.front (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : k * (1 - h + η) = (J + c + k - 1) * η ∧ 0 < 1 - h + η := by
  have e : k * (1 - h + η) = (J + c + k - 1) * η := by linear_combination -V.r1
  exact ⟨e, pos_of_mul_pos_right (e ▸ mul_pos W.sum0 (V.eta0 W)) W.k0.le⟩

/-- The face `046` is hidden. -/
theorem View.hidden046 (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : k * (1 - c - k - J * h + J * η) = -((J + c + k - 1) * (k - J * η)) ∧ 1 - c - k - J * h + J * η < 0 := by
  have e : k * (1 - c - k - J * h + J * η) = -((J + c + k - 1) * (k - J * η)) := by linear_combination -J * V.r1
  have h1 := mul_pos W.sum0 (sub_pos.2 (V.eta_lt W))
  exact ⟨e, neg_of_mul_neg_right (b := 1 - c - k - J * h + J * η) (a := k) (by linarith) W.k0.le⟩

/-- The face `126` is hidden. -/
theorem View.hidden126 (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) :
    b * (1 - f) + d * (m - a) - (1 - f + i * (m - a)) * h + (i * b - d) * η < 0 := by
  have X := W.X0
  have h1 : 0 < (i * b - d - (b * (1 - f) + d * (m - a))) * ((1 - b) * k + m * (1 - J - c) - a * (k * (i - d) + f * (1 - J - c))) * η :=
    mul_pos (mul_pos (by linarith [W.N0 am, W.di]) (sub_pos.2 W.order)) (V.eta0 W)
  have e : (b * (1 - f) + d * (m - a) - (1 - f + i * (m - a)) * h + (i * b - d) * η) * ((b * f - d * m + ((a - 1) * f - m * (1 - i))) * k) =
      -((i * b - d - (b * (1 - f) + d * (m - a))) * ((1 - b) * k + m * (1 - J - c) - a * (k * (i - d) + f * (1 - J - c))) * η) := by
    linear_combination (-(1 - f + i * (m - a)) * (b * f - d * m) - (b * (1 - f) + d * (m - a)) * ((a - 1) * f - m * (1 - i))) * V.r1 +
      k * (b * (1 - f) + d * (m - a) - (1 - f + i * (m - a))) * V.r2
  exact neg_of_mul_neg_left (by rw [e]; linarith) (mul_pos X W.k0).le

/-- The face `235` is hidden. -/
theorem View.hidden235 (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : m * h < b * η := by
  have n0 : 0 < a - 1 + b - m := pos_of_mul_pos_right (a := c) (by linarith [W.delta, mul_pos W.b0 W.sum0]) W.c0.le
  have m0 : 0 < m := by linarith [W.narrow, mul_pos W.b0 W.s0, W.q0]
  have h1 : 0 < η * (b * f - d * m) * (a * k - ((1 - b) * k + m * (1 - J - c))) :=
    mul_pos (mul_pos (V.eta0 W) (sub_pos.2 W.P0)) (by linarith [mul_pos n0 W.k0, mul_pos m0 W.sum0])
  have e : (b * η - m * h) * ((b * f - d * m + ((a - 1) * f - m * (1 - i))) * k) = η * (b * f - d * m) * (a * k - ((1 - b) * k + m * (1 - J - c))) := by
    linear_combination -m * (b * f - d * m) * V.r1 - m * k * V.r2
  exact sub_pos.1 (pos_of_mul_pos_left (e ▸ h1) (mul_pos W.X0 W.k0).le)

/-- The turn at the vertex `2`. -/
theorem View.turn (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) : 0 < b * f - d * m - (i * b - d) * η - (f - i * m) * h := by
  have h1 := mul_pos (mul_pos (sub_pos.2 W.order) (sub_pos.2 W.P0)) (V.eta0 W)
  have e : (b * f - d * m - (i * b - d) * η - (f - i * m) * h) * ((b * f - d * m + ((a - 1) * f - m * (1 - i))) * k) =
      ((1 - b) * k + m * (1 - J - c) - a * (k * (i - d) + f * (1 - J - c))) * (b * f - d * m) * η := by
    linear_combination (b * f - d * m) * (i * m - f - ((a - 1) * f - m * (1 - i))) * V.r1 + k * (b * f - d * m - f + i * m) * V.r2
  exact pos_of_mul_pos_left (e ▸ h1) (mul_pos W.X0 W.k0).le

/-! ### The translated view -/

/-- `0 < s₁ < s₀`, for the number `s₁` of the face `015`. -/
theorem Shape.s1_mem (W : Shape a b m i d f J c k q s) (Jk : J + k < 1) {s1 : ℝ} (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) :
    0 < s1 ∧ s1 < s := by
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos W.c0 W.j0) (mul_pos W.d0 (sub_pos.2 W.J1))
  constructor
  · refine pos_of_mul_pos_left (b := c * (1 - i) + d * (1 - J)) ?_ D0.le
    rw [es]
    linarith [mul_pos W.j0 (sub_pos.2 Jk), mul_pos (sub_pos.2 W.J1) (sub_pos.2 W.f1), mul_pos W.i0 (sub_pos.2 W.J1)]
  · refine sub_pos.1 (pos_of_mul_pos_left (b := c * (1 - i) + d * (1 - J)) ?_ D0.le)
    have e : (s - s1) * (c * (1 - i) + d * (1 - J)) = (1 + q) * (J - i) := by rw [sub_mul, es, W.hk, W.hf]; ring
    rw [e]; exact mul_pos (by linarith [W.q0]) (sub_pos.2 W.iJ)

/-- The slack of `low` against `J + c + k - 1`: this gives the point on the side `01`. -/
theorem Shape.slack_le (W : Shape a b m i d f J c k q s) : (J * (d - f) - (1 - i) * (c + k - 1)) * c ≤ d * (J + c + k - 1) := by
  have h1 := mul_pos (mul_pos W.j0 W.ck) W.c0
  have h2 := mul_pos (mul_pos W.J0 (show 0 < f by linarith [W.f1])) W.c0
  have h3 := mul_pos W.d0 (show 0 < J + c + k - 1 - J * c by
    have e : J + c + k - 1 - J * c = J * (1 - c) + (c + k - 1) := by ring
    rw [e]
    rcases le_or_gt c 1 with h | h
    · linarith [mul_nonneg W.J0.le (sub_nonneg.2 h), W.ck]
    · linarith [mul_pos (sub_pos.2 W.J1) (sub_pos.2 h), W.k0, W.J0])
  linarith

/-- The upper bound for `r = k / η - J`, from `m ≤ a` and the wide angle. -/
theorem View.r_lt (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) (wide : 1 + m < a * (i + f - d) + b) {r : ℝ} (hr : (r + J) * η = k) :
    (r * (1 - i + d - f) + (J * (d - f) - (1 - i) * (c + k - 1))) * (f - 1) < i * (k * (1 - i + d - f) + f * (J + c + k - 1)) := by
  have η0 := V.eta0 W
  have a0 : 0 < a := by linarith [W.a1]
  have f1 := W.f1
  have r0 : 0 < r := pos_of_mul_pos_left (a := r) (b := η) (by linarith [V.eta_lt W]) η0.le
  have M0 : 0 < 1 - i + d - f := by linarith [W.fd, W.j0]
  have S0 := W.sum0
  have t0 := W.slack
  -- `r X = Y - J X`
  have rX : r * (b * f - d * m + ((a - 1) * f - m * (1 - i))) =
      -k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i)) - J * (b * f - d * m + ((a - 1) * f - m * (1 - i))) := by
    refine mul_right_cancel₀ η0.ne' ?_
    linear_combination (b * f - d * m + ((a - 1) * f - m * (1 - i))) * hr - V.formula
  have eX : b * f - d * m + ((a - 1) * f - m * (1 - i)) = (1 - i + d - f) * (a * f - m) + f * (a * (i + f - d) + b - (1 + m)) := by ring
  have eY : -k * (b * (1 - i) - d * (a - 1)) - (1 - J - c) * ((a - 1) * f - m * (1 - i)) - J * (b * f - d * m + ((a - 1) * f - m * (1 - i))) =
      (i * a - 1) * (k * (1 - i + d - f) + f * (J + c + k - 1)) - (J * (d - f) - (1 - i) * (c + k - 1)) * (a * f - m) -
        (a * (i + f - d) + b - (1 + m)) * ((1 - i) * k + J * f) := by ring
  rw [eY, eX] at rX
  have om : 0 < a * (i + f - d) + b - (1 + m) := by linarith
  have h1 : 0 < r * (f * (a * (i + f - d) + b - (1 + m))) := mul_pos r0 (mul_pos (by linarith) om)
  have h2 : 0 < (a * (i + f - d) + b - (1 + m)) * ((1 - i) * k + J * f) := mul_pos om (add_pos (mul_pos W.j0 W.k0) (mul_pos W.J0 (by linarith)))
  have h3 : 0 < k * (1 - i + d - f) + f * (J + c + k - 1) := add_pos (mul_pos W.k0 M0) (mul_pos (by linarith) S0)
  have h4 : 0 ≤ (r * (1 - i + d - f) + (J * (d - f) - (1 - i) * (c + k - 1))) * (a - m) := mul_nonneg (add_nonneg (mul_pos r0 M0).le t0) (sub_nonneg.2 am)
  have : 0 < a * (i * (k * (1 - i + d - f) + f * (J + c + k - 1)) - (r * (1 - i + d - f) + (J * (d - f) - (1 - i) * (c + k - 1))) * (f - 1)) := by linarith
  exact sub_pos.1 (pos_of_mul_pos_right this a0.le)

end

/-! ### The two bounds in the numbers `i`, `J`, `q`, `s`, `c`, `M = 1 - i + d - f`, `r`

`S = J (1 + q) + c (1 - s)`, `t = J M - (1 - i) S ≥ 0`, `E = s M + i (s + q) = (1 - s) (f - 1)`. -/

section

variable {i J q s k S M t r E : ℝ}

/-- The second bound. Here `1 - k > J`. -/
theorem second_bound (i0 : 0 < i) (iJ : i < J) (q0 : 0 ≤ q) (s0 : 0 < s) (s1 : s < 1) (Jk : J + k < 1) (k0 : 0 < k) (S0 : 0 < S) (jM : 1 - i < M)
    (ht : t = J * M - (1 - i) * S) (t0 : 0 ≤ t) (hE : E = s * M + i * (s + q))
    (hr : (r * M + t) * E < i * (1 - s) * (k * M + S) + i * S * E) :
    (1 - i) * M * ((s + q) * r - (1 - s)) ≤ i * (1 + q) * S := by
  have j0 : 0 < 1 - i := by linarith
  have M0 : 0 < M := j0.trans jM
  have z0 : 0 < 1 - s := sub_pos.2 s1
  have J0 : 0 < J := i0.trans iJ
  have e0 : 0 < s + q := by linarith
  have E0 : 0 < E := by rw [hE]; exact add_pos (mul_pos s0 M0) (mul_pos i0 e0)
  -- the number `B`
  have key : 0 ≤ (1 - i) * M * (1 - s) * (s * (M + i - i * k) + i * q * (1 - k)) +
      i * S * (s * (M - (1 - i)) * (1 - s + i * (s + q)) + i * s + i * i * q * q + i * q * (2 - (1 - i) * s) - q * (1 - s)) := by
    have p1 : 0 < s * (M + i - i * k) := mul_pos s0 (by linarith [mul_pos i0 (show 0 < 1 - k by linarith)])
    have p2 : 0 ≤ i * q * (1 - k) := mul_nonneg (mul_nonneg i0.le q0) (by linarith)
    have p3 : 0 < (1 - i) * M * (1 - s) := mul_pos (mul_pos j0 M0) z0
    rcases le_or_gt 0 (s * (M - (1 - i)) * (1 - s + i * (s + q)) + i * s + i * i * q * q + i * q * (2 - (1 - i) * s) - q * (1 - s)) with B | B
    · linarith [mul_nonneg (mul_pos i0 S0).le B, mul_pos p3 (add_pos_of_pos_of_nonneg p1 p2)]
    · have h1 := mul_nonneg_of_nonpos_of_nonpos (show -(i * t) ≤ 0 by linarith [mul_nonneg i0.le t0]) B.le
      have h2 : 0 ≤ i * q * (1 - k - J) := mul_nonneg (mul_nonneg i0.le q0) (by linarith)
      have h3 : 0 ≤ s * (M - (1 - i)) * (1 - s + i * (s + q)) := mul_nonneg (mul_nonneg s0.le (by linarith)) (add_pos z0 (mul_pos i0 e0)).le
      have h4 : 0 < i * (s + i * q * q + q * (i + s)) := by positivity
      have h5 : 0 ≤ s * (M - (1 - i)) * (1 - s + i * (s + q)) + i * s + i * i * q * q + i * q * (2 - (1 - i) * s) - q * (1 - s) + (1 - i) * (1 - i) * (q * (1 - s)) := by linarith
      have h6 := mul_nonneg (mul_pos (mul_pos i0 J0) M0).le h5
      have h7 : 0 ≤ (1 - i) * ((1 - i) * M * (1 - s)) * (s * (M + i - i * k) + i * q * (1 - k - J)) := mul_nonneg (mul_pos j0 p3).le (add_nonneg p1.le h2)
      rw [ht] at h1
      refine nonneg_of_mul_nonneg_right (a := 1 - i) ?_ j0
      linarith
  have h1 := mul_lt_mul_of_pos_left hr (mul_pos j0 e0)
  have h2 := mul_nonneg (mul_pos (mul_pos j0 e0) E0).le t0
  have : 0 < (i * (1 + q) * S - (1 - i) * M * ((s + q) * r - (1 - s))) * E := by
    have e : ((1 - i) * M * (1 - s) + i * (1 + q) * S) * E - (1 - i) * (s + q) * (i * (1 - s) * (k * M + S) + i * S * E) =
        (1 - i) * M * (1 - s) * (s * (M + i - i * k) + i * q * (1 - k)) +
          i * S * (s * (M - (1 - i)) * (1 - s + i * (s + q)) + i * s + i * i * q * q + i * q * (2 - (1 - i) * s) - q * (1 - s)) := by rw [hE]; ring
    linarith
  exact (sub_pos.1 (pos_of_mul_pos_left this E0.le)).le

/-- The first bound. It needs the sign `(s + q) r > 1 - s`: the face `016` is hidden in the view. -/
theorem first_bound {c : ℝ} (i0 : 0 < i) (iJ : i < J) (q0 : 0 ≤ q) (s0 : 0 < s) (s1 : s < 1) (Jk : J + k < 1) (k0 : 0 < k) (c0 : 0 < c)
    (hk : k = 1 + J * q - c * s) (hS : S = J * (1 + q) + c * (1 - s)) (M0 : 0 < M)
    (ht : t = J * M - (1 - i) * S) (t0 : 0 ≤ t) (hE : E = s * M + i * (s + q))
    (hr : (r * M + t) * E < i * (1 - s) * (k * M + S) + i * S * E) (side : 1 - s < (s + q) * r) :
    s * (1 - i) * M * r < J * i * (1 + q) := by
  have j0 : 0 < 1 - i := by linarith
  have z0 : 0 < 1 - s := sub_pos.2 s1
  have J0 : 0 < J := i0.trans iJ
  have e0 : 0 < s + q := by linarith
  have S0 : 0 < S := by rw [hS]; positivity
  have E0 : 0 < E := by rw [hE]; exact add_pos (mul_pos s0 M0) (mul_pos i0 e0)
  -- the value at `t = 0`: `M₀ = (1 - i) S / J`
  obtain ⟨F, hF⟩ : ∃ F, F = s * (1 - i) * S + J * i * (s + q) := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u * F = i * (1 - s) * (k * (1 - i) * S + J * S) + i * S * F := ⟨_, div_mul_cancel₀ _ F0.ne'⟩
  have rF : i * (1 - s) * k ≤ F := by
    have h1 : 0 ≤ (1 - i) * (s * J * (1 + q)) + (1 - i) * ((1 - s) * (J * q)) := by positivity
    have h2 : 0 ≤ (1 - s) * (1 - i - k) := mul_nonneg z0.le (by linarith)
    have h3 : 0 < J * i * (s + q) := by positivity
    have e : s * (1 - i) * S = (1 - i) * (s * J * (1 + q)) + (1 - i) * ((1 - s) * (J * q)) + (1 - i) * (1 - s) * (1 - k) := by rw [hS, hk]; ring
    rw [hF, e]; linarith
  have le : r * M ≤ u := by
    by_contra! q'
    have h1 := mul_lt_mul_of_pos_right q' (mul_pos E0 F0)
    have h2 := mul_lt_mul_of_pos_right hr F0
    have h3 : t * E * F ≤ i * (1 - s) * t * (k * (i * (s + q)) - s * S) := by
      have e : J * (i * (1 - s) * (k * M + S) * F) - J * (E * (i * (1 - s) * (k * (1 - i) * S + J * S))) = J * (i * (1 - s) * t * (k * (i * (s + q)) - s * S)) := by
        rw [hF, hE, ht]; ring
      have h4 := mul_lt_mul_of_pos_left (show i * (1 - s) * (k * (1 - i) * S + J * S) * E + t * E * F < i * (1 - s) * (k * M + S) * F by
        linarith [congrArg (· * E) hu]) J0
      refine le_of_mul_le_mul_left (a := J) ?_ J0
      linarith
    have h5 : 0 ≤ t * (i * (s + q)) * (F - i * (1 - s) * k) := mul_nonneg (mul_nonneg t0 (mul_pos i0 e0).le) (sub_nonneg.2 rF)
    have h6 : 0 ≤ t * (s * M) * F := by positivity
    have h7 : 0 ≤ i * (1 - s) * t * (s * S) := by positivity
    have h8 : t * E * F = t * (s * M) * F + t * (i * (s + q)) * F := by rw [hE]; ring
    have h9 := mul_lt_mul_of_pos_left (show i * (1 - s) * (k * (1 - i) * S + J * S) * E + t * E * F < i * (1 - s) * (k * M + S) * F by
        linarith [congrArg (· * E) hu]) J0
    have e : J * (i * (1 - s) * (k * M + S) * F) - J * (E * (i * (1 - s) * (k * (1 - i) * S + J * S))) = J * (i * (1 - s) * t * (k * (i * (s + q)) - s * S)) := by
      rw [hF, hE, ht]; ring
    have h10 : 0 < J * (i * (1 - s) * t * (k * (i * (s + q)) - s * S) - t * E * F) := by linarith
    have := pos_of_mul_pos_right h10 J0.le
    linarith
  have ident : S * (J * i * (1 + q) - s * (1 - i) * u) = i * (J * ((s + q) * u) - (1 - s) * ((1 - i) * S)) := by
    have : u * F = S * (i * (J * (1 + q) + (1 - s) * (1 - i))) := by rw [hu, hF, hS, hk]; ring
    rw [hF] at this; linear_combination -this
  have h1 : (1 - s) * M < (s + q) * u := by
    have := mul_lt_mul_of_pos_right side M0
    linarith [mul_le_mul_of_nonneg_left le e0.le]
  have h2 : 0 < J * ((s + q) * u) - (1 - s) * ((1 - i) * S) := by
    have h3 := mul_lt_mul_of_pos_left h1 J0
    have h4 := mul_nonneg z0.le t0
    rw [ht] at h4; linarith
  have h3 : 0 < S * (J * i * (1 + q) - s * (1 - i) * u) := ident ▸ mul_pos i0 h2
  have h4 := pos_of_mul_pos_right h3 S0.le
  linarith [mul_le_mul_of_nonneg_left le (mul_pos s0 j0).le]

end

section

variable {a b m i d f J c k q s h η : ℝ}

/-- `r_lt` in the form of `second_bound` and `first_bound`. -/
theorem View.r_lt' (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) (wide : 1 + m < a * (i + f - d) + b) {r : ℝ} (hr : (r + J) * η = k) :
    (r * (1 - i + d - f) + (J * (d - f) - (1 - i) * (c + k - 1))) * (s * (1 - i + d - f) + i * (s + q)) <
      i * (1 - s) * (k * (1 - i + d - f) + (J + c + k - 1)) + i * (J + c + k - 1) * (s * (1 - i + d - f) + i * (s + q)) := by
  have h1 := mul_lt_mul_of_pos_left (V.r_lt W am wide hr) W.z0
  have e : s * (1 - i + d - f) + i * (s + q) = (1 - s) * (f - 1) := by rw [W.hf]; ring
  rw [e]; linarith

/-- **The two bounds for the translated view.** `s₁` and `R` belong to the face `015`. If the face `016` is hidden in the view, a step `t` slightly larger than
`h - I - η` and `h - (H + η) / s₀` is allowed. -/
theorem View.bounds (V : View a b m i d f J c k h η) (W : Shape a b m i d f J c k q s) (am : m ≤ a) (wide : 1 + m < a * (i + f - d) + b) (Jk : J + k < 1)
    (side : -q - s * h + η < 0) {s1 R : ℝ} (s1s : s1 < s) (hR : (1 - i) * R = f - d * s1) :
    s1 * (1 + d - i - f) * (h - (1 - c - k) / J - η) < (R - 1) * (1 - h + η) ∧ s1 * (1 + d - i - f) * (h - (-q + η) / s) < (R - 1) * (1 - h + η) := by
  have η0 := V.eta0 W
  have J0 := W.J0
  have k0 := W.k0
  have j0 := W.j0
  have s0 := W.s0
  have S0 := W.sum0
  have M0 : 0 < 1 - i + d - f := by linarith [W.fd]
  obtain ⟨r, hr'⟩ : ∃ r, r = k / η - J := ⟨_, rfl⟩
  have hr : (r + J) * η = k := by rw [hr', sub_add_cancel, div_mul_cancel₀ _ η0.ne']
  have r0 : 0 < r := pos_of_mul_pos_left (a := r) (b := η) (by linarith [V.eta_lt W]) η0.le
  have hS : J + c + k - 1 = J * (1 + q) + c * (1 - s) := by rw [W.hk]; ring
  have ht : J * (d - f) - (1 - i) * (c + k - 1) = J * (1 - i + d - f) - (1 - i) * (J + c + k - 1) := by ring
  -- the value of the face `016`
  have eB : k * (s * h + q - η) = η * ((s + q) * r - (1 - s)) := by
    linear_combination s * V.r1 - (s + q) * hr - η * W.hk
  have side' : 1 - s < (s + q) * r := by
    have : 0 < η * ((s + q) * r - (1 - s)) := eB ▸ mul_pos k0 (by linarith)
    exact sub_pos.1 (pos_of_mul_pos_right this η0.le)
  have L := V.r_lt' W am wide hr
  have b1 := first_bound W.i0 W.iJ W.q0 s0 W.s1 Jk k0 W.c0 W.hk hS M0 ht W.slack rfl L side'
  have b2 := second_bound W.i0 W.iJ W.q0 s0 W.s1 Jk k0 S0 (by linarith [W.fd]) ht W.slack rfl L
  have R1 : i * (1 + q) < (1 - i) * (R - 1) := by
    have : (1 - i) * (R - 1) = i * (1 + q) + d * (s - s1) := by rw [mul_sub, hR, W.hf]; ring
    rw [this]; linarith [mul_pos W.d0 (sub_pos.2 s1s)]
  have fr := (V.front W).1
  constructor
  · have e1 : J * k * (h - (1 - c - k) / J - η) = (J + c + k - 1) * (r * η) := by
      have := (V.hidden046 W).1
      have e2 : J * ((1 - c - k) / J) = 1 - c - k := mul_div_cancel₀ _ J0.ne'
      linear_combination -this - k * e2 - (J + c + k - 1) * hr
    have h1 : s1 * ((1 - i) * (1 - i + d - f) * r) ≤ s * ((1 - i) * (1 - i + d - f) * r) := mul_le_mul_of_nonneg_right s1s.le (mul_pos (mul_pos j0 M0) r0).le
    have h2 := mul_lt_mul_of_pos_left R1 J0
    have h3 : 0 < (1 - i) * (J * (R - 1) - s1 * (1 - i + d - f) * r) := by linarith
    have h4 := mul_pos (mul_pos S0 η0) (pos_of_mul_pos_right h3 j0.le)
    refine sub_pos.1 (pos_of_mul_pos_right (a := J * k) ?_ (mul_pos J0 k0).le)
    have e : J * k * ((R - 1) * (1 - h + η) - s1 * (1 + d - i - f) * (h - (1 - c - k) / J - η)) = (J + c + k - 1) * η * (J * (R - 1) - s1 * (1 - i + d - f) * r) := by
      linear_combination J * (R - 1) * fr - s1 * (1 + d - i - f) * e1
    rw [e]; exact h4
  · have e1 : s * k * (h - (-q + η) / s) = η * ((s + q) * r - (1 - s)) := by
      have e2 : s * ((-q + η) / s) = -q + η := mul_div_cancel₀ _ s0.ne'
      linear_combination eB - k * e2
    have p : 0 < (s + q) * r - (1 - s) := by linarith
    have h1 : s1 * ((1 - i) * (1 - i + d - f) * ((s + q) * r - (1 - s))) ≤ s * ((1 - i) * (1 - i + d - f) * ((s + q) * r - (1 - s))) :=
      mul_le_mul_of_nonneg_right s1s.le (mul_pos (mul_pos j0 M0) p).le
    have h2 := mul_le_mul_of_nonneg_left b2 s0.le
    have h2' := mul_lt_mul_of_pos_left R1 (mul_pos s0 S0)
    have h3 : 0 < (1 - i) * (s * (J + c + k - 1) * (R - 1) - s1 * (1 - i + d - f) * ((s + q) * r - (1 - s))) := by linarith
    have h4 := mul_pos η0 (pos_of_mul_pos_right h3 j0.le)
    refine sub_pos.1 (pos_of_mul_pos_right (a := s * k) ?_ (mul_pos s0 k0).le)
    have e : s * k * ((R - 1) * (1 - h + η) - s1 * (1 + d - i - f) * (h - (-q + η) / s)) =
        η * (s * (J + c + k - 1) * (R - 1) - s1 * (1 - i + d - f) * ((s + q) * r - (1 - s))) := by
      linear_combination s * (R - 1) * fr - s1 * (1 + d - i - f) * e1
    rw [e]; exact h4

end

open Filter Topology in
/-- **The step.** The view `p - h e + η g` in the planes of two faces, moved a little, and a second view. -/
theorem exists_step {h η F I G H s u v C R N ω : ℝ} (s0 : 0 < s) (u0 : u < 0) (g1 : 1 - u * h + G * η = 0) (g2 : 1 - h + F * η = 0) (h1 : 0 < 1 - h + η)
    (hH : H - s * h + η < 0) (hN : N - v * h + η < 0) (hr : ω * h < η) (b1 : C * (h - I - η) < (R - 1) * (1 - h + η)) (b2 : C * (h - (H + η) / s) < (R - 1) * (1 - h + η)) :
    ∃ h' t, 0 < 1 - h' + η ∧ 0 < 1 - u * h' + G * η ∧ 1 - h' + F * η < 0 ∧ H - s * h' + η < 0 ∧ N - v * h' + η < 0 ∧ ω * h' < η ∧ 1 + u * (t - h') + G * η < 0 ∧
      0 < 1 + t - h' + F * η ∧ 0 < H + s * (t - h') + η ∧ 0 < I + t - h' + η ∧ C * t < (R - 1) * (1 - h' + η) := by
  have small : ∀ {α : ℝ} (_ : 0 < α) (β : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < α + x * β := fun {α} h β => by
    have c : Tendsto (fun x : ℝ => α + x * β) (𝓝[>] 0) (𝓝 (α + 0 * β)) := ((by fun_prop : Continuous fun x : ℝ => α + x * β).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at c
    exact c.eventually (lt_mem_nhds h)
  obtain ⟨T, hT, T1, T2⟩ : ∃ T, C * T < (R - 1) * (1 - h + η) ∧ h - I - η ≤ T ∧ h - (H + η) / s ≤ T := by
    rcases le_total (h - I - η) (h - (H + η) / s) with q | q
    · exact ⟨_, b2, q, le_rfl⟩
    · exact ⟨_, b1, le_rfl, q⟩
  have e : s * ((H + η) / s) = H + η := mul_div_cancel₀ _ s0.ne'
  have T2' := mul_le_mul_of_nonneg_left T2 s0.le
  have T0 : 0 < T := by
    refine lt_of_lt_of_le ?_ T2
    exact pos_of_mul_pos_right (a := s) (by rw [mul_sub, e]; linarith) s0.le
  obtain ⟨x, ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, x0⟩⟩ := ((((small h1 (-1)).and (small (neg_pos.2 hN) v)).and (small (sub_pos.2 hr) (-ω))).and (small (sub_pos.2 hT) (-(2 * C) - (R - 1)))).and
    self_mem_nhdsWithin |>.exists
  have x0 : 0 < x := x0
  have u1 := mul_pos (neg_pos.2 u0) x0
  have u2 := mul_pos (neg_pos.2 u0) T0
  have s2 := mul_pos s0 x0
  refine ⟨h + x, T + 2 * x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end MinimalityExtra.PentagonalBipyramid.NonpositiveHeight
