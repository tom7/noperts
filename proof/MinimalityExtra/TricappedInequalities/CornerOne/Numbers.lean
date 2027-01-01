module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-!
# The corner `1` above the cap `5`: the numbers and the statements

* `Shape`: the region of the numbers `p, q, r, s, D` and the names of their combinations.
* `Tests`: the polynomials in these five numbers that are not negative in the region. Five of them are needed only for `Fz < 0`.
* `View`: the other numbers and the rows that are used. The row `ten` has the form `kp X + mt (b + z) ≤ E`, and `θ = p e / M`.
* `CaseTwo`: the inequality for `D (N + b kp) < c (s D - b mt)`. In the other case the row `NR` is not needed.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCornerOne

/-- The numbers of a solid and their names. -/
structure Shape (p q r s D t a b w x h P J G M c L S N K₀ Fz : ℝ) : Prop where
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  q1 : q < 1
  r0 : 0 < r
  r1 : r < 1
  D1 : D < 1
  sD : s * D ≤ p * b
  lev : t < r * x
  wall : q * (b * D) < M * G
  ht : t = 1 - s
  ha : a = p - s
  hb : b = t + r * s
  hw : w = 1 - r
  hx : x = D - 1 + q
  hh : h = q - t
  hP : P = p + q - 1 + D
  hJ : J = q + r * s
  hG : G = r + q * w
  hM : M = s * q - p * t
  hc : c = M + s * D
  hL : L = M - t * D + a * r
  hS : S = s + x
  hN : N = a * t + s * D
  hK : K₀ = a * (p + q) + p * D
  hF : Fz = b * (a * p * P + c * M) - K₀ * s * L

/-- The polynomials that are not negative. -/
structure Tests (p q r s D t a b w x h P J G M c L S N K₀ Fz : ℝ) : Prop where
  l1 : 0 ≤ p * D * N - c * (p * s * D - M * b)
  ph5 : 0 ≤ D * Fz + P * (p * D * N - c * (p * s * D - M * b))
  co : 0 ≤ (p + q - 1) * b * c - s * D * L
  cp : 0 ≤ c + p - D
  G0 : 0 ≤ a * p * P * (h * s * L + S * (t * J + h * r * (s - t))) - (q * S - h * t + h * a) * (K₀ * s * L - c * M * b)
  G1 : 0 ≤ a * p * (D * (s * (q * a) * s * L + S * (t * (p - s * q) * J + s * (q * a) * r * (s - t))) - S * t * (1 - q) * M * c) -
    (t * (p - s * q) * S + s * (q * a) * (S - t) + s * (q * a) * a) * (p * s * D * L - c * M * b)
  Y2 : Fz < 0 → 0 ≤ p * D + c * b - s * K₀
  Z3 : Fz < 0 → 0 ≤ K₀ * (s * D * D - s * c * (b * r + D * w)) + M * D * (p * D + b * c)
  Z4 : Fz < 0 → 0 ≤ K₀ * (D * (c + p) - c * s * r) + c * M * D
  T0 : Fz < 0 → 0 ≤ D * (t * S * K₀ + h * (S * K₀ - t * K₀ - a * M * S)) * p * s - c * P * S * (t * (1 - q) * K₀ + p * s * a * b * h)
  T5 : Fz < 0 → 0 ≤ D * (t * (2 * p * s - M) * S * K₀ + s * (2 * p * h - M) * (S * K₀ - t * K₀ - a * M * S)) * p * s -
    c * P * S * (t * (1 - q) * (2 * p * s) * K₀ + p * s * a * b * (s * (2 * p * h - M)))

/-- The other numbers. Here `T`, `u` are the numbers `T`, `t` of the third edge, `κ = 1 - D / Y`, and `K = (1 - θ) K₀ + θ p P`. -/
structure View (p q r s D t a b w x h P J M K₀ e θ K kp mt Y κ T u z F X E : ℝ) : Prop where
  e0 : 0 < e
  es : e < s
  θ1 : θ ≤ 1
  hθ : p * e = θ * M
  hK : K = (1 - θ) * K₀ + θ * (p * P)
  hkp : kp * K = a * M * (1 - θ)
  hmt : mt * K = M * ((1 - θ) * D + θ * P)
  bY : b < Y
  DY : D < Y
  hκ : κ * Y = Y - D
  tu : t ≤ u
  uq : u < q
  uT : u < r * T
  Tx : T ≤ x
  z0 : 0 ≤ z
  F0 : 0 ≤ F
  X0 : 0 ≤ X
  E0 : 0 ≤ E
  A : b * F ≤ X
  ten : kp * X + mt * (b + z) ≤ E
  ML : 0 ≤ s * D + s * (1 - κ * w) * z - s * (D - b * (1 - κ) - a * r) * F - (p - s * κ) * X - κ * E
  NR : 0 < h - e → 0 ≤ t * (s + T) * ((1 - q) * (e / s) + (1 - e / s) * (X - J * F - z)) +
    (h - e) * ((2 * s + T - 1) * (X - s * r * F) - E + u * t * F + (s * r + u - (s + T)) * z)

/-- The second case of the inequality. -/
def CaseTwo : Prop := ∀ p q r s D t a b w x h P J G M c L S N K₀ Fz : ℝ, Shape p q r s D t a b w x h P J G M c L S N K₀ Fz →
  Tests p q r s D t a b w x h P J G M c L S N K₀ Fz → ∀ e θ K kp mt Y κ T u z F X E : ℝ,
  View p q r s D t a b w x h P J M K₀ e θ K kp mt Y κ T u z F X E →
  D * (N + b * kp) < c * (s * D - b * mt) → 0 < (1 + P) * (E + (Y - b) * z) - c * (X + (Y - b) * F) + D * (Y + z)

/-- There is a shape with these properties. -/
example : ∃ p q r s D t a b w x h P J G M c L S N K₀ Fz : ℝ, Shape p q r s D t a b w x h P J G M c L S N K₀ Fz :=
  ⟨19 / 20, 9 / 10, 9 / 10, 9 / 10, 4 / 5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MinimalityExtra.TricappedCornerOne
