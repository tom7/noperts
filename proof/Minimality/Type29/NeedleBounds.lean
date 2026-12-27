module

public import Minimality.Type29.NeedleMotion

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: the numerical bounds of a needle

The coordinates are those of `Minimality.Type29.NeedleMotion`:

  X = (l, 0, ν),  Z = (l, 1, ν + w),  A = (-q, k, η),  O = (-h, h, z),  Q = (l + r, 0, y),  Y = (0, 0, 1)

in a frame `B, H, Y` with `B·B = N`, `B·H = M`, `H·H = L`, and `x` is the `Y`-component of `F = (X - ν Y)/l + x Y`. The
structure `NeedleBounds` collects the bounds of a solid that is nearly a needle; on the main side they always hold (`NeedleClose`).
-/

namespace Minimality.H29.NeedleMotion

/-- The bounds of a needle: numerical ranges, and the rows of the convexity and obtuseness conditions that are used. -/
structure NeedleBounds (N M L l r q h k w x ν η z y : ℝ) : Prop where
  l_pos : 0 < l
  l_le : l ≤ 1 / 25
  l_le_r : l ≤ 79 / 1000 * r
  r_ge : 3067 / 10000 ≤ r
  r_le : r ≤ 1
  h_pos : 0 < h
  h_le : h ≤ k
  h_le_one : h ≤ 1
  /-- `h` is not small, or `1 ≤ k` and the far row holds; the second case implies the first one (`h_ge`). -/
  h_or : 436 / 1000 ≤ h ∨ (1 ≤ k ∧ k - l - q < r ∧ 1 - r ≤ h * (1 + l))
  k_ge : 96 / 100 ≤ k
  k_le : k ≤ 10255 / 10000
  q_nonneg : 0 ≤ q
  lq_le : l + q ≤ k
  w_pos : 0 < w
  w_le : w ≤ 1 / 28
  w_le_l : w * (h * (1 + l)) ≤ 106 / 100 * l
  w_le_x : w ≤ x
  M_pos : 0 < M
  M_le : M ≤ N
  M_le_L : M ≤ L
  /-- `Z·(H - B) ≤ 0`, transversally. -/
  L_le : L ≤ M + l * (N - M)
  ν_nonpos : ν ≤ 0
  η_eq : η = k * w - (l + q) * x + ν
  ν_lt_y : ν + r * x < y
  y_le : y ≤ ν + w
  z_lt : z < 1
  /-- `0 ≤ (O - Y)·P`. -/
  z_ge : w * (1 - z) ≤ h * (L - M)
  /-- `(X - Q)·(Y - Q) ≤ 0`. -/
  N_le : r * (l + r) * N ≤ (y - ν) * (1 - y)
  /-- `(Y - Q)·P ≤ 0`. -/
  M_ge : (1 - y) * w ≤ (l + r) * M
  /-- `A·X ≤ 0`. -/
  AX : l * (k * M - q * N) ≤ -ν * η
  /-- `(A - Q)·(Y - Q)`. -/
  AQ : (l + r) * (k * M - q * N) ≤ (1 - y) * η
  /-- `q` is at most a little larger than `k M / N`. -/
  q_le : q * N ≤ k * M + 79 / 1000 * r * N
  /-- `0 ≤ (O - A)·P`. -/
  OA : (k - q) * M + (k - h) * (L - M) ≤ (z - η) * w
  /-- `0 ≤ (A - Z)·(k O - h A)`. -/
  AZ : ((l + q) * x + (1 - k) * w) * (k * z - h * η) ≤ h * (k - q) * ((l + q) * N + (1 - k) * M)

/-- The bounds are consistent: one numerical instance. -/
example : NeedleBounds (3 / 100) (2 / 100) (201 / 10000) (1 / 100) (1 / 2) (645 / 1000) (92 / 100) (97 / 100) (9 / 1000)
    (9 / 1000) (-1 / 1000) (1835 / 1000000) (999 / 1000) (79 / 10000) := by
  constructor <;> norm_num

end Minimality.H29.NeedleMotion
