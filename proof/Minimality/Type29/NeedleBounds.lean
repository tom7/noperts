module

public import Minimality.Type29.NeedleMotion

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: the numerical bounds of a needle

The coordinates are those of `Minimality.Type29.NeedleMotion`:

  X = (l, 0, ν),  Z = (l, 1, ν + w),  A = (-q, k, η),  O = (-h, h, z),  Q = (l + r, 0, y),  Y = (0, 0, 1)

in a frame `B, H, Y` with `B·B = N`, `B·H = M`, `H·H = L`, and `x` is the `Y`-component of `F = (X - ν Y)/l + x Y`. The
structure `NeedleBounds` collects the bounds that hold in all the regions where the solid is nearly a needle.
-/

namespace Minimality.H29.NeedleMotion

/-- The bounds of a needle: numerical ranges, and the rows of the convexity and obtuseness conditions that are used. -/
structure NeedleBounds (N M L l r q h k w x ν η z y : ℝ) : Prop where
  l_pos : 0 < l
  l_le : l ≤ 101 / 1000
  r_ge : 1 / 4 ≤ r
  r_le : r ≤ 1
  h_ge : 436 / 1000 ≤ h
  h_le : h ≤ k
  h_le_one : h ≤ 1
  k_ge : 884 / 1000 ≤ k
  k_le : k ≤ 1038 / 1000
  q_nonneg : 0 ≤ q
  lq_le : l + q ≤ k
  w_pos : 0 < w
  w_le : w ≤ 587 / 10000
  w_le_k : w ≤ 45 / 1000 + 22 / 100 * (k - 884 / 1000)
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
  z_le : z ≤ 1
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
  /-- Sharper ranges, or `q ≤ k M / N ≤ h`. -/
  range : (w ≤ 45 / 1000 ∧ l ≤ 47 / 1000 ∧ 3 / 10 ≤ r) ∨ (q * N ≤ k * M ∧ k * M ≤ h * N)

/-- Second step of `h_lower_of_one_le`. -/
private theorem h_lower_aux {N D R ep h k u w x p E ρ : ℝ} (hρ : ρ = k * R - u) (hk : 1 ≤ k) (hR : 1 < R)
    (h0 : 0 < h) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hND : N ≤ D) (hNw : N ≤ w) (hw : 0 < w) (hwx : w ≤ R * x)
    (hx0 : 0 < x) (hE0 : 0 < E) (he0 : 0 < ep)
    (hZ : (u * x - (k - 1) * w) * (k * p - h * x * (ρ + ep) + h * (ep * E)) ≤
      h * (ρ + ep) * (u * N - (k - 1) * D)) : p ≤ h * (ρ + ep) * (R + x) := by
  have hu : u = k * R - ρ := by linarith
  have hρe : 0 < h * (ρ + ep) := mul_pos h0 (by linarith)
  have hhe : 0 < h * (ep * E) := mul_pos h0 (mul_pos he0 hE0)
  set K := k * p - h * x * (ρ + ep) + h * (ep * E) with hK
  have hKR : K ≤ h * (ρ + ep) * (k * R) := by
    rcases le_or_gt K 0 with hK0 | hK0
    · exact hK0.trans (mul_pos hρe (mul_pos (by linarith) (by linarith))).le
    · have hRρ : 0 < R - ρ := by linarith
      have hu0 : 0 < u := by rw [hu]; nlinarith
      have a1 : w * (R - ρ) ≤ R * (u * x - (k - 1) * w) := by
        have := mul_le_mul_of_nonneg_left hwx hu0.le
        rw [hu] at this ⊢; linarith
      have a2 : u * N - (k - 1) * D ≤ k * (R - ρ) * w := by
        have b1 : u * N - (k - 1) * D ≤ (u - (k - 1)) * N := by nlinarith
        have b2 : 0 ≤ u - (k - 1) := by rw [hu]; nlinarith
        have b3 := mul_le_mul_of_nonneg_left hNw b2
        have b4 : u - (k - 1) ≤ k * (R - ρ) := by rw [hu]; nlinarith
        have b5 := mul_le_mul_of_nonneg_right b4 hw.le
        linarith
      have a3 := mul_le_mul_of_nonneg_right a1 hK0.le
      have a4 := mul_le_mul_of_nonneg_left (hZ.trans (mul_le_mul_of_nonneg_left a2 hρe.le)) (show 0 ≤ R by linarith)
      have a5 : (w * (R - ρ)) * K ≤ (w * (R - ρ)) * (h * (ρ + ep) * (k * R)) := by linarith
      exact le_of_mul_le_mul_left a5 (mul_pos hw hRρ)
  have h1 : k * p ≤ k * (h * (ρ + ep) * (R + x)) := by
    have h2 : h * (ρ + ep) * x ≤ k * (h * (ρ + ep) * x) := by
      have := mul_pos hρe hx0; nlinarith
    linarith
  exact le_of_mul_le_mul_left h1 (by linarith)

/-- The lower bound for `h` when `1 ≤ k`, from the far row `hF` and the row `0 ≤ (A - Z)·(k O - h A)` (`hZ`). Here `R`,
`ep`, `u` are the scaled letters of the region `28 ≤ a`, `ρ = k R - u` and `p = 1 - δ`. -/
theorem h_lower_of_one_le {N D R ep h k u w x p E ρ : ℝ} (hρ : ρ = k * R - u) (hk : 1 ≤ k) (hR : 1 < R)
    (h0 : 0 < h) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hND : N ≤ D) (hNw : N ≤ w) (hw : 0 < w) (hwx : w ≤ R * x)
    (hx0 : 0 < x) (hx : x ≤ 447 / 10000) (hp0 : 0 < p) (hp1 : p ≤ 1) (hE0 : 0 < E) (hE1 : E < 1) (he0 : 0 < ep)
    (he : ep ≤ 79 / 1000) (hF : k * (R - ρ * p) ≤ h * (R + ρ * (ep * E)))
    (hZ : (u * x - (k - 1) * w) * (k * p - h * x * (ρ + ep) + h * (ep * E)) ≤
      h * (ρ + ep) * (u * N - (k - 1) * D)) : 45 / 100 < h := by
  have hu : u = k * R - ρ := by linarith
  have hρp : ρ * p ≤ p := by nlinarith
  have heE : ρ * (ep * E) ≤ ep := by
    have h1 : ep * E ≤ ep := by nlinarith
    have h2 : 0 < ep * E := mul_pos he0 hE0
    nlinarith
  have s1 : R - ρ * p ≤ h * (R + ep) := by
    have h1 : 0 < R - ρ * p := by linarith
    have h2 : R - ρ * p ≤ k * (R - ρ * p) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left heE h0.le
    linarith
  have s2 := h_lower_aux hρ hk hR h0 hρ0 hρ1 hND hNw hw hwx hx0 hE0 he0 hZ
  have s3 : p ≤ h * ((1 + ep) * (R + x)) := by
    have : h * (ρ + ep) * (R + x) ≤ h * (1 + ep) * (R + x) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) h0.le
    linarith only [this, s2]
  have s4 : R ≤ h * (R + ep + (1 + ep) * (R + x)) := by linarith only [s1, s3, hρp]
  have s5 : R + ep + (1 + ep) * (R + x) ≤ 2207 / 1000 * R := by
    have h1 : ep * R ≤ 79 / 1000 * R := mul_le_mul_of_nonneg_right he (by linarith only [hR])
    have h2 : ep * x ≤ 79 / 1000 * x := mul_le_mul_of_nonneg_right he hx0.le
    linarith only [h1, h2, he, hx, hR]
  have s6 : R * 1 ≤ R * (2207 / 1000 * h) := by
    have := mul_le_mul_of_nonneg_left s5 h0.le
    linarith only [this, s4]
  have s7 := le_of_mul_le_mul_left s6 (by linarith only [hR])
  linarith only [s7]

/-- The bounds are consistent: one numerical instance. -/
example : NeedleBounds (3 / 100) (2 / 100) (201 / 10000) (1 / 100) (1 / 2) (6 / 10) (8 / 10) (9 / 10) (1 / 100)
    (1 / 100) (-1 / 1000) (19 / 10000) (999 / 1000) (85 / 10000) := by
  constructor <;> norm_num

end Minimality.H29.NeedleMotion
