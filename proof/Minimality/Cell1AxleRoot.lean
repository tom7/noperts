module

public import Mathlib

@[expose] public section

/-!
# K1: Farkas leaves at the axle view `x4 - x0` (Cell 1), pure real algebra

Frame at vertex 1: `e0 = x0 - x1`, `e1 = x2 - x1`, `e2 = x6 - x1`; Gram `G00 G11 G22`, `h_kl = -G_kl`.
Shape: `x3 - x1 = (p, q, r)`, `x4 - x1 = (a, b, c)`, `x5 - x1 = (d, e, f)`, `o3 = omega3 x`.
`axZ a b c α β γ G` is the depth `⟪α e0 + β e1 + γ e2, x4 - x0⟫` (bridge `inner_eq_axZ`).
The options of `Cell1E2V.e2v_fail'` at the view `x4 - x0` are `axZ ≥ 0` for
`#0 (α,β,γ) = (-d,-e,-f)` (z5 ≤ z1), `#2 (d, e, f-1)` (z6 ≤ z5), `#3 (d-a, e-b, f-c)` (z4 ≤ z5),
`#4 (d-p, e-q, f-r)` (z3 ≤ z5).  Each lemma below refutes `axZ ≥ 0` from the Hole24 rows
(`Rows9pa`, `Rows9a` of `Cell1Wire`), `BoxL1a`'s `⟪N4, V012⟫ ≤ 0` (row `n4`, scaled by `b`), OB1 / M1 sign rows,
under explicit sign conditions on the (scaled) Farkas multipliers.
-/

namespace Minimality.K1Axle

/-- depth `⟪α e0 + β e1 + γ e2, (a-1) e0 + b e1 + c e2⟫` in Gram entries (`h = -G` off the diagonal) -/
noncomputable def axZ (a b c α β γ G00 G11 G22 h01 h02 h12 : ℝ) : ℝ :=
  α * (a - 1) * G00 + β * b * G11 + γ * c * G22 - (α * b + β * (a - 1)) * h01
    - (α * c + γ * (a - 1)) * h02 - (β * c + γ * b) * h12

/-! ### Family A: support `{opt, n4, h02, h12 (or M1 h02 ≥ h12), hole4, hole5}` (options #2, #3, #4)

Multipliers scaled by `e o3 > 0`: `n4 : e o3 β`, `hole5 : o3 Y`, `hole4 : W4`, `h02 : W02`, `h12 : W12`. -/

/-! ### Family K0: support `{opt, M1 h01 ≥ h12, M1 h02 ≥ h12, hole0, hole1, hole4}` (option #0)

Multipliers scaled by `o3 D`, `D = c + o3 (a + b + c - 1)`. -/

/-! ### The four options (instances) -/

/-! ### Leaf `H1_0` (option #1, `z5 ≤ z2`): support `{opt, E46 at a view w, h12, hole0, hole1, hole5}`

`E46` at the view `w = w0 e0 + w1 e1 + w2 e2` is the row `-⟪x4 - x6, w⟫ ≥ 0` (`x4 - x6 = a e0 + b e1 + (c-1) e2`);
the LP uses it at the hi end of the E5 arc, `w = (-1, 1 + o5 hi, hi)`.  The multipliers are affine in the
`E46` multiplier `u`, which is fixed by the `h01` balance `h1Rho = 0`; all scaled by `s = c f o3²`. -/

/-- `-⟪x4 - x6, w⟫` in Gram entries -/
noncomputable def e46 (a b c w0 w1 w2 G00 G11 G22 h01 h02 h12 : ℝ) : ℝ :=
  -(a * w0 * G00 + b * w1 * G11 + (c - 1) * w2 * G22 - (a * w1 + b * w0) * h01
    - (a * w2 + (c - 1) * w0) * h02 - (b * w2 + (c - 1) * w1) * h12)

noncomputable def h1S (c f o3 : ℝ) : ℝ := c * f * o3 ^ 2
/-- `hole5` multiplier -/
noncomputable def h1P5 (c o3 γ w2 u : ℝ) : ℝ := c * o3 * ((c - 1) * w2 * u - γ * c)
/-- `hole1` multiplier -/
noncomputable def h1P1 (a c d f o3 α γ w0 w2 u : ℝ) : ℝ :=
  f * o3 ^ 2 * ((a * w2 + (c - 1) * w0) * u - (α * c + γ * (a - 1)))
    - ((d - 1) * o3 + f) * (o3 * ((c - 1) * w2 * u - γ * c))
/-- `hole0` multiplier -/
noncomputable def h1P0 (a b c d f o3 α β γ w0 w1 w2 u : ℝ) : ℝ :=
  c * f * o3 * (b * w1 * u - β * b) - b * h1P1 a c d f o3 α γ w0 w2 u
/-- `h12` multiplier -/
noncomputable def h1P12 (a b c d e f o3 α β γ w0 w1 w2 u : ℝ) : ℝ :=
  h1S c f o3 * (β * c + γ * b) - (b * w2 + (c - 1) * w1) * (h1S c f o3 * u)
    + c * o3 * h1P1 a c d f o3 α γ w0 w2 u + e * o3 * h1P5 c o3 γ w2 u
/-- `G00` coefficient of the combination -/
noncomputable def h1K (a b c d f o3 α β γ w0 w1 w2 u : ℝ) : ℝ :=
  h1S c f o3 * α * (a - 1) - a * w0 * (h1S c f o3 * u) - h1P0 a b c d f o3 α β γ w0 w1 w2 u
    + (a - 1) * h1P1 a c d f o3 α γ w0 w2 u + (d - 1) * h1P5 c o3 γ w2 u
/-- `h01` coefficient of the combination (must vanish) -/
noncomputable def h1Rho (a b c d e f o3 α β γ w0 w1 w2 u : ℝ) : ℝ :=
  (a * w1 + b * w0) * (h1S c f o3 * u) + (o3 - 1) * h1P0 a b c d f o3 α β γ w0 w1 w2 u
    + ((1 - a) * o3 - b) * h1P1 a c d f o3 α γ w0 w2 u - e * h1P5 c o3 γ w2 u
    - h1S c f o3 * (α * b + β * (a - 1))

theorem h1_key (a b c d e f o3 α β γ w0 w1 w2 u G00 G11 G22 h01 h02 h12 : ℝ) :
    h1S c f o3 * axZ a b c α β γ G00 G11 G22 h01 h02 h12 =
      h1K a b c d f o3 α β γ w0 w1 w2 u * G00 + h1Rho a b c d e f o3 α β γ w0 w1 w2 u * h01
        - (h1S c f o3 * u * e46 a b c w0 w1 w2 G00 G11 G22 h01 h02 h12
          + h1P0 a b c d f o3 α β γ w0 w1 w2 u * (-G00 + o3 * G11 + (o3 - 1) * h01)
          + h1P1 a c d f o3 α γ w0 w2 u * ((a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02
              - c * o3 * h12)
          + h1P5 c o3 γ w2 u * ((d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
          + h1P12 a b c d e f o3 α β γ w0 w1 w2 u * h12) := by
  unfold h1K h1Rho h1P12 h1P0 h1P1 h1P5 h1S axZ e46; ring

/-- **Leaf `H1_0`, generic view and option.** -/
theorem h1_neg {a b c d e f o3 α β γ w0 w1 w2 u G00 G11 G22 h01 h02 h12 : ℝ}
    (hc : 0 < c) (hf : 0 < f) (ho : 0 < o3) (hG : 0 < G00)
    (hE : 0 ≤ e46 a b c w0 w1 w2 G00 G11 G22 h01 h02 h12) (hh12 : 0 ≤ h12)
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01)
    (hole1 : 0 ≤ (a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hu : 0 ≤ u) (hRho : h1Rho a b c d e f o3 α β γ w0 w1 w2 u = 0)
    (hP0 : 0 ≤ h1P0 a b c d f o3 α β γ w0 w1 w2 u) (hP1 : 0 ≤ h1P1 a c d f o3 α γ w0 w2 u)
    (hP5 : 0 ≤ h1P5 c o3 γ w2 u) (hP12 : 0 ≤ h1P12 a b c d e f o3 α β γ w0 w1 w2 u)
    (hK : h1K a b c d f o3 α β γ w0 w1 w2 u < 0) :
    axZ a b c α β γ G00 G11 G22 h01 h02 h12 < 0 := by
  have key := h1_key a b c d e f o3 α β γ w0 w1 w2 u G00 G11 G22 h01 h02 h12
  rw [hRho, zero_mul, add_zero] at key
  have hs : 0 < h1S c f o3 := by unfold h1S; positivity
  have t1 := mul_nonneg (mul_nonneg hs.le hu) hE
  have t2 := mul_nonneg hP0 hole0
  have t3 := mul_nonneg hP1 hole1
  have t4 := mul_nonneg hP5 hole5
  have t5 := mul_nonneg hP12 hh12
  have t6 := mul_neg_of_neg_of_pos hK hG
  by_contra hcon
  have := mul_nonneg hs.le (not_lt.1 hcon)
  linarith

/-! ### Geometric form (template for consumers): option #2 in any real inner product space -/

/-! ### Family C: support `{opt, n4, hole0 (= BoxL1a_x n7), hole4 (= BoxR1a_m n7), M1 h02 ≥ h12, h12}`

Found by the in-domain adversary where `axY < 0` (family A's `hole5` multiplier negative).  Scale
`S = o3 Dn`, `Dn = o3 (a + c - 1) - b` (`= b (o3 o4 - 1)`). -/

/-- `n4` multiplier / `o3` -/
noncomputable def cN (a b o3 α β : ℝ) : ℝ := o3 * α * b + β * (o3 * (a - 1) + (o3 - 1) * b)

end Minimality.K1Axle
