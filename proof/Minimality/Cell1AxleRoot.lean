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

/-- Bridge: `axZ` is the inner product in any real inner product space. -/
theorem inner_eq_axZ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e0 e1 e2 : E)
    (a b c α β γ : ℝ) :
    inner ℝ (α • e0 + β • e1 + γ • e2) ((a - 1) • e0 + b • e1 + c • e2) =
      axZ a b c α β γ (inner ℝ e0 e0) (inner ℝ e1 e1) (inner ℝ e2 e2) (-inner ℝ e0 e1) (-inner ℝ e0 e2)
        (-inner ℝ e1 e2) := by
  simp only [axZ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e0 e1, real_inner_comm e0 e2, real_inner_comm e1 e2]
  ring

/-! ### Family A: support `{opt, n4, h02, h12 (or M1 h02 ≥ h12), hole4, hole5}` (options #2, #3, #4)

Multipliers scaled by `e o3 > 0`: `n4 : e o3 β`, `hole5 : o3 Y`, `hole4 : W4`, `h02 : W02`, `h12 : W12`. -/

/-- `e y5` -/
noncomputable def axY (b c α β : ℝ) : ℝ := -α * b + β * (c - b)
noncomputable def axW4 (b c e f o3 α β γ : ℝ) : ℝ := -γ * c * e - f * o3 * axY b c α β
noncomputable def axW02 (a b c d e f o3 α β γ : ℝ) : ℝ :=
  e * o3 * (α * c + γ * (a - 1)) - (o3 - 1) * axW4 b c e f o3 α β γ + ((d - 1) * o3 + f) * (o3 * axY b c α β)
/-- `W12 / (e o3)` -/
noncomputable def axV12 (b c o3 α β γ : ℝ) : ℝ := β * c + γ * b + o3 * axY b c α β
noncomputable def axK (a b c d e f o3 α β γ : ℝ) : ℝ :=
  e * o3 * (α * (a - 1) + β * (a + c - 1)) - axW4 b c e f o3 α β γ + (d - 1) * (o3 * axY b c α β)

theorem axA_key (a b c d e f o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ) :
    e * o3 * axZ a b c α β γ G00 G11 G22 h01 h02 h12 =
      axK a b c d e f o3 α β γ * G00
        - (e * o3 * β * ((a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01)
          + axW02 a b c d e f o3 α β γ * h02 + e * o3 * axV12 b c o3 α β γ * h12
          + axW4 b c e f o3 α β γ * (-G00 + o3 * G22 + (o3 - 1) * h02)
          + o3 * axY b c α β * ((d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02
              - e * o3 * h12)) := by
  unfold axZ axK axW02 axV12 axW4 axY; ring

/-- **Family A, `h12 ≥ 0` form.** -/
theorem axA_neg {a b c d e f o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ}
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh02 : 0 ≤ h02) (hh12 : 0 ≤ h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hβ : 0 ≤ β) (hY : 0 ≤ axY b c α β) (hW4 : 0 ≤ axW4 b c e f o3 α β γ)
    (hW02 : 0 ≤ axW02 a b c d e f o3 α β γ) (hV12 : 0 ≤ axV12 b c o3 α β γ)
    (hK : axK a b c d e f o3 α β γ < 0) :
    axZ a b c α β γ G00 G11 G22 h01 h02 h12 < 0 := by
  have key := axA_key a b c d e f o3 α β γ G00 G11 G22 h01 h02 h12
  have heo : 0 < e * o3 := mul_pos he ho
  have t1 := mul_nonneg (mul_nonneg heo.le hβ) hn4
  have t2 := mul_nonneg hW02 hh02
  have t3 := mul_nonneg (mul_nonneg heo.le hV12) hh12
  have t4 := mul_nonneg hW4 hole4
  have t5 := mul_nonneg (mul_nonneg ho.le hY) hole5
  have t6 := mul_neg_of_neg_of_pos hK hG
  by_contra hc
  have := mul_nonneg heo.le (not_lt.1 hc)
  linarith

/-- **Family A, `M1 : h12 ≤ h02` form** (support of option #4). -/
theorem axB_neg {a b c d e f o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ}
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh02 : 0 ≤ h02) (hM : h12 ≤ h02)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hβ : 0 ≤ β) (hY : 0 ≤ axY b c α β) (hW4 : 0 ≤ axW4 b c e f o3 α β γ)
    (hV12 : axV12 b c o3 α β γ ≤ 0)
    (hW02 : 0 ≤ axW02 a b c d e f o3 α β γ + e * o3 * axV12 b c o3 α β γ)
    (hK : axK a b c d e f o3 α β γ < 0) :
    axZ a b c α β γ G00 G11 G22 h01 h02 h12 < 0 := by
  have key := axA_key a b c d e f o3 α β γ G00 G11 G22 h01 h02 h12
  have heo : 0 < e * o3 := mul_pos he ho
  have t1 := mul_nonneg (mul_nonneg heo.le hβ) hn4
  have t2 := mul_nonneg hW02 hh02
  have t3 := mul_nonneg (mul_nonneg heo.le (neg_nonneg.2 hV12)) (sub_nonneg.2 hM)
  have t4 := mul_nonneg hW4 hole4
  have t5 := mul_nonneg (mul_nonneg ho.le hY) hole5
  have t6 := mul_neg_of_neg_of_pos hK hG
  by_contra hc
  have := mul_nonneg heo.le (not_lt.1 hc)
  nlinarith

/-- **Family A, union form** (both `h12 ≥ 0` and `M1 : h12 ≤ h02` available): the condition on the `h02`
multiplier is `W02 + min(0, W12) ≥ 0`. -/
theorem axAB_neg {a b c d e f o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ}
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh12 : 0 ≤ h12) (hM : h12 ≤ h02)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hβ : 0 ≤ β) (hY : 0 ≤ axY b c α β) (hW4 : 0 ≤ axW4 b c e f o3 α β γ)
    (hW02 : 0 ≤ axW02 a b c d e f o3 α β γ)
    (hW02' : 0 ≤ axW02 a b c d e f o3 α β γ + e * o3 * axV12 b c o3 α β γ)
    (hK : axK a b c d e f o3 α β γ < 0) :
    axZ a b c α β γ G00 G11 G22 h01 h02 h12 < 0 := by
  rcases le_total 0 (axV12 b c o3 α β γ) with hv | hv
  · exact axA_neg he ho hG hn4 (hh12.trans hM) hh12 hole4 hole5 hβ hY hW4 hW02 hv hK
  · exact axB_neg he ho hG hn4 (hh12.trans hM) hM hole4 hole5 hβ hY hW4 hv hW02' hK

/-! ### Family K0: support `{opt, M1 h01 ≥ h12, M1 h02 ≥ h12, hole0, hole1, hole4}` (option #0)

Multipliers scaled by `o3 D`, `D = c + o3 (a + b + c - 1)`. -/

noncomputable def k0D (a b c o3 : ℝ) : ℝ := c + o3 * (a + b + c - 1)
/-- `hole4` multiplier -/
noncomputable def k0W4 (a b c o3 γ : ℝ) : ℝ := -γ * c * k0D a b c o3
/-- `hole1` multiplier -/
noncomputable def k0W1 (a b c o3 α β γ : ℝ) : ℝ :=
  -o3 * (α * (b + c) + β * (a + c - 1) + γ * (a + b - 1)) - (o3 - 1) * γ * c - (o3 - 1) * β * b
/-- `hole0` multiplier -/
noncomputable def k0W0 (a b c o3 α β γ : ℝ) : ℝ := -β * b * k0D a b c o3 - b * k0W1 a b c o3 α β γ
/-- `M1 : h02 ≥ h12` multiplier -/
noncomputable def k0Mb (a b c o3 α β γ : ℝ) : ℝ :=
  o3 * k0D a b c o3 * (α * c + γ * (a - 1)) + c * k0W1 a b c o3 α β γ - (o3 - 1) * k0W4 a b c o3 γ
/-- `M1 : h01 ≥ h12` multiplier -/
noncomputable def k0Ma (a b c o3 α β γ : ℝ) : ℝ :=
  o3 * k0D a b c o3 * (-β * c - γ * b) - k0Mb a b c o3 α β γ - c * o3 * k0W1 a b c o3 α β γ
noncomputable def k0K (a b c o3 α β γ : ℝ) : ℝ :=
  o3 * k0D a b c o3 * α * (a - 1) - k0W0 a b c o3 α β γ + (a - 1) * k0W1 a b c o3 α β γ - k0W4 a b c o3 γ

theorem k0_key (a b c o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ) :
    o3 * k0D a b c o3 * axZ a b c α β γ G00 G11 G22 h01 h02 h12 =
      k0K a b c o3 α β γ * G00
        - (k0Ma a b c o3 α β γ * (h01 - h12) + k0Mb a b c o3 α β γ * (h02 - h12)
          + k0W0 a b c o3 α β γ * (-G00 + o3 * G11 + (o3 - 1) * h01)
          + k0W1 a b c o3 α β γ * ((a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02
              - c * o3 * h12)
          + k0W4 a b c o3 γ * (-G00 + o3 * G22 + (o3 - 1) * h02)) := by
  unfold axZ k0K k0Ma k0Mb k0W0 k0W1 k0W4 k0D; ring

theorem k0_neg {a b c o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ}
    (ho : 0 < o3) (hD : 0 < k0D a b c o3) (hG : 0 < G00)
    (hMa : h12 ≤ h01) (hMb : h12 ≤ h02)
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01)
    (hole1 : 0 ≤ (a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hW0 : 0 ≤ k0W0 a b c o3 α β γ) (hW1 : 0 ≤ k0W1 a b c o3 α β γ) (hW4 : 0 ≤ k0W4 a b c o3 γ)
    (hWa : 0 ≤ k0Ma a b c o3 α β γ) (hWb : 0 ≤ k0Mb a b c o3 α β γ)
    (hK : k0K a b c o3 α β γ < 0) :
    axZ a b c α β γ G00 G11 G22 h01 h02 h12 < 0 := by
  have key := k0_key a b c o3 α β γ G00 G11 G22 h01 h02 h12
  have hs : 0 < o3 * k0D a b c o3 := mul_pos ho hD
  have t1 := mul_nonneg hWa (sub_nonneg.2 hMa)
  have t2 := mul_nonneg hWb (sub_nonneg.2 hMb)
  have t3 := mul_nonneg hW0 hole0
  have t4 := mul_nonneg hW1 hole1
  have t5 := mul_nonneg hW4 hole4
  have t6 := mul_neg_of_neg_of_pos hK hG
  by_contra hc
  have := mul_nonneg hs.le (not_lt.1 hc)
  linarith

/-! ### The four options (instances) -/

/-- option #2 refuted: `z5 < z6` at `x4 - x0` (`axZ (d, e, f-1)` is `z5 - z6`). -/
theorem axleM_z5_lt_z6 {a b c d e f o3 G00 G11 G22 h01 h02 h12 : ℝ}
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh02 : 0 ≤ h02) (hh12 : 0 ≤ h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hY : 0 ≤ axY b c d e) (hW4 : 0 ≤ axW4 b c e f o3 d e (f - 1))
    (hW02 : 0 ≤ axW02 a b c d e f o3 d e (f - 1)) (hV12 : 0 ≤ axV12 b c o3 d e (f - 1))
    (hK : axK a b c d e f o3 d e (f - 1) < 0) :
    axZ a b c d e (f - 1) G00 G11 G22 h01 h02 h12 < 0 :=
  axA_neg he ho hG hn4 hh02 hh12 hole4 hole5 he.le hY hW4 hW02 hV12 hK

/-- option #3 refuted: `z5 < z4` (`axZ (d-a, e-b, f-c)` is `z5 - z4`). -/
theorem axleM_z5_lt_z4 {a b c d e f o3 G00 G11 G22 h01 h02 h12 : ℝ}
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh02 : 0 ≤ h02) (hh12 : 0 ≤ h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hbe : b ≤ e) (hY : 0 ≤ axY b c (d - a) (e - b)) (hW4 : 0 ≤ axW4 b c e f o3 (d - a) (e - b) (f - c))
    (hW02 : 0 ≤ axW02 a b c d e f o3 (d - a) (e - b) (f - c)) (hV12 : 0 ≤ axV12 b c o3 (d - a) (e - b) (f - c))
    (hK : axK a b c d e f o3 (d - a) (e - b) (f - c) < 0) :
    axZ a b c (d - a) (e - b) (f - c) G00 G11 G22 h01 h02 h12 < 0 :=
  axA_neg he ho hG hn4 hh02 hh12 hole4 hole5 (sub_nonneg.2 hbe) hY hW4 hW02 hV12 hK

/-- option #4 refuted: `z5 < z3` (`axZ (d-p, e-q, f-r)` is `z5 - z3`), M1 form of the LP support. -/
theorem axleM_z5_lt_z3 {p q r a b c d e f o3 G00 G11 G22 h01 h02 h12 : ℝ}
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh02 : 0 ≤ h02) (hM : h12 ≤ h02)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hqe : q ≤ e) (hY : 0 ≤ axY b c (d - p) (e - q)) (hW4 : 0 ≤ axW4 b c e f o3 (d - p) (e - q) (f - r))
    (hV12 : axV12 b c o3 (d - p) (e - q) (f - r) ≤ 0)
    (hW02 : 0 ≤ axW02 a b c d e f o3 (d - p) (e - q) (f - r) + e * o3 * axV12 b c o3 (d - p) (e - q) (f - r))
    (hK : axK a b c d e f o3 (d - p) (e - q) (f - r) < 0) :
    axZ a b c (d - p) (e - q) (f - r) G00 G11 G22 h01 h02 h12 < 0 :=
  axB_neg he ho hG hn4 hh02 hM hole4 hole5 (sub_nonneg.2 hqe) hY hW4 hV12 hW02 hK

/-- option #0 refuted: `z1 < z5` (`axZ (-d, -e, -f)` is `z1 - z5`). -/
theorem axleM_z1_lt_z5 {a b c d e f o3 G00 G11 G22 h01 h02 h12 : ℝ}
    (ho : 0 < o3) (hD : 0 < k0D a b c o3) (hG : 0 < G00)
    (hMa : h12 ≤ h01) (hMb : h12 ≤ h02)
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01)
    (hole1 : 0 ≤ (a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hW0 : 0 ≤ k0W0 a b c o3 (-d) (-e) (-f)) (hW1 : 0 ≤ k0W1 a b c o3 (-d) (-e) (-f))
    (hW4 : 0 ≤ k0W4 a b c o3 (-f))
    (hWa : 0 ≤ k0Ma a b c o3 (-d) (-e) (-f)) (hWb : 0 ≤ k0Mb a b c o3 (-d) (-e) (-f))
    (hK : k0K a b c o3 (-d) (-e) (-f) < 0) :
    axZ a b c (-d) (-e) (-f) G00 G11 G22 h01 h02 h12 < 0 :=
  k0_neg ho hD hG hMa hMb hole0 hole1 hole4 hW0 hW1 hW4 hWa hWb hK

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

/-- option #1 refuted by `H1_0`: `z2 < z5` at `x4 - x0` (`axZ (-d, 1-e, -f)` is `z2 - z5`), given `E46 ≥ 0` at
some view `w` (the LP: the hi end of the E5 arc). -/
theorem axleM_z2_lt_z5 {a b c d e f o3 w0 w1 w2 u G00 G11 G22 h01 h02 h12 : ℝ}
    (hc : 0 < c) (hf : 0 < f) (ho : 0 < o3) (hG : 0 < G00)
    (hE : 0 ≤ e46 a b c w0 w1 w2 G00 G11 G22 h01 h02 h12) (hh12 : 0 ≤ h12)
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01)
    (hole1 : 0 ≤ (a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hu : 0 ≤ u) (hRho : h1Rho a b c d e f o3 (-d) (1 - e) (-f) w0 w1 w2 u = 0)
    (hP0 : 0 ≤ h1P0 a b c d f o3 (-d) (1 - e) (-f) w0 w1 w2 u) (hP1 : 0 ≤ h1P1 a c d f o3 (-d) (-f) w0 w2 u)
    (hP5 : 0 ≤ h1P5 c o3 (-f) w2 u) (hP12 : 0 ≤ h1P12 a b c d e f o3 (-d) (1 - e) (-f) w0 w1 w2 u)
    (hK : h1K a b c d f o3 (-d) (1 - e) (-f) w0 w1 w2 u < 0) :
    axZ a b c (-d) (1 - e) (-f) G00 G11 G22 h01 h02 h12 < 0 :=
  h1_neg hc hf ho hG hE hh12 hole0 hole1 hole5 hu hRho hP0 hP1 hP5 hP12 hK

/-! ### Geometric form (template for consumers): option #2 in any real inner product space -/

/-- `z5 < z6` at the axle view `x4 - x0`: `⟪x5 - x6, x4 - x0⟫ < 0`, from frame coordinates of `x4, x5`, the Gram
entries of the frame `e0 = x0 - x1, e1 = x2 - x1, e2 = x6 - x1` and the rows of `axleM_z5_lt_z6`. -/
theorem axleM_z5_lt_z6_geom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x0 x1 x2 x4 x5 x6 : E} {a b c d e f o3 G00 G11 G22 h01 h02 h12 : ℝ}
    (hx4 : x4 - x1 = a • (x0 - x1) + b • (x2 - x1) + c • (x6 - x1))
    (hx5 : x5 - x1 = d • (x0 - x1) + e • (x2 - x1) + f • (x6 - x1))
    (g00 : G00 = inner ℝ (x0 - x1) (x0 - x1)) (g11 : G11 = inner ℝ (x2 - x1) (x2 - x1))
    (g22 : G22 = inner ℝ (x6 - x1) (x6 - x1)) (g01 : h01 = -inner ℝ (x0 - x1) (x2 - x1))
    (g02 : h02 = -inner ℝ (x0 - x1) (x6 - x1)) (g12 : h12 = -inner ℝ (x2 - x1) (x6 - x1))
    (he : 0 < e) (ho : 0 < o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01) (hh02 : 0 ≤ h02) (hh12 : 0 ≤ h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12)
    (hY : 0 ≤ axY b c d e) (hW4 : 0 ≤ axW4 b c e f o3 d e (f - 1))
    (hW02 : 0 ≤ axW02 a b c d e f o3 d e (f - 1)) (hV12 : 0 ≤ axV12 b c o3 d e (f - 1))
    (hK : axK a b c d e f o3 d e (f - 1) < 0) :
    inner ℝ (x5 - x6) (x4 - x0) < 0 := by
  have h56 : x5 - x6 = d • (x0 - x1) + e • (x2 - x1) + (f - 1) • (x6 - x1) := by
    rw [show x5 - x6 = (x5 - x1) - (x6 - x1) by abel, hx5]; module
  have h40 : x4 - x0 = (a - 1) • (x0 - x1) + b • (x2 - x1) + c • (x6 - x1) := by
    rw [show x4 - x0 = (x4 - x1) - (x0 - x1) by abel, hx4]; module
  rw [h56, h40, inner_eq_axZ, ← g00, ← g11, ← g22, ← g01, ← g02, ← g12]
  exact axleM_z5_lt_z6 he ho hG hn4 hh02 hh12 hole4 hole5 hY hW4 hW02 hV12 hK

/-! ### Family C: support `{opt, n4, hole0 (= BoxL1a_x n7), hole4 (= BoxR1a_m n7), M1 h02 ≥ h12, h12}`

Found by the in-domain adversary where `axY < 0` (family A's `hole5` multiplier negative).  Scale
`S = o3 Dn`, `Dn = o3 (a + c - 1) - b` (`= b (o3 o4 - 1)`). -/

noncomputable def cDn (a b c o3 : ℝ) : ℝ := o3 * (a + c - 1) - b
/-- `n4` multiplier / `o3` -/
noncomputable def cN (a b o3 α β : ℝ) : ℝ := o3 * α * b + β * (o3 * (a - 1) + (o3 - 1) * b)
/-- `hole0` multiplier -/
noncomputable def cW0 (a b c o3 α β : ℝ) : ℝ := b * (cN a b o3 α β - β * cDn a b c o3)
/-- `hole4` multiplier -/
noncomputable def cW4 (a b c o3 γ : ℝ) : ℝ := -γ * c * cDn a b c o3
/-- `M1 : h02 ≥ h12` multiplier -/
noncomputable def cWM (a b c o3 α γ : ℝ) : ℝ :=
  o3 * cDn a b c o3 * (α * c + γ * (a - 1)) - (o3 - 1) * cW4 a b c o3 γ
noncomputable def axCK (a b c o3 α β γ : ℝ) : ℝ :=
  o3 * cDn a b c o3 * α * (a - 1) + (a + c - 1) * (o3 * cN a b o3 α β) - cW0 a b c o3 α β - cW4 a b c o3 γ

theorem axC_key (a b c o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ) :
    o3 * cDn a b c o3 * axZ a b c α β γ G00 G11 G22 h01 h02 h12 =
      axCK a b c o3 α β γ * G00
        - (o3 * cN a b o3 α β * ((a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01)
          + cW0 a b c o3 α β * (-G00 + o3 * G11 + (o3 - 1) * h01)
          + cW4 a b c o3 γ * (-G00 + o3 * G22 + (o3 - 1) * h02)
          + cWM a b c o3 α γ * (h02 - h12)
          + (o3 * cDn a b c o3 * (β * c + γ * b) + cWM a b c o3 α γ) * h12) := by
  unfold axCK cWM cW0 cW4 cN cDn axZ; ring

/-- **Family C.** -/
theorem axC_neg {a b c o3 α β γ G00 G11 G22 h01 h02 h12 : ℝ}
    (ho : 0 < o3) (hDn : 0 < cDn a b c o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01)
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01) (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hM : h12 ≤ h02) (hh12 : 0 ≤ h12)
    (hN : 0 ≤ cN a b o3 α β) (hW0 : 0 ≤ cW0 a b c o3 α β) (hW4 : 0 ≤ cW4 a b c o3 γ)
    (hWM : 0 ≤ cWM a b c o3 α γ) (hW12 : 0 ≤ o3 * cDn a b c o3 * (β * c + γ * b) + cWM a b c o3 α γ)
    (hK : axCK a b c o3 α β γ < 0) :
    axZ a b c α β γ G00 G11 G22 h01 h02 h12 < 0 := by
  have key := axC_key a b c o3 α β γ G00 G11 G22 h01 h02 h12
  have hs : 0 < o3 * cDn a b c o3 := mul_pos ho hDn
  have t1 := mul_nonneg (mul_nonneg ho.le hN) hn4
  have t2 := mul_nonneg hW0 hole0
  have t3 := mul_nonneg hW4 hole4
  have t4 := mul_nonneg hWM (sub_nonneg.2 hM)
  have t5 := mul_nonneg hW12 hh12
  have t6 := mul_neg_of_neg_of_pos hK hG
  by_contra hc
  have := mul_nonneg hs.le (not_lt.1 hc)
  linarith

/-- option #2 refuted by family C (no `hole5`): `z5 < z6`. -/
theorem axleM_z5_lt_z6_C {a b c d e f o3 G00 G11 G22 h01 h02 h12 : ℝ}
    (ho : 0 < o3) (hDn : 0 < cDn a b c o3) (hG : 0 < G00)
    (hn4 : 0 ≤ (a + c - 1) * G00 - b * G11 + (a + c - 1 - b) * h01)
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01) (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hM : h12 ≤ h02) (hh12 : 0 ≤ h12)
    (hN : 0 ≤ cN a b o3 d e) (hW0 : 0 ≤ cW0 a b c o3 d e) (hW4 : 0 ≤ cW4 a b c o3 (f - 1))
    (hWM : 0 ≤ cWM a b c o3 d (f - 1)) (hW12 : 0 ≤ o3 * cDn a b c o3 * (e * c + (f - 1) * b) + cWM a b c o3 d (f - 1))
    (hK : axCK a b c o3 d e (f - 1) < 0) :
    axZ a b c d e (f - 1) G00 G11 G22 h01 h02 h12 < 0 :=
  axC_neg ho hDn hG hn4 hole0 hole4 hM hh12 hN hW0 hW4 hWM hW12 hK

end Minimality.K1Axle
