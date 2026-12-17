module

public import Minimality.U36d

@[expose] public section

/-!
# a606t: the `σ6 < 0` tie slice closer without `A585Shape` (Carbon A606)

* `sig6neg_rupert9`: `U36d.sig6neg_rupert8` with `hS : A585Shape x` dropped; disjunct 2 of `hsplit` now carries the
  three `Ax.m` rows `AxmRows3 x` (`z2 < z5`, `z5 < z6`, `z5 < z4` at `u4 = x4 - x0`) directly.  `A585Shape` was used
  only to derive rows `#2`, `#3` on that disjunct (`A585.z56_u4_pos`, `A585.z54_u4_pos`); it is NOT implied by the
  other hypotheses (Carbon A606 W_S3h01_fail, exact, a606t/wpt.out), while the rows hold there.
* `sig6neg_rupert8'`: the old statement recovered from `sig6neg_rupert9` (rows from `A585Shape`).
* `d5_eq` (Carbon A606 (ii)): `⟪x5 - x0, x3 - x2⟫ = p * hole5 + (1 - q) * (f Y - e X - (1 - d) i - (d + e - f - 1) j)`
  on the tie; `d5_of_q_one`: at `q = 1`, `hole5 > 0` gives disjunct 5.
* `n6V016_eq` (Carbon A606 (i)): `⟪N6, V016⟫` up to the positive factor `-f6(x1)`.

`hsplit` is NOT dischargeable on these hypotheses: exact census (a606t/census.out) has 2 of 159 slice points
(a585t/h1fail.raw, e < 1) where all five disjuncts fail (LC016Rows, AxmRows3 (row #1), L235Rows, L235Rows5,
`⟪x5 - x0, x3 - x2⟫ > 0`); only L236 / L046 letters exist there.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.U36e

variable {x : Fin 7 → ℝ³}

/-- The remaining case split of `sig6neg_rupert9` (NOT implied by its other hypotheses: FALSE at the two exact slice
points a585t/h1fail.raw, where only `L236` / `L046` letters exist). -/
def Hsplit9 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  AxM.LC016Rows F ∨ A584.AxmRows3 x ∨ A589.L235Rows F ∨ A589.L235Rows5 F ∨ 0 < ⟪x 5 - x 0, x 3 - x 2⟫

/-- **`sig6neg_rupert9`**: `U36d.sig6neg_rupert8` without `A585Shape`; disjunct 2 of `hsplit` is `AxmRows3 x`. -/
theorem sig6neg_rupert9 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hd : oblX0 x 5 ≤ 1) (hsplit : Hsplit9 F) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  rcases hsplit with h | h | h | h | h05
  · exact A584.sig6neg_rupert'' F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 (Or.inl h)
  · exact A584.sig6neg_rupert'' F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 (Or.inr h)
  · exact Or.inr (Or.inr (A589.l235_close F h))
  · exact Or.inr (Or.inr (A589.l235_close5 F h))
  · have hy := TailK1aClose.yf_obl F 3
    have hq' : oblX2 x 3 ≤ 1 := by rw [← hy.2.1]; exact hq
    have hr' : oblX6 x 3 < 1 := by rw [← hy.2.2]; exact hr
    have hpr' : 1 ≤ oblX0 x 3 + oblX6 x 3 := by rw [← hy.1, ← hy.2.2]; exact hpr
    have hS' : U36c.S22Pos x :=
      ⟨hd, U36d.s22_pos F hC hq' hr' hpr' (U36c.q_lt_e F hC hσ hq' hpr') ha hab hd⟩
    exact Or.inl (U36b.slice_u36 F hO hR htie h7 hq' hpr' (U36c.z53Shape_of_S22 F hC hσ hq' hpr' hS') h05)

/-- The old `sig6neg_rupert8` from `sig6neg_rupert9` (`A585Shape` gives rows `#2`, `#3`). -/
theorem sig6neg_rupert8' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585.A585Shape x) (hd : oblX0 x 5 ≤ 1)
    (hsplit : AxM.LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∨ A589.L235Rows F ∨ A589.L235Rows5 F ∨
      0 < ⟪x 5 - x 0, x 3 - x 2⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  refine sig6neg_rupert9 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hd ?_
  rcases hsplit with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, A585.z56_u4_pos F hO hR htie hR16.2.2.2.2.1 ha.le hS,
      A585.z54_u4_pos F hO hR htie hR16.2.2.2.2.1 ha hS⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ### Carbon A606 (ii): disjunct 5 identity -/

/-- Pure ring identity behind `d5_eq` (`g, X, Y` = Gram diagonal, `i, j, k` = `h01, h02, h12`, tie `k = j`). -/
theorem d5_core {p q r d e f o3 g X Y i j k D : ℝ} (ho : p * o3 = q + r - 1) (hk : k = j)
    (hD : D = (d - 1) * (p * g + q * (-i) + r * (-j) - (-i)) + e * (p * (-i) + q * X + r * (-k) - X) +
      f * (p * (-j) + q * (-k) + r * Y - (-k))) :
    D = p * ((d - 1) * g + f * o3 * Y - e * i - ((d - 1) * o3 + f + e * o3) * j) +
      (1 - q) * (f * Y - e * X - (1 - d) * i - (d + e - f - 1) * j) := by
  rw [hk] at hD; rw [hD]; linear_combination (-(f * Y) + (d - 1 + e) * j) * ho

/-- `⟪x5 - x0, x3 - x2⟫` in oblique coordinates (no tie). -/
theorem d5_expand (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5 - x 0, x 3 - x 2⟫ =
      (oblX0 x 5 - 1) * (oblX0 x 3 * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX2 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ +
          oblX6 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) +
        oblX2 x 5 * (oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ + oblX2 x 3 * ⟪x 2 - x 1, x 2 - x 1⟫ +
          oblX6 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫) +
        oblX6 x 5 * (oblX0 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ + oblX2 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ +
          oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) := by
  obtain ⟨o00, o20, o60, -, -, -, -, -, -, -, -, -⟩ := Minimality.Cell2LC.obl_valsC F
  have z := A585.z_diff F 5 0 (x 3 - x 2)
  rw [o00, o20, o60] at z
  have hu : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
  have U0 : ⟪x 0 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX2 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [hu, inner_sub_right, real_inner_comm (x 3 - x 1), T24.M4.inner_rep F 3]
    linear_combination oblX2 x 3 * real_inner_comm (x 0 - x 1) (x 2 - x 1) +
      oblX6 x 3 * real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have U1 : ⟪x 2 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ + oblX2 x 3 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hu, inner_sub_right, real_inner_comm (x 3 - x 1), T24.M4.inner_rep F 3]
    linear_combination oblX6 x 3 * real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have U2 : ⟪x 6 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫ + oblX2 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ +
      oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [hu, inner_sub_right, real_inner_comm (x 3 - x 1), T24.M4.inner_rep F 3]
    linear_combination -real_inner_comm (x 2 - x 1) (x 6 - x 1)
  rw [z, U0, U1, U2]; ring

/-- **Carbon A606 (ii)**: on the tie `h12 = h02`,
`⟪x5 - x0, x3 - x2⟫ = p * hole5 + (1 - q) * (f Y - e X - (1 - d) i - (d + e - f - 1) j)`
(`g, X, Y = |x0 - x1|², |x2 - x1|², |x6 - x1|²`, `i = h01`, `j = h02`; `hole5` as in `A585.hole5_frame`). -/
theorem d5_eq (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) :
    ⟪x 5 - x 0, x 3 - x 2⟫ =
      oblX0 x 3 * ((oblX0 x 5 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ +
          oblX6 x 5 * omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ - oblX2 x 5 * -⟪x 0 - x 1, x 2 - x 1⟫ -
          ((oblX0 x 5 - 1) * omega3 x + oblX6 x 5 + oblX2 x 5 * omega3 x) * -⟪x 0 - x 1, x 6 - x 1⟫) +
        (1 - oblX2 x 3) * (oblX6 x 5 * ⟪x 6 - x 1, x 6 - x 1⟫ - oblX2 x 5 * ⟪x 2 - x 1, x 2 - x 1⟫ -
          (1 - oblX0 x 5) * -⟪x 0 - x 1, x 2 - x 1⟫ -
          (oblX0 x 5 + oblX2 x 5 - oblX6 x 5 - 1) * -⟪x 0 - x 1, x 6 - x 1⟫) := by
  have T := T24.M4.type24OfFac F
  have ho3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [T.eq3]
  refine d5_core (k := -⟪x 2 - x 1, x 6 - x 1⟫) ho3 (by rw [htie]) ?_
  rw [d5_expand F]; ring

/-- At `q = 1`, `hole5 > 0` (on the tie) gives disjunct 5 `0 < ⟪x5 - x0, x3 - x2⟫`. -/
theorem d5_of_q_one (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hq : oblX2 x 3 = 1)
    (h5 : 0 < (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX6 x 5 * omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ -
      oblX2 x 5 * -⟪x 0 - x 1, x 2 - x 1⟫ -
      ((oblX0 x 5 - 1) * omega3 x + oblX6 x 5 + oblX2 x 5 * omega3 x) * -⟪x 0 - x 1, x 6 - x 1⟫) :
    0 < ⟪x 5 - x 0, x 3 - x 2⟫ := by
  have T := T24.M4.type24OfFac F
  rw [d5_eq F htie, hq, sub_self, zero_mul, add_zero]
  exact mul_pos (T.X0_pos (v := 3) (by decide)) h5

/-! ### Row `#2` with a free hole5 multiplier `ρ` (generalizes `A585.row2_core`, which is `ρ = 1 - a`) -/

/-- Row `#2` certificate with multiplier `ρ ≥ 0` on `hole5` (a606t per-point LP: the basic support
`{hole5, ⟪N8, V126⟫, G00, h01, h02}` certifies row `#2` on all 159 census points). -/
theorem row2_core_rho {a b c d e f o3 G00 G11 G22 G01 G02 G12 n1 k D W g0 g1 g2 Z ρ : ℝ}
    (hk : 0 < k) (hD : 0 < D) (hnk : D * n1 = -W * k) (hb : 0 < b) (he : 0 < e)
    (hG00 : 0 ≤ G00) (hG22 : 0 ≤ G22) (h01 : G01 ≤ 0) (h02 : G02 ≤ 0) (htie : G02 = G12)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G12)
    (hr16 : (G22 - G12) * n1 + (G11 - G12) * k < 0)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ d * (1 - a) - ρ * (d - 1)) (hα : 0 ≤ d * b - e * (1 - a) + e * ρ)
    (hτ : b * e * W ≤ (c * (1 - f) - ρ * f * o3) * D)
    (hβ : 0 ≤ (c * (d + e) + (1 - f) * (1 - a - b) + ρ * ((d + e - 1) * o3 + f)) * D + b * e * (D - W))
    (hg0 : g0 = (a - 1) * G00 + b * G01 + c * G02) (hg1 : g1 = a * G01 + b * G11 + c * G12 - G01)
    (hg2 : g2 = a * G02 + b * G12 + c * G22 - G02) (hZ : Z = g2 - (d * g0 + e * g1 + f * g2)) : 0 < Z := by
  rw [← htie] at hole5 hr16 hg1 hg2
  have key : k * D * Z =
      ρ * D * k * ((d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G02) +
      b * e * D * (-((G22 - G02) * n1 + (G11 - G02) * k)) +
      D * k * (d * (1 - a) - ρ * (d - 1)) * G00 + D * k * (d * b - e * (1 - a) + e * ρ) * (-G01) +
      k * ((c * (1 - f) - ρ * f * o3) * D - b * e * W) * G22 +
      k * ((c * (d + e) + (1 - f) * (1 - a - b) + ρ * ((d + e - 1) * o3 + f)) * D + b * e * (D - W)) *
        (-G02) := by
    rw [hZ, hg0, hg1, hg2]; linear_combination (b * e * (G22 - G02)) * hnk
  have hDk : 0 ≤ D * k := (mul_pos hD hk).le
  have t1 : 0 ≤ ρ * D * k * ((d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 -
      e * o3 * -G02) := mul_nonneg (by rw [mul_assoc]; exact mul_nonneg hρ hDk) hole5
  have t2 : 0 < b * e * D * (-((G22 - G02) * n1 + (G11 - G02) * k)) :=
    mul_pos (mul_pos (mul_pos hb he) hD) (by linarith)
  have t3 := mul_nonneg (mul_nonneg hDk hγ) hG00
  have t4 := mul_nonneg (mul_nonneg hDk hα) (neg_nonneg.2 h01)
  have t5 := mul_nonneg (mul_nonneg hk.le (sub_nonneg.2 hτ)) hG22
  have t6 := mul_nonneg (mul_nonneg hk.le hβ) (neg_nonneg.2 h02)
  have : 0 < k * D * Z := by rw [key]; linarith
  exact pos_of_mul_pos_right this (mul_pos hk hD).le

/-- The row-`#2` shape condition with a free multiplier `ρ` (`p, q, r = Y3`, `a, b, c = Y4`, `d, e, f = Y5`,
`D = a q - b p`, `W = p (1 - c) - a (1 - r)`). -/
def Row2ShapeR (p q r a b c d e f o3 : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ 0 ≤ d * b - e * (1 - a) + e * ρ ∧
    b * e * (p * (1 - c) - a * (1 - r)) ≤ (c * (1 - f) - ρ * f * o3) * (a * q - b * p) ∧
    0 ≤ (c * (d + e) + (1 - f) * (1 - a - b) + ρ * ((d + e - 1) * o3 + f)) * (a * q - b * p) +
      b * e * ((a * q - b * p) - (p * (1 - c) - a * (1 - r)))

/-- `A585Shape`'s row-`#2` part (`S2'`, `H2_02`) is `Row2ShapeR` at `ρ = 1 - a`. -/
theorem row2ShapeR_of_A585 {p q r a b c d e f o3 : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : A585.ShapeA585 p q r a b c d e f o3) : Row2ShapeR p q r a b c d e f o3 :=
  ⟨1 - a, by linarith, by nlinarith [mul_nonneg hd hb], h.1, by linarith [h.2.1]⟩

/-- **Row `#2`, `z5(u4) < z6(u4)`**, on the R16 tie under `Row2ShapeR` (weaker than `A585Shape`). -/
theorem z56_u4_pos_rho (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0)
    (ha : oblX0 x 4 ≤ 1) (hd : oblX0 x 5 ≤ 1)
    (hS : Row2ShapeR (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5)
      (oblX2 x 5) (oblX6 x 5) (omega3 x)) : 0 < ⟪x 6 - x 5, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  obtain ⟨hk, hG00, -, hG22, h01, h02⟩ := A585.slice_data F hO
  obtain ⟨g0, g1, g2⟩ := A585.g_u4 F
  obtain ⟨-, -, -, -, -, -, -, -, -, o60, o62, o66⟩ := Minimality.Cell2LC.obl_valsC F
  have hZ := A585.z_diff F 6 5 (x 4 - x 0)
  rw [o60, o62, o66] at hZ
  obtain ⟨ρ, hρ, hα, hτ, hβ⟩ := hS
  have hd0 := (T.X0_pos (v := 5) (by decide)).le
  have hγ : 0 ≤ oblX0 x 5 * (1 - oblX0 x 4) - ρ * (oblX0 x 5 - 1) := by
    nlinarith [mul_nonneg hd0 (sub_nonneg.2 ha), mul_nonneg hρ (sub_nonneg.2 hd)]
  exact row2_core_rho hk (A585.aqbp_pos F) (A585.nk_id F) (T.X2_pos (v := 4) (by decide))
    (T.X2_pos (v := 5) (by decide)) hG00.le hG22 h01 h02 htie (A585.hole5_frame F hR) (A585.r16_frame F h8)
    hρ hγ hα hτ hβ g0 g1 g2 (by rw [hZ]; ring)

end Minimality.U36e
