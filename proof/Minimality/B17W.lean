module

public import Minimality.B17F5
public import Minimality.V025N7
public import Minimality.T246B
public import Minimality.A11

@[expose] public section

set_option autoImplicit false

/-!
# b17w: BoxL2 cascade steps S3 (facet signs at `W = -V025`) and S4 (depth identities at `W`)

* S3: `s3_signs` / `s3_of_ctx`: `0 < <N7,W>`, `<N4,W> < 0`, `<N1,W> < 0`, `0 < <N6,W>`, `<N0,W> < 0`, `<N5,W> < 0`,
  `W := -V025 x`.
* S4: `depth_*`: at the unit-last-coordinate `Wn x`, `z0 = z2 = P17`, `z6 = S17`,
  `z3 - P = r (R + (Q - rho) P)`, `z4 - P = c (R + (N - rho) P)`, `z5 - P = f (R + (m - rho) P)`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym
open Minimality.TailK1aClose Minimality.TailK2Close Minimality.FootView025 Minimality.B17 Minimality.V025N7
open Minimality.C2E36 Minimality.TailR0Cells Minimality.FootView012 Minimality.FootView012b
open Minimality.H24K.SAT (OB1)
open Minimality.T24.HC Minimality.CoverOB1 Minimality.T24.Corner

namespace Minimality.B17W

variable {x : Fin 7 → ℝ³}

/-! ## 0. small facts -/

theorem yf52_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have T := T24.M4.type24OfFac F
  have h52 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  rw [← (yf_obl F 5).2.2] at h52
  exact h52

theorem yf32_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have T := T24.M4.type24OfFac F
  have h : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  rw [← (yf_obl F 3).2.2] at h
  exact h

theorem yf42_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have T := T24.M4.type24OfFac F
  have h : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  rw [← (yf_obl F 4).2.2] at h
  exact h

theorem o5_eq_omega5 (F : S0xFac 9 s0x_S24 x) : o5_of x = omega5 x := by
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  simp only [o5_of, omega5, y0, y1, y2]

theorem yf52_mul_o5 (F : S0xFac 9 s0x_S24 x) : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hf_ne : Yf x 5 2 ≠ 0 := (yf52_pos' F).ne'
  rw [o5_of]; field_simp

theorem H025_eq (x : Fin 7 → ℝ³) :
    H025 x = -omega3 x * (A025 x * o5_of x + delta012 x) + (B025 x * o5_of x - delta012 x) +
      (A025 x + B025 x) := by
  unfold H025 A025 B025 delta012; ring

/-- `0 < m + delta` (A17) in cleared form. -/
theorem m_delta_iff (hA : 0 < A025 x) :
    0 < o5_of x + delta012 x / A025 x ↔ 0 < o5_of x * A025 x + delta012 x := by
  rw [show o5_of x + delta012 x / A025 x = (o5_of x * A025 x + delta012 x) / A025 x by field_simp]
  exact div_pos_iff_of_pos_right hA

/-- `V025` against a facet normal, in frame coordinates. -/
theorem inner_N_V025 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * (F.f t (x 0) - F.f t (x 1)) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * (F.f t (x 2) - F.f t (x 1)) +
      (-(Yf x 5 2 * (A025 x + B025 x))) * (F.f t (x 6) - F.f t (x 1)) := by
  rw [V025, emb_frameE_eq, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ## 1. pure algebra -/

/-- `H025 > 0`: `(1+T) n7.W >= (T - w)(m - Q) > 0` (A17 sec. 3), cleared. -/
theorem H025_alg (A B C p q r w m : ℝ) (hr : 1 < r) (hq : q ≤ 1) (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hD : 0 < B - w * A) (hrC : r * (C - A) ≤ p * (B - w * A))
    (hwm : 1 < w * m) :
    0 < (m + 1) * B - (w * m - 1) * A - (w + 1) * C := by
  have hQm : p + q - 1 < m * r := by
    have h1 : w * (p + q - 1) ≤ r := by
      nlinarith [mul_nonneg (sub_nonneg.2 hq) (by linarith : (0 : ℝ) ≤ 1 + w)]
    have h2 : r < w * (m * r) := by
      have := mul_lt_mul_of_pos_right hwm (by linarith : (0 : ℝ) < r)
      nlinarith
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hw.le]
  have key : r * ((m + 1) * B - (w * m - 1) * A - (w + 1) * C) =
      (m * r - (p + q - 1)) * (B - w * A) + (1 + w) * (r * A + p * (B - w * A) - r * C) := by
    linear_combination (-(B - w * A)) * hwp
  have h3 : 0 < (m * r - (p + q - 1)) * (B - w * A) := mul_pos (by linarith) hD
  have h4 : 0 ≤ (1 + w) * (r * A + p * (B - w * A) - r * C) := mul_nonneg (by linarith) (by linarith)
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (neg_nonneg.2 hn)]

example : 0 < (1 + 1 : ℝ) * 3 - (2 * 1 - 1) * 1 - (2 + 1) * 1 :=
  H025_alg 1 3 1 1 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `n4.W < 0`: `(1+w) n4.W + (1+l) H = (A+B) K`, `K = -Delta24`. -/
theorem n4_alg (A B C m w l : ℝ) (hAB : 0 < A + B) (hl : 0 < l) (hw : 0 < w)
    (hH : 0 < -w * (A * m + C) + (B * m - C) + (A + B))
    (hK : 0 ≤ w * l * m - w - l - m - 2) :
    (A * m + C) - l * (B * m - C) + (A + B) < 0 := by
  have e : (1 + w) * ((A * m + C) - l * (B * m - C) + (A + B)) =
      -(A + B) * (w * l * m - w - l - m - 2) - (1 + l) * (-w * (A * m + C) + (B * m - C) + (A + B)) := by
    ring
  have h1 : (1 + w) * ((A * m + C) - l * (B * m - C) + (A + B)) < 0 := by
    rw [e]
    nlinarith [mul_nonneg hAB.le hK, mul_pos (by linarith : (0 : ℝ) < 1 + l) hH]
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + w) hn]

/-- `w1 > 0`: `(1+w) w1 = (A+B)(wm - 1) + H`. -/
theorem w1_alg (A B C m w : ℝ) (hAB : 0 < A + B) (hw : 0 < w) (hwm : 1 < w * m)
    (hH : 0 < -w * (A * m + C) + (B * m - C) + (A + B)) : 0 < B * m - C := by
  have e : (1 + w) * (B * m - C) =
      (A + B) * (w * m - 1) + (-w * (A * m + C) + (B * m - C) + (A + B)) := by ring
  have h1 : 0 < (1 + w) * (B * m - C) := by
    rw [e]; nlinarith [mul_pos hAB (sub_pos.2 hwm)]
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + w) (neg_nonneg.2 hn)]

/-- the crown bound `r (C - A) <= p D` (A17 (47)), pure algebra. -/
theorem rC_alg (a b c g k p q r w : ℝ) (hp : 0 < p) (hr : 1 < r) (hq : q ≤ 1) (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hb : b ≤ 0) (hk : k ≤ 0) (hc : 0 < c)
    (hT : 0 ≤ p * (a + w * b) + (q - 1) * (b + w * c) + r * (g + w * k)) :
    r * ((k - g) - (c - b)) ≤ p * (a - b - w * (c - b)) := by
  have hA : 0 < c - b := by linarith
  have hQe : r * (c - b) - (p + q - 1) * (b + w * c) =
      (1 - q) * (1 + w) * c + (r + p + q - 1) * (-b) := by linear_combination (-c) * hwp
  have hQ : 0 ≤ r * (c - b) - (p + q - 1) * (b + w * c) := by
    rw [hQe]
    have h1 : 0 ≤ (1 - q) * (1 + w) * c := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc.le
    have h2 : 0 ≤ (r + p + q - 1) * (-b) := mul_nonneg (by nlinarith) (by linarith)
    linarith
  have hkk : 0 ≤ r * (1 + w) * (-k) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

/-! ## 2. the crown bound in Lean terms -/

theorem rC_le (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 ≤ 1)
    (h23 : ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) :
    oblX6 x 3 * (delta012 x - A025 x) ≤ oblX0 x 3 * (B025 x - omega3 x * A025 x) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw := Minimality.C2E9.omega3_pos_of_r F hr
  have hwp := omega3_mul_X0 F
  have hb : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hk : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have hc : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have h0 : x 2 = x 1 := sub_eq_zero.1 h
    have z := F.zero 1 1 (by decide)
    have n := F.neg 1 2 (by decide)
    rw [h0] at n; linarith
  have eb : C2E9.bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero]
  have r3 := Minimality.Cell2LC.hrep x F 3
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  have hT : 0 ≤ oblX0 x 3 * (⟪e0, e0⟫ + omega3 x * ⟪e0, e2⟫) +
      (oblX2 x 3 - 1) * (⟪e0, e2⟫ + omega3 x * ⟪e2, e2⟫) +
      oblX6 x 3 * (⟪e0, e6⟫ + omega3 x * ⟪e2, e6⟫) := by
    have h1 : ⟪x 3 - x 2, C2E9.bE9 x⟫ = ⟪x 3 - x 1, C2E9.bE9 x⟫ - ⟪e2, C2E9.bE9 x⟫ := by
      rw [← inner_sub_left]; congr 1; simp only [he2]; abel
    have h2 : 0 ≤ ⟪x 3 - x 2, C2E9.bE9 x⟫ := by rw [inner_sub_left]; linarith
    rw [h1, r3, eb] at h2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      c02, c06, c26] at h2
    linarith
  have hX := rC_alg ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
    (omega3 x) hp hr hq hw hwp hb hk hc hT
  unfold delta012 A025 B025
  rw [g00, g01, g02, g11, g12]
  linarith

/-! ## 3. S3: the six facet signs at `W = -V025` -/

theorem n0_W_neg (F : S0xFac 9 s0x_S24 x) (hAB : 0 < A025 x + B025 x) : ⟪F.N 0, -V025 x⟫ < 0 := by
  rw [inner_neg_right, inner_N_V025 F 0, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
    F.zero 0 2 (by decide)]
  have h6 := F.neg 0 6 (by decide)
  have := mul_neg_of_pos_of_neg (mul_pos (yf52_pos' F) hAB) h6
  nlinarith

theorem n5_W_neg (F : S0xFac 9 s0x_S24 x) (hm : 0 < o5_of x * A025 x + delta012 x) :
    ⟪F.N 5, -V025 x⟫ < 0 := by
  rw [inner_neg_right, inner_N5_V025 F]
  have e : o5_of x * (Gm x 1 1 - Gm x 0 1) + (-Gm x 0 2) - (-Gm x 1 2) =
      o5_of x * A025 x + delta012 x := by unfold A025 delta012; ring
  rw [e]
  have h50 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  exact neg_neg_of_pos (mul_pos (mul_pos h50 (yf52_pos' F)) hm)

theorem n7_W_pos (F : S0xFac 9 s0x_S24 x) (hH : 0 < H025 x) : 0 < ⟪F.N 7, -V025 x⟫ := by
  rw [inner_neg_right, inner_N7_V025 F]
  have := mul_pos (mul_pos (neg_pos.2 (F.neg 7 1 (by decide))) (yf52_pos' F)) hH
  nlinarith

theorem H025_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hr : 1 < oblX6 x 3)
    (hq : oblX2 x 3 ≤ 1) (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1)
    (h23 : ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) : 0 < H025 x := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw := Minimality.C2E9.omega3_pos_of_r F hr
  have hwp := omega3_mul_X0 F
  have hrC := rC_le F hO hr hq h23
  have hwm : 1 < omega3 x * o5_of x := by
    rw [o5_eq_omega5 F]; exact Minimality.ChainTails3.omega35_gt_one hC
  have := H025_alg (A025 x) (B025 x) (delta012 x) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x)
    (o5_of x) hr hq hw hwp (by unfold A025 B025; linarith) hrC hwm
  unfold H025
  unfold A025 B025 delta012 at this
  linarith

theorem n4_V025 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, -V025 x⟫ = Yf x 5 2 * (-F.f 4 (x 1)) *
      ((A025 x * o5_of x + delta012 x) - omega4 x * (B025 x * o5_of x - delta012 x) +
        (A025 x + B025 x)) := by
  have hb : 0 < oblX2 x 4 := (T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have h44 := b17_frep F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h44
  have hl : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; field_simp
  have hb2 : F.f 4 (x 2) - F.f 4 (x 1) = -(omega4 x) * (-F.f 4 (x 1)) := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination (-1 : ℝ) * h44 - F.f 4 (x 1) * hl
  rw [inner_neg_right, inner_N_V025 F 4, F.zero 4 0 (by decide), F.zero 4 6 (by decide), hb2]
  ring

theorem n4_W_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hH : 0 < H025 x)
    (hAB : 0 < A025 x + B025 x) : ⟪F.N 4, -V025 x⟫ < 0 := by
  rw [n4_V025 F]
  have hl : 0 < omega4 x := hC.2.1
  have hw : 0 < omega3 x := hC.1
  have hK : 0 ≤ Delta24 x := hC.2.2.2
  unfold Delta24 at hK
  rw [← o5_eq_omega5 F] at hK
  have ha4 : 0 < -F.f 4 (x 1) := neg_pos.2 (F.neg 4 1 (by decide))
  rw [H025_eq] at hH
  have key := n4_alg (A025 x) (B025 x) (delta012 x) (o5_of x) (omega3 x) (omega4 x) hAB hl hw hH hK
  exact mul_neg_of_pos_of_neg (mul_pos (yf52_pos' F) ha4) key

theorem n1_V025 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, -V025 x⟫ = Yf x 5 2 * (B025 x * o5_of x - delta012 x) * F.f 1 (x 2) := by
  rw [inner_neg_right, inner_N_V025 F 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
    F.zero 1 6 (by decide)]
  ring

theorem n1_W_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hH : 0 < H025 x)
    (hAB : 0 < A025 x + B025 x) : ⟪F.N 1, -V025 x⟫ < 0 := by
  rw [n1_V025 F]
  have hw : 0 < omega3 x := hC.1
  have hwm : 1 < omega3 x * o5_of x := by
    rw [o5_eq_omega5 F]; exact Minimality.ChainTails3.omega35_gt_one hC
  rw [H025_eq] at hH
  have w1 := w1_alg (A025 x) (B025 x) (delta012 x) (o5_of x) (omega3 x) hAB hw hwm hH
  exact mul_neg_of_pos_of_neg (mul_pos (yf52_pos' F) w1) (F.neg 1 2 (by decide))

/-- `z5 - z2` at `E = x2 - x0` in frame form. -/
theorem dl5 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫ =
      A025 x * (Yf x 5 1 - 1) - B025 x * Yf x 5 0 + Yf x 5 2 * delta012 x := by
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  have r5 := Minimality.Cell2LC.hrep x F 5
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  unfold A025 B025 delta012
  rw [g00, g01, g02, g11, g12, y0, y1, y2]
  set e0 := x 0 - x 1 with he0
  set e2 := x 2 - x 1 with he2
  set e6 := x 6 - x 1 with he6
  have c02 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c06 : ⟪e6, e0⟫ = ⟪e0, e6⟫ := real_inner_comm e0 e6
  have c26 : ⟪e6, e2⟫ = ⟪e2, e6⟫ := real_inner_comm e2 e6
  have hE : x 2 - x 0 = e2 - e0 := by simp only [he0, he2]; abel
  rw [← inner_sub_left, show x 5 - x 2 = (oblX0 x 5 • e0 + oblX2 x 5 • e2 + oblX6 x 5 • e6) - e2 by
    rw [← r5]; simp only [he2]; abel, hE]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, c02, c06, c26]
  ring

theorem n6_V025 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 6, -V025 x⟫ =
      (A025 x * (Yf x 5 1 - 1) - B025 x * Yf x 5 0 + Yf x 5 2 * delta012 x) * F.f 6 (x 0) := by
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  have e5 := b17_frep F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide), ← y0, ← y1, ← y2] at e5
  have ho5 := yf52_mul_o5 F
  rw [inner_neg_right, inner_N_V025 F 6, F.zero 6 2 (by decide)]
  linear_combination (A025 x * (F.f 6 (x 0) - F.f 6 (x 1)) - B025 x * F.f 6 (x 1)) * ho5 -
    (A025 x + B025 x) * e5

theorem n6_W_pos (F : S0xFac 9 s0x_S24 x) (hz : ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫) :
    0 < ⟪F.N 6, -V025 x⟫ := by
  rw [n6_V025 F]
  have := dl5 F
  have h60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  exact mul_pos_of_neg_of_neg (by linarith) h60

/-- **S3.**  The six facet signs at `W = -V025 x`. -/
theorem s3_signs (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hr : 1 < oblX6 x 3)
    (hq : oblX2 x 3 ≤ 1) (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1)
    (h23 : ⟪x 2, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫)
    (hm : 0 < o5_of x * A025 x + delta012 x) :
    0 < ⟪F.N 7, -V025 x⟫ ∧ ⟪F.N 4, -V025 x⟫ < 0 ∧ ⟪F.N 1, -V025 x⟫ < 0 ∧
      0 < ⟪F.N 6, -V025 x⟫ ∧ ⟪F.N 0, -V025 x⟫ < 0 ∧ ⟪F.N 5, -V025 x⟫ < 0 := by
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hAB : 0 < A025 x + B025 x := by unfold A025 B025; linarith
  have hH := H025_pos F hO hC hr hq hD h23
  have hz := (e_rows_strict F hO hr hq hD h23).2
  exact ⟨n7_W_pos F hH, n4_W_neg F hC hH hAB, n1_W_neg F hC hH hAB, n6_W_pos F hz,
    n0_W_neg F hAB, n5_W_neg F hm⟩

/-- `hD` from `BoxL2` (`n7.V012 > 0`), as in `T246B.t246m_close`. -/
theorem hD_of_boxL2 (F : S0xFac 9 s0x_S24 x) (hb7 : 0 < ⟪F.N 7, V012 x⟫) :
    omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1 := by
  have hV : V012 x = T246B.vec x ![Gm x 1 1 - Gm x 0 1, Gm x 0 0 - Gm x 0 1, 0] := by
    simp [T246B.vec, V012_eq]
  obtain ⟨e7, hm⟩ := T246B.pair7 F ![Gm x 1 1 - Gm x 0 1, Gm x 0 0 - Gm x 0 1, 0]
  rw [hV, e7] at hb7
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hb7
  have := pos_of_mul_pos_right hb7 hm.le
  linarith

/-- **S3 on the context** `CoreRestDomain x F s t ∧ BoxL2 x F` (with `0 < m + delta` in cleared form). -/
theorem s3_of_ctx {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hbox : ChainAssembly.BoxL2 x F) (hm : 0 < o5_of x * A025 x + delta012 x) :
    0 < ⟪F.N 7, -V025 x⟫ ∧ ⟪F.N 4, -V025 x⟫ < 0 ∧ ⟪F.N 1, -V025 x⟫ < 0 ∧
      0 < ⟪F.N 6, -V025 x⟫ ∧ ⟪F.N 0, -V025 x⟫ < 0 ∧ ⟪F.N 5, -V025 x⟫ < 0 := by
  have hr1 : 1 < Yf x 3 2 := Minimality.A8.r_gt_of_n7_pos hCR hbox.2
  obtain ⟨hq, -, -, hA, -⟩ := Minimality.A11.crown_data_of_rgt1 hCR hr1
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr1
  exact s3_signs F hCR.1 (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR) hr' hq'
    (hD_of_boxL2 F hbox.2) hA.2.1 hm

/-! ## 4. S4: depth identities at `W` -/

noncomputable def Z17 (x : Fin 7 → ℝ³) : ℝ := (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / A025 x
noncomputable def T17 (x : Fin 7 → ℝ³) : ℝ := B025 x / A025 x
noncomputable def del17 (x : Fin 7 → ℝ³) : ℝ := delta012 x / A025 x
noncomputable def rho17 (x : Fin 7 → ℝ³) : ℝ := ((-Gm x 0 2) + T17 x * (-Gm x 1 2)) / Z17 x
noncomputable def R17 (x : Fin 7 → ℝ³) : ℝ :=
  Gm x 2 2 - (rho17 x ^ 2 * Z17 x + del17 x ^ 2 * A025 x) / (1 + T17 x)
noncomputable def P17 (x : Fin 7 → ℝ³) : ℝ := (o5_of x - rho17 x) * Z17 x / (1 + T17 x)
noncomputable def S17 (x : Fin 7 → ℝ³) : ℝ := R17 x - rho17 x * P17 x
noncomputable def Q17 (x : Fin 7 → ℝ³) : ℝ := (Yf x 3 0 + Yf x 3 1 - 1) / Yf x 3 2
noncomputable def N17 (x : Fin 7 → ℝ³) : ℝ := (Yf x 4 0 + Yf x 4 1 - 1) / Yf x 4 2
/-- `W` normalised to last frame coordinate `1` (A17's `W`). -/
noncomputable def Wn (x : Fin 7 → ℝ³) : ℝ³ := (Yf x 5 2 * (A025 x + B025 x))⁻¹ • -V025 x

theorem gm10 (x : Fin 7 → ℝ³) : Gm x 1 0 = Gm x 0 1 := by
  simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
theorem gm20 (x : Fin 7 → ℝ³) : Gm x 2 0 = Gm x 0 2 := by
  simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
theorem gm21 (x : Fin 7 → ℝ³) : Gm x 2 1 = Gm x 1 2 := by
  simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm

theorem inner_e0_V025 (x : Fin 7 → ℝ³) :
    ⟪x 0 - x 1, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * Gm x 0 0 +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * Gm x 0 1 +
      (-(Yf x 5 2 * (A025 x + B025 x))) * Gm x 0 2 := by
  rw [V025, emb_frameE_eq, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rfl

theorem inner_e2_V025 (x : Fin 7 → ℝ³) :
    ⟪x 2 - x 1, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * Gm x 0 1 +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * Gm x 1 1 +
      (-(Yf x 5 2 * (A025 x + B025 x))) * Gm x 1 2 := by
  rw [V025, emb_frameE_eq, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← gm10 x]
  rfl

theorem inner_e6_V025 (x : Fin 7 → ℝ³) :
    ⟪x 6 - x 1, V025 x⟫ =
      (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) * Gm x 0 2 +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) * Gm x 1 2 +
      (-(Yf x 5 2 * (A025 x + B025 x))) * Gm x 2 2 := by
  rw [V025, emb_frameE_eq, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← gm20 x, ← gm21 x]
  rfl

/-- the unfolded Gram entries through `A, B, C`. -/
theorem gm_AB (x : Fin 7 → ℝ³) :
    Gm x 0 0 = B025 x + Gm x 0 1 ∧ Gm x 1 1 = A025 x + Gm x 0 1 ∧ Gm x 1 2 = delta012 x + Gm x 0 2 := by
  exact ⟨by unfold B025; ring, by unfold A025; ring, by unfold delta012; ring⟩

theorem depth_z0 (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0) (hAB : A025 x + B025 x ≠ 0)
    (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) : ⟪x 0 - x 1, Wn x⟫ = P17 x := by
  obtain ⟨e00, e11, e12⟩ := gm_AB x
  rw [Wn, inner_smul_right, inner_neg_right, inner_e0_V025]
  simp only [P17, rho17, Z17, T17]
  simp only [e00, e11, e12] at hZ ⊢
  field_simp
  ring

theorem depth_z2 (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0) (hAB : A025 x + B025 x ≠ 0)
    (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) : ⟪x 2 - x 1, Wn x⟫ = P17 x := by
  have h := depth_z0 hk hA hAB hZ
  have e : ⟪x 2 - x 1, V025 x⟫ = ⟪x 0 - x 1, V025 x⟫ := by
    rw [inner_e2_V025, inner_e0_V025]; unfold A025 B025 delta012; ring
  rw [Wn, inner_smul_right, inner_neg_right] at h ⊢
  rw [e]; exact h

theorem depth_z6 (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0) (hAB : A025 x + B025 x ≠ 0)
    (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) : ⟪x 6 - x 1, Wn x⟫ = S17 x := by
  obtain ⟨e00, e11, e12⟩ := gm_AB x
  rw [Wn, inner_smul_right, inner_neg_right, inner_e6_V025]
  simp only [S17, R17, P17, rho17, Z17, T17, del17]
  simp only [e00, e11, e12] at hZ ⊢
  field_simp
  ring

/-- `z_v - z_0 = (a + b - 1) P + c S` at `Wn` (frame coordinates of `x v`). -/
theorem depth_lin (F : S0xFac 9 s0x_S24 x) (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0)
    (hAB : A025 x + B025 x ≠ 0) (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) (v : Fin 7) :
    ⟪x v - x 0, Wn x⟫ = (Yf x v 0 + Yf x v 1 - 1) * P17 x + Yf x v 2 * S17 x := by
  obtain ⟨y0, y1, y2⟩ := yf_obl F v
  have r := Minimality.Cell2LC.hrep x F v
  have z0 := depth_z0 hk hA hAB hZ
  have z2 := depth_z2 hk hA hAB hZ
  have z6 := depth_z6 hk hA hAB hZ
  have e : x v - x 0 = (x v - x 1) - (x 0 - x 1) := by abel
  rw [e, inner_sub_left, r, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, z0, z2, z6, y0, y1, y2]
  ring

theorem depth_z3 (F : S0xFac 9 s0x_S24 x) (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0)
    (hAB : A025 x + B025 x ≠ 0) (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) :
    ⟪x 3 - x 0, Wn x⟫ = Yf x 3 2 * (R17 x + (Q17 x - rho17 x) * P17 x) := by
  have hr : Yf x 3 2 ≠ 0 := (yf32_pos' F).ne'
  rw [depth_lin F hk hA hAB hZ 3]
  simp only [S17, Q17]
  field_simp
  ring

theorem depth_z4 (F : S0xFac 9 s0x_S24 x) (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0)
    (hAB : A025 x + B025 x ≠ 0) (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) :
    ⟪x 4 - x 0, Wn x⟫ = Yf x 4 2 * (R17 x + (N17 x - rho17 x) * P17 x) := by
  have hr : Yf x 4 2 ≠ 0 := (yf42_pos' F).ne'
  rw [depth_lin F hk hA hAB hZ 4]
  simp only [S17, N17]
  field_simp
  ring

theorem depth_z5 (F : S0xFac 9 s0x_S24 x) (hk : Yf x 5 2 ≠ 0) (hA : A025 x ≠ 0)
    (hAB : A025 x + B025 x ≠ 0) (hZ : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) :
    ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * (R17 x + (o5_of x - rho17 x) * P17 x) := by
  rw [depth_lin F hk hA hAB hZ 5]
  simp only [S17]
  have ho := yf52_mul_o5 F
  linear_combination (-(P17 x)) * ho

/-- S4 with all hypotheses from the facet data. -/
theorem depth_all (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ⟪x 0 - x 1, Wn x⟫ = P17 x ∧ ⟪x 2 - x 1, Wn x⟫ = P17 x ∧ ⟪x 6 - x 1, Wn x⟫ = S17 x ∧
    ⟪x 3 - x 0, Wn x⟫ = Yf x 3 2 * (R17 x + (Q17 x - rho17 x) * P17 x) ∧
    ⟪x 4 - x 0, Wn x⟫ = Yf x 4 2 * (R17 x + (N17 x - rho17 x) * P17 x) ∧
    ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * (R17 x + (o5_of x - rho17 x) * P17 x) := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have hk : Yf x 5 2 ≠ 0 := (yf52_pos' F).ne'
  have hA' : A025 x ≠ 0 := hA.ne'
  have hAB : A025 x + B025 x ≠ 0 := by unfold A025 B025; linarith
  have hZ := hM.ne'
  exact ⟨depth_z0 hk hA' hAB hZ, depth_z2 hk hA' hAB hZ, depth_z6 hk hA' hAB hZ,
    depth_z3 F hk hA' hAB hZ, depth_z4 F hk hA' hAB hZ, depth_z5 F hk hA' hAB hZ⟩

end Minimality.B17W
