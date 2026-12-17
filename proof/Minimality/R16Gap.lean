module

public import Minimality.R16Lex
public import Minimality.Type24OffOB1J64

/-!
# R16Gap: on Cell 1 (`q ≤ 1`, `r < 1`) with hole rows `0, 1` the first disjunct of `L3aDisj` always holds

`D1 = ⟪x3 - x6, x2 - x0⟫ = q G11 + (q - p) h01 - p G00 - (1 - r) h02 + (1 - r) h12` and, with
`λ0 = p c - (1 - r)(1 - a) ≥ 0` (from `p + r ≥ 1`, `a + c > 1`),
`c D1 = λ0 R0 + (1 - r) R1 + (1 - r)(c - ω3 (a + b - 1)) G11 + (1 - r)(a + b + c - 1) h01 + c (1 - r)(1 + ω3) h12`,
where `c - ω3 (a + b - 1) > 0` is the shape fact
`p c - (q + r - 1)(a + b - 1) = (a + b + c - 1)(1 - q) + t (c (d + e - 1) - f (a + b - 1)) > 0` (facet `025` at `x4`).
No `R16` bit is used.
-/

@[expose] public section

namespace Minimality.R16Gap

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.FootView126
open Minimality.LexCell Minimality.LC126Red Minimality.T24.ResidueRows Minimality.TailK2Close Minimality.T24.TailCerts
open Minimality.CoverOB1 Minimality.Frame

/-- Shape fact: `p c - (q + r - 1)(a + b - 1) > 0`. -/
theorem shape_core {p q r a b c d e f s t : ℝ} (hp3 : p - 1 = s * (a - 1) + t * (d - 1))
    (hq3 : q = s * b + t * e) (hr3 : r = s * c + t * f) (ht : 0 < t) (hq : q ≤ 1) (hb : 0 < b)
    (hac : 1 < a + c) (hc4 : f * (a + b - 1) < c * (d + e - 1)) :
    0 < p * c - (q + r - 1) * (a + b - 1) := by
  have he : p * c - (q + r - 1) * (a + b - 1) =
      (a + b + c - 1) * (1 - q) + t * (c * (d + e - 1) - f * (a + b - 1)) := by
    linear_combination c * hp3 - (a + b - 1) * hr3 + c * hq3
  rw [he]
  have h1 : 0 ≤ (a + b + c - 1) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < t * (c * (d + e - 1) - f * (a + b - 1)) := mul_pos ht (by linarith)
  linarith

/-- `λ0 = p c - (1 - r)(1 - a) ≥ 0` from `1 - r ≤ p`, `1 - a < c`, `r ≤ 1`. -/
theorem lam0_core {p r a c : ℝ} (hp : 0 < p) (hc : 0 < c) (hac : 1 < a + c) (hr : r ≤ 1) (hpr : 1 - r ≤ p) :
    (1 - r) * (1 - a) ≤ p * c := by
  rcases le_or_gt 1 a with ha | ha
  · nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 ha), mul_pos hp hc]
  · nlinarith [mul_le_mul_of_nonneg_right hpr (sub_nonneg.2 ha.le), mul_le_mul_of_nonneg_left
      (show 1 - a ≤ c by linarith) hp.le]

/-- **Pure core.**  Rows `R0`, `R1` + shape ⇒ `D1 > 0`. -/
theorem d1_core {p q r a b c o3 g00 g11 h01 h02 h12 : ℝ} (hp : 0 < p) (hc : 0 < c) (hb : 0 < b)
    (hac : 1 < a + c) (hr : r < 1) (hl0 : (1 - r) * (1 - a) ≤ p * c) (ho3 : o3 * p = q + r - 1) (ho3p : 0 < o3)
    (hsh : 0 < p * c - (q + r - 1) * (a + b - 1))
    (hg11 : 0 < g11) (h01p : 0 ≤ h01) (h12p : 0 ≤ h12)
    (R0 : 0 ≤ -g00 + o3 * g11 + (o3 - 1) * h01)
    (R1 : 0 ≤ (a - 1) * g00 + b * o3 * g11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12) :
    0 < q * g11 + (q - p) * h01 - p * g00 - (1 - r) * h02 + (1 - r) * h12 := by
  have hl0 : 0 ≤ p * c - (1 - r) * (1 - a) := by linarith
  have hk : 0 < c - o3 * (a + b - 1) := by
    have : p * (c - o3 * (a + b - 1)) = p * c - (q + r - 1) * (a + b - 1) := by
      linear_combination (-(a + b - 1)) * ho3
    exact pos_of_mul_pos_right (this ▸ hsh) hp.le
  have key : c * (q * g11 + (q - p) * h01 - p * g00 - (1 - r) * h02 + (1 - r) * h12) =
      (p * c - (1 - r) * (1 - a)) * (-g00 + o3 * g11 + (o3 - 1) * h01) +
      (1 - r) * ((a - 1) * g00 + b * o3 * g11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12) +
      (1 - r) * (c - o3 * (a + b - 1)) * g11 + (1 - r) * (a + b + c - 1) * h01 +
      c * (1 - r) * (1 + o3) * h12 := by
    linear_combination (-c * (g11 + h01)) * ho3
  have t1 := mul_nonneg hl0 R0
  have t2 := mul_nonneg (sub_nonneg.2 hr.le) R1
  have t3 : 0 < (1 - r) * (c - o3 * (a + b - 1)) * g11 := mul_pos (mul_pos (by linarith) hk) hg11
  have t4 : 0 ≤ (1 - r) * (a + b + c - 1) * h01 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) h01p
  have t5 : 0 ≤ c * (1 - r) * (1 + o3) * h12 :=
    mul_nonneg (mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)) h12p
  have : 0 < c * (q * g11 + (q - p) * h01 - p * g00 - (1 - r) * h02 + (1 - r) * h12) := by
    rw [key]; linarith
  exact pos_of_mul_pos_right this hc.le

variable {x : Fin 7 → ℝ³}

/-- `D1` in frame coordinates. -/
theorem d1_eq' (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3 - x 6, x 2 - x 0⟫ = Yf x 3 1 * Gm x 1 1 + (Yf x 3 1 - Yf x 3 0) * (-Gm x 0 1) -
      Yf x 3 0 * Gm x 0 0 - (1 - Yf x 3 2) * (-Gm x 0 2) + (1 - Yf x 3 2) * (-Gm x 1 2) := by
  have hE := frameE_det_ne_of_fac F
  have T := Minimality.T24.M4.type24OfFac F
  have y0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have e3 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      (oblX6 x 3 - 1) • (x 6 - x 1) := by
    conv_lhs => rw [T.rep 3]
    rw [sub_smul, one_smul]; abel
  have e2 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have key : ∀ (u v w : ℝ³) (X Y Z : ℝ), ⟪X • u + Y • v + Z • w, v - u⟫ =
      X * ⟪u, v⟫ - X * ⟪u, u⟫ + Y * ⟪v, v⟫ - Y * ⟪u, v⟫ + Z * ⟪v, w⟫ - Z * ⟪u, w⟫ := by
    intro u v w X Y Z
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left]
    rw [real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]; ring
  rw [e3, e2, key, y0, y1, y2, g00, g11, g01, g02, g12]
  ring

/-- **Gap 1 closed.**  Cell 1 (`q ≤ 1`, `r < 1`) + `p + r ≥ 1` + OB1 + `CbarIn` + hole rows ⇒ first disjunct of
`L3aDisj`: `0 < ⟪x3 - x6, x2 - x0⟫`. -/
theorem l3a1_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 < 1) (hpr : 1 ≤ Yf x 3 0 + Yf x 3 2) :
    0 < ⟪x 3 - x 6, x 2 - x 0⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have y30 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y31 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y32 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y40 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y41 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have y42 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have hp := H.p30
  have hb := H.p41
  have hc := H.p42
  have ho3 : omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
    have hp' : oblX0 x 3 ≠ 0 := y30 ▸ hp.ne'
    rw [y30, y31, y32]; unfold omega3; exact div_mul_cancel₀ _ hp'
  have hac : 1 < Yf x 4 0 + Yf x 4 2 := by
    have h4 := hC.2.1
    unfold omega4 at h4
    rw [y40, y42]; rw [y41] at hb
    have := (div_pos_iff_of_pos_right hb).mp h4
    linarith
  have c0 : Yf x 3 0 - 1 = s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
    have h := congr_fun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_zero] at h
    linarith
  have c1 : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have h := congr_fun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have c2 : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hc4 : Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) < Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) := by
    have := H.c4
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2] at this
    nlinarith [this]
  have hsh := shape_core c0 c1 c2 ht hq hb hac hc4
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have q010 := gm_quad F 0 1 0 (by norm_num)
  have hG11 : 0 < Gm x 1 1 := by linarith
  have ho3p : 0 < omega3 x := hC.1
  rw [d1_eq' F]
  exact d1_core hp hc hb hac hr (lam0_core hp hc hac hr.le (by linarith)) ho3 ho3p hsh hG11 (by linarith) (by linarith) hR.1 hR.2.1

/-- `D2 = ⟪x3 - x2, x6 - x0⟫` in frame coordinates (mirror of `d1_eq`). -/
theorem d2_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 3 - x 2, x 6 - x 0⟫ = Yf x 3 2 * Gm x 2 2 + (Yf x 3 2 - Yf x 3 0) * (-Gm x 0 2) -
      Yf x 3 0 * Gm x 0 0 - (1 - Yf x 3 1) * (-Gm x 0 1) + (1 - Yf x 3 1) * (-Gm x 1 2) := by
  have hE := frameE_det_ne_of_fac F
  have T := Minimality.T24.M4.type24OfFac F
  have y0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have e3 : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + oblX6 x 3 • (x 6 - x 1) +
      (oblX2 x 3 - 1) • (x 2 - x 1) := by
    conv_lhs => rw [T.rep 3]
    rw [sub_smul, one_smul]; abel
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have key : ∀ (u v w : ℝ³) (X Y Z : ℝ), ⟪X • u + Y • v + Z • w, v - u⟫ =
      X * ⟪u, v⟫ - X * ⟪u, u⟫ + Y * ⟪v, v⟫ - Y * ⟪u, v⟫ + Z * ⟪w, v⟫ - Z * ⟪u, w⟫ := by
    intro u v w X Y Z
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left]
    rw [real_inner_comm v u, real_inner_comm w u]; ring
  rw [e3, e2, key, y0, y1, y2, g00, g22, g01, g02, g12]
  ring

/-- **Gap 1, mirror (`R15`).**  `r ≤ 1`, `q < 1`, `p + q ≥ 1` + OB1 + `CbarIn` + hole rows `4, 5` ⇒ second
disjunct of `L3aDisj`: `0 < ⟪x3 - x2, x6 - x0⟫`. -/
theorem l3a2_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hr : Yf x 3 2 ≤ 1) (hq : Yf x 3 1 < 1) (hpq : 1 ≤ Yf x 3 0 + Yf x 3 1) :
    0 < ⟪x 3 - x 2, x 6 - x 0⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have y30 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y31 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y32 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  have y50 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have y51 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have y52 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have hp := H.p30
  have hf := H.p52
  have he := H.p51
  have ho3 : omega3 x * Yf x 3 0 = Yf x 3 2 + Yf x 3 1 - 1 := by
    have hp' : oblX0 x 3 ≠ 0 := y30 ▸ hp.ne'
    rw [y30, y31, y32]; unfold omega3; rw [div_mul_cancel₀ _ hp']; ring
  have hde : 1 < Yf x 5 0 + Yf x 5 1 := by
    have h5 := hC.2.2.1
    unfold omega5 at h5
    rw [y50, y51]; rw [y52] at hf
    have := (div_pos_iff_of_pos_right hf).mp h5
    linarith
  have c0 : Yf x 3 0 - 1 = t * (Yf x 5 0 - 1) + s * (Yf x 4 0 - 1) := by
    have h := congr_fun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_zero] at h
    linarith
  have c1 : Yf x 3 1 = t * Yf x 5 1 + s * Yf x 4 1 := by
    have h := congr_fun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have c2 : Yf x 3 2 = t * Yf x 5 2 + s * Yf x 4 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hb5 : Yf x 4 1 * (Yf x 5 0 + Yf x 5 2 - 1) < Yf x 5 1 * (Yf x 4 0 + Yf x 4 2 - 1) := by
    have := H.b5
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at this
    nlinarith [this]
  have hsh := shape_core c0 c2 c1 hs hr hf hde hb5
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have q001 := gm_quad F 0 0 1 (by norm_num)
  have hG22 : 0 < Gm x 2 2 := by linarith
  have ho3p : 0 < omega3 x := hC.1
  rw [d2_eq F]
  have R5 := hR.2.2.2
  exact d1_core hp he hf hde hq (lam0_core hp he hde hq.le (by linarith)) ho3 ho3p hsh hG22 (by linarith) (by linarith) hR.2.2.1
    (by linarith)

/-! ### Consumer forms: `r16_lexAny` / `r15_lexAny` without the `L3aDisj` hypothesis -/

/-- **R16 on Cell 1 without `L3aDisj`**: the first disjunct is supplied by `d1_pos`. -/
theorem r16_lexAny_rows (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 < 1) (hpr : 1 ≤ Yf x 3 0 + Yf x 3 2)
    (h12 : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : R16 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : Gen.LexAny F := by
  have hE := frameE_det_ne_of_fac F
  have y32 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  exact R16Lex.r16_lexAny F hO hC (y32 ▸ hr) h12 (l3a1_pos F hs ht hx3 hO hC hR hq hr hpr) hR16

/-- **R15 on Cell 1 without `L3aDisj`** (mirror): the second disjunct is supplied by `d2_pos`. -/
theorem r15_lexAny_rows (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hr : Yf x 3 2 ≤ 1) (hq : Yf x 3 1 < 1) (hpq : 1 ≤ Yf x 3 0 + Yf x 3 1)
    (h12 : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR15 : R15 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : Gen.LexAny F := by
  have hE := frameE_det_ne_of_fac F
  have y31 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  exact R16Lex.r15_lexAny F hO hC (y31 ▸ hq) h12 (l3a2_pos F hs ht hx3 hO hC hR hr hq hpq) hR15

/-! ### Gap 2: the tie `h12 = h02` (lex view `x0 - x2`, tilt `x1 - x6`, rim `1-2-5-3-6`)

At the tie the `a295a` tilt `x6 - x1` puts `6` lex-above `1`: the quadruple `0, 1, 6, 3` is a weak double peak, so
`a295a` fails at every tie point.  The reversed tilt `x1 - x6` turns facets `012`, `025` up; the rim becomes
`1-2-5-3-6` with peak `1`, `2 < 1`, `6 <lex 1` (level 2), `3 < 6`; the vertex `5` needs `z5 < z2` or `z5 < z3`. -/

/-- The tie rim `1-2-5-3-6`. -/
def rimTie : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]

theorem rimTie_inj : Function.Injective rimTie := by
  intro a b h; revert a b h; decide

theorem rimTie_cyc : S0xCycUD s0x_S24 rimTie {0, 1, 2, 3, 4, 8} {5, 6, 7} := by decide

/-- **Tie leaf (general form).**  Type 24 + `A126 > 0`, `B126 ≥ 0` + `346` down at `V126` + `r ≤ 1` + `ω5 > 0` +
`z2 < z1`, `z6 ≤ z1` (tie allowed), `z3 < z6` at `x0 - x2` and `z5 < z2 ∨ z5 < z3` ⇒ `LexAny`. -/
theorem lexAny_tie_gen (F : S0xFac 9 s0x_S24 x) (hA : 0 < A126 x) (hB : 0 ≤ B126 x)
    (h5 : 0 < omega5 x) (hr : oblX6 x 3 ≤ 1) (h8 : ⟪F.N 8, V126 x⟫ < 0)
    (hz21 : ⟪x 2 - x 1, x 0 - x 2⟫ < 0) (hz61 : ⟪x 6 - x 1, x 0 - x 2⟫ ≤ 0)
    (hz63 : 0 < ⟪x 3 - x 6, x 2 - x 0⟫)
    (hz5 : ⟪x 5 - x 2, x 0 - x 2⟫ < 0 ∨ ⟪x 5 - x 3, x 0 - x 2⟫ < 0) : Gen.LexAny F := by
  have h8' := R16Lex.n8_up F hA hB hr h8
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h16 : x 1 - x 6 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hq16 := real_inner_self_pos.mpr h16
  refine ⟨5, inferInstance, rimTie, {0, 1, 2, 3, 4, 8}, {5, 6, 7}, x 0 - x 2, x 1 - x 6, x 1 - x 6,
    by norm_num, rimTie_inj, rimTie_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨R16Lex.zero_of_mem F (by decide) (by decide),
        Or.inl (R16Lex.up_of_mem F (by decide) (by decide))⟩
    · exact Or.inl (R16Lex.up_of_mem F (by decide) (by decide))
    · refine Or.inr ⟨R16Lex.zero_of_mem F (by decide) (by decide), Or.inl ?_⟩
      have := R16Lex.n2_tilt F h5
      have e : x 1 - x 6 = -(x 6 - x 1) := by abel
      rw [e, inner_neg_right]; linarith
    · exact Or.inl (R16Lex.up_of_mem F (by decide) (by decide))
    · exact Or.inl (R16Lex.up_of_mem F (by decide) (by decide))
    · left
      have : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
      rw [this, inner_sub_right]; linarith [h8'.1, h8'.2]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · left
      have := R16Lex.up_of_mem F (t := 5) (i := 2) (j := 0) (by decide) (by decide)
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · left
      have := R16Lex.up_of_mem F (t := 6) (i := 2) (j := 0) (by decide) (by decide)
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
    · left
      have := R16Lex.up_of_mem F (t := 7) (i := 2) (j := 0) (by decide) (by decide)
      have e : x 0 - x 2 = -(x 2 - x 0) := by abel
      rw [e, inner_neg_right, neg_neg]; exact this
  · refine Minimality.T24.OSpec.robUniLex_of_mx _ {0} (by decide) ?_
    intro v hv
    have r1 : rimTie 1 = 2 := rfl
    have r0 : rimTie 0 = 1 := rfl
    have r2 : rimTie 2 = 5 := rfl
    have r3 : rimTie 3 = 3 := rfl
    have r4 : rimTie 4 = 6 := rfl
    rcases Minimality.T24.OSpec.zmod5_all v with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hv
    · left
      have e : (1 : ZMod 5) - 1 = 0 := by decide
      rw [e]; simp only [r1, r0, LexLt3]
      left
      rw [← inner_sub_left]
      have e2 : x 1 - x 2 = -(x 2 - x 1) := by abel
      rw [e2, inner_neg_left]; linarith
    · have e1 : (2 : ZMod 5) - 1 = 1 := by decide
      have e3 : (2 : ZMod 5) + 1 = 3 := by decide
      rw [e1, e3]; simp only [r1, r2, r3, LexLt3]
      rcases hz5 with h | h
      · left; left
        rw [← inner_sub_left]
        have e2 : x 2 - x 5 = -(x 5 - x 2) := by abel
        rw [e2, inner_neg_left]; linarith
      · right; left
        rw [← inner_sub_left]
        have e2 : x 3 - x 5 = -(x 5 - x 3) := by abel
        rw [e2, inner_neg_left]; linarith
    · right
      have e3 : (3 : ZMod 5) + 1 = 4 := by decide
      rw [e3]; simp only [r3, r4, LexLt3]
      left
      rw [← inner_sub_left]
      have e2 : x 0 - x 2 = -(x 2 - x 0) := by abel
      have e6 : x 6 - x 3 = -(x 3 - x 6) := by abel
      rw [e2, inner_neg_right, e6, inner_neg_left, neg_neg]; exact hz63
    · right
      have e4 : (4 : ZMod 5) + 1 = 0 := by decide
      rw [e4]; simp only [r4, r0, LexLt3]
      rw [← inner_sub_left, ← inner_sub_left]
      have e2 : x 1 - x 6 = -(x 6 - x 1) := by abel
      rcases lt_or_eq_of_le hz61 with h | h
      · left; rw [e2, inner_neg_left]; linarith
      · right; refine ⟨by rw [e2, inner_neg_left, h, neg_zero], Or.inl ?_⟩
        exact hq16

/-- **R16 at `h12 ≤ h02` (tie included)**, given `z5 < z2 ∨ z5 < z3` at `x0 - x2`: `LexAny` (view `x0 - x2`, tilt
`x1 - x6`).  `L3aDisj` disjunct 1 from `l3a1_pos`. -/
theorem r16_lexAny_tie (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : HoleRows x) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 < 1) (hpr : 1 ≤ Yf x 3 0 + Yf x 3 2)
    (h12 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ ⟪x 2 - x 1, x 6 - x 1⟫)
    (hz5 : ⟪x 5 - x 2, x 0 - x 2⟫ < 0 ∨ ⟪x 5 - x 3, x 0 - x 2⟫ < 0)
    (hR16 : R16 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : Gen.LexAny F := by
  have hE := frameE_det_ne_of_fac F
  have y32 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, frameY_eq_obl hE 3]
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hO
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hp21 := real_inner_self_pos.mpr h21
  refine lexAny_tie_gen F hA hB.le hC.2.2.1 (y32 ▸ hr.le) hR16.2.2.2.2.1 ?_ ?_
    (l3a1_pos F hs ht hx3 hO hC hR hq hr hpr) hz5
  · have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 0 - x 1)]
    linarith [hO.1]
  · have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 0 - x 1), real_inner_comm (x 2 - x 1)]
    linarith

end Minimality.R16Gap
