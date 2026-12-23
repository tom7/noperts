module

public import Minimality.A49
public import Minimality.Oct9Par

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j
open Minimality.A42lt Minimality.Split38 Minimality.A49

/-!
# Astra A49 sec. 1: `PltLeft ∧ t ≥ 1 → t = 1 ∧ DoubleTie8`

View 1 (rim `0-1-6-3-5`, up `{0,2,5,6,7}`) at `W = -R + η u` (`η = f8(x2) / f8(x5)`, common tangent of facets 6
and 8), tilt `T = x2 - x6`: survivor `u . W ≤ 0`.  Since `W` is parallel to `Z = -D + μ S` (`μ = n6(D) / n6(S)`),
this gives `(1 - μ) D.u ≥ μ v.u`.  View 2 (rim `1-2-3-4-6`, up `{5,7,8}`) at `u`, tilts `-A`: survivor `D.u ≤ 0`,
`v.u ≥ 0`; with `0 < μ < 1` both vanish.  For `t > 1` the tilts `(-v, -A)` close.
Notation: `A = x0-x1, B = x2-x1, C = x6-x1, R = x3-x2, S = x3-x6, u = x3-x5, v = x3-x4, D = x4-x6, M = x4-x0,
N = x5-x0, y = x2-x5, P = A + ω3 C, P' = A + ω3 B`.
-/

namespace Minimality.A49s1

variable {x : Fin 7 → ℝ³}

/-- The part of `PltLeft` that sec. 1 uses (`RedA`, `a < 1`, `1 < D4H`, `0 < Fv F 3 (Hh x)` are not needed). -/
def Sec1Ctx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Facts x F s t ∧ Open38 x ∧ Yf x 3 0 < Yf x 5 0 ∧ 0 ≤ ⟪F.N 8, x 2 - x 0⟫

theorem ctx_of_pltLeft {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PltLeft x F s t) : Sec1Ctx x F s t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

/-! ## pure algebra -/

/-- Gram form in the frame `A, B, C` (`A.B = -i, A.C = -j, B.C = -k`). -/
def Gq (g i j k X Y a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  a0 * b0 * g - (a0 * b1 + a1 * b0) * i - (a0 * b2 + a2 * b0) * j + a1 * b1 * X -
    (a1 * b2 + a2 * b1) * k + a2 * b2 * Y

theorem pp_nonneg {g i j k X Y p q r w : ℝ} (hwp : w * p = q + r - 1) (hr : 0 < r) (hq : q ≤ 1)
    (hw : 0 < w) (hRP : 0 ≤ Gq g i j k X Y p (q - 1) r 1 w 0) (hPP : 0 ≤ Gq g i j k X Y 1 w 0 1 w 0) :
    0 ≤ Gq g i j k X Y 1 0 w 1 w 0 := by
  have key : r * Gq g i j k X Y 1 0 w 1 w 0 =
      w * Gq g i j k X Y p (q - 1) r 1 w 0 + (1 - q) * Gq g i j k X Y 1 w 0 1 w 0 -
        (w * p - (q + r - 1)) * (g - w * i) := by unfold Gq; ring
  have h0 : w * p - (q + r - 1) = 0 := by linarith
  rw [h0, zero_mul, sub_zero] at key
  have : 0 ≤ r * Gq g i j k X Y 1 0 w 1 w 0 := by
    rw [key]; exact add_nonneg (mul_nonneg hw.le hRP) (mul_nonneg (by linarith) hPP)
  exact (mul_nonneg_iff_of_pos_left hr).1 this

private theorem ra_nonneg {g i j k X Y p q r w : ℝ} (hw : 0 < w) (hp : 0 < p) (hr : 0 < r) (hq : q ≤ 1)
    (hi : 0 ≤ i) (hk : 0 ≤ k) (hX : 0 < X) (hRP : 0 ≤ Gq g i j k X Y p (q - 1) r 1 w 0) :
    0 ≤ Gq g i j k X Y p (q - 1) r 1 0 0 := by
  have key : Gq g i j k X Y p (q - 1) r 1 0 0 =
      Gq g i j k X Y p (q - 1) r 1 w 0 + w * (p * i + (1 - q) * X + r * k) := by unfold Gq; ring
  rw [key]
  exact add_nonneg hRP (mul_nonneg hw.le (add_nonneg (add_nonneg (mul_nonneg hp.le hi)
    (mul_nonneg (by linarith) hX.le)) (mul_nonneg hr.le hk)))

private theorem sa_pos {g i j k X Y p q r w : ℝ} (hwp : w * p = q + r - 1) (hp : 0 < p) (hq : 0 < q) (hr : 1 < r)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hg : 0 < g)
    (hPP : 0 ≤ Gq g i j k X Y 1 0 w 1 w 0) : 0 < Gq g i j k X Y p q (r - 1) 1 0 0 := by
  have key : Gq g i j k X Y p q (r - 1) 1 0 0 = p * Gq g i j k X Y 1 0 w 1 w 0 + (r - 1) * i + q * j +
      p * w ^ 2 * k + (w * p - (q + r - 1)) * (i + j) := by unfold Gq; ring
  have h0 : w * p - (q + r - 1) = 0 := by linarith
  rw [h0, zero_mul, add_zero] at key
  have t1 := mul_nonneg hp.le hPP
  have t2 := mul_nonneg (mul_nonneg hp.le (sq_nonneg w)) hk
  rcases hi.lt_or_eq with hi' | hi'
  · rw [key]; linarith only [mul_pos (by linarith : (0:ℝ) < r - 1) hi', mul_nonneg hq.le hj, hr, t1, t2, hi', hq, hj]
  rcases hj.lt_or_eq with hj' | hj'
  · rw [key]; linarith only [mul_pos hq hj', mul_nonneg (by linarith : (0:ℝ) ≤ r - 1) hi, hr, t1, t2, hq, hj', hi]
  subst hi' hj'
  unfold Gq; linarith only [mul_pos hp hg, hp, hg]

private theorem sp_pos {g i j k X Y p q r w : ℝ} (hwp : w * p = q + r - 1) (hq : 0 ≤ q) (hr : 1 < r) (hw : 0 < w)
    (hPP' : 0 ≤ Gq g i j k X Y 1 0 w 1 w 0) (hPP : 0 < Gq g i j k X Y 1 0 w 1 0 w) :
    0 < Gq g i j k X Y p q (r - 1) 1 0 w := by
  have key : w * Gq g i j k X Y p q (r - 1) 1 0 w = q * Gq g i j k X Y 1 0 w 1 w 0 +
      (r - 1) * Gq g i j k X Y 1 0 w 1 0 w + (w * p - (q + r - 1)) * Gq g i j k X Y 1 0 0 1 0 w := by
    unfold Gq; ring
  have h0 : w * p - (q + r - 1) = 0 := by linarith
  rw [h0, zero_mul, add_zero] at key
  have : 0 < w * Gq g i j k X Y p q (r - 1) 1 0 w := by
    rw [key]; linarith only [mul_nonneg hq hPP', mul_pos (by linarith : (0:ℝ) < r - 1) hPP, hr, hq, hPP', hPP]
  exact pos_of_mul_pos_right this hw.le

private theorem se_nonpos {g i j k X Y p q r w : ℝ} (hwp : w * p = q + r - 1) (hp : 0 < p) (hq0 : 0 < q) (hq : q ≤ 1) (hr : 1 < r)
    (hw : 0 < w) (hi : 0 ≤ i) (hk : 0 ≤ k) (hX : 0 < X)
    (hRP : 0 ≤ Gq g i j k X Y p (q - 1) r 1 w 0) (hEP : Gq g i j k X Y (-1) 1 0 1 w 0 ≤ 0) :
    Gq g i j k X Y p q (r - 1) (-1) 1 0 ≤ 0 := by
  have h0 : w * p - (q + r - 1) = 0 := by linarith
  have e1 : Gq g i j k X Y p q (r - 1) (-1) 1 0 = -p * (-Gq g i j k X Y (-1) 1 0 1 w 0) -
      (r - 1) * (X + i + k - j) - (w * p - (q + r - 1)) * (X + i) := by unfold Gq; ring
  have e2 : p * (-Gq g i j k X Y (-1) 1 0 1 w 0) + r * (X + i + k - j) = Gq g i j k X Y p (q - 1) r 1 w 0 +
      (1 - q) * (1 + w) * X + (r + p + q - 1) * i + r * (1 + w) * k - (w * p - (q + r - 1)) * X := by
    unfold Gq; ring
  rw [h0, zero_mul, sub_zero] at e1 e2
  have hT : 0 ≤ p * (-Gq g i j k X Y (-1) 1 0 1 w 0) + r * (X + i + k - j) := by
    rw [e2]
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - q) (by linarith : (0:ℝ) ≤ 1 + w)) hX.le
    have := mul_nonneg (by linarith : (0:ℝ) ≤ r + p + q - 1) hi
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ r) (by linarith : (0:ℝ) ≤ 1 + w)) hk
    linarith
  have key : r * Gq g i j k X Y p q (r - 1) (-1) 1 0 = -p * (-Gq g i j k X Y (-1) 1 0 1 w 0) -
      (r - 1) * (p * (-Gq g i j k X Y (-1) 1 0 1 w 0) + r * (X + i + k - j)) := by rw [e1]; ring
  have : r * Gq g i j k X Y p q (r - 1) (-1) 1 0 ≤ 0 := by
    rw [key]
    have := mul_nonneg hp.le (neg_nonneg.2 hEP)
    have := mul_nonneg (by linarith : (0:ℝ) ≤ r - 1) hT
    linarith
  by_contra hc; push Not at hc
  have := mul_pos (by linarith : (0:ℝ) < r) hc
  linarith

private theorem sy_neg {g i j k X Y p q r w m d e f : ℝ} (hw : 0 < w) (hmw : 1 < m * w) (hmf : f * m = d + e - 1)
    (hf : 0 < f) (he : e ≤ 1)
    (hSA : 0 < Gq g i j k X Y p q (r - 1) 1 0 0) (hSP : 0 < Gq g i j k X Y p q (r - 1) 1 0 w)
    (hSE : Gq g i j k X Y p q (r - 1) (-1) 1 0 ≤ 0) :
    Gq g i j k X Y p q (r - 1) (-d) (1 - e) (-f) < 0 := by
  have key : w * Gq g i j k X Y p q (r - 1) (-d) (1 - e) (-f) =
      w * (1 - e) * Gq g i j k X Y p q (r - 1) (-1) 1 0 - f * Gq g i j k X Y p q (r - 1) 1 0 w -
        f * (m * w - 1) * Gq g i j k X Y p q (r - 1) 1 0 0 +
        w * (f * m - (d + e - 1)) * Gq g i j k X Y p q (r - 1) 1 0 0 := by unfold Gq; ring
  have h0 : f * m - (d + e - 1) = 0 := by linarith
  rw [h0, mul_zero, zero_mul, add_zero] at key
  have : w * Gq g i j k X Y p q (r - 1) (-d) (1 - e) (-f) < 0 := by
    rw [key]
    have := mul_nonneg (mul_nonneg hw.le (by linarith : (0:ℝ) ≤ 1 - e)) (neg_nonneg.2 hSE)
    have := mul_pos hf hSP
    have := mul_nonneg (mul_nonneg hf.le (by linarith : (0:ℝ) ≤ m * w - 1)) hSA.le
    linarith
  exact neg_of_mul_neg_right this hw.le

private theorem mp_pos {g i j k X Y w a b c d e f : ℝ} (hw : 0 < w) (hi : 0 ≤ i) (hk : 0 ≤ k) (hb : 0 < b)
    (he : 0 < e) (hPP' : 0 ≤ Gq g i j k X Y 1 0 w 1 w 0) (hmir : g + j ≤ w * (Y + j))
    (hPP : 0 < Gq g i j k X Y 1 0 w 1 0 w) (hk2 : 0 < e * c - b * f)
    (hk12 : 0 < e * (a + c - 1) - b * (d + f - 1)) (hNP : 0 ≤ Gq g i j k X Y (d - 1) e f 1 0 w) :
    0 < Gq g i j k X Y (a - 1) b c 1 0 w := by
  have hA0 : 0 ≤ g - w * j := by
    unfold Gq at hPP'
    linarith only [mul_nonneg hw.le hi, mul_nonneg (mul_nonneg hw.le hw.le) hk, hPP', hw, hi, hk]
  have hAC : g - w * j ≤ w * Y - j := by linarith
  have hC0 : 0 < w * Y - j := by
    have e : Gq g i j k X Y 1 0 w 1 0 w = (g - w * j) + w * (w * Y - j) := by unfold Gq; ring
    rw [e] at hPP
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hw.le (neg_nonneg.2 hc), hmir, hPP, hc, hw]
  have key : e * Gq g i j k X Y (a - 1) b c 1 0 w - b * Gq g i j k X Y (d - 1) e f 1 0 w =
      (e * (a - 1) - b * (d - 1)) * (g - w * j) + (e * c - b * f) * (w * Y - j) := by unfold Gq; ring
  have hpos : 0 < (e * (a - 1) - b * (d - 1)) * (g - w * j) + (e * c - b * f) * (w * Y - j) := by
    rcases le_or_gt 0 (e * (a - 1) - b * (d - 1)) with h1 | h1
    · linarith only [mul_nonneg h1 hA0, mul_pos hk2 hC0, h1, hA0, hk2, hC0]
    · have : (e * (a - 1) - b * (d - 1)) * (w * Y - j) ≤ (e * (a - 1) - b * (d - 1)) * (g - w * j) :=
        mul_le_mul_of_nonpos_left hAC h1.le
      have e2 : (e * (a - 1) - b * (d - 1)) * (w * Y - j) + (e * c - b * f) * (w * Y - j) =
          (e * (a + c - 1) - b * (d + f - 1)) * (w * Y - j) := by ring
      linarith only [mul_pos hk12 hC0, this, hk12, hC0]
  have : 0 < e * Gq g i j k X Y (a - 1) b c 1 0 w := by linarith only [mul_nonneg hb.le hNP, key, hpos, hb, hNP]
  exact pos_of_mul_pos_right this he.le

private theorem n8y_pure {p q r d e f m a8 b8 φ : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 1 < r) (hφ : 0 < φ)
    (e83 : p * a8 + q * b8 + r * φ = φ) (hJI : a8 ≤ b8) (hm : p + q < m * (r - 1))
    (hmf : f * m = d + e - 1) (hf : 0 < f) (he : e ≤ 1) : d * a8 + e * b8 + f * φ < b8 := by
  have hm0 : 0 < m := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.2 hc) (by linarith : (0:ℝ) ≤ r - 1), hr, hp, hq, hm,
      hc]
  have s1 : (p + q) * a8 ≤ (1 - r) * φ := by linarith only [mul_nonneg hq.le (sub_nonneg.2 hJI), e83, hq, hJI]
  have s2 : 0 < -m * a8 - φ := by
    have : 0 < (p + q) * (-m * a8 - φ) := by
      linarith only [mul_le_mul_of_nonneg_left s1 hm0.le, mul_pos hφ (sub_pos.2 hm), s1, hm0, hφ,
        hm]
    exact pos_of_mul_pos_right this (by linarith)
  have key : b8 - (d * a8 + e * b8 + f * φ) = f * (-m * a8 - φ) + (1 - e) * (b8 - a8) := by
    linear_combination a8 * hmf
  linarith only [mul_pos hf s2, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - e) (sub_nonneg.2 hJI),
    he, key, hf, s2, hJI]

theorem lam_pure {p q r a b c d e f a6 ψ c6 a7 κ a8 b8 φ : ℝ}
    (hp : 0 < p) (hq1 : q ≤ 1) (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (hd : p < d) (he : e < q) (hfr : f < r) (hψ : 0 < ψ) (hκ : 0 < κ) (hφ : 0 < φ)
    (hq : 0 < q)
    (e63 : p * a6 + q * ψ + r * c6 = ψ) (e65 : d * a6 + e * ψ + f * c6 = ψ)
    (e73 : p * a7 + (q + r) * κ = κ) (h74 : a * a7 + (b + c) * κ < κ)
    (e83 : p * a8 + q * b8 + r * φ = φ) (e84 : a * a8 + b * b8 + c * φ = φ) (h82 : b8 < φ)
    (hJI : a8 ≤ b8) :
    0 < a6 ∧ 0 < a * a6 + b * ψ + (c - 1) * c6 := by
  have s1 : p * (b + c - 1) < a * (q + r - 1) := by
    have e : κ * (p * (b + c - 1) - a * (q + r - 1)) = p * (a * a7 + (b + c) * κ - κ) := by
      linear_combination (-a) * e73
    have h' : κ * (p * (b + c - 1) - a * (q + r - 1)) < 0 := by
      rw [e]; exact mul_neg_of_pos_of_neg hp (by linarith)
    linarith [neg_of_mul_neg_right h' hκ.le]
  have s2 : 0 < a * q - b * p := by
    have e : (a * q - b * p) * (φ - b8) = φ * (a * (q + r - 1) - p * (b + c - 1)) := by
      linear_combination (-a) * e83 + p * e84
    have : 0 < (a * q - b * p) * (φ - b8) := by rw [e]; exact mul_pos hφ (by linarith)
    exact pos_of_mul_pos_left this (by linarith)
  have s3 : 1 < c := by
    have e : (p + q) * (c - 1) * φ = (a + b) * (r - 1) * φ + (a * q - b * p) * (b8 - a8) := by
      linear_combination (p + q) * e84 - (a + b) * e83
    have : 0 < (p + q) * (c - 1) * φ := by
      rw [e]
      have := mul_pos (mul_pos (by linarith only [ha, hb, hr] : (0:ℝ) < a + b) (by linarith only [ha, hb, hr] : (0:ℝ) < r - 1)) hφ
      have := mul_nonneg s2.le (sub_nonneg.2 hJI)
      linarith
    have h2 : 0 < (p + q) * (c - 1) := pos_of_mul_pos_left this hφ.le
    have := pos_of_mul_pos_right h2 (by linarith)
    linarith
  have s4 : 0 < a6 := by
    have hid : (r * d - p * f) * a6 = ψ * (r * (1 - e) - f * (1 - q)) := by
      linear_combination r * e65 - f * e63
    have h1 : 0 < r * d - p * f := by
      linarith only [mul_pos (by linarith : (0:ℝ) < r) (sub_pos.2 hd),
        mul_pos hp (sub_pos.2 hfr), hr, hd, hp, hfr]
    have h2 : 0 < r * (1 - e) - f * (1 - q) := by
      linarith only [mul_pos (by linarith : (0:ℝ) < r) (sub_pos.2 he),
        mul_nonneg (sub_pos.2 hfr).le (by linarith : (0:ℝ) ≤ 1 - q), hr, he, hfr, hq1]
    have : 0 < (r * d - p * f) * a6 := by rw [hid]; exact mul_pos hψ h2
    exact pos_of_mul_pos_right this h1.le
  refine ⟨s4, ?_⟩
  rcases le_or_gt 0 c6 with hc6 | hc6
  · linarith only [mul_pos ha s4, mul_pos hb hψ, mul_nonneg (by linarith : (0:ℝ) ≤ c - 1) hc6, s3, ha, s4, hb, hψ, hc6]
  · have e : p * (a * a6 + b * ψ + (c - 1) * c6) =
        a * ψ * (1 - q) + p * b * ψ + (-c6) * (a * r - p * (c - 1)) := by
      linear_combination a * e63
    have h1 : p * b < a * r - p * (c - 1) := by linarith only [mul_nonneg ha.le (by linarith : (0:ℝ) ≤ 1 - q), hq1, s1, ha]
    have : 0 < p * (a * a6 + b * ψ + (c - 1) * c6) := by
      rw [e]
      have := mul_nonneg (mul_nonneg ha.le hψ.le) (by linarith : (0:ℝ) ≤ 1 - q)
      have := mul_pos (mul_pos hp hb) hψ
      have := mul_pos (neg_pos.2 hc6) (by linarith only [mul_pos hp hb, h1, hp, hb] : (0:ℝ) < a * r - p * (c - 1))
      linarith
    exact pos_of_mul_pos_right this hp.le

theorem ec_pure {a b c d e f χ c2 σ b3 c3 : ℝ} (hχ : 0 < χ) (hσ : 0 < σ) (hf : 0 < f)
    (h24 : (a + b - 1) * χ + c * c2 < 0) (e25 : (d + e - 1) * χ + f * c2 = 0)
    (e34 : (a - 1) * σ + b * b3 + c * c3 = 0) (e35 : (d - 1) * σ + e * b3 + f * c3 = 0) (h32 : b3 < σ) :
    0 < e * c - b * f := by
  have s1 : f * (a + b - 1) - c * (d + e - 1) < 0 := by
    have hid : χ * (f * (a + b - 1) - c * (d + e - 1)) = f * ((a + b - 1) * χ + c * c2) := by
      linear_combination (-c) * e25
    have : χ * (f * (a + b - 1) - c * (d + e - 1)) < 0 := by rw [hid]; exact mul_neg_of_pos_of_neg hf h24
    exact neg_of_mul_neg_right this hχ.le
  have s2 : (e * c - b * f) * (b3 - σ) = σ * (f * (a + b - 1) - c * (d + e - 1)) := by
    linear_combination (-f) * e34 + c * e35
  by_contra hc; push Not at hc
  have := mul_nonneg_of_nonpos_of_nonpos hc (by linarith : b3 - σ ≤ 0)
  rw [s2] at this
  linarith only [mul_pos hσ (neg_pos.2 s1), this, hσ, s1]

private theorem k12_pure {a b c d e f ζ b4 : ℝ} (hζ : 0 < ζ) (hb : 0 < b) (e44 : (a + c - 1) * ζ + b * b4 = 0)
    (h45 : (d + f - 1) * ζ + e * b4 < 0) : 0 < e * (a + c - 1) - b * (d + f - 1) := by
  have hid : ζ * (e * (a + c - 1) - b * (d + f - 1)) = -(b * ((d + f - 1) * ζ + e * b4)) := by
    linear_combination e * e44
  have : 0 < ζ * (e * (a + c - 1) - b * (d + f - 1)) := by
    rw [hid]; exact neg_pos.2 (mul_neg_of_pos_of_neg hb h45)
  exact pos_of_mul_pos_right this hζ.le

/-! ## cross product: two vectors orthogonal to two independent normals -/

theorem cross_ne {n m b : ℝ³} (hn : n ≠ 0) (hc : ⟪n, b⟫ = 0) (hd : ⟪m, b⟫ ≠ 0) :
    cross n m ≠ 0 := by
  intro h
  have e := eq_smul_of_cross_eq_zero hn h
  rw [e, real_inner_smul_left, hc, mul_zero] at hd
  exact hd rfl

theorem par_uv {n m W Z : ℝ³} (hc : cross n m ≠ 0) (hWn : ⟪W, n⟫ = 0) (hWm : ⟪W, m⟫ = 0)
    (hZn : ⟪Z, n⟫ = 0) (hZm : ⟪Z, m⟫ = 0) (u X : ℝ³) :
    ⟪u, W⟫ * ⟪X, Z⟫ = ⟪u, Z⟫ * ⟪X, W⟫ := by
  obtain ⟨s1, rfl⟩ := eq_smul_cross_of_perp hc hWn hWm
  obtain ⟨s2, rfl⟩ := eq_smul_cross_of_perp hc hZn hZm
  simp only [real_inner_smul_right]; ring

/-! ## frame coordinates -/

theorem gram_cv (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪capView x a0 a1 a2, capView x b0 b1 b2⟫ =
      Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) a0 a1 a2 b0 b1 b2 := by
  simp only [capView, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  unfold Gq gG gI gJ gK gX gY; ring

section coords
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem vS3 (v w : Fin 7) (b0 b1 b2 : ℝ) (hw : x w - x 1 = capView x b0 b1 b2) :
    x v - x w = capView x (Yf x v 0 - b0) (Yf x v 1 - b1) (Yf x v 2 - b2) := by
  rw [show x v - x w = (x v - x 1) - (x w - x 1) by abel, hxY F v, hw]; simp only [capView]; module

theorem vS4 (v w : Fin 7) :
    x v - x w = capView x (Yf x v 0 - Yf x w 0) (Yf x v 1 - Yf x w 1) (Yf x v 2 - Yf x w 2) := by
  rw [show x v - x w = (x v - x 1) - (x w - x 1) by abel, hxY F v, hxY F w]; simp only [capView]; module

end coords

theorem vSm (w : Fin 7) (a0 a1 a2 : ℝ) (hv : x w - x 1 = capView x a0 a1 a2) :
    x 2 - x w = capView x (0 - a0) (1 - a1) (0 - a2) := by
  rw [show x 2 - x w = (x 2 - x 1) - (x w - x 1) by abel, hv]; simp only [capView]; module

private theorem cvA : x 0 - x 1 = capView x 1 0 0 := by simp [capView]
theorem cvB : x 2 - x 1 = capView x 0 1 0 := by simp [capView]
theorem cvC : x 6 - x 1 = capView x 0 0 1 := by simp [capView]
theorem cvP : (x 0 - x 1) + omega3 x • (x 6 - x 1) = capView x 1 0 (omega3 x) := by simp [capView]
theorem cvP' : (x 0 - x 1) + omega3 x • (x 2 - x 1) = capView x 1 (omega3 x) 0 := by simp [capView]

section facts
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem vR : x 3 - x 2 = capView x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) := by
  have := vS3 F 3 2 0 1 0 cvB; simpa using this
private theorem vS : x 3 - x 6 = capView x (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1) := by
  have := vS3 F 3 6 0 0 1 cvC; simpa using this
omit F in
private theorem vE : x 2 - x 0 = capView x (-1) 1 0 := by
  have := vSm (x := x) 0 1 0 0 cvA; simpa using this
theorem vY : x 2 - x 5 = capView x (-Yf x 5 0) (1 - Yf x 5 1) (-Yf x 5 2) := by
  have := vSm 5 _ _ _ (hxY F 5); simpa using this
theorem vM : x 4 - x 0 = capView x (Yf x 4 0 - 1) (Yf x 4 1) (Yf x 4 2) := by
  have := vS3 F 4 0 1 0 0 cvA; simpa using this
theorem vN : x 5 - x 0 = capView x (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) := by
  have := vS3 F 5 0 1 0 0 cvA; simpa using this

/-- all Gram facts used below, `Sec1Ctx` context -/
theorem gram_facts (h : Sec1Ctx x F s t) :
    0 ≤ ⟪x 3 - x 2, x 0 - x 1⟫ ∧ ⟪x 3 - x 6, x 2 - x 5⟫ < 0 ∧ ⟪x 0 - x 1, x 3 - x 5⟫ < 0 ∧
    0 < ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := by
  have hF := h.1
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hr := h38_hr hF
  have hq1 := h38_hq hF
  have hw := w_pos hCR
  have hwp := w_mul_p F
  obtain ⟨hp, hq, hr0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hα : Yf x 3 0 < Yf x 5 0 := h.2.2.1
  have hβ : Yf x 5 1 < Yf x 3 1 := (eq_fr F hF h.2.1).1
  have hγ : Yf x 5 2 < Yf x 3 2 := f_lt_r_a42 F hF h.2.1 hα
  have hi := gI_nn hO
  have hj := gJ_nn hO
  have hk := gK_nn hO
  have hg := gG_pos F (x := x)
  have hX := gX_pos F (x := x)
  -- R . P' >= 0, E . P' <= 0
  obtain ⟨-, -, -, hRP⟩ := Minimality.A33Rows.crown_pack hCR hr
  have hCA := (Minimality.A11.crown_data_of_rgt1 hCR hr).2.2.2.1
  have hEP : ⟪x 2 - x 0, bE9 x⟫ ≤ 0 := by rw [inner_sub_left]; linarith [hCA.1]
  rw [vR F, cvP', gram_cv] at hRP
  rw [vE, bE9, gram_cv] at hEP
  -- P' . P' >= 0, P . P > 0
  have hPP' : 0 ≤ Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 (omega3 x) 0 1 (omega3 x) 0 := by
    rw [← gram_cv]; exact real_inner_self_nonneg
  have hPne : capView x 1 0 (omega3 x) ≠ 0 := by
    intro h0
    have e := congrArg (fun z => ⟪F.N 0, z⟫) h0
    simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub, inner_zero_right] at e
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e
    have := F.neg 0 6 (by decide)
    linarith only [mul_pos hw (neg_pos.2 this), e, hw, this]
  have hPP : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 0 (omega3 x) 1 0 (omega3 x) := by
    rw [← gram_cv]; exact real_inner_self_pos.2 hPne
  have hPP0 := pp_nonneg hwp (by linarith) hq1 hw hRP hPP'
  -- (1) R . A >= 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vR F, cvA, gram_cv]; exact ra_nonneg hw hp hr0 hq1 hi hk hX hRP
  · have hSA := sa_pos hwp hp hq hr hi hj hk hg hPP0
    have hSP := sp_pos hwp hq.le hr hw hPP0 hPP
    have hSE := se_nonpos hwp hp hq hq1 hr hw hi hk hX hRP hEP
    have hmr := Minimality.B17.m_r_gt F hF.h2
    have hmf := yf52_mul_o5 F
    have hm0 : 0 < o5_of x := by
      by_contra hc; push Not at hc
      linarith only [mul_nonneg (neg_nonneg.2 hc) (by linarith : (0:ℝ) ≤ Yf x 3 2 - 1), hr,
        hp, he, hβ, hmr, hc]
    have hmw : 1 < o5_of x * omega3 x := by
      have : Yf x 3 0 < o5_of x * omega3 x * Yf x 3 0 := by
        have e : o5_of x * omega3 x * Yf x 3 0 = o5_of x * (Yf x 3 2 - 1) + o5_of x * Yf x 3 1 := by
          rw [mul_assoc, hwp]; ring
        rw [e]; linarith only [mul_pos hm0 hq, he, hβ, hmr, hm0, hq]
      nlinarith only [hwp, he, hβ, hr, hw, hmr]
    have := sy_neg (d := Yf x 5 0) hw hmw hmf hf (by linarith) hSA hSP hSE
    rw [vS F, vY F, gram_cv]; exact this
  · rw [cvA, vS4 F 3 5, gram_cv]
    unfold Gq
    linarith only [mul_pos (sub_pos.2 hα) hg, mul_nonneg (sub_pos.2 hβ).le hi,
      mul_nonneg (sub_pos.2 hγ).le hj, hα, hg, hβ, hi, hγ, hj]
  · -- M . P > 0
    have hmir := (mirror_rows hCR hq1).1
    have hNP := (mirror_rows hCR hq1).2
    rw [vN F, cvP, gram_cv] at hNP
    rw [vM F, cvP, gram_cv]
    have hmir' : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by unfold gG gJ gY; linarith
    -- facet 2, 3: e c > b f
    have hk2 : 0 < Yf x 5 1 * Yf x 4 2 - Yf x 4 1 * Yf x 5 2 := by
      have e24 := f_expand F 2 4
      have e25 := f_expand F 2 5
      have e34 := f_expand F 3 4
      have e35 := f_expand F 3 5
      rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e24 e25
      rw [F.zero 2 5 (by decide)] at e25
      rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at e34
      rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at e35
      have n24 := F.neg 2 4 (by decide)
      have n21 := F.neg 2 1 (by decide)
      have n31 := F.neg 3 1 (by decide)
      have n32 := F.neg 3 2 (by decide)
      exact ec_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0) (e := Yf x 5 1)
        (χ := -F.f 2 (x 1)) (c2 := F.f 2 (x 6) - F.f 2 (x 1)) (σ := -F.f 3 (x 1))
        (b3 := F.f 3 (x 2) - F.f 3 (x 1)) (c3 := F.f 3 (x 6) - F.f 3 (x 1)) (by linarith) (by linarith) hf
        (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32])
    have hk12 : 0 < Yf x 5 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2 - 1) := by
      have e44 := f_expand F 4 4
      have e45 := f_expand F 4 5
      rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44 e45
      rw [F.zero 4 4 (by decide)] at e44
      have n45 := F.neg 4 5 (by decide)
      have n41 := F.neg 4 1 (by decide)
      exact k12_pure (a := Yf x 4 0) (c := Yf x 4 2) (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2)
        (ζ := -F.f 4 (x 1)) (b4 := F.f 4 (x 2) - F.f 4 (x 1)) (by linarith) hb
        (by linarith) (by linarith)
    exact mp_pos hw hi hk hb he hPP0 hmir' hPP hk2 hk12 hNP

/-- `f8(x5) < f8(x2)` (A49 (1)). -/
private theorem n8y (h : Sec1Ctx x F s t) : F.f 8 (x 5) < F.f 8 (x 2) := by
  have hF := h.1
  have hr := h38_hr hF
  obtain ⟨hp, hq, -⟩ := yf_pos' F 3 (by decide)
  obtain ⟨-, -, hf⟩ := yf_pos' F 5 (by decide)
  have hβ : Yf x 5 1 < Yf x 3 1 := (eq_fr F hF h.2.1).1
  have hq1 := h38_hq hF
  have hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := h.2.2.2
  rw [F.inner_sub] at hJ
  have e3 := f_expand F 8 3
  have e5 := f_expand F 8 5
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 6 (by decide)] at e5
  have n1 := F.neg 8 1 (by decide)
  have := n8y_pure (a8 := F.f 8 (x 0) - F.f 8 (x 1)) (b8 := F.f 8 (x 2) - F.f 8 (x 1)) (φ := -F.f 8 (x 1))
    hp hq hr (by linarith only [n1, e3, hJ]) (by linarith only [n1, e3, hJ]) (by linarith only [n1, e3, hJ]) (Minimality.B17.m_r_gt F hF.h2) (yf52_mul_o5 F) hf
    (by linarith)
  linarith

/-- `f6(x6) < f6(x4)` (A49 (5), `λ > 0`) and `f6(x1) < f6(x0)` (`L > 0`). -/
private theorem lam6 (h : Sec1Ctx x F s t) : F.f 6 (x 6) < F.f 6 (x 4) ∧ F.f 6 (x 1) < F.f 6 (x 0) := by
  have hF := h.1
  have hr := h38_hr hF
  obtain ⟨hp, hq, -⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, -, -⟩ := yf_pos' F 5 (by decide)
  have hα : Yf x 3 0 < Yf x 5 0 := h.2.2.1
  have hβ : Yf x 5 1 < Yf x 3 1 := (eq_fr F hF h.2.1).1
  have hγ : Yf x 5 2 < Yf x 3 2 := f_lt_r_a42 F hF h.2.1 hα
  have hq1 := h38_hq hF
  have hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := h.2.2.2
  rw [F.inner_sub] at hJ
  have e63 := f_expand F 6 3
  have e65 := f_expand F 6 5
  have e64 := f_expand F 6 4
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e63
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e65
  rw [F.zero 6 2 (by decide)] at e64
  have e73 := f_expand F 7 3
  have e74 := f_expand F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e74
  have e83 := f_expand F 8 3
  have e84 := f_expand F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e83
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e84
  have n61 := F.neg 6 1 (by decide)
  have n71 := F.neg 7 1 (by decide)
  have n74 := F.neg 7 4 (by decide)
  have n81 := F.neg 8 1 (by decide)
  have n82 := F.neg 8 2 (by decide)
  obtain ⟨h1, h2⟩ := lam_pure (c := Yf x 4 2) (a6 := F.f 6 (x 0) - F.f 6 (x 1)) (ψ := -F.f 6 (x 1))
    (c6 := F.f 6 (x 6) - F.f 6 (x 1)) (a7 := F.f 7 (x 0) - F.f 7 (x 1)) (κ := -F.f 7 (x 1))
    (a8 := F.f 8 (x 0) - F.f 8 (x 1)) (b8 := F.f 8 (x 2) - F.f 8 (x 1)) (φ := -F.f 8 (x 1))
    hp hq1 hr ha hb hα hβ hγ (by linarith only [n61, n71, n81]) (by linarith only [n61, n71, n81]) (by linarith only [n61, n71, n81]) hq
    (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82]) (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82]) (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82]) (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82]) (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82]) (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82]) (by linarith only [e63, e65, e73, e74, n74, e83, e84, n82])
    (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- `C . u > 0` for `t ≥ 1` (A49 1d). -/
private theorem cu_pos (h : Sec1Ctx x F s t) (ht : 1 ≤ t) : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ := by
  have hF := h.1
  have hCR := h38_dom hF
  have hw := w_pos hCR
  obtain ⟨-, -, hAu, hMP⟩ := gram_facts F h
  have hNP := (mirror_rows hCR (h38_hq hF)).2
  have hx3 := h38_hx3 hF
  have hs := h38_hs hF
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3]; module
  have e1 : ⟪x 3 - x 5, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ =
      s * ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ +
        (t - 1) * ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := by
    rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪x 3 - x 5, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ =
      ⟪x 0 - x 1, x 3 - x 5⟫ + omega3 x * ⟪x 6 - x 1, x 3 - x 5⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm (x 0 - x 1), real_inner_comm (x 6 - x 1)]
  have : 0 < omega3 x * ⟪x 6 - x 1, x 3 - x 5⟫ := by
    linarith only [mul_pos hs hMP, mul_nonneg (by linarith : (0:ℝ) ≤ t - 1) hNP, ht, hAu, e1,
      e2, hs, hMP, hNP]
  exact pos_of_mul_pos_right this hw.le

end facts

/-! ## the closers -/

private theorem cl1 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (g1 : FD F b d e 1) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g8 : FD F b d e 8)
    (l01 : LL x b d e 0 1) (l36 : LL x b d e 3 6) (l53 : LL x b d e 5 3) : Gen.LexAny F := by
  refine gen_closer F c01635 (by norm_num) c01635_inj _ _ c01635_cyc b d e ?_ ?_
    [(0, 1), (3, 2), (4, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [l01, l36, l53]

private theorem cl2 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f5 : FU F b d e 5) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4)
    (g6 : FD F b d e 6) (l16 : LL x b d e 1 6) (l23 : LL x b d e 2 3)
    (l4 : LL x b d e 6 4 ∨ LL x b d e 3 4) : Gen.LexAny F := by
  rcases l4 with l4 | l4
  · refine gen_closer F c12346 (by norm_num) c12346_inj _ _ c12346_cyc b d e ?_ ?_
      [(0, 4), (1, 2), (4, 3)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      exacts [l16, l23, l4]
  · refine gen_closer F c12346 (by norm_num) c12346_inj _ _ c12346_cyc b d e ?_ ?_
      [(0, 4), (1, 2), (2, 3)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      exacts [l16, l23, l4]

theorem ll_sub {b d e : ℝ³} {v w : Fin 7} (h : ⟪x v - x w, b⟫ < 0) : LL x b d e v w :=
  ll_of_lt (by rw [inner_sub_left] at h; linarith)

/-! ## view 1: `W = -R + η u` -/

/-- `η = f8(x2) / f8(x5)` -/
noncomputable def eta (F : S0xFac 9 s0x_S24 x) : ℝ := F.f 8 (x 2) / F.f 8 (x 5)
/-- the common tangent `W = (x2 - x3) + η (x3 - x5)` of facets 6 and 8 -/
noncomputable def Wv (F : S0xFac 9 s0x_S24 x) : ℝ³ := (x 2 - x 3) + eta F • (x 3 - x 5)
/-- `μ = n6(D) / n6(S)` -/
noncomputable def mu (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 6, x 4 - x 6⟫ / ⟪F.N 6, x 3 - x 6⟫
/-- `Z = -D + μ S` -/
noncomputable def Zv (F : S0xFac 9 s0x_S24 x) : ℝ³ := (x 6 - x 4) + mu F • (x 3 - x 6)

section views
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem nW (t : Fin 9) :
    ⟪F.N t, Wv F⟫ = (F.f t (x 2) - F.f t (x 3)) + eta F * (F.f t (x 3) - F.f t (x 5)) := by
  simp only [Wv, inner_add_right, real_inner_smul_right, F.inner_sub]

private theorem iW (Z : ℝ³) : ⟪Z, Wv F⟫ = -⟪Z, x 3 - x 2⟫ + eta F * ⟪Z, x 3 - x 5⟫ := by
  rw [Wv, inner_add_right, real_inner_smul_right, show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right]

theorem nZ (t : Fin 9) :
    ⟪F.N t, Zv F⟫ = (F.f t (x 6) - F.f t (x 4)) + mu F * (F.f t (x 3) - F.f t (x 6)) := by
  simp only [Zv, inner_add_right, real_inner_smul_right, F.inner_sub]

theorem eta_bds (h : Sec1Ctx x F s t) : 0 < eta F ∧ eta F < 1 := by
  have h5 := F.neg 8 5 (by decide)
  have h2 := F.neg 8 2 (by decide)
  have hy := n8y F h
  exact ⟨div_pos_of_neg_of_neg h2 h5, (div_lt_one_of_neg h5).2 hy⟩

set_option maxHeartbeats 1000000 in
theorem uW_nonpos (h : Sec1Ctx x F s t) : ⟪x 3 - x 5, Wv F⟫ ≤ 0 := by
  by_contra hc; push Not at hc
  apply h38_hnl h.1
  obtain ⟨hη0, hη1⟩ := eta_bds F h
  have hF := h.1
  obtain ⟨hRA, hSy, hAu, -⟩ := gram_facts F h
  have hSR := Minimality.A33Rows.key_z36 (h38_dom hF) (h38_hr hF)
  obtain ⟨hp, -, hr0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hα : Yf x 3 0 < Yf x 5 0 := h.2.2.1
  have hβ : Yf x 5 1 < Yf x 3 1 := (eq_fr F hF h.2.1).1
  have hq1 := h38_hq hF
  have hl := l_pos_h F hF
  have hn4B := n4B_neg F hl
  have hη8 : eta F * F.f 8 (x 5) = F.f 8 (x 2) := by
    unfold eta; field_simp [(F.neg 8 5 (by decide)).ne]
  refine cl1 F (Wv F) (x 2 - x 6) (x 2 - x 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- 0 (012)
    refine lp_pos ?_
    rw [nW, F.zero 0 2 (by decide)]
    have := F.neg 0 3 (by decide); have := F.neg 0 5 (by decide)
    linarith only [mul_pos hη0 (neg_pos.2 this),
      mul_pos (sub_pos.2 hη1) (neg_pos.2 (F.neg 0 3 (by decide))), hη0, this, hη1]
  · -- 2 (025)
    refine lp_pos ?_
    rw [nW, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]
    linarith only [mul_pos (sub_pos.2 hη1) (neg_pos.2 (F.neg 2 3 (by decide))), hη1]
  · -- 5 (126): f5(x_v) = Y_v0 f5(x0)
    refine lp_pos ?_
    have e3 := f_expand F 5 3
    have e5 := f_expand F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3 e5
    rw [nW, F.zero 5 2 (by decide)]
    have n0 := F.neg 5 0 (by decide)
    have : F.f 5 (x 3) - F.f 5 (x 5) = (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) := by linarith
    rw [this]
    have e3' : F.f 5 (x 3) = Yf x 3 0 * F.f 5 (x 0) := by linarith
    rw [e3']
    linarith only [mul_pos (mul_pos hη0 (sub_pos.2 hα)) (neg_pos.2 n0), mul_pos hp (neg_pos.2 n0),
      hη0, hα, n0, hp]
  · -- 6 (235): tie, resolved by T
    refine lp_tie ?_ ?_
    · rw [nW, F.zero 6 2 (by decide), F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
    · rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  · -- 7 (236)
    refine lp_pos ?_
    rw [nW, F.zero 7 2 (by decide), F.zero 7 3 (by decide)]
    linarith only [mul_pos hη0 (neg_pos.2 (F.neg 7 5 (by decide))), hη0]
  · -- 1 (016): f1(x_v) = Y_v1 f1(x2)
    refine lp_pos ?_
    have e3 := f_expand F 1 3
    have e5 := f_expand F 1 5
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3 e5
    rw [nW]
    have n2 := F.neg 1 2 (by decide)
    have e : F.f 1 (x 2) - F.f 1 (x 3) + eta F * (F.f 1 (x 3) - F.f 1 (x 5)) =
        F.f 1 (x 2) * (1 - Yf x 3 1 + eta F * (Yf x 3 1 - Yf x 5 1)) := by
      rw [show F.f 1 (x 3) = Yf x 3 1 * F.f 1 (x 2) by linarith,
        show F.f 1 (x 5) = Yf x 5 1 * F.f 1 (x 2) by linarith]; ring
    rw [e]
    have : 0 < 1 - Yf x 3 1 + eta F * (Yf x 3 1 - Yf x 5 1) := by
      linarith only [mul_pos hη0 (sub_pos.2 hβ), hq1, hη0, hβ]
    linarith only [mul_pos (neg_pos.2 n2) this, n2, this]
  · -- 3 (0345)
    refine lp_pos ?_
    rw [nW, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]
    linarith [F.neg 3 2 (by decide)]
  · -- 4 (046)
    refine lp_pos ?_
    have e2 := f_expand F 4 2
    have e3 := f_expand F 4 3
    have e5 := f_expand F 4 5
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e5
    rw [nW]
    rw [F.inner_sub] at hn4B
    have n1 := F.neg 4 1 (by decide)
    have e : F.f 4 (x 2) - F.f 4 (x 3) + eta F * (F.f 4 (x 3) - F.f 4 (x 5)) =
        (-F.f 4 (x 1)) * ((eta F - 1) * Yf x 3 0 - eta F * Yf x 5 0 + (eta F - 1) * Yf x 3 2 -
          eta F * Yf x 5 2) + (F.f 4 (x 2) - F.f 4 (x 1)) * (1 - Yf x 3 1 + eta F * (Yf x 3 1 - Yf x 5 1)) := by
      rw [show F.f 4 (x 3) = F.f 4 (x 1) + Yf x 3 0 * (0 - F.f 4 (x 1)) +
          Yf x 3 1 * (F.f 4 (x 2) - F.f 4 (x 1)) + Yf x 3 2 * (0 - F.f 4 (x 1)) by linarith,
        show F.f 4 (x 5) = F.f 4 (x 1) + Yf x 5 0 * (0 - F.f 4 (x 1)) +
          Yf x 5 1 * (F.f 4 (x 2) - F.f 4 (x 1)) + Yf x 5 2 * (0 - F.f 4 (x 1)) by linarith]
      ring
    rw [e]
    have h1 : (eta F - 1) * Yf x 3 0 - eta F * Yf x 5 0 + (eta F - 1) * Yf x 3 2 - eta F * Yf x 5 2 < 0 := by
      linarith only [mul_pos (sub_pos.2 hη1) hp, mul_pos hη0 hd, mul_pos (sub_pos.2 hη1) hr0,
        mul_pos hη0 hf, hη1, hp, hη0, hd, hr0, hf]
    have h2 : 0 < 1 - Yf x 3 1 + eta F * (Yf x 3 1 - Yf x 5 1) := by
      linarith only [mul_pos hη0 (sub_pos.2 hβ), hq1, hη0, hβ]
    linarith only [mul_pos (neg_pos.2 n1) (neg_pos.2 h1), mul_pos (neg_pos.2 hn4B) h2, n1, h1,
      hn4B, h2]
  · -- 8 (346): tie, resolved by T
    refine lp_tie ?_ ?_
    · rw [nW, F.zero 8 3 (by decide)]; linarith
    · rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  · -- 0 < 1 : A . W < 0
    refine ll_sub ?_
    rw [iW, real_inner_comm (x 3 - x 2) (x 0 - x 1)]
    linarith only [mul_pos hη0 (neg_pos.2 hAu), hRA, hη0, hAu]
  · -- 3 < 6 : S . W < 0
    refine ll_sub ?_
    rw [iW]
    have e : ⟪x 3 - x 6, x 3 - x 5⟫ = ⟪x 3 - x 6, x 3 - x 2⟫ + ⟪x 3 - x 6, x 2 - x 5⟫ := by
      rw [← inner_add_right]; congr 1; abel
    rw [e]
    linarith only [mul_pos (sub_pos.2 hη1) hSR, mul_pos hη0 (neg_pos.2 hSy), hη1, hSR, hη0, hSy]
  · -- 5 < 3
    refine ll_sub ?_
    rw [show x 5 - x 3 = -(x 3 - x 5) by abel, inner_neg_left]; linarith

/-- `u . Z ≤ 0`, i.e. A49 (6): `(1 - μ) D.u ≥ μ v.u`, and `0 < μ < 1`. -/
private theorem uZ (h : Sec1Ctx x F s t) :
    0 < mu F ∧ mu F < 1 ∧ (1 - mu F) * ⟪x 4 - x 6, x 3 - x 5⟫ ≥ mu F * ⟪x 3 - x 4, x 3 - x 5⟫ := by
  have hW := uW_nonpos F h
  obtain ⟨h64, -⟩ := lam6 F h
  have hS6 : ⟪F.N 6, x 3 - x 6⟫ = -F.f 6 (x 6) := by rw [F.inner_sub, F.zero 6 3 (by decide)]; ring
  have hD6 : ⟪F.N 6, x 4 - x 6⟫ = F.f 6 (x 4) - F.f 6 (x 6) := F.inner_sub 6 4 6
  have n66 := F.neg 6 6 (by decide)
  have n64 := F.neg 6 4 (by decide)
  have hmu0 : 0 < mu F := by unfold mu; rw [hS6, hD6]; exact div_pos (by linarith) (by linarith)
  have hmu1 : mu F < 1 := by
    unfold mu; rw [hS6, hD6]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hmuS : mu F * ⟪F.N 6, x 3 - x 6⟫ = ⟪F.N 6, x 4 - x 6⟫ := by
    unfold mu; field_simp [(show ⟪F.N 6, x 3 - x 6⟫ ≠ 0 by rw [hS6]; linarith)]
  -- W, Z orthogonal to N6, N8
  have hWn6 : ⟪Wv F, F.N 6⟫ = 0 := by
    rw [real_inner_comm, nW, F.zero 6 2 (by decide), F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have hη8 : eta F * F.f 8 (x 5) = F.f 8 (x 2) := by
    unfold eta; field_simp [(F.neg 8 5 (by decide)).ne]
  have hWn8 : ⟪Wv F, F.N 8⟫ = 0 := by
    rw [real_inner_comm, nW, F.zero 8 3 (by decide)]; linarith
  have hZn6 : ⟪Zv F, F.N 6⟫ = 0 := by
    rw [real_inner_comm, Zv, inner_add_right, real_inner_smul_right, hmuS,
      show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_right]; ring
  have hZn8 : ⟪Zv F, F.N 8⟫ = 0 := by
    rw [real_inner_comm, nZ, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hc : cross (F.N 6) (F.N 8) ≠ 0 := by
    refine cross_ne (b := x 2 - x 3) ?_ ?_ ?_
    · intro h0
      have : ⟪F.N 6, x 4 - x 3⟫ = 0 := by rw [h0, inner_zero_left]
      rw [F.inner_sub, F.zero 6 3 (by decide)] at this; linarith
    · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
    · rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have key := par_uv hc hWn6 hWn8 hZn6 hZn8 (x 3 - x 5) (F.N 3)
  have hW3 : ⟪F.N 3, Wv F⟫ < 0 := by
    rw [nW, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hZ3 : ⟪F.N 3, Zv F⟫ < 0 := by
    rw [nZ, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    linarith only [mul_pos (sub_pos.2 hmu1) (neg_pos.2 (F.neg 3 6 (by decide))), hmu1]
  have hZu : ⟪x 3 - x 5, Zv F⟫ ≤ 0 := by
    by_contra hz; push Not at hz
    linarith only [mul_pos hz (neg_pos.2 hW3), mul_nonneg (neg_nonneg.2 hW) (neg_pos.2 hZ3).le,
      key, hz, hW3, hW, hZ3]
  have eZ : ⟪x 3 - x 5, Zv F⟫ = -(1 - mu F) * ⟪x 4 - x 6, x 3 - x 5⟫ + mu F * ⟪x 3 - x 4, x 3 - x 5⟫ := by
    rw [Zv, inner_add_right, real_inner_smul_right, show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_right,
      show x 3 - x 6 = (x 4 - x 6) + (x 3 - x 4) by abel, inner_add_right,
      real_inner_comm (x 4 - x 6), real_inner_comm (x 3 - x 4)]
    ring
  refine ⟨hmu0, hmu1, ?_⟩
  linarith

end views

/-! ## view 2 (rim `1-2-3-4-6` at `u`) and the claim -/

section view2
variable (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
include F

theorem n4u (h : Sec1Ctx x F s t) : ⟪F.N 4, x 3 - x 5⟫ = (t - 1) * F.f 4 (x 5) := by
  have hx3 := h38_hx3 h.1
  have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3]; module
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
    F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
  ring

/-- the facet signs at `u` shared by both resolutions -/
private theorem sgn_u (h : Sec1Ctx x F s t) :
    ⟪F.N 0, x 3 - x 5⟫ < 0 ∧ ⟪F.N 1, x 3 - x 5⟫ < 0 ∧ ⟪F.N 2, x 3 - x 5⟫ < 0 ∧ ⟪F.N 3, x 3 - x 5⟫ = 0 ∧
    ⟪F.N 6, x 3 - x 5⟫ = 0 ∧ 0 < ⟪F.N 5, x 3 - x 5⟫ ∧ 0 < ⟪F.N 7, x 3 - x 5⟫ ∧ 0 < ⟪F.N 8, x 3 - x 5⟫ := by
  have hF := h.1
  have hα : Yf x 3 0 < Yf x 5 0 := h.2.2.1
  have hβ : Yf x 5 1 < Yf x 3 1 := (eq_fr F hF h.2.1).1
  have hγ : Yf x 5 2 < Yf x 3 2 := f_lt_r_a42 F hF h.2.1 hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e3 := f_expand F 0 3
    have e5 := f_expand F 0 5
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3 e5
    rw [F.inner_sub]
    have : F.f 0 (x 3) - F.f 0 (x 5) = (Yf x 3 2 - Yf x 5 2) * F.f 0 (x 6) := by linarith only [e3, e5]
    rw [this]; exact mul_neg_of_pos_of_neg (sub_pos.2 hγ) (F.neg 0 6 (by decide))
  · have e3 := f_expand F 1 3
    have e5 := f_expand F 1 5
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3 e5
    rw [F.inner_sub]
    have : F.f 1 (x 3) - F.f 1 (x 5) = (Yf x 3 1 - Yf x 5 1) * F.f 1 (x 2) := by linarith
    rw [this]; exact mul_neg_of_pos_of_neg (sub_pos.2 hβ) (F.neg 1 2 (by decide))
  · rw [F.inner_sub, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]
  · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 3 (by decide)]; ring
  · rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 3 (by decide)]; ring
  · have e3 := f_expand F 5 3
    have e5 := f_expand F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3 e5
    rw [F.inner_sub]
    have : F.f 5 (x 3) - F.f 5 (x 5) = (Yf x 3 0 - Yf x 5 0) * F.f 5 (x 0) := by linarith
    rw [this]; exact mul_pos_of_neg_of_neg (sub_neg.2 hα) (F.neg 5 0 (by decide))
  · rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
  · rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]

private theorem view2 (h : Sec1Ctx x F s t) (ht : 1 ≤ t) (hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫)
    (hRu : 0 < ⟪x 3 - x 2, x 3 - x 5⟫) :
    ⟪x 4 - x 6, x 3 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, x 3 - x 5⟫ := by
  obtain ⟨s0, s1, s2, s3, s6, s5, s7, s8⟩ := sgn_u F h
  have hL := (lam6 F h).2
  have h4u := n4u F h
  have hA3 : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hA4 : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hA6 : 0 < ⟪F.N 6, x 0 - x 1⟫ := by rw [F.inner_sub]; linarith
  have n45 := F.neg 4 5 (by decide)
  by_contra hc
  apply h38_hnl h.1
  have l4 : LL x (x 3 - x 5) (-(x 0 - x 1)) (-(x 0 - x 1)) 6 4 ∨
      LL x (x 3 - x 5) (-(x 0 - x 1)) (-(x 0 - x 1)) 3 4 := by
    rcases not_and_or.1 hc with h1 | h1
    · push Not at h1
      left; refine ll_sub ?_
      rw [show x 6 - x 4 = -(x 4 - x 6) by abel, inner_neg_left]; linarith
    · push Not at h1
      right; exact ll_sub h1
  refine cl2 F (x 3 - x 5) (-(x 0 - x 1)) (-(x 0 - x 1)) (lp_pos s5) (lp_pos s7) (lp_pos s8)
    (lp_pos (by linarith)) (lp_pos (by linarith)) (lp_pos (by linarith))
    (lp_tie (by rw [s3]; ring) (by rw [inner_neg_right]; linarith)) ?_
    (lp_tie (by rw [s6]; ring) (by rw [inner_neg_right]; linarith)) ?_ ?_ l4
  · rcases ht.lt_or_eq with ht1 | ht1
    · refine lp_pos ?_
      rw [h4u]; linarith only [mul_pos (sub_pos.2 ht1) (neg_pos.2 n45), ht1, n45]
    · refine lp_tie ?_ ?_
      · rw [h4u, ← ht1]; ring
      · rw [inner_neg_right]; linarith
  · refine ll_sub ?_
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
  · refine ll_sub ?_
    rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith

private theorem view2' (h : Sec1Ctx x F s t) (ht : 1 < t) (hCu : 0 < ⟪x 6 - x 1, x 3 - x 5⟫)
    (hRu : 0 < ⟪x 3 - x 2, x 3 - x 5⟫) (hvu : ⟪x 3 - x 4, x 3 - x 5⟫ = 0) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s6, s5, s7, s8⟩ := sgn_u F h
  have h4u := n4u F h
  have hA3 : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have n45 := F.neg 4 5 (by decide)
  have hv3 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; ring
  have hv6 : ⟪F.N 6, x 3 - x 4⟫ = -F.f 6 (x 4) := by
    rw [F.inner_sub, F.zero 6 3 (by decide)]; ring
  have n64 := F.neg 6 4 (by decide)
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hvv : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  refine cl2 F (x 3 - x 5) (-(x 3 - x 4)) (-(x 0 - x 1)) (lp_pos s5) (lp_pos s7) (lp_pos s8)
    (lp_pos (by linarith)) (lp_pos (by linarith)) (lp_pos (by linarith))
    (lp_tie2 (by rw [s3]; ring) (by rw [inner_neg_right, hv3]; ring) (by rw [inner_neg_right]; linarith))
    (lp_pos (by rw [h4u]; linarith only [mul_pos (sub_pos.2 ht) (neg_pos.2 n45), ht, n45]))
    (lp_tie (by rw [s6]; ring) (by rw [inner_neg_right, hv6]; linarith)) ?_ ?_ (Or.inr ?_)
  · refine ll_sub ?_
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith
  · refine ll_sub ?_
    rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith
  · refine ll_of_eq_lt ?_ ?_
    · have : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪x 3, x 3 - x 5⟫ - ⟪x 4, x 3 - x 5⟫ := inner_sub_left _ _ _
      linarith
    · have : ⟪x 3 - x 4, -(x 3 - x 4)⟫ = ⟪x 3, -(x 3 - x 4)⟫ - ⟪x 4, -(x 3 - x 4)⟫ := inner_sub_left _ _ _
      rw [inner_neg_right] at this
      linarith

end view2

/-- **A49 sec. 1**: on `Sec1Ctx` (so on `PltLeft`), `t ≥ 1` forces `t = 1` and the double tie (8). -/
private theorem sec1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : Sec1Ctx x F s t) (ht : 1 ≤ t) :
    t = 1 ∧ DoubleTie8 x := by
  have hW := uW_nonpos F h
  obtain ⟨hη0, -⟩ := eta_bds F h
  have hx := Minimality.H24.SAT.inj_of_fac F
  have huu : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hRu : 0 < ⟪x 3 - x 2, x 3 - x 5⟫ := by
    rw [iW, real_inner_comm (x 3 - x 2) (x 3 - x 5)] at hW
    nlinarith [mul_pos hη0 huu]
  have hCu := cu_pos F h ht
  obtain ⟨hDu, hvu⟩ := view2 F h ht hCu hRu
  obtain ⟨hmu0, hmu1, h6⟩ := uZ F h
  have hD : ⟪x 4 - x 6, x 3 - x 5⟫ = 0 := by
    nlinarith only [mul_nonneg hmu0.le hvu, mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hmu1).le hDu,
      h6, hmu0, hvu, hmu1, hDu]
  have hv : ⟪x 3 - x 4, x 3 - x 5⟫ = 0 := by
    rw [hD, mul_zero] at h6
    have : mu F * ⟪x 3 - x 4, x 3 - x 5⟫ = 0 := le_antisymm h6 (mul_nonneg hmu0.le hvu)
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact h0
  refine ⟨?_, hD, hv⟩
  rcases ht.lt_or_eq with ht1 | ht1
  · exact absurd (view2' F h ht1 hCu hRu hv) (h38_hnl h.1)
  · exact ht1.symm

theorem sec1Claim : Minimality.A49.Sec1Claim := fun _ _ _ _ h ht => sec1 (ctx_of_pltLeft h) ht

end Minimality.A49s1
