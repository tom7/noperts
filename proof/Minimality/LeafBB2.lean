module

public import Minimality.LeafBP4c
public import Minimality.LeafBP7
public import Minimality.LeafBJE
public import Minimality.LeafBFoot
public import Minimality.A20OrbitMirror

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.B2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Corner
  Minimality.TailK2Close Minimality.Res236K Minimality.CoverOB1 Minimality.C2E36

/-! ### pure real core (`E > LB`) -/

/-- A-orthogonalization identities (`u X - v k = i`, `v Y - u k = j`) -/
private theorem orth_F {g X Y i j k e f β u v : ℝ} (hu : u * X - v * k = i) (hv : v * Y - u * k = j) :
    β * g + e * i + f * j = (u + v) * (e * X + β * i - f * k) -
      v * ((e * X + β * i - f * k) - (f * Y + β * j - e * k)) + β * (g - u * i - v * j) := by
  linear_combination (-e) * hu + (-f) * hv

private theorem orth_LA {g X Y i j k q r δ u v : ℝ} (hu : u * X - v * k = i) (hv : v * Y - u * k = j) :
    -δ * g - q * i - r * j = -δ * (g - u * i - v * j) - u * (q * X + δ * i - r * k) -
      v * (r * Y + δ * j - q * k) := by
  linear_combination q * hu + r * hv

private theorem orth_gi {g X i j k u v : ℝ} (hu : u * X - v * k = i) :
    g + i = (g - u * i - v * j) + (u + v) * (X + i) - v * (X + i - j + k) := by
  linear_combination (-1 : ℝ) * hu

private theorem orth_S2 {g X i j k u v : ℝ} (hu : u * X - v * k = i) :
    g + X + 2 * i = (g - u * i - v * j) + (1 + (u + v)) * (X + i) - v * (X + i - j + k) := by
  linear_combination (-1 : ℝ) * hu

/-- caps, reusable for the mirror by renaming -/
theorem cap_pair {g Y i j k e f β : ℝ} (hg : 0 < g) (hY : 0 < Y) (hgY : j ^ 2 < g * Y) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (he : 0 < e)
    (hc : e * ((Y + j) * i + (g + j) * k) ≤ (f - β) * (g * Y - j ^ 2)) :
    e * k ≤ (f - β) * Y ∧ (Y + j) * (β * g + e * i + f * j) ≤ (g + j) * (f * Y + β * j - e * k) := by
  have hpos : 0 < g * Y - j ^ 2 := by linarith
  have hgj : 0 < g + j := by linarith
  refine ⟨?_, by linarith only [hc]⟩
  have hfb : 0 ≤ f - β := by
    by_contra hneg; push Not at hneg
    linarith only [mul_pos (neg_pos.2 hneg) hpos, mul_nonneg he.le (mul_nonneg hgj.le hk),
      mul_nonneg he.le (mul_nonneg (add_nonneg hY.le hj) hi), hc, hneg, hpos, he, hgj, hk, hY, hj,
      hi]
  by_contra hlt; push Not at hlt
  linarith only [mul_nonneg hfb (mul_nonneg hj (add_nonneg hY.le hj)), mul_pos hgj (sub_pos.2 hlt),
    mul_nonneg he.le (mul_nonneg (add_nonneg hY.le hj) hi), hc, hfb, hj, hY, hgj, hlt, he, hi]

/-- `E > 0`, `F < w E` from `E + F > 0`, `D < E`, `(Y+j) F <= (g+j) D`, `g + j < w (Y + j)` -/
theorem E_pos_F {E D F w Yj gj : ℝ} (hYj : 0 < Yj) (hgj : 0 < gj) (hw : 0 < w) (hgw : gj < w * Yj)
    (hDE : D < E) (hEF : 0 < E + F) (hc : Yj * F ≤ gj * D) : 0 < E ∧ F < w * E := by
  have hE : 0 < E := by
    by_contra hle; push Not at hle
    have hD : D < 0 := by linarith
    nlinarith only [mul_neg_of_pos_of_neg hgj hD, mul_pos hYj hYj, hc, hgj, hD, hYj, hEF, hle]
  refine ⟨hE, ?_⟩
  by_contra hge; push Not at hge
  rcases le_or_gt 0 D with hD | hD
  · nlinarith only [mul_nonneg hD (sub_pos.2 hgw).le, mul_pos hw (sub_pos.2 hDE), mul_pos hYj (sub_pos.2 hDE), hc, hD, hgw, hYj, hge, hw, hDE]
  · nlinarith only [mul_neg_of_pos_of_neg hgj hD, mul_pos hw hE, mul_pos hYj hE, hc, hgj, hD, hYj, hge, hw, hE]

private theorem F'_lt {F' D' w Xi gi : ℝ} (hXi : 0 < Xi) (hgw : gi < w * Xi) (hD : 0 < D') (hc : Xi * F' ≤ gi * D') :
    F' < w * D' := by
  by_contra hge; push Not at hge
  linarith only [mul_pos hD (sub_pos.2 hgw), mul_nonneg hXi.le (sub_nonneg.2 hge), hc, hD, hgw,
    hXi, hge]

/-- the `beta >= 0` bound `F <= (Q - 1 + beta w) E` -/
theorem core_nonneg {w μ v f C5 J P g0 S2 E F ν Q β : ℝ}
    (hC5 : 0 < C5) (hw : 0 < 1 + w) (hwμ : μ < w) (hμ0 : 0 ≤ μ) (hv : 0 ≤ v)
    (hJ : 0 < J) (hf : 0 < f) (hβ : 0 ≤ β)
    (hS2 : S2 = g0 + (1 + μ) * P - v * J)
    (hA : C5 * g0 ≤ C5 * (w - μ) * P + (C5 * v - (1 + w) * f) * J)
    (hF : F - μ * E = -v * ν + β * g0) (hνJ : 0 < ν - β * J)
    (hEF : (Q + β * w) * S2 ≤ (1 + w) * (E + F)) (hQβw : 0 < Q + β * w)
    (hcap : 1 + μ ≤ Q + β * μ) (hE : 0 < E) : F ≤ (Q - 1 + β * w) * E := by
  have hP : (1 + μ) * P = S2 - g0 + v * J := by linarith
  have h2 : C5 * (w - μ) * ((1 + μ) * P) = C5 * (w - μ) * (S2 - g0 + v * J) := by rw [hP]
  have hA1 := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 + μ)
  have A2 : C5 * (1 + w) * g0 ≤ C5 * (w - μ) * S2 + (1 + w) * (C5 * v - (1 + μ) * f) * J := by
    linarith only [hA1, h2]
  have hw0 : 0 ≤ 1 + w := hw.le
  have B1 := mul_le_mul_of_nonneg_left A2 hβ
  have e1 : C5 * (1 + w) * (F - μ * E) = C5 * (1 + w) * (-v * ν + β * g0) := by rw [hF]
  have t1 : 0 ≤ C5 * (1 + w) * (v * (ν - β * J)) :=
    mul_nonneg (mul_nonneg hC5.le hw0) (mul_nonneg hv hνJ.le)
  have t2 : 0 ≤ β * ((1 + w) * (1 + μ) * f * J) :=
    mul_nonneg hβ (mul_nonneg (mul_nonneg (mul_nonneg hw0 (by linarith)) hf.le) hJ.le)
  have h3 : C5 * ((1 + w) * (F - μ * E) - β * (w - μ) * S2) ≤ 0 := by linarith only [B1, e1, t1, t2]
  have h4 : (1 + w) * (F - μ * E) ≤ β * (w - μ) * S2 := by
    by_contra hh; push Not at hh
    linarith only [mul_pos hC5 (sub_pos.2 hh), B1, e1, t1, t2, hC5, hh]
  have hS : 0 ≤ β * (w - μ) := mul_nonneg hβ (sub_nonneg.2 hwμ.le)
  have h5 : (Q + β * w) * (F - μ * E) ≤ β * (w - μ) * (E + F) := by
    have a1 := mul_le_mul_of_nonneg_left h4 hQβw.le
    have a2 := mul_le_mul_of_nonneg_left hEF hS
    by_contra hh; push Not at hh
    linarith only [mul_pos hw (sub_pos.2 hh), a1, a2, hw, hh]
  have hQb : 0 < Q + β * μ := by linarith
  have hnn : 0 ≤ (Q + β * w) * (Q + β * μ - 1 - μ) * E :=
    mul_nonneg (mul_nonneg hQβw.le (by linarith)) hE.le
  have id : (Q + β * μ) * ((Q - 1 + β * w) * E) - (μ * Q + β * μ * w + β * w - β * μ) * E =
      (Q + β * w) * (Q + β * μ - 1 - μ) * E := by ring
  have h6 : (Q + β * μ) * F ≤ (Q + β * μ) * ((Q - 1 + β * w) * E) := by linarith
  exact le_of_mul_le_mul_left h6 hQb

/-- the `beta < 0` ending: `E <= LB` is impossible -/
theorem core_neg {E LB LA LC J0 F g0 u v ν Q β f p δ : ℝ}
    (hP5 : Q * LB + f * J0 - β * LA ≤ E + F)
    (hF : F - (u + v) * E = -v * ν + β * g0)
    (hLA : LA = -δ * g0 - u * LB - v * LC) (hLC : LC = LB + J0) (hpδ : p = 1 - δ)
    (hcap : 1 + (u + v) ≤ Q + β * (u + v)) (hE : 0 < E) (hJ0 : 0 < J0) (hf : 0 < f)
    (hμ0 : 0 ≤ u + v) (hv : 0 ≤ v) (hg0 : 0 < g0) (hβ : β < 0) (hp : 0 < p) (hν : 0 < ν) (hνJ : p * ν ≤ ν + β * J0) :
    LB < E := by
  by_contra hle; push Not at hle
  have hLB : 0 < LB := lt_of_lt_of_le hE hle
  have hLA' : β * LA = β * (-δ * g0 - u * LB - v * (LB + J0)) := by rw [hLA, hLC]
  have t1 : 0 ≤ (Q + β * (u + v) - 1 - (u + v)) * LB :=
    mul_nonneg (by linarith) hLB.le
  have t2 : 0 ≤ v * (ν + β * J0) :=
    mul_nonneg hv (by linarith [mul_pos hp hν, hνJ])
  have t3 : β * p * g0 < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ hp) hg0
  have t4 : 0 ≤ (1 + (u + v)) * (LB - E) := mul_nonneg (by linarith) (sub_nonneg.2 hle)
  have t5 : 0 < f * J0 := mul_pos hf hJ0
  subst hpδ
  linarith only [hLA', t1, t2, t3, t4, t5, hP5, hF]

/-- `J0 = s ρ - t ν`, `Q0 = s (w D' - F') + t (w E - F)`, `LA = -s F' - t F`, `LB = s D' + t E` -/
private theorem quad_rows {g X Y i j k p q r a b c d e f s t : ℝ}
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    (-(1 - p) * g - q * i - r * j = -s * ((1 - a) * g + b * i + c * j) - t * ((1 - d) * g + e * i + f * j)) ∧
    (q * X + (1 - p) * i - r * k = s * (b * X + (1 - a) * i - c * k) + t * (e * X + (1 - d) * i - f * k)) ∧
    ((r * Y + (1 - p) * j - q * k) - (q * X + (1 - p) * i - r * k) =
      s * ((c * Y + (1 - a) * j - b * k) - (b * X + (1 - a) * i - c * k)) -
      t * ((e * X + (1 - d) * i - f * k) - (f * Y + (1 - d) * j - e * k))) := by
  subst hp hq hr
  refine ⟨by ring, by ring, by ring⟩

/-- `P5 <= 0` in the form: `Q LB + f J0 - β LA <= E + F` -/
private theorem p5_form {g X Y i j k p q r d e f : ℝ} :
    -p * ((1 - d) * g + e * i + f * j) + (q - 1) * (e * X + (1 - d) * i - f * k) +
      r * (f * Y + (1 - d) * j - e * k) =
    -((e * X + (1 - d) * i - f * k) + ((1 - d) * g + e * i + f * j) -
      (e + f) * (q * X + (1 - p) * i - r * k) -
      f * ((r * Y + (1 - p) * j - q * k) - (q * X + (1 - p) * i - r * k)) +
      (1 - d) * (-(1 - p) * g - q * i - r * j)) := by ring

/-- `f / Z > β` from the quad rows and `W > 0`, `s < 1` -/
theorem f_gt_bZ {s t a d c f p r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (hs1 : s < 1) (hW : 0 < (1 - a) * f - (1 - d) * c) :
    (1 - d) * (c - r) < f * (p - a) := by
  subst hp hr; linarith only [mul_pos (sub_pos.2 hs1) hW, hs1, hW]

private theorem fin_nonneg {E F LA LB J0 Q0 Z f β Q w : ℝ} (hQ0 : Q0 = LA + w * LB)
    (h5 : Q * LB + f * J0 - β * LA ≤ E + F) (hFb : F ≤ (Q - 1 + β * w) * E) (hbz : β * Z < f)
    (hdep : Q0 ≤ Z * J0) (hJ0 : 0 < J0) (hβ : 0 ≤ β) (hQβw : 0 < Q + β * w) : LB < E := by
  by_contra hle; push Not at hle
  nlinarith only [hQ0, h5, hFb, hβ, mul_pos (sub_pos.2 hbz) hJ0, mul_nonneg hβ (sub_nonneg.2 hdep), mul_nonneg hQβw.le (sub_nonneg.2 hle)]

private theorem Q0_id {g X i j k p q r a b c d e f s t w : ℝ}
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    (-(1 - p) * g - q * i - r * j) + w * (q * X + (1 - p) * i - r * k) =
      s * (w * (b * X + (1 - a) * i - c * k) - ((1 - a) * g + b * i + c * j)) +
      t * (w * (e * X + (1 - d) * i - f * k) - ((1 - d) * g + e * i + f * j)) := by
  subst hp hq hr; ring

private theorem nuJ_id {X Y i j k d e f : ℝ} :
    ((e * X + (1 - d) * i - f * k) - (f * Y + (1 - d) * j - e * k)) - (1 - d) * (X + i - j + k) =
      (e + f - (1 - d)) * (X + k) - f * (X + Y + 2 * k) := by ring

private theorem EF_id {g X i j k d e f w : ℝ} :
    (e + f + (1 - d) * w) * (g + X + 2 * i) +
      ((e + f - (1 - d)) * w * (X + i) - ((1 + w) * f * (X + i - j + k) + (e + f - (1 - d)) * (g + i))) =
    (1 + w) * ((e * X + (1 - d) * i - f * k) + ((1 - d) * g + e * i + f * j)) := by ring

/-- **the pure scalar form of `B2 > 0`** (`E > LB`). -/
theorem B2_pure {g X Y i j k p q r a b c d e f s t w Z μ h : ℝ} {E D F E' D' F' LA LB LC : ℝ}
    (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F = (1 - d) * g + e * i + f * j)
    (hE' : E' = c * Y + (1 - a) * j - b * k) (hD' : D' = b * X + (1 - a) * i - c * k)
    (hF' : F' = (1 - a) * g + b * i + c * j)
    (hLA : LA = -(1 - p) * g - q * i - r * j) (hLB : LB = q * X + (1 - p) * i - r * k)
    (hLC : LC = r * Y + (1 - p) * j - q * k)
    (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hXY : k ^ 2 < X * Y) (hgX : i ^ 2 < g * X) (hgY : j ^ 2 < g * Y)
    (hdet : Y * i ^ 2 + 2 * k * i * j + X * j ^ 2 < g * (X * Y - k ^ 2))
    (ha0 : 0 < a) (hap : a < p) (hp1 : p < 1) (hpd : p < d) (hb : 0 < b) (hc0 : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hrc : r ≤ c) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqq : q = s * b + t * e) (hqr : r = s * c + t * f)
    (hW : 0 < (1 - a) * f - (1 - d) * c)
    (hZ : Z * (p - a) = c - r) (hμ : μ * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j) (hwμ : μ < w)
    (cap5 : 1 + d * μ ≤ e + f) (cap4 : 1 + a * μ ≤ b + c)
    (c1b : c * ((X + i) * j + (g + i) * k) ≤ (b - (1 - a)) * (g * X - i ^ 2))
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2))
    (h4a : (1 + w) * f * (X + i - j + k) + (e + f - (1 - d)) * (g + i) ≤
      (e + f - (1 - d)) * w * (X + i))
    (h4b : (1 + w) * b * (Y + j - i + k) + (b + c - (1 - a)) * (g + j) ≤
      (b + c - (1 - a)) * w * (Y + j))
    (hJ : 0 < X + i - j + k) (hJ2 : 0 < Y + j - i + k) (hQβw : 0 < e + f + (1 - d) * w)
    (hν : 0 < E - D)
    (hh : h * (X + Y + 2 * k) = p * (1 + w) * (X + k) - p * (X + i - j + k))
    (hnf : p * (1 + w) * f ≤ h * (e + f - (1 - d)))
    (htau : 0 ≤ (1 - a) * (E - D) + (1 - d) * (E' - D'))
    (hP5 : -p * F + (q - 1) * E + r * D ≤ 0)
    (hdep : LA + w * LB ≤ Z * (LC - LB)) : LB < E := by
  have hp0 : 0 < p := by linarith only [ha0, hap]
  have hH0 : 0 < X * Y - k ^ 2 := by linarith only [hXY]
  have hd0 : 0 < d := by linarith only [ha0, hap, hpd]
  obtain ⟨u, hu0⟩ : ∃ u, u * (X * Y - k ^ 2) = Y * i + k * j :=
    ⟨(Y * i + k * j) / (X * Y - k ^ 2), div_mul_cancel₀ _ hH0.ne'⟩
  obtain ⟨v, hv0⟩ : ∃ v, v * (X * Y - k ^ 2) = X * j + k * i :=
    ⟨(X * j + k * i) / (X * Y - k ^ 2), div_mul_cancel₀ _ hH0.ne'⟩
  have hu : u * X - v * k = i := by
    apply mul_right_cancel₀ hH0.ne'; linear_combination X * hu0 - k * hv0
  have hv : v * Y - u * k = j := by
    apply mul_right_cancel₀ hH0.ne'; linear_combination Y * hv0 - k * hu0
  have hu_nn : 0 ≤ u := by
    by_contra hneg; push Not at hneg
    have h1 := mul_neg_of_neg_of_pos hneg hH0
    rw [hu0] at h1; linarith only [mul_nonneg hY.le hi, mul_nonneg hk hj, h1, hY, hi, hk, hj]
  have hv_nn : 0 ≤ v := by
    by_contra hneg; push Not at hneg
    have h1 := mul_neg_of_neg_of_pos hneg hH0
    rw [hv0] at h1; linarith only [mul_nonneg hX.le hj, mul_nonneg hk hi, h1, hX, hj, hk, hi]
  have hμuv : μ = u + v := by
    apply mul_right_cancel₀ hH0.ne'; linear_combination hμ - hu0 - hv0
  have hμ0 : 0 ≤ μ := by rw [hμuv]; linarith only [hu_nn, hv_nn]
  have hg0 : 0 < g - u * i - v * j := by
    have : (g - u * i - v * j) * (X * Y - k ^ 2) = g * (X * Y - k ^ 2) -
        (Y * i ^ 2 + 2 * k * i * j + X * j ^ 2) := by linear_combination (-i) * hu0 - j * hv0
    by_contra hneg; push Not at hneg
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg hH0.le, hdet, this, hneg, hH0]
  have hw0 : 0 < w := by linarith only [hwμ, hu_nn, hv_nn, hμuv]
  have hC5 : 0 < e + f - (1 - d) := by linarith only [ha0, hap, hpd, cap5, mul_nonneg hd0.le hμ0]
  have hC4 : 0 < b + c - (1 - a) := by linarith only [ha0, cap4, mul_nonneg ha0.le hμ0]
  -- caps
  obtain ⟨hDk, hFD⟩ := cap_pair (g := g) (Y := Y) (i := i) (j := j) (k := k) (e := e) (f := f)
    (β := 1 - d) hg hY hgY hi hj hk he c1f
  obtain ⟨hDk', hFD'⟩ := cap_pair (g := g) (Y := X) (i := j) (j := i) (k := k) (e := c) (f := b)
    (β := 1 - a) hg hX hgX hj hi hk hc0 c1b
  have hD'pos : 0 < D' := by
    rw [hD']; linarith only [mul_pos (sub_pos.2 (show a < 1 by linarith only [hap, hp1])) (show 0 < X + i by linarith only [hX, hi]), hap,
      hp1, hX, hi, hDk']
  have hga : g + i < w * (X + i) := by
    have h1 : 0 < (1 + w) * f * (X + i - j + k) := mul_pos (mul_pos (by linarith only [ha0, hap, hp1, hwμ, hu_nn, hv_nn, hμuv]) hf) hJ
    by_contra hge; push Not at hge
    linarith only [h4a, h1, mul_le_mul_of_nonneg_left hge hC5.le]
  have hgb : g + j < w * (Y + j) := by
    have h1 : 0 < (1 + w) * b * (Y + j - i + k) := mul_pos (mul_pos (by linarith only [ha0, hap, hp1, hwμ, hu_nn, hv_nn, hμuv]) hb) hJ2
    by_contra hge; push Not at hge
    linarith only [h4b, h1, mul_le_mul_of_nonneg_left hge hC4.le]
  have hS2 : 0 < g + X + 2 * i := by linarith only [hg, hX, hi]
  have hEF : (e + f + (1 - d) * w) * (g + X + 2 * i) ≤ (1 + w) * (E + F) := by
    rw [hE, hF]; linarith only [h4a]
  have hEFpos : 0 < E + F := by
    have := mul_pos hQβw hS2
    by_contra hneg; push Not at hneg
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1 + w by linarith only [ha0, hap, hp1, hwμ, hu_nn, hv_nn, hμuv]) hneg, ha0,
      hap, hp1, hwμ, hu_nn, hv_nn, hμuv, hEF, this, hneg]
  obtain ⟨hEpos, hFw⟩ := E_pos_F (E := E) (D := D) (F := F) (w := w) (Yj := Y + j) (gj := g + j)
    (by linarith only [hY, hj, hg, hν]) (by linarith only [hY, hj, hg, hν]) hw0 hgb (by linarith only [hY, hj, hg, hν]) hEFpos
    (by rw [hD, hF]; linarith only [c1f])
  have hF'w : F' < w * D' := F'_lt (F' := F') (D' := D') (w := w) (Xi := X + i) (gi := g + i)
    (by linarith only [hX, hi, c1b]) hga hD'pos (by rw [hD', hF']; linarith only [hFD', hX, hi, c1b])
  -- Q0 > 0, J0 > 0, Z > 0
  have hQ0 : LA + w * LB = s * (w * D' - F') + t * (w * E - F) := by
    rw [hLA, hLB, hD', hF', hE, hF]; exact Q0_id hqp hqq hqr
  have hQ0pos : 0 < LA + w * LB := by
    rw [hQ0]; linarith only [mul_pos hs (sub_pos.2 hF'w), mul_pos ht (sub_pos.2 hFw)]
  have hZ0 : 0 ≤ Z := by
    by_contra hneg; push Not at hneg
    linarith only [hrc, hZ, mul_neg_of_neg_of_pos hneg (sub_pos.2 hap)]
  have hZJ : 0 < Z * (LC - LB) := lt_of_lt_of_le hQ0pos hdep
  have hJ0 : 0 < LC - LB := by
    by_contra hneg; push Not at hneg
    linarith only [hdep, hQ0pos, mul_nonpos_of_nonneg_of_nonpos hZ0 hneg]
  -- quad row identities
  obtain ⟨-, -, hJ0id⟩ := quad_rows (g := g) (X := X) (Y := Y) (i := i) (j := j) (k := k) hqp hqq hqr
  have hJ0' : LC - LB = s * (E' - D') - t * (E - D) := by
    rw [hLC, hLB, hE', hD', hE, hD]; exact hJ0id
  have hp' : p = 1 - s * (1 - a) - t * (1 - d) := by linarith only [hqp]
  have hF2 : F - (u + v) * E = -v * (E - D) + (1 - d) * (g - u * i - v * j) := by
    have := orth_F (g := g) (X := X) (Y := Y) (i := i) (j := j) (k := k) (e := e) (f := f) (β := 1 - d) hu hv
    rw [hE, hD, hF]; linarith only [this]
  have h5 : (e + f) * LB + f * (LC - LB) - (1 - d) * LA ≤ E + F := by
    have := p5_form (g := g) (X := X) (Y := Y) (i := i) (j := j) (k := k) (p := p) (q := q) (r := r)
      (d := d) (e := e) (f := f)
    rw [hE, hF, hD] at hP5
    rw [hLA, hLB, hLC, hE, hF]; linarith only [hP5]
  have hcap : 1 + (u + v) ≤ (e + f) + (1 - d) * (u + v) := by rw [hμuv] at cap5; linarith only [cap5]
  subst hμuv
  rcases le_or_gt 0 (1 - d) with hβ | hβ
  · have hσ : 0 < X + Y + 2 * k := by linarith only [hX, hY, hk]
    have hpw : 0 < p * (1 + w) := mul_pos hp0 (by linarith only [ha0, hap, hp1, hw0])
    have hνJ : 0 < (E - D) - (1 - d) * (X + i - j + k) := by
      have a1 := mul_le_mul_of_nonneg_right hnf hσ.le
      have a2 : h * (e + f - (1 - d)) * (X + Y + 2 * k) =
          (e + f - (1 - d)) * (p * (1 + w) * (X + k) - p * (X + i - j + k)) := by
        linear_combination (e + f - (1 - d)) * hh
      have a3 : 0 < (e + f - (1 - d)) * p * (X + i - j + k) := mul_pos (mul_pos hC5 hp0) hJ
      have a4 : 0 < p * (1 + w) * ((e + f - (1 - d)) * (X + k) - f * (X + Y + 2 * k)) := by
        linarith only [a1, a2, a3]
      have a5 : 0 < (e + f - (1 - d)) * (X + k) - f * (X + Y + 2 * k) := by
        by_contra hneg; push Not at hneg
        linarith only [a1, a2, a3, mul_nonpos_of_nonneg_of_nonpos hpw.le hneg]
      rw [hE, hD]; linarith only [a5]
    have hFb := core_nonneg (w := w) (μ := u + v) (v := v) (f := f) (C5 := e + f - (1 - d)) (J := X + i - j + k)
      (P := X + i) (g0 := g - u * i - v * j) (S2 := g + X + 2 * i) (E := E) (F := F) (ν := E - D)
      (Q := e + f) (β := 1 - d) hC5 (by linarith only [ha0, hap, hp1, hw0]) hwμ hμ0 hv_nn hJ hf hβ (orth_S2 hu)
      (by
        have e1 := congrArg (fun z => (e + f - (1 - d)) * z) (orth_gi (g := g) (X := X) (i := i) (j := j) (k := k) (u := u) (v := v) hu)
        linarith only [h4a, e1])
      hF2 hνJ (by
        have := EF_id (g := g) (X := X) (i := i) (j := j) (k := k) (d := d) (e := e) (f := f) (w := w)
        rw [hE, hF]; linarith only [h4a])
      hQβw hcap hEpos
    have hbz : (1 - d) * Z < f := by
      have := f_gt_bZ hqp hqr hs1 hW
      rw [← hZ] at this
      by_contra hneg; push Not at hneg
      linarith only [this, mul_le_mul_of_nonneg_right hneg (sub_pos.2 hap).le]
    exact fin_nonneg (Q0 := LA + w * LB) rfl h5 hFb hbz hdep hJ0 hβ hQβw
  · have hνJ : p * (E - D) ≤ (E - D) + (1 - d) * (LC - LB) := by
      have : (E - D) + (1 - d) * (LC - LB) - p * (E - D) = s * ((1 - a) * (E - D) + (1 - d) * (E' - D')) := by
        rw [hJ0', hp']; ring
      linarith only [this, mul_nonneg hs.le htau]
    exact core_neg (E := E) (LB := LB) (LA := LA) (LC := LC) (J0 := LC - LB) (F := F) (g0 := g - u * i - v * j)
      (u := u) (v := v) (ν := E - D) (Q := e + f) (β := 1 - d) (f := f) (p := p) (δ := 1 - p) h5 hF2
      (by rw [hLA, hLB, hLC]; exact orth_LA hu hv) (by ring) (by ring) hcap hEpos hJ0 hf hμ0 hv_nn hg0 hβ hp0 hν hνJ

/-! ### bridge from `PW` -/

variable {x : Fin 7 → ℝ³}

/-- a vector in the frame `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1` -/
noncomputable def b2vec (x : Fin 7 → ℝ³) (P Q R : ℝ) : ℝ³ :=
  P • (x 0 - x 1) + Q • (x 2 - x 1) + R • (x 6 - x 1)

private theorem b2ipv (x : Fin 7 → ℝ³) (P Q R P' Q' R' : ℝ) :
    ⟪b2vec x P Q R, b2vec x P' Q' R'⟫ = P * P' * Gm x 0 0 + (P * Q' + Q * P') * Gm x 0 1 +
      (P * R' + R * P') * Gm x 0 2 + Q * Q' * Gm x 1 1 + (Q * R' + R * Q') * Gm x 1 2 +
      R * R' * Gm x 2 2 := by
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  unfold b2vec
  rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]

private theorem b2vA (x : Fin 7 → ℝ³) : x 0 - x 1 = b2vec x 1 0 0 := by unfold b2vec; module
private theorem b2vB (x : Fin 7 → ℝ³) : x 2 - x 1 = b2vec x 0 1 0 := by unfold b2vec; module
theorem b2vC (x : Fin 7 → ℝ³) : x 6 - x 1 = b2vec x 0 0 1 := by unfold b2vec; module
theorem b2vN (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 0 = b2vec x (oblX0 x v - 1) (oblX2 x v) (oblX6 x v) := by
  unfold b2vec
  rw [show x v - x 0 = (x v - x 1) - (x 0 - x 1) by abel, A66.coord_eq F v]; module
theorem b2vD (F : S0xFac 9 s0x_S24 x) (u v : Fin 7) :
    x u - x v = b2vec x (oblX0 x u - oblX0 x v) (oblX2 x u - oblX2 x v) (oblX6 x u - oblX6 x v) := by
  unfold b2vec
  rw [show x u - x v = (x u - x 1) - (x v - x 1) by abel, A66.coord_eq F u, A66.coord_eq F v]; module

private theorem b2gm_sym (x : Fin 7 → ℝ³) :
    Gm x 1 0 = Gm x 0 1 ∧ Gm x 2 0 = Gm x 0 2 ∧ Gm x 2 1 = Gm x 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Gm, frameGram] <;> exact real_inner_comm _ _

theorem b2hdet_of (F : S0xFac 9 s0x_S24 x) :
    Gm x 2 2 * (-Gm x 0 1) ^ 2 + 2 * (-Gm x 1 2) * (-Gm x 0 1) * (-Gm x 0 2) +
      Gm x 1 1 * (-Gm x 0 2) ^ 2 < Gm x 0 0 * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) := by
  have hd := A635.det_Gm_pos F
  obtain ⟨s10, s20, s21⟩ := b2gm_sym x
  rw [Matrix.det_fin_three, s10, s20, s21] at hd
  linarith only [hd]

/-- strict Cauchy-Schwarz `g Y > j^2` (mirror of `v012`) -/
theorem b2gY_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 (Sym.sym24 F) hCR'.1
  obtain ⟨m00, m01, m02, m11, m12⟩ := gm_mirror x
  have h' := hM
  simp only [m00, m01, m11] at h'
  exact h'

/-- mirror of `a20row` at vertex 4 -/
theorem a20row_m {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    (oblX6 x 4 + oblX2 x 4 + oblX0 x 4 - 1) * (Gm x 0 0 + -Gm x 0 2) ≤
      (oblX6 x 4 + oblX2 x 4 + oblX0 x 4 - 1) * omega3 x * (Gm x 2 2 + -Gm x 0 2) -
        (1 + omega3 x) * oblX2 x 4 * (Gm x 2 2 + -Gm x 0 2 - -Gm x 0 1 + -Gm x 1 2) := by
  have hNR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := G13Assembly2.coreRest_mirror hCR hNR
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hq' : Yf (x ∘ Sym.pi24) 3 1 ≤ 1 := by rw [y31]; exact hr
  have hr' : Yf (x ∘ Sym.pi24) 3 2 ≤ 1 := by rw [y32]; exact hq
  have hR' : U36g.Residue236 (Sym.sym24 F) := (A20Mirror.residue236_iff_pi24 F).2 hR
  have P := (a20row hCR' hq' hr' hR').2
  obtain ⟨o0, o2, o6⟩ := A61.obl_m F 5 4 (by simp [Sym.pi24_5])
  obtain ⟨m00, m01, m02, m11, m12⟩ := gm_mirror x
  rw [o0, o2, o6, A20Mirror.omega3_pi24, m00, m01, m02, m11, m12] at P
  linarith [P]

theorem b2_frameEq (F : S0xFac 9 s0x_S24 x) :
    (⟪x 2 - x 1, x 5 - x 0⟫ = oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) -
      oblX6 x 5 * (-Gm x 1 2)) ∧
    (⟪x 6 - x 1, x 5 - x 0⟫ = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) -
      oblX2 x 5 * (-Gm x 1 2)) ∧
    (-⟪x 0 - x 1, x 5 - x 0⟫ = (1 - oblX0 x 5) * Gm x 0 0 + oblX2 x 5 * (-Gm x 0 1) +
      oblX6 x 5 * (-Gm x 0 2)) ∧
    (⟪x 6 - x 1, x 4 - x 0⟫ = oblX6 x 4 * Gm x 2 2 + (1 - oblX0 x 4) * (-Gm x 0 2) -
      oblX2 x 4 * (-Gm x 1 2)) ∧
    (⟪x 2 - x 1, x 4 - x 0⟫ = oblX2 x 4 * Gm x 1 1 + (1 - oblX0 x 4) * (-Gm x 0 1) -
      oblX6 x 4 * (-Gm x 1 2)) ∧
    (-⟪x 0 - x 1, x 4 - x 0⟫ = (1 - oblX0 x 4) * Gm x 0 0 + oblX2 x 4 * (-Gm x 0 1) +
      oblX6 x 4 * (-Gm x 0 2)) ∧
    (⟪x 0 - x 1, x 3 - x 0⟫ = -(1 - oblX0 x 3) * Gm x 0 0 - oblX2 x 3 * (-Gm x 0 1) -
      oblX6 x 3 * (-Gm x 0 2)) ∧
    (⟪x 2 - x 1, x 3 - x 0⟫ = oblX2 x 3 * Gm x 1 1 + (1 - oblX0 x 3) * (-Gm x 0 1) -
      oblX6 x 3 * (-Gm x 1 2)) ∧
    (⟪x 6 - x 1, x 3 - x 0⟫ = oblX6 x 3 * Gm x 2 2 + (1 - oblX0 x 3) * (-Gm x 0 2) -
      oblX2 x 3 * (-Gm x 1 2)) := by
  have hE0 : ⟪x 2 - x 1, x 5 - x 0⟫ = oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) -
      oblX6 x 5 * (-Gm x 1 2) := by rw [b2vB, b2vN F 5, b2ipv]; ring
  have hD0 : ⟪x 6 - x 1, x 5 - x 0⟫ = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) -
      oblX2 x 5 * (-Gm x 1 2) := by rw [b2vC, b2vN F 5, b2ipv]; ring
  have hF0 : -⟪x 0 - x 1, x 5 - x 0⟫ = (1 - oblX0 x 5) * Gm x 0 0 + oblX2 x 5 * (-Gm x 0 1) +
      oblX6 x 5 * (-Gm x 0 2) := by rw [b2vA, b2vN F 5, b2ipv]; ring
  have hE1 : ⟪x 6 - x 1, x 4 - x 0⟫ = oblX6 x 4 * Gm x 2 2 + (1 - oblX0 x 4) * (-Gm x 0 2) -
      oblX2 x 4 * (-Gm x 1 2) := by rw [b2vC, b2vN F 4, b2ipv]; ring
  have hD1 : ⟪x 2 - x 1, x 4 - x 0⟫ = oblX2 x 4 * Gm x 1 1 + (1 - oblX0 x 4) * (-Gm x 0 1) -
      oblX6 x 4 * (-Gm x 1 2) := by rw [b2vB, b2vN F 4, b2ipv]; ring
  have hF1 : -⟪x 0 - x 1, x 4 - x 0⟫ = (1 - oblX0 x 4) * Gm x 0 0 + oblX2 x 4 * (-Gm x 0 1) +
      oblX6 x 4 * (-Gm x 0 2) := by rw [b2vA, b2vN F 4, b2ipv]; ring
  have hLA : ⟪x 0 - x 1, x 3 - x 0⟫ = -(1 - oblX0 x 3) * Gm x 0 0 - oblX2 x 3 * (-Gm x 0 1) -
      oblX6 x 3 * (-Gm x 0 2) := by rw [b2vA, b2vN F 3, b2ipv]; ring
  have hLB : ⟪x 2 - x 1, x 3 - x 0⟫ = oblX2 x 3 * Gm x 1 1 + (1 - oblX0 x 3) * (-Gm x 0 1) -
      oblX6 x 3 * (-Gm x 1 2) := by rw [b2vB, b2vN F 3, b2ipv]; ring
  have hLC : ⟪x 6 - x 1, x 3 - x 0⟫ = oblX6 x 3 * Gm x 2 2 + (1 - oblX0 x 3) * (-Gm x 0 2) -
      oblX2 x 3 * (-Gm x 1 2) := by rw [b2vC, b2vN F 3, b2ipv]; ring
  exact ⟨hE0, hD0, hF0, hE1, hD1, hF1, hLA, hLB, hLC⟩

theorem b2_p5 (F : S0xFac 9 s0x_S24 x) (h5 : Res236K.P5 x ≤ 0) :
    -oblX0 x 3 * (-⟪x 0 - x 1, x 5 - x 0⟫) + (oblX2 x 3 - 1) * ⟪x 2 - x 1, x 5 - x 0⟫ +
      oblX6 x 3 * ⟪x 6 - x 1, x 5 - x 0⟫ ≤ 0 := by
    have e : ⟪x 5 - x 0, x 3 - x 2⟫ = -oblX0 x 3 * (-⟪x 0 - x 1, x 5 - x 0⟫) +
        (oblX2 x 3 - 1) * ⟪x 2 - x 1, x 5 - x 0⟫ + oblX6 x 3 * ⟪x 6 - x 1, x 5 - x 0⟫ := by
      rw [show x 3 - x 2 = b2vec x (oblX0 x 3) (oblX2 x 3 - 1) (oblX6 x 3) by
        unfold b2vec; rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, A66.coord_eq F 3]; module]
      unfold b2vec
      simp only [inner_add_right, real_inner_smul_right]
      rw [real_inner_comm (x 5 - x 0) (x 0 - x 1), real_inner_comm (x 5 - x 0) (x 2 - x 1),
        real_inner_comm (x 5 - x 0) (x 6 - x 1)]
      ring
    unfold Res236K.P5 at h5; linarith
theorem b2_nuE (x : Fin 7 → ℝ³) :
    ⟪x 5 - x 0, x 2 - x 6⟫ = ⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 6 - x 1, x 5 - x 0⟫ := by
  rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
    real_inner_comm (x 5 - x 0) (x 2 - x 1), real_inner_comm (x 5 - x 0) (x 6 - x 1)]

private theorem b2_rhoE (x : Fin 7 → ℝ³) :
    -⟪x 4 - x 0, x 2 - x 6⟫ = ⟪x 6 - x 1, x 4 - x 0⟫ - ⟪x 2 - x 1, x 4 - x 0⟫ := by
  rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
    real_inner_comm (x 4 - x 0) (x 2 - x 1), real_inner_comm (x 4 - x 0) (x 6 - x 1)]; ring

theorem b2_depth (F : S0xFac 9 s0x_S24 x) (hp0 : 0 < oblX0 x 3) (hND : ¬ A61.Depth13 x) :
  ⟪x 0 - x 1, x 3 - x 0⟫ + omega3 x * ⟪x 2 - x 1, x 3 - x 0⟫ ≤
      A61.zstar x * (⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫) := by
  unfold A61.Depth13 at hND
  rw [A61.inner_TZ] at hND
  push Not at hND
  have e1 : ⟪x 3 - x 0, x 3 - x 6⟫ = oblX0 x 3 * ⟪x 0 - x 1, x 3 - x 0⟫ +
      oblX2 x 3 * ⟪x 2 - x 1, x 3 - x 0⟫ + (oblX6 x 3 - 1) * ⟪x 6 - x 1, x 3 - x 0⟫ := by
    rw [show x 3 - x 6 = b2vec x (oblX0 x 3) (oblX2 x 3) (oblX6 x 3 - 1) by
      unfold b2vec; rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, A66.coord_eq F 3]; module]
    unfold b2vec
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 3 - x 0) (x 0 - x 1), real_inner_comm (x 3 - x 0) (x 2 - x 1),
      real_inner_comm (x 3 - x 0) (x 6 - x 1)]
  have e2 : ⟪x 3 - x 0, x 2 - x 6⟫ = ⟪x 2 - x 1, x 3 - x 0⟫ - ⟪x 6 - x 1, x 3 - x 0⟫ := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
      real_inner_comm (x 3 - x 0) (x 2 - x 1), real_inner_comm (x 3 - x 0) (x 6 - x 1)]
  rw [e1, e2] at hND
  have hp := hp0
  have hp' : oblX0 x 3 ≠ 0 := hp.ne'
  have key : 1 / oblX0 x 3 * (oblX0 x 3 * ⟪x 0 - x 1, x 3 - x 0⟫ +
      oblX2 x 3 * ⟪x 2 - x 1, x 3 - x 0⟫ + (oblX6 x 3 - 1) * ⟪x 6 - x 1, x 3 - x 0⟫) +
      (A61.zstar x - (1 - oblX6 x 3) / oblX0 x 3) *
        (⟪x 2 - x 1, x 3 - x 0⟫ - ⟪x 6 - x 1, x 3 - x 0⟫) =
      ⟪x 0 - x 1, x 3 - x 0⟫ + omega3 x * ⟪x 2 - x 1, x 3 - x 0⟫ -
        A61.zstar x * (⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫) := by
    unfold omega3; field_simp; ring
  linarith only [key, hND]

/-- **`P4c.B2Pos`**, with the foot row from `LeafBFoot` (`Rows.foot_h`, `Rows.foot_nf`). -/
theorem b2pos_proof : P4c.B2Pos := by
  intro x F s t h
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨hp0, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hjJ, hiJ, -⟩ :=
    A81.ingredients F hCR hq hr
  obtain ⟨-, -, hY, -, -, -, hXY'⟩ := A590.gram_facts F hCR.1
  obtain ⟨-, -, hgX', -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hgY' := b2gY_pos hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hqp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have pa := P4c.pa_of h
  have hZ0 := A61.zstar_cross (x := x) pa
  have hcap5 := A84.cap126_5 F hCR hq hr h.res h.s1 h.t1 h.tau hCR.2.1.1.2.2.2.1
  have hcap4 := A84.cap126_4 F hCR hq hr h.res h.s1 h.t1 h.tau hCR.2.1.1.2.2.2.1
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hQ1 := q_lt F
  have hwμ : A84.muCap x < omega3 x := by nlinarith only [hcap5, hQ1, hd]
  have hH : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by rw [neg_sq]; exact hXY'
  have hμ : A84.muCap x * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) =
      (Gm x 2 2 + -Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 + -Gm x 1 2) * (-Gm x 0 2) := by
    unfold A84.muCap; exact div_mul_cancel₀ _ hH.ne'
  have c1b := JE.cap4v hCR hr
  have c1f := cap5v hCR hq
  obtain ⟨-, hA20⟩ := a20row hCR hq hr h.res
  have hA20m := a20row_m hCR hq hr h.res
  have hG := JE.n7_coef F (HB.hB_of_core hCR hq hr).2
  have hν := A46b.nu_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).2
  have hρ := A46b.rho_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).1
  have hτ : A65.tau x ≤ 0 := h.tau
  have hP5' := b2_p5 F h.p5
  have hdepth := b2_depth F (A635.p3_pos F) (P4c.notDepth13 h)
  obtain ⟨hE0, hD0, hF0, hE1, hD1, hF1, hLA, hLB, hLC⟩ := b2_frameEq F
  have hnuE := b2_nuE x
  have hrhoE := b2_rhoE x
  have hFoot := Rows.foot_h F
  have hnf := Rows.foot_nf F h
  have hKey := B2_pure (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1)
    (j := -Gm x 0 2) (k := -Gm x 1 2) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3)
    (a := oblX0 x 4) (b := oblX2 x 4) (c := oblX6 x 4) (d := oblX0 x 5) (e := oblX2 x 5)
    (f := oblX6 x 5) (s := s) (t := t) (w := omega3 x) (Z := A61.zstar x) (μ := A84.muCap x)
    (h := Rows.hF x)
    (E := ⟪x 2 - x 1, x 5 - x 0⟫) (D := ⟪x 6 - x 1, x 5 - x 0⟫)
    (F := -⟪x 0 - x 1, x 5 - x 0⟫) (E' := ⟪x 6 - x 1, x 4 - x 0⟫) (D' := ⟪x 2 - x 1, x 4 - x 0⟫)
    (F' := -⟪x 0 - x 1, x 4 - x 0⟫) (LA := ⟪x 0 - x 1, x 3 - x 0⟫) (LB := ⟪x 2 - x 1, x 3 - x 0⟫)
    (LC := ⟪x 6 - x 1, x 3 - x 0⟫)
    hE0 hD0 hF0 hE1 hD1 hF1 hLA hLB hLC
    g00 g11 hY i0 j0 k0 (by rw [neg_sq]; linarith only [hXY', hgX', hgY']) (by rw [neg_sq]; linarith only [hXY', hgX', hgY']) (by rw [neg_sq]; linarith only [hXY', hgX', hgY'])
    (b2hdet_of F) (Tt.X0_pos (v := 4) (by decide)) pa h.p1 (P4c.dp_of h)
    (Tt.X2_pos (v := 4) (by decide)) (Tt.X6_pos (v := 4) (by decide)) (Tt.X2_pos (v := 5) (by decide))
    (Tt.X6_pos (v := 5) (by decide)) (A61.r_le_c F h.j8 pa hr') hs h.s1 ht hqp hq2 hq3 h.W
    (by rw [mul_comm]; exact hZ0) hμ hwμ hcap5 hcap4 (by linarith only [c1b, c1f]) (by linarith only [c1f, c1b])
    (by linarith only [hA20, hA20m, k0, hjJ, hiJ]) (by linarith only [hA20m, hA20, k0, hjJ, hiJ]) (by linarith only [hA20, hA20m, k0, hjJ, hiJ]) (by linarith only [hA20, hA20m, k0, hjJ, hiJ]) hG
    (by rw [← hnuE]; exact hν) hFoot hnf
    (by
      have := hτ
      unfold A65.tau A65.nu A65.rho at this
      rw [hnuE, hrhoE] at this
      linarith only [this])
    hP5' hdepth
  have hB : ⟪x 2 - x 1, x 5 - x 3⟫ = ⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  unfold Minimality.LeafB.B2
  rw [hB]
  linarith only [hKey]

end Minimality.LeafB.B2
