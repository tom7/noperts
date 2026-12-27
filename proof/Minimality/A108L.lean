module

public import Minimality.A103e
public import Minimality.A79
public import Minimality.A101S6a

@[expose] public section

set_option autoImplicit false

namespace Minimality.A108L

/-- normalised inner product, `G11 = 1` -/
def ipn108 (g i j k y a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  a0 * b0 * g - (a0 * b1 + a1 * b0) * i - (a0 * b2 + a2 * b0) * j + a1 * b1
    - (a1 * b2 + a2 * b1) * k + a2 * b2 * y

/-- facet 8 at vertex 5: `p (1 - f) > d (1 - r)` -/
theorem h8_108 {p q r d e f a b c : ℝ} (hp : 0 < p) (hc : 0 < c) (hb : b < 0) (hpe : p * e < d * q)
    (hv3 : p * a + q * b = (1 - r) * c) (hv5 : d * a + e * b + f * c < c) :
    d * (1 - r) < p * (1 - f) := by
  have h1 : p * (d * a + e * b + f * c) - p * c = c * (d * (1 - r) + p * f - p) + b * (p * e - d * q) := by
    linear_combination d * hv3
  have h2 : p * (d * a + e * b + f * c) - p * c < 0 := by nlinarith only [hp, hv5]
  have h3 : 0 < b * (p * e - d * q) := mul_pos_of_neg_of_neg hb (by linarith)
  have h4 : c * (d * (1 - r) + p * f - p) < 0 := by linarith
  have h5 : d * (1 - r) + p * f - p < 0 := by
    by_contra h; push Not at h; linarith only [mul_nonneg hc.le h, h1, h2, h3, hc, h]
  linarith

/-- the scalar core -/
private theorem key108 {g i j k y p q r d f μ δ : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j < k)
    (hW : 0 < g - i ^ 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hd0 : 0 < d) (hdp : p < d)
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (hcap3 : r * μ < p + q - 1)
    (h1 : p * (g * k + i * j) ≤ q * (i * k + j))
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) - (k - j) * δ) (hδ0 : 0 ≤ δ)
    (hG : ipn108 g i j k y (p - 1) q r p q (r - 1) ≤ 0)
    (h8 : d * (1 - r) < p * (1 - f)) :
    0 < y - k * μ ∧ (p * (k - j) < (1 - r) * (y - k * μ)) ∧
    ∃ z : ℝ, 0 < z ∧ p * z < 1 - r ∧ z * (y - k * μ) = k - j ∧
      0 < (r - f) - (d - p) * z ∧ 0 < (1 - r) - p * z ∧ 0 < 1 + i + (μ - k) * z ∧
      0 < (1 + i) * q - p * (g + i) ∧ 0 ≤ μ - k ∧
      (∀ e : ℝ, e * (1 + i) = d * (g + i) → 0 < e * (y - k ^ 2) - d * (i * y + j * k)) := by
  have hk0 : 0 < k := by linarith
  have hi1 : 0 < 1 + i := by linarith
  have hkj : 0 < k - j := by linarith
  have hAq : p * (g + i) < (1 + i) * q := by
    linarith only [hA, mul_pos hi1 (sub_pos.2 hr1), mul_nonneg hi1.le hδ0, mul_nonneg hkj.le hδ0]
  have hqpi : 0 < q - p * i := by
    have : 0 < (1 + i) * (q - p * i) := by linarith only [hAq, mul_pos hp0 hW]
    exact pos_of_mul_pos_right this hi1.le
  have h5 : (p + q) * k ≤ (q - p * i) * μ := by
    have key : (g - i ^ 2) * ((q - p * i) * μ - (p + q) * k) =
        (1 + i) * (q * (i * k + j) - p * (g * k + i * j)) := by
      linear_combination (q - p * i) * hμ
    have h0 : 0 ≤ (g - i ^ 2) * ((q - p * i) * μ - (p + q) * k) := by
      rw [key]; exact mul_nonneg hi1.le (by linarith)
    have := nonneg_of_mul_nonneg_right h0 hW
    linarith
  have hcp : 0 < p + q - 1 - r * μ := by linarith
  have t1 : 0 < (p + q - 1 - r * μ) * (q - p * i) := mul_pos hcp hqpi
  have t2 : 0 ≤ r * ((q - p * i) * μ - (p + q) * k) := mul_nonneg hr0.le (by linarith)
  have t3 : 0 < (1 - p) * ((1 + i) * q - p * (g + i)) := mul_pos (by linarith) (by linarith)
  have t4 : 0 < (1 - r) * (k * (p + q - 1 - r * μ)) := mul_pos (by linarith) (mul_pos hk0 hcp)
  have t5 : 0 ≤ (1 - r) * ((1 - p) * (k - j)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hkj.le)
  have h4 : 0 < r * ((1 - r) * (y - k * μ) - p * (k - j)) := by
    unfold ipn108 at hG
    linarith only [t1, t2, t3, t4, t5, hG]
  have h4' : 0 < (1 - r) * (y - k * μ) - p * (k - j) := pos_of_mul_pos_right h4 hr0.le
  have hyk : 0 < y - k * μ := by
    have : 0 < (1 - r) * (y - k * μ) := by linarith only [h4', mul_pos hp0 hkj]
    exact pos_of_mul_pos_right this (by linarith)
  refine ⟨hyk, by linarith, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z * (y - k * μ) = k - j := ⟨(k - j) / (y - k * μ), div_mul_cancel₀ _ hyk.ne'⟩
  have hz0 : 0 < z := pos_of_mul_pos_left (by rw [hz]; exact hkj) hyk.le
  have hpz : p * z < 1 - r := by
    have e1 : p * z * (y - k * μ) = p * (k - j) := by rw [mul_assoc, hz]
    have : p * z * (y - k * μ) < (1 - r) * (y - k * μ) := by linarith
    exact lt_of_mul_lt_mul_right this hyk.le
  have hμk : 0 ≤ μ - k := by
    have key : (g - i ^ 2) * (μ - k) = (1 + i) * (j + i * k) := by linear_combination hμ
    have h0 : 0 ≤ (g - i ^ 2) * (μ - k) := by rw [key]; exact mul_nonneg hi1.le (add_nonneg hj (mul_nonneg hi hk0.le))
    exact nonneg_of_mul_nonneg_right h0 hW
  refine ⟨z, hz0, hpz, hz, ?_, by linarith, ?_, by linarith, hμk, ?_⟩
  · have : 0 < p * ((r - f) - (d - p) * z) := by
      have m := mul_lt_mul_of_pos_left hpz (by linarith : 0 < d - p)
      linarith [m, h8]
    exact pos_of_mul_pos_right this hp0.le
  · exact add_pos_of_pos_of_nonneg hi1 (mul_nonneg hμk hz0.le)
  · intro e he
    have key : (1 + i) * (e * (y - k ^ 2) - d * (i * y + j * k)) = d * ((g - i ^ 2) * (y - k * μ)) := by
      linear_combination (y - k ^ 2) * he + d * k * hμ
    have : 0 < (1 + i) * (e * (y - k ^ 2) - d * (i * y + j * k)) := by
      rw [key]; exact mul_pos hd0 (mul_pos hW hyk)
    exact pos_of_mul_pos_right this hi1.le

/-! ### facet signs at `R = -A + (1 + μ z) B + z C` (raw facet values) -/

/-- facet 2 (025): `n2(R) < 0` -/
private theorem n2_108 {f1 f6 d e f μ z : ℝ} (hf1 : f1 < 0) (hf : 0 < f) (hz : 0 < z)
    (hμ5 : f * μ < d + e - 1) (E : 0 - f1 = d * (0 - f1) + e * (0 - f1) + f * (f6 - f1)) :
    -1 * (0 - f1) + (1 + μ * z) * (0 - f1) + z * (f6 - f1) < 0 := by
  have key : f * (-1 * (0 - f1) + (1 + μ * z) * (0 - f1) + z * (f6 - f1)) =
      z * (f1 * ((d + e - 1) - f * μ)) := by linear_combination (-z) * E
  have h1 : f1 * ((d + e - 1) - f * μ) < 0 := mul_neg_of_neg_of_pos hf1 (by linarith)
  have h2 : z * (f1 * ((d + e - 1) - f * μ)) < 0 := mul_neg_of_pos_of_neg hz h1
  by_contra hn; push Not at hn
  linarith only [mul_nonneg hf.le hn, key, h2, hf, hn]

/-- facet 4 (046): `f2 - f1 < 0` from `a + c > 1` -/
private theorem b4_108 {f1 f2 a b c : ℝ} (hf1 : f1 < 0) (hb : 0 < b) (hac : 1 < a + c)
    (E : 0 - f1 = a * (0 - f1) + b * (f2 - f1) + c * (0 - f1)) : f2 - f1 < 0 := by
  have key : b * (f2 - f1) = f1 * (a + c - 1) := by linear_combination -E
  have : b * (f2 - f1) < 0 := by rw [key]; exact mul_neg_of_neg_of_pos hf1 (by linarith)
  by_contra hn; push Not at hn
  linarith only [this, mul_nonneg hb.le hn]

/-- facet 4: `n4(R) < 0` -/
private theorem n4_108 {f1 f2 y z : ℝ} (hf1 : f1 < 0) (hb4 : f2 - f1 < 0) (hz1 : z < 1)
    (hy : 0 < y) : -1 * (0 - f1) + y * (f2 - f1) + z * (0 - f1) < 0 := by
  nlinarith [mul_pos hy (neg_pos.2 hb4), mul_pos (sub_pos.2 hz1) (neg_pos.2 hf1)]

/-- facet 6 (235): `n6(R) > 0` -/
private theorem n6_108 {f0 f1 f6 μ z : ℝ} (hf0 : f0 < 0) (hf1 : f1 < 0) (hj6 : 0 ≤ f6 - f1) (hμ : 0 ≤ μ)
    (hz : 0 < z) : 0 < -1 * (f0 - f1) + (1 + μ * z) * (0 - f1) + z * (f6 - f1) := by
  linarith only [mul_nonneg hμ (mul_pos hz (neg_pos.2 hf1)).le, mul_nonneg hz.le hj6, hf0, hμ, hz,
    hf1, hj6]

/-- facet 8 (346): `n8(R) < 0` -/
private theorem n8_108 {p q r a b c y z : ℝ} (hp : 0 < p) (hc : 0 < c) (hb : b < 0) (hq : 0 < q)
    (hv3 : p * a + q * b = (1 - r) * c) (hpz : p * z < 1 - r) (hy : 0 < y) :
    -1 * a + y * b + z * c < 0 := by
  have h1 : p * z * c < (1 - r) * c := mul_lt_mul_of_pos_right hpz hc
  have h2 : p * a > p * (z * c) := by linarith only [mul_pos hq (neg_pos.2 hb), hv3, h1, hq, hb]
  have h3 : a > z * c := lt_of_mul_lt_mul_left h2 hp.le
  linarith only [h3, mul_pos hy (neg_pos.2 hb)]

/-- facet 3 (0345): `n3(R) < 0` -/
theorem n3_108 {f1 f2 f6 d e f μ z : ℝ} (hf1 : f1 < 0) (hf2 : f2 < 0) (hf6 : f6 < 0) (hf : 0 < f)
    (hz : 0 < z) (hz1 : z < 1) (hμ0 : 0 ≤ μ) (hμ5 : f * μ < d + e - 1) (hdf : 1 ≤ d + f)
    (E : 0 - f1 = d * (0 - f1) + e * (f2 - f1) + f * (f6 - f1)) :
    -1 * (0 - f1) + (1 + μ * z) * (f2 - f1) + z * (f6 - f1) < 0 := by
  have hα : f1 + z * (f6 - f1) < 0 := by linarith only [mul_pos hz (neg_pos.2 hf6), mul_pos (sub_pos.2 hz1) (neg_pos.2 hf1), hz, hf6, hz1, hf1]
  have h5 : f * (f1 + z * (f6 - f1) + (f2 - f1) * (1 + (d + e - 1) / f * z)) = f2 * (f - (1 - d) * z) := by
    field_simp
    linear_combination (-z) * E
  have hpos : 0 < f - (1 - d) * z := by
    rcases le_or_gt (1 - d) 0 with h | h
    · nlinarith only [hf, hz1, hz, hdf]
    · linarith only [mul_pos h (sub_pos.2 hz1), hdf, h, hz1]
  have h6 : f1 + z * (f6 - f1) + (f2 - f1) * (1 + (d + e - 1) / f * z) < 0 := by
    have : f * (f1 + z * (f6 - f1) + (f2 - f1) * (1 + (d + e - 1) / f * z)) < 0 := by
      rw [h5]; exact mul_neg_of_neg_of_pos hf2 hpos
    by_contra hn; push Not at hn; linarith only [mul_nonneg hf.le hn, this, hf, hn]
  have hy5 : 1 + μ * z ≤ 1 + (d + e - 1) / f * z := by
    have : μ ≤ (d + e - 1) / f := by rw [le_div_iff₀ hf]; linarith
    nlinarith only [hz, this]
  have e0 : -1 * (0 - f1) + (1 + μ * z) * (f2 - f1) + z * (f6 - f1) =
      f1 + z * (f6 - f1) + (f2 - f1) * (1 + μ * z) := by ring
  rw [e0]
  rcases le_or_gt (f2 - f1) 0 with hb | hb
  · linarith only [mul_nonneg (neg_nonneg.2 hb) (mul_nonneg hμ0 hz.le), hα, hb, hμ0, hz]
  · linarith only [mul_le_mul_of_nonneg_left hy5 hb.le, h6, hy5, hb]

section Geo

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103 Minimality.A103c Minimality.A103e Minimality.A101q

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

set_option maxHeartbeats 16000000 in
/-- **A108 strict, `k > j`**: `e (1 + i) < d (g + i)` in raw form. -/
theorem a108_kj (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2) :
    Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1) := by
  by_contra hneg; push Not at hneg
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have det12 := (Minimality.A590.gram_facts F c.hCR.1).2.2.2.2.2.2
  have det01 := (Minimality.FootView012b.v012_pos_of_ob1 F c.hCR.1).2.2.1
  have det02 := det02_103f F
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact det01.ne'
  obtain ⟨m, h, hm, hh, ort0, hmh, h5a, h5b⟩ := foot_kj c
  have hb : 0 < Yf x 4 1 := by
    have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.1]
  have hr0 : 0 < Yf x 3 2 := lt_trans (yf52_pos F) (f_lt_r c)
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ det01.ne'
  have rG := guard_raw_kj c
  have rA := a20_raw_kj c
  have hlam := lam_103 F
  rw [ipV_103] at rG rA
  obtain ⟨g, hg⟩ : ∃ g, Gm x 0 0 = g * Gm x 1 1 := ⟨Gm x 0 0 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨y, hy⟩ : ∃ y, Gm x 2 2 = y * Gm x 1 1 := ⟨Gm x 2 2 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨i, hi⟩ : ∃ i, Gm x 0 1 = -(i * Gm x 1 1) :=
    ⟨-(Gm x 0 1 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨j, hj⟩ : ∃ j, Gm x 0 2 = -(j * Gm x 1 1) :=
    ⟨-(Gm x 0 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨k, hk⟩ : ∃ k, Gm x 1 2 = -(k * Gm x 1 1) :=
    ⟨-(Gm x 1 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  have hi0 : 0 ≤ i := by
    by_contra hn; push Not at hn
    rw [hi] at g01; linarith only [g01, mul_pos (neg_pos.2 hn) g11]
  have hj0 : 0 ≤ j := by
    by_contra hn; push Not at hn
    rw [hj] at g02; linarith only [g02, mul_pos (neg_pos.2 hn) g11]
  have hjk : j < k := by
    by_contra hn; push Not at hn
    rw [hk, hj] at hkk; linarith only [hkk, mul_nonneg (sub_nonneg.2 hn) g11.le]
  have hG2 : 0 < Gm x 1 1 ^ 2 := by positivity
  have hW : 0 < g - i ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g - i ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g - i ^ 2) = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [hg, hi]; ring
      rw [e]; exact det01
    exact pos_of_mul_pos_right this hG2.le
  have hY2 : 0 < y - k ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (y - k ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (y - k ^ 2) = Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by rw [hk, hy]; ring
      rw [e]; exact det12
    exact pos_of_mul_pos_right this hG2.le
  have hΔ : 0 < g * y - j ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g * y - j ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g * y - j ^ 2) = Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by rw [hg, hy, hj]; ring
      rw [e]; exact det02
    exact pos_of_mul_pos_right this hG2.le
  have hμ : mu012 x * (g - i ^ 2) = (1 + i) * j + (g + i) * k := by
    have : Gm x 1 1 ^ 2 * (mu012 x * (g - i ^ 2) - ((1 + i) * j + (g + i) * k)) = 0 := by
      rw [hg, hi, hj, hk] at hμM; linear_combination hμM
    have := (mul_eq_zero.1 this).resolve_left hG2.ne'
    linarith only [this]
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = Yf x 3 2 - A20.a20Lam F := ⟨_, rfl⟩
  have hA : Yf x 3 0 * (g + i) ≤ (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ := by
    have h0 : Gm x 1 1 * (Yf x 3 0 * (g + i) - ((1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ)) ≤ 0 := by
      rw [hδd]; rw [hg, hi, hj, hk, hy] at rA; linarith only [rA]
    have := nonpos_of_scale_103f g11 h0
    linarith only [this]
  have hδ : δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by rw [hδd]; exact hlam
  have hG : ipn108 g i j k y (Yf x 3 0 - 1) (Yf x 3 1) (Yf x 3 2) (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rG; unfold ipn108; linarith only [rG]
  have h1 : Yf x 3 0 * (g * k + i * j) ≤ Yf x 3 1 * (i * k + j) := by
    have h := ineq5 c hkk
    have h0 : Gm x 1 1 ^ 2 * (Yf x 3 0 * (g * k + i * j) - Yf x 3 1 * (i * k + j)) ≤ 0 := by
      rw [hg, hi, hj, hk] at h; linarith only [h]
    have := nonpos_of_scale_103f hG2 h0
    linarith only [this]
  have hmh' : m + h = Yf x 3 1 + Yf x 3 2 - 1 := hmh
  have hg0 : 0 < g := by have := sq_nonneg i; linarith only [hW, this]
  have hμ0 : 0 ≤ mu012 x := by
    by_contra hneg; push Not at hneg
    have : 0 ≤ (1 + i) * j + (g + i) * k := by
      have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    linarith only [mul_neg_of_neg_of_pos hneg hW, hμ, this]
  -- caps at vertices 3 and 5 (strict 012 caps)
  have h3c := (Minimality.A8.pkg2 c.hCR c.hr).2.2.1
  have h5c := (Minimality.A8.pkg2 c.hCR c.hr).2.2.2
  rw [h012_eq F hM22] at h3c h5c
  have hcap3 : Yf x 3 2 * mu012 x < Yf x 3 0 + Yf x 3 1 - 1 := by linarith only [h3c]
  have hcap5 : Yf x 5 2 * mu012 x < Yf x 5 0 + Yf x 5 1 - 1 := by linarith only [h5c]
  have hK : 1 < Yf x 3 1 + Yf x 3 2 := by linarith only [hmh', hm, hh]
  have hp0 := A95.hp3 F
  have hd0 := yf50_pos F
  have hf0 := yf52_pos F
  have he0 := yf51_pos F
  have hr1 := c.hr1
  have hδpos : 0 ≤ δ := by
    have hd2 : 0 < Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1 := by linarith only [c.hde, hf0]
    have : 0 < δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) := by
      rw [hδ]; exact mul_pos (by linarith only [hp0, hK]) hf0
    exact (pos_of_mul_pos_left this hd2.le).le
  -- facet 8 data
  have c8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have j8 : F.f 8 (x 2) < F.f 8 (x 1) := by
    have := (j8_neg_iff F).1 c.hJ
    rw [F.inner_sub] at this; exact sub_neg.mp this
  have E83 := ex_103 F 8 3
  have E85 := ex_103 F 8 5
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at E83
  have n85 := F.neg 8 5 (by decide)
  rw [F.zero 8 6 (by decide)] at E85
  have h8 : Yf x 5 0 * (1 - Yf x 3 2) < Yf x 3 0 * (1 - Yf x 5 2) := by
    refine h8_108 (a := F.f 8 (x 0) - F.f 8 (x 1)) (b := F.f 8 (x 2) - F.f 8 (x 1)) (c := -F.f 8 (x 1))
      hp0 c8 (sub_neg.2 j8) (Ctx.pe c) ?_ ?_
    · linarith only [E83]
    · linarith only [E85, n85]
  obtain ⟨hyk, h4, z, hz0, hpz, hz, hg53, hg36, hz2, hAq, hμk, hder⟩ :=
    key108 hi0 hj0 hjk hW hp0 hp1 hr0 hr1 hd0 (Ctx.dp c) hμ hcap3 h1 hA hδpos hG h8
  have hneg' : Yf x 5 0 * (g + i) ≤ Yf x 5 1 * (1 + i) := by
    have : Gm x 1 1 * (Yf x 5 0 * (g + i)) ≤ Gm x 1 1 * (Yf x 5 1 * (1 + i)) := by
      rw [hg, hi] at hneg; linarith only [hneg]
    exact le_of_mul_le_mul_left this g11
  have hpr := (Minimality.A11.pq_pr_gt c.hCR c.hq c.hr).2
  have hz1 : z < 1 := by
    exact lt_of_mul_lt_mul_left (hpz.trans (by linarith only [hpr])) hp0.le
  have hyR : 0 < 1 + mu012 x * z := by linarith only [mul_nonneg hμ0 hz0.le]
  have hdf := Minimality.A601.df_ge_one c.hCR c.hq
  -- facet signs
  have n2s : ⟪F.N 2, (-1:ℝ) • (x 0 - x 1) + (1 + mu012 x * z) • (x 2 - x 1) + z • (x 6 - x 1)⟫ < 0 := by
    have E := ex_103 F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at E
    rw [nW99, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    exact n2_108 (F.neg 2 1 (by decide)) hf0 hz0 (by linarith only [hcap5]) E
  have n3s : ⟪F.N 3, (-1:ℝ) • (x 0 - x 1) + (1 + mu012 x * z) • (x 2 - x 1) + z • (x 6 - x 1)⟫ < 0 := by
    have E := ex_103 F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at E
    rw [nW99, F.zero 3 0 (by decide)]
    exact n3_108 (F.neg 3 1 (by decide)) (F.neg 3 2 (by decide)) (F.neg 3 6 (by decide)) hf0 hz0 hz1 hμ0
      (by linarith only [hcap5]) hdf E
  have n4s : ⟪F.N 4, (-1:ℝ) • (x 0 - x 1) + (1 + mu012 x * z) • (x 2 - x 1) + z • (x 6 - x 1)⟫ < 0 := by
    have E := ex_103 F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at E
    have hac : 1 < Yf x 4 0 + Yf x 4 2 := by
      by_contra hn; push Not at hn
      have h1' := mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith only [hn] : Yf x 4 0 + Yf x 4 2 - 1 ≤ 0)
      have h2' := mul_pos (add_pos hp0 hh) hb
      linarith only [h5a, h5b, h1', h2']
    have hb4 := b4_108 (F.neg 4 1 (by decide)) hb hac E
    rw [nW99, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    exact n4_108 (F.neg 4 1 (by decide)) hb4 hz1 hyR
  have n6s : 0 < ⟪F.N 6, (-1:ℝ) • (x 0 - x 1) + (1 + mu012 x * z) • (x 2 - x 1) + z • (x 6 - x 1)⟫ := by
    have j6 : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
      have := j6_of_j8mirror F c.hJ'; rwa [F.inner_sub] at this
    rw [nW99, F.zero 6 2 (by decide)]
    exact n6_108 (F.neg 6 0 (by decide)) (F.neg 6 1 (by decide)) j6 hμ0 hz0
  have n8s : ⟪F.N 8, (-1:ℝ) • (x 0 - x 1) + (1 + mu012 x * z) • (x 2 - x 1) + z • (x 6 - x 1)⟫ < 0 := by
    have E := ex_103 F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at E
    rw [nW99, F.zero 8 6 (by decide)]
    have := n8_108 (a := F.f 8 (x 0) - F.f 8 (x 1)) (b := F.f 8 (x 2) - F.f 8 (x 1)) (c := -F.f 8 (x 1)) (r := Yf x 3 2)
      hp0 c8 (sub_neg.2 j8) (yf31_pos F) (by linarith only [E]) hpz hyR
    linarith only [this]
  obtain ⟨R, hR⟩ : ∃ R : ℝ³, R = (-1:ℝ) • (x 0 - x 1) + (1 + mu012 x * z) • (x 2 - x 1) + z • (x 6 - x 1) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ³, S = (0:ℝ) • (x 0 - x 1) + y • (x 2 - x 1) + k • (x 6 - x 1) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ³, U = (0:ℝ) • (x 0 - x 1) + (-1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := ⟨_, rfl⟩
  rw [← hR] at n2s n3s n4s n6s n8s
  have hk0 : 0 < k := hj0.trans_lt hjk
  have hX := g11
  have hzX : Gm x 1 1 * (z * (y - k * mu012 x)) = Gm x 1 1 * (k - j) := by rw [hz]
  have eB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have Δne := det3_e026_ne F
  have hΔ2 := mul_self_pos.2 Δne
  have hAq' : 0 < (1 + i) * Yf x 3 1 - Yf x 3 0 * (g + i) := hAq
  have z2n : 0 < 1 + i + (mu012 x - k) * z := hz2
  have v26 : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have e6 : (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) = x 6 - x 1 := by module
  have iz2 : ⟪x 2 - x 6, R⟫ = Gm x 1 1 * (1 + i + (mu012 x - k) * z) := by
    rw [v26, hR, ipc, hg, hi, hj, hk, hy]; linear_combination (-(Gm x 1 1)) * hz
  have iz3 : (1 + i) * ⟪x 3 - x 6, R⟫ =
      Gm x 1 1 * ((1 + i) * Yf x 3 1 - Yf x 3 0 * (g + i)) * (1 + i + (mu012 x - k) * z) := by
    rw [u_eq F, hR, ipc, hg, hi, hj, hk, hy]
    linear_combination (Gm x 1 1 * Yf x 3 0 * z) * hμ + (Gm x 1 1 * (1 + i) * (Yf x 3 2 - 1)) * hz
  have iz5 : (1 + i) * ⟪x 5 - x 6, R⟫ =
      Gm x 1 1 * ((1 + i) * Yf x 5 1 - Yf x 5 0 * (g + i)) * (1 + i + (mu012 x - k) * z) := by
    rw [x5_eq F, hR, ipc, hg, hi, hj, hk, hy]
    linear_combination (Gm x 1 1 * Yf x 5 0 * z) * hμ + (Gm x 1 1 * (1 + i) * (Yf x 5 2 - 1)) * hz
  have iz5S : ⟪x 5 - x 6, S⟫ = Gm x 1 1 * (Yf x 5 1 * (y - k ^ 2) - Yf x 5 0 * (i * y + j * k)) := by
    rw [x5_eq F, hS, ipc, hg, hi, hj, hk, hy]; ring
  have iz1 : ⟪x 6 - x 1, R⟫ = 0 := by
    have e := ipc x 0 0 1 (-1) (1 + mu012 x * z) z
    rw [e6] at e
    rw [hR, e, hi, hj, hk, hy]; linear_combination (Gm x 1 1) * hz
  have iz1S : ⟪x 6 - x 1, S⟫ = 0 := by
    have e := ipc x 0 0 1 0 y k
    rw [e6] at e
    rw [hS, e, hi, hj, hk, hy]; ring
  have iz1U : ⟪x 6 - x 1, U⟫ = Gm x 1 1 * k := by
    have e := ipc x 0 0 1 0 (-1) 0
    rw [e6] at e
    rw [hU, e, hk]; ring
  have key := split12536L3_101q F c.hCR (xs := 1) (y := 1 + mu012 x * z) (f := z) one_pos hyR hz0
    (R := R) (by rw [hR]) S U
    (Or.inl (neg_pos.2 n2s)) (Or.inl (neg_pos.2 n3s)) (Or.inl (neg_pos.2 n4s)) (Or.inl n6s) (Or.inl (neg_pos.2 n8s))
    (Or.inl (by rw [hR, det3_cc (x3_eq F) eB rfl]; linarith only [mul_pos hg53 hΔ2]))
    (Or.inl (by rw [hR, det3_cc (x6x3_eq F) eB rfl]; linarith only [mul_pos hg36 hΔ2]))
    (Or.inl (by rw [iz2]; exact mul_pos g11 z2n))
    (by
      rcases hneg'.lt_or_eq with h | h
      · refine Or.inl ?_
        have : 0 < (1 + i) * ⟪x 5 - x 6, R⟫ := by
          rw [iz5]; exact mul_pos (mul_pos g11 (by linarith only [h])) z2n
        exact pos_of_mul_pos_right this (by linarith only [hi0])
      · refine Or.inr ⟨?_, Or.inl ?_⟩
        · have h0 : (1 + i) * ⟪x 5 - x 6, R⟫ = 0 := by
            rw [iz5]
            have h00 : (1 + i) * Yf x 5 1 - Yf x 5 0 * (g + i) = 0 := by linarith only [h]
            rw [h00]; ring
          exact (mul_eq_zero.1 h0).resolve_left (by linarith only [hi0])
        · rw [iz5S]; exact mul_pos g11 (hder (Yf x 5 1) h.symm))
    (Or.inl (by
      have : 0 < (1 + i) * ⟪x 3 - x 6, R⟫ := by
        rw [iz3]; exact mul_pos (mul_pos g11 hAq') z2n
      exact pos_of_mul_pos_right this (by linarith only [hi0])))
    (Or.inr ⟨iz1, Or.inr ⟨iz1S, by rw [iz1U]; exact mul_pos g11 hk0⟩⟩)
  exact A48b.noSplit_of_dom F c.hCR key

end Geo

end Minimality.A108L
