module

public import Minimality.HeadCE1
public import Minimality.L8T3

namespace Minimality.HeadCE1Proof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.HeadSelf2 Minimality.TailK2Close Minimality.MidAssembly Minimality.HeadCE1

/-- Exact ring identity for A307 Lemma 1 (`346` strictly UP whenever `236` is UP). -/
public theorem lemma1_346_id (o3 p q r a b c : ℝ) (he3 : o3 * p - q = r - 1) :
    (a * (1 - r) + p * (c - 1)) * o3 - (q * (c - 1) + b * (1 - r)) =
      (1 - r) * (1 + o3 * a - b - c) := by
  have hq : q = o3 * p + 1 - r := by linarith
  rw [hq]
  ring

/-- Lemma 1 inequality: under `r ≤ 1` and `b + c ≤ 1 + o3 * a`, the `346` numerator at `λ_r = o3` is `≥ 0`. -/
public theorem lemma1_346_nonneg (o3 p q r a b c : ℝ)
    (he3 : o3 * p - q = r - 1) (hr : r ≤ 1) (hl : b + c ≤ 1 + o3 * a) :
    0 ≤ (a * (1 - r) + p * (c - 1)) * o3 - (q * (c - 1) + b * (1 - r)) := by
  rw [lemma1_346_id o3 p q r a b c he3]
  exact mul_nonneg (by linarith) (by linarith)

/-- A307 Lemma 2 (H1): `h6 < h5` and `h6 < h3` whenever `f < 1`, `r ≤ 1`, `0 ≤ μ`, and `0 < d + e`, `0 < p + q`. -/
public theorem lemma2_H1 {d e f p q r μ : ℝ}
    (hf : f < 1) (hr : r ≤ 1) (hμ : 0 ≤ μ) (hde : 0 < d + e) (hpq : 0 < p + q) :
    -μ < (d + e) - f * μ ∧ -μ < (p + q) - r * μ := by
  constructor
  · have h1 : (1 - f) * μ ≥ 0 := mul_nonneg (by linarith) hμ
    linarith
  · have h2 : (1 - r) * μ ≥ 0 := mul_nonneg (by linarith) hμ
    linarith

/-- A307 Lemma 2 (H2): if `h5 ≤ 1` (`d + e - f * μ ≤ 1`), `d + e - 1 = o5 * f`, `0 < f`, and `p + q - 1 < o5 * r`,
`a + b - 1 < o5 * c`, with `r > f`, `c > f`, `r ≤ c`, `s < 1`, then `h4 < h3 < h5 ≤ 1`. -/
public theorem lemma2_H2 {a b c d e f p q r o5 μ s : ℝ}
    (h5 : (d + e) - f * μ ≤ 1) (ho5 : d + e - 1 = o5 * f) (hf : 0 < f)
    (_hl3 : p + q - 1 < o5 * r) (hl4 : a + b - 1 < o5 * c)
    (hrf : f < r) (_hcf : f < c) (hrc : r ≤ c) (hs1 : s < 1)
    (hLo5 : (p + q - r * o5) - 1 = s * (a + b - c * o5 - 1)) :
    (a + b) - c * μ < (p + q) - r * μ ∧
    (p + q) - r * μ < (d + e) - f * μ ∧
    (d + e) - f * μ ≤ 1 := by
  have hμ5 : o5 ≤ μ := by
    have : f * o5 ≤ f * μ := by linarith
    exact le_of_mul_le_mul_left this hf
  have h4lt1_o5 : a + b - c * o5 < 1 := by linarith
  have h43_o5 : (a + b) - c * o5 < (p + q) - r * o5 := by
    have : (1 - s) * (1 - (a + b - c * o5)) > 0 := mul_pos (by linarith) (by linarith)
    linarith
  have h35 : (p + q) - r * μ < (d + e) - f * μ := by
    have : (r - f) * (μ - o5) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h43 : (a + b) - c * μ < (p + q) - r * μ := by
    have : (c - r) * (μ - o5) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    linarith
  exact ⟨h43, h35, h5⟩

/-- A307 Theorem 1 Quadruple 1 `(2, 5, 3, 4)`: from `h3 - h2 = s*(h4 - h2) + t*(h5 - h2)` with `s, t > 0`
and `1 < s + t`, `(h2, h5, h3, h4)` cannot alternate strictly. -/
public theorem thm1_quad1 {h2 h3 h4 h5 s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - h2 = s * (h4 - h2) + t * (h5 - h2)) :
    ¬ ((h2 < h5 ∧ h3 < h5 ∧ h3 < h4 ∧ h2 < h4) ∨ (h5 < h2 ∧ h5 < h3 ∧ h4 < h3 ∧ h4 < h2)) := by
  rintro (⟨h25, h35, h34, h24⟩ | ⟨h52, h53, h43, h42⟩)
  · have h32 : h2 < h3 := by
      have : s * (h4 - h2) > 0 := mul_pos hs (by linarith)
      have : t * (h5 - h2) > 0 := mul_pos ht (by linarith)
      linarith
    nlinarith [mul_pos hs (by linarith : 0 < h4 - h3), mul_pos ht (by linarith : 0 < h5 - h3),
               mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < h3 - h2)]
  · have h23 : h3 < h2 := by
      have : s * (h4 - h2) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
      have : t * (h5 - h2) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
      linarith
    nlinarith [mul_pos hs (by linarith : 0 < h3 - h4), mul_pos ht (by linarith : 0 < h3 - h5),
               mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < h2 - h3)]

/-- A307 Theorem 1 Quadruple 2 `(2, 5, 3, 6)`. -/
public theorem thm1_quad2 {h2 h3 h5 h6 : ℝ}
    (h63 : h6 < h3) (hH2 : h5 ≤ h2 → h3 < h5) :
    ¬ ((h2 < h5 ∧ h3 < h5 ∧ h3 < h6 ∧ h2 < h6) ∨ (h5 < h2 ∧ h5 < h3 ∧ h6 < h3 ∧ h6 < h2)) := by
  rintro (⟨_, _, h36, _⟩ | ⟨h52, h53, _, _⟩)
  · linarith
  · have := hH2 h52.le; linarith

/-- A307 Theorem 1 Quadruple 3 `(2, 5, 4, 6)`. -/
public theorem thm1_quad3 {h2 h4 h5 h6 : ℝ}
    (h62 : h6 < h2) (hH2 : h5 ≤ h2 → h4 < h5) :
    ¬ ((h2 < h5 ∧ h4 < h5 ∧ h4 < h6 ∧ h2 < h6) ∨ (h5 < h2 ∧ h5 < h4 ∧ h6 < h4 ∧ h6 < h2)) := by
  rintro (⟨_, _, _, h26⟩ | ⟨h52, h54, _, _⟩)
  · linarith
  · have := hH2 h52.le; linarith

/-- A307 Theorem 1 Quadruple 4 `(2, 3, 4, 6)`. -/
public theorem thm1_quad4 {h2 h3 h4 h5 h6 s t : ℝ}
    (h62 : h6 < h2) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t)
    (hL : h3 - h2 = s * (h4 - h2) + t * (h5 - h2))
    (hH2 : h5 ≤ h2 → h4 < h3) :
    ¬ ((h2 < h3 ∧ h4 < h3 ∧ h4 < h6 ∧ h2 < h6) ∨ (h3 < h2 ∧ h3 < h4 ∧ h6 < h4 ∧ h6 < h2)) := by
  rintro (⟨_, _, _, h26⟩ | ⟨h32, h34, _, _⟩)
  · linarith
  · have h52 : h5 < h2 := by
      by_cases h42 : h4 ≤ h2
      · have : s * (h4 - h2) ≥ h4 - h2 := by
          have : (1 - s) * (h2 - h4) ≥ 0 := mul_nonneg (by linarith) (by linarith)
          linarith
        have : t * (h5 - h2) < 0 := by linarith
        by_contra h25; push Not at h25
        have : t * (h5 - h2) ≥ 0 := mul_nonneg ht.le (by linarith)
        linarith
      · push Not at h42
        have : s * (h4 - h2) > 0 := mul_pos hs (by linarith)
        by_contra h25; push Not at h25
        have : t * (h5 - h2) ≥ 0 := mul_nonneg ht.le (by linarith)
        linarith
    exact absurd (hH2 h52.le) (by linarith)

/-- A307 Theorem 1 Quadruple 5 `(5, 3, 4, 6)`. -/
public theorem thm1_quad5 {h2 h3 h4 h5 h6 s t : ℝ}
    (h65 : h6 < h5) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - h2 = s * (h4 - h2) + t * (h5 - h2))
    (hH2 : h5 ≤ h2 → h4 < h3) :
    ¬ ((h5 < h3 ∧ h4 < h3 ∧ h4 < h6 ∧ h5 < h6) ∨ (h3 < h5 ∧ h3 < h4 ∧ h6 < h4 ∧ h6 < h5)) := by
  rintro (⟨_, _, _, h56⟩ | ⟨h35, h34, _, _⟩)
  · linarith
  · by_cases h52 : h5 ≤ h2
    · exact absurd (hH2 h52) (by linarith)
    · push Not at h52
      by_cases h42 : h2 < h4
      · exact thm1_quad1 hs ht hst hL (Or.inl ⟨h52, h35, h34, h42⟩)
      · push Not at h42
        have : (1 - s) * (h2 - h4) ≥ 0 := mul_nonneg (by linarith) (by linarith)
        have : t * (h5 - h2) > 0 := mul_pos ht (by linarith)
        linarith

/-- The remaining `HeadCE1LCTri` exception cell: where `LC012_02` and `LC016_06` both fail
(on `0-2-3-6-4` / `0-2-5-3-6-4` and their `pi24` mirrors) and `LCTriAny` is still open. -/
public def HeadCE1ExcOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → ¬ LC012_02 F → ¬ LCRows F 1 0 6 1 → LCTriAny F

/-- Reduction of the `HeadCE1LCTri` obligation to `HeadCE1ExcOpen`. -/
public theorem headCE1LCTri_of_exc (hE : HeadCE1ExcOpen) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → LCTriAny F := by
  intro x F s t hCR hb hb24 hts hc he
  by_cases h0 : LC012_02 F
  · exact lcTriAny_of_012_02 F h0
  · by_cases h1 : LCRows F 1 0 6 1
    · exact lcTriAny_of_016_06 F h1
    · exact hE x F s t hCR hb hb24 hts hc he h0 h1

end Minimality.HeadCE1Proof
