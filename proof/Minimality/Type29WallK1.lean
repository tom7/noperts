module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185
public import Minimality.Type29WallNeedle
public import Minimality.Type29WallAK
public import Minimality.Type29WallQuadRow

/-!
# Type 29: Complete closure of the `1 ≤ k` branch (`WallK1N`, Astra `A198` §2, `HT505a` step 2)

On the main side, off the two ties, `1 ≤ k` is impossible:
1. Exact Bernstein certificates (`k1_poly25`, `k1_gap_lo`, `k1_gap_hi`, `k1_gap`, `k1_smallR_gap`).
2. Scalar reductions `k1_eps_lt_01` (`A198` §2a: `ε < 1 / 10`) and
   `k1_bootstrap` (`A198` §2b `(30)`: `ε < 0.042`, `22.4 < a`, `R < 2.2`, `1 ≤ k < 1.031`, `0.944 < a * ε`).
3. Direct needle passage `wallK1_of : ... → WallK1N N` (`A198` §2c, via `WallNeedle.boxApplies_of_needle_gram`).

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallK1

/-! ## Step 1: Exact Bernstein basis certificates (`A198` §2a `(25)` and §2c) -/

/-- Exact degree-3 Bernstein proof of `(d0(l) + l)(d0(l) + 2l)² < 4 l (1 + l)` on `[0.0514, 1/3]`. -/
lemma k1_poly25 {l : ℝ} (hl1 : (514 : ℝ) / 10000 ≤ l) (hl2 : l ≤ (1 : ℝ) / 3) :
    let d0 := (514 : ℝ) / 1000 + (38 : ℝ) / 100 * (l - (514 : ℝ) / 10000)
    (d0 + l) * (d0 + 2 * l) ^ 2 < 4 * l * (1 + l) := by
  set t := (l - (514 : ℝ) / 10000) / ((1 : ℝ) / 3 - (514 : ℝ) / 10000)
  have ht0 : 0 ≤ t := by dsimp only [t]; exact div_nonneg (by linarith only [hl1]) (by norm_num)
  have ht1 : 0 ≤ 1 - t := by
    dsimp only [t]
    have : (l - (514 : ℝ) / 10000) / ((1 : ℝ) / 3 - (514 : ℝ) / 10000) ≤ 1 :=
      (div_le_one (by norm_num : (0 : ℝ) < (1 : ℝ) / 3 - (514 : ℝ) / 10000)).mpr (by linarith only [hl2])
    linarith only [this]
  have hl_eq : l = (514 : ℝ) / 10000 + ((1 : ℝ) / 3 - (514 : ℝ) / 10000) * t := by
    dsimp only [t]; field_simp; ring
  have hid :
      4 * l * (1 + l) -
        ((514 : ℝ) / 1000 + (38 : ℝ) / 100 * (l - (514 : ℝ) / 10000) + l) *
          ((514 : ℝ) / 1000 + (38 : ℝ) / 100 * (l - (514 : ℝ) / 10000) + 2 * l) ^ 2 =
      (8326543 : ℝ) / 7812500000 * (1 - t) ^ 3 * t ^ 0 +
      (492840249117 : ℝ) / 781250000000 * (1 - t) ^ 2 * t ^ 1 +
      (562388638992401 : ℝ) / 562500000000000 * (1 - t) ^ 1 * t ^ 2 +
      (27401799649019983 : ℝ) / 140625000000000000 * (1 - t) ^ 0 * t ^ 3 := by
    rw [hl_eq]; ring
  have hpos_s : 0 < (1 - t) ^ 3 + 3 * (1 - t) ^ 2 * t + 3 * (1 - t) * t ^ 2 + t ^ 3 := by
    have : (1 - t) ^ 3 + 3 * (1 - t) ^ 2 * t + 3 * (1 - t) * t ^ 2 + t ^ 3 = ((1 - t) + t) ^ 3 := by ring
    rw [this]; norm_num
  have h1 : 0 ≤ (1 - t) ^ 3 := by positivity
  have h2 : 0 ≤ (1 - t) ^ 2 * t := by positivity
  have h3 : 0 ≤ (1 - t) * t ^ 2 := by positivity
  have h4 : 0 ≤ t ^ 3 := by positivity
  dsimp only
  rw [← sub_pos, hid]
  nlinarith only [h1, h2, h3, h4, hpos_s]

/-- Exact degree-4 Bernstein chord upper bound on `[0.957, 1.35]`. -/
lemma sqrt_bound_k1_lo {l : ℝ} (hl1 : (957 : ℝ) / 1000 ≤ l) (hl2 : l ≤ (135 : ℝ) / 100) :
    √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2)) ≤
      (1039 : ℝ) / 1000 - (323 : ℝ) / 1000 * l := by
  have hr_nn : 0 ≤ (1039 : ℝ) / 1000 - (323 : ℝ) / 1000 * l := by linarith only [hl2]
  have hd_pos : 0 < (1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2 := by positivity
  set t := (l - (957 : ℝ) / 1000) / ((135 : ℝ) / 100 - (957 : ℝ) / 1000)
  have ht0 : 0 ≤ t := div_nonneg (by linarith only [hl1]) (by norm_num)
  have ht1 : 0 ≤ 1 - t := by
    dsimp only [t]
    have : (l - (957 : ℝ) / 1000) / ((135 : ℝ) / 100 - (957 : ℝ) / 1000) ≤ 1 :=
      (div_le_one (by norm_num : (0 : ℝ) < (135 : ℝ) / 100 - (957 : ℝ) / 1000)).mpr (by linarith only [hl2])
    linarith only [this]
  have hl_eq : l = (957 : ℝ) / 1000 + ((135 : ℝ) / 100 - (957 : ℝ) / 1000) * t := by
    dsimp only [t]; field_simp; ring
  have hsq : (1042 : ℝ) / 1000 ≤
      ((1039 : ℝ) / 1000 - (323 : ℝ) / 1000 * l) ^ 2 * ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) := by
    have hid :
        ((1039 : ℝ) / 1000 - (323 : ℝ) / 1000 * l) ^ 2 *
          ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) - (1042 : ℝ) / 1000 =
        (16145600361469830399 : ℝ) / 1000000000000000000000 * (1 - t) ^ 4 * t ^ 0 +
        (548378327914611879 : ℝ) / 5000000000000000000 * (1 - t) ^ 3 * t ^ 1 +
        (41056840560205377 : ℝ) / 200000000000000000 * (1 - t) ^ 2 * t ^ 2 +
        (258226246136139 : ℝ) / 2000000000000000 * (1 - t) ^ 1 * t ^ 3 +
        (3187976180919 : ℝ) / 160000000000000 * (1 - t) ^ 0 * t ^ 4 := by
      rw [hl_eq]; ring
    linarith only [hid, show 0 ≤ (16145600361469830399 : ℝ) / 1000000000000000000000 * (1 - t) ^ 4 * t ^ 0 +
        (548378327914611879 : ℝ) / 5000000000000000000 * (1 - t) ^ 3 * t ^ 1 +
        (41056840560205377 : ℝ) / 200000000000000000 * (1 - t) ^ 2 * t ^ 2 +
        (258226246136139 : ℝ) / 2000000000000000 * (1 - t) ^ 1 * t ^ 3 +
        (3187976180919 : ℝ) / 160000000000000 * (1 - t) ^ 0 * t ^ 4 by positivity]
  have hdiv : (1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) ≤
      ((1039 : ℝ) / 1000 - (323 : ℝ) / 1000 * l) ^ 2 := by
    rwa [div_le_iff₀ hd_pos]
  exact Real.sqrt_le_iff.mpr ⟨hr_nn, hdiv⟩

/-- Exact degree-4 Bernstein chord upper bound on `[1.35, 2.2]`. -/
lemma sqrt_bound_k1_hi {l : ℝ} (hl1 : (135 : ℝ) / 100 ≤ l) (hl2 : l ≤ (22 : ℝ) / 10) :
    √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2)) ≤
      (891 : ℝ) / 1000 - (214 : ℝ) / 1000 * l := by
  have hr_nn : 0 ≤ (891 : ℝ) / 1000 - (214 : ℝ) / 1000 * l := by linarith only [hl2]
  have hd_pos : 0 < (1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2 := by positivity
  set t := (l - (135 : ℝ) / 100) / ((22 : ℝ) / 10 - (135 : ℝ) / 100)
  have ht0 : 0 ≤ t := div_nonneg (by linarith only [hl1]) (by norm_num)
  have ht1 : 0 ≤ 1 - t := by
    dsimp only [t]
    have : (l - (135 : ℝ) / 100) / ((22 : ℝ) / 10 - (135 : ℝ) / 100) ≤ 1 :=
      (div_le_one (by norm_num : (0 : ℝ) < (22 : ℝ) / 10 - (135 : ℝ) / 100)).mpr (by linarith only [hl2])
    linarith only [this]
  have hl_eq : l = (135 : ℝ) / 100 + ((22 : ℝ) / 10 - (135 : ℝ) / 100) * t := by
    dsimp only [t]; field_simp; ring
  have hsq : (1042 : ℝ) / 1000 ≤
      ((891 : ℝ) / 1000 - (214 : ℝ) / 1000 * l) ^ 2 * ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) := by
    have hid :
        ((891 : ℝ) / 1000 - (214 : ℝ) / 1000 * l) ^ 2 *
          ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) - (1042 : ℝ) / 1000 =
        (677315811959 : ℝ) / 40000000000000 * (1 - t) ^ 4 * t ^ 0 +
        (2856899833253 : ℝ) / 10000000000000 * (1 - t) ^ 3 * t ^ 1 +
        (6038751129139 : ℝ) / 10000000000000 * (1 - t) ^ 2 * t ^ 2 +
        (416920783649 : ℝ) / 1250000000000 * (1 - t) ^ 1 * t ^ 3 +
        (14415925001 : ℝ) / 625000000000 * (1 - t) ^ 0 * t ^ 4 := by
      rw [hl_eq]; ring
    linarith only [hid, show 0 ≤ (677315811959 : ℝ) / 40000000000000 * (1 - t) ^ 4 * t ^ 0 +
        (2856899833253 : ℝ) / 10000000000000 * (1 - t) ^ 3 * t ^ 1 +
        (6038751129139 : ℝ) / 10000000000000 * (1 - t) ^ 2 * t ^ 2 +
        (416920783649 : ℝ) / 1250000000000 * (1 - t) ^ 1 * t ^ 3 +
        (14415925001 : ℝ) / 625000000000 * (1 - t) ^ 0 * t ^ 4 by positivity]
  have hdiv : (1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) ≤
      ((891 : ℝ) / 1000 - (214 : ℝ) / 1000 * l) ^ 2 := by
    rwa [div_le_iff₀ hd_pos]
  exact Real.sqrt_le_iff.mpr ⟨hr_nn, hdiv⟩

/-- **`k1_gap`** (`A198` §2c): strict needle gap on `0.957 ≤ l ≤ 2.2` (`R ≥ 1.1`). -/
theorem k1_gap {l : ℝ} (hl1 : (957 : ℝ) / 1000 ≤ l) (hl2 : l ≤ (22 : ℝ) / 10) :
    (1031 : ℝ) / 1000 * √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2)) +
      (217 : ℝ) / 1000 * (l + (91 : ℝ) / 1000) < 1 := by
  rcases le_or_gt l ((135 : ℝ) / 100) with hlo | hhi
  · have hb := sqrt_bound_k1_lo hl1 hlo
    nlinarith only [hb, hl1, hlo]
  · have hb := sqrt_bound_k1_hi hhi.le hl2
    nlinarith only [hb, hhi, hl2]

/-- **`k1_smallR_gap`** (`A198` §2c): strict needle gap for `R < 1.1`. -/
theorem k1_smallR_gap :
    (1031 : ℝ) / 1000 * √(1 - 1 / ((1105 : ℝ) / 1000)) +
      (217 : ℝ) / 1000 * ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / ((916 : ℝ) / 1000) < 1 := by
  have hsq : √(1 - 1 / ((1105 : ℝ) / 1000)) ≤ (309 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  nlinarith only [hsq]

/-! ## Step 2: Two-endpoint elimination `(13)` and `(14)` (`A198` §1d) -/

/-- Convexity of `(a * z + b)^2 / (1 + e * z)` for `z ∈ [lo, hi]` (`1 + e * lo > 0`):
    if `L(z) ≤ (max 0 (c0 - c1 * z))^2 / (d * (1 + e * z))` for an affine `L`,
    and `L(hi) > (max 0 (c0 - c1 * hi))^2 / (d * (1 + e * hi))`,
    then `L(lo) ≤ (max 0 (c0 - c1 * lo))^2 / (d * (1 + e * lo))`. -/
lemma endpoint_lo_of_pospart_sq_div {lo hi z c0 c1 e d A B : ℝ}
    (hlo_z : lo ≤ z) (hz_hi : z ≤ hi)
    (he : 0 < e) (hd : 0 < d) (hy_lo : 0 < 1 + e * lo)
    (h_at_z : A * z + B ≤ (max 0 (c0 - c1 * z)) ^ 2 / (d * (1 + e * z)))
    (h_at_hi : (max 0 (c0 - c1 * hi)) ^ 2 / (d * (1 + e * hi)) < A * hi + B) :
    A * lo + B ≤ (max 0 (c0 - c1 * lo)) ^ 2 / (d * (1 + e * lo)) := by
  have hy_hi : 0 < 1 + e * hi := by nlinarith only [hy_lo, he, hlo_z, hz_hi]
  have hy_z : 0 < 1 + e * z := by nlinarith only [hy_lo, he, hlo_z]
  have hlo_lt_hi : lo < hi := by
    by_contra hc; push Not at hc
    have h1 : z = hi := le_antisymm hz_hi (hc.trans hlo_z)
    rw [h1] at h_at_z; linarith only [h_at_z, h_at_hi]
  set w1 := hi - z
  set w2 := z - lo
  set D := hi - lo
  have hw1 : 0 ≤ w1 := by dsimp only [w1]; linarith only [hz_hi]
  have hw2 : 0 ≤ w2 := by dsimp only [w2]; linarith only [hlo_z]
  have hD : 0 < D := by dsimp only [D]; linarith only [hlo_lt_hi]
  -- Convexity of x -> max(0, x) implies max(0, c0 - c1*z) ≤ (w1*x_lo + w2*x_hi)/D
  set x_lo := max 0 (c0 - c1 * lo)
  set x_hi := max 0 (c0 - c1 * hi)
  set x_z := max 0 (c0 - c1 * z)
  have hx_conv : D * x_z ≤ w1 * x_lo + w2 * x_hi := by
    have hlin : D * (c0 - c1 * z) = w1 * (c0 - c1 * lo) + w2 * (c0 - c1 * hi) := by
      dsimp only [D, w1, w2]; ring
    have h1 : 0 ≤ w1 * x_lo + w2 * x_hi := by
      nlinarith only [hw1, hw2, le_max_left 0 (c0 - c1 * lo), le_max_left 0 (c0 - c1 * hi)]
    have h2 : D * (c0 - c1 * z) ≤ w1 * x_lo + w2 * x_hi := by
      rw [hlin]
      nlinarith only [hw1, hw2, le_max_right 0 (c0 - c1 * lo), le_max_right 0 (c0 - c1 * hi)]
    have : D * x_z = max (D * 0) (D * (c0 - c1 * z)) := by
      dsimp only [x_z]; rw [mul_max_of_nonneg _ _ hD.le]
    rw [this, mul_zero]; exact max_le h1 h2
  -- Titu's lemma: (w1*x_lo + w2*x_hi)^2 / (w1*y_lo + w2*y_hi) ≤ w1*x_lo^2/y_lo + w2*x_hi^2/y_hi
  have htitu : D * (x_z ^ 2 / (d * (1 + e * z))) ≤
      w1 * (x_lo ^ 2 / (d * (1 + e * lo))) + w2 * (x_hi ^ 2 / (d * (1 + e * hi))) := by
    have hx_z_nn : 0 ≤ x_z := le_max_left 0 _
    have hsq : D ^ 2 * x_z ^ 2 ≤ (w1 * x_lo + w2 * x_hi) ^ 2 := by
      have : (D * x_z) ^ 2 ≤ (w1 * x_lo + w2 * x_hi) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hD.le hx_z_nn) hx_conv 2
      linarith only [this, show (D * x_z) ^ 2 = D ^ 2 * x_z ^ 2 by ring]
    have hy_lin : D * (1 + e * z) = w1 * (1 + e * lo) + w2 * (1 + e * hi) := by
      dsimp only [D, w1, w2]; ring
    have hid :
        (w1 * x_lo ^ 2 * (1 + e * hi) + w2 * x_hi ^ 2 * (1 + e * lo)) *
          (w1 * (1 + e * lo) + w2 * (1 + e * hi)) -
        (w1 * x_lo + w2 * x_hi) ^ 2 * ((1 + e * lo) * (1 + e * hi)) =
        w1 * w2 * (x_lo * (1 + e * hi) - x_hi * (1 + e * lo)) ^ 2 := by ring
    have hnn : 0 ≤ w1 * w2 * (x_lo * (1 + e * hi) - x_hi * (1 + e * lo)) ^ 2 := by positivity
    have hcore : (w1 * x_lo + w2 * x_hi) ^ 2 / (D * (1 + e * z)) ≤
        w1 * (x_lo ^ 2 / (1 + e * lo)) + w2 * (x_hi ^ 2 / (1 + e * hi)) := by
      rw [div_le_iff₀ (mul_pos hD hy_z)]
      have hden_pos : 0 < (1 + e * lo) * (1 + e * hi) := mul_pos hy_lo hy_hi
      rw [← mul_le_mul_iff_left₀ hden_pos]
      have hL : (1 + e * lo) * (1 + e * hi) *
          ((w1 * (x_lo ^ 2 / (1 + e * lo)) + w2 * (x_hi ^ 2 / (1 + e * hi))) * (D * (1 + e * z))) =
          (w1 * x_lo ^ 2 * (1 + e * hi) + w2 * x_hi ^ 2 * (1 + e * lo)) *
            (w1 * (1 + e * lo) + w2 * (1 + e * hi)) := by
        rw [hy_lin]; field_simp [hy_lo.ne', hy_hi.ne']
      linarith only [hL, hid, hnn]
    have hdiv := div_le_div_of_nonneg_right hsq (mul_pos hD hy_z).le
    have h2 : D * (x_z ^ 2 / (1 + e * z)) ≤ (w1 * x_lo + w2 * x_hi) ^ 2 / (D * (1 + e * z)) := by
      have : D * (x_z ^ 2 / (1 + e * z)) = D ^ 2 * x_z ^ 2 / (D * (1 + e * z)) := by
        field_simp [hD.ne', hy_z.ne']
      linarith only [this, hdiv]
    have h3 := div_le_div_of_nonneg_right (h2.trans hcore) hd.le
    calc D * (x_z ^ 2 / (d * (1 + e * z)))
        = D * (x_z ^ 2 / (1 + e * z)) / d := by field_simp [hd.ne', hy_z.ne']
      _ ≤ (w1 * (x_lo ^ 2 / (1 + e * lo)) + w2 * (x_hi ^ 2 / (1 + e * hi))) / d := h3
      _ = w1 * (x_lo ^ 2 / (d * (1 + e * lo))) + w2 * (x_hi ^ 2 / (d * (1 + e * hi))) := by
          field_simp [hd.ne', hy_lo.ne', hy_hi.ne']
  -- Combine with affine L(z):
  have hL_lin : D * (A * z + B) = w1 * (A * lo + B) + w2 * (A * hi + B) := by
    dsimp only [D, w1, w2]; ring
  have hw1_pos : 0 < w1 := by
    by_contra hc; push Not at hc
    have h1 : z = hi := le_antisymm hz_hi (by dsimp only [w1] at hc; linarith only [hc])
    have : x_z = x_hi := by dsimp only [x_z, x_hi]; rw [h1]
    rw [h1, this] at h_at_z; exact absurd h_at_hi (not_lt_of_ge h_at_z)
  have hcomb : w1 * (A * lo + B) + w2 * (A * hi + B) ≤
      w1 * (x_lo ^ 2 / (d * (1 + e * lo))) + w2 * (x_hi ^ 2 / (d * (1 + e * hi))) := by
    rw [← hL_lin]; exact (mul_le_mul_of_nonneg_left h_at_z hD.le).trans htitu
  nlinarith only [hcomb, h_at_hi, hw1_pos, hw2]

/-- Endpoint elimination **`(13)`** (`A198` §1d) for `1 ≤ k`:
    uses `endpoint_lo_of_pospart_sq_div` at `ζ ∈ [1/R, j]` to deduce `(13)` at `ζ = 1/R` and `j0`. -/
lemma k1_eq13 {a h ε R C u k n H Hk M w x N0 D0 j0 : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hε : 0 < ε) (hR : 1 < R) (hC : 0 < C) (hu : u = C + ε)
    (hk : 1 ≤ k) (hn : n = 1 - k)
    (hH : 0 < H) (hHk : 0 < Hk) (hHk_ge_H : H ≤ Hk)
    (hM : M = k * R - C) (hM_pos : 0 < M)
    (hR_eq : a * ε = h * (R + ε))
    (hΔ_lt1 : k * R - u < 1)
    (hT_pos : 0 < R - (k * R - u))
    (hw : 0 < w) (hx_lb : w / R ≤ x) (hζ_le_j : x / w ≤ N0 / D0)
    (hD0 : 0 < D0) (hN0_pos : 0 < N0)
    (hDQ : Hk * (u * x + n * w) ≤ h * M * (u * N0 + n * D0))
    (hscale6 : (1 + ε * (x / w)) * (a * ε * (D0 / w) / H) ≤ ε * (D0 / w) / w)
    (hj_le : N0 / D0 ≤ j0) (hj0_le1 : j0 ≤ 1) (huj0_le_k : u * j0 ≤ k) (hkCj0 : 0 < k - C * j0)
    (hAX : ε * (D0 / w) / w ≤ (max 0 (k - (u - 2 * ε) * (x / w))) ^ 2 / (4 * (k - C * (N0 / D0)))) :
    4 * (R + ε) ^ 2 * (k - C * j0) * Hk * (u + n * R) ≤
      M * (M + ε) ^ 2 * H * (u * j0 + n) := by
  have hu_pos : 0 < u := by linarith only [hu, hC, hε]
  have hR_pos : 0 < R := by linarith only [hR]
  have hT_eq : u + n * R = R - (k * R - u) := by rw [hn]; ring
  set ζ := x / w
  set j := N0 / D0
  have hζ_lb : 1 / R ≤ ζ := by
    dsimp only [ζ]; rw [div_le_div_iff₀ hR_pos hw, one_mul]
    exact (div_le_iff₀ hR_pos).mp hx_lb |> fun h => by linarith only [h]
  have hkCj : 0 < k - C * j := by nlinarith only [hkCj0, hC, hj_le]
  have h1j_pos : 0 < u * j + n := by
    have h1 : 0 < u * (1 / R) + n := by
      have : u * (1 / R) + n = (u + n * R) / R := by field_simp [hR_pos.ne']
      rw [this]; exact div_pos (by linarith only [hT_pos, hT_eq]) hR_pos
    nlinarith only [h1, hζ_lb, hζ_le_j, hu_pos]
  set cL := (R + ε) * Hk / (M * H * (u * j + n))
  set A := cL * u
  set B := cL * n
  have h_at_z : A * ζ + B ≤ (max 0 (k - (u - 2 * ε) * ζ)) ^ 2 / (4 * (k - C * j) * (1 + ε * ζ)) := by
    have hA0_lb : A * ζ + B ≤ a * ε * (D0 / w) / H := by
      have hDQ_div : Hk * (u * ζ + n) ≤ h * M * (D0 / w) * (u * j + n) := by
        have h1 := div_le_div_of_nonneg_right hDQ hw.le
        have hL : Hk * (u * x + n * w) / w = Hk * (u * ζ + n) := by dsimp only [ζ]; field_simp [hw.ne']
        have hRr : h * M * (u * N0 + n * D0) / w = h * M * (D0 / w) * (u * j + n) := by
          dsimp only [j]; field_simp [hw.ne', hD0.ne']
        linarith only [h1, hL, hRr]
      have hL_eq : A * ζ + B = (R + ε) * (Hk * (u * ζ + n)) / (M * H * (u * j + n)) := by
        dsimp only [A, B, cL]; ring
      rw [hL_eq, div_le_div_iff₀ (mul_pos (mul_pos hM_pos hH) h1j_pos) hH]
      have hmul := mul_le_mul_of_nonneg_left hDQ_div (show 0 ≤ (R + ε) * H by positivity)
      have hsimp : (R + ε) * H * (h * M * (D0 / w) * (u * j + n)) =
          a * ε * (D0 / w) * (M * H * (u * j + n)) := by
        have h1' : (R + ε) * h = a * ε := by linarith only [hR_eq]
        calc (R + ε) * H * (h * M * (D0 / w) * (u * j + n))
            = (R + ε) * h * (D0 / w) * (M * H * (u * j + n)) := by ring
          _ = a * ε * (D0 / w) * (M * H * (u * j + n)) := by rw [h1']
      linarith only [hmul, hsimp]
    have h1ez_pos : 0 < 1 + ε * ζ := by
      have : 0 ≤ ε * ζ := mul_nonneg hε.le ((div_pos one_pos hR_pos).le.trans hζ_lb)
      linarith only [this]
    have hI_le : a * ε * (D0 / w) / H ≤ (max 0 (k - (u - 2 * ε) * ζ)) ^ 2 / (4 * (k - C * j)) / (1 + ε * ζ) :=
      (le_div_iff₀ h1ez_pos).mpr (by rw [mul_comm]; exact hscale6.trans hAX)
    have heq : (max 0 (k - (u - 2 * ε) * ζ)) ^ 2 / (4 * (k - C * j)) / (1 + ε * ζ) =
        (max 0 (k - (u - 2 * ε) * ζ)) ^ 2 / (4 * (k - C * j) * (1 + ε * ζ)) := by
      field_simp [h1ez_pos.ne', hkCj.ne']
    exact hA0_lb.trans (hI_le.trans_eq heq)
  have h_at_j : (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j) * (1 + ε * j)) < A * j + B := by
    have hL_j : A * j + B = (R + ε) * Hk / (M * H) := by
      dsimp only [A, B, cL]; field_simp [h1j_pos.ne']
    have hL_j_ge1 : 1 ≤ A * j + B := by
      rw [hL_j, one_le_div (mul_pos hM_pos hH)]
      have hM_lt : M < R + ε := by
        have hM_eq : M = k * R - u + ε := by rw [hM, hu]; ring
        linarith only [hT_pos, hM_eq]
      nlinarith only [hM_lt, hHk_ge_H, hH, hM_pos]
    have hnum_ub : (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j)) < 1 + ε * j := by
      have hk_uj_lt1 : k - u * j < 1 := by
        have h1 : u / R ≤ u * j := by
          have := mul_le_mul_of_nonneg_left (hζ_lb.trans hζ_le_j) hu_pos.le
          simpa [div_eq_mul_inv] using this
        have h2 : k - u / R < 1 := by
          have : k - u / R = (k * R - u) / R := by field_simp [hR_pos.ne']
          rw [this]; exact (div_lt_one hR_pos).mpr (by linarith only [hΔ_lt1, hR])
        linarith only [h1, h2]
      have hd1_pos : 0 < ε * j := mul_pos hε (div_pos hN0_pos hD0)
      have hb1_eq : k - (u - 2 * ε) * j = (k - u * j) + 2 * (ε * j) := by ring
      have hden_eq : k - C * j = (k - u * j) + ε * j := by rw [hu]; ring
      rw [div_lt_iff₀ (by linarith only [hkCj])]
      rw [hb1_eq, hden_eq]
      have hb_nn : 0 ≤ k - u * j := by nlinarith only [huj0_le_k, hu_pos, hj_le]
      rw [max_eq_right (by linarith only [hb_nn, hd1_pos])]
      have hid : (1 + ε * j) * (4 * (k - u * j + ε * j)) - (k - u * j + 2 * (ε * j)) ^ 2 =
          (k - u * j) * (4 - (k - u * j)) + 4 * (ε * j) := by ring
      nlinarith only [hid, hb_nn, hk_uj_lt1, hd1_pos]
    have h1ej : 0 < 1 + ε * j := by positivity
    have hdiv : (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j)) / (1 + ε * j) < 1 :=
      (div_lt_one h1ej).mpr hnum_ub
    have heq : (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j) * (1 + ε * j)) =
        (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j)) / (1 + ε * j) := by
      field_simp [h1ej.ne', hkCj.ne']
    rw [heq]; linarith only [hdiv, hL_j_ge1]
  have hlo := endpoint_lo_of_pospart_sq_div hζ_lb hζ_le_j hε (by linarith only [hkCj])
    (by positivity) h_at_z h_at_j
  -- Simplify hlo at ζ = 1/R:
  have hnum_R : k - (u - 2 * ε) * (1 / R) = (M + ε) / R := by
    rw [hM, hu]; field_simp [hR_pos.ne']; ring
  have hMε_nn : 0 ≤ (M + ε) / R := div_nonneg (by linarith only [hM_pos, hε]) hR_pos.le
  rw [hnum_R, max_eq_right hMε_nn] at hlo
  have hL_R : A * (1 / R) + B = (R + ε) * Hk * (u + n * R) / (R * M * H * (u * j + n)) := by
    dsimp only [A, B, cL]; field_simp [hR_pos.ne', hM_pos.ne', hH.ne', h1j_pos.ne']
  have hR_rhs : ((M + ε) / R) ^ 2 / (4 * (k - C * j) * (1 + ε * (1 / R))) =
      (M + ε) ^ 2 / (4 * R * (R + ε) * (k - C * j)) := by
    field_simp [hR_pos.ne', (by linarith only [hR, hε] : R + ε ≠ 0), hkCj.ne']
  rw [hL_R, hR_rhs] at hlo
  have hcross : 4 * (R + ε) ^ 2 * (k - C * j) * Hk * (u + n * R) ≤
      M * (M + ε) ^ 2 * H * (u * j + n) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos (mul_pos hR_pos hM_pos) hH) h1j_pos)
      (mul_pos (mul_pos (by positivity) (by linarith only [hR, hε])) hkCj)] at hlo
    have hmul : R * (4 * (R + ε) ^ 2 * (k - C * j) * Hk * (u + n * R)) ≤
        R * (M * (M + ε) ^ 2 * H * (u * j + n)) := by linarith only [hlo]
    exact le_of_mul_le_mul_left hmul hR_pos
  -- Weaken j ≤ j0:
  have h1 : 4 * (R + ε) ^ 2 * (k - C * j0) * Hk * (u + n * R) ≤
      4 * (R + ε) ^ 2 * (k - C * j) * Hk * (u + n * R) := by
    have hcoeff : 0 ≤ 4 * (R + ε) ^ 2 * Hk * (u + n * R) := by
      have : 0 < u + n * R := by linarith only [hT_pos, hT_eq]
      positivity
    have hsub : 0 ≤ C * (j0 - j) := mul_nonneg hC.le (sub_nonneg.mpr hj_le)
    have hprod : 0 ≤ 4 * (R + ε) ^ 2 * Hk * (u + n * R) * (C * (j0 - j)) := mul_nonneg hcoeff hsub
    linarith only [hprod]
  have h2 : M * (M + ε) ^ 2 * H * (u * j + n) ≤ M * (M + ε) ^ 2 * H * (u * j0 + n) := by
    have hcoeff : 0 ≤ M * (M + ε) ^ 2 * H := by positivity
    have hsub : 0 ≤ u * (j0 - j) := mul_nonneg hu_pos.le (sub_nonneg.mpr hj_le)
    have hprod : 0 ≤ M * (M + ε) ^ 2 * H * (u * (j0 - j)) := mul_nonneg hcoeff hsub
    linarith only [hprod]
  linarith only [h1, hcross, h2]

/-- **`k1_lambda_lb`** (`A198` §2a `(17)`):
    `Λ = Hk * T * j0 / (H * (u * j0 + n)) ≥ Hk / (k * H) ≥ R / (R + ε)`. -/
lemma k1_lambda_lb {h f R ε k u n Δ T H Hk j0 : ℝ}
    (hh : 0 < h) (hf : 0 < f) (hR : 1 < R) (hε : 0 < ε)
    (hk : 1 ≤ k) (hu : 0 < u) (hn : n = 1 - k)
    (hΔ : Δ = k * R - u) (hΔ_lt1 : Δ < 1) (hΔ_pos : 0 < Δ)
    (hT : T = R - Δ) (hT_pos : 0 < T)
    (hH_pos : 0 < H) (hH_lb : h * R * f / ε + h * f ≤ H)
    (hHk_eq : Hk = k * (H - h * f) + h * f)
    (hj0 : j0 = min 1 (k / u)) :
    R / (R + ε) ≤ Hk / (k * H) ∧
    Hk / (k * H) ≤ Hk * T * j0 / (H * (u * j0 + n)) := by
  have hk_pos : 0 < k := by linarith only [hk]
  have hHk_pos : 0 < Hk := by
    rw [hHk_eq]
    have : 0 < H - h * f := by
      have : 0 < h * R * f / ε := div_pos (mul_pos (mul_pos hh (by linarith only [hR])) hf) hε
      linarith only [hH_lb, this]
    nlinarith only [hk, this, mul_pos hh hf]
  have hRε_pos : 0 < R + ε := by linarith only [hR, hε]
  refine ⟨?_, ?_⟩
  · -- Hk / (k * H) = 1 - (k - 1) * hf / (k * H) ≥ 1 - (k - 1) * ε / (k * (R + ε)) ≥ R / (R + ε)
    have hhf_le : h * f / H ≤ ε / (R + ε) := by
      rw [div_le_div_iff₀ hH_pos hRε_pos]
      have : (R + ε) * (h * f) = ε * (h * R * f / ε + h * f) := by field_simp [hε.ne']
      linarith only [this, mul_le_mul_of_nonneg_left hH_lb hε.le]
    have h1' : R / (R + ε) = 1 - ε / (R + ε) := by
      rw [one_sub_div hRε_pos.ne']; ring
    have h2' : Hk / (k * H) = 1 - ((k - 1) / k) * (h * f / H) := by
      rw [hHk_eq]; field_simp [hk_pos.ne', hH_pos.ne']; ring
    rw [h1', h2']
    have hk_frac_le : (k - 1) / k ≤ 1 := (div_le_one hk_pos).mpr (by linarith only)
    have hk_frac_nn : 0 ≤ (k - 1) / k := div_nonneg (by linarith only [hk]) hk_pos.le
    have hhf_nn : 0 ≤ h * f / H := div_nonneg (mul_pos hh hf).le hH_pos.le
    nlinarith only [hhf_le, hk_frac_le, hk_frac_nn, hhf_nn]
  · -- Hk / (k * H) ≤ Hk * T * j0 / (H * (u * j0 + n))
    have hpos_j0 : 0 < j0 := by rw [hj0]; exact lt_min one_pos (div_pos hk_pos hu)
    have hden_pos : 0 < u * j0 + n := by
      rcases le_or_gt u k with huk | hku
      · have hj : j0 = 1 := by rw [hj0]; exact min_eq_left ((one_le_div hu).mpr huk)
        rw [hj, hn]
        have : u = k * R - Δ := by linarith only [hΔ]
        rw [this]; nlinarith only [hk, hR, hΔ_lt1]
      · have hj : j0 = k / u := by rw [hj0]; exact min_eq_right ((div_le_one hu).mpr hku.le)
        rw [hj, hn]; field_simp [hu.ne']; norm_num
    rw [div_le_div_iff₀ (mul_pos hk_pos hH_pos) (mul_pos hH_pos hden_pos)]
    have hcore : u * j0 + n ≤ k * T * j0 := by
      rcases le_or_gt u k with huk | hku
      · have hj : j0 = 1 := by rw [hj0]; exact min_eq_left ((one_le_div hu).mpr huk)
        rw [hj, hn, hT]; nlinarith only [hk, hΔ_lt1, hΔ]
      · have hj : j0 = k / u := by rw [hj0]; exact min_eq_right ((div_le_one hu).mpr hku.le)
        rw [hj, hn]
        have hLHS : u * (k / u) + (1 - k) = 1 := by field_simp [hu.ne']; ring
        rw [hLHS]
        suffices hgoal : u ≤ k ^ 2 * T by
          have : k * T * (k / u) = k ^ 2 * T / u := by ring
          rw [this]; exact (one_le_div hu).mpr hgoal
        rcases eq_or_lt_of_le hk with rfl | hk1
        · rw [hT, hΔ] at *; nlinarith only [hΔ_lt1, hR]
        · have hT1 : R - 1 < T := by rw [hT]; linarith only [hΔ_lt1]
          have hT2 : k - (k - 1) * R ≤ T := by rw [hT, hΔ]; linarith only [hku]
          have hsplit : R ≤ (k + 1) * T := by
            rcases le_or_gt R ((k + 1) / k) with hRlo | hRhi
            · have : (k + 1) * (k - (k - 1) * R) - R = k * ((k + 1) - k * R) := by ring
              have hkr : R * k ≤ k + 1 := (le_div_iff₀ hk_pos).mp hRlo
              nlinarith only [hT2, this, hk_pos, hkr]
            · have : (k + 1) * (R - 1) - R = k * R - (k + 1) := by ring
              have hkr : k + 1 < R * k := (div_lt_iff₀ hk_pos).mp hRhi
              have : (k + 1) * (R - 1) ≤ (k + 1) * T := mul_le_mul_of_nonneg_left hT1.le (by linarith only [hk1])
              linarith only [this, hkr, show (k + 1) * (R - 1) - R = R * k - (k + 1) by ring]
          have hu_eq : u = (k - 1) * R + T := by rw [hT, hΔ]; ring
          rw [hu_eq]
          have : k ^ 2 * T - ((k - 1) * R + T) = (k - 1) * ((k + 1) * T - R) := by ring
          nlinarith only [this, hk1, hsplit]
    have hmul : H * (u * j0 + n) ≤ H * (k * T * j0) := mul_le_mul_of_nonneg_left hcore hH_pos.le
    have hmul2 : Hk * (H * (u * j0 + n)) ≤ Hk * (H * (k * T * j0)) := mul_le_mul_of_nonneg_left hmul hHk_pos.le
    linarith only [hmul2]

/-- **`k1_eps_lt_01`** (`A198` §2a `(18)–(26)`):
    Forces `ε < 1 / 10` on `1 ≤ k` purely from scalar inequalities and `(18)`. -/
theorem k1_eps_lt_01 {h f R ε k u Δ T b1 : ℝ}
    (hh : 0 < h) (hf : 0 < f) (hR : 1 < R) (hε : 0 < ε)
    (hk : 1 ≤ k) (hu : 0 < u) (hΔ : Δ = k * R - u)
    (hΔ_pos : 0 < Δ) (hΔ_lt1 : Δ < 1)
    (hT : T = R - Δ) (hT_pos : 0 < T)
    (hb1 : b1 = max (k - u) 0)
    (h19 : ε < (k - Δ / R) * (R - 1))
    (h20a : k * (1 - Δ / R) ≤ h * (1 + ε / R))
    (h20b : k * (1 - Δ / R) ≤ h + (ε / R) * (Δ / R))
    (h21 : h < k * (ε / R) / (k - 1 + (2 * k - 1) * (ε / R)))
    (h18 : 4 * R * (R + ε) * (ε + b1) ≤ (Δ + ε) * (Δ + 2 * ε) ^ 2) :
    ε < (1 : ℝ) / 10 := by
  have hR_pos : 0 < R := by linarith only [hR]
  set l := ε / R
  set d := Δ / R
  set q := b1 / R
  have hl_pos : 0 < l := div_pos hε hR_pos
  have hd_pos : 0 < d := div_pos hΔ_pos hR_pos
  have hd_lt1 : d < 1 := (div_lt_one hR_pos).mpr (by linarith only [hΔ_lt1, hR])
  have hq_nn : 0 ≤ q := div_nonneg (by rw [hb1]; exact le_max_right _ _) hR_pos.le
  -- (22): l < 1 - d
  have h22 : l < 1 - d := by
    have hk_gt : d + l / (1 - d) < k := by
      have h1d_pos : 0 < 1 - d := by linarith only [hd_lt1]
      have h1 : ε / (R - 1) < k - d := (div_lt_iff₀ (by linarith only [hR])).mpr h19
      have h2 : l / (1 - d) ≤ ε / (R - 1) := by
        dsimp only [l, d]
        have : ε / R / (1 - Δ / R) = ε / (R - Δ) := by field_simp [hR_pos.ne']
        rw [this]
        exact div_le_div_of_nonneg_left hε.le (by linarith only [hR]) (by linarith only [hΔ_lt1])
      linarith only [h1, h2]
    rcases le_or_gt ((1 : ℝ) / 2) d with hd_hi | hd_lo
    · -- Combine h20a and h21: k(1-d) < (1+l) * k * l / (k - 1 + (2k-1)l)
      have hden21 : 0 < k - 1 + (2 * k - 1) * l := by nlinarith only [hk, hl_pos]
      have h1 : (1 - d) * (k - 1 + (2 * k - 1) * l) < l * (1 + l) := by
        have hlt := h20a.trans_lt (mul_lt_mul_of_pos_right h21 (by linarith only [hl_pos]))
        have hk_pos : 0 < k := by linarith only [hk]
        have h2 : k * (1 - d) * (k - 1 + (2 * k - 1) * l) < k * l * (1 + l) := by
          have hmul := mul_lt_mul_of_pos_right hlt hden21
          exact hmul.trans_eq (by rw [mul_assoc, mul_comm (1 + l), ← mul_assoc, div_mul_cancel₀ _ hden21.ne', mul_assoc])
        have hsub : k * ((1 - d) * (k - 1 + (2 * k - 1) * l)) < k * (l * (1 + l)) := by linarith only [h2]
        exact lt_of_mul_lt_mul_left hsub hk_pos.le
      -- Substitute k > d + l / (1 - d):
      have h2 : (1 - d) * (d - 1 + l / (1 - d) + (2 * (d + l / (1 - d)) - 1) * l) < l * (1 + l) := by
        have hcoef : 0 < (1 - d) * (1 + 2 * l) := mul_pos (by linarith only [hd_lt1]) (by linarith only [hl_pos])
        have hsub : (1 - d) * (d - 1 + l / (1 - d) + (2 * (d + l / (1 - d)) - 1) * l) <
            (1 - d) * (k - 1 + (2 * k - 1) * l) := by
          have heq : (1 - d) * (k - 1 + (2 * k - 1) * l) -
              (1 - d) * (d - 1 + l / (1 - d) + (2 * (d + l / (1 - d)) - 1) * l) =
              (1 - d) * (1 + 2 * l) * (k - (d + l / (1 - d))) := by ring
          have hpos := mul_pos hcoef (sub_pos.mpr hk_gt)
          linarith only [heq, hpos]
        linarith only [hsub, h1]
      have hquad : l ^ 2 + (2 * d - 1) * (1 - d) * l < (1 - d) ^ 2 := by
        have h1d : 1 - d ≠ 0 := by linarith only [hd_lt1]
        have heq : (1 - d) * (d - 1 + l / (1 - d) + (2 * (d + l / (1 - d)) - 1) * l) - l * (1 + l) =
            l ^ 2 + (2 * d - 1) * (1 - d) * l - (1 - d) ^ 2 := by
          field_simp [h1d]; ring
        linarith only [h2, heq]
      by_contra hc; push Not at hc
      have h1d_nn : 0 ≤ 1 - d := by linarith only [hd_lt1]
      have hsq_ge : (1 - d) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ h1d_nn hc 2
      have hmid_nn : 0 ≤ (2 * d - 1) * (1 - d) * l :=
        mul_nonneg (mul_nonneg (by linarith only [hd_hi]) h1d_nn) hl_pos.le
      linarith only [hquad, hsq_ge, hmid_nn]
    · -- d < 1/2: suppose l ≥ 1 - d, then k > 1 + d, use h20b + h21
      by_contra hc; push Not at hc
      have hk_gt2 : 1 + d < k := by
        have h1d_pos : 0 < 1 - d := by linarith only [hd_lt1]
        have : 1 ≤ l / (1 - d) := (one_le_div h1d_pos).mpr hc
        linarith only [hk_gt, this]
      have hLHS : (l + d) * (1 - d) < h := by
        have h1d_p : 0 < 1 - d := by linarith only [hd_lt1]
        have hmul := mul_lt_mul_of_pos_right hk_gt h1d_p
        have hsimp : (d + l / (1 - d)) * (1 - d) = d * (1 - d) + l := by field_simp [h1d_p.ne']
        linarith only [h20b, hmul, hsimp]
      have hden_gt : 0 < d + (1 + 2 * d) * l := by positivity
      have hRHS_mono : k * l / (k - 1 + (2 * k - 1) * l) < (1 + d) * l / (d + (1 + 2 * d) * l) := by
        have hden21 : 0 < k - 1 + (2 * k - 1) * l := by nlinarith only [hk, hl_pos]
        rw [div_lt_div_iff₀ hden21 hden_gt]
        have heq : (1 + d) * l * (k - 1 + (2 * k - 1) * l) - k * l * (d + (1 + 2 * d) * l) =
            l * (1 + l) * (k - (1 + d)) := by ring
        have hpos : 0 < l * (1 + l) * (k - (1 + d)) :=
          mul_pos (mul_pos hl_pos (by linarith only [hl_pos])) (sub_pos.mpr hk_gt2)
        linarith only [heq, hpos]
      have hcontr : (l + d) * (1 - d) < (1 + d) * l / (d + (1 + 2 * d) * l) :=
        hLHS.trans (h21.trans hRHS_mono)
      rw [lt_div_iff₀ hden_gt] at hcontr
      -- Expand at t = l - (1 - d) ≥ 0:
      set t := l - (1 - d)
      have ht_nn : 0 ≤ t := by dsimp only [t]; linarith only [hc]
      have hid : (l + d) * (1 - d) * (d + (1 + 2 * d) * l) - (1 + d) * l =
          (1 - d) * (d - 2 * d ^ 2) +
          ((1 - 2 * d) * (1 + 3 * d) + 2 * d ^ 3) * t +
          (1 - d) * (1 + 2 * d) * t ^ 2 := by
        have : l = 1 - d + t := by dsimp only [t]; ring
        rw [this]; ring
      have hc0 : 0 ≤ (1 - d) * (d - 2 * d ^ 2) := mul_nonneg (by linarith only [hd_lt1]) (by nlinarith only [hd_pos, hd_lo])
      have hc1 : 0 ≤ ((1 - 2 * d) * (1 + 3 * d) + 2 * d ^ 3) * t :=
        mul_nonneg (by nlinarith only [hd_pos, hd_lo, pow_nonneg hd_pos.le 3]) ht_nn
      have hc2 : 0 ≤ (1 - d) * (1 + 2 * d) * t ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hd_lt1]) (by positivity)) (sq_nonneg t)
      linarith only [hcontr, hid, hc0, hc1, hc2]
  -- (23): 4 * (1 + l) * (l + q) ≤ (d + l) * (d + 2 * l)^2
  have h23 : 4 * (1 + l) * (l + q) ≤ (d + l) * (d + 2 * l) ^ 2 := by
    have hR3 : 0 < R ^ 3 := by positivity
    have hdiv := div_le_div_of_nonneg_right h18 hR3.le
    have hL : 4 * R * (R + ε) * (ε + b1) / R ^ 3 = 4 * (1 + l) * (l + q) := by
      dsimp only [l, q]; field_simp [hR_pos.ne']
    have hRr : (Δ + ε) * (Δ + 2 * ε) ^ 2 / R ^ 3 = (d + l) * (d + 2 * l) ^ 2 := by
      dsimp only [l, d]; field_simp [hR_pos.ne']
    linarith only [hdiv, hL, hRr]
  -- From h22 and h23, l < 1/3:
  have hl_lt_third : l < (1 : ℝ) / 3 := by
    have hdl : d + l < 1 := by linarith only [h22]
    have hRHS : (d + l) * (d + 2 * l) ^ 2 < (1 + l) ^ 2 := by
      have h1 : d + 2 * l < 1 + l := by linarith only [hdl]
      have h2 : (d + 2 * l) ^ 2 < (1 + l) ^ 2 := by nlinarith only [h1, hd_pos, hl_pos]
      nlinarith only [h2, hdl, hd_pos, hl_pos]
    nlinarith only [h23, hRHS, hq_nn, hl_pos]
  -- (24): q ≥ d - l - (1 - d) / (1 + l)
  have h24 : d - l - (1 - d) / (1 + l) ≤ q := by
    have hden21 : 0 < k - 1 + (2 * k - 1) * l := by nlinarith only [hk, hl_pos]
    have hT_k : k * T < ε + T / (1 + l) := by
      have hlt := h20a.trans_lt (mul_lt_mul_of_pos_right h21 (by linarith only [hl_pos]))
      have hT_eq : T = R * (1 - d) := by dsimp only [d]; rw [hT]; field_simp [hR_pos.ne']
      have h1 : T / R * (k - 1 + (2 * k - 1) * l) < l * (1 + l) := by
        have hk_pos : 0 < k := by linarith only [hk]
        have h2 : k * (1 - d) * (k - 1 + (2 * k - 1) * l) < k * l * (1 + l) := by
          have hmul := mul_lt_mul_of_pos_right hlt hden21
          exact hmul.trans_eq (by rw [mul_assoc, mul_comm (1 + l), ← mul_assoc, div_mul_cancel₀ _ hden21.ne', mul_assoc])
        have hTd : T / R = 1 - d := by rw [hT_eq]; field_simp [hR_pos.ne']
        rw [hTd]; nlinarith only [h2, hk_pos]
      have h2 : T * (k - 1 + k * l) < ε * (1 + l) := by
        have hwk : k - 1 + k * l ≤ k - 1 + (2 * k - 1) * l := by nlinarith only [hk, hl_pos]
        have h3 : T / R * (k - 1 + k * l) < l * (1 + l) := by
          have := mul_le_mul_of_nonneg_left hwk (div_nonneg hT_pos.le hR_pos.le)
          linarith only [this, h1]
        have := mul_lt_mul_of_pos_right h3 hR_pos
        dsimp only [l] at this
        have hL : T / R * (k - 1 + k * l) * R = T * (k - 1 + k * l) := by field_simp [hR_pos.ne']
        have hRr : ε / R * (1 + ε / R) * R = ε * (1 + l) := by dsimp only [l]; field_simp [hR_pos.ne']
        linarith only [this, hL, hRr]
      have h1l_pos : 0 < 1 + l := by linarith only [hl_pos]
      have : k * T * (1 + l) - T < ε * (1 + l) := by linarith only [h2]
      have hdiv := div_lt_div_of_pos_right this h1l_pos
      have hL : (k * T * (1 + l) - T) / (1 + l) = k * T - T / (1 + l) := by field_simp [h1l_pos.ne']
      have hRr : ε * (1 + l) / (1 + l) = ε := by field_simp [h1l_pos.ne']
      linarith only [hdiv, hL, hRr]
    have hkT_lb : 1 - b1 ≤ k * T := by
      have hkR1 : Δ - b1 ≤ k * (R - 1) := by
        rw [hΔ, hb1]
        have := le_max_left (k - u) 0
        linarith only [this]
      have hk1Δ : 1 - Δ ≤ k * (1 - Δ) := by nlinarith only [hk, hΔ_lt1]
      have : k * T = k * (R - 1) + k * (1 - Δ) := by rw [hT]; ring
      linarith only [hkR1, hk1Δ, this]
    have hq_lb : 1 - b1 < ε + T / (1 + l) := hkT_lb.trans_lt hT_k
    have hdiv := div_le_div_of_nonneg_right hq_lb.le hR_pos.le
    have hT_div : T / (1 + l) / R = (1 - d) / (1 + l) := by
      dsimp only [d]; rw [hT]; field_simp [hR_pos.ne']
    have hL : (1 - b1) / R = 1 / R - q := by dsimp only [q]; ring
    have hRr : (ε + T / (1 + l)) / R = l + (1 - d) / (1 + l) := by dsimp only [l]; rw [add_div, hT_div]
    -- Wait: A198 (24) says q ≥ d - l - (1 - d)/(1 + l)!
    -- Because k * T ≥ Δ - b1 (since k * R - u = Δ => k * (R - Δ) ≥ Δ - b1)?
    -- Wait: k * T - (Δ - b1) = k * (R - Δ) - Δ + b1 = (k - 1) * Δ + (k * R - 2 * Δ + b1)
    -- Simpler: T = R - Δ, so k * T ≥ k * (1 - Δ) + k * (R - 1) ≥ (1 - Δ) + (Δ - b1) = 1 - b1!
    -- Dividing by R gives 1/R - q ≤ l + (1-d)/(1+l), i.e., q ≥ 1/R - l - (1-d)/(1+l) > d - l - (1-d)/(1+l) since d = Δ/R < 1/R!
    have hd_lt_invR : d < 1 / R := div_lt_div_of_pos_right hΔ_lt1 hR_pos
    linarith only [hdiv, hL, hRr, hd_lt_invR]
  -- Now prove ε < 1/10 by contradiction!
  by_contra hε_ge; push Not at hε_ge
  have hd_le_10l : d ≤ 10 * l := by
    dsimp only [d, l]; rw [show 10 * (ε / R) = 10 * ε / R by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hΔ_lt1, hε_ge] : Δ ≤ 10 * ε) hR_pos.le
  set D1 := (1 + l + l ^ 2) / (2 + l)
  rcases le_or_gt D1 d with hd_ge | hd_le
  · -- Case d ≥ D1: use (24) and convexity of (d + l)(d + 2l)^2 on [D1, 1 - l]
    have h1l_pos : 0 < 1 + l := by linarith only [hl_pos]
    have h24_mul : 4 * ((2 + l) * d - 1) ≤ 4 * (1 + l) * (l + q) := by
      have h1 : 4 * (1 + l) * (d - (1 - d) / (1 + l)) ≤ 4 * (1 + l) * (l + q) := by
        nlinarith only [h24, h1l_pos]
      have h2 : (1 + l) * (d - (1 - d) / (1 + l)) = (2 + l) * d - 1 := by
        field_simp [h1l_pos.ne']; ring
      linarith only [h1, h2]
    have hcomb : 4 * ((2 + l) * d - 1) ≤ (d + l) * (d + 2 * l) ^ 2 := h24_mul.trans h23
    -- At d = 1 - l: 4 * ((2+l)(1-l) - 1) = 4(1 - l - l^2) > (1 + l)^2 for 0 ≤ l ≤ 1/3
    have h_hi : (1 + l) ^ 2 < 4 * ((2 + l) * (1 - l) - 1) := by nlinarith only [hl_pos, hl_lt_third]
    -- At d = D1: 4 * ((2+l)D1 - 1) = 4 l (1 + l)
    have h_lo_val : 4 * ((2 + l) * D1 - 1) = 4 * l * (1 + l) := by
      dsimp only [D1]; field_simp [(by linarith only [hl_pos] : (2 + l) ≠ 0)]; ring
    -- Prove (D1 + l)(D1 + 2l)^2 < 4 l (1 + l)
    have h_lo : (D1 + l) * (D1 + 2 * l) ^ 2 < 4 * l * (1 + l) := by
      rcases le_or_gt l ((514 : ℝ) / 10000) with hl_sm | hl_bg
      · have hD1_le_10l : D1 ≤ 10 * l := hd_ge.trans hd_le_10l
        have h10 : (10 * l + l) * (10 * l + 2 * l) ^ 2 < 4 * l * (1 + l) := by
          have hid : 4 * l * (1 + l) - (10 * l + l) * (10 * l + 2 * l) ^ 2 =
              l * (4 + 4 * l - 1584 * l ^ 2) := by ring
          rw [← sub_pos, hid]
          exact mul_pos hl_pos (by nlinarith only [hl_pos, hl_sm])
        have hmono : (D1 + l) * (D1 + 2 * l) ^ 2 ≤ (10 * l + l) * (10 * l + 2 * l) ^ 2 := by
          have hD1_pos : 0 < D1 := by dsimp only [D1]; positivity
          exact mul_le_mul (by linarith only [hD1_le_10l])
            (pow_le_pow_left₀ (by linarith only [hD1_pos, hl_pos]) (by linarith only [hD1_le_10l]) 2)
            (sq_nonneg _) (by linarith only [hl_pos])
        exact hmono.trans_lt h10
      · -- 0.0514 < l < 1/3: use affine upper bound d0(l) and k1_poly25!
        set d0 := (514 : ℝ) / 1000 + (38 : ℝ) / 100 * (l - (514 : ℝ) / 10000)
        have hD1_le_d0 : D1 ≤ d0 := by
          dsimp only [D1, d0]
          rw [div_le_iff₀ (by linarith only [hl_pos])]
          nlinarith only [hl_bg, hl_lt_third,
            mul_nonneg (sub_nonneg.mpr hl_bg.le) (sub_nonneg.mpr hl_lt_third.le)]
        have hD1_pos : 0 < D1 := by dsimp only [D1]; positivity
        have hmono : (D1 + l) * (D1 + 2 * l) ^ 2 ≤ (d0 + l) * (d0 + 2 * l) ^ 2 :=
          mul_le_mul (by linarith only [hD1_le_d0])
            (pow_le_pow_left₀ (by linarith only [hD1_pos, hl_pos]) (by linarith only [hD1_le_d0]) 2)
            (sq_nonneg _) (by linarith only [hD1_pos, hD1_le_d0, hl_pos])
        exact hmono.trans_lt (k1_poly25 hl_bg.le hl_lt_third.le)
    have hD1_lt_1l : D1 < 1 - l := by
      dsimp only [D1]; rw [div_lt_iff₀ (by linarith only [hl_pos])]
      nlinarith only [hl_pos, hl_lt_third]
    have h1 : 0 ≤ d - D1 := by linarith only [hd_ge]
    have h2 : 0 ≤ (1 - l) - d := by linarith only [h22]
    have hconv : (d + l) * (d + 2 * l) ^ 2 - 4 * ((2 + l) * d - 1) ≤
        ((1 - l) - d) / ((1 - l) - D1) * ((D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1)) +
        (d - D1) / ((1 - l) - D1) * (((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1)) := by
      have hden_p : 0 < (1 - l) - D1 := by linarith only [hD1_lt_1l]
      rw [← mul_le_mul_iff_left₀ hden_p]
      set w1 := (1 - l) - d; set w2 := d - D1
      have hD1_pos : 0 < D1 := by dsimp only [D1]; positivity
      have hid : w1 * ((D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1)) +
          w2 * (((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1)) -
          ((1 - l) - D1) * ((d + l) * (d + 2 * l) ^ 2 - 4 * ((2 + l) * d - 1)) =
          w1 * w2 * ((1 - l) - D1) * (d + D1 + (1 - l) + 5 * l) := by
        dsimp only [w1, w2]; ring
      have hmul_rhs : ((1 - l) - D1) *
          (w1 / ((1 - l) - D1) * ((D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1)) +
           w2 / ((1 - l) - D1) * (((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1))) =
          w1 * ((D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1)) +
          w2 * (((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1)) := by
        dsimp only [w1, w2]; field_simp [hden_p.ne']
      have hrhs_nn : 0 ≤ w1 * w2 * ((1 - l) - D1) * (d + D1 + (1 - l) + 5 * l) :=
        mul_nonneg (mul_nonneg (mul_nonneg h2 h1) hden_p.le)
          (by linarith only [hd_pos, hD1_pos, hl_pos, hl_lt_third])
      linarith only [hmul_rhs, hid, hrhs_nn]
    have hhi_neg : ((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1) < 0 := by
      have : ((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 = (1 + l) ^ 2 := by ring
      rw [this]; linarith only [h_hi]
    have hlo_neg : (D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1) < 0 := by
      rw [h_lo_val]; linarith only [h_lo]
    have hsum_neg : ((1 - l) - d) / ((1 - l) - D1) * ((D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1)) +
        (d - D1) / ((1 - l) - D1) * (((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1)) < 0 := by
      have hden_p : 0 < (1 - l) - D1 := by linarith only [hD1_lt_1l]
      have hw1_nn : 0 ≤ ((1 - l) - d) / ((1 - l) - D1) := div_nonneg h2 hden_p.le
      have hw2_nn : 0 ≤ (d - D1) / ((1 - l) - D1) := div_nonneg h1 hden_p.le
      have hws : ((1 - l) - d) / ((1 - l) - D1) + (d - D1) / ((1 - l) - D1) = 1 := by
        field_simp [hden_p.ne']; ring
      set v1 := (D1 + l) * (D1 + 2 * l) ^ 2 - 4 * ((2 + l) * D1 - 1)
      set v2 := ((1 - l) + l) * ((1 - l) + 2 * l) ^ 2 - 4 * ((2 + l) * (1 - l) - 1)
      have hmax_neg : max v1 v2 < 0 := max_lt hlo_neg hhi_neg
      have hle : ((1 - l) - d) / ((1 - l) - D1) * v1 + (d - D1) / ((1 - l) - D1) * v2 ≤
          (((1 - l) - d) / ((1 - l) - D1) + (d - D1) / ((1 - l) - D1)) * max v1 v2 := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left v1 v2) hw1_nn)
          (mul_le_mul_of_nonneg_left (le_max_right v1 v2) hw2_nn)
      rw [hws, one_mul] at hle
      exact hle.trans_lt hmax_neg
    linarith only [hcomb, hconv, hsum_neg]
  · -- Case d < D1: use (25): (d + l)(d + 2l)^2 < 4 l (1 + l) ≤ 4(1+l)(l+q)
    have h25 : (d + l) * (d + 2 * l) ^ 2 < 4 * l * (1 + l) := by
      rcases le_or_gt l ((514 : ℝ) / 10000) with hl_sm | hl_bg
      · have h1 : (d + l) * (d + 2 * l) ^ 2 ≤ (10 * l + l) * (10 * l + 2 * l) ^ 2 :=
          mul_le_mul (by linarith only [hd_le_10l])
            (pow_le_pow_left₀ (by linarith only [hd_pos, hl_pos]) (by linarith only [hd_le_10l]) 2)
            (sq_nonneg _) (by linarith only [hl_pos])
        have h2 : (10 * l + l) * (10 * l + 2 * l) ^ 2 < 4 * l * (1 + l) := by
          have hid : 4 * l * (1 + l) - (10 * l + l) * (10 * l + 2 * l) ^ 2 =
              l * (4 + 4 * l - 1584 * l ^ 2) := by ring
          rw [← sub_pos, hid]
          exact mul_pos hl_pos (by nlinarith only [hl_pos, hl_sm])
        exact h1.trans_lt h2
      · set d0 := (514 : ℝ) / 1000 + (38 : ℝ) / 100 * (l - (514 : ℝ) / 10000)
        have hD1_le_d0 : D1 ≤ d0 := by
          dsimp only [D1, d0]
          rw [div_le_iff₀ (by linarith only [hl_pos])]
          nlinarith only [hl_bg, hl_lt_third,
            mul_nonneg (sub_nonneg.mpr hl_bg.le) (sub_nonneg.mpr hl_lt_third.le)]
        have h1 : (d + l) * (d + 2 * l) ^ 2 ≤ (d0 + l) * (d0 + 2 * l) ^ 2 :=
          mul_le_mul (by linarith only [hd_le.le.trans hD1_le_d0])
            (pow_le_pow_left₀ (by linarith only [hd_pos, hl_pos]) (by linarith only [hd_le.le.trans hD1_le_d0]) 2)
            (sq_nonneg _) (by linarith only [hd_pos, hd_le.le.trans hD1_le_d0, hl_pos])
        exact h1.trans_lt (k1_poly25 hl_bg.le hl_lt_third.le)
    nlinarith only [h23, h25, hq_nn, hl_pos]

/-! ## Step 3: Strengthened endpoint elimination `(14)` and bootstrap `(27)–(30)` (`A198` §1d, §2b) -/

/-- Endpoint elimination **`(14)`** (`A198` §1d) on `1 ≤ k`:
    using the affine-weakened lower bound from `(3)` and `(8)`, eliminates `ζ ∈ [1/R, j]`
    to conclude `4 R (R + ε) S p0 (k - C j0) Hk T ≤ M (M + ε)^2 H (u j0 + n)`. -/
lemma k1_eq14 {a h ε R C u k n H Hk M S p0 w x N0 D0 j0 : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hε : 0 < ε) (hR : 1 < R) (hC : 0 < C) (hu : u = C + ε)
    (hk : 1 ≤ k) (hn : n = 1 - k)
    (hH : 0 < H) (hHk : 0 < Hk) (hHk_ge_H : H ≤ Hk)
    (hM : M = k * R - C) (hM_pos : 0 < M)
    (hR_eq : a * ε = h * (R + ε))
    (hS_pos : 0 < S) (hp0_pos : 0 < p0) (hSp_gt1 : 1 + ε / R ≤ S * p0)
    (hD0_lb : p0 * w ≤ D0)
    (hΔ_lt1 : k * R - u < 1)
    (hT_pos : 0 < R - (k * R - u))
    (hw : 0 < w) (hx_lb : w / R ≤ x) (hζ_le_j : x / w ≤ N0 / D0)
    (hD0 : 0 < D0) (hN0_pos : 0 < N0) (hm_pos : 0 < R * (N0 / D0) - 1)
    (hDQ : Hk * (u * x + n * w) ≤ h * M * (u * N0 + n * D0))
    (hscale7 : S * (D0 / w) * (a * ε * (D0 / w) / H) -
        ((R * (x / w) - 1) / (R * (N0 / D0) - 1)) * (S * (D0 / w) - 1 - ε / R) ≤ ε * (D0 / w) / w)
    (hj_le : N0 / D0 ≤ j0) (hj0_le1 : j0 ≤ 1) (huj0_le_k : u * j0 ≤ k) (hkCj0 : 0 < k - C * j0)
    (h16 : ε * (j0 - 1 / R) < (3 : ℝ) / 4)
    (hAX : ε * (D0 / w) / w ≤ (max 0 (k - (u - 2 * ε) * (x / w))) ^ 2 / (4 * (k - C * (N0 / D0)))) :
    4 * R * (R + ε) * S * p0 * (k - C * j0) * Hk * (u + n * R) ≤
      M * (M + ε) ^ 2 * H * (u * j0 + n) := by
  have hu_pos : 0 < u := by linarith only [hu, hC, hε]
  have hR_pos : 0 < R := by linarith only [hR]
  have hT_eq : u + n * R = R - (k * R - u) := by rw [hn]; ring
  set ζ := x / w
  set j := N0 / D0
  set p := D0 / w
  set Sp := S * p
  have hp_lb : p0 ≤ p := by dsimp only [p]; exact (le_div_iff₀ hw).mpr hD0_lb
  have hSp_lb : 1 + ε / R ≤ Sp := hSp_gt1.trans (mul_le_mul_of_nonneg_left hp_lb hS_pos.le)
  have hζ_lb : 1 / R ≤ ζ := by
    dsimp only [ζ]; rw [div_le_div_iff₀ hR_pos hw, one_mul]
    exact (div_le_iff₀ hR_pos).mp hx_lb |> fun hh' => by linarith only [hh']
  have hkCj : 0 < k - C * j := by nlinarith only [hkCj0, hC, hj_le]
  have h1j_pos : 0 < u * j + n := by
    have h1 : 0 < u * (1 / R) + n := by
      have : u * (1 / R) + n = (u + n * R) / R := by field_simp [hR_pos.ne']
      rw [this]; exact div_pos (by linarith only [hT_pos, hT_eq]) hR_pos
    nlinarith only [h1, hζ_lb, hζ_le_j, hu_pos]
  -- Affine lower bound L(z) = Sp * cL * (u * z + n) - ((R * z - 1) / (R * j - 1)) * (Sp - 1 - ε / R)
  set cL := (R + ε) * Hk / (M * H * (u * j + n))
  set A := Sp * cL * u - R / (R * j - 1) * (Sp - 1 - ε / R)
  set B := Sp * cL * n + 1 / (R * j - 1) * (Sp - 1 - ε / R)
  have hL_eval : ∀ z : ℝ, A * z + B =
      Sp * (cL * (u * z + n)) - ((R * z - 1) / (R * j - 1)) * (Sp - 1 - ε / R) := by
    intro z; dsimp only [A, B]; field_simp [hm_pos.ne']; ring
  have h_at_z : A * ζ + B ≤ (max 0 (k - (u - 2 * ε) * ζ)) ^ 2 / (4 * (k - C * j)) := by
    have hA0_lb : cL * (u * ζ + n) ≤ a * ε * p / H := by
      have hDQ_div : Hk * (u * ζ + n) ≤ h * M * p * (u * j + n) := by
        have h1 := div_le_div_of_nonneg_right hDQ hw.le
        have hL : Hk * (u * x + n * w) / w = Hk * (u * ζ + n) := by dsimp only [ζ]; field_simp [hw.ne']
        have hRr : h * M * (u * N0 + n * D0) / w = h * M * p * (u * j + n) := by
          dsimp only [p, j]; field_simp [hw.ne', hD0.ne']
        linarith only [h1, hL, hRr]
      have hL_eq : cL * (u * ζ + n) = (R + ε) * (Hk * (u * ζ + n)) / (M * H * (u * j + n)) := by
        dsimp only [cL]; ring
      rw [hL_eq, div_le_div_iff₀ (mul_pos (mul_pos hM_pos hH) h1j_pos) hH]
      have hmul := mul_le_mul_of_nonneg_left hDQ_div (show 0 ≤ (R + ε) * H by positivity)
      have hsimp : (R + ε) * H * (h * M * p * (u * j + n)) =
          a * ε * p * (M * H * (u * j + n)) := by
        have h1' : (R + ε) * h = a * ε := by linarith only [hR_eq]
        calc (R + ε) * H * (h * M * p * (u * j + n))
            = (R + ε) * h * p * (M * H * (u * j + n)) := by ring
          _ = a * ε * p * (M * H * (u * j + n)) := by rw [h1']
      linarith only [hmul, hsimp]
    have hSp_nn : 0 ≤ Sp := mul_nonneg hS_pos.le (div_nonneg hD0.le hw.le)
    rw [hL_eval]
    have h1 := mul_le_mul_of_nonneg_left hA0_lb hSp_nn
    linarith only [h1, hscale7, hAX]
  have h_at_j : (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j)) < A * j + B := by
    have hL_j : A * j + B = Sp * ((R + ε) * Hk / (M * H) - 1) + 1 + ε / R := by
      rw [hL_eval, div_self hm_pos.ne', one_mul]
      have : cL * (u * j + n) = (R + ε) * Hk / (M * H) := by dsimp only [cL]; field_simp [h1j_pos.ne']
      rw [this]; ring
    have hM_lt : M < R + ε := by
      have hM_eq : M = k * R - u + ε := by rw [hM, hu]; ring
      linarith only [hT_pos, hM_eq]
    have hbr_pos : 0 < (R + ε) * Hk / (M * H) - 1 := by
      rw [sub_pos, one_lt_div (mul_pos hM_pos hH)]
      nlinarith only [hM_lt, hHk_ge_H, hH, hM_pos]
    have hSp_pos : 0 < Sp := mul_pos hS_pos (div_pos hD0 hw)
    have hL_gt : 1 + ε / R < A * j + B := by
      rw [hL_j]; linarith only [mul_pos hSp_pos hbr_pos]
    have hk_uj_lt1 : k - u * j < 1 := by
      have h1 : u / R ≤ u * j := by
        have := mul_le_mul_of_nonneg_left (hζ_lb.trans hζ_le_j) hu_pos.le
        simpa [div_eq_mul_inv] using this
      have h2 : k - u / R < 1 := by
        have : k - u / R = (k * R - u) / R := by field_simp [hR_pos.ne']
        rw [this]; exact (div_lt_one hR_pos).mpr (by linarith only [hΔ_lt1, hR])
      linarith only [h1, h2]
    have hb_nn : 0 ≤ k - u * j := by nlinarith only [huj0_le_k, hu_pos, hj_le]
    have hd1_pos : 0 < ε * j := mul_pos hε (div_pos hN0_pos hD0)
    have hnum_le : (max 0 (k - (u - 2 * ε) * j)) ^ 2 / (4 * (k - C * j)) ≤ (1 : ℝ) / 4 + ε * j := by
      have hb1_eq : k - (u - 2 * ε) * j = (k - u * j) + 2 * (ε * j) := by ring
      have hden_eq : k - C * j = (k - u * j) + ε * j := by rw [hu]; ring
      rw [hb1_eq, max_eq_right (by linarith only [hb_nn, hd1_pos]), hden_eq,
          div_le_iff₀ (by linarith only [hden_eq, hkCj])]
      have hid : ((1 : ℝ) / 4 + ε * j) * (4 * (k - u * j + ε * j)) - (k - u * j + 2 * (ε * j)) ^ 2 =
          (k - u * j) * (1 - (k - u * j)) + ε * j := by ring
      have hnn := mul_nonneg hb_nn (sub_nonneg.mpr hk_uj_lt1.le)
      linarith only [hid, hnn, hd1_pos]
    have h16j : ε * (j - 1 / R) < (3 : ℝ) / 4 := by
      have : ε * (j - 1 / R) ≤ ε * (j0 - 1 / R) := mul_le_mul_of_nonneg_left (by linarith only [hj_le]) hε.le
      linarith only [this, h16]
    have hε_eq : ε * (j - 1 / R) = ε * j - ε / R := by ring
    linarith only [hnum_le, h16j, hε_eq, hL_gt]
  -- Apply convexity of max(0, c0 - c1*z)^2 on [1/R, j]:
  have hlo : A * (1 / R) + B ≤ (max 0 (k - (u - 2 * ε) * (1 / R))) ^ 2 / (4 * (k - C * j)) := by
    have hζ_lt_j : ζ < j := by
      by_contra hc; push Not at hc
      have : ζ = j := le_antisymm hζ_le_j hc
      rw [this] at h_at_z; linarith only [h_at_z, h_at_j]
    have hD_p : 0 < j - 1 / R := by linarith only [hζ_lb, hζ_lt_j]
    set w1 := j - ζ
    set w2 := ζ - 1 / R
    have hw1_p : 0 < w1 := by dsimp only [w1]; linarith only [hζ_lt_j]
    have hw2_nn : 0 ≤ w2 := by dsimp only [w2]; linarith only [hζ_lb]
    set x_lo := max 0 (k - (u - 2 * ε) * (1 / R))
    set x_hi := max 0 (k - (u - 2 * ε) * j)
    set x_z := max 0 (k - (u - 2 * ε) * ζ)
    have hx_conv : (j - 1 / R) * x_z ≤ w1 * x_lo + w2 * x_hi := by
      have hlin : (j - 1 / R) * (k - (u - 2 * ε) * ζ) =
          w1 * (k - (u - 2 * ε) * (1 / R)) + w2 * (k - (u - 2 * ε) * j) := by
        dsimp only [w1, w2]; ring
      have h1 : 0 ≤ w1 * x_lo + w2 * x_hi := by
        nlinarith only [hw1_p, hw2_nn, le_max_left 0 (k - (u - 2 * ε) * (1 / R)),
          le_max_left 0 (k - (u - 2 * ε) * j)]
      have h2 : (j - 1 / R) * (k - (u - 2 * ε) * ζ) ≤ w1 * x_lo + w2 * x_hi := by
        rw [hlin]
        nlinarith only [hw1_p, hw2_nn, le_max_right 0 (k - (u - 2 * ε) * (1 / R)),
          le_max_right 0 (k - (u - 2 * ε) * j)]
      have hmax : (j - 1 / R) * x_z = max ((j - 1 / R) * 0) ((j - 1 / R) * (k - (u - 2 * ε) * ζ)) := by
        dsimp only [x_z]; rw [mul_max_of_nonneg _ _ hD_p.le]
      rw [hmax, mul_zero]; exact max_le h1 h2
    have hsq_conv : (j - 1 / R) * x_z ^ 2 ≤ w1 * x_lo ^ 2 + w2 * x_hi ^ 2 := by
      have h1 : ((j - 1 / R) * x_z) ^ 2 ≤ (w1 * x_lo + w2 * x_hi) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hD_p.le (le_max_left 0 _)) hx_conv 2
      have hid : (j - 1 / R) * (w1 * x_lo ^ 2 + w2 * x_hi ^ 2) - (w1 * x_lo + w2 * x_hi) ^ 2 =
          w1 * w2 * (x_lo - x_hi) ^ 2 := by dsimp only [w1, w2]; ring
      have hnn : 0 ≤ w1 * w2 * (x_lo - x_hi) ^ 2 := by positivity
      have hmul : (j - 1 / R) * ((j - 1 / R) * x_z ^ 2) ≤ (j - 1 / R) * (w1 * x_lo ^ 2 + w2 * x_hi ^ 2) := by
        linarith only [h1, hid, hnn, show ((j - 1 / R) * x_z) ^ 2 = (j - 1 / R) * ((j - 1 / R) * x_z ^ 2) by ring]
      exact le_of_mul_le_mul_left hmul hD_p
    have hdiv_conv : (j - 1 / R) * (x_z ^ 2 / (4 * (k - C * j))) ≤
        w1 * (x_lo ^ 2 / (4 * (k - C * j))) + w2 * (x_hi ^ 2 / (4 * (k - C * j))) := by
      have hd_p : 0 < 4 * (k - C * j) := by linarith only [hkCj]
      have h1 := div_le_div_of_nonneg_right hsq_conv hd_p.le
      calc (j - 1 / R) * (x_z ^ 2 / (4 * (k - C * j)))
          = (j - 1 / R) * x_z ^ 2 / (4 * (k - C * j)) := by ring
        _ ≤ (w1 * x_lo ^ 2 + w2 * x_hi ^ 2) / (4 * (k - C * j)) := h1
        _ = w1 * (x_lo ^ 2 / (4 * (k - C * j))) + w2 * (x_hi ^ 2 / (4 * (k - C * j))) := by ring
    have hL_lin : (j - 1 / R) * (A * ζ + B) = w1 * (A * (1 / R) + B) + w2 * (A * j + B) := by
      dsimp only [w1, w2]; ring
    have hcomb : w1 * (A * (1 / R) + B) + w2 * (A * j + B) ≤
        w1 * (x_lo ^ 2 / (4 * (k - C * j))) + w2 * (x_hi ^ 2 / (4 * (k - C * j))) := by
      rw [← hL_lin]; exact (mul_le_mul_of_nonneg_left h_at_z hD_p.le).trans hdiv_conv
    nlinarith only [hcomb, h_at_j, hw1_p, hw2_nn]
  -- Simplify hlo at ζ = 1/R and weaken p → p0, j → j0:
  have hnum_R : k - (u - 2 * ε) * (1 / R) = (M + ε) / R := by
    rw [hM, hu]; field_simp [hR_pos.ne']; ring
  rw [hnum_R, max_eq_right (div_nonneg (by linarith only [hM_pos, hε]) hR_pos.le)] at hlo
  have hL_R : A * (1 / R) + B = Sp * (R + ε) * Hk * (u + n * R) / (R * M * H * (u * j + n)) := by
    rw [hL_eval]
    have hz0 : (R * (1 / R) - 1) = 0 := by field_simp [hR_pos.ne']; ring
    rw [hz0, zero_div, zero_mul, sub_zero]
    dsimp only [cL]; field_simp [hR_pos.ne', hM_pos.ne', hH.ne', h1j_pos.ne']
  have hR_rhs : ((M + ε) / R) ^ 2 / (4 * (k - C * j)) = (M + ε) ^ 2 / (4 * R ^ 2 * (k - C * j)) := by
    field_simp [hR_pos.ne', hkCj.ne']
  rw [hL_R, hR_rhs] at hlo
  have hcross : 4 * R * (R + ε) * Sp * (k - C * j) * Hk * (u + n * R) ≤
      M * (M + ε) ^ 2 * H * (u * j + n) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos (mul_pos hR_pos hM_pos) hH) h1j_pos)
      (mul_pos (by positivity) hkCj)] at hlo
    have hmul : R * (4 * R * (R + ε) * Sp * (k - C * j) * Hk * (u + n * R)) ≤
        R * (M * (M + ε) ^ 2 * H * (u * j + n)) := by linarith only [hlo]
    exact le_of_mul_le_mul_left hmul hR_pos
  have hT_nn : 0 ≤ u + n * R := by linarith only [hT_pos, hT_eq]
  have h1 : 4 * R * (R + ε) * (S * p0) * (k - C * j0) * Hk * (u + n * R) ≤
      4 * R * (R + ε) * Sp * (k - C * j) * Hk * (u + n * R) := by
    have hSp_le : S * p0 ≤ Sp := mul_le_mul_of_nonneg_left hp_lb hS_pos.le
    have hC_le : k - C * j0 ≤ k - C * j := by nlinarith only [hC, hj_le]
    have hprod := mul_le_mul hSp_le hC_le hkCj0.le (mul_nonneg hS_pos.le (div_nonneg hD0.le hw.le))
    have hc1 : 0 ≤ 4 * R * (R + ε) := by positivity
    have hc2 : 0 ≤ Hk * (u + n * R) := mul_nonneg hHk.le hT_nn
    calc 4 * R * (R + ε) * (S * p0) * (k - C * j0) * Hk * (u + n * R)
        = (4 * R * (R + ε)) * ((S * p0) * (k - C * j0)) * (Hk * (u + n * R)) := by ring
      _ ≤ (4 * R * (R + ε)) * (Sp * (k - C * j)) * (Hk * (u + n * R)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hc1) hc2
      _ = 4 * R * (R + ε) * Sp * (k - C * j) * Hk * (u + n * R) := by ring
  have h2 : M * (M + ε) ^ 2 * H * (u * j + n) ≤ M * (M + ε) ^ 2 * H * (u * j0 + n) := by
    have hcoeff : 0 ≤ M * (M + ε) ^ 2 * H := by positivity
    have hsub : 0 ≤ u * (j0 - j) := mul_nonneg hu_pos.le (sub_nonneg.mpr hj_le)
    linarith only [mul_nonneg hcoeff hsub]
  linarith only [h1, hcross, h2]

/-- Monotonicity step for **`(29)`** (`A198` §2b):
    if `0 < ε0 ≤ ε ≤ 1/10`, then `(29)` implies `ε < ε0` whenever the endpoint check holds at `ε0`. -/
lemma k1_eq29_step {ε ε0 cA cL cR : ℝ}
    (hε0 : 0 < ε0) (hε_hi : ε ≤ (1 : ℝ) / 10)
    (hcA : 0 < cA) (hcL : 0 < cL) (hcR : 0 < cR)
    (h29 : 4 * cA * cL * ε * cR * (cR + ε) ^ 2 ≤ (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2)
    (hchk : (1 + ε0) ^ 2 * (1 + 2 * ε0) ^ 2 < 4 * cA * cL * ε0 * cR * (cR + ε0) ^ 2) :
    ε < ε0 := by
  by_contra hc; push Not at hc
  have hmono : ε0 * (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 ≤ ε * (1 + ε0) ^ 2 * (1 + 2 * ε0) ^ 2 := by
    have hid : ε * (1 + ε0) ^ 2 * (1 + 2 * ε0) ^ 2 - ε0 * (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 =
        (ε - ε0) * (1 - ε * ε0 * (13 + 12 * (ε + ε0) + 4 * (ε ^ 2 + ε * ε0 + ε0 ^ 2))) := by ring
    have hbr_pos : 0 ≤ 1 - ε * ε0 * (13 + 12 * (ε + ε0) + 4 * (ε ^ 2 + ε * ε0 + ε0 ^ 2)) := by
      have h1 : ε * ε0 ≤ (1 : ℝ) / 100 := by nlinarith only [hε_hi, hc, hε0]
      have h2 : ε + ε0 ≤ (2 : ℝ) / 10 := by linarith only [hε_hi, hc]
      have h3 : ε ^ 2 + ε * ε0 + ε0 ^ 2 ≤ (3 : ℝ) / 100 := by nlinarith only [hε_hi, hc, hε0]
      nlinarith only [h1, h2, h3, hε0, hc]
    linarith only [hid, mul_nonneg (sub_nonneg.mpr hc) hbr_pos]
  have hR_mono : (cR + ε0) ^ 2 ≤ (cR + ε) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hcR, hε0]) (by linarith only [hc]) 2
  have h1 : (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 < 4 * cA * cL * ε * cR * (cR + ε) ^ 2 := by
    have hL : ε * (1 + ε0) ^ 2 * (1 + 2 * ε0) ^ 2 <
        ε * (4 * cA * cL * ε0 * cR * (cR + ε0) ^ 2) := by
      have := mul_lt_mul_of_pos_left hchk (show 0 < ε by linarith only [hε0, hc])
      linarith only [this]
    have h1' : ε0 * ((1 + ε) ^ 2 * (1 + 2 * ε) ^ 2) <
        ε0 * (4 * cA * cL * ε * cR * (cR + ε0) ^ 2) := by
      have hmid : ε * (4 * cA * cL * ε0 * cR * (cR + ε0) ^ 2) =
          ε0 * (4 * cA * cL * ε * cR * (cR + ε0) ^ 2) := by ring
      linarith only [hmono, hL, hmid]
    have h2' : (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 < 4 * cA * cL * ε * cR * (cR + ε0) ^ 2 :=
      lt_of_mul_lt_mul_left h1' hε0.le
    have h3' := mul_le_mul_of_nonneg_left hR_mono (show 0 ≤ 4 * cA * cL * ε * cR by
      have : 0 ≤ ε := by linarith only [hε0, hc]
      positivity)
    linarith only [h2', h3']
  linarith only [h1, h29]

/-! ## Step 4: `WallK1N` and `wallK1_of` (`A198` §2c) -/

/-- **`WallK1N`** (`HT505a`, `A198` §2): on the main side, off the two ties, `N.h2 < 1`. -/
def WallK1N {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    N.h2 < 1

private lemma of_mu_from_ck (I : Fin 7 → ℝ) {a l w y ε lam1 lam_WN u_g c_k N_ D_ N_WN D_WN : ℝ}
    (hIub : ∀ i, I i ≤ (1 / u_g) * (c_k * y + ε + lam1 / a))
    (hIlb : ∀ i, (1 / u_g) * (-(ε ^ 2)) ≤ I i)
    (hε_pos : 0 < ε) (hε_ub : ε < (42 : ℝ) / 1000) (ha_lb : (224 : ℝ) / 10 < a)
    (hlam1 : lam1 = 1 + ε) (hlam : lam_WN = lam1 / u_g) (hu_g_pos : 0 < u_g)
    (hN_pos : 0 < N_) (hD_pos : 0 < D_) (hN_WN_eq : N_WN = u_g ^ 2 * N_) (hD_WN_eq : D_WN = u_g * D_)
    (hl : l = y * √(N_ / w)) (hy_ge1 : 1 ≤ y) (hw_pos : 0 < w) (hw_ub' : w ≤ 1 / a)
    (hl_le_y : l ≤ y) (hck1 : 1 ≤ c_k) :
    √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) * (univ.sup' univ_nonempty I - univ.inf' univ_nonempty I) ≤
      (c_k * l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) := by
    have ha_pos : 0 < a := by linarith only [ha_lb]
    have hΔ_le : univ.sup' univ_nonempty I - univ.inf' univ_nonempty I ≤
        (1 / u_g) * (c_k * y + (91 : ℝ) / 1000) := by
      have hsup : univ.sup' univ_nonempty I ≤ (1 / u_g) * (c_k * y + ε + lam1 / a) :=
        Finset.sup'_le _ _ fun i _ => hIub i
      have hinf : (1 / u_g) * (-(ε ^ 2)) ≤ univ.inf' univ_nonempty I :=
        Finset.le_inf' _ _ fun i _ => hIlb i
      have hgap091 : ε + ε ^ 2 + lam1 / a ≤ (91 : ℝ) / 1000 := by
        have hlam_a : lam1 / a ≤ ((1042 : ℝ) / 1000) / ((224 : ℝ) / 10) := by
          rw [div_le_div_iff₀ ha_pos (by norm_num)]
          rw [hlam1]; nlinarith only [hε_ub, ha_lb]
        nlinarith only [hε_ub, hε_pos, hlam_a]
      have hdiff : (1 / u_g) * (c_k * y + ε + lam1 / a) - (1 / u_g) * (-(ε ^ 2)) ≤
          (1 / u_g) * (c_k * y + (91 : ℝ) / 1000) := by
        have : (1 / u_g) * (c_k * y + ε + lam1 / a) - (1 / u_g) * (-(ε ^ 2)) =
            (1 / u_g) * (c_k * y + (ε + ε ^ 2 + lam1 / a)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith only [hgap091]) (by positivity)
      linarith only [hsup, hinf, hdiff]
    have hsqrt_le : √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) * (1 / u_g) ≤
        l / (y * √((224 : ℝ) / 10)) := by
      have h1 : D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN) = u_g ^ 2 * (N_ / (1 + lam1 ^ 2 * N_)) := by
        rw [hD_WN_eq, hN_WN_eq, hlam]
        have h1' : u_g * D_ / (u_g * D_ / (u_g ^ 2 * N_) + (lam1 / u_g) ^ 2 * (u_g * D_)) =
            u_g ^ 2 * (N_ / (1 + lam1 ^ 2 * N_)) := by
          have hdL : 0 < u_g * D_ / (u_g ^ 2 * N_) + (lam1 / u_g) ^ 2 * (u_g * D_) := by positivity
          have hdR : 0 < 1 + lam1 ^ 2 * N_ := by positivity
          have hRHS : u_g ^ 2 * (N_ / (1 + lam1 ^ 2 * N_)) = (u_g ^ 2 * N_) / (1 + lam1 ^ 2 * N_) := by ring
          rw [hRHS, div_eq_div_iff hdL.ne' hdR.ne']
          field_simp [hu_g_pos.ne', hN_pos.ne', hD_pos.ne']
        exact h1'
      rw [h1, Real.sqrt_mul (sq_nonneg u_g), Real.sqrt_sq hu_g_pos.le]
      have hcancel : u_g * √(N_ / (1 + lam1 ^ 2 * N_)) * (1 / u_g) = √(N_ / (1 + lam1 ^ 2 * N_)) := by
        field_simp [hu_g_pos.ne']
      rw [hcancel]
      have h2 : √(N_ / (1 + lam1 ^ 2 * N_)) ≤ √N_ :=
        Real.sqrt_le_sqrt (div_le_self hN_pos.le (by nlinarith only [sq_nonneg lam1, hN_pos]))
      have h3 : √N_ ≤ (l / y) / √((224 : ℝ) / 10) := by
        have hly : l / y = √(N_ / w) := by rw [hl]; field_simp [(show y ≠ 0 by linarith only [hy_ge1])]
        rw [hly, Real.sqrt_div hN_pos.le, div_div, le_div_iff₀ (by positivity)]
        have : √w * √((224 : ℝ) / 10) ≤ 1 := by
          rw [← Real.sqrt_mul hw_pos.le]
          refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          have hwa : w * a ≤ 1 := (le_div_iff₀ ha_pos).mp hw_ub'
          nlinarith only [hwa, ha_lb, hw_pos]
        exact (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg N_)).trans_eq (mul_one _)
      exact h2.trans (h3.trans_eq (by ring))
    have h2 : l / (y * √((224 : ℝ) / 10)) * (c_k * y + (91 : ℝ) / 1000) ≤
        (c_k * l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) := by
      have : l / y ≤ 1 := (div_le_one (by linarith only [hy_ge1])).mpr hl_le_y
      have hL : l / (y * √((224 : ℝ) / 10)) * (c_k * y + (91 : ℝ) / 1000) =
          (c_k * l + (91 : ℝ) / 1000 * (l / y)) / √((224 : ℝ) / 10) := by
        field_simp [(show y ≠ 0 by linarith only [hy_ge1]), (by positivity : √((224 : ℝ) / 10) ≠ 0)]
      rw [hL]; exact div_le_div_of_nonneg_right (by linarith only [this]) (by positivity)
    calc √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) *
            (univ.sup' univ_nonempty I - univ.inf' univ_nonempty I)
        ≤ √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) * ((1 / u_g) * (c_k * y + (91 : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_left hΔ_le (Real.sqrt_nonneg _)
      _ = (√(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) * (1 / u_g)) * (c_k * y + (91 : ℝ) / 1000) := by ring
      _ ≤ (l / (y * √((224 : ℝ) / 10))) * (c_k * y + (91 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by nlinarith only [hck1, hy_ge1])
      _ ≤ (c_k * l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) := h2

/-! ### Scalar blocks of `k1_needle_close`, as closed lemmas -/

/-- `(31)`-`(33)`: the pure-scalar chain `1 ≤ y ≤ R`, `0.957 < l`, `C ≤ k y`, `L - y D ≤ 1.042 w / k`. -/
private lemma k1_mid {a h ε R k u E f s ν w N_ D_ L_ r δ : ℝ} (hu_pos : 0 < u)
    (hε_pos : 0 < ε) (hε_lb : (326 : ℝ) / 10000 < ε) (hε_ub : ε < (42 : ℝ) / 1000)
    (ha_pos : 0 < a) (ha_lb : (224 : ℝ) / 10 < a)
    (hk_lb : 1 ≤ k) (hk_ub : k < (1031 : ℝ) / 1000) (hh1 : h ≤ 1) (hh_pos : 0 < h) (hr : r = h * R)
    (hR_ub : R < (22 : ℝ) / 10) (hs1_pos : 0 < s - 1) (hnu_neg : ν < 0)
    (hN_pos : 0 < N_) (hD_pos : 0 < D_) (hN_le_D : N_ ≤ D_) (hD_le_RN : D_ ≤ R * N_)
    (hRD_le_L : R * D_ ≤ L_) (hL_ub : L_ ≤ R * D_ + ε * (R * N_ - D_))
    (hw_pos : 0 < w) (hw_ub' : w ≤ 1 / a) (hN_le_w : N_ ≤ w) (hDw_lb : (916 : ℝ) / 1000 < D_ / w)
    (hfar_proj : u * N_ ≤ k * D_ + ((s - 1) * ν + E) * (k * w - u * ((s - 1) * ν + E)))
    (hmov_proj : k * D_ - (u - ε) * N_ ≤
      (E - ((s - 1) * ν + E)) * (k * w - (u - ε) * ((s - 1) * ν + E) - f))
    (hOAP : (r - (u - ε)) * D_ + (k - h) * L_ ≤
      (1 - δ - h * (R * ((s - 1) * ν + E) - w) - (k * w - (u - ε) * ((s - 1) * ν + E) - f)) * w)
    (hz_le1 : 1 - δ - h * (R * ((s - 1) * ν + E) - w) ≤ 1) :
    1 ≤ D_ / N_ ∧ D_ / N_ ≤ R ∧ (957 : ℝ) / 1000 < D_ / N_ * √(N_ / w) ∧
      D_ / N_ * √(N_ / w) ≤ D_ / N_ ∧ D_ / N_ * √(N_ / w) ≤ (22 : ℝ) / 10 ∧
      (D_ / N_ * √(N_ / w)) ^ 2 = D_ / N_ * (D_ / w) ∧ u - ε ≤ k * (D_ / N_) ∧
      0 ≤ k * w - (u - ε) * ((s - 1) * ν + E) - f ∧
      L_ - D_ / N_ * D_ ≤ ((1042 : ℝ) / 1000) * w / k := by
  set C := u - ε with hC_def
  set x_ := (s - 1) * ν + E with hx_def
  set y := D_ / N_ with hy_def
  set l := y * √(N_ / w) with hl_def
  have hy_ge1 : 1 ≤ y := (one_le_div hN_pos).mpr hN_le_D
  have hy_le_R : y ≤ R := (div_le_iff₀ hN_pos).mpr hD_le_RN
  have hy_lt : y < (22 : ℝ) / 10 := hy_le_R.trans_lt hR_ub
  have hl_sq : l ^ 2 = y * (D_ / w) := by
    dsimp only [l]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN_pos.le hw_pos.le)]
    calc y ^ 2 * (N_ / w) = y * (y * N_ / w) := by ring
      _ = y * (D_ / w) := by rw [div_mul_cancel₀ _ hN_pos.ne']
  have hl_lb : (957 : ℝ) / 1000 < l := by
    have hl_nn : 0 ≤ l := mul_nonneg (by linarith only [hy_ge1]) (Real.sqrt_nonneg _)
    have hsq : ((957 : ℝ) / 1000) ^ 2 < l ^ 2 := by
      rw [hl_sq]; nlinarith only [hy_ge1, hDw_lb]
    nlinarith only [hsq, hl_nn]
  have hl_le_y : l ≤ y := by
    have : √(N_ / w) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [one_pow]; exact (div_le_one hw_pos).mpr hN_le_w⟩
    dsimp only [l]; nlinarith only [this, hy_ge1]
  have hl_ub : l ≤ (22 : ℝ) / 10 := hl_le_y.trans hy_lt.le
  -- (32): C ≤ k * y
  have hC_le_ky : C ≤ k * y := by
    by_contra hgt; push Not at hgt
    have hcomp : u / y * (u - k * y) ≤ k ^ 2 * w ^ 2 / (4 * D_) := by
      rw [le_div_iff₀ (show 0 < 4 * D_ by positivity)]
      have hfp : (u - k * y) * N_ ≤ x_ * (k * w - u * x_) := by
        have h2 : (u - k * y) * N_ = u * N_ - k * D_ := by
          calc (u - k * y) * N_ = u * N_ - k * (y * N_) := by ring
            _ = u * N_ - k * D_ := by rw [div_mul_cancel₀ _ hN_pos.ne']
        have hfar' : u * N_ ≤ k * D_ + x_ * (k * w - u * x_) := hfar_proj
        linarith only [hfar', h2]
      have hsq : 4 * u * (x_ * (k * w - u * x_)) ≤ k ^ 2 * w ^ 2 := by
        have hid : k ^ 2 * w ^ 2 - 4 * u * (x_ * (k * w - u * x_)) = (k * w - 2 * u * x_) ^ 2 := by ring
        linarith only [hid, sq_nonneg (k * w - 2 * u * x_)]
      have h3 : 4 * u * ((u - k * y) * N_) ≤ k ^ 2 * w ^ 2 := by
        have := mul_le_mul_of_nonneg_left hfp (show 0 ≤ 4 * u by positivity)
        linarith only [this, hsq]
      have h4 : u / y * (u - k * y) * (4 * D_) = 4 * u * ((u - k * y) * N_) := by
        have hD_eq : D_ = y * N_ := (div_mul_cancel₀ _ hN_pos.ne').symm
        have hy_ne : y ≠ 0 := by linarith only [hy_ge1]
        rw [hD_eq]; field_simp [hy_ne]
      linarith only [h3, h4]
    have hRHS_lt : k ^ 2 * w ^ 2 / (4 * D_) < (13 : ℝ) / 1000 := by
      rw [div_lt_iff₀ (by positivity)]
      have hDw : (916 : ℝ) / 1000 * w < D_ := (lt_div_iff₀ hw_pos).mp hDw_lb
      have hwa : w * a ≤ 1 := (le_div_iff₀ ha_pos).mp hw_ub'
      have hk2 : k ^ 2 < ((1031 : ℝ) / 1000) ^ 2 := by nlinarith only [hk_lb, hk_ub]
      have h1 : k ^ 2 * w < ((1031 : ℝ) / 1000) ^ 2 / ((224 : ℝ) / 10) := by
        rw [lt_div_iff₀ (by norm_num)]
        have : w * ((224 : ℝ) / 10) ≤ 1 := by nlinarith only [hwa, ha_lb, hw_pos]
        nlinarith only [hk2, this, hw_pos]
      nlinarith only [hDw, h1, hw_pos]
    have hgap_lt : u - k * y < (13 : ℝ) / 1000 := by
      have hu_gt_y : 1 < u / y := by
        have : k < u / y := (lt_div_iff₀ (by linarith only [hy_ge1])).mpr (by linarith only [hgt, hε_pos])
        linarith only [hk_lb, this]
      have h1 : u - k * y < u / y * (u - k * y) := by
        nlinarith only [hu_gt_y, show 0 < u - k * y by linarith only [hgt, hε_pos]]
      linarith only [h1, hcomp, hRHS_lt]
    linarith only [hgap_lt, hε_lb, hgt, show C = u - ε from rfl]
  have hEx_pos : 0 < E - x_ := by
    have h1 : (s - 1) * ν < 0 := mul_neg_of_pos_of_neg hs1_pos hnu_neg
    have h2 : x_ = (s - 1) * ν + E := rfl
    linarith only [h1, h2]
  have hAY_nn : 0 ≤ k * w - C * x_ - f := by
    have hyN : y * N_ = D_ := div_mul_cancel₀ _ hN_pos.ne'
    have h1 : 0 ≤ k * D_ - C * N_ := by
      have hCN : C * N_ ≤ k * y * N_ := mul_le_mul_of_nonneg_right hC_le_ky hN_pos.le
      have hkyN : k * y * N_ = k * D_ := by rw [mul_assoc, hyN]
      linarith only [hCN, hkyN]
    have hmov' : k * D_ - C * N_ ≤ (E - x_) * (k * w - C * x_ - f) := hmov_proj
    have h2 : 0 ≤ (E - x_) * (k * w - C * x_ - f) := h1.trans hmov'
    exact nonneg_of_mul_nonneg_right h2 hEx_pos
  -- Exchange row gives k * (R - y) * D_ ≤ w, hence L_ - y * D_ ≤ 1.042 * w / k:
  set z_val : ℝ := 1 - δ - h * (R * x_ - w)
  have hkRyD : k * (R - y) * D_ ≤ w := by
    have h1 : (k * R - C) * D_ ≤ (z_val - (k * w - C * x_ - f)) * w := by
      have h2 : (r - C) * D_ + (k - h) * (R * D_) ≤ (r - C) * D_ + (k - h) * L_ := by
        have := mul_le_mul_of_nonneg_left hRD_le_L (show 0 ≤ k - h by
          have : h ≤ 1 := hh1; linarith only [this, hk_lb])
        linarith only [this]
      have h3 : (r - C) * D_ + (k - h) * (R * D_) = (k * R - C) * D_ := by
        rw [hr]
        ring
      linarith only [hOAP, h2, h3]
    have h2 : (z_val - (k * w - C * x_ - f)) * w ≤ w := by nlinarith only [hz_le1, hAY_nn, hw_pos]
    have h3 : (k * R - k * y) * D_ ≤ (k * R - C) * D_ :=
      mul_le_mul_of_nonneg_right (by linarith only [hC_le_ky]) hD_pos.le
    linarith only [h1, h2, h3]
  have hLyD : L_ - y * D_ ≤ ((1042 : ℝ) / 1000) * w / k := by
    have h1 : L_ - y * D_ ≤ (1 + ε / y) * (R - y) * D_ := by
      have h2 : R * D_ + ε * (R * N_ - D_) - y * D_ = (1 + ε / y) * (R - y) * D_ := by
        have hD_eq : D_ = y * N_ := (div_mul_cancel₀ _ hN_pos.ne').symm
        have hy_ne : y ≠ 0 := by linarith only [hy_ge1]
        rw [hD_eq]; field_simp [hy_ne]; ring
      linarith only [hL_ub, h2]
    have h2 : 1 + ε / y ≤ (1042 : ℝ) / 1000 := by
      have : ε / y ≤ ε := div_le_self hε_pos.le hy_ge1
      linarith only [this, hε_ub]
    have hRyD_nn : 0 ≤ (R - y) * D_ := mul_nonneg (sub_nonneg.mpr hy_le_R) hD_pos.le
    have h3 : (1 + ε / y) * ((R - y) * D_) ≤ ((1042 : ℝ) / 1000) * ((R - y) * D_) :=
      mul_le_mul_of_nonneg_right h2 hRyD_nn
    have h4 : (R - y) * D_ ≤ w / k := (le_div_iff₀ (by linarith only [hk_lb])).mpr (by linarith only [hkRyD])
    have h5 : ((1042 : ℝ) / 1000) * ((R - y) * D_) ≤ ((1042 : ℝ) / 1000) * (w / k) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    have hmul_eq : (1 + ε / y) * (R - y) * D_ = (1 + ε / y) * ((R - y) * D_) := by ring
    have hdiv_eq : ((1042 : ℝ) / 1000) * (w / k) = ((1042 : ℝ) / 1000) * w / k := by ring
    linarith only [h1, hmul_eq, h3, h5, hdiv_eq]
  exact ⟨hy_ge1, hy_le_R, hl_lb, hl_le_y, hl_ub, hl_sq, hC_le_ky, hAY_nn, hLyD⟩

/-- The `ρ` bound and the outer projection ratio `q / p`. -/
private lemma k1_rho {X Y Z P : ℝ³} {L_ D_ N_ ε R a : ℝ}
    (hPZX : P = Z - X) (hYY_pos : 0 < ⟪Y, Y⟫) (hD_pos : 0 < D_) (hR_pos : 0 < R) (hR_lb : 1 < R)
    (hR_ub : R < (22 : ℝ) / 10) (hε_pos : 0 < ε) (hε_ub : ε < (42 : ℝ) / 1000)
    (ha_pos : 0 < a) (ha_lb : (224 : ℝ) / 10 < a)
    (hp_eq : ⟪P, P⟫ / ⟪Y, Y⟫ = L_ + (⟪Z, Y⟫ / ⟪Y, Y⟫ - ⟪X, Y⟫ / ⟪Y, Y⟫) ^ 2)
    (hnu_neg : ⟪X, Y⟫ / ⟪Y, Y⟫ < 0)
    (hw_pos : 0 < ⟪Z, Y⟫ / ⟪Y, Y⟫ - ⟪X, Y⟫ / ⟪Y, Y⟫)
    (hw_ub' : ⟪Z, Y⟫ / ⟪Y, Y⟫ - ⟪X, Y⟫ / ⟪Y, Y⟫ ≤ 1 / a)
    (hDw_lb : (916 : ℝ) / 1000 < D_ / (⟪Z, Y⟫ / ⟪Y, Y⟫ - ⟪X, Y⟫ / ⟪Y, Y⟫))
    (hRD_le_L : R * D_ ≤ L_) (hD_le_RN : D_ ≤ R * N_)
    (hN_le_w : N_ ≤ ⟪Z, Y⟫ / ⟪Y, Y⟫ - ⟪X, Y⟫ / ⟪Y, Y⟫)
    (hXP1 : 0 < ⟪X, P⟫ / ⟪Y, Y⟫) (hXP2 : ⟪X, P⟫ / ⟪Y, Y⟫ ≤ ε * D_) :
    0 < ⟪P, P⟫ / ⟪Y, Y⟫ ∧ D_ ≤ L_ ∧
      (975 : ℝ) / 1000 ≤ √(⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
        (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / ⟪Y, Y⟫) ∧
      ⟪Y - X, P⟫ / ⟪Y, Y⟫ = ⟪Z, Y⟫ / ⟪Y, Y⟫ - ⟪X, Y⟫ / ⟪Y, Y⟫ - ⟪X, P⟫ / ⟪Y, Y⟫ ∧
      0 < ⟪Y - X, P⟫ / ⟪Y, Y⟫ / (⟪P, P⟫ / ⟪Y, Y⟫) ∧
      ⟪Y - X, P⟫ / ⟪Y, Y⟫ / (⟪P, P⟫ / ⟪Y, Y⟫) ≤ 1 / ((916 : ℝ) / 1000) := by
  set YY := ⟪Y, Y⟫ with hYY_def
  set ν := ⟪X, Y⟫ / YY with hν_def
  set v := ⟪Z, Y⟫ / YY with hv_def
  set w := v - ν with hw_def
  set p_ := ⟪P, P⟫ / YY with hp_def
  set q_ := ⟪Y - X, P⟫ / YY with hq_def
  set ρ_lo : ℝ := (975 : ℝ) / 1000 with hρ_def
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  have hQ_pos : 0 < p_ := by
    have : 0 ≤ L_ := le_trans (mul_nonneg hR_pos.le hD_pos.le) hRD_le_L
    rw [hp_eq]; positivity
  -- ρ bound: ρ ≥ 1 / √(1 + 1 / (0.916 * a)) > 0.975
  have hL_ge_D : D_ ≤ L_ := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hR_lb.le hD_pos.le).trans hRD_le_L
  have hL_pos : 0 < L_ := hD_pos.trans_le hL_ge_D
  have hρ_bd : ρ_lo ≤ √(⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
      (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) := by
    have hPP_pos : 0 < ⟪P, P⟫ := by
      by_contra hc; push Not at hc
      have : p_ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hYY_pos.le
      linarith only [this, hQ_pos]
    set U_alt := Y - (w / p_) • P
    have hYP : ⟪Y, P⟫ = w * YY := by
      have hP : P = Z - X := hPZX
      rw [hP, inner_sub_right, real_inner_comm Z Y, real_inner_comm X Y]
      dsimp only [w, v, ν]; field_simp [hYY_ne]
    have hU_P : ⟪U_alt, P⟫ = 0 := by
      dsimp only [U_alt, p_]
      rw [inner_sub_left, real_inner_smul_left, hYP]
      field_simp [hYY_ne, hPP_pos.ne']; ring
    have hPU : ⟪P, U_alt⟫ = 0 := by rw [real_inner_comm, hU_P]
    have hU_sq : ⟪U_alt, U_alt⟫ / YY = L_ / p_ := by
      have h_in : ⟪U_alt, U_alt⟫ = YY - 2 * (w / p_) * (w * YY) + (w / p_) ^ 2 * ⟪P, P⟫ := by
        have h1 : ⟪Y - (w / p_) • P, Y - (w / p_) • P⟫ =
            ⟪Y, Y⟫ - 2 * (w / p_) * ⟪Y, P⟫ + (w / p_) ^ 2 * ⟪P, P⟫ := by
          rw [inner_sub_left, real_inner_smul_left,
              inner_sub_right (x := Y), real_inner_smul_right (x := Y),
              inner_sub_right (x := P), real_inner_smul_right (x := P),
              real_inner_comm P Y]; ring
        dsimp only [U_alt]; rw [h1, hYP]
      rw [h_in, show L_ = p_ - w ^ 2 by linarith only [hp_eq]]
      dsimp only [p_]; field_simp [hYY_ne, hPP_pos.ne']; ring
    have hU_dot : ⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P, U_alt⟫ / YY =
        (1 - ν) - (w / p_) * q_ := by
      rw [inner_sub_left, real_inner_smul_left, hPU, mul_zero, sub_zero]
      dsimp only [U_alt]
      rw [inner_sub_right, real_inner_smul_right, inner_sub_left]
      dsimp only [ν, q_, p_]; field_simp [hYY_ne, hPP_pos.ne']; ring
    -- Easier direct vector: V_alt = Y - (w/p_) P gives ⟪(Y-X) - (q/p)P, U_alt⟫ = (1 - ν) - (w/p_) * (⟪Y-X, P⟫/YY)
    have hcs : ((1 - ν) - (w / p_) * q_) ^ 2 ≤
        (⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
          (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) * (L_ / p_) := by
      have h := real_inner_mul_inner_self_le ((Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P) U_alt
      have hd := div_le_div_of_nonneg_right h (sq_nonneg YY)
      have hL_eq : (⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P, U_alt⟫ / YY) ^ 2 =
          ((1 - ν) - (w / p_) * q_) ^ 2 := by
        rw [hU_dot]
      have hR_eq : (⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
            (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) * (⟪U_alt, U_alt⟫ / YY) =
          ⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
            (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ * ⟪U_alt, U_alt⟫ / YY ^ 2 := by ring
      rw [← hU_sq, hR_eq, ← hL_eq]
      have : (⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P, U_alt⟫ / YY) ^ 2 =
          ⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P, U_alt⟫ *
            ⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P, U_alt⟫ / YY ^ 2 := by ring
      rw [this]; exact hd
    -- Now (1 - ν) - (w/p_) * q_ = (1 - ν) * (L_ / p_) + (w / p_) * (⟪X, P⟫ / YY) ≥ (1 - ν) * (L_ / p_)!
    have hnum_lb : (1 - ν) * (L_ / p_) + (w / p_) * (⟪X, P⟫ / YY) ≤ (1 - ν) - (w / p_) * q_ := by
      have hq_eq : q_ = w - ⟪X, P⟫ / YY := by
        dsimp only [q_]; rw [inner_sub_left, hYP]; field_simp [hYY_ne]
      have hL_eq : L_ = p_ - w ^ 2 := by linarith only [hp_eq]
      have hdiff : ((1 - ν) - (w / p_) * q_) - ((1 - ν) * (L_ / p_) + (w / p_) * (⟪X, P⟫ / YY)) =
          (-ν) * (w ^ 2 / p_) := by
        rw [hq_eq, hL_eq]; field_simp [hQ_pos.ne']; ring
      have hnn : 0 ≤ (-ν) * (w ^ 2 / p_) :=
        mul_nonneg (by linarith only [hnu_neg]) (div_nonneg (sq_nonneg w) hQ_pos.le)
      linarith only [hdiff, hnn]
    have h1ν_nn : 0 ≤ 1 - ν := by linarith only [hnu_neg]
    have hLp_pos : 0 < L_ / p_ := div_pos hL_pos hQ_pos
    have hterm_nn : 0 ≤ (w / p_) * (⟪X, P⟫ / YY) :=
      mul_nonneg (div_nonneg hw_pos.le hQ_pos.le) hXP1.le
    have hsq_lb : ((1 - ν) * (L_ / p_)) ^ 2 ≤ ((1 - ν) - (w / p_) * q_) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1ν_nn hLp_pos.le) (by linarith only [hnum_lb, hterm_nn]) 2
    have hρ2_lb : (1 - ν) ^ 2 * (L_ / p_) ≤
        ⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
          (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY := by
      have h1 := hsq_lb.trans hcs
      have h2 : (L_ / p_) * ((1 - ν) ^ 2 * (L_ / p_)) ≤
          (L_ / p_) * (⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
            (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) := by
        linarith only [h1, show ((1 - ν) * (L_ / p_)) ^ 2 = (L_ / p_) * ((1 - ν) ^ 2 * (L_ / p_)) by ring]
      exact le_of_mul_le_mul_left h2 hLp_pos
    -- Finally (1 - ν)^2 * (L_ / p_) ≥ 1 * (L_ / p_) ≥ 1 / (1 + w^2 / L_) ≥ 1 / (1 + 1 / (0.916 * a)) > 0.975^2!
    have h1ν_ge1 : 1 ≤ (1 - ν) ^ 2 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 from zero_le_one)
          (show (1 : ℝ) ≤ 1 - ν by linarith only [hnu_neg]) 2
    have hwp_le : w ^ 2 / L_ ≤ 1 / ((916 : ℝ) / 1000 * a) := by
      have hDw : (916 : ℝ) / 1000 * w < D_ := (lt_div_iff₀ hw_pos).mp hDw_lb
      have hden : 0 < (916 : ℝ) / 1000 * w := mul_pos (by norm_num) hw_pos
      calc w ^ 2 / L_ ≤ w ^ 2 / ((916 : ℝ) / 1000 * w) :=
            div_le_div_of_nonneg_left (sq_nonneg w) hden (hDw.le.trans hL_ge_D)
        _ = w / ((916 : ℝ) / 1000) := by field_simp [hw_pos.ne']
        _ ≤ (1 / a) / ((916 : ℝ) / 1000) := div_le_div_of_nonneg_right hw_ub' (by norm_num)
        _ = 1 / ((916 : ℝ) / 1000 * a) := by rw [div_div, mul_comm a]
    have hLp_ge : ρ_lo ^ 2 ≤ L_ / p_ := by
      rw [hp_eq]
      have h1 : 1 / (1 + w ^ 2 / L_) = L_ / (L_ + w ^ 2) := by field_simp [hL_pos.ne']
      rw [← h1]
      have h2 : ρ_lo ^ 2 ≤ 1 / (1 + 1 / ((916 : ℝ) / 1000 * a)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 1 / ((916 : ℝ) / 1000 * a) ≤ 1 / ((916 : ℝ) / 1000 * ((224 : ℝ) / 10)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ha_lb])
        dsimp only [ρ_lo]; nlinarith only [this]
      exact h2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hwp_le]))
    have hfin : ρ_lo ^ 2 ≤
        ⟪(Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P,
          (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P⟫ / YY := by
      exact hLp_ge.trans ((le_mul_of_one_le_left hLp_pos.le h1ν_ge1).trans hρ2_lb)
    exact Real.le_sqrt_of_sq_le hfin
  have hq_eq_wXP : q_ = w - ⟪X, P⟫ / YY := by
    have hP : P = Z - X := hPZX
    have hYP : ⟪Y, P⟫ = w * YY := by
      rw [hP, inner_sub_right, real_inner_comm Z Y, real_inner_comm X Y]
      dsimp only [w, v, ν]; field_simp [hYY_ne]
    dsimp only [q_]; rw [inner_sub_left, hYP]; field_simp [hYY_ne]
  -- Outer projection ratio q_ / p_: 0 < q_ / p_ ≤ 1 / (0.916 * R)
  have hqp_pos : 0 < q_ / p_ := by
    have hq_pos : 0 < q_ := by
      have hXP_le : ⟪X, P⟫ / YY ≤ ε * D_ := hXP2
      have h2 : ⟪X, P⟫ / YY ≤ ε * R * w := by
        have h3 : D_ ≤ R * w := hD_le_RN.trans (mul_le_mul_of_nonneg_left hN_le_w hR_pos.le)
        have h4 : ε * D_ ≤ ε * (R * w) := mul_le_mul_of_nonneg_left h3 hε_pos.le
        linarith only [hXP_le, h4]
      have h5 : ε * R < 1 := by
        have := mul_lt_mul hε_ub hR_ub.le hR_pos (by norm_num)
        linarith only [this]
      have h6 : ε * R * w < w := by nlinarith only [h5, hw_pos]
      linarith only [hq_eq_wXP, h2, h6]
    exact div_pos hq_pos hQ_pos
  have hqp_ub : q_ / p_ ≤ 1 / ((916 : ℝ) / 1000) := by
    have hq_lt_w : q_ < w := by linarith only [hq_eq_wXP, hXP1]
    have hp_ge : (916 : ℝ) / 1000 * w < p_ := by
      rw [hp_eq]
      have hDw : (916 : ℝ) / 1000 * w < D_ := (lt_div_iff₀ hw_pos).mp hDw_lb
      linarith only [hL_ge_D, hDw, sq_nonneg w]
    rw [div_le_div_iff₀ hQ_pos (by norm_num)]; linarith only [hq_lt_w, hp_ge]
  exact ⟨hQ_pos, hL_ge_D, hρ_bd, hq_eq_wXP, hqp_pos, hqp_ub⟩

/-- The seven scaled `I0` values of the needle. -/
private def k1I0 (lam1 h y R z k C w x_ f ε v ν s t : ℝ) (i : Fin 7) : ℝ :=
  match i with
  | 0 => h * (y - R) + lam1 * z
  | 1 => 0
  | 2 => k * y - C + lam1 * (k * w - C * x_ - f)
  | 3 => y + ε + lam1 * v
  | 4 => ε + lam1 * ν
  | 5 => lam1
  | 6 => lam1 * (1 + (s * ν + t))

/-- `u_g · Ival i = I0 i`: scaling between `WallQuadRow` and `WallNeedle`. -/
private lemma k1_Ival_scale {a b h c e k s t ν w v x_ N_ D_ N_WN D_WN : ℝ}
    (hh_ne : h ≠ 0) (hck : k < c) (hs1_pos : 0 < s - 1)
    (hu_pos : 0 < WallQuadRow.u_of c k s) (hg_pos : 0 < WallQuadRow.g_of c k)
    (hx_def : x_ = (s - 1) * ν + WallQuadRow.E_of c e k s) (hw_def : w = v - ν)
    (hN_pos : 0 < N_)
    (hN_WN_eq : N_WN = WallQuadRow.u_of c k s ^ 2 * N_) (hD_WN_eq : D_WN = WallQuadRow.u_of c k s * D_)
    (i : Fin 7) :
    WallNeedle.Ival a b h c e k s t ((1 + WallQuadRow.eps_of s) / WallQuadRow.u_of c k s)
        (WallQuadRow.g_of c k * ν + e) w (D_WN / N_WN) i =
      (1 / WallQuadRow.u_of c k s) *
        k1I0 (1 + WallQuadRow.eps_of s) h (D_ / N_) (WallQuadRow.R_of a h s)
          (1 - WallQuadRow.del_of a b h c e k - h * (WallQuadRow.R_of a h s * x_ - w)) k
          (WallQuadRow.u_of c k s - WallQuadRow.eps_of s) w x_ (WallQuadRow.f_of c e k)
          (WallQuadRow.eps_of s) v ν s t i := by
  subst hx_def hw_def
  set g := WallQuadRow.g_of c k with hg_def
  set ε := WallQuadRow.eps_of s with hε_def
  set u := WallQuadRow.u_of c k s with hu_def
  set C := u - ε with hC_def
  set R := WallQuadRow.R_of a h s with hR_def
  set r := WallQuadRow.r_of a h s with hr_def
  set E := WallQuadRow.E_of c e k s with hE_def
  set f := WallQuadRow.f_of c e k with hf_def
  set δ := WallQuadRow.del_of a b h c e k with hδ_def
  set lam1 := 1 + ε with hlam_def
  set y := D_ / N_ with hy_def
  set x_ := (s - 1) * ν + E with hx_def
  set w := v - ν with hw_def
  set z_val : ℝ := 1 - δ - h * (R * x_ - w) with hz_def
  set u_g := WallQuadRow.u_of c k s with hug_def
  set lam_WN := lam1 / u_g with hlamWN_def
  have hu_g_pos : 0 < u_g := hu_pos
  have hyWN : D_WN / N_WN = y / u_g := by
    rw [hD_WN_eq, hN_WN_eq]; dsimp only [y]; field_simp [hu_g_pos.ne', hN_pos.ne']; try exact mul_comm _ _
  have hx_eq : g * ν + e = u_g * x_ := by
    dsimp only [g, u_g, x_, E, WallQuadRow.u_of, WallQuadRow.E_of, WallQuadRow.g_of, WallQuadRow.eps_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [hs1_pos.ne', h1ck]
  have hfWN : WallNeedle.f_of c k = ε / u_g := by
    dsimp only [WallNeedle.f_of, WallNeedle.g_of, u_g, ε, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck, hs1_pos.ne']
  have hlWN : WallNeedle.l_of c k = C / u_g := by
    dsimp only [WallNeedle.l_of, WallNeedle.f_of, WallNeedle.g_of, C, u, u_g, ε, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck, hs1_pos.ne']
  have hmWN : WallNeedle.m_of a h c k = r / u_g := by
    dsimp only [WallNeedle.m_of, WallNeedle.g_of, r, u_g, ε, WallQuadRow.r_of, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck, hs1_pos.ne']
  have hSWN : WallNeedle.S_of c k s = lam1 / u_g := by
    dsimp only [WallNeedle.S_of, WallNeedle.g_of, lam1, u_g, ε, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck, hs1_pos.ne']; ring
  have hδWN : WallNeedle.δ_of a b h c e k = δ := by
    dsimp only [WallNeedle.δ_of, WallNeedle.m_of, WallNeedle.g_of, δ, WallQuadRow.del_of, WallQuadRow.g_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck]
  have hS_lam : WallNeedle.S_of c k s * (g * ν + e) + t - WallNeedle.S_of c k s * e = s * ν + t := by
    dsimp only [WallNeedle.S_of, WallNeedle.g_of, g, WallQuadRow.g_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck]; ring
  have hfx_ef : WallNeedle.f_of c k * (g * ν + e) - e * WallNeedle.f_of c k = ν := by
    dsimp only [WallNeedle.f_of, WallNeedle.g_of, g, WallQuadRow.g_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck]; ring
  have hefWN : e * (ε / u_g) = f := by
    rw [← hfWN]; dsimp only [WallNeedle.f_of, WallNeedle.g_of, f, WallQuadRow.f_of, WallQuadRow.g_of]; ring
  have hv_eq : w + ν = v := by dsimp only [w]; ring
  have h0_eq : 1 - δ + h * w - (r / u_g) * (u_g * x_) = z_val := by
    dsimp only [z_val, r, R, WallQuadRow.r_of, WallQuadRow.R_of]
    field_simp [hu_g_pos.ne', hh_ne]; ring
  have hC_eq : C / u_g * (u_g * x_) = C * x_ := by field_simp [hu_g_pos.ne']
  have hR_eq : r / u_g = h * R / u_g := by
    dsimp only [r, R, WallQuadRow.r_of, WallQuadRow.R_of]; field_simp [hh_ne]
  have hlam_mul : u_g * lam_WN = lam1 := mul_div_cancel₀ lam1 hu_g_pos.ne'
  fin_cases i <;>
    simp only [k1I0, WallNeedle.Ival, hyWN, hfWN, hlWN, hmWN, hSWN, hδWN]
  · rw [hx_eq, h0_eq, hR_eq]; field_simp [hu_g_pos.ne']; rw [hlam_mul]; ring
  · ring
  · rw [hx_eq, hC_eq, hefWN]; field_simp [hu_g_pos.ne']; rw [hlam_mul]; ring
  · rw [hefWN]
    have hν_eq : ε / u_g * (g * ν + e) - f = ν := by
      rw [← hefWN, ← hfWN]; exact hfx_ef
    rw [show w + ε / u_g * (g * ν + e) - f = v by linarith only [hν_eq, hv_eq]]
    field_simp [hu_g_pos.ne']; rw [hlam_mul]; ring
  · have h1 : ε / u_g * (g * ν + e - e) = ν := by
      dsimp only [u_g, g, ε, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of]
      have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
      field_simp [h1ck, hs1_pos.ne']; ring
    rw [mul_assoc, h1]; dsimp only [lam_WN]; ring
  · dsimp only [lam_WN]; ring
  · rw [show lam1 / u_g * (g * ν + e) + t - lam1 / u_g * e = s * ν + t by rw [← hSWN]; exact hS_lam]
    field_simp [hu_g_pos.ne']; rw [hlam_mul]; ring

/-- Lower bound `I0 i ≥ -ε²`. -/
private lemma k1_I0_lb {a h c e k s t ν v w x_ y z k' : ℝ}
    (hh_pos : 0 < h) (hs1_pos : 0 < s - 1) (hs1 : 1 < s) (ht1 : t < 1)
    (hx_def : x_ = (s - 1) * ν + WallQuadRow.E_of c e k s)
    (hw_def : w = v - ν) (hw_pos : 0 < w) (hR_lb : 1 < WallQuadRow.R_of a h s)
    (hR_ub : WallQuadRow.R_of a h s < (22 : ℝ) / 10) (hJ_pos : 0 < t - WallQuadRow.E_of c e k s)
    (hax1 : x_ + (t - WallQuadRow.E_of c e k s) ≤ w ∧ w ≤ WallQuadRow.R_of a h s * x_)
    (hy_ge1 : 1 ≤ y) (ha_pos : 0 < a) (ha_ub : a < 28)
    (hε_pos : 0 < WallQuadRow.eps_of s) (hε_ub : WallQuadRow.eps_of s < (42 : ℝ) / 1000)
    (hz_lb1 : (969 : ℝ) / 1000 < z) (hC_le_ky : k' ≤ k * y)
    (hAY_nn : 0 ≤ k * w - k' * x_ - WallQuadRow.f_of c e k) (hnu_neg : ν < 0) (i : Fin 7) :
    -(WallQuadRow.eps_of s ^ 2) ≤
      k1I0 (1 + WallQuadRow.eps_of s) h y (WallQuadRow.R_of a h s) z k k' w x_
        (WallQuadRow.f_of c e k) (WallQuadRow.eps_of s) v ν s t i := by
  subst hx_def hw_def
  set ε := WallQuadRow.eps_of s with hε_def
  set R := WallQuadRow.R_of a h s with hR_def
  set r := WallQuadRow.r_of a h s with hr_def
  set E := WallQuadRow.E_of c e k s with hE_def
  set f := WallQuadRow.f_of c e k with hf_def
  set lam1 := 1 + ε with hlam_def
  set C := k' with hC_def
  set x_ := (s - 1) * ν + E with hx_def
  set w := v - ν with hw_def
  set z_val := z with hz_def
  have hR_pos : 0 < R := by linarith only [hR_lb]
  have hz_lb : (969 : ℝ) / 1000 < z_val := hz_lb1
  have hν_lb : -ε ≤ ν := by
    have hx_nn : 0 ≤ x_ := by nlinarith only [hw_pos, hR_pos, hax1.2]
    have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht1]
    have : -E ≤ (s - 1) * ν := by dsimp only [x_] at hx_nn; linarith only [hx_nn]
    have hle : -ε * E ≤ ν := by
      dsimp only [ε, WallQuadRow.eps_of]
      have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 / (s - 1) by positivity)
      have hsimp : 1 / (s - 1) * ((s - 1) * ν) = ν := by field_simp [hs1_pos.ne']
      linarith only [hmul, hsimp]
    nlinarith only [hle, hE_lt1, hε_pos]
  fin_cases i <;> dsimp only [k1I0]
  · have h1 : h * (R - y) ≤ a * ε * (1 - 1 / R) := by
      have hRy : R - y ≤ R - 1 := by linarith only [hy_ge1]
      have h2 : h * R = a * ε - h * ε := by
        dsimp only [R, r, ε, WallQuadRow.R_of, WallQuadRow.r_of, WallQuadRow.eps_of]
        field_simp [hh_pos.ne', hs1_pos.ne']
      have h3 : h * (R - 1) ≤ a * ε * (1 - 1 / R) := by
        have h1 : h * R = a * ε - h * ε := h2
        have h2' : a * ε * (1 - 1 / R) - h * (R - 1) = h * ε * (1 - 1 / R) := by
          have haε : a * ε = h * R + h * ε := by linarith only [h1]
          have hR1 : R * (1 - 1 / R) = R - 1 := by
            rw [mul_sub, mul_one, mul_one_div_cancel hR_pos.ne']
          rw [haε, add_mul, mul_assoc, hR1]; ring
        have h3' : 0 ≤ h * ε * (1 - 1 / R) := by
          have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb
          exact mul_nonneg (mul_nonneg hh_pos.le hε_pos.le) (by linarith only [this])
        linarith only [h2', h3']
      exact (mul_le_mul_of_nonneg_left hRy hh_pos.le).trans h3
    have h2 : a * ε * (1 - 1 / R) < (642 : ℝ) / 1000 := by
      have haε_ub : a * ε < 28 * ((42 : ℝ) / 1000) := by nlinarith only [ha_ub, hε_ub, ha_pos]
      have h1R_ub : 1 - 1 / R < 1 - 1 / ((22 : ℝ) / 10) := by
        have : 1 / ((22 : ℝ) / 10) < 1 / R := div_lt_div_of_pos_left one_pos hR_pos hR_ub
        linarith only [this]
      have h1R_pos : 0 < 1 - 1 / R := by
        have : 1 / R < 1 := (div_lt_one hR_pos).mpr hR_lb
        linarith only [this]
      have hmul := mul_lt_mul haε_ub h1R_ub.le h1R_pos (by norm_num)
      linarith only [hmul]
    have h3 : (969 : ℝ) / 1000 < lam1 * z_val := by
      have h1lt : 1 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
      have hz_pos : 0 < z_val := by linarith only [hz_lb]
      have hmul := mul_lt_mul_of_pos_right h1lt hz_pos
      linarith only [hmul, hz_lb]
    linarith only [h1, h2, h3, sq_nonneg ε]
  · linarith only [sq_nonneg ε]
  · have : 0 ≤ k * y - C + lam1 * (k * w - C * x_ - f) := by
      have h1 : 0 ≤ k * y - C := by linarith only [hC_le_ky]
      have h2 : 0 ≤ lam1 * (k * w - C * x_ - f) := mul_nonneg (by dsimp only [lam1]; linarith only [hε_pos]) hAY_nn
      linarith only [h1, h2]
    linarith only [this, sq_nonneg ε]
  · have hv_lb : -ε ≤ v := by
      have hw_eq : w = v - ν := rfl
      linarith only [hw_pos, hν_lb, hw_eq]
    have hlam_v : -(lam1 * ε) ≤ lam1 * v := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hv_lb (by linarith only [hε_pos, show lam1 = 1 + ε from rfl])
    have h1 : lam1 * ε = ε + ε ^ 2 := by dsimp only [lam1]; ring
    linarith only [hy_ge1, hlam_v, h1]
  · dsimp only [lam1]; nlinarith only [hν_lb, hε_pos]
  · linarith only [hε_pos, sq_nonneg ε]
  · have hQY_lb : -ε ≤ s * ν + t := by
      have h1 : s * ν + t = (t - E) + x_ + ν := by dsimp only [x_]; ring
      have hx_nn : 0 ≤ x_ := by nlinarith only [hw_pos, hR_pos, hax1.2]
      linarith only [h1, hJ_pos, hx_nn, hν_lb]
    have : 0 ≤ lam1 * (1 + (s * ν + t)) :=
      mul_nonneg (by dsimp only [lam1]; linarith only [hε_pos]) (by linarith only [hQY_lb, hε_ub])
    linarith only [this, sq_nonneg ε]

/-- Upper bound `I0 i ≤ c_k y + ε + λ₁ / a`. -/
private lemma k1_I0_ub {a h c e k s t ν v w x_ y z c_k : ℝ}
    (hh_pos : 0 < h) (hs1_pos : 0 < s - 1) (hck : k < c)
    (hx_def : x_ = (s - 1) * ν + WallQuadRow.E_of c e k s)
    (hw_def : w = v - ν) (hw_pos : 0 < w) (hR_lb : 1 < WallQuadRow.R_of a h s)
    (hax1 : x_ + (t - WallQuadRow.E_of c e k s) ≤ w ∧ w ≤ WallQuadRow.R_of a h s * x_)
    (hf_eq : WallQuadRow.f_of c e k = WallQuadRow.eps_of s * WallQuadRow.E_of c e k s)
    (hk_lb : 1 ≤ k) (hΔ_lt1 : k * WallQuadRow.R_of a h s - WallQuadRow.u_of c k s < 1)
    (hy_ge1 : 1 ≤ y) (hy_le_R : y ≤ WallQuadRow.R_of a h s) (ha_pos : 0 < a)
    (hε_pos : 0 < WallQuadRow.eps_of s) (hz_le1 : z ≤ 1) (hv_le : v ≤ 1 / a) (hnu_neg : ν < 0)
    (hck1 : 1 ≤ c_k) (hkyC : k * y - (WallQuadRow.u_of c k s - WallQuadRow.eps_of s) ≤ c_k * y)
    (i : Fin 7) :
    k1I0 (1 + WallQuadRow.eps_of s) h y (WallQuadRow.R_of a h s) z k
        (WallQuadRow.u_of c k s - WallQuadRow.eps_of s) w x_
        (WallQuadRow.f_of c e k) (WallQuadRow.eps_of s) v ν s t i ≤
      c_k * y + WallQuadRow.eps_of s + (1 + WallQuadRow.eps_of s) / a := by
  subst hx_def hw_def
  set ε := WallQuadRow.eps_of s with hε_def
  set u := WallQuadRow.u_of c k s with hu_def
  set C := u - ε with hC_def
  set R := WallQuadRow.R_of a h s with hR_def
  set E := WallQuadRow.E_of c e k s with hE_def
  set f := WallQuadRow.f_of c e k with hf_def
  set lam1 := 1 + ε with hlam_def
  set x_ := (s - 1) * ν + E with hx_def
  set w := v - ν with hw_def
  set z_val := z with hz_def
  have hR_pos : 0 < R := by linarith only [hR_lb]
  have hlam_pos : 0 < lam1 := by dsimp only [lam1]; linarith only [hε_pos]
  have hlam_a_nn : 0 ≤ lam1 / a := div_nonneg hlam_pos.le ha_pos.le
  have hlam_le_cy : lam1 ≤ c_k * y + ε := by dsimp only [lam1]; nlinarith only [hck1, hy_ge1]
  fin_cases i <;> dsimp only [k1I0]
  · have : h * (y - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by linarith only [hy_le_R])
    nlinarith only [this, hz_le1, hlam_pos, hlam_le_cy, hlam_a_nn]
  · nlinarith only [hlam_le_cy, hlam_pos, hlam_a_nn]
  · have hAY_le_v : k * w - C * x_ - f ≤ v := by
      have hv_eq : v = w + ν := by dsimp only [w]; ring
      have h1 : (k - 1) * w - u * x_ ≤ 0 := by
        have hkr_u : (k - 1) * R < u := by linarith only [hΔ_lt1, hR_lb]
        have hx_nn : 0 ≤ x_ := by nlinarith only [hw_pos, hR_pos, hax1.2]
        have h1' : (k - 1) * w ≤ (k - 1) * (R * x_) := mul_le_mul_of_nonneg_left hax1.2 (by linarith only [hk_lb])
        nlinarith only [h1', hkr_u, hx_nn]
      have h2 : k * w - C * x_ - f - v = (k - 1) * w - u * x_ := by
        rw [hv_eq, show C = u - ε from rfl, hf_eq]
        dsimp only [x_, ε, E, WallQuadRow.eps_of, WallQuadRow.E_of, WallQuadRow.u_of, WallQuadRow.g_of]
        have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
        field_simp [hs1_pos.ne', h1ck]; ring
      linarith only [h1, h2]
    have hlam_v : lam1 * (k * w - C * x_ - f) ≤ lam1 * (1 / a) :=
      mul_le_mul_of_nonneg_left (hAY_le_v.trans hv_le) hlam_pos.le
    rw [mul_one_div] at hlam_v
    linarith only [hkyC, hlam_v, hε_pos]
  · have hlam_v : lam1 * v ≤ lam1 * (1 / a) := mul_le_mul_of_nonneg_left hv_le hlam_pos.le
    rw [mul_one_div] at hlam_v
    have hcy : y ≤ c_k * y := by nlinarith only [hck1, hy_ge1]
    linarith only [hcy, hlam_v]
  · have : lam1 * ν < 0 := mul_neg_of_pos_of_neg hlam_pos hnu_neg
    nlinarith only [this, hck1, hy_ge1, hlam_a_nn]
  · linarith only [hlam_le_cy, hlam_a_nn]
  · have hQY_ub : s * ν + t ≤ 1 / a := by
      have h1 : s * ν + t = (t - E) + x_ + ν := by dsimp only [x_]; ring
      have h2 : (t - E) + x_ + ν ≤ v := by
        have hw_eq : w = v - ν := rfl
        linarith only [hax1.1, hw_eq]
      linarith only [h1, h2, hv_le]
    have : lam1 * (1 + (s * ν + t)) ≤ lam1 + lam1 / a := by
      nlinarith only [hQY_ub, hlam_pos, show lam1 * (1 / a) = lam1 / a by ring]
    linarith only [this, hlam_le_cy]

/-- Case `R ≥ 1.1`: the scalar hypotheses of the needle box. -/
private lemma k1_hi {a k ε u R w y l D_ L_ p_ q_ : ℝ}
    (hk_lb : 1 ≤ k) (hk_ub : k < (1031 : ℝ) / 1000) (hΔ_lt1 : k * R - u < 1)
    (hε_ub : ε < (42 : ℝ) / 1000) (hR_hi : (11 : ℝ) / 10 ≤ R) (hR_pos : 0 < R)
    (hy_le_R : y ≤ R) (hq_lt_w : q_ < w) (hp_eq : p_ = L_ + w ^ 2)
    (hDw_lb : (916 : ℝ) / 1000 < D_ / w) (hw_pos : 0 < w) (hRD_le_L : R * D_ ≤ L_)
    (hQ_pos : 0 < p_) (hqp_pos : 0 < q_ / p_) (ht_nn : 0 ≤ L_ - y * D_)
    (hl_sq : l ^ 2 = y * (D_ / w)) (hLyD : L_ - y * D_ ≤ ((1042 : ℝ) / 1000) * w / k)
    (hl_lb : (957 : ℝ) / 1000 < l) (hl_ub : l ≤ (22 : ℝ) / 10) :
    k * y - (u - ε) ≤ 1 * y ∧
    max 1 (q_ / p_) - min 0 (q_ / p_) ≤ 1 ∧
    (max (1 : ℝ) k) ^ 2 * (L_ - y * D_) ≤
      ((1031 : ℝ) / 1000 * √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2))) ^ 2
        * p_ ∧
    (1031 : ℝ) / 1000 * √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2)) *
        ((975 : ℝ) / 1000) + (l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) * 1 < (975 : ℝ) / 1000 := by
  set C := u - ε with hC_def
  set ρ_lo : ℝ := (975 : ℝ) / 1000 with hρ_def
  set w_fac : ℝ := (1031 : ℝ) / 1000 * √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2))
  set μ_fac : ℝ := (l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10)
  have hE_bd : max 1 (q_ / p_) - min 0 (q_ / p_) ≤ 1 := by
    have hqp_le1 : q_ / p_ ≤ 1 := by
      have hp_ge : (916 : ℝ) / 1000 * R * w < p_ := by
        rw [hp_eq]
        have hDw : (916 : ℝ) / 1000 * w < D_ := (lt_div_iff₀ hw_pos).mp hDw_lb
        have hRD : (916 : ℝ) / 1000 * R * w < R * D_ := by
          have := mul_lt_mul_of_pos_left hDw hR_pos
          linarith only [this]
        linarith only [hRD, hRD_le_L, sq_nonneg w]
      rw [div_le_one hQ_pos]
      have hw_le_hp : w ≤ (916 : ℝ) / 1000 * R * w := by
        have h1 : (1 : ℝ) ≤ (916 : ℝ) / 1000 * R := by linarith only [hR_hi]
        nlinarith only [h1, hw_pos]
      linarith only [hq_lt_w, hw_le_hp, hp_ge]
    rw [max_eq_left hqp_le1, min_eq_left hqp_pos.le, sub_zero]
  have hQ_bd : (max (1 : ℝ) k) ^ 2 * (L_ - y * D_) ≤ w_fac ^ 2 * p_ := by
    rw [max_eq_right hk_lb]
    have hpl : (L_ - y * D_) + l ^ 2 * w ≤ p_ := by
      rw [hp_eq]
      have h1 : y * D_ = l ^ 2 * w := by rw [hl_sq]; field_simp [hw_pos.ne']
      linarith only [h1, sq_nonneg w]
    have hk2_mono : k ^ 2 * ((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + k * l ^ 2)) ≤ w_fac ^ 2 := by
      have hw_sq : w_fac ^ 2 = ((1031 : ℝ) / 1000) ^ 2 * ((1042 : ℝ) / 1000) /
          ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) := by
        dsimp only [w_fac]; rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc']
      rw [hw_sq, mul_div_assoc']
      have hd1 : 0 < (1042 : ℝ) / 1000 + k * l ^ 2 := by positivity
      have hd2 : 0 < (1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2 := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      have hid : ((1031 : ℝ) / 1000) ^ 2 * ((1042 : ℝ) / 1000) * ((1042 : ℝ) / 1000 + k * l ^ 2) -
          k ^ 2 * ((1042 : ℝ) / 1000) * ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2) =
          ((1042 : ℝ) / 1000) * ((1031 : ℝ) / 1000 - k) *
            (((1031 : ℝ) / 1000 + k) * ((1042 : ℝ) / 1000) + ((1031 : ℝ) / 1000) * k * l ^ 2) := by ring
      have hnn : 0 ≤ ((1042 : ℝ) / 1000) * ((1031 : ℝ) / 1000 - k) *
          (((1031 : ℝ) / 1000 + k) * ((1042 : ℝ) / 1000) + ((1031 : ℝ) / 1000) * k * l ^ 2) := by
        have : 0 ≤ (1031 : ℝ) / 1000 - k := by linarith only [hk_ub]
        positivity
      linarith only [hid, hnn]
    have hratio : (L_ - y * D_) / p_ ≤ (1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + k * l ^ 2) := by
      have hstep : (L_ - y * D_) / ((L_ - y * D_) + l ^ 2 * w) ≤
          ((1042 : ℝ) / 1000 * w / k) / ((1042 : ℝ) / 1000 * w / k + l ^ 2 * w) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hLyD, show 0 ≤ l ^ 2 * w by positivity]
      have hsimp : ((1042 : ℝ) / 1000 * w / k) / ((1042 : ℝ) / 1000 * w / k + l ^ 2 * w) =
          (1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + k * l ^ 2) := by
        field_simp [hw_pos.ne', (show k ≠ 0 by linarith only [hk_lb])]
      exact (div_le_div_of_nonneg_left ht_nn (by positivity) hpl).trans (hstep.trans_eq hsimp)
    have h1 : k ^ 2 * ((L_ - y * D_) / p_) ≤ w_fac ^ 2 :=
      (mul_le_mul_of_nonneg_left hratio (sq_nonneg k)).trans hk2_mono
    rw [mul_div_assoc'] at h1; exact (div_le_iff₀ hQ_pos).mp h1
  have hkyC : k * y - C ≤ 1 * y := by
      have h1 : (k - 1) * R < C := by
        have : (k - 1) * R = (k * R - u) - R + ε + C := by dsimp only [C]; ring
        have h2 : (1 : ℝ) / 10 ≤ R - 1 := by linarith only [hR_hi]
        linarith only [this, hΔ_lt1, hε_ub, h2]
      nlinarith only [h1, hy_le_R, hk_lb]
  have hgap_n : w_fac * ρ_lo + μ_fac * 1 < ρ_lo := by
    have hinv : 1 / (ρ_lo * √((224 : ℝ) / 10)) ≤ (217 : ℝ) / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have : (473 : ℝ) / 100 ≤ √((224 : ℝ) / 10) := Real.le_sqrt_of_sq_le (by norm_num)
      dsimp only [ρ_lo]; nlinarith only [this]
    have hkg := k1_gap hl_lb.le hl_ub
    have hμ_le : μ_fac / ρ_lo ≤ (217 : ℝ) / 1000 * (l + (91 : ℝ) / 1000) := by
      dsimp only [μ_fac]
      have : (l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) / ρ_lo =
          (l + (91 : ℝ) / 1000) * (1 / (ρ_lo * √((224 : ℝ) / 10))) := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ l + (91 : ℝ) / 1000 by linarith only [hl_lb])
      linarith only [hmul]
    have hlt1 : w_fac + μ_fac / ρ_lo < 1 := by
      dsimp only [w_fac] at hkg ⊢; linarith only [hkg, hμ_le]
    have hρ_p : 0 < ρ_lo := by norm_num
    have := mul_lt_mul_of_pos_right hlt1 hρ_p
    rw [add_mul, div_mul_cancel₀ _ hρ_p.ne', one_mul] at this
    linarith only [this]
  exact ⟨hkyC, hE_bd, hQ_bd, hgap_n⟩

/-- Case `R < 1.1`: the scalar hypotheses of the needle box. -/
private lemma k1_lo {c k s R w y l D_ L_ N_ p_ q_ : ℝ}
    (hk_lb : 1 ≤ k) (hk_ub : k < (1031 : ℝ) / 1000) (hck : k < c) (hs1_pos : 0 < s - 1)
    (hε_pos : 0 < WallQuadRow.eps_of s) (hε_ub : WallQuadRow.eps_of s < (42 : ℝ) / 1000)
    (hR_lo : R < (11 : ℝ) / 10) (hR_lb : 1 < R)
    (hy_ge1 : 1 ≤ y) (hy_le_R : y ≤ R) (hp_eq : p_ = L_ + w ^ 2)
    (hRD_le_L : R * D_ ≤ L_) (hD_pos : 0 < D_) (hN_le_D : N_ ≤ D_)
    (hL_ub : L_ ≤ R * D_ + WallQuadRow.eps_of s * (R * N_ - D_))
    (hqp_pos : 0 < q_ / p_) (hqp_ub : q_ / p_ ≤ 1 / ((916 : ℝ) / 1000)) (hl_le_y : l ≤ y) :
    k * y - (WallQuadRow.u_of c k s - WallQuadRow.eps_of s) ≤ ((1031 : ℝ) / 1000) * y ∧
    max 1 (q_ / p_) - min 0 (q_ / p_) ≤ 1 / ((916 : ℝ) / 1000) ∧
    (max (1 : ℝ) k) ^ 2 * (L_ - y * D_) ≤
      ((1031 : ℝ) / 1000 * √(1 - 1 / ((1105 : ℝ) / 1000))) ^ 2 * p_ ∧
    ((1031 : ℝ) / 1000 * l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) ≤
      ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) ∧
    (1031 : ℝ) / 1000 * √(1 - 1 / ((1105 : ℝ) / 1000)) * ((975 : ℝ) / 1000) +
        ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) *
          (1 / ((916 : ℝ) / 1000)) < (975 : ℝ) / 1000 := by
  set ε := WallQuadRow.eps_of s with hε_def
  set u := WallQuadRow.u_of c k s with hu_def
  set C := u - ε with hC_def
  set ρ_lo : ℝ := (975 : ℝ) / 1000 with hρ_def
  have hR_pos : 0 < R := by linarith only [hR_lb]
  set w_fac : ℝ := (1031 : ℝ) / 1000 * √(1 - 1 / ((1105 : ℝ) / 1000))
  set μ_fac : ℝ := ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / √((224 : ℝ) / 10)
  set E_fac : ℝ := 1 / ((916 : ℝ) / 1000)
  have hE_bd : max 1 (q_ / p_) - min 0 (q_ / p_) ≤ E_fac := by
    rw [min_eq_left hqp_pos.le, sub_zero]
    exact max_le (by dsimp only [E_fac]; norm_num) hqp_ub
  have hQ_bd : (max (1 : ℝ) k) ^ 2 * (L_ - y * D_) ≤ w_fac ^ 2 * p_ := by
    rw [max_eq_right hk_lb]
    have hL_lt : L_ < ((1105 : ℝ) / 1000) * D_ := by
      have h1 : R + ε * (R - y) ≤ R + ε * (R - 1) := by nlinarith only [hε_pos, hy_ge1]
      have h2 : R + ε * (R - 1) < (1105 : ℝ) / 1000 := by nlinarith only [hR_lo, hε_ub, hR_lb]
      have h3 : R * D_ + ε * (R * N_ - D_) ≤ (R + ε * (R - 1)) * D_ := by
        have : R * N_ - D_ ≤ (R - 1) * D_ := by nlinarith only [hN_le_D, hR_pos]
        nlinarith only [this, hε_pos]
      exact hL_ub.trans_lt (h3.trans_lt (mul_lt_mul_of_pos_right h2 hD_pos))
    have hLyD_le : L_ - y * D_ ≤ (1 - 1 / ((1105 : ℝ) / 1000)) * L_ := by
      have : D_ ≤ y * D_ := by nlinarith only [hy_ge1, hD_pos]
      have h2 : L_ / ((1105 : ℝ) / 1000) < D_ := (div_lt_iff₀ (by norm_num)).mpr (by linarith only [hL_lt])
      linarith only [this, h2, show (1 - 1 / ((1105 : ℝ) / 1000)) * L_ = L_ - L_ / ((1105 : ℝ) / 1000) by ring]
    have hL_le_p : L_ ≤ p_ := by rw [hp_eq]; linarith only [sq_nonneg w]
    have h1 : k ^ 2 ≤ ((1031 : ℝ) / 1000) ^ 2 := by nlinarith only [hk_lb, hk_ub]
    have h2 : w_fac ^ 2 = ((1031 : ℝ) / 1000) ^ 2 * (1 - 1 / ((1105 : ℝ) / 1000)) := by
      dsimp only [w_fac]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [h2]
    calc k ^ 2 * (L_ - y * D_)
        ≤ k ^ 2 * ((1 - 1 / ((1105 : ℝ) / 1000)) * L_) := mul_le_mul_of_nonneg_left hLyD_le (sq_nonneg k)
      _ ≤ ((1031 : ℝ) / 1000) ^ 2 * ((1 - 1 / ((1105 : ℝ) / 1000)) * p_) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left hL_le_p (by norm_num))
            (mul_nonneg (by norm_num) (by linarith only [hRD_le_L, mul_pos hR_pos hD_pos])) (by norm_num)
      _ = ((1031 : ℝ) / 1000) ^ 2 * (1 - 1 / ((1105 : ℝ) / 1000)) * p_ := by ring
  have hkyC : k * y - C ≤ ((1031 : ℝ) / 1000) * y := by
      have hC_pos : 0 < C := by
        dsimp only [C, u, ε, WallQuadRow.u_of, WallQuadRow.g_of, WallQuadRow.eps_of]
        have hsimp : (1 + c - k) * (1 / (s - 1)) - 1 / (s - 1) = (c - k) * (1 / (s - 1)) := by ring
        rw [hsimp]; exact mul_pos (by linarith only [hck]) (by positivity)
      nlinarith only [hk_ub, hy_ge1, hC_pos]
  have hμ_mono : ((1031 : ℝ) / 1000 * l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) ≤ μ_fac :=
    div_le_div_of_nonneg_right (by nlinarith only [hl_le_y, hR_lo, hy_le_R]) (by positivity)
  have hgap_n : w_fac * ρ_lo + μ_fac * E_fac < ρ_lo := by
    have hinv : 1 / (ρ_lo * √((224 : ℝ) / 10)) ≤ (217 : ℝ) / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      have : (473 : ℝ) / 100 ≤ √((224 : ℝ) / 10) := Real.le_sqrt_of_sq_le (by norm_num)
      dsimp only [ρ_lo]; nlinarith only [this]
    have hkg := k1_smallR_gap
    have hμ_le : μ_fac * E_fac / ρ_lo ≤
        (217 : ℝ) / 1000 * ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / ((916 : ℝ) / 1000) := by
      dsimp only [μ_fac, E_fac]
      have : ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) * (1 / ((916 : ℝ) / 1000)) / ρ_lo =
          ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / ((916 : ℝ) / 1000) *
            (1 / (ρ_lo * √((224 : ℝ) / 10))) := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_left hinv
        (by norm_num : (0 : ℝ) ≤ ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / ((916 : ℝ) / 1000))
      linarith only [hmul]
    have hlt1 : w_fac + μ_fac * E_fac / ρ_lo < 1 := by
      dsimp only [w_fac] at hkg ⊢; linarith only [hkg, hμ_le]
    have hρ_p : 0 < ρ_lo := by norm_num
    have := mul_lt_mul_of_pos_right hlt1 hρ_p
    rw [add_mul, div_mul_cancel₀ _ hρ_p.ne', one_mul] at this
    linarith only [this]
  exact ⟨hkyC, hE_bd, hQ_bd, hμ_mono, hgap_n⟩

/-- Cauchy-Schwarz: `L - D² / N ≥ 0` for the normalized Gram entries. -/
private lemma k1_cs {B H : ℝ³} {Y : ℝ} (hY : 0 < Y) (hN : 0 < ⟪B, B⟫ / Y) :
    0 ≤ ⟪H, H⟫ / Y - (⟪B, H⟫ / Y) ^ 2 / (⟪B, B⟫ / Y) := by
  have hcs := real_inner_mul_inner_self_le B H
  have h1 : (⟪B, H⟫ / Y) ^ 2 ≤ ⟪B, B⟫ / Y * (⟪H, H⟫ / Y) := by
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (by rw [sq (⟪B, H⟫)]; exact hcs) (sq_nonneg Y)
  rw [sub_nonneg, div_le_iff₀ hN]; linarith only [h1]

set_option maxHeartbeats 800000 in
/-- Direct needle passage on the bootstrap band `(30)` (`A198` §2c):
    `boxApplies_of_needle_gram` with `lam = (1 + ε) / u`, `ρ_lo = 0.975`, and `k1_gap` / `k1_smallR_gap`. -/
theorem k1_needle_close {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    {a b h c e k s t : ℝ} (hLt : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hh1 : h ≤ 1) (ht1 : t < 1) (hs1 : 1 < s)
    (hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫)
    (hε_lb : (326 : ℝ) / 10000 < WallQuadRow.eps_of s)
    (hε_ub : WallQuadRow.eps_of s < (42 : ℝ) / 1000)
    (ha_lb : (224 : ℝ) / 10 < a) (ha_ub : a < 28)
    (hR_lb : 1 < WallQuadRow.R_of a h s) (hR_ub : WallQuadRow.R_of a h s < (22 : ℝ) / 10)
    (hk_lb : 1 ≤ k) (hk_ub : k < (1031 : ℝ) / 1000)
    (hck : k < c) (hJ_pos : 0 < t - WallQuadRow.E_of c e k s)
    (hδ_pos : 0 < WallQuadRow.del_of a b h c e k)
    (hnu_neg : ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ < 0)
    (hax1 : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
            let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
            let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
            x_ + (t - WallQuadRow.E_of c e k s) ≤ w ∧ w ≤ WallQuadRow.R_of a h s * x_)
    (hw_ub : let YY := ⟪x 5 - x 1, x 5 - x 1⟫
             (⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫) / YY ≤ 1 / a)
    (hDw_lb : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
              let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
              let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
              let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
              let H_ := (x 3 - x 4) - w • (x 5 - x 1)
              (916 : ℝ) / 1000 < (⟪B, H_⟫ / YY) / w)
    (hN_le_w : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
               let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
               let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
               let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
               ⟪B, B⟫ / YY ≤ w)
    (hNDL_pos : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
                let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
                let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
                let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
                let H_ := (x 3 - x 4) - w • (x 5 - x 1)
                let N_ := ⟪B, B⟫ / YY; let D_ := ⟪B, H_⟫ / YY; let L_ := ⟪H_, H_⟫ / YY
                0 < N_ ∧ 0 < D_ ∧ N_ ≤ D_ ∧ D_ ≤ WallQuadRow.R_of a h s * N_ ∧
                WallQuadRow.R_of a h s * D_ ≤ L_ ∧
                L_ ≤ WallQuadRow.R_of a h s * D_ +
                  WallQuadRow.eps_of s * (WallQuadRow.R_of a h s * N_ - D_))
    (hfar_proj : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
                 let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
                 let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
                 let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
                 let H_ := (x 3 - x 4) - w • (x 5 - x 1)
                 let N_ := ⟪B, B⟫ / YY; let D_ := ⟪B, H_⟫ / YY
                 let u := WallQuadRow.u_of c k s
                 u * N_ ≤ k * D_ + x_ * (k * w - u * x_))
    (hmov_proj : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
                 let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
                 let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
                 let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
                 let H_ := (x 3 - x 4) - w • (x 5 - x 1)
                 let N_ := ⟪B, B⟫ / YY; let D_ := ⟪B, H_⟫ / YY
                 let C := WallQuadRow.u_of c k s - WallQuadRow.eps_of s
                 let E := WallQuadRow.E_of c e k s
                 let AY := k * w - C * x_ - WallQuadRow.f_of c e k
                 k * D_ - C * N_ ≤ (E - x_) * AY)
    (hOAP : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
            let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
            let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
            let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
            let H_ := (x 3 - x 4) - w • (x 5 - x 1)
            let D_ := ⟪B, H_⟫ / YY; let L_ := ⟪H_, H_⟫ / YY
            let r := WallQuadRow.r_of a h s; let C := WallQuadRow.u_of c k s - WallQuadRow.eps_of s
            let δ := WallQuadRow.del_of a b h c e k
            let z := 1 - δ - h * (WallQuadRow.R_of a h s * x_ - w)
            let AY := k * w - C * x_ - WallQuadRow.f_of c e k
            (r - C) * D_ + (k - h) * L_ ≤ (z - AY) * w)
    (hXP : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
           let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
           let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
           let B := ((s - 1) • (x 4 - x 1) + WallQuadRow.E_of c e k s • (x 5 - x 1)) - x_ • (x 5 - x 1)
           let H_ := (x 3 - x 4) - w • (x 5 - x 1)
           let D_ := ⟪B, H_⟫ / YY
           0 < ⟪x 4 - x 1, x 3 - x 4⟫ / YY ∧
           ⟪x 4 - x 1, x 3 - x 4⟫ / YY ≤ WallQuadRow.eps_of s * D_)
    (hΔ_lt1 : k * WallQuadRow.R_of a h s - WallQuadRow.u_of c k s < 1)
    (hT_pos : 0 < WallQuadRow.R_of a h s - (k * WallQuadRow.R_of a h s - WallQuadRow.u_of c k s))
    (hz_lb : let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let ν := ⟪x 4 - x 1, x 5 - x 1⟫ / YY
             let v := ⟪x 3 - x 1, x 5 - x 1⟫ / YY; let w := v - ν
             let x_ := (s - 1) * ν + WallQuadRow.E_of c e k s
             let δ := WallQuadRow.del_of a b h c e k
             let z := 1 - δ - h * (WallQuadRow.R_of a h s * x_ - w)
             (969 : ℝ) / 1000 < z ∧ z ≤ 1)
    (hv_le : ⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ ≤ 1 / a) :
    False := by
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set X := x 4 - x 1; set Y := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set g := WallQuadRow.g_of c k; set ε := WallQuadRow.eps_of s
  set u := WallQuadRow.u_of c k s; set C := u - ε
  set R := WallQuadRow.R_of a h s; set r := WallQuadRow.r_of a h s
  set E := WallQuadRow.E_of c e k s; set f := WallQuadRow.f_of c e k
  set δ := WallQuadRow.del_of a b h c e k
  set lam1 := 1 + ε
  set ν := ⟪X, Y⟫ / YY; set v := ⟪Z, Y⟫ / YY; set w := v - ν
  set x_ := (s - 1) * ν + E
  set B := ((s - 1) • X + E • Y) - x_ • Y
  set H_ := P - w • Y
  set N_ := ⟪B, B⟫ / YY; set D_ := ⟪B, H_⟫ / YY; set L_ := ⟪H_, H_⟫ / YY
  set p_ := ⟪P, P⟫ / YY; set q_ := ⟪Y - X, P⟫ / YY
  set y := D_ / N_; set l := y * √(N_ / w)
  have hε_pos : 0 < ε := by linarith only [hε_lb]
  have ha_pos : 0 < a := by linarith only [ha_lb]
  have hg_pos : 0 < g := by dsimp only [g, WallQuadRow.g_of]; linarith only [hck]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hR_pos : 0 < R := by linarith only [hR_lb]
  have hE_pos : 0 < E := div_pos H.he hu_pos
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  have hf_eq : f = ε * E := by
    dsimp only [f, E, ε, WallQuadRow.f_of, WallQuadRow.E_of, WallQuadRow.u_of, WallQuadRow.eps_of, WallQuadRow.g_of]
    have h1ck : 1 + c - k ≠ 0 := by linarith only [hck]
    field_simp [h1ck, hs1_pos.ne']
  obtain ⟨hN_pos, hD_pos, hN_le_D, hD_le_RN, hRD_le_L, hL_ub⟩ := hNDL_pos
  have hP_eq : P = H_ + w • Y := by dsimp only [H_]; module
  have hHY : ⟪H_, Y⟫ = 0 := by
    have : ⟪H_, Y⟫ = ⟪Z, Y⟫ - ⟪X, Y⟫ - w * YY := by
      have hP : P = Z - X := by dsimp only [P, Z, X]; module
      dsimp only [H_]; rw [hP, inner_sub_left, inner_sub_left, real_inner_smul_left]
    rw [this]; dsimp only [w, v, ν]; field_simp [hYY_ne]; ring
  have hw_ub' : w ≤ 1 / a := by
    dsimp only [w, v, ν]; rw [← sub_div]; exact hw_ub
  have hp_eq : p_ = L_ + w ^ 2 := by
    dsimp only [p_, L_]
    have hYH : ⟪Y, H_⟫ = 0 := by rw [real_inner_comm, hHY]
    have : ⟪P, P⟫ = ⟪H_, H_⟫ + w ^ 2 * YY := by
      conv_lhs => rw [hP_eq]
      rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          hHY, hYH]
      ring
    rw [this]; field_simp [hYY_ne]
  have hw_pos : 0 < w := by
    have : 0 < D_ / w := by linarith only [hDw_lb]
    by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with hw0 | hw_neg
    · rw [hw0, div_zero] at this; linarith only [this]
    · exact absurd this (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hD_pos.le hw_neg.le))
  set z_val : ℝ := 1 - δ - h * (R * x_ - w) with hz_def
  obtain ⟨hy_ge1, hy_le_R, hl_lb, hl_le_y, hl_ub, hl_sq, hC_le_ky, hAY_nn, hLyD⟩ :=
    k1_mid (a := a) (h := h) (ε := ε) (R := R) (k := k) (u := u) (E := E) (f := f) (s := s) (ν := ν)
      (w := w) (N_ := N_) (D_ := D_) (L_ := L_) (r := r) (δ := δ) hu_pos hε_pos hε_lb hε_ub ha_pos ha_lb
      hk_lb hk_ub hh1 H.hh (by dsimp only [r, R, WallQuadRow.r_of, WallQuadRow.R_of]; field_simp [H.hh.ne'])
      hR_ub hs1_pos hnu_neg hN_pos hD_pos hN_le_D hD_le_RN hRD_le_L hL_ub hw_pos hw_ub' hN_le_w
      hDw_lb hfar_proj hmov_proj hOAP hz_lb.2
  have hy_lt : y < (22 : ℝ) / 10 := hy_le_R.trans_lt hR_ub
  set u_g := WallQuadRow.u_of c k s
  set lam_WN := lam1 / u_g
  set ρ_lo : ℝ := (975 : ℝ) / 1000 with hρ_def
  have hu_g_pos : 0 < u_g := hu_pos
  obtain ⟨hQ_pos, hL_ge_D, hρ_bd, hq_eq_wXP, hqp_pos, hqp_ub⟩ :=
    k1_rho (X := X) (Y := Y) (Z := Z) (P := P) (L_ := L_) (D_ := D_) (N_ := N_) (ε := ε) (R := R)
      (a := a) (by dsimp only [P, Z, X]; module) hYY_pos hD_pos hR_pos hR_lb hR_ub hε_pos hε_ub
      ha_pos ha_lb hp_eq hnu_neg hw_pos hw_ub' hDw_lb hRD_le_L hD_le_RN hN_le_w hXP.1 hXP.2
  -- Scaling between WallQuadRow (F) and WallNeedle (g X + e Y = u_g F):
  set B_WN := (g • X + e • Y) - (g * ν + e) • Y
  set N_WN := ⟪B_WN, B_WN⟫ / YY
  set D_WN := ⟪B_WN, H_⟫ / YY
  have hB_WN_eq : B_WN = u_g • B := by
    dsimp only [B_WN, B, u_g, x_, E, WallQuadRow.u_of, WallQuadRow.E_of, WallQuadRow.eps_of]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs1_pos.ne', hg_pos.ne']; ring
  have hN_WN_eq : N_WN = u_g ^ 2 * N_ := by
    dsimp only [N_WN, N_]; rw [hB_WN_eq, real_inner_smul_left, real_inner_smul_right]; ring
  have hD_WN_eq : D_WN = u_g * D_ := by
    dsimp only [D_WN, D_]; rw [hB_WN_eq, real_inner_smul_left]; ring
  have hN_WN_pos : 0 < N_WN := by rw [hN_WN_eq]; positivity
  have hD_WN_pos : 0 < D_WN := by rw [hD_WN_eq]; positivity
  have hQ_WN_eq : L_ - D_WN ^ 2 / N_WN = L_ - y * D_ := by
    rw [hN_WN_eq, hD_WN_eq]; dsimp only [y]; field_simp [hu_g_pos.ne', hN_pos.ne']
  have hIval_scale : ∀ i : Fin 7,
      WallNeedle.Ival a b h c e k s t lam_WN (g * ν + e) w (D_WN / N_WN) i =
      (1 / u_g) * k1I0 lam1 h y R z_val k C w x_ f ε v ν s t i :=
    fun i => k1_Ival_scale (ν := ν) (w := w) (v := v) (x_ := x_) (N_ := N_) (D_ := D_) H.hh.ne' hck
      hs1_pos hu_pos hg_pos rfl rfl hN_pos hN_WN_eq hD_WN_eq i
  have hI0_lb : ∀ i : Fin 7, -(ε ^ 2) ≤ k1I0 lam1 h y R z_val k C w x_ f ε v ν s t i :=
    fun i => k1_I0_lb (a := a) (h := h) (c := c) (e := e) (k := k) (s := s) (t := t) (ν := ν)
      (v := v) (w := w) (x_ := x_) (y := y) (z := z_val) (k' := C) H.hh hs1_pos hs1 ht1 rfl rfl
      hw_pos hR_lb hR_ub hJ_pos hax1 hy_ge1 ha_pos ha_ub hε_pos hε_ub hz_lb.1 hC_le_ky hAY_nn
      hnu_neg i
  have hμ_from_ck : ∀ {c_k : ℝ}, 1 ≤ c_k → k * y - C ≤ c_k * y →
      √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) *
        WallNeedle.Δ_of a b h c e k s t lam_WN (g * ν + e) w (D_WN / N_WN) ≤
      (c_k * l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10) := by
    intro c_k hck1 hkyC
    have hI0_ub : ∀ i : Fin 7, k1I0 lam1 h y R z_val k C w x_ f ε v ν s t i ≤ c_k * y + ε + lam1 / a :=
      fun i => k1_I0_ub (a := a) (h := h) (c := c) (e := e) (k := k) (s := s) (t := t) (ν := ν)
        (v := v) (w := w) (x_ := x_) (y := y) (z := z_val) (c_k := c_k) H.hh hs1_pos hck rfl rfl
        hw_pos hR_lb hax1 hf_eq hk_lb hΔ_lt1 hy_ge1 hy_le_R ha_pos hε_pos hz_lb.2 hv_le hnu_neg
        hck1 hkyC i
    unfold WallNeedle.Δ_of
    exact of_mu_from_ck (WallNeedle.Ival a b h c e k s t lam_WN (g * ν + e) w (D_WN / N_WN))
      (fun i => by rw [hIval_scale i]; exact mul_le_mul_of_nonneg_left (hI0_ub i) (by positivity))
      (fun i => by rw [hIval_scale i]; exact mul_le_mul_of_nonneg_left (hI0_lb i) (by positivity))
      hε_pos hε_ub ha_lb rfl rfl hu_g_pos hN_pos hD_pos hN_WN_eq hD_WN_eq rfl hy_ge1 hw_pos hw_ub' hl_le_y hck1
  -- Split at R = 1.1:
  rcases le_or_gt ((11 : ℝ) / 10) R with hR_hi | hR_lo
  · -- Case R ≥ 1.1: E_fac = 1, w_fac = 1.031 * √(1.042 / (1.042 + 1.031 * l^2)), μ_fac = (l + 0.091) / √22.4
    have ht_nn : 0 ≤ L_ - y * D_ := by
      rw [← hQ_WN_eq]; exact k1_cs (B := B_WN) (H := H_) hYY_pos hN_WN_pos
    obtain ⟨hkyC, hE_bd, hQ_bd', hgap_n⟩ :=
      k1_hi (a := a) (k := k) (ε := ε) (u := u) (R := R) (w := w) (y := y) (l := l) (D_ := D_)
        (L_ := L_) (p_ := p_) (q_ := q_) hk_lb hk_ub hΔ_lt1 hε_ub hR_hi hR_pos hy_le_R
        (by linarith only [hq_eq_wXP, hXP.1]) hp_eq hDw_lb hw_pos hRD_le_L hQ_pos hqp_pos ht_nn
        hl_sq hLyD hl_lb hl_ub
    set w_fac : ℝ := (1031 : ℝ) / 1000 * √((1042 : ℝ) / 1000 / ((1042 : ℝ) / 1000 + (1031 : ℝ) / 1000 * l ^ 2))
    set μ_fac : ℝ := (l + (91 : ℝ) / 1000) / √((224 : ℝ) / 10)
    have hQ_bd : (max (1 : ℝ) k) ^ 2 * (L_ - D_WN ^ 2 / N_WN) ≤ w_fac ^ 2 * p_ := by
      rw [hQ_WN_eq]; exact hQ_bd'
    have hμ_bd : √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) *
        WallNeedle.Δ_of a b h c e k s t lam_WN (g * ν + e) w (D_WN / N_WN) ≤ μ_fac := by
      simpa only [μ_fac, one_mul] using hμ_from_ck (le_refl 1) hkyC
    have hBA : BoxApplies (univ.image x) :=
      WallNeedle.boxApplies_of_needle_gram N hLt H.hh.le hh1 H.hk hg_pos
        (lam := lam_WN) (μ_fac := μ_fac) (w_fac := w_fac) (ρ_lo := ρ_lo) (E_fac := 1)
        (by positivity) (by positivity) (by norm_num) (le_refl 1)
        hYY_pos hN_WN_pos hD_WN_pos hQ_pos hQ_bd hμ_bd hρ_bd hE_bd hgap_n
    exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
      ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hBA)
  · -- Case R < 1.1: E_fac = 1 / 0.916, w_fac = 1.031 * √(1 - 1 / 1.105), μ_fac = (1.031 * 1.1 + 0.091) / √22.4
    obtain ⟨hkyC, hE_bd', hQ_bd', hμ_mono, hgap_n'⟩ :=
      k1_lo (c := c) (k := k) (s := s) (R := R) (w := w) (y := y) (l := l) (D_ := D_) (L_ := L_)
        (N_ := N_) (p_ := p_) (q_ := q_) hk_lb hk_ub hck hs1_pos hε_pos hε_ub hR_lo hR_lb hy_ge1
        hy_le_R hp_eq hRD_le_L hD_pos hN_le_D hL_ub hqp_pos hqp_ub hl_le_y
    set w_fac : ℝ := (1031 : ℝ) / 1000 * √(1 - 1 / ((1105 : ℝ) / 1000))
    set μ_fac : ℝ := ((1031 : ℝ) / 1000 * ((11 : ℝ) / 10) + (91 : ℝ) / 1000) / √((224 : ℝ) / 10)
    set E_fac : ℝ := 1 / ((916 : ℝ) / 1000) with hEf
    have hE_bd : max 1 (q_ / p_) - min 0 (q_ / p_) ≤ E_fac := hE_bd'
    have hgap_n : w_fac * ρ_lo + μ_fac * E_fac < ρ_lo := hgap_n'
    have hQ_bd : (max (1 : ℝ) k) ^ 2 * (L_ - D_WN ^ 2 / N_WN) ≤ w_fac ^ 2 * p_ := by
      rw [hQ_WN_eq]; exact hQ_bd'
    have hμ_bd : √(D_WN / (D_WN / N_WN + lam_WN ^ 2 * D_WN)) *
        WallNeedle.Δ_of a b h c e k s t lam_WN (g * ν + e) w (D_WN / N_WN) ≤ μ_fac :=
      (hμ_from_ck (by norm_num : (1 : ℝ) ≤ (1031 : ℝ) / 1000) hkyC).trans hμ_mono
    have hBA : BoxApplies (univ.image x) :=
      WallNeedle.boxApplies_of_needle_gram N hLt H.hh.le hh1 H.hk hg_pos
        (lam := lam_WN) (μ_fac := μ_fac) (w_fac := w_fac) (ρ_lo := ρ_lo) (E_fac := E_fac)
        (by positivity) (by positivity) (by norm_num) (by dsimp only [E_fac]; norm_num)
        hYY_pos hN_WN_pos hD_WN_pos hQ_pos hQ_bd hμ_bd hρ_bd hE_bd hgap_n
    exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
      ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hBA)

end Minimality.H29.WallK1
