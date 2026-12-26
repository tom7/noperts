module

public import MathlibSubset
public import Minimality.Type29.WallQuadRow
public import Minimality.Type29.Transport

/-!
# Type 29: the scalar steps of the branch `1 ≤ k`

On the main side, off the two ties, `1 ≤ k` is impossible (`WallK1Wrap`).  Here are its scalar steps:
an exact Bernstein certificate (`k1_poly25`), the reduction `k1_eps_lt_01` (`ε < 1 / 10`), and the endpoint
eliminations `(13)` and `(14)`.

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallK1

/-! ## Step 1: Exact Bernstein basis certificates -/

/-- Exact degree-3 Bernstein proof of `(d0(l) + l)(d0(l) + 2l)² < 4 l (1 + l)` on `[0.0514, 1/3]`. -/
private lemma k1_poly25 {l : ℝ} (hl1 : (514 : ℝ) / 10000 ≤ l) (hl2 : l ≤ (1 : ℝ) / 3) :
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

/-! ## Step 2: Two-endpoint elimination `(13)` and `(14)` -/

/-- Convexity of `(a * z + b)^2 / (1 + e * z)` for `z ∈ [lo, hi]` (`1 + e * lo > 0`):
    if `L(z) ≤ (max 0 (c0 - c1 * z))^2 / (d * (1 + e * z))` for an affine `L`,
    and `L(hi) > (max 0 (c0 - c1 * hi))^2 / (d * (1 + e * hi))`,
    then `L(lo) ≤ (max 0 (c0 - c1 * lo))^2 / (d * (1 + e * lo))`. -/
private lemma endpoint_lo_of_pospart_sq_div {lo hi z c0 c1 e d A B : ℝ}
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

/-- Endpoint elimination **`(13)`** for `1 ≤ k`:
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

/-- **`k1_lambda_lb`**:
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

/-- **`k1_eps_lt_01`**:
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
    -- Goal: q ≥ d - l - (1 - d)/(1 + l).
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

/-! ## Step 3: Strengthened endpoint elimination `(14)` and bootstrap `(27)–(30)` -/

/-- Endpoint elimination **`(14)`** on `1 ≤ k`:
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

/-- Monotonicity step for **`(29)`**:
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

end Minimality.H29.WallK1
