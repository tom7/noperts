module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185
public import Minimality.NeedleBox

/-!
# Type 29: Needle-box region `WallBoxN` (Astra `A190` §1, `HT492a`)

Closes the surviving thin cluster (`b ≈ 0.82, e ≈ t ≈ 0.092, h ∈ [0.94, 1], k ∈ [0.999, 1.017],
m ∈ [1.70, 2.10 h], S ∈ [0.90, 1.06], g ≥ 30`) via the existing Lean lemmas
`Minimality.boxApplies_of_needleGap_core` (`NeedleBox.lean`) and
`Minimality.isRupert_of_boxApplies` (`BoxLemma.lean`).

Split into four committed steps:
1. `scalar_est` : `A190` §1a equations `(5)–(9)` on normalized Gram entries.
2. `inner_bounds` : `A190` §1b equations `(10)–(11)` (added next commit).
3. `outer_bounds` : `A190` §1c equations `(12)–(13)` (added next commit).
4. `WallBoxN` / `wallBox_of` : N-level wall (added next commit).

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallBox

/-- Astra `A190` letter box `(1)` (all decimals exact rationals). -/
def BoxIn (a b h c e k s t : ℝ) : Prop :=
  let g := 1 + c - k
  let m := (a - h) / g
  let S := s / g
  let δ := 1 - b - m * e
  let J := t - (s - 1) * e / g
  30 ≤ g ∧
  (170 : ℝ) / 100 ≤ m ∧ m ≤ (210 : ℝ) / 100 * h ∧
  (90 : ℝ) / 100 ≤ S ∧ S ≤ (106 : ℝ) / 100 ∧
  (80 : ℝ) / 100 ≤ b ∧ b ≤ (83 : ℝ) / 100 ∧
  (90 : ℝ) / 1000 ≤ e ∧ e ≤ (95 : ℝ) / 1000 ∧
  (90 : ℝ) / 1000 ≤ t ∧ t ≤ (95 : ℝ) / 1000 ∧
  (94 : ℝ) / 100 ≤ h ∧ h ≤ 1 ∧
  (999 : ℝ) / 1000 ≤ k ∧ k ≤ (1017 : ℝ) / 1000 ∧
  h < k ∧ 0 < δ ∧ 0 < J

/-- **Step 1 (`scalar_est`, `A190` §1a (5)–(9))**:
    Transverse Gram estimates for `B = F - x Y`, `H = P - w Y` (normalized by `Y.Y = 1`),
    with `N = B.B, D = B.H, L = H.H, n = F.F, d = F.P, p = P.P`. -/
theorem scalar_est {a b h c e k s t nu v w x_ N D L n d p : ℝ}
    (hBox : BoxIn a b h c e k s t)
    (hw_def : w = v - nu) (hx_def : x_ = (1 + c - k) * nu + e)
    (hn_def : n = N + x_ ^ 2) (hd_def : d = D + x_ * w) (hp_def : p = L + w ^ 2)
    (hYT : h * w ≤ (a - h) / (1 + c - k) * x_)
    (hUY : t - (s - 1) * e / (1 + c - k) + (s / (1 + c - k) - 1 / (1 + c - k)) * x_ ≤ w)
    (hv_le : a * v ≤ b)
    (hCP : (e + (1 - t) / (s / (1 + c - k))) * w ≤ d)
    (hOAP : ((a - h) / (1 + c - k) - 1 + 1 / (1 + c - k)) * d + (k - h) * p ≤
      (1 - (1 - b - (a - h) / (1 + c - k) * e) + e / (1 + c - k)) * w)
    (hEP : (a - h) / (1 + c - k) / h * D + ((a - h) / (1 + c - k) / h * x_ - w +
        (1 - b - (a - h) / (1 + c - k) * e) / h) * w ≤ L)
    (hZV : L ≤ (a - h) / (1 + c - k) / h * D + ((a - h) / (1 + c - k) / h * N - D) / (1 + c - k))
    (hAX : nu ≤ 0 → k * D - (1 - 1 / (1 + c - k)) * N + (x_ - e) * (k * w - (1 - 1 / (1 + c - k)) * x_ - e / (1 + c - k)) ≤ 0)
    (hfar_lt : k < 1 → n ≤ (2 * k - 1) * d + k * (1 - k) * p)
    (hfar_ge : 1 ≤ k → n ≤ k * d)
    (hN_nn : 0 ≤ N) :
    0 < w ∧ 0 < x_ ∧ nu < 0 ∧
    w < (195 : ℝ) / 10000 ∧
    x_ < (23 : ℝ) / 1000 ∧
    (920 : ℝ) / 1000 * w < D ∧
    d < (1434 : ℝ) / 1000 * w ∧
    (170 : ℝ) / 100 * D ≤ L ∧
    L ≤ (2174 : ℝ) / 1000 * D ∧
    N ≤ (1044 : ℝ) / 1000 * D ∧
    D ≤ (112 : ℝ) / 100 * N ∧
    N < ((17 : ℝ) / 100) ^ 2 ∧
    0 < D ∧ 0 < N ∧ 0 < L ∧ 0 < p := by
  obtain ⟨hg30, hm_lo, hm_hi, hS_lo, hS_hi, hb_lo, hb_hi, he_lo, he_hi,
          ht_lo, ht_hi, hh_lo, hh_hi, hk_lo, hk_hi, hhk, hδ_pos, hJ_pos⟩ := hBox
  set g := 1 + c - k
  set m := (a - h) / g
  set S := s / g
  set δ := 1 - b - m * e
  set J := t - (s - 1) * e / g
  have hg_pos : 0 < g := by linarith
  have hh_pos : 0 < h := by linarith
  have hk_pos : 0 < k := by linarith
  have hm_pos : 0 < m := by linarith
  have hS_pos : 0 < S := by linarith
  have hM_lo : (170 : ℝ) / 100 ≤ m / h := by
    rw [le_div_iff₀ hh_pos]; nlinarith only [hm_lo, hh_hi]
  have hM_hi : m / h ≤ (210 : ℝ) / 100 := by
    rw [div_le_iff₀ hh_pos]; linarith only [hm_hi]
  -- m > h * (S - 1/g) since m >= 1.70 and h * S <= 1.06
  have hm_gt_hS : h * (S - 1 / g) < m := by
    have h1g : 0 < 1 / g := div_pos one_pos hg_pos
    nlinarith only [hm_lo, hS_hi, hh_hi, hh_pos, h1g]
  -- w > 0 and x_ > 0:
  have hw_pos : 0 < w := by
    have h1 : h * w ≤ m * x_ := hYT
    have h2 : J + (S - 1 / g) * x_ ≤ w := hUY
    have h3 : (m - h * (S - 1 / g)) * w ≥ m * J := by
      have h2' := mul_le_mul_of_nonneg_left h2 hm_pos.le
      have h1' := mul_le_mul_of_nonneg_left h1 (by
        have h1g : 0 < 1 / g := div_pos one_pos hg_pos
        linarith only [hS_lo, show 1 / g ≤ (1 : ℝ) / 30 from div_le_div₀ (by norm_num) le_rfl (by norm_num) hg30] : 0 ≤ S - 1 / g)
      linarith only [h1', h2']
    have hmJ : 0 < m * J := mul_pos hm_pos hJ_pos
    have hcoef : 0 < m - h * (S - 1 / g) := by linarith only [hm_gt_hS]
    exact pos_of_mul_pos_right (lt_of_lt_of_le hmJ h3) hcoef.le
  have hx_pos : 0 < x_ := by
    have : 0 < h * w := mul_pos hh_pos hw_pos
    exact pos_of_mul_pos_right (lt_of_lt_of_le this hYT) hm_pos.le
  -- v ≤ b/a and nu < 0:
  have ha_pos : 0 < a := by
    have : 0 < a - h := by
      have := mul_pos hm_pos hg_pos
      have heq : m * g = a - h := div_mul_cancel₀ _ hg_pos.ne'
      linarith only [this, heq]
    linarith only [this, hh_pos]
  have ha_lo : (170 : ℝ) / 100 * g < a := by
    have heq : m * g = a - h := div_mul_cancel₀ _ hg_pos.ne'
    have hmg : (170 : ℝ) / 100 * g ≤ m * g := mul_le_mul_of_nonneg_right hm_lo hg_pos.le
    linarith only [hmg, heq, hh_pos]
  have hs_pos : 0 < s := by
    have heq : S * g = s := div_mul_cancel₀ _ hg_pos.ne'
    have : 0 < S * g := mul_pos hS_pos hg_pos
    linarith only [this, heq]
  have hnu_neg : nu < 0 := by
    have hUY' : s * nu + t ≤ w + nu := by
      have h1 : J + (S - 1 / g) * x_ ≤ w := hUY
      have heq : (S - 1 / g) * x_ = (s - 1) * nu + (s - 1) * e / g := by
        dsimp only [S]; rw [hx_def]; field_simp [hg_pos.ne']
      dsimp only [J] at h1; linarith only [h1, heq]
    have hbt : b < a * t := by nlinarith only [ha_lo, hg30, ht_lo, hb_hi]
    have hsn : s * nu ≤ v - t := by linarith only [hUY', hw_def]
    have hasn : a * s * nu ≤ b - a * t := by
      have h1 := mul_le_mul_of_nonneg_left hsn ha_pos.le
      linarith only [h1, hv_le]
    exact neg_of_mul_neg_right (by linarith only [hasn, hbt]) (mul_pos ha_pos hs_pos).le
  -- (5): w < 0.0195, x_ < 1.154 * w < 0.023
  have hw_ub : w < (195 : ℝ) / 10000 := by
    have hnu_lb : -e / g < nu := by
      have : 0 < g * nu + e := by rw [← hx_def]; exact hx_pos
      rw [div_lt_iff₀ hg_pos]; linarith only [this]
    have hv_ub : v ≤ b / a := by rw [le_div_iff₀ ha_pos]; linarith only [hv_le]
    have hba : b / a < (83 : ℝ) / 100 / ((170 : ℝ) / 100 * 30) := by
      rw [div_lt_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < (170 : ℝ) / 100 * 30)]
      nlinarith only [hb_hi, ha_lo, hg30]
    have heg : e / g ≤ (95 : ℝ) / 1000 / 30 :=
      div_le_div₀ (by norm_num) he_hi (by norm_num) hg30
    have hnum : (83 : ℝ) / 100 / ((170 : ℝ) / 100 * 30) + (95 : ℝ) / 1000 / 30 < (195 : ℝ) / 10000 := by
      norm_num
    have hneg_nu : -nu < e / g := by
      rw [lt_div_iff₀ hg_pos]
      have : 0 < g * nu + e := by rw [← hx_def]; exact hx_pos
      linarith only [this]
    linarith only [hw_def, hneg_nu, hv_ub, hba, heg, hnum]
  have hx_lt_w : x_ < (1154 : ℝ) / 1000 * w := by
    have h1g : 1 / g ≤ (1 : ℝ) / 30 :=
      div_le_div₀ (by norm_num) le_rfl (by norm_num) hg30
    have hSg : (26 : ℝ) / 30 ≤ S - 1 / g := by
      have : (26 : ℝ) / 30 = (90 : ℝ) / 100 - (1 : ℝ) / 30 := by norm_num
      linarith only [hS_lo, h1g, this]
    have hmul : (S - 1 / g) * x_ < w := by linarith only [hUY, hJ_pos]
    have h1 : (26 : ℝ) / 30 * x_ ≤ (S - 1 / g) * x_ := mul_le_mul_of_nonneg_right hSg hx_pos.le
    have hnum : (1 : ℝ) < (1154 : ℝ) / 1000 * ((26 : ℝ) / 30) := by norm_num
    have h2 : (1154 : ℝ) / 1000 * ((26 : ℝ) / 30 * x_) < (1154 : ℝ) / 1000 * w :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hmul) (by norm_num)
    nlinarith only [h2, hnum, hx_pos]
  have hx_ub : x_ < (23 : ℝ) / 1000 := by
    have hnum : (1154 : ℝ) / 1000 * ((195 : ℝ) / 10000) < (23 : ℝ) / 1000 := by norm_num
    have h1 : (1154 : ℝ) / 1000 * w < (1154 : ℝ) / 1000 * ((195 : ℝ) / 10000) :=
      mul_lt_mul_of_pos_left hw_ub (by norm_num)
    linarith only [hx_lt_w, h1, hnum]
  -- (6): D > 0.920 * w
  have hD_lb : (920 : ℝ) / 1000 * w < D := by
    have h1t : (905 : ℝ) / 1000 / ((106 : ℝ) / 100) ≤ (1 - t) / S :=
      div_le_div₀ (by linarith only [ht_hi]) (by linarith only [ht_hi]) hS_pos hS_hi
    have hd_lb : (e + (1 - t) / S) * w ≤ d := hCP
    rw [hd_def] at hd_lb
    have hcoef : (920 : ℝ) / 1000 < e + (1 - t) / S - x_ := by
      have : (920 : ℝ) / 1000 < (90 : ℝ) / 1000 + (905 : ℝ) / 1000 / ((106 : ℝ) / 100) - (23 : ℝ) / 1000 := by norm_num
      linarith only [he_lo, h1t, hx_ub, this]
    have h1 : (920 : ℝ) / 1000 * w < (e + (1 - t) / S - x_) * w := mul_lt_mul_of_pos_right hcoef hw_pos
    linarith only [h1, hd_lb]
  have hD_pos : 0 < D := by linarith only [hD_lb, hw_pos]
  -- (7): d < 1.434 * w
  have hd_ub : d < (1434 : ℝ) / 1000 * w := by
    have hcoeff : (70 : ℝ) / 100 ≤ m - 1 + 1 / g := by
      have : 0 < 1 / g := div_pos one_pos hg_pos
      linarith only [hm_lo, this]
    have hd_nn : 0 ≤ d := by linarith only [hd_def, hD_pos, mul_pos hx_pos hw_pos]
    have hp_nn : 0 ≤ p := by
      have hmx : 0 ≤ m / h * x_ - w := by
        rw [sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ hh_pos]; linarith only [hYT]
      have hδh : 0 < δ / h := div_pos hδ_pos hh_pos
      have h1 : m / h * D ≤ L := by nlinarith only [hEP, hmx, hδh, hw_pos]
      have hL_nn : 0 ≤ L := le_trans (mul_nonneg (div_pos hm_pos hh_pos).le hD_pos.le) h1
      rw [hp_def]; linarith only [hL_nn, sq_nonneg w]
    have hkh_nn : 0 ≤ k - h := by linarith only [hhk]
    have heg : e / g ≤ (95 : ℝ) / 1000 / 30 :=
      div_le_div₀ (by norm_num) he_hi (by norm_num) hg30
    have h1 : (70 : ℝ) / 100 * d ≤ (m - 1 + 1 / g) * d := mul_le_mul_of_nonneg_right hcoeff hd_nn
    have h2 : 0 ≤ (k - h) * p := mul_nonneg hkh_nn hp_nn
    have h3 : (1 - δ + e / g) * w < (1 + (95 : ℝ) / 1000 / 30) * w :=
      mul_lt_mul_of_pos_right (by linarith only [hδ_pos, heg]) hw_pos
    linarith only [h1, h2, hOAP, h3, hw_pos]
  -- (8): L ≥ (m/h) D ≥ 1.70 D, L ≤ (m/h) D + ((m/h) N - D)/g
  have hL_ge_MD : m / h * D ≤ L := by
    have hmx : 0 ≤ m / h * x_ - w := by
      rw [sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ hh_pos]; linarith only [hYT]
    have hδh : 0 < δ / h := div_pos hδ_pos hh_pos
    nlinarith only [hEP, hmx, hδh, hw_pos]
  have hL_ge : (170 : ℝ) / 100 * D ≤ L := by
    have := mul_le_mul_of_nonneg_right hM_lo hD_pos.le
    linarith only [this, hL_ge_MD]
  have hL_pos : 0 < L := by linarith only [hL_ge, hD_pos]
  have hp_pos : 0 < p := by rw [hp_def]; linarith only [hL_pos, sq_nonneg w]
  -- Helper for hZV upper bound:
  have hZV_ub : L ≤ (210 : ℝ) / 100 * D + (7 : ℝ) / 100 * N := by
    have h1 : m / h * D ≤ (210 : ℝ) / 100 * D := mul_le_mul_of_nonneg_right hM_hi hD_pos.le
    have h2 : (m / h * N - D) / g ≤ (7 : ℝ) / 100 * N := by
      have hnum : m / h * N - D ≤ (210 : ℝ) / 100 * N := by
        have := mul_le_mul_of_nonneg_right hM_hi hN_nn
        linarith only [this, hD_pos]
      rcases le_or_gt (m / h * N - D) 0 with hneg | hpos
      · exact le_trans (div_nonpos_of_nonpos_of_nonneg hneg hg_pos.le) (by positivity)
      · exact le_trans (div_le_div₀ (by linarith only [hpos, hnum]) hnum (by norm_num) hg30)
          (by linarith only [hN_nn])
    linarith only [hZV, h1, h2]
  -- (9): N ≤ 1.044 D, L ≤ 2.174 D, D ≤ 1.12 N, N < 0.17^2
  have hn_le_kd : n ≤ (1017 : ℝ) / 1000 * d := by
    have hD_le_d : D ≤ d := by linarith only [hd_def, mul_pos hx_pos hw_pos]
    have hN_le_n : N ≤ n := by linarith only [hn_def, sq_nonneg x_]
    rcases lt_or_ge k 1 with hk1 | hkge
    · have hfl := hfar_lt hk1
      have hk1k : k * (1 - k) ≤ (1 : ℝ) / 1000 := by
        nlinarith only [hk_lo, hk1]
      have hw2_le : w ^ 2 ≤ ((195 : ℝ) / 10000) / ((920 : ℝ) / 1000) * d := by
        have h1 : w ^ 2 ≤ ((195 : ℝ) / 10000) * w := by nlinarith only [hw_ub, hw_pos]
        have h2 : (920 : ℝ) / 1000 * w ≤ d := by linarith only [hD_lb, hD_le_d]
        linarith only [h1, h2]
      have hp_ub : p ≤ ((210 : ℝ) / 100 + (195 : ℝ) / 10000 / ((920 : ℝ) / 1000)) * d + (7 : ℝ) / 100 * n := by
        linarith only [hp_def, hZV_ub, hD_le_d, hN_le_n, hw2_le]
      have hsub1 : (2 * k - 1) * d ≤ d := by nlinarith only [hk1, hD_pos, hD_le_d]
      have hsub2 : k * (1 - k) * p ≤ (1 : ℝ) / 1000 * p := mul_le_mul_of_nonneg_right hk1k hp_pos.le
      nlinarith only [hfl, hsub1, hsub2, hp_ub, hD_pos, hD_le_d, hN_nn, hN_le_n]
    · have hfg := hfar_ge hkge
      have := mul_le_mul_of_nonneg_right hk_hi (by linarith only [hD_pos, hD_le_d] : 0 ≤ d)
      linarith only [hfg, this]
  have hN_le : N ≤ (1044 : ℝ) / 1000 * D := by
    have hN_le_n : N ≤ n := by linarith only [hn_def, sq_nonneg x_]
    have hxw : x_ * w ≤ (23 : ℝ) / 1000 / ((920 : ℝ) / 1000) * D := by
      have h1 : x_ * w ≤ (23 : ℝ) / 1000 * w := mul_le_mul_of_nonneg_right hx_ub.le hw_pos.le
      linarith only [h1, hD_lb]
    rw [hd_def] at hn_le_kd
    linarith only [hN_le_n, hn_le_kd, hxw, hD_pos]
  have hN_ub : N < ((17 : ℝ) / 100) ^ 2 := by
    have hN_le_n : N ≤ n := by linarith only [hn_def, sq_nonneg x_]
    have h1 : (1017 : ℝ) / 1000 * d < (1017 : ℝ) / 1000 * ((1434 : ℝ) / 1000 * w) :=
      mul_lt_mul_of_pos_left hd_ub (by norm_num)
    linarith only [hN_le_n, hn_le_kd, h1, hw_ub]
  have hL_ub : L ≤ (2174 : ℝ) / 1000 * D := by
    linarith only [hZV_ub, hN_le, hD_pos]
  have hD_le_N : D ≤ (112 : ℝ) / 100 * N := by
    have hax := hAX hnu_neg.le
    have hx_lt_e : x_ - e < 0 := by linarith only [hx_ub, he_lo]
    have h1g_ub : 1 - 1 / g ≤ 1 := by
      have : 0 < 1 / g := div_pos one_pos hg_pos; linarith only [this]
    have h1g_pos : 0 < 1 - 1 / g := by
      have : 1 / g ≤ (1 : ℝ) / 30 := div_le_div₀ (by norm_num) le_rfl (by norm_num) hg30
      linarith only [this]
    have hAY_le : k * w - (1 - 1 / g) * x_ - e / g ≤ k * w := by
      have h1 : 0 < (1 - 1 / g) * x_ := mul_pos h1g_pos hx_pos
      have h2 : 0 < e / g := div_pos (by linarith only [he_lo]) hg_pos
      linarith only [h1, h2]
    have hprod : (x_ - e) * (k * w) ≤ (x_ - e) * (k * w - (1 - 1 / g) * x_ - e / g) :=
      mul_le_mul_of_nonpos_left hAY_le hx_lt_e.le
    have hkey : k * (D - e * w) ≤ (1 - 1 / g) * N := by
      have : 0 ≤ x_ * (k * w) := mul_nonneg hx_pos.le (mul_pos hk_pos hw_pos).le
      linarith only [hax, hprod, this]
    have h1 : (999 : ℝ) / 1000 * (D - (95 : ℝ) / 1000 * w) ≤ k * (D - e * w) := by
      have hew : e * w ≤ (95 : ℝ) / 1000 * w := mul_le_mul_of_nonneg_right he_hi hw_pos.le
      have hDw : 0 ≤ D - (95 : ℝ) / 1000 * w := by linarith only [hD_lb, hw_pos]
      exact le_trans (mul_le_mul_of_nonneg_right hk_lo hDw) (mul_le_mul_of_nonneg_left (by linarith only [hew]) hk_pos.le)
    have h2 : (1 - 1 / g) * N ≤ N := by nlinarith only [h1g_ub, hN_nn]
    have h3 : (95 : ℝ) / 1000 * w < (95 : ℝ) / 1000 / ((920 : ℝ) / 1000) * D := by
      have : (920 : ℝ) / 1000 * w < D := hD_lb
      linarith only [this]
    have h4 : (1 : ℝ) ≤ (112 : ℝ) / 100 * ((999 : ℝ) / 1000 * (1 - (95 : ℝ) / 1000 / ((920 : ℝ) / 1000))) := by
      norm_num
    nlinarith only [h1, hkey, h2, h3, h4, hD_pos, hN_nn]
  have hN_pos : 0 < N := by linarith only [hD_le_N, hD_pos]
  exact ⟨hw_pos, hx_pos, hnu_neg, hw_ub, hx_ub, hD_lb, hd_ub, hL_ge, hL_ub,
         hN_le, hD_le_N, hN_ub, hD_pos, hN_pos, hL_pos, hp_pos⟩

/-- **Step 2 (`inner_bounds`, `A190` §1b (10)–(11))**:
    Bounds the 7 vertex values of `I(W') = B.W'/N + 1.19 Y.W'` in `[-0.08, 1.19]`
    and the transverse height bound `max(1, k)^2 * (L - D^2 / N) < 0.765^2 * p`. -/
theorem inner_bounds {a b h c e k s t nu v w x_ N D L p : ℝ}
    (hBox : BoxIn a b h c e k s t)
    (hw_def : w = v - nu) (hx_def : x_ = (1 + c - k) * nu + e) (hp_def : p = L + w ^ 2)
    (hYT : h * w ≤ (a - h) / (1 + c - k) * x_)
    (hUY : t - (s - 1) * e / (1 + c - k) + (s / (1 + c - k) - 1 / (1 + c - k)) * x_ ≤ w)
    (hv_le : a * v ≤ b)
    (hw_pos : 0 < w) (hx_pos : 0 < x_) (hnu_neg : nu < 0)
    (hw_ub : w < (195 : ℝ) / 10000) (hx_ub : x_ < (23 : ℝ) / 1000)
    (hL_ge : (170 : ℝ) / 100 * D ≤ L) (hL_ub : L ≤ (2174 : ℝ) / 1000 * D)
    (hN_le : N ≤ (1044 : ℝ) / 1000 * D) (hD_le_N : D ≤ (112 : ℝ) / 100 * N)
    (hD_pos : 0 < D) (hN_pos : 0 < N) (hL_pos : 0 < L) (hp_pos : 0 < p)
    (hCS : D ^ 2 ≤ N * L) :
    let g := 1 + c - k; let m := (a - h) / g; let S := s / g
    let y := D / N
    let OY := b + m * e + h * w - m * x_
    let AY := k * w - (1 - 1 / g) * x_ - e / g
    let RY := S * x_ + (t - S * e)
    let sh := (119 : ℝ) / 100
    (-(8 : ℝ) / 100 ≤ h * y - m + sh * OY ∧ h * y - m + sh * OY ≤ sh) ∧
    (-(8 : ℝ) / 100 ≤ 0 ∧ (0 : ℝ) ≤ sh) ∧
    (-(8 : ℝ) / 100 ≤ k * y - 1 + 1 / g + sh * AY ∧ k * y - 1 + 1 / g + sh * AY ≤ sh) ∧
    (-(8 : ℝ) / 100 ≤ y + 1 / g + sh * v ∧ y + 1 / g + sh * v ≤ sh) ∧
    (-(8 : ℝ) / 100 ≤ 1 / g + sh * nu ∧ 1 / g + sh * nu ≤ sh) ∧
    (-(8 : ℝ) / 100 ≤ sh ∧ sh ≤ sh) ∧
    (-(8 : ℝ) / 100 ≤ S + sh * RY ∧ S + sh * RY ≤ sh) ∧
    (max (1 : ℝ) k) ^ 2 * (L - D ^ 2 / N) < ((765 : ℝ) / 1000) ^ 2 * p := by
  obtain ⟨hg30, hm_lo, hm_hi, hS_lo, hS_hi, hb_lo, hb_hi, he_lo, he_hi,
          ht_lo, ht_hi, hh_lo, hh_hi, hk_lo, hk_hi, hhk, hδ_pos, hJ_pos⟩ := hBox
  set g := 1 + c - k; set m := (a - h) / g; set S := s / g
  set y := D / N; set sh := (119 : ℝ) / 100
  set OY := b + m * e + h * w - m * x_
  set AY := k * w - (1 - 1 / g) * x_ - e / g
  set RY := S * x_ + (t - S * e)
  have hg_pos : 0 < g := by linarith only [hg30]
  have h1g_pos : 0 < 1 / g := div_pos one_pos hg_pos
  have h1g_ub : 1 / g ≤ (1 : ℝ) / 30 := div_le_div₀ (by norm_num) le_rfl (by norm_num) hg30
  have heg_ub : e / g ≤ (95 : ℝ) / 1000 / 30 := div_le_div₀ (by norm_num) he_hi (by norm_num) hg30
  have heg_pos : 0 < e / g := div_pos (by linarith only [he_lo]) hg_pos
  have hy_lo : (1 : ℝ) / ((1044 : ℝ) / 1000) ≤ y := by
    rw [div_le_div_iff₀ (by norm_num) hN_pos]; linarith only [hN_le]
  have hy_hi : y ≤ (112 : ℝ) / 100 := by
    rw [div_le_iff₀ hN_pos]; linarith only [hD_le_N]
  have hnu_lb : -(95 : ℝ) / 1000 / 30 < nu := by
    have h1 : 0 < g * nu + e := by rw [← hx_def]; exact hx_pos
    have h2 : -(e / g) < nu := by rw [← neg_div, div_lt_iff₀ hg_pos]; linarith only [h1]
    linarith only [h2, heg_ub]
  have ha_lo : (170 : ℝ) / 100 * g < a := by
    have heq : m * g = a - h := div_mul_cancel₀ _ hg_pos.ne'
    nlinarith only [hm_lo, hg_pos, heq, hh_lo]
  have ha_pos : 0 < a := by nlinarith only [ha_lo, hg_pos]
  have hv_ub : v ≤ (83 : ℝ) / 100 / ((170 : ℝ) / 100 * 30) := by
    have h1 : v ≤ b / a := by rw [le_div_iff₀ ha_pos]; linarith only [hv_le]
    have h2 : b / a < (83 : ℝ) / 100 / ((170 : ℝ) / 100 * 30) := by
      rw [div_lt_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < (170 : ℝ) / 100 * 30)]
      nlinarith only [hb_hi, ha_lo, hg30]
    linarith only [h1, h2]
  have hv_lb : -(95 : ℝ) / 1000 / 30 < v := by linarith only [hw_def, hw_pos, hnu_lb]
  have hAY_lb : -(27 : ℝ) / 1000 < AY := by
    have h1 : (1 - 1 / g) * x_ < (23 : ℝ) / 1000 := by nlinarith only [h1g_pos, hx_pos, hx_ub]
    have h2 : 0 < k * w := mul_pos (by linarith only [hk_lo]) hw_pos
    have h3 : (23 : ℝ) / 1000 + (95 : ℝ) / 1000 / 30 < (27 : ℝ) / 1000 := by norm_num
    dsimp only [AY]; linarith only [h1, h2, heg_ub, h3]
  have hAY_ub : AY ≤ (1017 : ℝ) / 1000 * ((195 : ℝ) / 10000) := by
    have h1 : 0 < (1 - 1 / g) * x_ := mul_pos (by linarith only [h1g_ub]) hx_pos
    have h2 : k * w ≤ (1017 : ℝ) / 1000 * ((195 : ℝ) / 10000) := by nlinarith only [hk_hi, hw_ub, hw_pos]
    dsimp only [AY]; linarith only [h1, h2, heg_pos]
  have hRY_lb : -(11 : ℝ) / 1000 < RY := by
    have h1 : 0 < S * x_ := mul_pos (by linarith only [hS_lo]) hx_pos
    have h2 : S * e ≤ (106 : ℝ) / 100 * ((95 : ℝ) / 1000) := by nlinarith only [hS_hi, he_hi, hS_lo, he_lo]
    dsimp only [RY]; linarith only [h1, h2, ht_lo]
  have hRY_ub : RY ≤ v := by
    have h1 : t - (s - 1) * e / g + (S - 1 / g) * x_ ≤ w := hUY
    have h2 : t - (s - 1) * e / g = t - S * e + e / g := by dsimp only [S]; field_simp [hg_pos.ne']; ring
    have h3 : e / g - (1 / g) * x_ = -nu := by rw [hx_def]; field_simp [hg_pos.ne']; ring
    have h4 : RY - nu ≤ w := by
      rw [h2] at h1
      have : RY - nu = t - S * e + e / g + (S - 1 / g) * x_ := by
        dsimp only [RY]; linarith only [h3]
      linarith only [h1, this]
    linarith only [h4, hw_def]
  have hOY_lb : (80 : ℝ) / 100 + (170 : ℝ) / 100 * ((90 : ℝ) / 1000) - (210 : ℝ) / 100 * ((23 : ℝ) / 1000) ≤ OY := by
    have hme : (170 : ℝ) / 100 * ((90 : ℝ) / 1000) ≤ m * e := by nlinarith only [hm_lo, he_lo]
    have hmx : m * x_ ≤ (210 : ℝ) / 100 * ((23 : ℝ) / 1000) := by nlinarith only [hm_hi, hh_hi, hx_ub, hx_pos]
    have hhw : 0 < h * w := mul_pos (by linarith only [hh_lo]) hw_pos
    dsimp only [OY]; linarith only [hb_lo, hme, hhw, hmx]
  have hOY_ub : OY ≤ 1 := by
    have h1 : h * w - m * x_ ≤ 0 := by linarith only [hYT]
    dsimp only [OY]; linarith only [h1, hδ_pos]
  -- Vertex bounds:
  refine ⟨⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
          ⟨by norm_num, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · -- I(O) lower: hy - m + 1.19 OY >= -0.08
    have hhm : (1 : ℝ) / ((1044 : ℝ) / 1000) - (210 : ℝ) / 100 ≤ h * y - m := by
      have hy_sub : 0 ≤ (210 : ℝ) / 100 - y := by linarith only [hy_hi]
      have h1 : h * (y - (210 : ℝ) / 100) ≤ h * y - m := by linarith only [hm_hi]
      have h2 : (y - (210 : ℝ) / 100) ≤ h * (y - (210 : ℝ) / 100) := by nlinarith only [hh_hi, hy_sub]
      linarith only [h1, h2, hy_lo]
    have hnum : -(8 : ℝ) / 100 < (1 : ℝ) / ((1044 : ℝ) / 1000) - (210 : ℝ) / 100 +
        sh * ((80 : ℝ) / 100 + (170 : ℝ) / 100 * ((90 : ℝ) / 1000) - (210 : ℝ) / 100 * ((23 : ℝ) / 1000)) := by
      dsimp only [sh]; norm_num
    nlinarith only [hhm, hOY_lb, hnum]
  · -- I(O) upper: hy - m + 1.19 OY <= 1.19
    have h1 : h * y - m ≤ 0 := by nlinarith only [hh_lo, hh_hi, hy_lo, hy_hi, hm_lo]
    have h2 : sh * OY ≤ sh := by
      have hsh_nn : 0 ≤ sh := by dsimp only [sh]; norm_num
      nlinarith only [hOY_ub, hsh_nn]
    change h * y - m + sh * OY ≤ sh
    linarith only [h1, h2]
  · -- I(A) lower
    have hky : (999 : ℝ) / 1000 / ((1044 : ℝ) / 1000) ≤ k * y := by nlinarith only [hk_lo, hy_lo]
    have hnum : -(8 : ℝ) / 100 < (999 : ℝ) / 1000 / ((1044 : ℝ) / 1000) - 1 + sh * (-(27 : ℝ) / 1000) := by
      dsimp only [sh]; norm_num
    nlinarith only [hky, h1g_pos, hAY_lb, hnum]
  · -- I(A) upper
    have hky : k * y ≤ (1017 : ℝ) / 1000 * ((112 : ℝ) / 100) := by nlinarith only [hk_hi, hy_hi, hy_lo]
    have hnum : (1017 : ℝ) / 1000 * ((112 : ℝ) / 100) - 1 + (1 : ℝ) / 30 +
        sh * ((1017 : ℝ) / 1000 * ((195 : ℝ) / 10000)) ≤ sh := by dsimp only [sh]; norm_num
    nlinarith only [hky, h1g_ub, hAY_ub, hnum]
  · -- I(Z) lower
    have hnum : -(8 : ℝ) / 100 ≤ sh * (-(95 : ℝ) / 1000 / 30) := by dsimp only [sh]; norm_num
    nlinarith only [hy_lo, h1g_pos, hv_lb, hnum]
  · -- I(Z) upper
    have hnum : (112 : ℝ) / 100 + (1 : ℝ) / 30 + sh * ((83 : ℝ) / 100 / ((170 : ℝ) / 100 * 30)) ≤ sh := by
      dsimp only [sh]; norm_num
    nlinarith only [hy_hi, h1g_ub, hv_ub, hnum]
  · -- I(X) lower
    have hnum : -(8 : ℝ) / 100 ≤ sh * (-(95 : ℝ) / 1000 / 30) := by dsimp only [sh]; norm_num
    nlinarith only [h1g_pos, hnu_lb, hnum]
  · -- I(X) upper
    have hnum : (1 : ℝ) / 30 ≤ sh := by dsimp only [sh]; norm_num
    nlinarith only [h1g_ub, hnu_neg, hnum]
  · -- I(R) lower
    have hnum : -(8 : ℝ) / 100 ≤ (90 : ℝ) / 100 + sh * (-(11 : ℝ) / 1000) := by dsimp only [sh]; norm_num
    nlinarith only [hS_lo, hRY_lb, hnum]
  · -- I(R) upper
    have hnum : (106 : ℝ) / 100 + sh * ((83 : ℝ) / 100 / ((170 : ℝ) / 100 * 30)) ≤ sh := by
      dsimp only [sh]; norm_num
    nlinarith only [hS_hi, hRY_ub, hv_ub, hnum]
  · -- (10): max(1, k)^2 * (L - D^2 / N) < 0.765^2 * p
    have hDN : D ≤ (1044 : ℝ) / 1000 * (N * (D / N)) := by
      rw [mul_div_cancel₀ _ hN_pos.ne']; nlinarith only [hD_pos]
    have hD2N : D / ((2174 : ℝ) / 1000 * ((1044 : ℝ) / 1000)) ≤ D ^ 2 / N := by
      rw [div_le_div_iff₀ (by norm_num) hN_pos]
      have hL1 : D ≤ (1044 : ℝ) / 1000 * D := by linarith only [hD_pos]
      have h1 : N ≤ (1044 : ℝ) / 1000 * D := hN_le
      nlinarith only [h1, hD_pos]
    have hQ2 : L - D ^ 2 / N ≤ (1 - 1 / ((2174 : ℝ) / 1000 * ((1044 : ℝ) / 1000))) * L := by
      have h1 : L ≤ (2174 : ℝ) / 1000 * D := hL_ub
      have h2 : L / ((2174 : ℝ) / 1000 * ((1044 : ℝ) / 1000)) ≤ D / ((1044 : ℝ) / 1000) := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [h1]
      have h3 : D / ((1044 : ℝ) / 1000) ≤ D ^ 2 / N := by
        rw [div_le_div_iff₀ (by norm_num) hN_pos]; nlinarith only [hN_le, hD_pos]
      rw [sub_mul, one_mul, one_div_mul_eq_div]
      linarith only [h2, h3]
    have hmk : max (1 : ℝ) k ≤ (1017 : ℝ) / 1000 := max_le (by norm_num) hk_hi
    have hmk_sq : (max (1 : ℝ) k) ^ 2 ≤ ((1017 : ℝ) / 1000) ^ 2 :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 k)) hmk 2
    have hL_le_p : L ≤ p := by linarith only [hp_def, sq_nonneg w]
    have hcoef : ((1017 : ℝ) / 1000) ^ 2 * (1 - 1 / ((2174 : ℝ) / 1000 * ((1044 : ℝ) / 1000))) < ((765 : ℝ) / 1000) ^ 2 := by
      norm_num
    have hQ2_nn : 0 ≤ L - D ^ 2 / N := by
      rw [sub_nonneg, div_le_iff₀ hN_pos]; linarith only [hCS]
    have h1 : (max (1 : ℝ) k) ^ 2 * (L - D ^ 2 / N) ≤
        ((1017 : ℝ) / 1000) ^ 2 * ((1 - 1 / ((2174 : ℝ) / 1000 * ((1044 : ℝ) / 1000))) * L) :=
      le_trans (mul_le_mul_of_nonneg_right hmk_sq hQ2_nn) (mul_le_mul_of_nonneg_left hQ2 (by norm_num))
    nlinarith only [h1, hcoef, hL_pos, hL_le_p]

/-- **Step 3 (`outer_bounds`, `A190` §1c (12)–(13))**:
    `0 < q < p`, `ρ > 0.98`, and the box-fit gap `W * ρ + μ * √p < √p * ρ`. -/
theorem outer_bounds {w d p nu N : ℝ}
    (hw_pos : 0 < w) (hw_ub : w < (195 : ℝ) / 10000)
    (hD_lb : (920 : ℝ) / 1000 * w < d) (hd_ub : d < (1434 : ℝ) / 1000 * w)
    (hp_lb : (170 : ℝ) / 100 * ((920 : ℝ) / 1000 * w) < p)
    (hN_ub : N < ((17 : ℝ) / 100) ^ 2) (hN_pos : 0 < N)
    {g e q ρ : ℝ} (hg30 : 30 ≤ g) (he_nn : 0 ≤ e) (he_hi : e ≤ (95 : ℝ) / 1000)
    (hq_def : q = w - (d - e * w) / g)
    (hnu_neg : nu < 0)
    (hρ_lb : 1 - nu - q * w / p ≤ ρ) :
    0 < q ∧ q < p ∧ (98 : ℝ) / 100 < ρ ∧
    ((765 : ℝ) / 1000 * √p) * ρ + ((127 : ℝ) / 100 * √N) * √p < √p * ρ := by
  have hg_pos : 0 < g := by linarith only [hg30]
  have hp_pos : 0 < p := by linarith only [hp_lb, hw_pos]
  have hde_pos : 0 < d - e * w := by nlinarith only [hD_lb, he_hi, hw_pos]
  have hde_ub : d - e * w < (1434 : ℝ) / 1000 * w := by
    have : 0 ≤ e * w := mul_nonneg he_nn hw_pos.le
    linarith only [hd_ub, this]
  have hq_pos : 0 < q := by
    have : (d - e * w) / g < w := by
      rw [div_lt_iff₀ hg_pos]
      nlinarith only [hde_ub, hg30, hw_pos]
    linarith only [hq_def, this]
  have hq_le_w : q ≤ w := by
    have : 0 < (d - e * w) / g := div_pos hde_pos hg_pos
    linarith only [hq_def, this]
  have hq_lt_p : q < p := by linarith only [hq_le_w, hp_lb, hw_pos]
  have hρ_gt : (98 : ℝ) / 100 < ρ := by
    have hqw : q * w / p < (195 : ℝ) / 10000 / ((170 : ℝ) / 100 * ((920 : ℝ) / 1000)) := by
      rw [div_lt_iff₀ hp_pos]
      have h1 : q * w ≤ w ^ 2 := by nlinarith only [hq_le_w, hw_pos]
      have h2 : w ^ 2 < (195 : ℝ) / 10000 * w := by nlinarith only [hw_ub, hw_pos]
      nlinarith only [h1, h2, hp_lb, hw_pos]
    have hnum : (98 : ℝ) / 100 < 1 - (195 : ℝ) / 10000 / ((170 : ℝ) / 100 * ((920 : ℝ) / 1000)) := by norm_num
    linarith only [hρ_lb, hnu_neg, hqw, hnum]
  have hgap : ((765 : ℝ) / 1000 * √p) * ρ + ((127 : ℝ) / 100 * √N) * √p < √p * ρ := by
    have hsp : 0 < √p := Real.sqrt_pos.2 hp_pos
    have hsr : √N < (17 : ℝ) / 100 := by
      rw [show (17 : ℝ) / 100 = √(((17 : ℝ) / 100) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hN_pos.le hN_ub
    have h1 : (127 : ℝ) / 100 * √N < (235 : ℝ) / 1000 * ρ := by
      have : (127 : ℝ) / 100 * ((17 : ℝ) / 100) < (235 : ℝ) / 1000 * ((98 : ℝ) / 100) := by norm_num
      nlinarith only [hsr, hρ_gt, this]
    nlinarith only [hsp, h1]
  exact ⟨hq_pos, hq_lt_p, hρ_gt, hgap⟩

/-! ## Step 4: Parametric geometric instantiation (`boxApplies_of_gram`) and `WallBoxN` -/

section CrossHelpers

/-- 3D cross product on `ℝ³` (`EuclideanSpace ℝ (Fin 3)`). -/
private def xprod (a b : ℝ³) : ℝ³ :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

private lemma xprod_inner_left (a b : ℝ³) : ⟪xprod a b, a⟫ = 0 := by
  rw [inner3]; simp [xprod]; ring

private lemma xprod_inner_right (a b : ℝ³) : ⟪xprod a b, b⟫ = 0 := by
  rw [inner3]; simp [xprod]; ring

private lemma xprod_self (a b : ℝ³) :
    ⟪xprod a b, xprod a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner3, xprod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Gram-determinant identity when `a` and `c` are both orthogonal to `b`. -/
private lemma xprod_inner_sq_orth {a b c : ℝ³} (hab : ⟪a, b⟫ = 0) (hcb : ⟪c, b⟫ = 0) :
    ⟪xprod b a, c⟫ ^ 2 = ⟪b, b⟫ * (⟪a, a⟫ * ⟪c, c⟫ - ⟪a, c⟫ ^ 2) := by
  simp only [inner3, xprod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab hcb ⊢
  linear_combination
    (-(b 0 * c 0 + b 1 * c 1 + b 2 * c 2) * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2)
      + 2 * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2) * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * hcb
    + (-(a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (c 0 * c 0 + c 1 * c 1 + c 2 * c 2)) * hab

end CrossHelpers

/-- **Step 4a (`boxApplies_of_gram`, parametric)**:
    Constructs the inner frame `(i, j)` and outer frame `(u, u')` and calls
    `Minimality.boxApplies_of_needleGap_core`. Completely independent of the
    specific decimal box constants (takes `sh, I_lo, μ_fac, w_fac` and the
    normalized Gram bounds as hypotheses, per `HT492a` note 2). -/
theorem boxApplies_of_gram {x : Fin 7 → ℝ³} (N : NF29 x)
    {a b h c e k s t sh I_lo μ_fac w_fac : ℝ}
    (hLt : Lt N a b h c e k s t)
    (hh_nn : 0 ≤ h) (hh_le1 : h ≤ 1) (hk_pos : 0 < k) (hg_pos : 0 < 1 + c - k)
    (hsh_nn : 0 ≤ sh) (hI_lo_le : I_lo ≤ 0) (hI_range : sh - I_lo ≤ μ_fac)
    (hμ_nn : 0 ≤ μ_fac) (hw_nn : 0 ≤ w_fac)
    (hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫) :
    let YY := ⟪x 5 - x 1, x 5 - x 1⟫
    let X := x 4 - x 1
    let Y := x 5 - x 1
    let Z := x 3 - x 1
    let P := x 3 - x 4
    let F := x 4 - x 1
    let nu := ⟪X, Y⟫ / YY
    let v := ⟪Z, Y⟫ / YY
    let w := v - nu
    let x_ := (1 + c - k) * nu + e
    let g := 1 + c - k
    let m := (a - h) / g
    let S := s / g
    let B := (g • X + e • Y) - x_ • Y
    let H := P - w • Y
    let Nn := ⟪B, B⟫ / YY
    let Dn := ⟪B, H⟫ / YY
    let Ln := ⟪H, H⟫ / YY
    let pn := ⟪P, P⟫ / YY
    let qn := ⟪Y - X, P⟫ / YY
    let y := Dn / Nn
    let OY := b + m * e + h * w - m * x_
    let AY := k * w - (1 - 1 / g) * x_ - e / g
    let RY := S * x_ + (t - S * e)
    0 < Nn → 0 < pn →
    (I_lo ≤ h * y - m + sh * OY ∧ h * y - m + sh * OY ≤ sh) →
    (I_lo ≤ 0 ∧ (0 : ℝ) ≤ sh) →
    (I_lo ≤ k * y - 1 + 1 / g + sh * AY ∧ k * y - 1 + 1 / g + sh * AY ≤ sh) →
    (I_lo ≤ y + 1 / g + sh * v ∧ y + 1 / g + sh * v ≤ sh) →
    (I_lo ≤ 1 / g + sh * nu ∧ 1 / g + sh * nu ≤ sh) →
    (I_lo ≤ sh ∧ sh ≤ sh) →
    (I_lo ≤ S + sh * RY ∧ S + sh * RY ≤ sh) →
    (max (1 : ℝ) k) ^ 2 * (Ln - Dn ^ 2 / Nn) ≤ w_fac ^ 2 * pn →
    0 < qn → qn < pn →
    ∀ (ρ_lo : ℝ), 0 < ρ_lo → ρ_lo ≤ 1 - nu - qn * w / pn →
    w_fac * ρ_lo + μ_fac * √Nn < ρ_lo →
    BoxApplies (univ.image x) := by
  intro YY X Y Z P F nu v w x_ g m S B H Nn Dn Ln pn qn y OY AY RY
  intro hNn_pos hpn_pos hIO hI1 hIA hIZ hIX hIY hIR hQ_bd hqn_pos hqn_lt ρ_lo hρlo_pos hρlo_le hgap_n
  -- Exact vector identities (4) in terms of B, H, Y:
  have hY_eq : x 5 - x 1 = Y := rfl
  have hX_eq : x 4 - x 1 = X := rfl
  have hZ_eq : x 3 - x 1 = Z := rfl
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hF_eq : g • X + e • Y = B + x_ • Y := by dsimp only [B]; module
  have hH_eq : P = H + w • Y := by dsimp only [H]; module
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  have hBY : ⟪B, Y⟫ = 0 := by
    have : ⟪B, Y⟫ = g * ⟪X, Y⟫ + e * YY - x_ * YY := by
      dsimp only [B]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    rw [this]; dsimp only [x_, nu, g]; field_simp [hYY_ne]; ring
  have hHY : ⟪H, Y⟫ = 0 := by
    have : ⟪H, Y⟫ = ⟪Z, Y⟫ - ⟪X, Y⟫ - w * YY := by
      dsimp only [H]
      rw [inner_sub_left, real_inner_smul_left, ← hP_eq, inner_sub_left]
    rw [this]; dsimp only [w, v, nu]; field_simp [hYY_ne]; ring
  have hX_BH : X = (1 / g) • B + nu • Y := by
    have hB_def : B = g • X + (e - x_) • Y := by dsimp only [B]; module
    rw [hB_def, smul_add, smul_smul, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul]
    have hcoef : (1 / g) * (e - x_) + nu = 0 := by
      dsimp only [x_, g]; field_simp [hg_pos.ne']; ring
    rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
  have hZ_BH : Z = H + (1 / g) • B + v • Y := by
    have h1 : Z = P + X := by dsimp only [P, Z, X]; module
    have h2 : w + nu = v := by dsimp only [w]; ring
    rw [h1, hH_eq, hX_BH]
    calc H + w • Y + ((1 / g) • B + nu • Y)
        = H + (1 / g) • B + (w + nu) • Y := by module
      _ = H + (1 / g) • B + v • Y := by rw [h2]
  obtain ⟨ha0, hb0, hh0, ha2, hb2, hh2, hs_eq, ht_eq⟩ := hLt
  have hO_BH : x 0 - x 1 = h • H + (-m) • B + OY • Y := by
    have eO : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
      dsimp only [X, Y, Z]
      rw [N.x0, N.x1, N.x3, N.x4, N.x5, ha0, hb0, hh0]; simp only [nfP]; module
    rw [eO, hX_BH, hZ_BH]
    have h1 : (-a + h) * (1 / g) = -m := by dsimp only [m, g]; field_simp [hg_pos.ne']; ring
    have h2 : -a * nu + b + h * v = OY := by
      dsimp only [OY, m, w, x_, g]; field_simp [hg_pos.ne']; ring
    calc (-a) • ((1 / g) • B + nu • Y) + b • Y + h • (H + (1 / g) • B + v • Y)
        = h • H + ((-a + h) * (1 / g)) • B + (-a * nu + b + h * v) • Y := by module
      _ = h • H + (-m) • B + OY • Y := by rw [h1, h2]
  have hA_BH : x 2 - x 1 = k • H + (-1 + 1 / g) • B + AY • Y := by
    have eA : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
      dsimp only [X, Y, Z]
      rw [N.x2, N.x1, N.x3, N.x4, N.x5, ha2, hb2, hh2]; simp only [nfP]; module
    rw [eA, hX_BH, hZ_BH]
    have h1 : (-c + k) * (1 / g) = -1 + 1 / g := by dsimp only [g]; field_simp [hg_pos.ne']; ring
    have h2 : -c * nu + (-e) + k * v = AY := by
      dsimp only [AY, w, x_, g]; field_simp [hg_pos.ne']; ring
    calc (-c) • ((1 / g) • B + nu • Y) + (-e) • Y + k • (H + (1 / g) • B + v • Y)
        = k • H + ((-c + k) * (1 / g)) • B + (-c * nu + (-e) + k * v) • Y := by module
      _ = k • H + (-1 + 1 / g) • B + AY • Y := by rw [h1, h2]
  have hR_BH : x 6 - x 1 = S • B + RY • Y := by
    have eR : x 6 - x 1 = s • X + t • Y := by
      dsimp only [X, Y]
      rw [N.x6, N.x1, N.x4, N.x5, hs_eq, ht_eq]; simp only [nfP]; module
    rw [eR, hX_BH]
    have h1 : s * (1 / g) = S := by dsimp only [S, g]; ring
    have h2 : s * nu + t = RY := by
      dsimp only [RY, S, x_, g]; field_simp [hg_pos.ne']; ring
    calc s • ((1 / g) • B + nu • Y) + t • Y
        = (s * (1 / g)) • B + (s * nu + t) • Y := by module
      _ = S • B + RY • Y := by rw [h1, h2]
  -- Inner orthonormal frame (i_vec, j_vec):
  have hsY_pos : 0 < √YY := Real.sqrt_pos.2 hYY_pos
  have hr_pos : 0 < √Nn := Real.sqrt_pos.2 hNn_pos
  have hBB_eq : ⟪B, B⟫ = Nn * YY := by
    dsimp only [Nn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hHH_eq : ⟪H, H⟫ = Ln * YY := by
    dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hBH_eq : ⟪B, H⟫ = Dn * YY := by
    dsimp only [Dn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hBB_pos : 0 < ⟪B, B⟫ := by
    rw [hBB_eq]; exact mul_pos hNn_pos hYY_pos
  have hsh2Nn_pos : 0 < 1 + sh ^ 2 * Nn := by
    have : 0 ≤ sh ^ 2 * Nn := mul_nonneg (sq_nonneg sh) hNn_pos.le
    linarith
  have hdenom_pos : 0 < √(1 + sh ^ 2 * Nn) := Real.sqrt_pos.2 hsh2Nn_pos
  have hdenom_ge1 : 1 ≤ √(1 + sh ^ 2 * Nn) := by
    have h1 : (1 : ℝ) ≤ 1 + sh ^ 2 * Nn := by
      have : 0 ≤ sh ^ 2 * Nn := mul_nonneg (sq_nonneg sh) hNn_pos.le; linarith
    calc (1 : ℝ) = √1 := by simp
      _ ≤ √(1 + sh ^ 2 * Nn) := Real.sqrt_le_sqrt h1
  set c_i := 1 / (√YY * √Nn * √(1 + sh ^ 2 * Nn))
  set i_vec : ℝ³ := (c_i) • (B + (sh * Nn) • Y)
  have hYB_eq : ⟪Y, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hYH_eq : ⟪Y, H⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hi_norm : ⟪i_vec, i_vec⟫ = 1 := by
    dsimp only [i_vec]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
    rw [hYB_eq, hBY, hBB_eq, show ⟪Y, Y⟫ = YY from rfl]
    have hsq : c_i * c_i = 1 / (YY * Nn * (1 + sh ^ 2 * Nn)) := by
      dsimp only [c_i]
      rw [one_div_mul_one_div, ← sq, mul_pow, mul_pow,
          Real.sq_sqrt hYY_pos.le, Real.sq_sqrt hNn_pos.le, Real.sq_sqrt hsh2Nn_pos.le]
    have hfac : c_i * (c_i * (Nn * YY + sh * Nn * 0) + sh * Nn * (c_i * (0 + sh * Nn * YY))) =
        (c_i * c_i) * (YY * Nn * (1 + sh ^ 2 * Nn)) := by ring
    rw [hfac, hsq]
    field_simp [hYY_ne, hNn_pos.ne', hsh2Nn_pos.ne']
  -- j_vec: signed unit vector along xprod Y B so ⟪j_vec, H⟫ ≥ 0
  set cp := xprod Y B
  have hcp_sq : ⟪cp, cp⟫ = YY * ⟪B, B⟫ := by
    have := xprod_self Y B
    rw [hYB_eq] at this
    simpa [cp, YY] using this
  have hcp_pos : 0 < ⟪cp, cp⟫ := by rw [hcp_sq]; exact mul_pos hYY_pos hBB_pos
  have hcp_norm_pos : 0 < √⟪cp, cp⟫ := Real.sqrt_pos.2 hcp_pos
  set sgn : ℝ := if 0 ≤ ⟪cp, H⟫ then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  set j_vec : ℝ³ := (sgn / √⟪cp, cp⟫) • cp
  have hj_norm : ⟪j_vec, j_vec⟫ = 1 := by
    dsimp only [j_vec]
    simp only [real_inner_smul_left, real_inner_smul_right]
    calc (sgn / √⟪cp, cp⟫) * ((sgn / √⟪cp, cp⟫) * ⟪cp, cp⟫)
        = (sgn * sgn) * (⟪cp, cp⟫ / (√⟪cp, cp⟫) ^ 2) := by ring
      _ = 1 * (⟪cp, cp⟫ / ⟪cp, cp⟫) := by rw [hsgn_sq, Real.sq_sqrt hcp_pos.le]
      _ = 1 := by field_simp [hcp_pos.ne']
  have hjY : ⟪j_vec, Y⟫ = 0 := by
    dsimp only [j_vec, cp]; rw [real_inner_smul_left, xprod_inner_left]; ring
  have hjB : ⟪j_vec, B⟫ = 0 := by
    dsimp only [j_vec, cp]; rw [real_inner_smul_left, xprod_inner_right]; ring
  have hij : ⟪i_vec, j_vec⟫ = 0 := by
    dsimp only [i_vec]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_comm j_vec B, hjB, real_inner_comm j_vec Y, hjY]; ring
  set Q := ⟪j_vec, H⟫
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q, j_vec]; rw [real_inner_smul_left]
    dsimp only [sgn]
    split_ifs with h
    · positivity
    · have : ⟪cp, H⟫ < 0 := lt_of_not_ge h
      have : -1 / √⟪cp, cp⟫ * ⟪cp, H⟫ = -⟪cp, H⟫ / √⟪cp, cp⟫ := by ring
      rw [this]; exact div_nonneg (by linarith) hcp_norm_pos.le
  have hQ_sq : Q ^ 2 = YY * (Ln - Dn ^ 2 / Nn) := by
    have h1 := xprod_inner_sq_orth (a := B) (b := Y) (c := H) hBY hHY
    have h2 : Q ^ 2 = ⟪cp, H⟫ ^ 2 / ⟪cp, cp⟫ := by
      dsimp only [Q, j_vec]
      rw [real_inner_smul_left]
      have : (sgn / √⟪cp, cp⟫ * ⟪cp, H⟫) ^ 2 = (sgn * sgn) * (⟪cp, H⟫ ^ 2 / (√⟪cp, cp⟫) ^ 2) := by ring
      rw [this, hsgn_sq, Real.sq_sqrt hcp_pos.le]; ring
    rw [h2, h1, hcp_sq, hBB_eq, hHH_eq, hBH_eq]
    rw [show ⟪Y, Y⟫ = YY from rfl]
    field_simp [hYY_ne, hNn_pos.ne']
  -- Inner box bounds for all 7 vertices:
  set sc_i := √YY * √Nn / √(1 + sh ^ 2 * Nn)
  have hsc_i_pos : 0 < sc_i := div_pos (mul_pos hsY_pos hr_pos) hdenom_pos
  have hsc_i_le : sc_i ≤ √Nn * √YY := by
    dsimp only [sc_i]
    rw [div_le_iff₀ hdenom_pos]
    nlinarith only [mul_pos hsY_pos hr_pos, hdenom_ge1]
  have hi_eval (W' : ℝ³) :
      ⟪i_vec, W'⟫ = sc_i * (⟪B, W'⟫ / (Nn * YY) + sh * (⟪Y, W'⟫ / YY)) := by
    dsimp only [i_vec, c_i, sc_i]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have hsq1 : (√YY) ^ 2 = YY := Real.sq_sqrt hYY_pos.le
    have hsq2 : (√Nn) ^ 2 = Nn := Real.sq_sqrt hNn_pos.le
    field_simp [hsY_pos.ne', hr_pos.ne', hdenom_pos.ne', hNn_pos.ne', hYY_pos.ne']
    rw [hsq1, hsq2]; ring
  set a0 := ⟪i_vec, x 1⟫ + I_lo * sc_i
  set μ := μ_fac * √Nn * √YY
  set b0 := ⟪j_vec, x 1⟫
  set W := w_fac * √pn * √YY
  have hW_max : max (1 : ℝ) k * Q ≤ W := by
    have hL_nn : 0 ≤ (max (1 : ℝ) k * Q) := mul_nonneg (le_trans zero_le_one (le_max_left 1 k)) hQ_nn
    have hR_nn : 0 ≤ W := by positivity
    have hsq : (max (1 : ℝ) k * Q) ^ 2 ≤ W ^ 2 := by
      dsimp only [W]
      calc (max (1 : ℝ) k * Q) ^ 2
          = (max (1 : ℝ) k) ^ 2 * Q ^ 2 := by ring
        _ = YY * ((max (1 : ℝ) k) ^ 2 * (Ln - Dn ^ 2 / Nn)) := by rw [hQ_sq]; ring
        _ ≤ YY * (w_fac ^ 2 * pn) := mul_le_mul_of_nonneg_left hQ_bd hYY_pos.le
        _ = (w_fac * √pn * √YY) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hpn_pos.le, Real.sq_sqrt hYY_pos.le]; ring
    nlinarith only [hsq, hL_nn, hR_nn]
  have hbox_rel (t_idx : Fin 7) (val_I val_j : ℝ)
      (hI_eq : ⟪B, x t_idx - x 1⟫ / (Nn * YY) + sh * (⟪Y, x t_idx - x 1⟫ / YY) = val_I)
      (hI_bd : I_lo ≤ val_I ∧ val_I ≤ sh)
      (hj_eq : ⟪j_vec, x t_idx - x 1⟫ = val_j)
      (hj_bd : 0 ≤ val_j ∧ val_j ≤ W) :
      a0 ≤ ⟪i_vec, x t_idx⟫ ∧ ⟪i_vec, x t_idx⟫ ≤ a0 + μ ∧
      b0 ≤ ⟪j_vec, x t_idx⟫ ∧ ⟪j_vec, x t_idx⟫ ≤ b0 + W := by
    have hi_split : ⟪i_vec, x t_idx⟫ = ⟪i_vec, x 1⟫ + ⟪i_vec, x t_idx - x 1⟫ := by
      rw [inner_sub_right]; ring
    have hj_split : ⟪j_vec, x t_idx⟫ = ⟪j_vec, x 1⟫ + ⟪j_vec, x t_idx - x 1⟫ := by
      rw [inner_sub_right]; ring
    rw [hi_split, hj_split, hi_eval (x t_idx - x 1), hI_eq, hj_eq]
    refine ⟨by dsimp only [a0]; nlinarith only [hsc_i_pos, hI_bd.1], ?_,
            by dsimp only [b0]; linarith only [hj_bd.1],
            by dsimp only [b0]; linarith only [hj_bd.2]⟩
    dsimp only [a0, μ]
    have h1 : (val_I - I_lo) * sc_i ≤ (sh - I_lo) * sc_i :=
      mul_le_mul_of_nonneg_right (by linarith only [hI_bd.2]) hsc_i_pos.le
    have h2 : (sh - I_lo) * sc_i ≤ μ_fac * (√Nn * √YY) :=
      le_trans (mul_le_mul_of_nonneg_right hI_range hsc_i_pos.le)
        (mul_le_mul_of_nonneg_left hsc_i_le hμ_nn)
    linarith only [h1, h2]
  have hI_eval_B : ⟪B, B⟫ / (Nn * YY) + sh * (⟪Y, B⟫ / YY) = 1 := by
    rw [hBB_eq, hYB_eq]; field_simp [hNn_pos.ne', hYY_ne]; ring
  have hI_eval_H : ⟪B, H⟫ / (Nn * YY) + sh * (⟪Y, H⟫ / YY) = y := by
    rw [hBH_eq, hYH_eq]; dsimp only [y]; field_simp [hNn_pos.ne', hYY_ne]; ring
  have hI_eval_Y : ⟪B, Y⟫ / (Nn * YY) + sh * (⟪Y, Y⟫ / YY) = sh := by
    rw [hBY, show ⟪Y, Y⟫ = YY from rfl]; field_simp [hYY_ne]; ring
  have hbox : ∀ v_pt ∈ univ.image x,
      a0 ≤ ⟪i_vec, v_pt⟫ ∧ ⟪i_vec, v_pt⟫ ≤ a0 + μ ∧
      b0 ≤ ⟪j_vec, v_pt⟫ ∧ ⟪j_vec, v_pt⟫ ≤ b0 + W := by
    intro v_pt hv_pt
    obtain ⟨t_idx, -, rfl⟩ := mem_image.1 hv_pt
    fin_cases t_idx
    · exact hbox_rel 0 (h * y - m + sh * OY) (h * Q)
        (by rw [hO_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB_eq, hYH_eq, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [y]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        hIO
        (by rw [hO_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; dsimp only [Q]; ring)
        ⟨mul_nonneg hh_nn hQ_nn, le_trans (mul_le_mul_of_nonneg_right (le_trans hh_le1 (le_max_left 1 k)) hQ_nn) hW_max⟩
    · exact hbox_rel 1 0 0
        (by simp) hI1 (by simp) ⟨le_rfl, by positivity⟩
    · exact hbox_rel 2 (k * y - 1 + 1 / g + sh * AY) (k * Q)
        (by rw [hA_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB_eq, hYH_eq, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [y]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        hIA
        (by rw [hA_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; dsimp only [Q]; ring)
        ⟨mul_nonneg hk_pos.le hQ_nn, le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 k) hQ_nn) hW_max⟩
    · exact hbox_rel 3 (y + 1 / g + sh * v) Q
        (by rw [hZ_eq, hZ_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB_eq, hYH_eq, show ⟪Y, Y⟫ = YY from rfl]
            dsimp only [y]; field_simp [hNn_pos.ne', hYY_ne]; ring)
        hIZ
        (by rw [hZ_eq, hZ_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; dsimp only [Q]; ring)
        ⟨hQ_nn, le_trans (by have := le_max_left (1 : ℝ) k; nlinarith only [this, hQ_nn]) hW_max⟩
    · exact hbox_rel 4 (1 / g + sh * nu) 0
        (by rw [hX_eq, hX_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB_eq, hYH_eq, show ⟪Y, Y⟫ = YY from rfl]
            field_simp [hNn_pos.ne', hYY_ne]; ring)
        hIX
        (by rw [hX_eq, hX_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; ring)
        ⟨le_rfl, by positivity⟩
    · exact hbox_rel 5 sh 0
        (by rw [hY_eq]; simp only [hBY, hYB_eq, show ⟪Y, Y⟫ = YY from rfl]; field_simp [hYY_ne]; ring)
        hIY
        (by rw [hY_eq, hjY])
        ⟨le_rfl, by positivity⟩
    · exact hbox_rel 6 (S + sh * RY) 0
        (by rw [hR_BH]; simp only [inner_add_right, real_inner_smul_right, hBB_eq, hBH_eq, hBY, hYB_eq, hYH_eq, show ⟪Y, Y⟫ = YY from rfl]
            field_simp [hNn_pos.ne', hYY_ne]; ring)
        hIR
        (by rw [hR_BH]; simp only [inner_add_right, real_inner_smul_right, hjB, hjY]; ring)
        ⟨le_rfl, by positivity⟩
  -- Outer orthonormal frame (u_vec, u'_vec):
  have hPP_eq : ⟪P, P⟫ = pn * YY := by dsimp only [pn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hPP_pos : 0 < ⟪P, P⟫ := by rw [hPP_eq]; exact mul_pos hpn_pos hYY_pos
  have hPP_sqrt : √⟪P, P⟫ = √pn * √YY := by rw [hPP_eq, Real.sqrt_mul hpn_pos.le]
  have hsP_pos : 0 < √⟪P, P⟫ := Real.sqrt_pos.2 hPP_pos
  set u'_vec : ℝ³ := (1 / √⟪P, P⟫) • P
  have hu'_norm : ⟪u'_vec, u'_vec⟫ = 1 := by
    dsimp only [u'_vec]
    rw [real_inner_smul_left, real_inner_smul_right]
    have : 1 / √⟪P, P⟫ * (1 / √⟪P, P⟫ * ⟪P, P⟫) = ⟪P, P⟫ / (√⟪P, P⟫) ^ 2 := by ring
    rw [this, Real.sq_sqrt hPP_pos.le]; field_simp [hPP_pos.ne']
  set q_vec : ℝ³ := (Y - X) - (⟪Y - X, P⟫ / ⟪P, P⟫) • P
  have hqP : ⟪q_vec, P⟫ = 0 := by
    dsimp only [q_vec]; rw [inner_sub_left, real_inner_smul_left]; field_simp [hPP_pos.ne']; ring
  have hqY : ⟪q_vec, Y⟫ = YY * (1 - nu - qn * w / pn) := by
    have hPY : ⟪P, Y⟫ = w * YY := by
      dsimp only [P, w, v, nu, Z, X]
      rw [inner_sub_left, inner_sub_left, inner_sub_left]
      field_simp [hYY_ne]; ring
    have hq_raw : ⟪Y - X, P⟫ = qn * YY := by dsimp only [qn]; exact (div_mul_cancel₀ _ hYY_ne).symm
    have hnu_raw : ⟪X, Y⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
    have hYY_eq : ⟪Y, Y⟫ = YY := rfl
    dsimp only [q_vec]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hYY_eq, hnu_raw, hq_raw, hPP_eq, hPY]
    field_simp [hYY_ne, hpn_pos.ne']
  set ρ := √⟪q_vec, q_vec⟫
  have hρ_lb_raw : ρ_lo * √YY ≤ ρ := by
    have hcs : ⟪q_vec, Y⟫ ≤ ρ * √YY := by
      have h1 : ⟪q_vec, Y⟫ ≤ ‖q_vec‖ * ‖Y‖ := real_inner_le_norm q_vec Y
      have hnq : ‖q_vec‖ = ρ := norm_eq_sqrt_real_inner q_vec
      have hnY : ‖Y‖ = √YY := norm_eq_sqrt_real_inner Y
      rwa [hnq, hnY] at h1
    have h1 : ρ_lo * YY ≤ ⟪q_vec, Y⟫ := by
      rw [hqY]; nlinarith only [hρlo_le, hYY_pos]
    have h2 : ρ_lo * YY = ρ_lo * √YY * √YY := by
      rw [mul_assoc, Real.mul_self_sqrt hYY_pos.le]
    nlinarith only [hcs, h1, h2, hsY_pos]
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hρlo_pos hsY_pos) hρ_lb_raw
  have hqq_pos : 0 < ⟪q_vec, q_vec⟫ := by
    have hsq : ρ ^ 2 = ⟪q_vec, q_vec⟫ := Real.sq_sqrt (real_inner_self_nonneg)
    nlinarith only [hρ_pos, hsq]
  set u_vec : ℝ³ := (1 / ρ) • q_vec
  have hu_norm : ⟪u_vec, u_vec⟫ = 1 := by
    dsimp only [u_vec]
    rw [real_inner_smul_left, real_inner_smul_right]
    have : 1 / ρ * (1 / ρ * ⟪q_vec, q_vec⟫) = ⟪q_vec, q_vec⟫ / ρ ^ 2 := by ring
    rw [this, Real.sq_sqrt real_inner_self_nonneg]; field_simp [hqq_pos.ne']
  have huu' : ⟪u_vec, u'_vec⟫ = 0 := by
    dsimp only [u_vec, u'_vec]
    rw [real_inner_smul_left, real_inner_smul_right, hqP]; ring
  -- Apply Minimality.boxApplies_of_needleGap_core:
  set E := √⟪P, P⟫
  have hE_eq : E = √pn * √YY := hPP_sqrt
  have htu : ⟪u_vec, x 3⟫ = ⟪u_vec, x 4⟫ := by
    have hsub : x 3 - x 4 = P := rfl
    have : ⟪u_vec, x 3 - x 4⟫ = 0 := by
      rw [hsub]; dsimp only [u_vec]; rw [real_inner_smul_left, hqP]; ring
    rw [inner_sub_right] at this; linarith only [this]
  have htF : ⟪u_vec, x 5⟫ = ⟪u_vec, x 4⟫ + ρ := by
    have hsub : x 5 - x 4 = Y - X := by dsimp only [Y, X]; module
    have : ⟪u_vec, x 5 - x 4⟫ = ρ := by
      rw [hsub]
      have hdecomp : Y - X = q_vec + (⟪Y - X, P⟫ / ⟪P, P⟫) • P := by dsimp only [q_vec]; module
      rw [hdecomp, inner_add_right, real_inner_smul_right]
      have hup : ⟪u_vec, P⟫ = 0 := by dsimp only [u_vec]; rw [real_inner_smul_left, hqP]; ring
      rw [hup, mul_zero, add_zero]
      dsimp only [u_vec]; rw [real_inner_smul_left]
      have hsq : ρ ^ 2 = ⟪q_vec, q_vec⟫ := Real.sq_sqrt real_inner_self_nonneg
      rw [← hsq]; field_simp [hρ_pos.ne']
    rw [inner_sub_right] at this; linarith only [this]
  have hu'u : ⟪u'_vec, x 3⟫ = ⟪u'_vec, x 4⟫ + E := by
    have hsub : x 3 - x 4 = P := rfl
    have : ⟪u'_vec, x 3 - x 4⟫ = E := by
      rw [hsub]; dsimp only [u'_vec, E]; rw [real_inner_smul_left]
      have hsq : (√⟪P, P⟫) ^ 2 = ⟪P, P⟫ := Real.sq_sqrt hPP_pos.le
      field_simp [hsP_pos.ne']; exact hsq.symm
    rw [inner_sub_right] at this; linarith only [this]
  have hmF : ⟪u'_vec, x 4⟫ ≤ ⟪u'_vec, x 5⟫ ∧ ⟪u'_vec, x 5⟫ ≤ ⟪u'_vec, x 4⟫ + E := by
    have hsub : x 5 - x 4 = Y - X := by dsimp only [Y, X]; module
    have heval : ⟪u'_vec, x 5⟫ - ⟪u'_vec, x 4⟫ = ⟪Y - X, P⟫ / E := by
      rw [← inner_sub_right, hsub]; dsimp only [u'_vec, E]
      rw [real_inner_smul_left, real_inner_comm P (Y - X)]; ring
    have hq_raw_pos : 0 < ⟪Y - X, P⟫ := by
      have : ⟪Y - X, P⟫ = qn * YY := by dsimp only [qn]; field_simp [hYY_pos.ne']
      rw [this]; exact mul_pos hqn_pos hYY_pos
    have hq_raw_lt : ⟪Y - X, P⟫ < ⟪P, P⟫ := by
      have h1 : ⟪Y - X, P⟫ = qn * YY := by dsimp only [qn]; field_simp [hYY_pos.ne']
      have h2 : ⟪P, P⟫ = pn * YY := by dsimp only [pn]; field_simp [hYY_pos.ne']
      rw [h1, h2]; exact mul_lt_mul_of_pos_right hqn_lt hYY_pos
    constructor
    · have : 0 < ⟪Y - X, P⟫ / E := div_pos hq_raw_pos hsP_pos
      linarith only [heval, this]
    · have : ⟪Y - X, P⟫ / E ≤ E := by
        rw [div_le_iff₀ hsP_pos, show E * E = ⟪P, P⟫ by dsimp only [E]; exact Real.mul_self_sqrt hPP_pos.le]
        exact hq_raw_lt.le
      linarith only [heval, this]
  have hgap : W * ρ + μ * E < (⟪u'_vec, x 3⟫ - ⟪u'_vec, x 4⟫) * ρ := by
    have hdiff : ⟪u'_vec, x 3⟫ - ⟪u'_vec, x 4⟫ = E := by linarith only [hu'u]
    rw [hdiff]
    have hw1 : 0 ≤ 1 - w_fac := by
      by_contra hc; push Not at hc
      nlinarith only [hgap_n, hμ_nn, Real.sqrt_nonneg Nn, hρlo_pos, hc]
    have h1 : μ_fac * √Nn * √YY < (1 - w_fac) * ρ_lo * √YY := by
      have : μ_fac * √Nn < (1 - w_fac) * ρ_lo := by linarith only [hgap_n]
      exact mul_lt_mul_of_pos_right this hsY_pos
    have h2 : (1 - w_fac) * ρ_lo * √YY ≤ (1 - w_fac) * ρ := by
      have := mul_le_mul_of_nonneg_left hρ_lb_raw hw1
      linarith only [this]
    have h3 : μ_fac * √Nn * √YY < (1 - w_fac) * ρ := lt_of_lt_of_le h1 h2
    have h4 : (μ_fac * √Nn * √YY) * E < ((1 - w_fac) * ρ) * E :=
      mul_lt_mul_of_pos_right h3 hsP_pos
    dsimp only [W, μ]; rw [hE_eq] at h4 ⊢
    linarith only [h4]
  exact Minimality.boxApplies_of_needleGap_core (univ.image x)
    i_vec j_vec u_vec u'_vec hi_norm hj_norm hij hu_norm hu'_norm huu'
    a0 b0 μ W hbox
    (x 3) (x 4) (x 5)
    (Minimality.hullComb_of_mem (mem_image_of_mem x (mem_univ 3)))
    (Minimality.hullComb_of_mem (mem_image_of_mem x (mem_univ 4)))
    (Minimality.hullComb_of_mem (mem_image_of_mem x (mem_univ 5)))
    ⟪u_vec, x 4⟫ ρ ⟪u'_vec, x 4⟫ E hρ_pos
    htu rfl htF
    ⟨by linarith only [hu'u, hsP_pos], by linarith only [hu'u]⟩
    ⟨le_rfl, by linarith only [hsP_pos]⟩
    hmF hgap

/-- **The N-level needle-box wall (`WallBoxN`, Astra `A190` §1)**:
    On the main side, off the ties, no `Nopert` lies in the `A190` letter box `BoxIn`. -/
def WallBoxN {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    ¬ BoxIn (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

set_option maxHeartbeats 400000 in
/-- **Step 4b (`wallBox_of`)**: proves `WallBoxN` from `Q58`/`Q64` antecedents via
    `CoreRows.CoreRowsN` + `WallGN.CP_nonpos` → `scalar_est` → `inner_bounds` →
    `outer_bounds` → `boxApplies_of_gram` → `Minimality.isRupert_of_boxApplies`. -/
theorem wallBox_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCR : CoreRows.CoreRowsN N) :
    WallBoxN N := by
  intro hs hq hJ htcse hm1ne hBox
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith) hhk
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS hs.le hq hJ; linarith
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs ht hhk hha hHM hordS
  have hC := hCR hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT_raw, hUY_raw, hEP_raw, hOAP_raw, hAXb_raw, -, -, -, -, -, hZV_raw, hv_raw, hflt_raw, hfge_raw⟩ := hC
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set X := x 4 - x 1; set Y := x 5 - x 1; set Z := x 3 - x 1
  set P := x 3 - x 4
  set g := 1 + c - k; set m := (a - h) / g; set S := s / g
  set δ := 1 - b - m * e; set J := t - (s - 1) * e / g
  set F := g • X + e • Y
  set nu := ⟪X, Y⟫ / YY; set v := ⟪Z, Y⟫ / YY; set w := v - nu; set x_ := g * nu + e
  set B := F - x_ • Y; set H_v := P - w • Y
  set Nn := ⟪B, B⟫ / YY; set Dn := ⟪B, H_v⟫ / YY; set Ln := ⟪H_v, H_v⟫ / YY
  set nn := ⟪F, F⟫ / YY; set dn := ⟪F, P⟫ / YY; set pn := ⟪P, P⟫ / YY
  set qn := ⟪Y - X, P⟫ / YY
  -- Letter box bounds
  have ⟨hg30, hm_lo, hm_hi, hS_lo, hS_hi, hb_lo, hb_hi, he_lo, he_hi,
        ht_lo, ht_hi, hh_lo, hh_hi, hk_lo, hk_hi, hhk', hδ_pos, hJ_pos⟩ := hBox
  have hg_pos : 0 < g := by linarith only [hg30]
  have hh_pos : 0 < h := by linarith only [hh_lo]
  have hk_pos : 0 < k := by linarith only [hk_lo]
  have hS_pos : 0 < S := by linarith only [hS_lo]
  have hs_pos : 0 < s := by
    have : S * g = s := div_mul_cancel₀ _ hg_pos.ne'
    nlinarith only [this, hS_pos, hg_pos]
  -- Basic inner-product identities
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hF_eq : F = B + x_ • Y := by dsimp only [B]; module
  have hH_eq : P = H_v + w • Y := by dsimp only [H_v]; module
  have hBY : ⟪B, Y⟫ = 0 := by
    have : ⟪B, Y⟫ = g * ⟪X, Y⟫ + e * YY - x_ * YY := by
      dsimp only [B, F]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    rw [this]; dsimp only [x_, nu]; field_simp [hYY_ne]; ring
  have hHY : ⟪H_v, Y⟫ = 0 := by
    have : ⟪H_v, Y⟫ = ⟪Z, Y⟫ - ⟪X, Y⟫ - w * YY := by
      dsimp only [H_v]
      rw [inner_sub_left, real_inner_smul_left, ← hP_eq, inner_sub_left]
    rw [this]; dsimp only [w, v, nu]; field_simp [hYY_ne]; ring
  have hYB : ⟪Y, B⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hYH : ⟪Y, H_v⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hX_BH : X = (1 / g) • B + nu • Y := by
    have hB_def : B = g • X + (e - x_) • Y := by dsimp only [B, F]; module
    rw [hB_def, smul_add, smul_smul, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul]
    have hcoef : (1 / g) * (e - x_) + nu = 0 := by dsimp only [x_]; field_simp [hg_pos.ne']; ring
    rw [add_assoc, ← add_smul, hcoef, zero_smul, add_zero]
  have hZ_BH : Z = H_v + (1 / g) • B + v • Y := by
    have h1' : Z = P + X := by dsimp only [P, Z, X]; module
    have h2' : w + nu = v := by dsimp only [w]; ring
    rw [h1', hH_eq, hX_BH]
    calc H_v + w • Y + ((1 / g) • B + nu • Y)
        = H_v + (1 / g) • B + (w + nu) • Y := by module
      _ = H_v + (1 / g) • B + v • Y := by rw [h2']
  have hBB_eq : ⟪B, B⟫ = Nn * YY := by dsimp only [Nn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hBH_eq : ⟪B, H_v⟫ = Dn * YY := by dsimp only [Dn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hHH_eq : ⟪H_v, H_v⟫ = Ln * YY := by dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hXY_eq : ⟪X, Y⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hZY_eq : ⟪Z, Y⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hPY_eq : ⟪P, Y⟫ = w * YY := by
    rw [← hP_eq, inner_sub_left, hZY_eq, hXY_eq]; dsimp only [w]; ring
  have hFP_eq : ⟪F, P⟫ = dn * YY := by dsimp only [dn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hHB_eq : ⟪H_v, B⟫ = Dn * YY := by rw [real_inner_comm]; exact hBH_eq
  have hYP_eq : ⟪Y, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY_eq
  have hPF_eq : ⟪P, F⟫ = dn * YY := by rw [real_inner_comm]; exact hFP_eq
  have hYZ_eq : ⟪Y, Z⟫ = v * YY := by rw [real_inner_comm]; exact hZY_eq
  have hYX_eq : ⟪Y, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY_eq
  have hPP_eq : ⟪P, P⟫ = pn * YY := by dsimp only [pn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hFF_eq : ⟪F, F⟫ = nn * YY := by dsimp only [nn]; exact (div_mul_cancel₀ _ hYY_ne).symm
  -- Normalized identities n = N + x^2, d = D + x w, p = L + w^2
  have hn_def : nn = Nn + x_ ^ 2 := by
    have : ⟪F, F⟫ = ⟪B, B⟫ + x_ ^ 2 * YY := by
      rw [hF_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          hBY, hYB, show ⟪Y, Y⟫ = YY from rfl]; ring
    dsimp only [nn, Nn]; rw [this]; field_simp [hYY_ne]
  have hd_def : dn = Dn + x_ * w := by
    have : ⟪F, P⟫ = ⟪B, H_v⟫ + x_ * w * YY := by
      rw [hF_eq, hH_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          hBY, hYH, show ⟪Y, Y⟫ = YY from rfl]; ring
    dsimp only [dn, Dn]; rw [this]; field_simp [hYY_ne]
  have hp_def : pn = Ln + w ^ 2 := by
    have : ⟪P, P⟫ = ⟪H_v, H_v⟫ + w ^ 2 * YY := by
      rw [hH_eq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
          hHY, hYH, show ⟪Y, Y⟫ = YY from rfl]; ring
    dsimp only [pn, Ln]; rw [this]; field_simp [hYY_ne]
  -- Translate the 9 CoreRows + CP_nonpos inequalities to normalized scalars
  have hYT_sc : h * w ≤ m * x_ := by
    have heval : ⟪Y, TT x a h c e k⟫ = (h * g * w - (a - h) * x_) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ_eq, hYX_eq, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [w, x_, g]; ring
    rw [heval] at hYT_raw
    have hneg : h * g * w - (a - h) * x_ ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    have hdiv : h * w ≤ (a - h) / g * x_ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]; linarith
    exact hdiv
  have hUY_sc : J + (S - 1 / g) * x_ ≤ w := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y := by
      dsimp only [Z, X, Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have heval : ⟪x 3 - x 6, Y⟫ = (w - J - (S - 1 / g) * x_) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hZY_eq, hXY_eq, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [w, J, S, x_, g]; field_simp [hg_pos.ne']; ring
    rw [heval] at hUY_raw
    have : 0 ≤ w - J - (S - 1 / g) * x_ := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    linarith
  have hv_le : a * v ≤ b := by
    rw [show ⟪x 3 - x 1, x 5 - x 1⟫ = v * YY from hZY_eq] at hv_raw
    by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_right hc hYY_pos]
  have hCP_sc : (e + (1 - t) / S) * w ≤ dn := by
    have eC : x 5 - x 6 = (-s) • X + (1 - t) • Y := by
      dsimp only [X, Y]; rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hFP_raw : ⟪F, P⟫ = g * ⟪X, P⟫ + e * w * YY := by
      dsimp only [F]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hYP_eq]; ring
    have heval : ⟪x 5 - x 6, P⟫ = (-S * dn + (S * e + (1 - t)) * w) * YY := by
      rw [eC, inner_add_left, real_inner_smul_left, real_inner_smul_left, hYP_eq]
      have hXP : ⟪X, P⟫ = (dn - e * w) * YY / g := by
        have := hFP_raw; rw [hFP_eq] at this; field_simp [hg_pos.ne']; linarith
      rw [hXP]; dsimp only [S]; field_simp [hg_pos.ne']; ring
    rw [heval] at hCP_raw
    have hneg : -S * dn + (S * e + (1 - t)) * w ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    rw [show (e + (1 - t) / S) * w = (S * e + (1 - t)) * w / S by field_simp [hS_pos.ne']]
    rw [div_le_iff₀ hS_pos]; linarith
  have hOAP_sc : (m - 1 + 1 / g) * dn + (k - h) * pn ≤ (1 - δ + e / g) * w := by
    have eOA : x 0 - x 2 = (h - k) • P + (-(m - 1 + 1 / g)) • F + (1 - δ + e / g) • Y := by
      have eO : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
        dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have eA : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
        dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hsub : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by module
      rw [hsub, eO, eA]
      have hX_F : X = (1 / g) • F + (-e / g) • Y := by
        dsimp only [F]; rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul]
        have : (1 / g) * e + (-e / g) = 0 := by field_simp [hg_pos.ne']; ring
        rw [add_assoc, ← add_smul, this, zero_smul, add_zero]
      have hZ_F : Z = P + X := by dsimp only [P, Z, X]; module
      rw [hZ_F, hX_F]
      have hc1 : (-a + c + h - k) * (1 / g) = -(m - 1 + 1 / g) := by
        dsimp only [m, g]; field_simp [hg_pos.ne']; ring
      have hc2 : (-a + h) * (-e / g) + b - (-c + k) * (-e / g) + e = 1 - δ + e / g := by
        dsimp only [δ, m, g]; field_simp [hg_pos.ne']; ring
      dsimp only [F]
      calc (-a) • ((1 / g) • (g • X + e • Y) + (-e / g) • Y) + b • Y +
            h • (P + ((1 / g) • (g • X + e • Y) + (-e / g) • Y)) -
            ((-c) • ((1 / g) • (g • X + e • Y) + (-e / g) • Y) + (-e) • Y +
              k • (P + ((1 / g) • (g • X + e • Y) + (-e / g) • Y)))
          = (h - k) • P + ((-a + c + h - k) * (1 / g)) • (g • X + e • Y) +
              ((-a + h) * (-e / g) + b - (-c + k) * (-e / g) + e) • Y := by module
        _ = (h - k) • P + (-(m - 1 + 1 / g)) • (g • X + e • Y) + (1 - δ + e / g) • Y := by
            rw [hc1, hc2]
    have heval : ⟪x 0 - x 2, P⟫ = ((h - k) * pn - (m - 1 + 1 / g) * dn + (1 - δ + e / g) * w) * YY := by
      rw [eOA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, hPP_eq, hFP_eq, hYP_eq]; ring
    rw [heval] at hOAP_raw
    have : 0 ≤ (h - k) * pn - (m - 1 + 1 / g) * dn + (1 - δ + e / g) * w := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    linarith
  have hEP_sc : m / h * Dn + (m / h * x_ - w + δ / h) * w ≤ Ln := by
    have eO : x 0 - x 1 = h • H_v + (-m) • B + (b + m * e + h * w - m * x_) • Y := by
      have eO' : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
        dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eO', hX_BH, hZ_BH]
      have h1' : (-a + h) * (1 / g) = -m := by dsimp only [m, g]; field_simp [hg_pos.ne']; ring
      have h2' : -a * nu + b + h * v = b + m * e + h * w - m * x_ := by
        dsimp only [m, w, x_, g]; field_simp [hg_pos.ne']; ring
      calc (-a) • ((1 / g) • B + nu • Y) + b • Y + h • (H_v + (1 / g) • B + v • Y)
          = h • H_v + ((-a + h) * (1 / g)) • B + (-a * nu + b + h * v) • Y := by module
        _ = h • H_v + (-m) • B + (b + m * e + h * w - m * x_) • Y := by rw [h1', h2']
    have heval : ⟪x 0 - x 5, P⟫ =
        (h * Ln - m * Dn - (m * x_ - h * w + δ) * w) * YY := by
      have hsub : x 0 - x 5 = (x 0 - x 1) - Y := by dsimp only [Y]; module
      rw [hsub, inner_sub_left, eO, hH_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hHH_eq, hHB_eq, hBH_eq, hHY, hBY, hYH, hYB, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [δ]; ring
    rw [heval] at hEP_raw
    have hnn : 0 ≤ h * Ln - m * Dn - (m * x_ - h * w + δ) * w := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    have := div_le_div_of_nonneg_right (show m * Dn + (m * x_ - h * w + δ) * w ≤ h * Ln by linarith) hh_pos.le
    calc m / h * Dn + (m / h * x_ - w + δ / h) * w
        = (m * Dn + (m * x_ - h * w + δ) * w) / h := by field_simp [hh_pos.ne']
      _ ≤ h * Ln / h := this
      _ = Ln := by field_simp [hh_pos.ne']
  have hZV_sc : Ln ≤ m / h * Dn + (m / h * Nn - Dn) / g := by
    set z_v := ⟪x 0 - x 1, Y⟫ / YY
    have eV : (1 / h) • ((x 0 - x 1) - z_v • Y) = H_v + (-(m / h)) • B := by
      have eO : x 0 - x 1 = h • H_v + (-m) • B + (b + m * e + h * w - m * x_) • Y := by
        have eO' : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
          dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [eO', hX_BH, hZ_BH]
        have h1' : (-a + h) * (1 / g) = -m := by dsimp only [m, g]; field_simp [hg_pos.ne']; ring
        have h2' : -a * nu + b + h * v = b + m * e + h * w - m * x_ := by
          dsimp only [m, w, x_, g]; field_simp [hg_pos.ne']; ring
        calc (-a) • ((1 / g) • B + nu • Y) + b • Y + h • (H_v + (1 / g) • B + v • Y)
            = h • H_v + ((-a + h) * (1 / g)) • B + (-a * nu + b + h * v) • Y := by module
          _ = h • H_v + (-m) • B + (b + m * e + h * w - m * x_) • Y := by rw [h1', h2']
      have hz_eq : z_v = b + m * e + h * w - m * x_ := by
        dsimp only [z_v]; rw [eO, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          hHY, hBY, show ⟪Y, Y⟫ = YY from rfl]; field_simp [hYY_ne]; ring
      rw [eO, hz_eq]
      calc (1 / h) • (h • H_v + (-m) • B + (b + m * e + h * w - m * x_) • Y -
              (b + m * e + h * w - m * x_) • Y)
          = (1 / h) • (h • H_v + (-m) • B) := by module
        _ = ((1 / h) * h) • H_v + ((1 / h) * (-m)) • B := by module
        _ = H_v + (-(m / h)) • B := by
            rw [one_div_mul_cancel hh_pos.ne', one_smul]
            congr 1; congr 1; ring
    have heval : ⟪Z, (1 / h) • ((x 0 - x 1) - z_v • Y)⟫ =
        (Ln - m / h * Dn - (m / h * Nn - Dn) / g) * YY := by
      rw [eV, hZ_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hHH_eq, hHB_eq, hBH_eq, hBB_eq, hHY, hBY, hYH, hYB]
      field_simp [hg_pos.ne']; ring
    rw [heval] at hZV_raw
    have : Ln - m / h * Dn - (m / h * Nn - Dn) / g ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    linarith
  have hAX_sc : nu ≤ 0 →
      k * Dn - (1 - 1 / g) * Nn + (x_ - e) * (k * w - (1 - 1 / g) * x_ - e / g) ≤ 0 := by
    intro hnu
    have hraw := hAXb_raw (by rw [hXY_eq]; exact mul_nonpos_of_nonpos_of_nonneg hnu hYY_pos.le)
    have eA : x 2 - x 1 = k • H_v + (-1 + 1 / g) • B + (k * w - (1 - 1 / g) * x_ - e / g) • Y := by
      have eA' : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
        dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eA', hX_BH, hZ_BH]
      have h1' : (-c + k) * (1 / g) = -1 + 1 / g := by dsimp only [g]; field_simp [hg_pos.ne']; ring
      have h2' : -c * nu + (-e) + k * v = k * w - (1 - 1 / g) * x_ - e / g := by
        dsimp only [w, x_, g]; field_simp [hg_pos.ne']; ring
      calc (-c) • ((1 / g) • B + nu • Y) + (-e) • Y + k • (H_v + (1 / g) • B + v • Y)
          = k • H_v + ((-c + k) * (1 / g)) • B + (-c * nu + (-e) + k * v) • Y := by module
        _ = k • H_v + (-1 + 1 / g) • B + (k * w - (1 - 1 / g) * x_ - e / g) • Y := by rw [h1', h2']
    have heval : ⟪x 2 - x 1, X⟫ =
        (k * Dn - (1 - 1 / g) * Nn + (x_ - e) * (k * w - (1 - 1 / g) * x_ - e / g)) * YY / g := by
      rw [eA, hX_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hHB_eq, hBH_eq, hBB_eq, hHY, hBY, hYH, hYB, show ⟪Y, Y⟫ = YY from rfl]
      dsimp only [x_]; field_simp [hg_pos.ne']; ring
    rw [heval] at hraw
    have hpos : 0 < YY / g := div_pos hYY_pos hg_pos
    by_contra hc; push Not at hc
    have hgt : 0 < (k * Dn - (1 - 1 / g) * Nn + (x_ - e) * (k * w - (1 - 1 / g) * x_ - e / g)) * (YY / g) :=
      mul_pos hc hpos
    rw [← mul_div_assoc] at hgt
    linarith
  have hfar_lt : k < 1 → nn ≤ (2 * k - 1) * dn + k * (1 - k) * pn := by
    intro hk1
    have hraw := hflt_raw hk1
    have eAX : x 2 - x 4 = k • P - F := by
      have eA' : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
        dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have hsub : x 2 - x 4 = (x 2 - x 1) - X := by dsimp only [X]; module
      rw [hsub, eA']; dsimp only [P, F, g, Z, X]; module
    have eAZ : x 2 - x 3 = (k - 1) • P - F := by
      have hsub : x 2 - x 3 = (x 2 - x 4) - P := by dsimp only [P]; module
      rw [hsub, eAX]; module
    have heval : ⟪x 2 - x 4, x 2 - x 3⟫ = (nn - (2 * k - 1) * dn - k * (1 - k) * pn) * YY := by
      rw [eAX, eAZ]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hPF_eq, hPP_eq, hFP_eq, hFF_eq]; ring
    rw [heval] at hraw
    have : nn - (2 * k - 1) * dn - k * (1 - k) * pn ≤ 0 := by
      by_contra hc; push Not at hc; linarith [mul_pos hc hYY_pos]
    linarith
  have hfar_ge : 1 ≤ k → nn ≤ k * dn := by
    intro hkge
    have hraw := hfge_raw hkge
    rw [show ⟪F, F⟫ = nn * YY from hFF_eq, show ⟪F, P⟫ = dn * YY from hFP_eq] at hraw
    by_contra hc; push Not at hc; linarith [mul_lt_mul_of_pos_right hc hYY_pos]
  have hNn_nn : 0 ≤ Nn := div_nonneg real_inner_self_nonneg hYY_pos.le
  -- Call scalar_est (5)–(9)
  obtain ⟨hw_pos, hx_pos, hnu_neg, hw_ub, hx_ub, hD_lb, hd_ub, hL_ge, hL_ub,
          hN_le, hD_le_N, hN_ub, hD_pos, hN_pos, hL_pos, hp_pos⟩ :=
    scalar_est hBox rfl rfl hn_def hd_def hp_def hYT_sc hUY_sc hv_le hCP_sc hOAP_sc
      hEP_sc hZV_sc hAX_sc hfar_lt hfar_ge hNn_nn
  -- Cauchy-Schwarz D^2 ≤ N * L from ⟪H_v - (Dn/Nn)•B, H_v - (Dn/Nn)•B⟫ ≥ 0
  have hCS : Dn ^ 2 ≤ Nn * Ln := by
    have hnn_vec : 0 ≤ ⟪H_v - (Dn / Nn) • B, H_v - (Dn / Nn) • B⟫ := real_inner_self_nonneg
    have hexp : ⟪H_v - (Dn / Nn) • B, H_v - (Dn / Nn) • B⟫ = (Ln - Dn ^ 2 / Nn) * YY := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hHB_eq, hHH_eq, hBH_eq, hBB_eq]
      field_simp [hN_pos.ne']; ring
    rw [hexp] at hnn_vec
    have : 0 ≤ Ln - Dn ^ 2 / Nn := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hYY_pos]
    rw [sub_nonneg, div_le_iff₀ hN_pos] at this; linarith
  -- Call inner_bounds (10)–(11)
  obtain ⟨hIO, hI1, hIA, hIZ, hIX, hIY, hIR, hQ_lt⟩ :=
    inner_bounds hBox rfl rfl hp_def hYT_sc hUY_sc hv_le hw_pos hx_pos hnu_neg hw_ub hx_ub
      hL_ge hL_ub hN_le hD_le_N hD_pos hN_pos hL_pos hp_pos hCS
  -- Call outer_bounds (12)–(13)
  have hq_def : qn = w - (dn - e * w) / g := by
    have hXP : ⟪X, P⟫ = (dn - e * w) * YY / g := by
      have hFP_raw : ⟪F, P⟫ = g * ⟪X, P⟫ + e * w * YY := by
        dsimp only [F]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hYP_eq]; ring
      rw [hFP_eq] at hFP_raw; field_simp [hg_pos.ne']; linarith
    dsimp only [qn]; rw [inner_sub_left, hYP_eq, hXP]
    field_simp [hYY_ne, hg_pos.ne']
  have hd_gt : (920 : ℝ) / 1000 * w < dn := by
    rw [hd_def]; linarith only [hD_lb, mul_pos hx_pos hw_pos]
  have hp_lb : (170 : ℝ) / 100 * ((920 : ℝ) / 1000 * w) < pn := by
    rw [hp_def]; linarith only [hL_ge, hD_lb, sq_nonneg w]
  obtain ⟨hqn_pos, hqn_lt, -, hgap_outer⟩ :=
    outer_bounds hw_pos hw_ub hd_gt hd_ub hp_lb hN_ub hN_pos hg30
      (by linarith only [he_lo]) he_hi hq_def hnu_neg le_rfl
  -- Convert outer gap to normalized form w_fac * ρ_lo + μ_fac * √Nn < ρ_lo
  have hgap_norm : (765 : ℝ) / 1000 * ((98 : ℝ) / 100) + (127 : ℝ) / 100 * √Nn < (98 : ℝ) / 100 := by
    have hsp : 0 < √pn := Real.sqrt_pos.2 hp_pos
    have hnum : (127 : ℝ) / 100 * √Nn < (235 : ℝ) / 1000 * ((98 : ℝ) / 100) := by
      have hsr : √Nn < (17 : ℝ) / 100 := by
        rw [show (17 : ℝ) / 100 = √(((17 : ℝ) / 100) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt hN_pos.le hN_ub
      have : (127 : ℝ) / 100 * ((17 : ℝ) / 100) < (235 : ℝ) / 1000 * ((98 : ℝ) / 100) := by norm_num
      nlinarith only [hsr, this]
    linarith only [hnum]
  have hρ_lo_le : (98 : ℝ) / 100 ≤ 1 - nu - qn * w / pn := by
    have hqw : qn * w / pn < (195 : ℝ) / 10000 / ((170 : ℝ) / 100 * ((920 : ℝ) / 1000)) := by
      rw [div_lt_iff₀ hp_pos]
      have hq_le_w : qn ≤ w := by
        have hde_pos : 0 < dn - e * w := by nlinarith only [hd_gt, he_hi, hw_pos]
        have : 0 < (dn - e * w) / g := div_pos hde_pos hg_pos
        linarith only [hq_def, this]
      have h1' : qn * w ≤ w ^ 2 := by nlinarith only [hq_le_w, hw_pos]
      have h2' : w ^ 2 < (195 : ℝ) / 10000 * w := by nlinarith only [hw_ub, hw_pos]
      nlinarith only [h1', h2', hp_lb, hw_pos]
    have hnum : (98 : ℝ) / 100 < 1 - (195 : ℝ) / 10000 / ((170 : ℝ) / 100 * ((920 : ℝ) / 1000)) := by norm_num
    linarith only [hnu_neg, hqw, hnum]
  -- Call boxApplies_of_gram → isRupert_of_boxApplies → contradiction with IsNopert
  have hBA : BoxApplies (univ.image x) :=
    boxApplies_of_gram N LtN hh_pos.le hh_hi hk_pos hg_pos
      (sh := (119 : ℝ) / 100) (I_lo := -(8 : ℝ) / 100)
      (μ_fac := (127 : ℝ) / 100) (w_fac := (765 : ℝ) / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hYY_pos hN_pos hp_pos
      hIO hI1 hIA hIZ hIX hIY hIR hQ_lt.le hqn_pos hqn_lt
      ((98 : ℝ) / 100) (by norm_num) hρ_lo_le hgap_norm
  exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hBA)

end Minimality.H29.WallBox
