module

public import MathlibSubset
public import Minimality.Type29.WallA64
public import Minimality.Type29.WallAK
public import Minimality.Type29.Transport
public import Minimality.Type29.NeedleClose

/-!
# Type 29: Finite cutoff `a < 28` (`WallA28N`)

Improves the cutoff `a < 64` of `WallA64` to **`a < 28`** on BOTH sides
of `k = 1`, with NO fitted box and NO hypothesis on `R`, using the fixed tilt
`λ₀ = 1 + ε` and the additional row `A.Cc ≥ 0` (`CoreRowsN` conj. 7).

The steps:
1. The scalar rate lemmas (`a28_scale`, `a28_rate_lt`, `a28_rate_ge`).
2. `wallA28_ofT`, with `WallA64.a64_basic` and `NeedleMotion.a28_needle_motion`.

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

namespace Minimality.H29.WallA28

/-! ## Step 1: Scalar scale and rate lemmas -/

/-- **`a28_scale`**: for `28 ≤ a`, forces
    `ε < 0.079`, `r - h < 1.12`, `r < 2.12`, `δ < 0.089`, `D > 0.893 w`,
    `z - v > 0.835`, `z - v ≥ (a - 1 - ε) w`, and `(a - 1 - ε)(1 - δ) ≥ (24.5 / 28) a`. -/
private theorem a28_scale {a b h c e k s t nu v w x_ D : ℝ}
    (ha28 : 28 ≤ a) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs1 : 1 < s)
    (hδ_nn : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))))
    (hE_pos : 0 < e / ((1 + c - k) / (s - 1)))
    (hE_lt1 : e / ((1 + c - k) / (s - 1)) < 1)
    (hw_def : w = v - nu) (hx_def : x_ = (s - 1) * nu + e / ((1 + c - k) / (s - 1)))
    (hUY_raw : s * nu + t ≤ v)
    (hE01 : (1 - t) * a ≤ s * (b + h))
    (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a) (hv_ub : v ≤ b / a)
    (hx_le_w : x_ ≤ w)
    (hD_lb_ex : (1 - v) * w / (1 + 1 / (s - 1)) ≤ D)
    (hYT : w ≤ (a - h) / (s - 1) / h * x_)
    (hδ_ub : 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))) ≤
      1 / (s - 1) * ((a - h) / (s - 1) - h))
    (hz_le1 : 1 - (1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1)))) -
      (a - h) / (s - 1) * x_ + h * w ≤ 1)
    (hR1 : 1 < (a - h) / (s - 1) / h) :
    let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let r := (a - h) * ε; let E := e / u
    let δ := 1 - b - r * E; let z := 1 - δ - r * x_ + h * w
    r - h ≤ (1 + ε) * z / (1 - v) ∧
    ε < (79 : ℝ) / 1000 ∧
    r - h < (112 : ℝ) / 100 ∧
    r < (212 : ℝ) / 100 ∧
    δ < (89 : ℝ) / 1000 ∧
    (893 : ℝ) / 1000 * w < D ∧
    (83 : ℝ) / 100 < z - v ∧
    (a - 1 - ε) * w ≤ z - v ∧
    (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ) ∧
    v ≤ 1 / a ∧
    w ≤ 1 / a ∧
    b ≤ 1 ∧
    z ≤ 1 - δ := by
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set r := (a - h) * ε; set E := e / u
  set δ := 1 - b - r * E; set z := 1 - δ - r * x_ + h * w
  have ha_pos : 0 < a := by linarith only [ha28]
  have hs_pos : 0 < s := by linarith only [hs1]
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hε_pos : 0 < ε := div_pos one_pos hs1_pos
  have hr_eq : (a - h) / (s - 1) = r := by dsimp only [r, ε]; ring
  have hu_eq : g / (s - 1) = u := by dsimp only [u, ε]; ring
  have hE_eq : e / ((1 + c - k) / (s - 1)) = E := by
    show e / (g / (s - 1)) = e / u; rw [hu_eq]
  have hδ_eq : 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))) = δ := by
    dsimp only [δ]; rw [hr_eq, hE_eq]
  have hδ_nn' : 0 ≤ δ := hδ_eq ▸ hδ_nn
  have hE_pos' : 0 < E := hE_eq ▸ hE_pos
  have hE_lt1' : E < 1 := hE_eq ▸ hE_lt1
  have hδ_ub' : δ ≤ ε * (r - h) := by rw [← hδ_eq, ← hr_eq]; exact hδ_ub
  have hz_le1' : z ≤ 1 := by dsimp only [z]; rw [← hδ_eq, ← hr_eq]; exact hz_le1
  have hR_eq : (a - h) / (s - 1) / h = r / h := by rw [hr_eq]
  have hR1' : 1 < r / h := hR_eq ▸ hR1
  have hr_pos : 0 < r := by
    have : h < r := (one_lt_div hh).mp hR1'; linarith only [hh, this]
  have hb_le1 : b ≤ 1 := by nlinarith only [hδ_nn', hr_pos, hE_pos']
  have hv_ub_a : v ≤ 1 / a := le_trans hv_ub (div_le_div_of_nonneg_right hb_le1 ha_pos.le)
  have hv_28 : v ≤ (1 : ℝ) / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) ha28)
  have hw_28 : w ≤ (1 : ℝ) / 28 := le_trans hw_ub (one_div_le_one_div_of_le (by norm_num) ha28)
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
  have hx_def' : x_ = (s - 1) * nu + E := by rwa [hE_eq] at hx_def
  have hz_eq : z = b - a * nu + h * v := by
    have hrx : r * x_ = (a - h) * nu + r * E := by
      dsimp only [r, ε]; rw [hx_def']; field_simp [hs1_pos.ne']
    dsimp only [z, δ]; rw [hw_def]; linarith only [hrx]
  have hz_le_1d : z ≤ 1 - δ := by
    have h1 : h * w - r * x_ ≤ 0 := by
      have hYT' : w ≤ r / h * x_ := by rwa [hR_eq] at hYT
      have : r = h * (r / h) := by field_simp [hh.ne']
      rw [this]; nlinarith only [hYT', hh]
    dsimp only [z]; linarith only [h1]
  have hE01' : a * (1 - v) ≤ s * (z + h * (1 - v)) := by
    have h1 : a * (1 - v) ≤ a * (1 - t) - s * a * nu := by nlinarith only [hUY_raw, ha_pos]
    have h2 : a * (1 - t) ≤ s * (b + h) := by linarith only [hE01]
    have h3 : s * (b + h - a * nu) = s * (z + h * (1 - v)) := by rw [hz_eq]; ring
    linarith only [h1, h2, h3]
  have hr_h : r - h ≤ (1 + ε) * z / (1 - v) := by
    rw [le_div_iff₀ h1mv_pos]
    have h1 : r - h = (a - s * h) / (s - 1) := by dsimp only [r, ε]; field_simp [hs1_pos.ne']; ring
    have h2 : 1 + ε = s / (s - 1) := by dsimp only [ε]; field_simp [hs1_pos.ne']; ring
    rw [h1, h2]
    have h3 : (a - s * h) * (1 - v) ≤ s * z := by linarith only [hE01']
    calc (a - s * h) / (s - 1) * (1 - v)
        = ((a - s * h) * (1 - v)) / (s - 1) := by ring
      _ ≤ (s * z) / (s - 1) := div_le_div_of_nonneg_right h3 hs1_pos.le
      _ = s / (s - 1) * z := by ring
  have hs_lb : 28 * ((27 : ℝ) / 28) ≤ s * (1 + (27 : ℝ) / 28) := by
    have hz_1 : z + h * (1 - v) ≤ 1 + (1 - v) := by nlinarith only [hz_le1', hh1, h1mv_pos]
    have h2 : s * (z + h * (1 - v)) ≤ s * (1 + (1 - v)) := mul_le_mul_of_nonneg_left hz_1 hs_pos.le
    have h3 : 28 * (1 - v) ≤ s * (1 + (1 - v)) := by
      have := mul_le_mul_of_nonneg_right ha28 h1mv_pos.le; linarith only [hE01', h2, this]
    have : (27 : ℝ) / 28 ≤ 1 - v := by linarith only [hv_28]
    nlinarith only [h3, this, hs_pos]
  have hε_lt : ε < (79 : ℝ) / 1000 := by
    dsimp only [ε]; rw [div_lt_div_iff₀ hs1_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith only [hs_lb]
  have hrh_lt : r - h < (112 : ℝ) / 100 := by
    have h1 : (1 + ε) * z / (1 - v) < (112 : ℝ) / 100 := by
      rw [div_lt_iff₀ h1mv_pos]
      have hzε : (1 + ε) * z ≤ 1 + ε := by nlinarith only [hz_le1', hε_pos]
      linarith only [hzε, hε_lt, hv_28]
    linarith only [hr_h, h1]
  have hr_lt : r < (212 : ℝ) / 100 := by linarith only [hrh_lt, hh1]
  have hδ_lt : δ < (89 : ℝ) / 1000 := by
    have : 0 < r - h := by have : h < r := (one_lt_div hh).mp hR1'; linarith only [this]
    nlinarith only [hδ_ub', hrh_lt, hε_lt, hε_pos, this]
  have hD_lb : (893 : ℝ) / 1000 * w < D := by
    have h1 : (893 : ℝ) / 1000 < (1 - v) / (1 + ε) := by
      rw [lt_div_iff₀ (by linarith only [hε_pos])]
      linarith only [hv_28, hε_lt]
    have h2 : (1 - v) / (1 + ε) * w = (1 - v) * w / (1 + ε) := by ring
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right h1 hw_pos, h2]) hD_lb_ex
  have hv_le_1εw : v ≤ (1 + ε) * w := by
    have hnu_eq : nu = ε * (x_ - E) := by dsimp only [ε]; rw [hx_def']; field_simp [hs1_pos.ne']; ring
    have hv_eq : v = w + ε * (x_ - E) := by rw [hw_def, hnu_eq]; ring
    rw [hv_eq]; nlinarith only [hε_pos, hE_pos', hx_le_w]
  have hzv_gt : (83 : ℝ) / 100 < z - v := by
    have h1 : z - v ≥ 1 - δ - (r - h + 1 + ε) * w := by
      have : r * x_ ≤ r * w := mul_le_mul_of_nonneg_left hx_le_w hr_pos.le
      dsimp only [z]; linarith only [this, hv_le_1εw]
    have h2 : (r - h + 1 + ε) * w ≤ ((112 : ℝ) / 100 + 1 + (79 : ℝ) / 1000) * ((1 : ℝ) / 28) := by
      have : 0 < r - h := by have : h < r := (one_lt_div hh).mp hR1'; linarith only [this]
      nlinarith only [hrh_lt, hε_lt, hw_28, hw_pos, this]
    linarith only [h1, h2, hδ_lt]
  have hz_ge_aw : a * w ≤ z := by
    have h1 : z = b - (a - h) * v + a * w := by
      have hrx : r * x_ = (a - h) * nu + r * E := by
        dsimp only [r, ε]; rw [hx_def']; field_simp [hs1_pos.ne']
      dsimp only [z, δ]; rw [hw_def]; linarith only [hrx]
    have h2 : 0 ≤ b - (a - h) * v := by
      have : (a - h) * v ≤ (a - h) * (b / a) := mul_le_mul_of_nonneg_left hv_ub (by
        have : 0 < a - h := pos_of_mul_pos_left hr_pos hε_pos.le; linarith)
      have heq : b - (a - h) * (b / a) = h * (b / a) := by field_simp [ha_pos.ne']; ring
      have : 0 < h * (b / a) := mul_pos hh (div_pos hb ha_pos)
      linarith only [‹(a - h) * v ≤ (a - h) * (b / a)›, heq, this]
    linarith only [h1, h2]
  have hzv_ge_aw : (a - 1 - ε) * w ≤ z - v := by linarith only [hz_ge_aw, hv_le_1εw]
  have hdenom : (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ) := by
    have h1 : (1 - (1 + ε) / a) ≥ 1 - ((1 + (79 : ℝ) / 1000) / 28) := by
      have : (1 + ε) / a ≤ (1 + (79 : ℝ) / 1000) / 28 := by
        rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28)]
        linarith only [ha28, hε_lt, hε_pos]
      linarith only [this]
    have h2 : (1 - (1 + ε) / a) * (1 - δ) * a = (a - 1 - ε) * (1 - δ) := by field_simp [ha_pos.ne']; ring
    rw [← h2]
    have h3 : (245 : ℝ) / 280 ≤ (1 - (1 + ε) / a) * (1 - δ) := by
      nlinarith only [h1, hδ_lt, hδ_nn']
    exact mul_le_mul_of_nonneg_right h3 ha_pos.le
  exact ⟨hr_h, hε_lt, hrh_lt, hr_lt, hδ_lt, hD_lb, hzv_gt, hzv_ge_aw, hdenom, hv_ub_a, hw_ub, hb_le1, hz_le_1d⟩

/-- **`a28_delta_improved`**: sharp `δ ≤ ε (r - h)` from `(O - Y).P ≥ 0`, `Z.V ≤ 0`, `N ≤ w`. -/
private lemma a28_delta_improved {h r R ε δ w x_ N D L : ℝ}
    (hh : 0 < h) (hR1 : 1 < R) (hr_eq : r = h * R) (hε_pos : 0 < ε)
    (hw_pos : 0 < w) (hN_le_w : N ≤ w) (hN_le_D : N ≤ D) (hRx : w ≤ R * x_)
    (hEP : R * D + (R * x_ - w + δ / h) * w ≤ L)
    (hZV : L ≤ (R - ε) * D + R * ε * N) :
    δ ≤ ε * (r - h) := by
  have h1 : (δ / h) * w ≤ ε * (R * N - D) := by nlinarith only [hEP, hZV, hRx, hw_pos]
  have h2 : R * N - D ≤ (R - 1) * N := by linarith only [hN_le_D]
  have h3 : (R - 1) * N ≤ (R - 1) * w := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR1])
  have h4 : (δ / h) * w ≤ (ε * (R - 1)) * w := by nlinarith only [h1, h2, h3, hε_pos]
  have h5 : δ / h ≤ ε * (R - 1) := le_of_mul_le_mul_right h4 hw_pos
  have h6 : h * (δ / h) ≤ h * (ε * (R - 1)) := mul_le_mul_of_nonneg_left h5 hh.le
  rw [mul_div_cancel₀ _ hh.ne'] at h6
  have hr : h * (ε * (R - 1)) = ε * (r - h) := by rw [hr_eq]; ring
  linarith only [h6, hr]

/-- **`a28_rate_lt`**: on `k < 1` at `28 ≤ a`,
    `k R - C < 1.21`, `R < 3.26`, and `0.884 < k`. -/
private theorem a28_rate_lt {a h r R C k ε δ v w N D : ℝ}
    (ha28 : 28 ≤ a) (hh : 0 < h) (hh1 : h ≤ 1) (hk : 0 < k) (hk1 : k < 1)
    (hR1 : 1 < R) (hr_eq : r = h * R) (hr_def : r = (a - h) * ε) (hCr : C < r)
    (hε_pos : 0 < ε) (hε_lt : ε < (79 : ℝ) / 1000)
    (hv_28 : v ≤ (1 : ℝ) / 28) (hrh_lt : r - h < (112 : ℝ) / 100)
    (hdenom : (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ))
    (hw_pos : 0 < w) (hN_nn : 0 ≤ N) (hN_le_w : N ≤ w) (hD_nn : 0 ≤ D) (hD_le_RN : D ≤ R * N)
    (hD_Ckw : D ≤ (C / k + 1) * w)
    (hOA_bd : (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε)
    (hW18_base : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤
      a * ε * (k - h) * ((r + ε) * N + (1 - h) * D)) :
    k * R - C < (121 : ℝ) / 100 ∧ R < (326 : ℝ) / 100 ∧ (884 : ℝ) / 1000 < k := by
  have ha_pos : 0 < a := by linarith only [ha28]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
  have h1ε_pos : 0 < 1 + ε := by linarith only [hε_pos]
  have hkR_C : k * R - C < (121 : ℝ) / 100 := by
    have h1 : (1 + ε) ^ 2 / (1 - v) < (121 : ℝ) / 100 := by
      rw [div_lt_iff₀ h1mv_pos]; nlinarith only [hε_pos, hε_lt, hv_28]
    have h2 : k * R - C ≤ (1 + ε) ^ 2 / (1 - v) := by
      rw [le_div_iff₀ h1mv_pos]
      have := mul_le_mul_of_nonneg_right hOA_bd h1ε_pos.le
      have heq : (k * R - C) * ((1 - v) / (1 + ε)) * (1 + ε) = (k * R - C) * (1 - v) := by
        field_simp [h1ε_pos.ne']
      linarith only [this, heq]
    linarith only [h1, h2]
  have hr_pos : 0 < r := by nlinarith only [hr_eq, hh, hR1]
  have hε_le_r27 : ε ≤ r / 27 := by
    have : 27 * ε ≤ (a - h) * ε := mul_le_mul_of_nonneg_right (by linarith only [ha28, hh1]) hε_pos.le
    linarith only [this, hr_def]
  have hB0_nn : 0 ≤ 1 - h := by linarith only [hh1]
  have hdenom245 : (245 : ℝ) / 10 ≤ (a - 1 - ε) * (1 - δ) := by
    linarith only [hdenom, ha28]
  -- (17): n < 0.17, i.e., k > 0.83
  have hn_lt17 : 1 - k < (17 : ℝ) / 100 := by
    have hkh : k - h ≤ k * (1 - h) := by nlinarith only [hh, hk1]
    have hRHS : (r + ε) * N + (1 - h) * D ≤ (r + ε + (1 - h) * (C / k + 1)) * w := by
      have h1 := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hr_pos, hε_pos] : 0 ≤ r + ε)
      have h2 := mul_le_mul_of_nonneg_left hD_Ckw hB0_nn
      calc (r + ε) * N + (1 - h) * D ≤ (r + ε) * w + (1 - h) * ((C / k + 1) * w) := add_le_add h1 h2
        _ = (r + ε + (1 - h) * (C / k + 1)) * w := by ring
    have hRHS_nn : 0 ≤ (r + ε) * N + (1 - h) * D :=
      add_nonneg (mul_nonneg (by linarith only [hr_pos, hε_pos]) hN_nn) (mul_nonneg hB0_nn hD_nn)
    have h1 : (1 - k) * ((245 : ℝ) / 10) * w ≤
        a * ε * (k * (1 - h)) * ((r + ε + (1 - h) * (C / k + 1)) * w) := by
      have hA : (1 - k) * ((245 : ℝ) / 10) * w ≤ (1 - k) * (1 - δ) * (a - 1 - ε) * w := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdenom245 (by linarith only [hk1] : 0 ≤ 1 - k)) hw_pos.le
        linarith only [this]
      have hB : a * ε * (k - h) * ((r + ε) * N + (1 - h) * D) ≤
          a * ε * (k * (1 - h)) * ((r + ε + (1 - h) * (C / k + 1)) * w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkh (mul_pos ha_pos hε_pos).le) hRHS hRHS_nn
          (mul_nonneg (mul_pos ha_pos hε_pos).le (mul_nonneg hk.le hB0_nn))
      linarith only [hW18_base, hA, hB]
    have h2 : (1 - k) * ((245 : ℝ) / 10) ≤ a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k)) := by
      have hfac : k * (r + ε + (1 - h) * (C / k + 1)) = k * (r + ε) + (1 - h) * (C + k) := by
        field_simp [hk.ne']
      have h3 : ((1 - k) * ((245 : ℝ) / 10)) * w ≤
          (a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k))) * w := by
        calc _ = (1 - k) * ((245 : ℝ) / 10) * w := by ring
          _ ≤ a * ε * (k * (1 - h)) * ((r + ε + (1 - h) * (C / k + 1)) * w) := h1
          _ = (a * ε * (1 - h) * (k * (r + ε + (1 - h) * (C / k + 1)))) * w := by ring
          _ = _ := by rw [hfac]
      exact le_of_mul_le_mul_right h3 hw_pos
    have haε_ub : a * ε ≤ (120 : ℝ) / 100 + h := by
      have : a * ε = r + h * ε := by rw [hr_def]; ring
      rw [this]; nlinarith only [hrh_lt, hε_lt, hh1, hε_pos]
    have hbr : k * (r + ε) + (1 - h) * (C + k) ≤ (332 : ℝ) / 100 + h := by
      have h1' : k * (r + ε) ≤ r + ε := by nlinarith only [hk1, hr_pos, hε_pos]
      have h2' : (1 - h) * (C + k) ≤ (1 - h) * (r + 1) := by nlinarith only [hB0_nn, hCr, hk1]
      have h3' : (1 - h) * (r + 1) ≤ r + 1 - h := by nlinarith only [hh, hr_pos]
      linarith only [h1', h2', h3', hrh_lt, hε_lt]
    have hprod : a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k)) ≤
        ((120 : ℝ) / 100 + h) * (1 - h) * ((332 : ℝ) / 100 + h) := by
      have hA := mul_le_mul_of_nonneg_right haε_ub hB0_nn
      have hbr_nn : 0 ≤ (332 : ℝ) / 100 + h := by linarith only [hh]
      have h1' : a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k)) ≤
          a * ε * (1 - h) * ((332 : ℝ) / 100 + h) :=
        mul_le_mul_of_nonneg_left hbr (mul_nonneg (mul_pos ha_pos hε_pos).le hB0_nn)
      have h2' := mul_le_mul_of_nonneg_right hA hbr_nn
      linarith only [h1', h2']
    have hpoly : ((120 : ℝ) / 100 + h) * (1 - h) * ((332 : ℝ) / 100 + h) ≤ (41 : ℝ) / 10 := by
      nlinarith only [sq_nonneg (h - (1 : ℝ) / 10), hh, hh1]
    linarith only [h2, hprod, hpoly]
  have hk_gt83 : (83 : ℝ) / 100 < k := by linarith only [hn_lt17]
  -- Helper: R < 3.45
  have hR_345 : R < (345 : ℝ) / 100 := by
    by_cases hh46 : (46 : ℝ) / 100 ≤ h
    · have : R < 1 + (112 : ℝ) / 100 / h := by
        rw [show 1 + (112 : ℝ) / 100 / h = (h + (112 : ℝ) / 100) / h by field_simp [hh.ne'],
            lt_div_iff₀ hh]; linarith only [hrh_lt, hr_eq]
      have h2 : (112 : ℝ) / 100 / h ≤ (112 : ℝ) / 46 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 46)]; linarith only [hh46]
      linarith only [this, h2]
    · push Not at hh46
      have h1 : k * R < (158 : ℝ) / 100 + (121 : ℝ) / 100 := by linarith only [hkR_C, hCr, hrh_lt, hh46]
      nlinarith only [h1, hk_gt83, hR1]
  -- (18): iterate with D ≤ R * N
  have h18 : (1 - k) ≤ (r + ε) * (1 - h) * (R + ε) / ((245 : ℝ) / 10) := by
    have hRHS : (r + ε) * N + (1 - h) * D ≤ (r + ε + (1 - h) * R) * w := by
      have h1 := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hr_pos, hε_pos] : 0 ≤ r + ε)
      have h2 := mul_le_mul_of_nonneg_left (le_trans hD_le_RN (mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR1]))) hB0_nn
      calc (r + ε) * N + (1 - h) * D ≤ (r + ε) * w + (1 - h) * (R * w) := add_le_add h1 h2
        _ = (r + ε + (1 - h) * R) * w := by ring
    have hRHS_nn : 0 ≤ (r + ε) * N + (1 - h) * D :=
      add_nonneg (mul_nonneg (by linarith only [hr_pos, hε_pos]) hN_nn) (mul_nonneg hB0_nn hD_nn)
    have hkh : k - h ≤ 1 - h := by linarith only [hk1]
    have h1 : (1 - k) * ((245 : ℝ) / 10) * w ≤ a * ε * (1 - h) * ((r + ε + (1 - h) * R) * w) := by
      have hA : (1 - k) * ((245 : ℝ) / 10) * w ≤ (1 - k) * (1 - δ) * (a - 1 - ε) * w := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdenom245 (by linarith only [hk1] : 0 ≤ 1 - k)) hw_pos.le
        linarith only [this]
      have hB : a * ε * (k - h) * ((r + ε) * N + (1 - h) * D) ≤
          a * ε * (1 - h) * ((r + ε + (1 - h) * R) * w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkh (mul_pos ha_pos hε_pos).le) hRHS hRHS_nn
          (mul_nonneg (mul_pos ha_pos hε_pos).le hB0_nn)
      linarith only [hW18_base, hA, hB]
    have h2 : (1 - k) * ((245 : ℝ) / 10) ≤ a * ε * (1 - h) * (r + ε + (1 - h) * R) :=
      le_of_mul_le_mul_right (by linarith only [h1]) hw_pos
    have haε_le : a * ε ≤ r + ε := by
      have : a * ε = r + h * ε := by rw [hr_def]; ring
      rw [this]; nlinarith only [hh1, hε_pos]
    have h3 : r + ε + (1 - h) * R = R + ε := by rw [hr_eq]; ring
    rw [h3] at h2
    have h4 : a * ε * (1 - h) * (R + ε) ≤ (r + ε) * (1 - h) * (R + ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haε_le hB0_nn) (by linarith only [hR1, hε_pos])
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 245 / 10)).mpr (le_trans h2 h4)
  have hrε_1h : (r + ε) * (1 - h) ≤ (28 : ℝ) / 27 * R / 4 := by
    have h1 : h * (1 - h) ≤ 1 / 4 := by linarith only [sq_nonneg (h - 1 / 2)]
    have h2 : r * (1 - h) ≤ R / 4 := by rw [hr_eq]; nlinarith only [h1, hR1]
    have h3 : ε * (1 - h) ≤ r * (1 - h) / 27 := by
      have := mul_le_mul_of_nonneg_right hε_le_r27 hB0_nn
      have heq : r / 27 * (1 - h) = r * (1 - h) / 27 := by ring
      linarith only [this, heq]
    linarith only [h2, h3]
  have hk_gt87 : (87 : ℝ) / 100 < k := by
    have h1 : (1 - k) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) / ((245 : ℝ) / 10) := by
      have hnum : (r + ε) * (1 - h) * (R + ε) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) :=
        mul_le_mul hrε_1h (by linarith only [hε_lt]) (by linarith only [hR1, hε_pos]) (by linarith only [hR1])
      exact le_trans h18 (div_le_div_of_nonneg_right hnum (by norm_num))
    nlinarith only [h1, hR_345, hR1]
  have hR_326 : R < (326 : ℝ) / 100 := by
    by_cases hh5 : (5 : ℝ) / 10 ≤ h
    · have : R < 1 + (112 : ℝ) / 100 / h := by
        rw [show 1 + (112 : ℝ) / 100 / h = (h + (112 : ℝ) / 100) / h by field_simp [hh.ne'],
            lt_div_iff₀ hh]; linarith only [hrh_lt, hr_eq]
      have h2 : (112 : ℝ) / 100 / h ≤ (112 : ℝ) / 50 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 50)]; linarith only [hh5]
      linarith only [this, h2]
    · push Not at hh5
      have h1 : k * R < (162 : ℝ) / 100 + (121 : ℝ) / 100 := by linarith only [hkR_C, hCr, hrh_lt, hh5]
      nlinarith only [h1, hk_gt87, hR1]
  have hk_gt884 : (884 : ℝ) / 1000 < k := by
    have h1 : (1 - k) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) / ((245 : ℝ) / 10) := by
      have hnum : (r + ε) * (1 - h) * (R + ε) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) :=
        mul_le_mul hrε_1h (by linarith only [hε_lt]) (by linarith only [hR1, hε_pos]) (by linarith only [hR1])
      exact le_trans h18 (div_le_div_of_nonneg_right hnum (by norm_num))
    nlinarith only [h1, hR_326, hR1]
  exact ⟨hkR_C, hR_326, hk_gt884⟩

/-- **`a28_rate_ge`**: on `k ≥ 1` at `28 ≤ a`, `k < 1.038` and `R < 3.26`. -/
private theorem a28_rate_ge {a h r u k ε E δ : ℝ}
    (ha28 : 28 ≤ a) (hh : 0 < h) (hk1 : 1 ≤ k)
    (hε_pos : 0 < ε) (hε_lt : ε < (79 : ℝ) / 1000)
    (hE_pos : 0 < E) (hE_lt1 : E < 1) (hδ_nn : 0 ≤ δ)
    (hR1 : 1 < r / h) (hrh_lt : r - h < (112 : ℝ) / 100)
    (hkR_gt_u : u < k * (r / h)) (hkR_lt_u1 : k * (r / h) < u + 1)
    (hAK : a * (k - 1) < k * (1 - h))
    (hfar_wall : (k * (1 - δ) + h * ε * E) * (u - (k - 1) * (r / h)) ≤
      r * (1 - k * δ / h + ε * E)) :
    k < (1038 : ℝ) / 1000 ∧ r / h < (326 : ℝ) / 100 := by
  set R := r / h; set T := u - (k - 1) * R
  have hk_pos : 0 < k := by linarith only [hk1]
  have hr_pos : 0 < r := by have : h < r := (one_lt_div hh).mp hR1; linarith only [hh, this]
  have hk_lt : k < (1038 : ℝ) / 1000 := by
    have h1 : (a - 1) * k < a := by nlinarith only [hAK, hk_pos, hh]
    have h2 : (27 : ℝ) * k < 28 := by nlinarith only [h1, ha28, hk1]
    linarith only [h2]
  have hT_lt_R : T < R := by dsimp only [T]; linarith only [hkR_gt_u]
  have hR_m1_lt_T : R - 1 < T := by dsimp only [T]; linarith only [hkR_lt_u1]
  have hT_pos : 0 < T := lt_trans (by linarith only [hR1]) hR_m1_lt_T
  have hkT_le : k * T ≤ r * (1 + ε * E) := by
    have hδ_term : 0 ≤ k * δ * (R - T) := mul_nonneg (mul_nonneg hk_pos.le hδ_nn) (by linarith only [hT_lt_R])
    have hE_term : 0 ≤ h * ε * E * T := mul_nonneg (mul_nonneg (mul_pos hh hε_pos).le hE_pos.le) hT_pos.le
    have heq : r * (k * δ / h) = k * δ * R := by dsimp only [R]; ring
    have hrhs : r * (1 - k * δ / h + ε * E) = r * (1 + ε * E) - k * δ * R := by rw [← heq]; ring
    linarith only [hfar_wall, hrhs, hδ_term, hE_term]
  have hR_ub1 : R < 1 + r * (1 + ε) / k := by
    have h1 : r * (1 + ε * E) < r * (1 + ε) := mul_lt_mul_of_pos_left (by nlinarith only [hε_pos, hE_lt1]) hr_pos
    have h2 : k * (R - 1) < r * (1 + ε) := by nlinarith only [hkT_le, hR_m1_lt_T, hk_pos, h1]
    have h3 : R - 1 < r * (1 + ε) / k := (lt_div_iff₀ hk_pos).mpr (by linarith only [h2])
    linarith only [h3]
  have hR_lt : R < (326 : ℝ) / 100 := by
    by_cases hh5 : (5 : ℝ) / 10 ≤ h
    · have : R < 1 + (112 : ℝ) / 100 / h := by
        dsimp only [R]; rw [show 1 + (112 : ℝ) / 100 / h = (h + (112 : ℝ) / 100) / h by field_simp [hh.ne'],
            div_lt_div_iff_of_pos_right hh]; linarith only [hrh_lt]
      have h2 : (112 : ℝ) / 100 / h ≤ (112 : ℝ) / 50 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 50)]; linarith only [hh5]
      linarith only [this, h2]
    · push Not at hh5
      have hr162 : r < (162 : ℝ) / 100 := by linarith only [hrh_lt, hh5]
      have h1 : r * (1 + ε) / k ≤ r * (1 + ε) :=
        div_le_self (mul_nonneg hr_pos.le (by linarith only [hε_pos])) hk1
      have h2 : r * (1 + ε) < (162 : ℝ) / 100 * (1079 : ℝ) / 1000 := by
        nlinarith only [hr162, hε_lt, hr_pos, hε_pos]
      linarith only [hR_ub1, h1, h2]
  exact ⟨hk_lt, hR_lt⟩

/-! ## Step 2: `WallA28NT` and `wallA28_ofT` -/

private lemma of_lam18_lb {a b c e h k ε g u r E δ lam : ℝ} (hk1 : k < 1) (hε_pos : 0 < ε)
    (hg_pos : 0 < g) (hg : g = 1 + c - k) (hu : u = g * ε) (hr : r = (a - h) * ε)
    (hE : E = e / u) (hE_pos : 0 < E) (hden_pos : 0 < c * (1 - h) - a * (1 - k))
    (hlam : lam = (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)))
    (hδ : δ = 1 - b - r * E) :
    (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * (lam / ε - E) := by
  have h1' : lam / ε - E = (1 - k) * (b + (a + 1 - h) * ε * E) / (ε * (c * (1 - h) - a * (1 - k))) := by
    have hE' : e / (g * ε) = e / g / ε := by field_simp [hε_pos.ne', hg_pos.ne']
    have heqE : ε * E = e / g := by rw [hE, hu]; field_simp [hε_pos.ne', hg_pos.ne']
    rw [mul_assoc, heqE, hlam, hE, hu, hE']
    calc (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)) / ε - e / g / ε
        = ((b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)) - e / g) / ε := by ring
      _ = (g * (b * (1 - k) + e * (1 - h)) - e * (c * (1 - h) - a * (1 - k))) / (ε * g * (c * (1 - h) - a * (1 - k))) := by
          field_simp [hden_pos.ne', hg_pos.ne', hε_pos.ne']
          rw [sub_div, mul_div_cancel_right₀ _ (by linarith only [hden_pos])]
      _ = (1 - k) * (b + (a + 1 - h) * (e / g)) / (ε * (c * (1 - h) - a * (1 - k))) := by
          have hnum : g * (b * (1 - k) + e * (1 - h)) - e * (c * (1 - h) - a * (1 - k)) =
              (1 - k) * (g * b + (a + 1 - h) * e) := by rw [hg]; ring
          rw [hnum]; field_simp [hden_pos.ne', hg_pos.ne', hε_pos.ne']
  rw [h1', mul_div_cancel₀ _ (mul_pos hε_pos hden_pos).ne']
  have h2' : r * E ≤ (a + 1 - h) * ε * E := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only []) hε_pos.le) hE_pos.le
  rw [hδ]; exact mul_le_mul_of_nonneg_left (by linarith only [h2']) (by linarith only [hk1])

private lemma of_W18_base {a c h k ε r δ x_ w zv L Nn Dn : ℝ}
    (hden_pos : 0 < c * (1 - h) - a * (1 - k)) (h1 : h ≤ 1) (hk1 : k < 1) (ha : 0 < a)
    (hca : c < a) (hzv_nn : 0 ≤ zv) (hzv_ge_aw : (a - 1 - ε) * w ≤ zv)
    (hW18_full : (x_ + L) * zv ≤ (r + ε) * Nn + (1 - h) * Dn) (hx_pos : 0 < x_)
    (hlam18_lb : (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * L)
    (hε_pos : 0 < ε) (hδ1 : 0 ≤ 1 - δ) (hr_pos : 0 < r) (hNn : 0 ≤ Nn) (hDn : 0 ≤ Dn) :
    (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ a * ε * (k - h) * ((r + ε) * Nn + (1 - h) * Dn) := by
  have hden_ub : c * (1 - h) - a * (1 - k) < a * (k - h) := by
    have hB0_pos : 0 < 1 - h := by
      by_contra hc; push Not at hc
      have : h = 1 := le_antisymm h1 (by linarith only [hc])
      rw [this] at hden_pos; nlinarith only [ha, hk1, hden_pos]
    have := mul_lt_mul_of_pos_right hca hB0_pos; linarith only [this]
  have hdrop : L * zv ≤ (r + ε) * Nn + (1 - h) * Dn :=
    by linarith only [hW18_full, mul_nonneg hx_pos.le hzv_nn]
  have h1' : (1 - k) * (1 - δ) * zv ≤
      ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn) := by
    calc (1 - k) * (1 - δ) * zv
        ≤ ε * (c * (1 - h) - a * (1 - k)) * L * zv := mul_le_mul_of_nonneg_right hlam18_lb hzv_nn
      _ = ε * (c * (1 - h) - a * (1 - k)) * (L * zv) := by ring
      _ ≤ ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn) :=
          mul_le_mul_of_nonneg_left hdrop (mul_pos hε_pos hden_pos).le
  have h2' : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ (1 - k) * (1 - δ) * zv := by
    have hcoeff : 0 ≤ (1 - k) * (1 - δ) := mul_nonneg (by linarith only [hk1]) hδ1
    have := mul_le_mul_of_nonneg_left hzv_ge_aw hcoeff; linarith only [this]
  have h3' : 0 ≤ (r + ε) * Nn + (1 - h) * Dn :=
    add_nonneg (mul_nonneg (by linarith only [hr_pos, hε_pos]) hNn) (mul_nonneg (by linarith only [h1]) hDn)
  have h4' : ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn) ≤
      a * ε * (k - h) * ((r + ε) * Nn + (1 - h) * Dn) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hden_ub, hε_pos]) h3'
  linarith only [h1', h2', h4']

private lemma of_OA_bd {a c h k s ε g u r R C v δ x_ w E Dn Ln : ℝ}
    (hhk : h < k) (hw_pos : 0 < w) (hCr : C < r) (hx_pos : 0 < x_) (hε_pos : 0 < ε)
    (hE_lt1 : E < 1) (hδ_nn : 0 ≤ δ)
    (hRD_le_L : R * Dn ≤ Ln)
    (hOA_sc : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤
      ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w)
    (hh : 0 < h) (hg_pos : 0 < g) (hg : g = 1 + c - k) (hu : u = g * ε) (hr : r = (a - h) * ε)
    (hR : R = r / h) (hC : C = u - ε) (hs : ε = 1 / (s - 1)) (hK : h < k * a - h * c)
    (hD_lb_ex : (1 - v) * w / (1 + 1 / (s - 1)) ≤ Dn) :
    (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε := by
  rw [← hs] at hD_lb_ex
  have hzA_ub : (1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E) ≤ 1 + ε := by
    have hkw := mul_nonneg (sub_nonneg.mpr hhk.le) hw_pos.le
    have hrx := mul_nonneg (sub_nonneg.mpr hCr.le) hx_pos.le
    have hεE := mul_le_of_le_one_right hε_pos.le hE_lt1.le
    linarith only [hδ_nn, hkw, hrx, hεE]
  have hstep : (k * R - C) * Dn ≤ (1 + ε) * w := by
    have h1' : 0 ≤ (k - h) * (Ln - R * Dn) := mul_nonneg (by linarith only [hhk]) (by linarith only [hRD_le_L])
    have h2' := mul_le_mul_of_nonneg_right hzA_ub hw_pos.le
    linarith only [hOA_sc, h1', h2']
  have hkR_C : 0 ≤ k * R - C := by
    have hu_pos : 0 < u := by rw [hu]; exact mul_pos hg_pos hε_pos
    have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
      have hc : c = g + k - 1 := by linarith only [hg]
      rw [hR, hr, hu, hc]; field_simp [hh.ne', hε_pos.ne', hg_pos.ne']; ring
    have hu_lt_kR : u < k * R := by
      have hp1 : 0 < h * (g * (k * R / u - 1)) := by linarith only [hK, hK_eq]
      have hp2 : 0 < k * R / u - 1 := pos_of_mul_pos_right (pos_of_mul_pos_right hp1 hh.le) hg_pos.le
      exact (one_lt_div hu_pos).mp (by linarith only [hp2])
    rw [hC]; linarith only [hu_lt_kR, hε_pos]
  have hD_mul := mul_le_mul_of_nonneg_left hD_lb_ex hkR_C
  have heq : (k * R - C) * ((1 - v) * w / (1 + ε)) = (k * R - C) * ((1 - v) / (1 + ε)) * w := by ring
  exact le_of_mul_le_mul_right (by linarith only [hD_mul, hstep, heq]) hw_pos

/-- **`WallA28NT`**: on the main side, off ties, `-N.a0 < 28`. -/
def WallA28NT {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    -N.a0 < 28

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- The scalar inequalities of the `wall 28` configuration: ranges of `w`, `v`, `t`, the Gram
rows for `N`, `D`, `L`, and the sign conditions in `nu` (a block of `wallA28_ofT`). -/
private lemma a28w_scalar {x : Fin 7 → ℝ³} {N : NF29 x}
    (hYT_raw : ⟪x 5 - x 1, TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2⟫ ≤ 0)
    (hUY_raw : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫) (hEP_raw : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫)
    (hAXn_raw : ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0)
    (hAXp_raw : 0 ≤ ⟪x 4 - x 1, x 5 - x 1⟫ → 0 ≤ ⟪x 2 - x 1, ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) -
      ⟪x 5 - x 1, x 5 - x 1⟫ • (x 4 - x 1)⟫) (hAC_raw : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫)
    (hZV_raw : ⟪x 3 - x 1, (1 / N.h0) • (x 0 - x 1 - (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x
      1⟫) • (x 5 - x 1))⟫ ≤ 0)
    (hv_raw : -N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ N.b0 * ⟪x 5 - x 1, x 5 - x 1⟫)
    (hBC_raw : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0) :
    let a := -N.a0; let b := N.b0; let h := N.h0; let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t; let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let C := (c - k) * ε; let r := (a - h) * ε; let R := r / h; let E := e / u
    let δ := 1 - b - r * E; let J := t - E; let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let X := x 4 - x 1
    let Y_v := x 5 - x 1; let Z := x 3 - x 1; let P := x 3 - x 4; let nu := ⟪X, Y_v⟫ / YY
    let v := ⟪Z, Y_v⟫ / YY; let w := v - nu; let x_ := (s - 1) * nu + E; let F := g • X + e • Y_v
    let B_old := F - (g * nu + e) • Y_v; let H_v := P - w • Y_v
    let Nn := ⟪B_old, B_old⟫ / YY / u ^ 2; let Dn := ⟪B_old, H_v⟫ / YY / u
    let Ln := ⟪H_v, H_v⟫ / YY
    ∀ (hge : 28 ≤ a) (H : Cvx a b h c e k s t) (hs1_ne : s - 1 ≠ 0) (hε_pos : 0 < ε)
      (hg_pos : 0 < g) (hne_g : 1 + c - k ≠ 0) (hu_pos : 0 < u) (hE_eq_u : e / (g / (s - 1)) = E)
      (hYY_pos : 0 < YY) (hYY_ne : YY ≠ 0) (hCP_raw : ⟪x 5 - x 6, P⟫ ≤ 0) (hZY : ⟪Z, Y_v⟫ = v * YY)
      (hXY : ⟪X, Y_v⟫ = nu * YY) (hYZ : ⟪Y_v, Z⟫ = v * YY) (hYX : ⟪Y_v, X⟫ = nu * YY)
      (hBY : ⟪B_old, Y_v⟫ = 0) (hYB : ⟪Y_v, B_old⟫ = 0) (hHY : ⟪H_v, Y_v⟫ = 0)
      (hYH : ⟪Y_v, H_v⟫ = 0) (hBB : ⟪B_old, B_old⟫ = u ^ 2 * Nn * YY)
      (hBH : ⟪B_old, H_v⟫ = u * Dn * YY) (hHB : ⟪H_v, B_old⟫ = u * Dn * YY)
      (hHH : ⟪H_v, H_v⟫ = Ln * YY) (hX_BH : X = (1 / g) • B_old + nu • Y_v)
      (hZ_BH : Z = H_v + (1 / g) • B_old + v • Y_v)
      (hX_BH' : X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v) (hP_BH : P = H_v + w • Y_v)
      (hnu_eq : nu = ε * (x_ - E))
      (eA : x 2 - x 1 = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v)
      (eC : x 5 - x 6 = (-(1 + ε) / u) • B_old + (1 - ((1 + ε) * x_ + J - ε * E)) • Y_v),
    (w ≤ (a - h) / (s - 1) / h * x_) ∧ (s * nu + t ≤ v) ∧ (t - e / (g / (s - 1)) + x_ ≤ w) ∧ (a * v
      ≤ b) ∧ ((1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε *
      (e / (g / (s - 1)))))) ∧ (w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s
      - 1))))) ≤ (1 + ε) * Dn) ∧ ((1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) ≥ (1 +
      ε) * (k * Dn - C * Nn)) ∧ ((a - h) / (s - 1) / h * Dn + ((a - h) / (s - 1) / h * x_ - w + (1 -
      b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln) ∧ (Ln ≤ ((a - h) / (s - 1) / h -
      ε) * Dn + (a - h) / (s - 1) / h * ε * Nn) ∧ (nu ≤ 0 → k * Dn - (c - k) / (s - 1) * Nn + (x_ -
      e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0) ∧ (0 ≤ nu
      → k * Dn - (c - k) / (s - 1) * Nn ≤ 0) := by
  intro a b h c e k s t ε g u C r R E δ J YY X Y_v Z P nu v w x_ F B_old H_v Nn Dn Ln hge H hs1_ne
    hε_pos hg_pos hne_g hu_pos hE_eq_u hYY_pos hYY_ne hCP_raw hZY hXY hYZ hYX hBY hYB hHY hYH hBB
    hBH hHB hHH hX_BH hZ_BH hX_BH' hP_BH hnu_eq eA eC
  -- Core scalar inequalities
  have hYT_sc : w ≤ (a - h) / (s - 1) / h * x_ := by
    have hev : ⟪Y_v, TT x a h c e k⟫ = (h * g * w - (a - h) * (g * nu + e)) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ, hYX, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, g]; ring
    rw [hev] at hYT_raw
    have hle : h * g * w ≤ (a - h) * (g * nu + e) := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hYT_raw hYY_pos)
    have hx_m : g * nu + e = u * x_ := by dsimp only [x_, u, E, ε]; field_simp [hs1_ne, hne_g]
    rw [hx_m] at hle
    calc w = h * g * w / (h * g) := by field_simp [H.hh.ne', hg_pos.ne']
      _ ≤ (a - h) * (u * x_) / (h * g) := div_le_div_of_nonneg_right hle (mul_pos H.hh hg_pos).le
      _ = (a - h) / (s - 1) / h * x_ := by dsimp only [u, ε]; field_simp [H.hh.ne', hg_pos.ne', hs1_ne]
  have hUY_raw_sc : s * nu + t ≤ v := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y_v := by
      dsimp only [Z, X, Y_v]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hev : ⟪x 3 - x 6, Y_v⟫ = (v - s * nu - t) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    rw [hev] at hUY_raw
    by_contra hc; push Not at hc
    linarith only [hUY_raw, mul_neg_of_neg_of_pos (by linarith only [hc] : v - s * nu - t < 0) hYY_pos]
  have hUY_sc : t - e / (g / (s - 1)) + x_ ≤ w := by
    have heq : t - e / (g / (s - 1)) + x_ = t + (s - 1) * nu := by rw [hE_eq_u]; dsimp only [x_]; ring
    rw [heq]; dsimp only [w]; linarith only [hUY_raw_sc]
  have hv_le : a * v ≤ b := by
    change a * ⟪Z, Y_v⟫ ≤ b * YY at hv_raw; rw [hZY] at hv_raw
    exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hv_raw) hYY_pos
  have hOB_sc : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) := by
    have eB : x 4 - x 6 = (-1 / u) • B_old + (-(t + (s - 1) * nu)) • Y_v := by
      have h1' : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
      have hR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      rw [h1', hR, show X - (s • X + t • Y_v) = (1 - s) • X + (-t) • Y_v by module, hX_BH']
      have hcoef1 : (1 - s) * (ε / u) = -1 / u := by dsimp only [ε]; field_simp [hs1_ne]; ring
      have hcoef2 : (1 - s) * (ε * (x_ - E)) + -t = -(t + (s - 1) * nu) := by
        dsimp only [x_, ε]; field_simp [hs1_ne]; ring
      rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
    have hdot : ⟪x 4 - x 6, x 5 - x 6⟫ =
        ((1 + ε) * Nn - (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + J - ε * E))) * YY := by
      rw [eB, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hBY, hYB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hBC_raw
    have hle : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + J - ε * E)) := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hBC_raw hYY_pos)
    rwa [hE_eq_u]
  have hCP_sc : w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) ≤ (1 + ε) * Dn := by
    have hdot : ⟪x 5 - x 6, P⟫ = (w * (1 - ((1 + ε) * x_ + J - ε * E)) - (1 + ε) * Dn) * YY := by
      rw [eC, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hBY, hYH, hBH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hCP_raw
    have hle : w * (1 - ((1 + ε) * x_ + J - ε * E)) ≤ (1 + ε) * Dn := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hCP_raw hYY_pos)
    rwa [hE_eq_u]
  have hAC_sc : (1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) ≥ (1 + ε) * (k * Dn - C * Nn) := by
    have hdot : ⟪x 2 - x 1, x 5 - x 6⟫ =
        ((1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) - (1 + ε) * (k * Dn - C * Nn)) * YY := by
      rw [eA, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hAC_raw
    by_contra hc; push Not at hc
    linarith only [hAC_raw, mul_neg_of_neg_of_pos (sub_neg.2 hc) hYY_pos]
  have hEP_sc : (a - h) / (s - 1) / h * Dn +
      ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln := by
    have eOY : x 0 - x 5 = h • H_v + (-r / u) • B_old + (h * w - r * x_ - δ) • Y_v := by
      have eO : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [show x 0 - x 5 = (x 0 - x 1) - Y_v by dsimp only [Y_v]; module, eO, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v - 1 = h * w - r * x_ - δ := by
        rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]; dsimp only [r, δ]; ring
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) - Y_v
          = h • H_v + ((-a) * (ε / u) + h * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v - 1) • Y_v := by module
        _ = h • H_v + (-r / u) • B_old + (h * w - r * x_ - δ) • Y_v := by
            rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
    have hdot : ⟪x 0 - x 5, P⟫ = (h * Ln - r * Dn + (h * w - r * x_ - δ) * w) * YY := by
      rw [eOY, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hYH, hBY, hBH, hHH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hEP_raw
    have hge : 0 ≤ h * Ln - r * Dn + (h * w - r * x_ - δ) * w := by
      exact nonneg_of_mul_nonneg_left hEP_raw hYY_pos
    calc (a - h) / (s - 1) / h * Dn +
            ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w
        = (r * Dn + (r * x_ - h * w + δ) * w) / h := by
          rw [hE_eq_u]; dsimp only [r, δ, ε]; field_simp [H.hh.ne', hs1_ne]
      _ ≤ h * Ln / h := div_le_div_of_nonneg_right (by linarith only [hge]) H.hh.le
      _ = Ln := by field_simp [H.hh.ne']
  have hZV_sc : Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn := by
    set z_v := ⟪x 0 - x 1, Y_v⟫ / YY
    have eO : x 0 - x 1 = h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v := by
      have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eO0, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v = 1 - δ - r * x_ + h * w := by
        rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]; dsimp only [r, δ]; ring
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v)
          = h • H_v + ((-a) * (ε / u) + h * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v) • Y_v := by module
        _ = h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v := by
            rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
    have hz_eq : z_v = 1 - δ - r * x_ + h * w := by
      dsimp only [z_v]; rw [eO, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hHY, hBY, show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]; ring
    have eV : (1 / h) • ((x 0 - x 1) - z_v • Y_v) = H_v + (-R / u) • B_old := by
      rw [eO, hz_eq]
      calc (1 / h) • (h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v -
              (1 - δ - r * x_ + h * w) • Y_v)
          = ((1 / h) * h) • H_v + ((1 / h) * (-r / u)) • B_old := by module
        _ = H_v + (-R / u) • B_old := by rw [one_div_mul_cancel H.hh.ne', one_smul]; congr 2; dsimp only [R]; ring
    have hdot : ⟪Z, (1 / h) • ((x 0 - x 1) - z_v • Y_v)⟫ = (Ln - (R - ε) * Dn - R * ε * Nn) * YY := by
      rw [eV, hZ_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHH, hHB, hBH, hBB, hYH, hYB]
      dsimp only [u, ε]; field_simp [hs1_ne, hne_g]; ring
    rw [hdot] at hZV_raw
    have hle : Ln - (R - ε) * Dn - R * ε * Nn ≤ 0 := by
      exact nonpos_of_mul_nonpos_left hZV_raw hYY_pos
    rw [show (a - h) / (s - 1) / h = R by dsimp only [R, r, ε]; ring]; linarith only [hle]
  have hAX_neg_sc : nu ≤ 0 →
      k * Dn - (c - k) / (s - 1) * Nn + (x_ - e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0 := by
    intro hnu
    have hAX' := hAXn_raw (by rw [hXY]; exact mul_nonpos_of_nonpos_of_nonneg hnu hYY_pos.le)
    have hdot : ⟪x 2 - x 1, X⟫ = ε * (k * Dn - C * Nn + (x_ - E) * (k * w - C * x_ - ε * E)) * YY := by
      rw [eA, hX_BH']
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hAX'
    have hle : k * Dn - C * Nn + (x_ - E) * (k * w - C * x_ - ε * E) ≤ 0 := by
      exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left hAX' hYY_pos) hε_pos
    rw [show (c - k) / (s - 1) = C by dsimp only [C, ε]; ring, hE_eq_u]; exact hle
  have hAX_pos_sc : 0 ≤ nu → k * Dn - (c - k) / (s - 1) * Nn ≤ 0 := by
    intro hnu
    have hAX' := hAXp_raw (by rw [hXY]; exact mul_nonneg hnu hYY_pos.le)
    have hperp : nu • Y_v - X = (-(ε / u)) • B_old := by
      rw [hX_BH, show (1 : ℝ) / g = ε / u by dsimp only [u, ε]; field_simp [hs1_ne, hg_pos.ne']]; module
    have hdot : ⟪x 2 - x 1, nu • Y_v - X⟫ = ε * (C * Nn - k * Dn) * YY := by
      rw [eA, hperp]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hHB, hBB, hYB]
      field_simp [hu_pos.ne']; ring
    have hAX'' : 0 ≤ YY * ⟪x 2 - x 1, nu • Y_v - X⟫ := by
      have heq : ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - YY • (x 4 - x 1) = YY • (nu • Y_v - X) := by
        rw [hXY]; dsimp only [X, Y_v]; module
      rwa [heq, real_inner_smul_right] at hAX'
    rw [hdot] at hAX''
    have hge' : 0 ≤ C * Nn - k * Dn := by
      by_contra hc; push Not at hc
      linarith only [hAX'', mul_neg_of_pos_of_neg hYY_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos hc) hYY_pos)]
    rw [show (c - k) / (s - 1) = C by dsimp only [C, ε]; ring]; linarith only [hge']
  exact ⟨hYT_sc, hUY_raw_sc, hUY_sc, hv_le, hOB_sc, hCP_sc, hAC_sc, hEP_sc, hZV_sc, hAX_neg_sc, hAX_pos_sc⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- `(a - h) / (s - 1) / h = R`, `L ≤ R D + ε (R N - D)`, and the upper bounds on `δ` and the
height (a block of `wallA28_ofT`). -/
private lemma a28w_delta (x : Fin 7 → ℝ³) {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t)
    (hs1_ne : s - 1 ≠ 0) :
    let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε; let r := (a - h) * ε; let R := r / h
    let E := e / u; let δ := 1 - b - r * E; let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let X := x 4 - x 1
    let Y_v := x 5 - x 1; let Z := x 3 - x 1; let P := x 3 - x 4; let nu := ⟪X, Y_v⟫ / YY
    let v := ⟪Z, Y_v⟫ / YY; let w := v - nu; let x_ := (s - 1) * nu + E; let F := g • X + e • Y_v
    let B_old := F - (g * nu + e) • Y_v; let H_v := P - w • Y_v
    let Nn := ⟪B_old, B_old⟫ / YY / u ^ 2; let Dn := ⟪B_old, H_v⟫ / YY / u
    let Ln := ⟪H_v, H_v⟫ / YY
    ∀ (hε_pos : 0 < ε) (hg_pos : 0 < g) (hR1 : 1 < R) (hE_eq_u : e / (g / (s - 1)) = E)
      (hYT_sc : w ≤ (a - h) / (s - 1) / h * x_)
      (hEP_sc : (a - h) / (s - 1) / h * Dn + ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s
        - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln)
      (hZV_sc : Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn)
      (hz_le1 : 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) - (a -
        h) * (1 / (s - 1)) * x_ + h * (v - nu) ≤ 1) (hN_le_w : Nn ≤ v - nu) (hN_le_D : Nn ≤ Dn)
      (hw_pos : 0 < w),
    ((a - h) / (s - 1) / h = R) ∧ (Ln ≤ R * Dn + ε * (R * Nn - Dn)) ∧ (1 - b - (a - h) / (s - 1) *
      (e / (g / (s - 1))) ≤ 1 / (s - 1) * ((a - h) / (s - 1) - h)) ∧ (1 - (1 - b - (a - h) / (s - 1)
      * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1) := by
  intro ε g u r R E δ YY X Y_v Z P nu v w x_ F B_old H_v Nn Dn Ln hε_pos hg_pos hR1 hE_eq_u hYT_sc
    hEP_sc hZV_sc hz_le1 hN_le_w hN_le_D hw_pos
  have hR_eq_sc : (a - h) / (s - 1) / h = R := by dsimp only [R, r, ε]; ring
  have hL_le_Rstar : Ln ≤ R * Dn + ε * (R * Nn - Dn) := by rw [hR_eq_sc] at hZV_sc; linarith only [hZV_sc]
  have hδ_imp : δ ≤ ε * (r - h) :=
    a28_delta_improved (L := Ln) H.hh hR1 (by dsimp only [R]; field_simp [H.hh.ne']) hε_pos hw_pos hN_le_w hN_le_D
      (by rwa [hR_eq_sc] at hYT_sc)
      (by
        rw [hR_eq_sc, hE_eq_u] at hEP_sc
        have : (a - h) / (s - 1) = r := by dsimp only [r, ε]; ring
        have hδeq : 1 - b - r * E = δ := rfl
        rw [this, hδeq] at hEP_sc
        exact hEP_sc)
      (by rwa [hR_eq_sc] at hZV_sc)
  have hδ_imp' : 1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) ≤ 1 / (s - 1) * ((a - h) / (s - 1) - h) := by
    have hl : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    have hr : 1 / (s - 1) * ((a - h) / (s - 1) - h) = ε * (r - h) := by dsimp only [r, ε]; ring
    rw [hl, hr]; exact hδ_imp
  have hz_le1' : 1 - (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1 := by
    have h1' : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    rw [h1', show (a - h) / (s - 1) = r by dsimp only [r, ε]; ring]; exact hz_le1
  exact ⟨hR_eq_sc, hL_le_Rstar, hδ_imp', hz_le1'⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- `0.8931 w < D`, the row bounding `L - R D`, `0 < ⟪X, P⟫` and `(1 + ε) N ≤ (1 - ..) w`
(a block of `wallA28_ofT`). -/
private lemma a28w_D_lb {x : Fin 7 → ℝ³} (N : NF29 x) (hOAP_raw : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫) :
    let a := -N.a0; let b := N.b0; let h := N.h0; let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t; let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let C := (c - k) * ε; let r := (a - h) * ε; let R := r / h; let E := e / u
    let δ := 1 - b - r * E; let J := t - E; let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let X := x 4 - x 1
    let Y_v := x 5 - x 1; let Z := x 3 - x 1; let P := x 3 - x 4; let nu := ⟪X, Y_v⟫ / YY
    let v := ⟪Z, Y_v⟫ / YY; let w := v - nu; let x_ := (s - 1) * nu + E; let F := g • X + e • Y_v
    let B_old := F - (g * nu + e) • Y_v; let H_v := P - w • Y_v
    let Nn := ⟪B_old, B_old⟫ / YY / u ^ 2; let Dn := ⟪B_old, H_v⟫ / YY / u
    let Ln := ⟪H_v, H_v⟫ / YY
    ∀ (hge : 28 ≤ a) (hq : a * (1 - k) - c * (1 - h) < 0) (hJ : a * (k - 1) < h * c) (hs : 1 < s)
      (ht : t < 1) (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hm1ne : (1 - b) * g ≠ (a - h) * e)
      (hE01 : 1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) *
        e → (1 - t) * a ≤ s * (b + h)) (hs1_pos : 0 < s - 1) (hs1_ne : s - 1 ≠ 0) (hε_pos : 0 < ε)
      (hg_pos : 0 < g) (hne_g : 1 + c - k ≠ 0) (hu_pos : 0 < u) (hδ_nn : 0 ≤ δ)
      (hE_eq_u : e / (g / (s - 1)) = E) (hYY_pos : 0 < YY) (hCP_raw : ⟪x 5 - x 6, P⟫ ≤ 0)
      (hYP : ⟪Y_v, P⟫ = w * YY) (hBY : ⟪B_old, Y_v⟫ = 0) (hHY : ⟪H_v, Y_v⟫ = 0)
      (hYH : ⟪Y_v, H_v⟫ = 0) (hBH : ⟪B_old, H_v⟫ = u * Dn * YY) (hHH : ⟪H_v, H_v⟫ = Ln * YY)
      (hZ_BH : Z = H_v + (1 / g) • B_old + v • Y_v)
      (hX_BH' : X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v) (hP_BH : P = H_v + w • Y_v)
      (hnu_eq : nu = ε * (x_ - E)) (hεE : (c - k) * ε * E - e = -ε * E)
      (hUY_raw_sc : s * nu + t ≤ v)
      (hOB_sc : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε
        * (e / (g / (s - 1)))))) (hD_lb_ex : (1 - v) * (v - nu) / (1 + 1 / (s - 1)) ≤ Dn)
      (hw_pos : 0 < w) (hv_ub_a : v ≤ 1 / a)
      (hz_le_1d : 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) - (a -
        h) * (1 / (s - 1)) * x_ + h * (v - nu) ≤ 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c
        - k) * (1 / (s - 1)))))),
    (8931 / 10000 * w < Dn) ∧ ((k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (1 - δ - r * x_ + h * w
      - (k * w - C * x_ - ε * E)) * w) ∧ (0 < ⟪X, P⟫ / YY) ∧ ((1 + ε) * Nn ≤ (1 - ((1 + ε) * x_ + J
      - ε * E)) * w) := by
  intro a b h c e k s t ε g u C r R E δ J YY X Y_v Z P nu v w x_ F B_old H_v Nn Dn Ln hge hq hJ hs
    ht H h1 hm1ne hE01 hs1_pos hs1_ne hε_pos hg_pos hne_g hu_pos hδ_nn hE_eq_u hYY_pos hCP_raw hYP
    hBY hHY hYH hBH hHH hZ_BH hX_BH' hP_BH hnu_eq hεE hUY_raw_sc hOB_sc hD_lb_ex hw_pos hv_ub_a
    hz_le_1d
  have hD_lb_945 : (8931 : ℝ) / 10000 * w < Dn := by
    have h1' : s ≥ (756 : ℝ) / 55 := by
      have h1mv_pos : 0 < 1 - v := by have : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge); linarith
      have hE01' : a * (1 - v) ≤ s * (1 - δ + h * (1 - v)) := by
        have hz_eq : 1 - δ - r * x_ + h * w = b - a * nu + h * v := by
          have hrx : r * x_ = (a - h) * nu + r * E := by dsimp only [r, x_, ε]; field_simp [hs1_ne]
          dsimp only [δ, w]; linarith only [hrx]
        have ha1 : a * (1 - v) ≤ s * (b + h - a * nu) := by
          nlinarith only [hUY_raw_sc, hE01 hs hq hJ hm1ne, H.ha]
        have ha2 : b + h - a * nu = (1 - δ - r * x_ + h * w) + h * (1 - v) := by linarith only [hz_eq]
        rw [ha2] at ha1; nlinarith only [ha1, hz_le_1d, H.hs]
      have hv_28 : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
      have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
      have h1_le : 1 - δ + h * (1 - v) ≤ 1 + (1 - v) := by
        have h1d : 1 - δ ≤ 1 := by linarith only [hδ_nn]
        have hh1v : h * (1 - v) ≤ 1 - v := by nlinarith only [h1, h1mv_pos]
        linarith only [h1d, hh1v]
      have hmul1 : a * (1 - v) ≤ s * (1 + (1 - v)) :=
        le_trans hE01' (mul_le_mul_of_nonneg_left h1_le H.hs.le)
      have h1mv_lb : (27 : ℝ) / 28 ≤ 1 - v := by linarith only [hv_28]
      nlinarith only [hmul1, hge, h1mv_lb, H.hs]
    have hε_tight : ε ≤ (55 : ℝ) / 701 := by
      dsimp only [ε]; rw [div_le_div_iff₀ hs1_pos (by norm_num : (0 : ℝ) < 701)]; linarith only [h1']
    have hv_28 : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
    have hq' : (8931 : ℝ) / 10000 < (1 - v) / (1 + ε) := by
      rw [lt_div_iff₀ (by linarith only [hε_pos])]; nlinarith only [hv_28, hε_tight]
    calc (8931 : ℝ) / 10000 * w < (1 - v) / (1 + ε) * w := mul_lt_mul_of_pos_right hq' hw_pos
      _ = (1 - v) * w / (1 + ε) := by ring
      _ ≤ Dn := hD_lb_ex
  -- (O - A).P ≥ 0 translated to hOA_sc
  have hOA_sc : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w := by
    have eOA : x 0 - x 2 = (h - k) • H_v + ((C - r) / u) • B_old + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) • Y_v := by
      have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, eO0, eA0, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v - (-c * (ε * (x_ - E)) + -e + k * v) =
          (1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E) := by
        rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]
        dsimp only [r, C, δ]; linarith only [hεE]
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) -
            ((-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v))
          = (h - k) • H_v + ((c - a + h - k) * (1 / g)) • B_old +
              (-a * (ε * (x_ - E)) + b + h * v - (-c * (ε * (x_ - E)) + -e + k * v)) • Y_v := by
            rw [show (1 : ℝ) / g = ε / u by dsimp only [u, ε]; field_simp [hs1_ne, hg_pos.ne']]; module
        _ = (h - k) • H_v + ((C - r) / u) • B_old + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) • Y_v := by
            rw [hcY]; congr 2; dsimp only [C, r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
    have hdot : ⟪x 0 - x 2, P⟫ =
        ((C - r) * Dn + (h - k) * Ln + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w) * YY := by
      rw [eOA, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hYH, hBY, hBH, hHH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hOAP_raw
    have hge' : 0 ≤ (C - r) * Dn + (h - k) * Ln + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w := by
      exact nonneg_of_mul_nonneg_left hOAP_raw hYY_pos
    have hr_eq : r = h * R := by dsimp only [R]; field_simp [H.hh.ne']
    have hid : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) = -((C - r) * Dn + (h - k) * Ln) := by
      rw [hr_eq]; ring
    linarith only [hge', hid]
  have hXP_pos : 0 < ⟪X, P⟫ / YY := by
    have eC' : x 5 - x 6 = (1 - t) • Y_v - s • X := by
      dsimp only [X, Y_v]; rw [N.x5, N.x6, N.x4, N.x1]; simp only [nfP]; module
    have hdot : ⟪x 5 - x 6, P⟫ = (1 - t) * w * YY - s * ⟪X, P⟫ := by
      rw [eC', inner_sub_left, real_inner_smul_left, real_inner_smul_left, hYP]; ring
    rw [hdot] at hCP_raw
    have : 0 < s * ⟪X, P⟫ := by
      have hp : 0 < (1 - t) * w * YY := mul_pos (mul_pos (by linarith only [ht]) hw_pos) hYY_pos
      linarith only [hCP_raw, hp]
    exact div_pos (pos_of_mul_pos_right this H.hs.le) hYY_pos
  have hN_cy_le_w : (1 + ε) * Nn ≤ (1 - ((1 + ε) * x_ + J - ε * E)) * w := by
    have hby_le_w : t + (s - 1) * nu ≤ w := by
      dsimp only [w]; linarith only [hUY_raw_sc]
    have hcy_nn : 0 ≤ 1 - ((1 + ε) * x_ + J - ε * E) := by
      have : s * nu + t = (1 + ε) * x_ + J - ε * E := by
        rw [hnu_eq]; dsimp only [J, ε]; field_simp [hs1_ne]; ring
      have : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
      linarith only [hUY_raw_sc, ‹s * nu + t = _›, this]
    have hOB' : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + J - ε * E)) := by
      rwa [hE_eq_u] at hOB_sc
    exact le_trans hOB' (by
      have := mul_le_mul_of_nonneg_right hby_le_w hcy_nn
      linarith only [this])
  exact ⟨hD_lb_945, hOA_sc, hXP_pos, hN_cy_le_w⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- Bounds for `k` and `R` in the branch `k < 1` (a block of `wallA28_ofT`). -/
private lemma a28w_k_lt_one {x : Fin 7 → ℝ³} {N : NF29 x}
    (hW18_raw : N.h2 < 1 → ⟪x 0 - x 3, x 4 - x 1 + ((N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0)) /
      -(-N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0))) • (x 5 - x 1)⟫ ≤ 0) :
    let a := -N.a0; let b := N.b0; let h := N.h0; let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t; let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let C := (c - k) * ε; let r := (a - h) * ε; let R := r / h; let E := e / u
    let δ := 1 - b - r * E; let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let X := x 4 - x 1
    let Y_v := x 5 - x 1; let Z := x 3 - x 1; let P := x 3 - x 4; let nu := ⟪X, Y_v⟫ / YY
    let v := ⟪Z, Y_v⟫ / YY; let w := v - nu; let x_ := (s - 1) * nu + E; let F := g • X + e • Y_v
    let B_old := F - (g * nu + e) • Y_v; let H_v := P - w • Y_v
    let Nn := ⟪B_old, B_old⟫ / YY / u ^ 2; let Dn := ⟪B_old, H_v⟫ / YY / u
    let Ln := ⟪H_v, H_v⟫ / YY
    ∀ (hge : 28 ≤ a) (hq : a * (1 - k) - c * (1 - h) < 0) (hJ : a * (k - 1) < h * c) (hs : 1 < s)
      (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hhk : h < k) (hm1ne : (1 - b) * g ≠ (a - h) * e)
      (hK2S : 1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) *
        e → h < k * a - h * c ∧ (k < 1 → k * b + h * e < k * a - h * c ∧ c < a))
      (hs1_ne : s - 1 ≠ 0) (hε_pos : 0 < ε) (hg_pos : 0 < g) (hne_g : 1 + c - k ≠ 0)
      (hu_pos : 0 < u) (hE_pos : 0 < E) (hR1 : 1 < R) (hr_pos : 0 < r) (hE_lt1 : E < 1)
      (hδ_nn : 0 ≤ δ) (hYY_pos : 0 < YY) (hBY : ⟪B_old, Y_v⟫ = 0) (hYB : ⟪Y_v, B_old⟫ = 0)
      (hHY : ⟪H_v, Y_v⟫ = 0) (hBB : ⟪B_old, B_old⟫ = u ^ 2 * Nn * YY)
      (hHB : ⟪H_v, B_old⟫ = u * Dn * YY) (hZ_BH : Z = H_v + (1 / g) • B_old + v • Y_v)
      (hX_BH' : X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v) (hnu_eq : nu = ε * (x_ - E))
      (hNn_pos : 0 < Nn) (hx_pos : 0 < x_) (hN_le_w : Nn ≤ v - nu)
      (hD_lb_ex : (1 - v) * (v - nu) / (1 + 1 / (s - 1)) ≤ Dn)
      (hD_le_RN : Dn ≤ (a - h) * (1 / (s - 1)) / h * Nn)
      (hRD_le_L : (a - h) * (1 / (s - 1)) / h * Dn ≤ Ln)
      (hD_Ckw : Dn ≤ ((c - k) * (1 / (s - 1)) / k + 1) * (v - nu)) (hw_pos : 0 < w)
      (hDn_pos : 0 < Dn) (hε_lt : 1 / (s - 1) < 79 / 1000)
      (hrh_lt : (a - h) * (1 / (s - 1)) - h < 112 / 100)
      (hδ_lt : 1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))) < 89 / 1000)
      (hzv_gt : 83 / 100 < 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s -
        1))))) - (a - h) * (1 / (s - 1)) * x_ + h * (v - nu) - v)
      (hzv_ge_aw : (a - 1 - 1 / (s - 1)) * (v - nu) ≤ 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e /
        ((1 + c - k) * (1 / (s - 1))))) - (a - h) * (1 / (s - 1)) * x_ + h * (v - nu) - v)
      (hdenom : 245 / 280 * a ≤ (a - 1 - 1 / (s - 1)) * (1 - (1 - b - (a - h) * (1 / (s - 1)) * (e /
        ((1 + c - k) * (1 / (s - 1)))))))
      (hv_ub_a : v ≤ 1 / a)
      (hOA_sc : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (1 - δ - r * x_ + h * w - (k * w - C *
        x_ - ε * E)) * w)
      (hk1 : k < 1),
    884 / 1000 < k ∧ R < 326 / 100 := by
  intro a b h c e k s t ε g u C r R E δ YY X Y_v Z P nu v w x_ F B_old H_v Nn Dn Ln hge hq hJ hs H h1
    hhk hm1ne hK2S hs1_ne hε_pos hg_pos hne_g hu_pos hE_pos hR1 hr_pos hE_lt1 hδ_nn hYY_pos hBY hYB
    hHY hBB hHB hZ_BH hX_BH' hnu_eq hNn_pos hx_pos hN_le_w hD_lb_ex hD_le_RN hRD_le_L hD_Ckw hw_pos
    hDn_pos hε_lt hrh_lt hδ_lt hzv_gt hzv_ge_aw hdenom hv_ub_a hOA_sc hk1
  · -- Branch 1: k < 1
    obtain ⟨-, hca⟩ := (hK2S hs hq hJ hm1ne).2 hk1
    have hCr : C < r := by dsimp only [C, r]; nlinarith only [hca, hhk, hε_pos]
    have hC_eq : C = u - ε := by dsimp only [C, u, g]; ring
    have hden_pos : 0 < c * (1 - h) - a * (1 - k) := by linarith only [hq]
    set lam18 := (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k))
    have hW18_full : (x_ + lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) ≤ (r + ε) * Nn + (1 - h) * Dn := by
      have hW18' : ⟪x 0 - x 3, X + lam18 • Y_v⟫ ≤ 0 := by
        have hlam_eq : (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h)) = lam18 := by
          dsimp only [lam18]; congr 1; ring
        have h0 := hW18_raw hk1; rwa [hlam_eq] at h0
      have eOZ : x 0 - x 3 = (h - 1) • H_v + (-(r + ε) / u) • B_old + (1 - δ - r * x_ + h * w - v) • Y_v := by
        have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 0 - x 3 = (x 0 - x 1) - Z by dsimp only [Z]; module, eO0, hX_BH', hZ_BH]
        have hcY : -a * (ε * (x_ - E)) + b + h * v - v = 1 - δ - r * x_ + h * w - v := by
          rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]; dsimp only [r, δ]; ring
        calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) -
                (H_v + (1 / g) • B_old + v • Y_v)
            = (h - 1) • H_v + ((-a) * (ε / u) + (h - 1) * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v - v) • Y_v := by module
          _ = (h - 1) • H_v + (-(r + ε) / u) • B_old + (1 - δ - r * x_ + h * w - v) • Y_v := by
              rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
      have eXlam : X + lam18 • Y_v = (ε / u) • B_old + (ε * (x_ + lam18 / ε - E)) • Y_v := by
        rw [hX_BH', add_assoc, ← add_smul]; congr 2; field_simp [hε_pos.ne']; ring
      have hdot : ⟪x 0 - x 3, X + lam18 • Y_v⟫ =
          ε * ((x_ + lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) - (r + ε) * Nn - (1 - h) * Dn) * YY := by
        rw [eOZ, eXlam]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hHY, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hu_pos.ne']; ring
      rw [hdot] at hW18'
      by_contra hc; push Not at hc
      linarith only [hW18', mul_pos (mul_pos hε_pos (sub_pos.2 hc)) hYY_pos]
    have hlam18_lb : (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * (lam18 / ε - E) :=
      of_lam18_lb (e := e) (b := b) (g := g) (u := u) (r := r) hk1 hε_pos hg_pos rfl rfl rfl rfl hE_pos hden_pos rfl rfl
    have hW18_base : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ a * ε * (k - h) * ((r + ε) * Nn + (1 - h) * Dn) :=
      of_W18_base (c := c) (x_ := x_) (zv := 1 - δ - r * x_ + h * w - v) (L := lam18 / ε - E) hden_pos h1 hk1 H.ha hca
        (by linarith only [hzv_gt]) hzv_ge_aw (by
          have e1 : x_ + lam18 / ε - E = x_ + (lam18 / ε - E) := by ring
          rw [← e1]; exact hW18_full) hx_pos hlam18_lb hε_pos (by linarith only [hδ_lt]) hr_pos hNn_pos.le hDn_pos.le
    have hOA_bd : (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε :=
      of_OA_bd (a := a) (c := c) (s := s) (g := g) (u := u) (r := r) (δ := δ) (x_ := x_) (w := w) (E := E) (Dn := Dn) (Ln := Ln)
        hhk hw_pos hCr hx_pos hε_pos hE_lt1 hδ_nn hRD_le_L hOA_sc H.hh hg_pos rfl rfl rfl rfl hC_eq rfl
        (hK2S hs hq hJ hm1ne).1 hD_lb_ex
    have hv_28 : v ≤ (1 : ℝ) / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
    obtain ⟨hkR_C, hR_lt, hk_gt⟩ := a28_rate_lt hge H.hh h1 H.hk hk1 hR1
      (by dsimp only [R]; field_simp [H.hh.ne']) (by dsimp only [r, ε]) hCr
      hε_pos hε_lt hv_28 hrh_lt hdenom hw_pos hNn_pos.le hN_le_w hDn_pos.le hD_le_RN hD_Ckw hOA_bd hW18_base
    exact ⟨hk_gt, hR_lt⟩

set_option linter.unusedVariables false in
set_option maxHeartbeats 1000000 in
/-- Bounds for `k` and `R` in the branch `1 ≤ k` (a block of `wallA28_ofT`). -/
private lemma a28w_one_le_k {x : Fin 7 → ℝ³} {N : NF29 x} (hAK : WallAK.WallAKNT N) :
    let a := -N.a0; let b := N.b0; let h := N.h0; let c := -N.a2; let e := -N.b2; let k := N.h2
    let s := N.s; let t := N.t; let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let C := (c - k) * ε; let r := (a - h) * ε; let R := r / h; let E := e / u
    let δ := 1 - b - r * E; let YY := ⟪x 5 - x 1, x 5 - x 1⟫; let X := x 4 - x 1
    let Y_v := x 5 - x 1; let Z := x 3 - x 1; let P := x 3 - x 4; let nu := ⟪X, Y_v⟫ / YY
    let v := ⟪Z, Y_v⟫ / YY; let w := v - nu; let x_ := (s - 1) * nu + E; let F := g • X + e • Y_v
    let B_old := F - (g * nu + e) • Y_v; let H_v := P - w • Y_v
    let Nn := ⟪B_old, B_old⟫ / YY / u ^ 2; let Dn := ⟪B_old, H_v⟫ / YY / u
    ∀ (hge : 28 ≤ a) (hq : a * (1 - k) - c * (1 - h) < 0) (hJ : a * (k - 1) < h * c) (hs : 1 < s)
      (H : Cvx a b h c e k s t) (hm1ne : (1 - b) * g ≠ (a - h) * e)
      (hK2S : 1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) *
        e → h < k * a - h * c ∧ (k < 1 → k * b + h * e < k * a - h * c ∧ c < a))
      (hSZS : 1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) *
        e → 1 ≤ k → k * a - h * c < h * s)
      (hFar : 1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) *
        e → 1 ≤ k → (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤ (a - h) *
        (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)))
      (hs1_ne : s - 1 ≠ 0) (hε_pos : 0 < ε) (hg_pos : 0 < g) (hne_g : 1 + c - k ≠ 0)
      (hu_pos : 0 < u) (hE_pos : 0 < E) (hR1 : 1 < R) (hE_lt1 : E < 1) (hδ_nn : 0 ≤ δ)
      (hε_lt : 1 / (s - 1) < 79 / 1000) (hrh_lt : (a - h) * (1 / (s - 1)) - h < 112 / 100)
      (hk1 : 1 ≤ k),
    k < 1038 / 1000 ∧ R < 326 / 100 := by
  intro a b h c e k s t ε g u C r R E δ YY X Y_v Z P nu v w x_ F B_old H_v Nn Dn hge hq hJ hs H hm1ne
    hK2S hSZS hFar hs1_ne hε_pos hg_pos hne_g hu_pos hE_pos hR1 hE_lt1 hδ_nn hε_lt hrh_lt hk1
  · -- Branch 2: 1 ≤ k
    have hkR_gt_u : u < k * R := by
      have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_ne, hne_g]; ring
      have hp1 : 0 < h * (g * (k * R / u - 1)) := by linarith only [(hK2S hs hq hJ hm1ne).1, hK_eq]
      exact (one_lt_div hu_pos).mp (by linarith only [pos_of_mul_pos_right (pos_of_mul_pos_right hp1 H.hh.le) hg_pos.le])
    have hkR_lt_u1 : k * R < u + 1 := by
      have hK_eq : h * s - (k * a - h * c) = h * ((u + 1) - k * R) / ε := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_ne]; ring
      have hp1 : 0 < h * ((u + 1) - k * R) / ε := by linarith only [hSZS hs hq hJ hm1ne hk1, hK_eq]
      have hp2 : 0 < (u + 1) - k * R := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hε_pos).mp hp1) H.hh.le
      linarith only [hp2]
    have hfar_wall_sc : (k * (1 - δ) + h * ε * E) * (u - (k - 1) * R) ≤ r * (1 - k * δ / h + ε * E) := by
      have hden_pos : 0 < g * h / ε := div_pos (mul_pos hg_pos H.hh) hε_pos
      have h1' : (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) / (g * h / ε) ≤
          (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h / ε) :=
        div_le_div_of_nonneg_right (hFar hs hq hJ hm1ne hk1) hden_pos.le
      have hf1 : (g * (k * b + h * e) + e * (k * a - h * c)) / g = k * (1 - δ) + h * ε * E := by
        dsimp only [δ, r, E, u, g, ε]; field_simp [hne_g, hs1_ne]; ring
      have hf2 : ε * (h * c + a * (1 - k)) / h = u - (k - 1) * R := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_ne]; ring
      have hf3 : (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h) = 1 - k * δ / h + ε * E := by
        dsimp only [δ, r, E, u, g, ε]; field_simp [hne_g, H.hh.ne', hs1_ne]; ring
      have hLHS_id : (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) / (g * h / ε) =
          (k * (1 - δ) + h * ε * E) * (u - (k - 1) * R) := by
        rw [← hf1, ← hf2]; field_simp [hg_pos.ne', H.hh.ne', hε_pos.ne']
      have hRHS_id : (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h / ε) =
          r * (1 - k * δ / h + ε * E) := by
        rw [← hf3]; dsimp only [r]; field_simp [hg_pos.ne', H.hh.ne', hε_pos.ne']
      rw [← hLHS_id, ← hRHS_id]; exact h1'
    obtain ⟨hk_lt, hR_lt⟩ := a28_rate_ge hge H.hh hk1 hε_pos hε_lt hE_pos hE_lt1 hδ_nn
      hR1 hrh_lt hkR_gt_u hkR_lt_u1 (hAK hs hq hJ hm1ne hk1).2 hfar_wall_sc
    exact ⟨hk_lt, hR_lt⟩

set_option maxHeartbeats 1200000 in
/-- **`wallA28_ofT`**: on the main side, off ties, `-N.a0 < 28`
    on BOTH sides of `k = 1`, without the tie guard `t c ≠ s e`. Uses `WallA64.a64_basic`,
    `a28_scale`, `a28_rate_lt`/`ge`, `NeedleMotion.a28_needle_motion`, `WallAKNT`. -/
theorem wallA28_ofT {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsNT N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hE01 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0))
    (hAK : WallAK.WallAKNT N) (hBK1 : BranchK1.WallBranchK1NT N)
    (hHyp : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 < 1 → G10.Par.Hyp (WallG10.parOf N)) :
    WallA28NT N := by
  intro hs hq hJ hm1ne
  by_contra hge; push Not at hge
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  have hgn := hGN hs hq hJ
  have hck : k < c := by
    have : 0 < (s - 1) * e := mul_pos (by linarith) H.he
    exact sub_pos.mp (pos_of_mul_pos_right (by linarith [hgn.1, this]) H.ht.le)
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set R := r / h
  set E := e / u; set δ := 1 - b - r * E; set J := t - E
  have hs1_pos : 0 < s - 1 := by linarith only [hs]
  have hs1_ne : s - 1 ≠ 0 := hs1_pos.ne'
  have hε_pos : 0 < ε := div_pos one_pos hs1_pos
  have hg1 : 1 < g := by dsimp only [g]; linarith only [hck]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos H.he hu_pos
  have hR1 : 1 < R := by
    dsimp only [R, r, ε]; rw [one_lt_div H.hh]
    rw [show (a - h) * (1 / (s - 1)) = (a - h) / (s - 1) by ring, lt_div_iff₀ hs1_pos]
    linarith only [hgn.2]
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1
  have hr_pos : 0 < r := by have : h < r := (one_lt_div H.hh).mp hR1; linarith only [H.hh, this]
  have hJ_pos : 0 < J := by
    dsimp only [J, E, u, g, ε]; rw [sub_pos, div_lt_iff₀ (mul_pos hg_pos hε_pos)]
    have h1' : (s - 1) * e < t * (1 + c - k) := by linarith only [hgn.1, H.ht]
    have h2' := div_lt_div_of_pos_right h1' hs1_pos
    have hl : (s - 1) * e / (s - 1) = e := by field_simp [hs1_ne]
    have hr : t * (1 + c - k) / (s - 1) = t * ((1 + c - k) * (1 / (s - 1))) := by ring
    linarith only [h2', hl, hr]
  have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
  have hδ_nn : 0 ≤ δ := by
    have : r * E = (a - h) / g * e := by dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    dsimp only [δ]; rw [this]; linarith only [hδ_of hs hq hJ hm1ne]
  have hba : b < a := by
    have hb_lt1 : b < 1 := by nlinarith only [hδ_nn, hr_pos, hE_pos]
    linarith only [hb_lt1, hge]
  have hE_eq_u : e / (g / (s - 1)) = E := by dsimp only [E, u, ε]; congr 1; ring
  have hJ_pos' : 0 < t - e / (g / (s - 1)) := by rwa [hE_eq_u]
  have hE_pos' : 0 < e / (g / (s - 1)) := by rwa [hE_eq_u]
  have hE_lt1' : e / (g / (s - 1)) < 1 := by rwa [hE_eq_u]
  have hδ_nn' : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) := by
    have : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    rw [this]; exact hδ_nn
  have hR1' : 1 < (a - h) / (s - 1) / h := by
    rwa [show (a - h) / (s - 1) / h = R by dsimp only [R, r, ε]; ring]
  -- Vector & Gram definitions in the (s-1)-rescaled frame
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set nu := ⟪X, Y_v⟫ / YY; set v := ⟪Z, Y_v⟫ / YY; set w := v - nu; set x_ := (s - 1) * nu + E
  set F := g • X + e • Y_v
  set B_old := F - (g * nu + e) • Y_v
  set H_v := P - w • Y_v
  set Nn := ⟪B_old, B_old⟫ / YY / u ^ 2
  set Dn := ⟪B_old, H_v⟫ / YY / u
  set Ln := ⟪H_v, H_v⟫ / YY
  set pn := ⟪P, P⟫ / YY
  set qn := ⟪Y_v - X, P⟫ / YY
  have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hYZ : ⟪Y_v, Z⟫ = v * YY := by rw [real_inner_comm]; exact hZY
  have hYX : ⟪Y_v, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hPY : ⟪P, Y_v⟫ = w * YY := by rw [← hP_eq, inner_sub_left, hZY, hXY]; dsimp only [w]; ring
  have hYP : ⟪Y_v, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY
  have hBY : ⟪B_old, Y_v⟫ = 0 := by
    dsimp only [B_old, F]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hYB : ⟪Y_v, B_old⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hHY : ⟪H_v, Y_v⟫ = 0 := by
    dsimp only [H_v]; rw [inner_sub_left, real_inner_smul_left, hPY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hYH : ⟪Y_v, H_v⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hBB : ⟪B_old, B_old⟫ = u ^ 2 * Nn * YY := by dsimp only [Nn]; field_simp [hu_pos.ne', hYY_ne]
  have hBH : ⟪B_old, H_v⟫ = u * Dn * YY := by dsimp only [Dn]; field_simp [hu_pos.ne', hYY_ne]
  have hHB : ⟪H_v, B_old⟫ = u * Dn * YY := by rw [real_inner_comm]; exact hBH
  have hHH : ⟪H_v, H_v⟫ = Ln * YY := by dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hX_BH : X = (1 / g) • B_old + nu • Y_v := by
    dsimp only [B_old, F]
    rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul, smul_smul, smul_smul]
    have hcoef : (1 / g) * e - (1 / g) * (g * nu + e) + nu = 0 := by field_simp [hg_pos.ne']; ring
    have h0 : ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v = 0 := by
      rw [← sub_smul, ← add_smul, hcoef, zero_smul]
    calc X = X + 0 := (add_zero X).symm
      _ = X + (((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v) := by rw [← h0]
      _ = X + ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v := by module
  have hZ_BH : Z = H_v + (1 / g) • B_old + v • Y_v := by
    have h1' : Z = P + X := by dsimp only [P, Z, X]; module
    have h2' : P = H_v + w • Y_v := by dsimp only [H_v]; module
    rw [h1', h2', hX_BH]
    calc H_v + w • Y_v + ((1 / g) • B_old + nu • Y_v)
        = H_v + (1 / g) • B_old + (w + nu) • Y_v := by module
      _ = H_v + (1 / g) • B_old + v • Y_v := by rw [show w + nu = v by dsimp only [w]; ring]
  have hX_BH' : X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v := by
    rw [hX_BH]; congr 1
    · congr 1; dsimp only [u, ε]; field_simp [hs1_ne, hg_pos.ne']
    · congr 1; dsimp only [x_, ε]; field_simp [hs1_ne]; ring
  have hP_BH : P = H_v + w • Y_v := by dsimp only [H_v]; module
  have hnu_eq : nu = ε * (x_ - E) := by dsimp only [x_, ε]; field_simp [hs1_ne]; ring
  have hεE : (c - k) * ε * E - e = -ε * E := by
    dsimp only [E, u, g, ε]; field_simp [hs1_ne, hne_g]; ring
  have hB_ne : B_old ≠ 0 := by
    intro hB0
    have hXE : X = N.E₁ := by dsimp only [X]; rw [N.x4, N.x1]; simp only [nfP]; module
    have hYE : Y_v = N.E₂ := by dsimp only [Y_v]; rw [N.x5, N.x1]; simp only [nfP]; module
    have hpar : N.E₁ = nu • N.E₂ := by rw [← hXE, ← hYE, hX_BH, hB0, smul_zero, zero_add]
    have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
      rw [hpar]
      simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    exact N.hD hdet0
  have hNn_pos : 0 < Nn := div_pos (div_pos (real_inner_self_pos.2 hB_ne) hYY_pos) (sq_pos_of_pos hu_pos)
  have hpn_pos : 0 < pn := div_pos (real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))) hYY_pos
  -- Unpack CoreRowsNT (including A.Cc ≥ 0!) and OB6
  have hC_raw := hCR hs hq hJ hm1ne
  dsimp only at hC_raw
  obtain ⟨hYT_raw, hUY_raw, hEP_raw, hOAP_raw, hAXn_raw, hAXp_raw, hAC_raw, hW18_raw, -, -, hZV_raw, hv_raw, hflt_raw, hfge_raw⟩ := hC_raw
  have hBC_raw : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.2
  have eA : x 2 - x 1 = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
    have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
      dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [eA0, hX_BH', hZ_BH]
    have hcY : -c * (ε * (x_ - E)) + -e + k * v = k * w - C * x_ - ε * E := by
      rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]
      dsimp only [C]; linarith only [hεE]
    calc (-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v)
        = k • H_v + ((-c) * (ε / u) + k * (1 / g)) • B_old + (-c * (ε * (x_ - E)) + -e + k * v) • Y_v := by module
      _ = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
          rw [hcY]; congr 2; dsimp only [C, u, g, ε]; field_simp [hs1_ne, hne_g]; ring_nf
  have eC : x 5 - x 6 = (-(1 + ε) / u) • B_old + (1 - ((1 + ε) * x_ + J - ε * E)) • Y_v := by
    have h1' : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
    have hR : x 6 - x 1 = s • X + t • Y_v := by
      dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
    rw [h1', hR, show Y_v - (s • X + t • Y_v) = (-s) • X + (1 - t) • Y_v by module, hX_BH']
    have hcoef1 : -s * (ε / u) = -(1 + ε) / u := by dsimp only [ε]; field_simp [hs1_ne]; ring
    have hcoef2 : -s * (ε * (x_ - E)) + (1 - t) = 1 - ((1 + ε) * x_ + J - ε * E) := by
      dsimp only [J, x_, ε]; field_simp [hs1_ne]; ring
    rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
  obtain ⟨hYT_sc, hUY_raw_sc, hUY_sc, hv_le, hOB_sc, hCP_sc, hAC_sc, hEP_sc, hZV_sc, hAX_neg_sc, hAX_pos_sc⟩ : (w ≤ (a - h) / (s - 1) / h * x_) ∧ (s * nu + t ≤ v) ∧ (t - e / (g / (s - 1)) + x_ ≤ w) ∧ (a * v ≤ b) ∧ ((1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))))) ∧ (w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) ≤ (1 + ε) * Dn) ∧ ((1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) ≥ (1 + ε) * (k * Dn - C * Nn)) ∧ ((a - h) / (s - 1) / h * Dn + ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln) ∧ (Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn) ∧ (nu ≤ 0 → k * Dn - (c - k) / (s - 1) * Nn + (x_ - e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0) ∧ (0 ≤ nu → k * Dn - (c - k) / (s - 1) * Nn ≤ 0) :=
    a28w_scalar hYT_raw hUY_raw hEP_raw hAXn_raw hAXp_raw hAC_raw hZV_raw hv_raw hBC_raw hge H
      hs1_ne hε_pos hg_pos hne_g hu_pos hE_eq_u hYY_pos hYY_ne hCP_raw hZY hXY hYZ hYX hBY hYB hHY
      hYH hBB hBH hHB hHH hX_BH hZ_BH hX_BH' hP_BH hnu_eq eA eC
  -- Apply WallA64.a64_basic (6)–(9)
  obtain ⟨hx_pos, hx_le_w, hw_ub, hv_ub, hz_pos, hz_le1,
          hN_le_w, hN_le_D, hD_lb_ex, hD_le_RN, -, hRD_le_L, hL_le_Rstar_old,
          -, hD_Ckw⟩ :=
    WallA64.a64_basic H.ha H.hb H.he H.hh H.hk hs ht hba hδ_nn' hJ_pos' hR1' hck
      rfl (by rw [hE_eq_u]) hYT_sc hUY_sc hv_le hOB_sc hCP_sc hEP_sc hZV_sc hAX_neg_sc hAX_pos_sc hNn_pos
  have hw_pos : 0 < w := lt_of_lt_of_le hx_pos hx_le_w
  have hDn_pos : 0 < Dn := lt_of_lt_of_le hNn_pos hN_le_D
  obtain ⟨hR_eq_sc, hL_le_Rstar, hδ_imp', hz_le1'⟩ : ((a - h) / (s - 1) / h = R) ∧ (Ln ≤ R * Dn + ε * (R * Nn - Dn)) ∧ (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) ≤ 1 / (s - 1) * ((a - h) / (s - 1) - h)) ∧ (1 - (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1) :=
    a28w_delta x H hs1_ne hε_pos hg_pos hR1 hE_eq_u hYT_sc hEP_sc hZV_sc hz_le1 hN_le_w hN_le_D
      hw_pos
  -- Apply a28_scale (11)–(13)
  obtain ⟨hr_h, hε_lt, hrh_lt, hr_lt, hδ_lt, hD_lb, hzv_gt, hzv_ge_aw, hdenom, hv_ub_a, _, _, hz_le_1d⟩ :=
    a28_scale hge H.hb H.hh h1 hs hδ_nn' hE_pos' hE_lt1' rfl (by rw [hE_eq_u])
      hUY_raw_sc (hE01 hs hq hJ hm1ne) hw_pos hw_ub hv_ub hx_le_w hD_lb_ex hYT_sc hδ_imp' hz_le1' hR1'
  -- Stronger D > 0.8931 w (from 27/28 / 1.0785 = 0.8941 > 0.8931)
  obtain ⟨hD_lb_945, hOA_sc, hXP_pos, hN_cy_le_w⟩ : (8931 / 10000 * w < Dn) ∧ ((k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (1 - δ - r * x_ + h * w - (k * w - C * x_ - ε * E)) * w) ∧ (0 < ⟪X, P⟫ / YY) ∧ ((1 + ε) * Nn ≤ (1 - ((1 + ε) * x_ + J - ε * E)) * w) :=
    a28w_D_lb N hOAP_raw hge hq hJ hs ht H h1 hm1ne hE01 hs1_pos hs1_ne hε_pos hg_pos hne_g hu_pos
      hδ_nn hE_eq_u hYY_pos hCP_raw hYP hBY hHY hYH hBH hHH hZ_BH hX_BH' hP_BH hnu_eq hεE hUY_raw_sc
      hOB_sc hD_lb_ex hw_pos hv_ub_a hz_le_1d
  -- Bounds for `k` and `R`: `k < 1` or `1 ≤ k`
  have hlt (hk1 : k < 1) : 884 / 1000 < k ∧ R < 326 / 100 :=
    a28w_k_lt_one hW18_raw hge hq hJ hs H h1 hhk hm1ne hK2S hs1_ne hε_pos hg_pos hne_g
      hu_pos hE_pos hR1 hr_pos hE_lt1 hδ_nn hYY_pos hBY hYB hHY hBB hHB hZ_BH hX_BH' hnu_eq hNn_pos
      hx_pos hN_le_w hD_lb_ex hD_le_RN hRD_le_L hD_Ckw hw_pos hDn_pos hε_lt hrh_lt hδ_lt hzv_gt
      hzv_ge_aw hdenom hv_ub_a hOA_sc hk1
  have hge1 (hk1 : 1 ≤ k) : k < 1038 / 1000 ∧ R < 326 / 100 :=
    a28w_one_le_k hAK hge hq hJ hs H hm1ne hK2S hSZS hFar hs1_ne hε_pos hg_pos hne_g
      hu_pos hE_pos hR1 hE_lt1 hδ_nn hε_lt hrh_lt hk1
  have hkR : 884 / 1000 < k ∧ R < 326 / 100 := by
    rcases lt_or_ge k 1 with hk1 | hk1
    · exact hlt hk1
    · exact ⟨by linarith only [hk1], (hge1 hk1).2⟩
  have hR : NeedleMotion.NeedleRows N :=
    NeedleMotion.needleRows_of_core N hCR hs hq hJ hm1ne hha hck hhk h1 H.he (hK2S hs hq hJ hm1ne).1
      (hδ_of hs hq hJ hm1ne) (by linarith only [hgn.1, H.ht]) ht hCP_raw hBC_raw
  exact hN.2 (NeedleMotion.a28_needle_motion hR H.hb hge hε_lt hR1 hkR.2 hkR.1 (by rw [sub_div]; exact hw_ub)
    (fun hk1 => ⟨hHyp hs hq hJ hm1ne hk1, hE01 hs hq hJ hm1ne⟩)
    (fun hk1 => ⟨(hge1 hk1).1.le, hBK1 hs hq hJ hm1ne hk1, hSZS hs hq hJ hm1ne hk1, (hAK hs hq hJ hm1ne hk1).2,
      hFar hs hq hJ hm1ne hk1, hfge_raw hk1⟩))

end Minimality.H29.WallA28
