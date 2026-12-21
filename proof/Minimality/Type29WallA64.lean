module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185
public import Minimality.Type29WallNeedle
public import Minimality.Type29WallAK

/-!
# Type 29: Finite cutoff `a < 64` (`WallA64N`, Astra `A193` §1–§2, `HT498a`)

On the main side, off the two ties, `64 ≤ a` implies Rupert via the explicit
needle gap `(23)` with NO fitted box constants and NO hypothesis on `R`.

Split into committed steps:
1. Scalar estimates `a64_basic`, `a64_scale`, `a64_ratio_lt`, `a64_ratio_ge`,
   `a64_excursion_lt`, `a64_excursion_ge`, and the tangent-line gap `a64_gap` `(23)`.
2. `WallA64LtN` / `wallA64Lt_of` (`k < 1` half — needs no `WallAKN`).
3. `WallA64N` / `wallA64_of` (full `a < 64`, adding `k ≥ 1` via `WallAK.WallAKN`).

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

namespace Minimality.H29.WallA64

/-! ## Step 1: Scalar estimates (`A193` §1a–§1e and §2a, §2c) -/

/-- Tangent-line upper bound on `√(1 - y / 2.97)` for `1 ≤ y ≤ 2.9` (`A193` §2c). -/
lemma sqrt_bound_a64 {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ (29 : ℝ) / 10) :
    √(1 - y / ((297 : ℝ) / 100)) ≤ (815 : ℝ) / 1000 - (20 : ℝ) / 100 * (y - 1) := by
  have hr_nn : 0 ≤ (815 : ℝ) / 1000 - (20 : ℝ) / 100 * (y - 1) := by linarith only [hy2]
  have hl_nn : 0 ≤ 1 - y / ((297 : ℝ) / 100) := by linarith only [hy2]
  have hsq : 1 - y / ((297 : ℝ) / 100) ≤ ((815 : ℝ) / 1000 - (20 : ℝ) / 100 * (y - 1)) ^ 2 := by
    nlinarith only [sq_nonneg (y - 1), hy1, hy2]
  have hs_sq : (√(1 - y / ((297 : ℝ) / 100))) ^ 2 = 1 - y / ((297 : ℝ) / 100) :=
    Real.sq_sqrt hl_nn
  nlinarith only [hsq, hs_sq, Real.sqrt_nonneg (1 - y / ((297 : ℝ) / 100)), hr_nn]

/-- **`a64_gap`** (`A193` §2c `(23)`): strict needle gap on `1 ≤ y ≤ 2.9`. -/
theorem a64_gap {y K1 d0 : ℝ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ (29 : ℝ) / 10)
    (hK1_lo : 1 ≤ K1)
    (hcase : (K1 = 1 ∧ d0 = (18 : ℝ) / 100) ∨
             (K1 ≤ (1016 : ℝ) / 1000 ∧ d0 = (5 : ℝ) / 1000)) :
    K1 * √(1 - y / ((297 : ℝ) / 100)) +
      (107 : ℝ) / 800 * ((K1 + (83 : ℝ) / 1000) * (y + (33 : ℝ) / 1000) + d0) < 1 := by
  have hsb := sqrt_bound_a64 hy1 hy2
  have hK1_pos : 0 < K1 := by linarith only [hK1_lo]
  have h1 : K1 * √(1 - y / ((297 : ℝ) / 100)) ≤
      K1 * ((815 : ℝ) / 1000 - (20 : ℝ) / 100 * (y - 1)) :=
    mul_le_mul_of_nonneg_left hsb hK1_pos.le
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hK1_hi, rfl⟩
  · nlinarith only [h1, hy1]
  · have hdec : (107 : ℝ) / 800 * (K1 + (83 : ℝ) / 1000) < (20 : ℝ) / 100 * K1 := by
      nlinarith only [hK1_lo, hK1_hi]
    have hy_term : ((107 : ℝ) / 800 * (K1 + (83 : ℝ) / 1000) - (20 : ℝ) / 100 * K1) * (y - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hdec]) (by linarith only [hy1])
    have h_at1 : K1 * ((815 : ℝ) / 1000) +
        (107 : ℝ) / 800 * ((K1 + (83 : ℝ) / 1000) * (1033 : ℝ) / 1000 + (5 : ℝ) / 1000) < 1 := by
      nlinarith only [hK1_hi]
    nlinarith only [h1, hy_term, h_at1]

/-- **`a64_basic`** (`A193` §1a `(6)–(9)`): basic Gram estimates in the `(s - 1)`-rescaled frame. -/
theorem a64_basic {a b h c e k s t nu v w x_ N D L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hh : 0 < h) (hk : 0 < k)
    (hs1 : 1 < s) (ht_pos : 0 < t) (ht1 : t < 1)
    (hh1 : h ≤ 1) (hhk : h < k) (hba : b < a)
    (hδ_nn : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))))
    (hJ_pos : 0 < t - e / ((1 + c - k) / (s - 1)))
    (hR1 : 1 < (a - h) / (s - 1) / h)
    (hck : k < c)
    (hw_def : w = v - nu) (hx_def : x_ = (s - 1) * nu + e / ((1 + c - k) / (s - 1)))
    (hYT : w ≤ (a - h) / (s - 1) / h * x_)
    (hUY : t - e / ((1 + c - k) / (s - 1)) + x_ ≤ w)
    (hv_le : a * v ≤ b)
    (hOB : (1 + 1 / (s - 1)) * N ≤ (t + (s - 1) * nu) * (1 - ((1 + 1 / (s - 1)) * x_ + (t - e / ((1 + c - k) / (s - 1))) - 1 / (s - 1) * (e / ((1 + c - k) / (s - 1))))))
    (hCP : w * (1 - ((1 + 1 / (s - 1)) * x_ + (t - e / ((1 + c - k) / (s - 1))) - 1 / (s - 1) * (e / ((1 + c - k) / (s - 1))))) ≤ (1 + 1 / (s - 1)) * D)
    (hEP : (a - h) / (s - 1) / h * D + ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1)))) / h) * w ≤ L)
    (hZV : L ≤ ((a - h) / (s - 1) / h - 1 / (s - 1)) * D + (a - h) / (s - 1) / h * (1 / (s - 1)) * N)
    (hAX_neg : nu ≤ 0 → k * D - (c - k) / (s - 1) * N + (x_ - e / ((1 + c - k) / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - 1 / (s - 1) * (e / ((1 + c - k) / (s - 1)))) ≤ 0)
    (hAX_pos : 0 ≤ nu → k * D - (c - k) / (s - 1) * N ≤ 0)
    (hN_pos : 0 < N) :
    let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let C := (c - k) * ε; let r := (a - h) * ε; let R := r / h
    let E := e / u; let δ := 1 - b - r * E; let J := t - E
    let z := 1 - δ - r * x_ + h * w
    let Rstar := R + ε * (R - 1)
    0 < x_ ∧ x_ ≤ w ∧ w ≤ 1 / a ∧ v ≤ b / a ∧ 0 < z ∧ z ≤ 1 ∧
    N ≤ w ∧ N ≤ D ∧ (1 - v) * w / (1 + ε) ≤ D ∧
    D ≤ R * N ∧ δ ≤ r * ε ∧ R * D ≤ L ∧ L ≤ Rstar * D ∧
    k * D ≤ C * N + k * w ∧ D ≤ (C / k + 1) * w := by
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set R := r / h
  set E := e / u; set δ := 1 - b - r * E; set J := t - E
  set z := 1 - δ - r * x_ + h * w
  set Rstar := R + ε * (R - 1)
  have hs1_ne : s - 1 ≠ 0 := by linarith only [hs1]
  have hε_eq : ε = 1 / (s - 1) := rfl
  have hu_eq : g / (s - 1) = u := by dsimp only [u, ε]; ring
  have hC_eq : (c - k) / (s - 1) = C := by dsimp only [C, ε]; ring
  have hr_eq : (a - h) / (s - 1) = r := by dsimp only [r, ε]; ring
  have hE_eq : e / ((1 + c - k) / (s - 1)) = E := by
    show e / (g / (s - 1)) = e / u; rw [hu_eq]
  have hJ_eq : t - e / ((1 + c - k) / (s - 1)) = J := by dsimp only [J]; rw [hE_eq]
  have hR_eq : (a - h) / (s - 1) / h = R := by dsimp only [R]; rw [hr_eq]
  have hδ_eq : 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))) = δ := by
    dsimp only [δ]; rw [hr_eq, hE_eq]
  have hδ_nn' : 0 ≤ δ := hδ_eq ▸ hδ_nn
  have hJ_pos' : 0 < J := hJ_eq ▸ hJ_pos
  have hR1' : 1 < R := hR_eq ▸ hR1
  have hYT' : w ≤ R * x_ := by rwa [hR_eq] at hYT
  have hUY' : J + x_ ≤ w := by rwa [hJ_eq] at hUY
  have hx_def' : x_ = (s - 1) * nu + E := by rwa [hE_eq] at hx_def
  have hε_pos : 0 < ε := div_pos one_pos (by linarith only [hs1])
  have hg1 : 1 < g := by dsimp only [g]; linarith only [hck]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos he hu_pos
  have hE_lt_t : E < t := by dsimp only [J] at hJ_pos'; linarith only [hJ_pos']
  have hE_lt1 : E < 1 := lt_trans hE_lt_t ht1
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1'
  have hr_pos : 0 < r := by
    have : r = h * R := by dsimp only [R]; field_simp [hh.ne']
    rw [this]; exact mul_pos hh hR_pos
  -- (6): 0 < x_ ≤ w ≤ 1/a, v ≤ b/a < 1, 0 < z ≤ 1
  have hxw : x_ ≤ w := by linarith only [hUY', hJ_pos']
  have hx_pos : 0 < x_ := by
    have h1 : J ≤ (R - 1) * x_ := by linarith only [hYT', hUY']
    exact pos_of_mul_pos_right (lt_of_lt_of_le hJ_pos' h1) (by linarith only [hR1'])
  have hw_pos : 0 < w := lt_of_lt_of_le hx_pos hxw
  have hv_ub : v ≤ b / a := by rw [le_div_iff₀ ha]; linarith only [hv_le]
  have hv_lt1 : v < 1 := lt_of_le_of_lt hv_ub ((div_lt_one ha).mpr hba)
  have hz_eq : z = b - (a - h) * v + a * w := by
    have hrx : r * x_ = (a - h) * nu + r * E := by
      dsimp only [r, ε]; rw [hx_def']; field_simp [hs1_ne]
    dsimp only [z, δ]; rw [hw_def]; linarith only [hrx]
  have hz_pos : 0 < z := by
    have h2 : a * w > 0 := mul_pos ha hw_pos
    have : b - (a - h) * v ≥ h * (b / a) := by
      have : (a - h) * v ≤ (a - h) * (b / a) :=
        mul_le_mul_of_nonneg_left hv_ub (by
          have : 0 < a - h := pos_of_mul_pos_left hr_pos hε_pos.le; linarith)
      have heq : b - (a - h) * (b / a) = h * (b / a) := by field_simp [ha.ne']; ring
      linarith only [this, heq]
    nlinarith only [hz_eq, this, h2, mul_pos hh (div_pos hb ha)]
  have hz_le1 : z ≤ 1 := by
    have h1 : h * w - r * x_ ≤ 0 := by
      have : r = h * R := by dsimp only [R]; field_simp [hh.ne']
      rw [this]; nlinarith only [hYT', hh]
    dsimp only [z]; linarith only [h1, hδ_nn']
  have hw_ub : w ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    have h1 : 0 < a - h := pos_of_mul_pos_left hr_pos hε_pos.le
    have h2 : b - (a - h) * v ≥ 0 := by
      have : (a - h) * v ≤ (a - h) * (b / a) := mul_le_mul_of_nonneg_left hv_ub h1.le
      have : b - (a - h) * (b / a) = h * (b / a) := by field_simp [ha.ne']; ring
      nlinarith only [‹(a - h) * v ≤ (a - h) * (b / a)›, this, mul_pos hh (div_pos hb ha)]
    linarith only [hz_eq, hz_le1, h2]
  -- (7): N ≤ w, N ≤ D, (1-v) w / (1+ε) ≤ D
  set by_ := t + (s - 1) * nu
  set cy_ := 1 - ((1 + ε) * x_ + J - ε * E)
  have hby_eq : by_ = J + x_ := by dsimp only [by_, J]; rw [hx_def']; ring
  have hby_pos : 0 < by_ := by rw [hby_eq]; linarith only [hJ_pos', hx_pos]
  have hby_le_w : by_ ≤ w := by rw [hby_eq]; exact hUY'
  have hcy_ge : 1 - v ≤ cy_ := by
    have hQ_eq : (1 + ε) * x_ + J - ε * E = v - (w - (J + x_)) := by
      have : ε * (x_ - E) = nu := by
        dsimp only [ε]; rw [hx_def']; field_simp [hs1_ne]; ring
      rw [hw_def]; linarith only [this]
    dsimp only [cy_]; rw [hQ_eq]; linarith only [hUY']
  have hcy_pos : 0 < cy_ := lt_of_lt_of_le (by linarith only [hv_lt1]) hcy_ge
  have hcy_lt : cy_ < 1 + ε := by
    dsimp only [cy_]
    have : 0 < (1 + ε) * x_ := mul_pos (by linarith only [hε_pos]) hx_pos
    linarith only [this, hJ_pos', mul_lt_mul_of_pos_left hE_lt1 hε_pos]
  have hOB' : (1 + ε) * N ≤ by_ * cy_ := by
    dsimp only [by_, cy_]
    rw [hε_eq, ← hJ_eq, ← hE_eq]; exact hOB
  have hCP' : w * cy_ ≤ (1 + ε) * D := by
    dsimp only [cy_]
    rw [hε_eq, ← hJ_eq, ← hE_eq]; exact hCP
  have hN_le_D : N ≤ D := by
    have h2 : by_ * cy_ ≤ w * cy_ := mul_le_mul_of_nonneg_right hby_le_w hcy_pos.le
    exact le_of_mul_le_mul_left (le_trans hOB' (le_trans h2 hCP')) (by linarith only [hε_pos])
  have hN_le_w : N ≤ w := by
    have h2 : by_ * cy_ ≤ w * (1 + ε) :=
      le_trans (mul_le_mul_of_nonneg_right hby_le_w hcy_pos.le)
        (mul_le_mul_of_nonneg_left hcy_lt.le hw_pos.le)
    exact le_of_mul_le_mul_left (le_trans hOB' (h2.trans_eq (mul_comm w (1 + ε)))) (by linarith only [hε_pos])
  have hD_lb : (1 - v) * w / (1 + ε) ≤ D := by
    rw [div_le_iff₀ (by linarith only [hε_pos])]
    have h4 : (1 - v) * w ≤ w * cy_ := by
      have := mul_le_mul_of_nonneg_right hcy_ge hw_pos.le; linarith only [this]
    linarith only [hCP', h4]
  have hD_pos : 0 < D := lt_of_lt_of_le hN_pos hN_le_D
  -- (8): D ≤ R * N, δ ≤ r * ε, R * D ≤ L ≤ Rstar * D
  have hEP' : R * D + (R * x_ - w + δ / h) * w ≤ L := by
    rw [← hR_eq, ← hδ_eq]; exact hEP
  have hRD_le_L : R * D ≤ L := by
    have h1 : 0 ≤ R * x_ - w := by linarith only [hYT']
    have h2 : 0 ≤ δ / h := div_nonneg hδ_nn' hh.le
    nlinarith only [hEP', h1, h2, hw_pos]
  have hZV' : L ≤ (R - ε) * D + R * ε * N := by
    rw [← hR_eq, hε_eq]; exact hZV
  have hD_le_RN : D ≤ R * N := by
    have h1 : R * D ≤ (R - ε) * D + R * ε * N := le_trans hRD_le_L hZV'
    have h2 : D * ε ≤ (R * N) * ε := by linarith only [h1]
    exact le_of_mul_le_mul_right h2 hε_pos
  have hδ_ub : δ ≤ r * ε := by
    have h1 : (δ / h) * w ≤ ε * (R * N - D) := by
      have : 0 ≤ R * x_ - w := by linarith only [hYT']
      nlinarith only [hEP', hZV', this, hw_pos]
    have h2 : R * N - D ≤ R * w := by nlinarith only [hN_le_w, hR_pos, hD_pos]
    have h3 : (δ / h) * w ≤ (ε * R) * w := le_trans h1 (by nlinarith only [h2, hε_pos])
    have h4 : δ / h ≤ ε * R := le_of_mul_le_mul_right h3 hw_pos
    have h5 : h * (δ / h) ≤ h * (ε * R) := mul_le_mul_of_nonneg_left h4 hh.le
    have hl : h * (δ / h) = δ := mul_div_cancel₀ _ hh.ne'
    have hr : h * (ε * R) = r * ε := by dsimp only [R]; field_simp [hh.ne']
    linarith only [h5, hl, hr]
  have hL_le_Rstar : L ≤ Rstar * D := by
    have h1 : R * ε * N ≤ R * ε * D := mul_le_mul_of_nonneg_left hN_le_D (mul_pos hR_pos hε_pos).le
    dsimp only [Rstar]; linarith only [hZV', h1]
  -- (9): k * D ≤ C * N + k * w and D ≤ (C / k + 1) * w
  have hkD_ub : k * D ≤ C * N + k * w := by
    rcases le_or_gt 0 nu with hnu_nn | hnu_neg
    · have h0 : k * D - C * N ≤ 0 := by rw [← hC_eq]; exact hAX_pos hnu_nn
      linarith only [h0, mul_pos hk hw_pos]
    · have h0 : k * D - C * N + (x_ - E) * (k * w - C * x_ - ε * E) ≤ 0 := by
        rw [← hC_eq, ← hE_eq, hε_eq]; exact hAX_neg hnu_neg.le
      have hEx_nn : 0 ≤ E - x_ := by
        have : (s - 1) * nu < 0 := mul_neg_of_pos_of_neg (by linarith only [hs1]) hnu_neg
        rw [hx_def']; linarith only [this]
      have hEx_le1 : E - x_ ≤ 1 := by linarith only [hE_lt1, hx_pos]
      have hC_nn : 0 ≤ C := mul_nonneg (by linarith only [hck]) hε_pos.le
      have hAy_ub : k * w - C * x_ - ε * E ≤ k * w := by
        linarith only [mul_nonneg hC_nn hx_pos.le, mul_pos hε_pos hE_pos]
      have h1 : (E - x_) * (k * w - C * x_ - ε * E) ≤ k * w :=
        le_trans (mul_le_mul_of_nonneg_left hAy_ub hEx_nn)
          (le_trans (mul_le_mul_of_nonneg_right hEx_le1 (mul_pos hk hw_pos).le) (by ring_nf; rfl))
      linarith only [h0, h1]
  have hD_Ckw : D ≤ (C / k + 1) * w := by
    have h1 : k * D ≤ (C + k) * w := by
      have hC_nn : 0 ≤ C := mul_nonneg (by linarith only [hck]) hε_pos.le
      linarith only [hkD_ub, mul_le_mul_of_nonneg_left hN_le_w hC_nn]
    calc D = k * D / k := by field_simp [hk.ne']
      _ ≤ (C + k) * w / k := div_le_div_of_nonneg_right h1 hk.le
      _ = (C / k + 1) * w := by field_simp [hk.ne']
  exact ⟨hx_pos, hxw, hw_ub, hv_ub, hz_pos, hz_le1,
         hN_le_w, hN_le_D, hD_lb, hD_le_RN, hδ_ub, hRD_le_L, hL_le_Rstar,
         hkD_ub, hD_Ckw⟩

/-- **`a64_scale`** (`A193` §1b `(10)–(11)`): `E01` + `64 ≤ a` forces `s > 31.7`,
    `ε < 0.033`, `r ≤ h + 1.05 ≤ 2.05`, `δ < 0.068`, `z - v > 0.883`. -/
theorem a64_scale {a b h c e k s t nu v w x_ : ℝ}
    (ha64 : 64 ≤ a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs1 : 1 < s) (hck : k < c) (hδ_nn : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))))
    (hE_pos : 0 < e / ((1 + c - k) / (s - 1)))
    (hw_def : w = v - nu) (hx_def : x_ = (s - 1) * nu + e / ((1 + c - k) / (s - 1)))
    (hUY_raw : s * nu + t ≤ v)
    (hE01 : (1 - t) * a ≤ s * (b + h))
    (hw_ub : w ≤ 1 / a) (hv_ub : v ≤ b / a) (hw_pos : 0 < w)
    (hδ_ub : 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))) ≤ (a - h) / (s - 1) * (1 / (s - 1)))
    (hx_le_w : x_ ≤ w) (hz_le1 : 1 - (1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1)
    (hR1 : 1 < (a - h) / (s - 1) / h) :
    let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let r := (a - h) * ε; let E := e / u
    let δ := 1 - b - r * E; let z := 1 - δ - r * x_ + h * w
    r - h ≤ (1 + ε) * z / (1 - v) ∧
    (317 : ℝ) / 10 < s ∧
    ε < (33 : ℝ) / 1000 ∧
    r ≤ h + (105 : ℝ) / 100 ∧
    r ≤ (205 : ℝ) / 100 ∧
    δ < (68 : ℝ) / 1000 ∧
    (883 : ℝ) / 1000 < z - v ∧
    v ≤ (1 : ℝ) / 64 ∧
    w ≤ (1 : ℝ) / 64 := by
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set r := (a - h) * ε; set E := e / u
  set δ := 1 - b - r * E; set z := 1 - δ - r * x_ + h * w
  have ha_pos : 0 < a := by linarith only [ha64]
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
  have hδ_ub' : δ ≤ r * ε := by rw [← hδ_eq, ← hr_eq]; exact hδ_ub
  have hz_le1' : z ≤ 1 := by dsimp only [z]; rw [← hδ_eq, ← hr_eq]; exact hz_le1
  have hR_eq : (a - h) / (s - 1) / h = r / h := by rw [hr_eq]
  have hr_pos : 0 < r := by
    have : 1 < r / h := hR_eq ▸ hR1
    have : h < r := (one_lt_div hh).mp this
    linarith only [hh, this]
  have hb_le1 : b ≤ 1 := by nlinarith only [hδ_nn', hr_pos, hE_pos']
  have hv_64 : v ≤ (1 : ℝ) / 64 := by
    have h1 : b / a ≤ 1 / 64 := by
      rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 64)]
      nlinarith only [hb_le1, ha64]
    exact le_trans hv_ub h1
  have hw_64 : w ≤ (1 : ℝ) / 64 := by
    have h1 : 1 / a ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) ha64
    exact le_trans hw_ub h1
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_64]
  have hz_eq : z = b - a * nu + h * v := by
    have hx_def' : x_ = (s - 1) * nu + E := by rwa [hE_eq] at hx_def
    have hrx : r * x_ = (a - h) * nu + r * E := by
      dsimp only [r, ε]; rw [hx_def']; field_simp [hs1_pos.ne']
    dsimp only [z, δ]; rw [hw_def]; linarith only [hrx]
  -- (10): a (1 - v) ≤ s (z + h (1 - v)) ⇒ r - h ≤ (1 + ε) z / (1 - v)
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
  -- (11): s > 31.7, ε < 0.033, r ≤ h + 1.05 ≤ 2.05, δ < 0.068, z - v > 0.883
  have hs_gt : (317 : ℝ) / 10 < s := by
    have hz_1 : z + h * (1 - v) ≤ 1 + (1 - v) := by nlinarith only [hz_le1', hh1, h1mv_pos]
    have h2 : s * (z + h * (1 - v)) ≤ s * (1 + (1 - v)) :=
      mul_le_mul_of_nonneg_left hz_1 hs_pos.le
    have h3 : 64 * (1 - v) ≤ s * (1 + (1 - v)) := by
      have := mul_le_mul_of_nonneg_right ha64 h1mv_pos.le; linarith only [hE01', h2, this]
    -- Divide by (1 - v): 64 ≤ s * (1 + 1/(1-v)) ≤ s * (1 + 64/63) = s * 127/63
    have h4 : 64 * ((63 : ℝ) / 64) ≤ s * (1 + (63 : ℝ) / 64) := by
      have : (63 : ℝ) / 64 ≤ 1 - v := by linarith only [hv_64]
      nlinarith only [h3, this, hs_pos]
    linarith only [h4]
  have hε_lt : ε < (33 : ℝ) / 1000 := by
    dsimp only [ε]; rw [div_lt_div_iff₀ hs1_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith only [hs_gt]
  have hr_hh : r ≤ h + (105 : ℝ) / 100 := by
    have h1 : (1 + ε) * z / (1 - v) ≤ (105 : ℝ) / 100 := by
      rw [div_le_iff₀ h1mv_pos]
      have hzε : (1 + ε) * z ≤ 1 + ε := by nlinarith only [hz_le1', hε_pos]
      linarith only [hzε, hε_lt, hv_64]
    linarith only [hr_h, h1]
  have hr_le : r ≤ (205 : ℝ) / 100 := by linarith only [hr_hh, hh1]
  have hδ_lt : δ < (68 : ℝ) / 1000 := by nlinarith only [hδ_ub', hr_le, hε_lt, hr_pos, hε_pos]
  have hzv_gt : (883 : ℝ) / 1000 < z - v := by
    have h1 : r * x_ ≤ r * w := mul_le_mul_of_nonneg_left hx_le_w hr_pos.le
    have hw_nn : 0 ≤ w := hw_pos.le
    have h2 : r * w ≤ (205 : ℝ) / 100 * ((1 : ℝ) / 64) :=
      mul_le_mul hr_le hw_64 hw_nn (by norm_num)
    dsimp only [z]
    have hhw_nn : 0 ≤ h * w := mul_nonneg hh.le hw_nn
    linarith only [hδ_lt, h1, h2, hhw_nn, hv_64]
  exact ⟨hr_h, hs_gt, hε_lt, hr_hh, hr_le, hδ_lt, hzv_gt, hv_64, hw_64⟩

/-- **`a64_wall18_lt`** (`A193` §1c `(12)`): on `k < 1`, Wall18 forces
    `1 - k ≤ 0.041 * (1 - h) * (3.14 + h)` and hence `0.87 < k`. -/
theorem a64_wall18_lt {a b h c e k s w N D z v : ℝ}
    (ha64 : 64 ≤ a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hh : 0 < h) (hh1 : h ≤ 1)
    (hk : 0 < k) (hk1 : k < 1) (hhk : h < k) (hca : c < a) (hck : k < c)
    (hs1 : 1 < s) (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a)
    (hN_le_w : N ≤ w) (hD_Ckw : D ≤ ((c - k) * (1 / (s - 1)) / k + 1) * w)
    (hε_lt : 1 / (s - 1) < (33 : ℝ) / 1000)
    (hr_hh : (a - h) * (1 / (s - 1)) ≤ h + (105 : ℝ) / 100)
    (hδ_lt : 1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))) < (68 : ℝ) / 1000)
    (hzv_gt : (883 : ℝ) / 1000 < z - v)
    (hden_pos : 0 < c * (1 - h) - a * (1 - k))
    (hW18 : ((b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)) / (1 / (s - 1)) -
        e / ((1 + c - k) * (1 / (s - 1)))) * (z - v) ≤
      ((a - h) * (1 / (s - 1)) + 1 / (s - 1)) * N + (1 - h) * D) :
    1 - k ≤ (41 : ℝ) / 1000 * (1 - h) * ((314 : ℝ) / 100 + h) ∧
    (87 : ℝ) / 100 < k := by
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set E := e / u
  set δ := 1 - b - r * E; set n := 1 - k; set B0 := 1 - h
  have ha_pos : 0 < a := by linarith only [ha64]
  have hε_pos : 0 < ε := div_pos one_pos (by linarith only [hs1])
  have hg_pos : 0 < g := by dsimp only [g]; linarith only [hck]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos he hu_pos
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; linarith only [hh1]
  have hn_pos : 0 < n := by dsimp only [n]; linarith only [hk1]
  have hC_lt_r : C < r := by dsimp only [C, r]; nlinarith only [hca, hhk, hε_pos]
  have hC_pos : 0 < C := mul_pos (by linarith only [hck]) hε_pos
  have hden_ub : c * B0 - a * n < a * (k - h) := by
    have hB0_pos : 0 < B0 := by
      by_contra hB0z; push Not at hB0z
      have : B0 = 0 := le_antisymm hB0z hB0_nn
      rw [this] at hden_pos; nlinarith only [ha_pos, hn_pos, hden_pos]
    have : c * B0 < a * B0 := mul_lt_mul_of_pos_right hca hB0_pos
    dsimp only [B0, n] at this ⊢; linarith only [this]
  have hlam_lb : n * (1 - δ) ≤ ε * (c * B0 - a * n) * ((b * n + e * B0) / (c * B0 - a * n) / ε - E) := by
    have h1 : (b * n + e * B0) / (c * B0 - a * n) / ε - E =
        n * (b + (a + 1 - h) * ε * E) / (ε * (c * B0 - a * n)) := by
      have heqE : ε * E = e / g := by dsimp only [E, u]; field_simp [hε_pos.ne', hg_pos.ne']
      rw [mul_assoc, heqE]
      have hne : c * B0 - a * n ≠ 0 := hden_pos.ne'
      dsimp only [E, u]
      have hE' : e / (g * ε) = e / g / ε := by field_simp [hε_pos.ne', hg_pos.ne']
      rw [hE']
      calc (b * n + e * B0) / (c * B0 - a * n) / ε - e / g / ε
          = ((b * n + e * B0) / (c * B0 - a * n) - e / g) / ε := by ring
        _ = (g * (b * n + e * B0) - e * (c * B0 - a * n)) / (ε * g * (c * B0 - a * n)) := by
            field_simp [hne, hg_pos.ne', hε_pos.ne']
            rw [sub_div, mul_div_cancel_right₀ _ (by rwa [show B0 * c - n * a = c * B0 - a * n by ring])]
        _ = n * (b + (a + 1 - h) * (e / g)) / (ε * (c * B0 - a * n)) := by
            have hnum : g * (b * n + e * B0) - e * (c * B0 - a * n) =
                n * (g * b + (a + 1 - h) * e) := by
              dsimp only [g, B0, n]; ring
            rw [hnum]; field_simp [hne, hg_pos.ne', hε_pos.ne']
    rw [h1, mul_div_cancel₀ _ (mul_pos hε_pos hden_pos).ne']
    have h2 : r * E ≤ (a + 1 - h) * ε * E := by
      have h1' : a - h ≤ a + 1 - h := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' hε_pos.le) hE_pos.le
    dsimp only [δ]
    exact mul_le_mul_of_nonneg_left (by linarith only [h2]) hn_pos.le
  have hrhs_ub : ((r + ε) * N + B0 * D) ≤ (r + ε + B0 * (C / k + 1)) * w := by
    have hr_pos : 0 < r := lt_trans hC_pos hC_lt_r
    have h1 := mul_le_mul_of_nonneg_left hN_le_w (add_nonneg hr_pos.le hε_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hD_Ckw hB0_nn
    linarith only [h1, h2]
  have hzw_nn : 0 ≤ z - v := by linarith only [hzv_gt]
  have hW18' : ((b * n + e * B0) / (c * B0 - a * n) / ε - E) * (z - v) ≤ (r + ε) * N + B0 * D :=
    hW18
  have hstep1 : n * (1 - δ) * (z - v) ≤ ε * (a * (k - h)) * ((r + ε + B0 * (C / k + 1)) * w) := by
    have h1 := mul_le_mul_of_nonneg_right hlam_lb hzw_nn
    have h2 := mul_le_mul_of_nonneg_left (le_trans hW18' hrhs_ub) (mul_pos hε_pos hden_pos).le
    have h3 : 0 ≤ (r + ε + B0 * (C / k + 1)) * w :=
      mul_nonneg (by
        have hr_pos : 0 < r := lt_trans hC_pos hC_lt_r
        have : 0 ≤ C / k := div_nonneg hC_pos.le hk.le
        nlinarith only [hr_pos, hε_pos, hB0_nn, this]) hw_pos.le
    have h4 : ε * (c * B0 - a * n) * ((r + ε + B0 * (C / k + 1)) * w) ≤
        ε * (a * (k - h)) * ((r + ε + B0 * (C / k + 1)) * w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden_ub.le hε_pos.le) h3
    linarith only [h1, h2, h4]
  have haw_le1 : a * w ≤ 1 := by rwa [le_div_iff₀ ha_pos, mul_comm] at hw_ub
  have hstep2 : n * (1 - δ) * (z - v) ≤ ε * (k - h) * (r + ε + B0 * (C / k + 1)) := by
    have hfac_nn : 0 ≤ ε * (k - h) * (r + ε + B0 * (C / k + 1)) := by
      have hr_pos : 0 < r := lt_trans hC_pos hC_lt_r
      have : 0 ≤ C / k := div_nonneg hC_pos.le hk.le
      have : 0 ≤ r + ε + B0 * (C / k + 1) := by nlinarith only [hr_pos, hε_pos, hB0_nn, this]
      exact mul_nonneg (mul_nonneg hε_pos.le (by linarith only [hhk])) this
    calc n * (1 - δ) * (z - v)
        ≤ (ε * (k - h) * (r + ε + B0 * (C / k + 1))) * (a * w) := by linarith only [hstep1]
      _ ≤ (ε * (k - h) * (r + ε + B0 * (C / k + 1))) * 1 :=
          mul_le_mul_of_nonneg_left haw_le1 hfac_nn
      _ = ε * (k - h) * (r + ε + B0 * (C / k + 1)) := mul_one _
  have hkh_le : k - h ≤ k * B0 := by dsimp only [B0]; nlinarith only [hh, hk1]
  have hstep3 : n * (1 - δ) * (z - v) ≤ ε * B0 * (k * (r + ε) + B0 * (C + k)) := by
    have h1 : k * (r + ε + B0 * (C / k + 1)) = k * (r + ε) + B0 * (C + k) := by
      field_simp [hk.ne']
    have h2 : 0 ≤ r + ε + B0 * (C / k + 1) := by
      have hr_pos : 0 < r := lt_trans hC_pos hC_lt_r
      have : 0 ≤ C / k := div_nonneg hC_pos.le hk.le
      nlinarith only [hr_pos, hε_pos, hB0_nn, this]
    calc n * (1 - δ) * (z - v)
        ≤ ε * (k * B0) * (r + ε + B0 * (C / k + 1)) :=
          le_trans hstep2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkh_le hε_pos.le) h2)
      _ = ε * B0 * (k * (r + ε + B0 * (C / k + 1))) := by ring
      _ = ε * B0 * (k * (r + ε) + B0 * (C + k)) := by rw [h1]
  have hbr_ub : k * (r + ε) + B0 * (C + k) ≤ (314 : ℝ) / 100 + h := by
    have hr_pos : 0 < r := lt_trans hC_pos hC_lt_r
    have h1 : k * (r + ε) ≤ r + ε := by nlinarith only [hk1, hr_pos, hε_pos]
    have h2 : B0 * (C + k) ≤ B0 * (r + 1) := by nlinarith only [hB0_nn, hC_lt_r, hk1]
    have h3 : B0 * (r + 1) ≤ r + 1 - h := by dsimp only [B0]; nlinarith only [hh, hr_pos]
    linarith only [h1, h2, h3, hr_hh, hε_lt]
  have hlhs_lb : (82 : ℝ) / 100 * n ≤ n * (1 - δ) * (z - v) := by
    have h1 : (82 : ℝ) / 100 ≤ (1 - δ) * (z - v) := by nlinarith only [hδ_lt, hzv_gt]
    nlinarith only [h1, hn_pos]
  have hfinal : n ≤ (41 : ℝ) / 1000 * B0 * ((314 : ℝ) / 100 + h) := by
    have h1 : ε * B0 * (k * (r + ε) + B0 * (C + k)) ≤
        (33 : ℝ) / 1000 * B0 * ((314 : ℝ) / 100 + h) := by
      have hbr_pos : 0 ≤ (314 : ℝ) / 100 + h := by linarith only [hh]
      have h2 := mul_le_mul_of_nonneg_left hbr_ub (mul_nonneg hε_pos.le hB0_nn)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_lt.le hB0_nn) hbr_pos
      linarith only [h2, h3]
    have h2 : (82 : ℝ) / 100 * n ≤ (33 : ℝ) / 1000 * B0 * ((314 : ℝ) / 100 + h) :=
      le_trans hlhs_lb (le_trans hstep3 h1)
    nlinarith only [h2, hB0_nn, hh]
  have hk_gt : (87 : ℝ) / 100 < k := by
    have : B0 * ((314 : ℝ) / 100 + h) ≤ (314 : ℝ) / 100 := by
      dsimp only [B0]; nlinarith only [hh, hh1]
    dsimp only [n] at hfinal; nlinarith only [hfinal, this]
  exact ⟨hfinal, hk_gt⟩

/-- **`a64_ratio_lt`** (`A193` §1d `(14)`): on `k < 1` at `64 ≤ a`, `k R < C + 1.085` and `R < 2.9`. -/
theorem a64_ratio_lt {h r C k ε v : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hk : 0 < k) (hk1 : k < 1) (hhk : h < k)
    (hCr : C < r) (hε_pos : 0 < ε) (hε_lt : ε < (33 : ℝ) / 1000)
    (hv_64 : v ≤ (1 : ℝ) / 64) (hr_hh : r ≤ h + (105 : ℝ) / 100)
    (hW18 : 1 - k ≤ (41 : ℝ) / 1000 * (1 - h) * ((314 : ℝ) / 100 + h))
    (hOA_bd : (k * (r / h) - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε) :
    k * (r / h) < C + (1085 : ℝ) / 1000 ∧ r / h < (29 : ℝ) / 10 := by
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_64]
  have h1ε_pos : 0 < 1 + ε := by linarith only [hε_pos]
  have hkR_lt : k * (r / h) < C + (1085 : ℝ) / 1000 := by
    have h1 : (1 + ε) ^ 2 / (1 - v) < (1085 : ℝ) / 1000 := by
      rw [div_lt_iff₀ h1mv_pos]; nlinarith only [hε_pos, hε_lt, hv_64]
    have h2 : k * (r / h) - C ≤ (1 + ε) ^ 2 / (1 - v) := by
      rw [le_div_iff₀ h1mv_pos]
      have := mul_le_mul_of_nonneg_right hOA_bd h1ε_pos.le
      have heq : (k * (r / h) - C) * ((1 - v) / (1 + ε)) * (1 + ε) = (k * (r / h) - C) * (1 - v) := by
        field_simp [h1ε_pos.ne']
      linarith only [this, heq]
    linarith only [h1, h2]
  have hR_lt : r / h < (29 : ℝ) / 10 := by
    by_cases hh56 : (56 : ℝ) / 100 ≤ h
    · rw [div_lt_iff₀ hh]; nlinarith only [hr_hh, hh56]
    · push Not at hh56
      have h1 : k * (r / h) < h + (2135 : ℝ) / 1000 := by linarith only [hkR_lt, hCr, hr_hh]
      have h2 : h + (2135 : ℝ) / 1000 < (29 : ℝ) / 10 * (1 - (41 : ℝ) / 1000 * (1 - h) * ((314 : ℝ) / 100 + h)) := by
        have hlin : (56 : ℝ) / 100 - h > 0 := by linarith only [hh56]
        nlinarith only [hlin, hh, hh56]
      have h3 : (29 : ℝ) / 10 * (1 - (41 : ℝ) / 1000 * (1 - h) * ((314 : ℝ) / 100 + h)) ≤ (29 : ℝ) / 10 * k := by
        linarith only [hW18]
      exact (mul_lt_mul_iff_right₀ hk).mp (by linarith only [h1, h2, h3])
  exact ⟨hkR_lt, hR_lt⟩

/-- **`a64_ratio_ge`** (`A193` §1e `(15)`): on `k ≥ 1` at `64 ≤ a`, using the far letter wall
    and `WallAKN`, `R < 1 + r(1 + ε)/k < 2.9`, `k < 1.016`, and `C < u < 2.17`. -/
theorem a64_ratio_ge {a h r u C k ε E δ : ℝ}
    (ha64 : 64 ≤ a) (hh : 0 < h) (hh1 : h ≤ 1) (hk1 : 1 ≤ k)
    (hε_pos : 0 < ε) (hε_lt : ε < (33 : ℝ) / 1000)
    (hE_pos : 0 < E) (hE_lt1 : E < 1) (hδ_nn : 0 ≤ δ)
    (hR1 : 1 < r / h) (hu_pos : 0 < u)
    (hr_hh : r ≤ h + (105 : ℝ) / 100) (hr_le : r ≤ (205 : ℝ) / 100)
    (hC_eq : C = u - ε) (hkR_gt_u : u < k * (r / h)) (hkR_lt_u1 : k * (r / h) < u + 1)
    (hAK : a * (k - 1) < k * (1 - h))
    (hfar_wall : (k * (1 - δ) + h * ε * E) * (u - (k - 1) * (r / h)) ≤
      r * (1 - k * δ / h + ε * E)) :
    let R := r / h
    R < 1 + r * (1 + ε) / k ∧ R < (29 : ℝ) / 10 ∧ k < (1016 : ℝ) / 1000 ∧ C < (217 : ℝ) / 100 := by
  set R := r / h; set T := u - (k - 1) * R
  have hk_pos : 0 < k := by linarith only [hk1]
  have hr_pos : 0 < r := by
    have : h < r := (one_lt_div hh).mp hR1
    linarith only [hh, this]
  have hT_lt_R : T < R := by dsimp only [T]; linarith only [hkR_gt_u]
  have hR_m1_lt_T : R - 1 < T := by dsimp only [T]; linarith only [hkR_lt_u1]
  have hT_pos : 0 < T := lt_trans (by linarith only [hR1]) hR_m1_lt_T
  have hkT_le : k * T ≤ r * (1 + ε * E) := by
    have hδ_term : 0 ≤ k * δ * (R - T) :=
      mul_nonneg (mul_nonneg hk_pos.le hδ_nn) (by linarith only [hT_lt_R])
    have heq : r * (k * δ / h) = k * δ * R := by dsimp only [R]; ring
    have hE_term : 0 ≤ h * ε * E * T :=
      mul_nonneg (mul_nonneg (mul_pos hh hε_pos).le hE_pos.le) hT_pos.le
    have : k * T + k * δ * (R - T) + h * ε * E * T ≤ r * (1 + ε * E) := by
      have hrhs : r * (1 - k * δ / h + ε * E) = r * (1 + ε * E) - k * δ * R := by rw [← heq]; ring
      linarith only [hfar_wall, hrhs]
    linarith only [this, hδ_term, hE_term]
  have hR_ub1 : R < 1 + r * (1 + ε) / k := by
    have h1 : r * (1 + ε * E) < r * (1 + ε) :=
      mul_lt_mul_of_pos_left (by nlinarith only [hε_pos, hE_lt1]) hr_pos
    have h2 : k * (R - 1) < r * (1 + ε) := by nlinarith only [hkT_le, hR_m1_lt_T, hk_pos, h1]
    have : R - 1 < r * (1 + ε) / k := (lt_div_iff₀ hk_pos).mpr (by linarith only [h2])
    linarith only [this]
  have hR_lt : R < (29 : ℝ) / 10 := by
    by_cases hh56 : (56 : ℝ) / 100 ≤ h
    · have : R ≤ 1 + (105 : ℝ) / 100 / h := by
        dsimp only [R]; rw [show 1 + (105 : ℝ) / 100 / h = (h + (105 : ℝ) / 100) / h by field_simp [hh.ne']]
        exact div_le_div_of_nonneg_right hr_hh hh.le
      have h2 : (105 : ℝ) / 100 / h < (19 : ℝ) / 10 := by rw [div_lt_iff₀ hh]; linarith only [hh56]
      linarith only [this, h2]
    · push Not at hh56
      have hr161 : r ≤ (161 : ℝ) / 100 := by linarith only [hr_hh, hh56]
      have h1 : r * (1 + ε) / k ≤ r * (1 + ε) :=
        div_le_self (mul_nonneg hr_pos.le (by linarith only [hε_pos])) hk1
      have h2 : r * (1 + ε) < (19 : ℝ) / 10 := by nlinarith only [hr161, hε_lt, hr_pos, hε_pos]
      linarith only [hR_ub1, h1, h2]
  have hk_lt : k < (1016 : ℝ) / 1000 := by
    have h1 : (a - 1) * k < a := by nlinarith only [hAK, hk_pos, hh]
    have h2 : (63 : ℝ) * k < 64 := by nlinarith only [h1, ha64, hk1]
    linarith only [h2]
  have hC_lt : C < (217 : ℝ) / 100 := by
    have h1 : k * T < r * (1 + ε) :=
      lt_of_le_of_lt hkT_le (mul_lt_mul_of_pos_left (by nlinarith only [hε_pos, hE_lt1]) hr_pos)
    have h2 : T < r * (1 + ε) / k := (lt_div_iff₀ hk_pos).mpr (by linarith only [h1])
    have h3 : r * (1 + ε) / k ≤ r * (1 + ε) :=
      div_le_self (mul_nonneg hr_pos.le (by linarith only [hε_pos])) hk1
    have hu_lt : u < (217 : ℝ) / 100 := by
      have : u = T + (k - 1) * R := by dsimp only [T]; ring
      nlinarith only [this, h2, h3, hr_le, hε_lt, hr_pos, hε_pos, hk1, hk_lt, hR_lt]
    linarith only [hC_eq, hu_lt, hε_pos]
  exact ⟨hR_ub1, hR_lt, hk_lt, hC_lt⟩

/-- **`a64_excursion_lt`** (`A193` §2a `(18)`): on `k < 1`, `(C - k y)+ ≤ (u - k y)+ < 0.18`. -/
theorem a64_excursion_lt {u C k ε y R Rstar w D N L : ℝ}
    (hk_gt : (87 : ℝ) / 100 < k) (hk1 : k < 1) (hε_pos : 0 < ε) (hC_eq : C = u - ε)
    (hR1 : 1 < R) (hR_lt : R < (29 : ℝ) / 10) (hRstar : Rstar = R + ε * (R - 1))
    (hkR_lt : k * R < C + (1085 : ℝ) / 1000) (hε_lt : ε < (33 : ℝ) / 1000)
    (hL_ub : L ≤ Rstar * D) (hw_64 : w ≤ (1 : ℝ) / 64) (hw_pos : 0 < w)
    (hD_lb : (95 : ℝ) / 100 * w ≤ D) (hN_pos : 0 < N) (hy_eq : y = D / N)
    (hfar_lt : u ^ 2 * N ≤ (2 * k - 1) * u * D + k * (1 - k) * L + w ^ 2 / 4) :
    C - k * y < (18 : ℝ) / 100 := by
  have hk_pos : 0 < k := by linarith only [hk_gt]
  have hD_pos : 0 < D := by linarith only [hD_lb, hw_pos]
  have hkL : k * L ≤ (u + (115 : ℝ) / 100) * D := by
    have h1 : k * Rstar ≤ u + (115 : ℝ) / 100 := by
      have hkR_u : k * R < u + (1085 : ℝ) / 1000 := by linarith only [hkR_lt, hC_eq, hε_pos]
      have hterm : k * ε * (R - 1) ≤ (65 : ℝ) / 1000 := by
        have h1' : k * ε ≤ ε := mul_le_of_le_one_left hε_pos.le hk1.le
        have h2' : k * ε * (R - 1) ≤ ε * (R - 1) :=
          mul_le_mul_of_nonneg_right h1' (by linarith only [hR1])
        nlinarith only [h2', hε_lt, hR_lt, hε_pos, hR1]
      rw [hRstar]
      linarith only [hkR_u, hterm]
    have h2 : k * L ≤ k * Rstar * D := by nlinarith only [hL_ub, hk_pos]
    exact le_trans h2 (mul_le_mul_of_nonneg_right h1 hD_pos.le)
  have h1mk : 0 ≤ 1 - k := by linarith only [hk1]
  have hfar' : u ^ 2 * N ≤ (2 * k - 1) * u * D + (1 - k) * (u + (115 : ℝ) / 100) * D + w ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hkL h1mk
    linarith only [hfar_lt, this]
  have hdiv : u * (u - k * y) / y ≤ (115 : ℝ) / 100 * (1 - k) + w ^ 2 / (4 * D) := by
    have hN_eq : N = D / y := by
      have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hD_pos hN_pos
      rw [hy_eq]; field_simp [hN_pos.ne', hD_pos.ne']
    have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hD_pos hN_pos
    rw [div_le_iff₀ hy_pos]
    have h1 : u ^ 2 * (D / y) ≤ ((2 * k - 1) * u + (1 - k) * (u + (115 : ℝ) / 100)) * D + w ^ 2 / 4 := by
      rw [← hN_eq]; linarith only [hfar']
    have h2 : (u ^ 2 / y - k * u) * D ≤ (115 : ℝ) / 100 * (1 - k) * D + w ^ 2 / 4 := by
      have heq : (u ^ 2 / y - k * u) * D = u ^ 2 * (D / y) - k * u * D := by ring
      linarith only [h1, heq]
    have h3 : u ^ 2 / y - k * u ≤ (115 : ℝ) / 100 * (1 - k) + w ^ 2 / (4 * D) := by
      calc u ^ 2 / y - k * u = ((u ^ 2 / y - k * u) * D) / D := by field_simp [hD_pos.ne']
        _ ≤ ((115 : ℝ) / 100 * (1 - k) * D + w ^ 2 / 4) / D :=
            div_le_div_of_nonneg_right h2 hD_pos.le
        _ = (115 : ℝ) / 100 * (1 - k) + w ^ 2 / (4 * D) := by field_simp [hD_pos.ne']
    have h4 : u * (u - k * y) = (u ^ 2 / y - k * u) * y := by field_simp [hy_pos.ne']
    rw [h4]; exact mul_le_mul_of_nonneg_right h3 hy_pos.le
  by_cases hky : u ≤ k * y
  · linarith only [hky, hC_eq, hε_pos]
  · push Not at hky
    have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hD_pos hN_pos
    have huy : (87 : ℝ) / 100 < u / y := by
      have : k < u / y := (lt_div_iff₀ hy_pos).mpr hky
      linarith only [this, hk_gt]
    have hw2D : w ^ 2 / (4 * D) ≤ (1 : ℝ) / (4 * 64 * ((95 : ℝ) / 100)) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hD_lb, hw_64, hw_pos]
    have h1 : (87 : ℝ) / 100 * (u - k * y) < (115 : ℝ) / 100 * (13 : ℝ) / 100 + w ^ 2 / (4 * D) := by
      have := mul_lt_mul_of_pos_right huy (by linarith only [hky] : 0 < u - k * y)
      have heq : u / y * (u - k * y) = u * (u - k * y) / y := by ring
      nlinarith only [this, heq, hdiv, hk_gt]
    linarith only [h1, hw2D, hC_eq, hε_pos]

/-- **`a64_excursion_ge`** (`A193` §2a `(19)`): on `k ≥ 1`, `C - k y < 0.005`. -/
theorem a64_excursion_ge {u C k ε y w D N : ℝ}
    (hk1 : 1 ≤ k) (hk_lt : k < (1016 : ℝ) / 1000) (hε_pos : 0 < ε) (hC_eq : C = u - ε)
    (hw_64 : w ≤ (1 : ℝ) / 64) (hw_pos : 0 < w)
    (hD_lb : (95 : ℝ) / 100 * w ≤ D) (hN_pos : 0 < N) (hy_eq : y = D / N)
    (hfar_ge : u ^ 2 * N ≤ k * u * D + k ^ 2 * w ^ 2 / 4) :
    C - k * y < (5 : ℝ) / 1000 := by
  have hD_pos : 0 < D := by linarith only [hD_lb, hw_pos]
  have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hD_pos hN_pos
  by_cases hky : u ≤ k * y
  · linarith only [hky, hC_eq, hε_pos]
  · push Not at hky
    have h1 : (u / y) * (u - k * y) ≤ k ^ 2 * w ^ 2 / (4 * D) := by
      have hN_eq : N = D / y := by rw [hy_eq]; field_simp [hN_pos.ne', hD_pos.ne']
      rw [hN_eq] at hfar_ge
      have h2 : (u / y * (u - k * y)) * D ≤ k ^ 2 * w ^ 2 / 4 := by
        have heq : (u / y * (u - k * y)) * D = u ^ 2 * (D / y) - k * u * D := by
          field_simp [hy_pos.ne']
        linarith only [hfar_ge, heq]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)]
      linarith only [h2]
    have huy : 1 < u / y := lt_of_le_of_lt hk1 ((lt_div_iff₀ hy_pos).mpr hky)
    have h2 : u - k * y < k ^ 2 * w ^ 2 / (4 * D) := by
      have := mul_lt_mul_of_pos_right huy (by linarith only [hky] : 0 < u - k * y)
      linarith only [this, h1]
    have h3 : k ^ 2 * w ^ 2 / (4 * D) < (5 : ℝ) / 1000 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * D)]
      have hk2 : k ^ 2 ≤ ((1016 : ℝ) / 1000) ^ 2 := by nlinarith only [hk1, hk_lt]
      have hkw : k ^ 2 * w < (19 : ℝ) / 1000 := by
        have := mul_le_mul hk2 hw_64 hw_pos.le (by norm_num)
        linarith only [this]
      have h4 : k ^ 2 * w ^ 2 < (19 : ℝ) / 1000 * w := by
        have := mul_lt_mul_of_pos_right hkw hw_pos; linarith only [this]
      linarith only [h4, hD_lb]
    linarith only [h2, h3, hC_eq, hε_pos]

/-! ## Step 2 & 3: `a64_needle_close`, `WallA64LtN`, and `WallA64N` -/

/-- Exact `E_fac = 1.084`, `ρ_lo = 0.99` version of `a64_gap` (`1.084 / 0.99 < 1.095`). -/
lemma a64_gap_1084 {y K1 d0 : ℝ}
    (hy1 : 1 ≤ y) (hy2 : y ≤ (29 : ℝ) / 10)
    (hK1_lo : 1 ≤ K1)
    (hcase : (K1 = 1 ∧ d0 = (18 : ℝ) / 100) ∨
             (K1 ≤ (1016 : ℝ) / 1000 ∧ d0 = (5 : ℝ) / 1000)) :
    K1 * √(1 - y / ((297 : ℝ) / 100)) * ((99 : ℝ) / 100) +
      (((K1 + (83 : ℝ) / 1000) * (y + (33 : ℝ) / 1000) + d0) / 8) * ((1084 : ℝ) / 1000) <
    (99 : ℝ) / 100 := by
  have hsb := sqrt_bound_a64 hy1 hy2
  have hK1_pos : 0 < K1 := by linarith only [hK1_lo]
  have h1 : K1 * √(1 - y / ((297 : ℝ) / 100)) ≤
      K1 * ((815 : ℝ) / 1000 - (20 : ℝ) / 100 * (y - 1)) :=
    mul_le_mul_of_nonneg_left hsb hK1_pos.le
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hK1_hi, rfl⟩
  · nlinarith only [h1, hy1]
  · have hdec : (1084 : ℝ) / 8000 * (K1 + (83 : ℝ) / 1000) < (99 : ℝ) / 100 * (20 : ℝ) / 100 * K1 := by
      nlinarith only [hK1_lo, hK1_hi]
    have hy_term : ((1084 : ℝ) / 8000 * (K1 + (83 : ℝ) / 1000) - (99 : ℝ) / 100 * (20 : ℝ) / 100 * K1) * (y - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hdec]) (by linarith only [hy1])
    have h_at1 : K1 * ((815 : ℝ) / 1000) * ((99 : ℝ) / 100) +
        (1084 : ℝ) / 8000 * ((K1 + (83 : ℝ) / 1000) * (1033 : ℝ) / 1000 + (5 : ℝ) / 1000) <
        (99 : ℝ) / 100 := by
      nlinarith only [hK1_hi]
    nlinarith only [h1, hy_term, h_at1]

/-- **`WallA64LtN`** (`HT498a`, `k < 1` half): on the main side, off ties, `k < 1 → a < 64`. -/
def WallA64LtN {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 →
    -N.a0 < 64

/-- **`WallA64N`** (`HT498a`, full `A193` §1–§2): on the main side, off ties, `a < 64`. -/
def WallA64N {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    -N.a0 < 64

set_option maxHeartbeats 600000 in
/-- Shared core: given `R < 2.9`, `0.87 < k < 1.016`, `C < 2.17`, and the excursion bound `C - k y < d0`,
    instantiate `WallNeedle.boxApplies_of_needle_gram` and derive `False` from `hN.2`. -/
private theorem a64_needle_close {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    {a b h c e k s t nu v w x_ Nn Dn Ln pn qn : ℝ}
    (hLt : Lt N a b h c e k s t)
    (hh_pos : 0 < h) (hh1 : h ≤ 1) (hk_pos : 0 < k) (he_pos : 0 < e) (hs1 : 1 < s) (ht1 : t < 1)
    (hhk : h < k) (hck : k < c)
    (hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫)
    (hX_eq : nu = ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hZ_eq : v = ⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hw_def : w = v - nu)
    (hx_def : x_ = (s - 1) * nu + e / ((1 + c - k) * (1 / (s - 1))))
    (hNn_eq : Nn = ⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * nu + e) • (x 5 - x 1),
                    (1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * nu + e) • (x 5 - x 1)⟫ /
                    ⟪x 5 - x 1, x 5 - x 1⟫ / (((1 + c - k) * (1 / (s - 1))) ^ 2))
    (hDn_eq : Dn = ⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * nu + e) • (x 5 - x 1),
                    (x 3 - x 4) - w • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ / ((1 + c - k) * (1 / (s - 1))))
    (hLn_eq : Ln = ⟪(x 3 - x 4) - w • (x 5 - x 1), (x 3 - x 4) - w • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hpn_eq : pn = ⟪x 3 - x 4, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hqn_eq : qn = ⟪(x 5 - x 1) - (x 4 - x 1), x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hNn_pos : 0 < Nn) (hDn_pos : 0 < Dn) (hpn_pos : 0 < pn)
    (hN_le_D : Nn ≤ Dn) (hN_le_w : Nn ≤ w) (hD_lb : (95 : ℝ) / 100 * w ≤ Dn)
    (hD_lb_ex : (1 - v) * w / (1 + 1 / (s - 1)) ≤ Dn)
    (hw_pos : 0 < w) (hw_64 : w ≤ (1 : ℝ) / 64) (hv_64 : v ≤ (1 : ℝ) / 64)
    (hx_pos : 0 < x_) (hx_le_w : x_ ≤ w) (hUY_raw : s * nu + t ≤ v)
    (hz_le1 : 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) -
              (a - h) * (1 / (s - 1)) * x_ + h * w ≤ 1)
    (hr_h : (a - h) * (1 / (s - 1)) - h ≤
              (1 + 1 / (s - 1)) * (1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) -
                (a - h) * (1 / (s - 1)) * x_ + h * w) / (1 - v))
    (hε_lt : 1 / (s - 1) < (33 : ℝ) / 1000)
    (hR1 : 1 < (a - h) * (1 / (s - 1)) / h)
    (hR_lt : (a - h) * (1 / (s - 1)) / h < (29 : ℝ) / 10)
    (hkR_lt_u1 : 1 ≤ k → k * ((a - h) * (1 / (s - 1)) / h) < (1 + c - k) * (1 / (s - 1)) + 1)
    (hC_lt : (c - k) * (1 / (s - 1)) < (217 : ℝ) / 100)
    (hD_le_RN : Dn ≤ (a - h) * (1 / (s - 1)) / h * Nn)
    (hRD_le_L : (a - h) * (1 / (s - 1)) / h * Dn ≤ Ln)
    (hL_le_Rstar : Ln ≤ ((a - h) * (1 / (s - 1)) / h +
      1 / (s - 1) * ((a - h) * (1 / (s - 1)) / h - 1)) * Dn)
    (hE_lt1 : e / ((1 + c - k) * (1 / (s - 1))) < 1)
    (hJ_pos : 0 < t - e / ((1 + c - k) * (1 / (s - 1))))
    (hYT : w ≤ (a - h) * (1 / (s - 1)) / h * x_)
    (hXP_pos : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (K1 d0 : ℝ)
    (hK1_def : K1 = max (1 : ℝ) k)
    (hexc : (c - k) * (1 / (s - 1)) - k * (Dn / Nn) < d0)
    (hcase : (K1 = 1 ∧ d0 = (18 : ℝ) / 100) ∨
             (K1 ≤ (1016 : ℝ) / 1000 ∧ d0 = (5 : ℝ) / 1000)) :
    False := by
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set g := 1 + c - k; set ε := 1 / (s - 1); set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set R := r / h
  set E := e / u; set δ := 1 - b - r * E; set J := t - E
  set z := 1 - δ - r * x_ + h * w
  set y := Dn / Nn; set lam0 := y + ε
  set Rstar := R + ε * (R - 1)
  set f_old := 1 / g; set l_old := 1 - f_old; set m_old := (a - h) / g
  set x_old := g * nu + e
  set B_old := g • X + e • Y_v - x_old • Y_v
  set H_old := P - w • Y_v
  set Nn_old := ⟪B_old, B_old⟫ / YY
  set Dn_old := ⟪B_old, H_old⟫ / YY
  have hε_pos : 0 < ε := div_pos one_pos (by linarith only [hs1])
  have hg1 : 1 < g := by dsimp only [g]; linarith only [hck]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos he_pos hu_pos
  have hC_pos : 0 < C := mul_pos (by linarith only [hck]) hε_pos
  have hy_ge1 : 1 ≤ y := (one_le_div hNn_pos).mpr hN_le_D
  have hy_le_R : y ≤ R := (div_le_iff₀ hNn_pos).mpr hD_le_RN
  have hy_le29 : y ≤ (29 : ℝ) / 10 := le_trans hy_le_R hR_lt.le
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; linarith only [hy_pos, hε_pos]
  have hK1_lo : 1 ≤ K1 := by rw [hK1_def]; exact le_max_left 1 k
  have hd0_nn : 0 ≤ d0 := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hRstar_lt : Rstar < (297 : ℝ) / 100 := by
    dsimp only [Rstar]; nlinarith only [hR_lt, hR1, hε_lt, hε_pos]
  -- Frame scaling identities
  have hNn_old : Nn_old = u ^ 2 * Nn := by
    rw [hNn_eq]; field_simp [hu_pos.ne']
  have hDn_old : Dn_old = u * Dn := by
    rw [hDn_eq]; field_simp [hu_pos.ne']
  have hy_old : Dn_old / Nn_old = y / u := by
    rw [hDn_old, hNn_old]; dsimp only [y]; field_simp [hu_pos.ne', hNn_pos.ne']
  have hx_old : x_old = u * x_ := by
    dsimp only [x_old, u, ε]; rw [hx_def]; dsimp only [E, u, ε]
    field_simp [(by linarith only [hs1] : s - 1 ≠ 0), hg_pos.ne']
  -- Reusable inner-product identities
  have hZY : ⟪Z, Y_v⟫ = v * YY := by rw [hZ_eq]; exact (div_mul_cancel₀ _ hYY_pos.ne').symm
  have hXY : ⟪X, Y_v⟫ = nu * YY := by rw [hX_eq]; exact (div_mul_cancel₀ _ hYY_pos.ne').symm
  have hPY : ⟪P, Y_v⟫ = w * YY := by
    rw [show P = Z - X by dsimp only [P, Z, X]; module, inner_sub_left, hZY, hXY, hw_def]; ring
  have hYP : ⟪Y_v, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY
  have hHY : ⟪H_old, Y_v⟫ = 0 := by
    dsimp only [H_old]; rw [inner_sub_left, real_inner_smul_left, hPY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hLn_eq_p : Ln + w ^ 2 = pn := by
    have hYH : ⟪Y_v, H_old⟫ = 0 := by rw [real_inner_comm]; exact hHY
    rw [hLn_eq, hpn_eq, show P = H_old + w • Y_v by dsimp only [H_old]; module]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
               hHY, hYH, show ⟪Y_v, Y_v⟫ = YY from rfl]
    field_simp [hYY_pos.ne']; ring
  have hLn_nn : 0 ≤ Ln := by rw [hLn_eq]; exact div_nonneg real_inner_self_nonneg hYY_pos.le
  have hL_le_p : Ln ≤ pn := by nlinarith only [hLn_eq_p, sq_nonneg w]
  have hD_le_L : Dn ≤ Ln := by nlinarith only [hRD_le_L, hR1, hDn_pos]
  -- Call boxApplies_of_needle_gram with lam = lam0 / u
  set lam := lam0 / u
  set w_fac := K1 * √(1 - y / ((297 : ℝ) / 100))
  set μ_fac := ((K1 + (83 : ℝ) / 1000) * (y + (33 : ℝ) / 1000) + d0) / 8
  have hQ_bd : (max (1 : ℝ) k) ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ w_fac ^ 2 * pn := by
    have hD2N : Dn_old ^ 2 / Nn_old = y * Dn := by
      rw [hDn_old, hNn_old]; dsimp only [y]; field_simp [hu_pos.ne', hNn_pos.ne']
    have hsub : Ln - y * Dn ≤ (1 - y / ((297 : ℝ) / 100)) * pn := by
      have h1 : (y / ((297 : ℝ) / 100)) * Ln ≤ y * Dn := by
        have hL_bd : Ln ≤ ((297 : ℝ) / 100) * Dn :=
          le_trans hL_le_Rstar (mul_le_mul_of_nonneg_right hRstar_lt.le hDn_pos.le)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 297 / 100)]
        have := mul_le_mul_of_nonneg_left hL_bd hy_pos.le
        linarith only [this]
      have h2 : Ln - y * Dn ≤ (1 - y / ((297 : ℝ) / 100)) * Ln := by linarith only [h1]
      exact le_trans h2 (mul_le_mul_of_nonneg_left hL_le_p (by linarith only [hy_le29]))
    rw [hD2N, ← hK1_def]
    have hw_sq : w_fac ^ 2 = K1 ^ 2 * (1 - y / ((297 : ℝ) / 100)) := by
      dsimp only [w_fac]; rw [mul_pow, Real.sq_sqrt (by linarith only [hy_le29])]
    rw [hw_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsub (sq_nonneg K1)
  -- (20) & (21): inner width bound μ_bd
  have hμ_bd : √(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) *
      WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) ≤ μ_fac := by
    have hpre' : √(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) * (lam0 / u) ≤ lam0 / 8 := by
      have hsq2 : Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old) = u ^ 2 * (Dn / (y + lam0 ^ 2 * Dn)) := by
        rw [hy_old, hDn_old]; dsimp only [lam]
        have hd_ne : y + lam0 ^ 2 * Dn ≠ 0 := by positivity
        field_simp [hu_pos.ne', hy_pos.ne', hDn_pos.ne', hd_ne]
      rw [hsq2, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_pos.le]
      have heq : u * √(Dn / (y + lam0 ^ 2 * Dn)) * (lam0 / u) = lam0 * √(Dn / (y + lam0 ^ 2 * Dn)) := by
        field_simp [hu_pos.ne']
      rw [heq]
      have hle : Dn / (y + lam0 ^ 2 * Dn) ≤ 1 / 64 := by
        have hDn_eq_yN : Dn = y * Nn := by dsimp only [y]; exact (div_mul_cancel₀ _ hNn_pos.ne').symm
        have h_id : Dn / (y + lam0 ^ 2 * Dn) = Nn / (1 + lam0 ^ 2 * Nn) := by
          rw [hDn_eq_yN]; field_simp [hy_pos.ne', hNn_pos.ne']
        rw [h_id]
        exact le_trans (div_le_self hNn_pos.le (by nlinarith only [sq_nonneg lam0, hNn_pos])) (le_trans hN_le_w hw_64)
      have hrt : √(Dn / (y + lam0 ^ 2 * Dn)) ≤ 1 / 8 := by
        have : √((1 : ℝ) / 64) = 1 / 8 := by norm_num
        rw [← this]; exact Real.sqrt_le_sqrt hle
      nlinarith only [hrt, hlam0_pos]
    -- Show every I_old i / (lam0 / u) ∈ [-0.067 - d0 / lam0, K1 + 0.016]
    have hI_bd : ∀ i : Fin 7,
        -(67 : ℝ) / 1000 - d0 / lam0 ≤
          WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) i / (lam0 / u) ∧
        WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) i / (lam0 / u) ≤
          K1 + (16 : ℝ) / 1000 := by
      intro i
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hlam0_ne : lam0 ≠ 0 := hlam0_pos.ne'
      have hs1_ne : s - 1 ≠ 0 := by linarith only [hs1]
      have h1mv_pos : 0 < 1 - v := by linarith only [hv_64]
      have h1ε_pos : 0 < 1 + ε := by linarith only [hε_pos]
      have hlam0_ge : 1 + ε ≤ lam0 := by dsimp only [lam0]; linarith only [hy_ge1]
      have hnu_eq : nu = ε * (x_ - E) := by dsimp only [ε]; rw [hx_def]; field_simp [hs1_ne]; ring
      have hfg : WallNeedle.f_of c k = ε / u := by
        dsimp only [WallNeedle.f_of, WallNeedle.g_of, u, g]; field_simp [hε_pos.ne', hg_pos.ne']
      have hlg : WallNeedle.l_of c k = C / u := by
        dsimp only [WallNeedle.l_of]; rw [hfg]; dsimp only [C, u, g]
        have h1 : 1 - ε / (g * ε) = (g - 1) / g := by field_simp [hε_pos.ne', hg_pos.ne']
        have h2 : (c - k) * ε / (g * ε) = (c - k) / g := by field_simp [hε_pos.ne', hg_pos.ne']
        rw [h1, h2]; congr 1; dsimp only [g]; ring
      have hmg : WallNeedle.m_of a h c k = r / u := by
        dsimp only [WallNeedle.m_of, WallNeedle.g_of, r, u, g]; field_simp [hε_pos.ne', hg_pos.ne']
      have hSg : WallNeedle.S_of c k s = (1 + ε) / u := by
        dsimp only [WallNeedle.S_of, WallNeedle.g_of, u, g, ε]; field_simp [hs1_ne, hg_pos.ne']
        have : s - 1 + 1 = s := by ring
        rw [this]
      have hδg : WallNeedle.δ_of a b h c e k = δ := by
        dsimp only [WallNeedle.δ_of]; rw [hmg]; dsimp only [δ, E]; ring
      fin_cases i
      · -- i = 0 (O): h * (y - R) / lam0 + z
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 0 / (lam0 / u) =
            h * (y - R) / lam0 + z := by
          dsimp only [WallNeedle.Ival]
          rw [hmg, hδg, hy_old, hx_old]
          dsimp only [lam, z, R]
          field_simp [hu_ne, hh_pos.ne', hlam0_ne]; ring
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 0 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 0 / (lam0 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have h1 : h * (R - y) / lam0 ≤ (r - h) / (1 + ε) := by
            have hnum : h * (R - y) ≤ r - h := by
              have : h * R = r := by dsimp only [R]; field_simp [hh_pos.ne']
              nlinarith only [this, hh_pos, hy_ge1]
            have hnum_nn : 0 ≤ h * (R - y) := mul_nonneg hh_pos.le (by linarith only [hy_le_R])
            exact le_trans (div_le_div_of_nonneg_left hnum_nn h1ε_pos hlam0_ge)
              (div_le_div_of_nonneg_right hnum h1ε_pos.le)
          have h2 : (r - h) / (1 + ε) ≤ z / (1 - v) := by
            rw [div_le_iff₀ h1ε_pos]
            have : (1 + ε) * z / (1 - v) = z / (1 - v) * (1 + ε) := by ring
            linarith only [hr_h, this]
          have h3 : -(67 : ℝ) / 1000 ≤ z - z / (1 - v) := by
            have hz_nn : 0 ≤ z := by
              have h1' : 0 ≤ (1 + ε) * z / (1 - v) :=
                le_trans (by
                  have : h < r := (one_lt_div hh_pos).mp hR1
                  linarith only [this]) hr_h
              have h2' : 0 ≤ (1 + ε) * z := by
                have := mul_le_mul_of_nonneg_right h1' h1mv_pos.le
                rwa [zero_mul, div_mul_cancel₀ _ h1mv_pos.ne'] at this
              exact nonneg_of_mul_nonneg_right h2' h1ε_pos
            by_cases hv0 : 0 ≤ v
            · have hsub : z - z / (1 - v) = -z * v / (1 - v) := by field_simp [h1mv_pos.ne']; ring
              rw [hsub, le_div_iff₀ h1mv_pos]; nlinarith only [hz_le1, hv_64, hv0]
            · push Not at hv0
              have : z / (1 - v) ≤ z := div_le_self hz_nn (by linarith only [hv0])
              linarith only [this]
          have h4 : 0 ≤ d0 / lam0 := div_nonneg hd0_nn hlam0_pos.le
          have h5 : h * (y - R) / lam0 = -(h * (R - y) / lam0) := by ring
          linarith only [h1, h2, h3, h4, h5]
        · have : h * (y - R) / lam0 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by linarith only [hy_le_R])) hlam0_pos.le
          linarith only [this, hz_le1, hK1_lo]
      · -- i = 1 (origin): 0
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 1 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 1 / (lam0 / u) ≤ _
        dsimp only [WallNeedle.Ival]; simp only [zero_div]
        exact ⟨by have : 0 ≤ d0 / lam0 := div_nonneg hd0_nn hlam0_pos.le; linarith, by linarith [hK1_lo]⟩
      · -- i = 2 (A): (k * y - C) / lam0 + (k * w - C * x_ - ε * E)
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 2 / (lam0 / u) =
            (k * y - C) / lam0 + (k * w - C * x_ - ε * E) := by
          dsimp only [WallNeedle.Ival]
          rw [hlg, hfg, hy_old, hx_old]; dsimp only [lam, E]
          field_simp [hu_ne, hlam0_ne]
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 2 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 2 / (lam0 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have h1 : -d0 / lam0 ≤ (k * y - C) / lam0 :=
            div_le_div_of_nonneg_right (by linarith only [hexc]) hlam0_pos.le
          have h2 : -(67 : ℝ) / 1000 ≤ k * w - C * x_ - ε * E := by
            have hCx : C * x_ ≤ (217 : ℝ) / 100 * ((1 : ℝ) / 64) :=
              mul_le_mul hC_lt.le (le_trans hx_le_w hw_64) hx_pos.le (by norm_num)
            have hεE : ε * E ≤ (33 : ℝ) / 1000 := by
              nlinarith only [hε_lt, hE_lt1, hε_pos, hE_pos]
            nlinarith only [hCx, hεE, mul_pos hk_pos hw_pos]
          have hneg : -d0 / lam0 = -(d0 / lam0) := by ring
          linarith only [h1, h2, hneg]
        · have h1 : (k * y - C) / lam0 ≤ k := by
            rw [div_le_iff₀ hlam0_pos]; dsimp only [lam0]
            nlinarith only [hC_pos, hk_pos, hε_pos]
          have h2 : k * w - C * x_ - ε * E ≤ v := by
            have hAw_v : k * w - C * x_ - ε * E - v = (k - 1) * w - u * x_ := by
              have hv_eq : v = w + nu := by rw [hw_def]; ring
              rw [hv_eq, hnu_eq]; dsimp only [C, u, g]; ring
            have hneg : (k - 1) * w - u * x_ ≤ 0 := by
              rcases lt_or_ge k 1 with hk1 | hk1
              · nlinarith only [hk1, hw_pos, hu_pos, hx_pos]
              · have hkm1 : (k - 1) * R ≤ u := by linarith only [hkR_lt_u1 hk1, hR1]
                have h1' : (k - 1) * w ≤ (k - 1) * (R * x_) :=
                  mul_le_mul_of_nonneg_left hYT (by linarith only [hk1])
                have h2' : (k - 1) * R * x_ ≤ u * x_ := mul_le_mul_of_nonneg_right hkm1 hx_pos.le
                linarith only [h1', h2']
            linarith only [hAw_v, hneg]
          have hk_le : k ≤ K1 := by rw [hK1_def]; exact le_max_right 1 k
          linarith only [h1, h2, hv_64, hk_le]
      · -- i = 3 (Z): 1 + v
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 3 / (lam0 / u) = 1 + v := by
          dsimp only [WallNeedle.Ival]
          rw [hfg, hy_old, hx_old]
          have hv_eq : v = w + ε * (x_ - E) := by rw [hw_def, ← hnu_eq]; ring
          rw [hv_eq]; dsimp only [lam, lam0, E]
          field_simp [hu_ne, hlam0_ne]; ring
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 3 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 3 / (lam0 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have hv_lb : -(67 : ℝ) / 1000 ≤ 1 + v := by
            have hnu_lb : -ε < nu := by rw [hnu_eq]; nlinarith only [hε_pos, hx_pos, hE_lt1]
            have : v = w + nu := by rw [hw_def]; ring
            linarith only [this, hnu_lb, hε_lt, hw_pos]
          have : 0 ≤ d0 / lam0 := div_nonneg hd0_nn hlam0_pos.le
          linarith only [hv_lb, this]
        · linarith only [hv_64, hK1_lo]
      · -- i = 4 (X): ε / lam0 + ν
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 4 / (lam0 / u) =
            ε / lam0 + nu := by
          dsimp only [WallNeedle.Ival]
          rw [hfg, hx_old, hnu_eq]; dsimp only [lam, E]
          field_simp [hu_ne, hlam0_ne]
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 4 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 4 / (lam0 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have : -ε < nu := by rw [hnu_eq]; nlinarith only [hε_pos, hx_pos, hE_lt1]
          have : 0 < ε / lam0 := div_pos hε_pos hlam0_pos
          have : 0 ≤ d0 / lam0 := div_nonneg hd0_nn hlam0_pos.le
          linarith only [‹-ε < nu›, hε_lt, ‹0 < ε / lam0›, ‹0 ≤ d0 / lam0›]
        · have h1 : ε / lam0 ≤ ε := div_le_self hε_pos.le (by linarith only [hlam0_ge, hε_pos])
          have h2 : nu ≤ ε * w := by rw [hnu_eq]; nlinarith only [hε_pos, hE_pos, hx_le_w]
          have h3 : ε * w ≤ (1 : ℝ) / 64 := by nlinarith only [hε_lt, hw_64, hε_pos, hw_pos]
          linarith only [h1, h2, h3, hε_lt, hK1_lo]
      · -- i = 5 (Y): 1
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 5 / (lam0 / u) = 1 := by
          dsimp only [WallNeedle.Ival]; dsimp only [lam]; field_simp [hu_ne, hlam0_ne]
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 5 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 5 / (lam0 / u) ≤ _
        rw [heq]
        exact ⟨by have : 0 ≤ d0 / lam0 := div_nonneg hd0_nn hlam0_pos.le; linarith, by linarith [hK1_lo]⟩
      · -- i = 6 (Q): (1 + ε) / lam0 + (s * ν + t)
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 6 / (lam0 / u) =
            (1 + ε) / lam0 + (s * nu + t) := by
          dsimp only [WallNeedle.Ival]
          rw [hSg, hx_old]
          have hs_eq : s = (1 + ε) / ε := by dsimp only [ε]; field_simp [hs1_ne]; ring
          rw [hs_eq, hnu_eq]; dsimp only [lam, E]
          field_simp [hu_ne, hε_pos.ne', hlam0_ne]; ring
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 6 / (lam0 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 6 / (lam0 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have hQ_eq : s * nu + t = (1 + ε) * x_ + J - ε * E := by
            have hs_eq : s = (1 + ε) / ε := by dsimp only [ε]; field_simp [hs1_ne]; ring
            rw [hnu_eq, hs_eq]; dsimp only [J]; field_simp [hε_pos.ne']; ring
          have h1 : -ε < s * nu + t := by
            rw [hQ_eq]; nlinarith only [hε_pos, hx_pos, hJ_pos, hE_lt1]
          have : 0 < (1 + ε) / lam0 := div_pos h1ε_pos hlam0_pos
          have : 0 ≤ d0 / lam0 := div_nonneg hd0_nn hlam0_pos.le
          linarith only [h1, hε_lt, ‹0 < (1 + ε) / lam0›, ‹0 ≤ d0 / lam0›]
        · have h1 : (1 + ε) / lam0 ≤ 1 := (div_le_one hlam0_pos).mpr hlam0_ge
          linarith only [h1, hUY_raw, hv_64, hK1_lo]
    -- Combine hpre' and hI_bd:
    have hΔ_bd : WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (lam0 / u) ≤
        K1 + (83 : ℝ) / 1000 + d0 / lam0 := by
      dsimp only [WallNeedle.Δ_of]
      have hsup : univ.sup' univ_nonempty (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) / (lam0 / u) ≤
          K1 + (16 : ℝ) / 1000 := by
        rw [div_le_iff₀ (div_pos hlam0_pos hu_pos)]
        refine Finset.sup'_le _ _ (fun i _ => ?_)
        exact (div_le_iff₀ (div_pos hlam0_pos hu_pos)).mp (hI_bd i).2
      have hinf : -(67 : ℝ) / 1000 - d0 / lam0 ≤
          univ.inf' univ_nonempty (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) / (lam0 / u) := by
        rw [le_div_iff₀ (div_pos hlam0_pos hu_pos)]
        refine Finset.le_inf' _ _ (fun i _ => ?_)
        exact (le_div_iff₀ (div_pos hlam0_pos hu_pos)).mp (hI_bd i).1
      rw [sub_div]; linarith only [hsup, hinf]
    have hΔ_eq : WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) =
        (lam0 / u) * (WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (lam0 / u)) := by
      field_simp [hu_pos.ne', hlam0_pos.ne']
    have hlam0_Δ : lam0 * (K1 + (83 : ℝ) / 1000 + d0 / lam0) ≤
        (K1 + (83 : ℝ) / 1000) * (y + (33 : ℝ) / 1000) + d0 := by
      have : lam0 * (K1 + (83 : ℝ) / 1000 + d0 / lam0) =
          (K1 + (83 : ℝ) / 1000) * lam0 + d0 := by field_simp [hlam0_pos.ne']
      rw [this]; dsimp only [lam0]
      nlinarith only [hε_lt, hK1_lo]
    rw [hΔ_eq, ← mul_assoc]
    have hΔ_nn : 0 ≤ WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (lam0 / u) := by
      dsimp only [WallNeedle.Δ_of]
      refine div_nonneg ?_ (div_pos hlam0_pos hu_pos).le
      linarith [Finset.inf'_le (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) (mem_univ (1 : Fin 7)),
                Finset.le_sup' (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) (mem_univ (1 : Fin 7))]
    calc √(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) * (lam0 / u) *
            (WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (lam0 / u))
        ≤ (lam0 / 8) * (K1 + (83 : ℝ) / 1000 + d0 / lam0) :=
          mul_le_mul hpre' hΔ_bd hΔ_nn (by positivity)
      _ = (lam0 * (K1 + (83 : ℝ) / 1000 + d0 / lam0)) / 8 := by ring
      _ ≤ ((K1 + (83 : ℝ) / 1000) * (y + (33 : ℝ) / 1000) + d0) / 8 :=
          div_le_div_of_nonneg_right hlam0_Δ (by norm_num)
  -- Outer triangle bounds: ρ ≥ 0.99, E_fac ≤ 1.084
  have hρ_bd : (99 : ℝ) / 100 ≤
      √(⟪(Y_v - X) - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P, (Y_v - X) - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) := by
    have hLn_pos : 0 < Ln := lt_of_lt_of_le (mul_pos (lt_trans zero_lt_one hR1) hDn_pos) hRD_le_L
    set n0_raw := Y_v - (w / pn) • P
    have hPP : ⟪P, P⟫ = pn * YY := by rw [hpn_eq]; exact (div_mul_cancel₀ _ hYY_pos.ne').symm
    have hn0P : ⟪n0_raw, P⟫ = 0 := by
      dsimp only [n0_raw]; rw [inner_sub_left, real_inner_smul_left, hYP, hPP]
      field_simp [hpn_pos.ne']; ring
    have hYY_eq : ⟪Y_v, Y_v⟫ = YY := rfl
    have hn0_sq : ⟪n0_raw, n0_raw⟫ = (Ln / pn) * YY := by
      have h1 : ⟪Y_v - (w / pn) • P, Y_v - (w / pn) • P⟫ =
          ⟪Y_v, Y_v⟫ - 2 * (w / pn) * ⟪Y_v, P⟫ + (w / pn) ^ 2 * ⟪P, P⟫ := by
        have e1 := @inner_sub_left ℝ _ _ _ _ Y_v ((w / pn) • P) (Y_v - (w / pn) • P)
        have e2 := @inner_sub_right ℝ _ _ _ _ Y_v Y_v ((w / pn) • P)
        have e3 := @inner_sub_right ℝ _ _ _ _ P Y_v ((w / pn) • P)
        rw [e1, e2, real_inner_smul_left, e3, real_inner_smul_right, real_inner_smul_right, hPY, hYP]
        ring
      change ⟪Y_v - (w / pn) • P, Y_v - (w / pn) • P⟫ = (Ln / pn) * YY
      rw [h1, hYY_eq, hYP, hPP]; field_simp [hpn_pos.ne']; rw [← hLn_eq_p]; ring
    set perp := (Y_v - X) - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P
    have hdot : ⟪n0_raw, perp⟫ = (Ln / pn - nu) * YY + (w / pn) * ⟪X, P⟫ := by
      dsimp only [perp]; rw [inner_sub_right, real_inner_smul_right, hn0P, mul_zero, sub_zero]
      change ⟪Y_v - (w / pn) • P, Y_v - X⟫ = _
      have e1 := @inner_sub_left ℝ _ _ _ _ Y_v ((w / pn) • P) (Y_v - X)
      have e2 := @inner_sub_right ℝ _ _ _ _ Y_v Y_v X
      have e3 := @inner_sub_right ℝ _ _ _ _ P Y_v X
      have hYX : ⟪Y_v, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY
      rw [e1, e2, real_inner_smul_left, e3, hYY_eq, hYX, hPY, real_inner_comm P X]
      field_simp [hpn_pos.ne']; rw [← hLn_eq_p]; ring
    have hnu_ub : nu ≤ (33 : ℝ) / 1000 * ((1 : ℝ) / 64) := by
      have hnu_eq : nu = ε * (x_ - E) := by
        dsimp only [ε]; rw [hx_def]; field_simp [(by linarith only [hs1] : s - 1 ≠ 0)]; ring
      rw [hnu_eq]; nlinarith only [hε_pos, hε_lt, hE_pos, hx_le_w, hw_64, hw_pos]
    have hdot_lb : (Ln / pn - nu) * YY ≤ ⟪n0_raw, perp⟫ := by
      rw [hdot]
      have : 0 ≤ (w / pn) * ⟪X, P⟫ := mul_nonneg (div_nonneg hw_pos.le hpn_pos.le)
        (by have := mul_pos hXP_pos hYY_pos; rw [div_mul_cancel₀ _ hYY_pos.ne'] at this; linarith only [this])
      linarith only [this]
    have hCS : ⟪n0_raw, perp⟫ ^ 2 ≤ ⟪n0_raw, n0_raw⟫ * ⟪perp, perp⟫ := by
      rw [sq]; exact real_inner_mul_inner_self_le n0_raw perp
    have hsq_lb : ((99 : ℝ) / 100) ^ 2 ≤ ⟪perp, perp⟫ / YY := by
      have hLp : (983 : ℝ) / 1000 ≤ Ln / pn := by
        rw [le_div_iff₀ hpn_pos, ← hLn_eq_p]
        have hw2_L : w ^ 2 ≤ (1 : ℝ) / 64 / ((95 : ℝ) / 100) * Ln := by
          nlinarith only [hD_le_L, hD_lb, hw_64, hw_pos]
        linarith only [hw2_L, hLn_pos]
      have h1 : ((Ln / pn - nu) * YY) ^ 2 ≤ ((Ln / pn) * YY) * ⟪perp, perp⟫ := by
        rw [← hn0_sq]
        have hnn : 0 ≤ (Ln / pn - nu) * YY :=
          mul_nonneg (by linarith only [hLp, hnu_ub]) hYY_pos.le
        exact le_trans (pow_le_pow_left₀ hnn hdot_lb 2) hCS
      have h2 : (Ln / pn - nu) ^ 2 ≤ (Ln / pn) * (⟪perp, perp⟫ / YY) := by
        have h3 : ((Ln / pn - nu) ^ 2) * (YY * YY) ≤ ((Ln / pn) * (⟪perp, perp⟫ / YY)) * (YY * YY) := by
          have hl : ((Ln / pn - nu) ^ 2) * (YY * YY) = ((Ln / pn - nu) * YY) ^ 2 := by ring
          have hr : ((Ln / pn) * (⟪perp, perp⟫ / YY)) * (YY * YY) = ((Ln / pn) * YY) * ⟪perp, perp⟫ := by
            field_simp [hYY_pos.ne']
          linarith only [h1, hl, hr]
        exact le_of_mul_le_mul_right h3 (mul_pos hYY_pos hYY_pos)
      have h3 : ((99 : ℝ) / 100) ^ 2 * (Ln / pn) ≤ (Ln / pn - nu) ^ 2 := by
        have hLp_le1 : Ln / pn ≤ 1 := (div_le_one hpn_pos).mpr hL_le_p
        nlinarith only [hLp, hLp_le1, hnu_ub]
      have h4 : ((99 : ℝ) / 100) ^ 2 * (Ln / pn) ≤ (Ln / pn) * (⟪perp, perp⟫ / YY) :=
        le_trans h3 h2
      exact le_of_mul_le_mul_left (by linarith only [h4]) (div_pos hLn_pos hpn_pos)
    exact Real.le_sqrt_of_sq_le hsq_lb
  have hE_bd : max 1 (qn / pn) - min 0 (qn / pn) ≤ (1084 : ℝ) / 1000 := by
    have hqn_eq' : qn = w - ⟪X, P⟫ / YY := by
      rw [hqn_eq, inner_sub_left, hYP]; field_simp [hYY_pos.ne']
    have hqp_ub : qn / pn ≤ (105 : ℝ) / 100 := by
      have h1 : qn ≤ w := by rw [hqn_eq']; linarith only [hXP_pos]
      have h2 : w ≤ (105 : ℝ) / 100 * pn := by
        have h1mv_pos : 0 < 1 - v := by linarith only [hv_64]
        have h1ε_pos : 0 < 1 + ε := by linarith only [hε_pos]
        have hD_ex : (1 - v) * w ≤ (1 + ε) * Dn := by
          have := (div_le_iff₀ h1ε_pos).mp hD_lb_ex; linarith only [this]
        have hDp : (1 - v) * w ≤ (1 + ε) * pn := by
          nlinarith only [hD_ex, hD_le_L, hL_le_p, h1ε_pos]
        have hcoef : (1 + ε) ≤ (105 : ℝ) / 100 * (1 - v) := by
          nlinarith only [hε_lt, hv_64]
        nlinarith only [hDp, hcoef, h1mv_pos, hpn_pos]
      exact (div_le_iff₀ hpn_pos).mpr (le_trans h1 h2)
    have hqp_lb : -(34 : ℝ) / 1000 ≤ qn / pn := by
      have hXP_eq : ⟪X, P⟫ / YY = ε * (Dn + (x_ - E) * w) := by
        have hXB : X = (1 / g) • B_old + nu • Y_v := by
          dsimp only [B_old, x_old]
          rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul,
              smul_smul, smul_smul]
          have hcoef : (1 / g) * e - (1 / g) * (g * nu + e) + nu = 0 := by
            field_simp [hg_pos.ne']; ring
          have h0 : ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v = 0 := by
            rw [← sub_smul, ← add_smul, hcoef, zero_smul]
          calc X = X + 0 := (add_zero X).symm
            _ = X + (((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v) := by rw [← h0]
            _ = X + ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v := by module
        have hBP : ⟪B_old, P⟫ = u * Dn * YY := by
          have hBY : ⟪B_old, Y_v⟫ = 0 := by
            dsimp only [B_old, x_old]
            rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_smul_left, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
          rw [show P = H_old + w • Y_v by dsimp only [H_old]; module,
              inner_add_right, real_inner_smul_right, hBY, mul_zero, add_zero]
          have hBH : ⟪B_old, H_old⟫ / YY = u * Dn := hDn_old
          exact (div_eq_iff hYY_pos.ne').mp hBH
        have hnu_eq : nu = ε * (x_ - E) := by
          dsimp only [ε]; rw [hx_def]; field_simp [(by linarith only [hs1] : s - 1 ≠ 0)]; ring
        rw [hXB, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBP, hYP, hnu_eq]
        dsimp only [u]; field_simp [hYY_pos.ne', hg_pos.ne']
      have h1 : qn ≥ -ε * (Dn + x_ * w) := by
        rw [hqn_eq', hXP_eq]
        have hpos_Ew : 0 ≤ ε * (E * w) := mul_nonneg hε_pos.le (mul_nonneg hE_pos.le hw_pos.le)
        linarith only [hw_pos, hpos_Ew]
      have h2 : ε * (Dn + x_ * w) ≤ (34 : ℝ) / 1000 * pn := by
        have h3 : Dn + x_ * w ≤ (1 + (1 : ℝ) / 64 / ((95 : ℝ) / 100)) * pn := by
          have hxw2 : x_ * w ≤ w ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx_le_w hw_pos.le
          have hw2_p : w ^ 2 ≤ (1 : ℝ) / 64 / ((95 : ℝ) / 100) * pn := by
            nlinarith only [hD_le_L, hL_le_p, hD_lb, hw_64, hw_pos]
          linarith only [hD_le_L, hL_le_p, hxw2, hw2_p]
        nlinarith only [h3, hε_lt, hε_pos, hpn_pos]
      rw [le_div_iff₀ hpn_pos]; linarith only [h1, h2]
    have hmax : max 1 (qn / pn) ≤ (105 : ℝ) / 100 := max_le (by norm_num) hqp_ub
    have hmin : -(34 : ℝ) / 1000 ≤ min 0 (qn / pn) := le_min (by norm_num) hqp_lb
    linarith only [hmax, hmin]
  have hgap := a64_gap_1084 hy_ge1 hy_le29 hK1_lo hcase
  have hbox : BoxApplies (univ.image x) := by
    have h1 := WallNeedle.boxApplies_of_needle_gram N hLt hh_pos.le hh1 hk_pos hg_pos
      (μ_fac := μ_fac) (w_fac := w_fac) (ρ_lo := (99 : ℝ) / 100) (E_fac := (1084 : ℝ) / 1000)
      (lam := lam)
      (by positivity) (by positivity) (by norm_num) (by norm_num) hYY_pos
    dsimp only at h1
    have hnu_sub : ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = nu := hX_eq.symm
    have hv_sub : ⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = v := hZ_eq.symm
    rw [hnu_sub, hv_sub, ← hw_def] at h1
    have hNn_old_pos : 0 < Nn_old := by rw [hNn_old]; positivity
    have hDn_old_pos : 0 < Dn_old := by rw [hDn_old]; positivity
    exact h1 hNn_old_pos hDn_old_pos (by rw [← hpn_eq]; exact hpn_pos)
      (by rw [← hLn_eq, ← hpn_eq]; exact hQ_bd) hμ_bd
      (by convert hρ_bd using 2) (by rw [← hqn_eq, ← hpn_eq]; exact hE_bd) hgap
  exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hbox)

set_option maxHeartbeats 800000 in
/-- Core contradiction for `64 ≤ a`: closes BOTH `k < 1` (using `hW18`) and `1 ≤ k`
    (using `hSZS`, `hFar`, and `hAK`). -/
private theorem wallA64_core {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hs : 1 < N.s)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0)
    (hJ : -N.a0 * (N.h2 - 1) < N.h0 * -N.a2)
    (htcse : N.t * -N.a2 ≠ N.s * -N.b2)
    (hm1ne : (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2)
    (hδ_pos : 0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
      (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hE01 : (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0))
    (hbranch : N.h2 < 1 ∨
      (1 ≤ N.h2 ∧
        N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s ∧
        ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) ∧
        -N.a0 * (N.h2 - 1) < N.h2 * (1 - N.h0)))
    (ha64 : 64 ≤ -N.a0) :
    False := by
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
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs ht hhk hha hHM hordS
  have hgn := hGN hs hq hJ
  have hck : k < c := by
    have : 0 < (s - 1) * e := mul_pos (by linarith) H.he
    exact sub_pos.mp (pos_of_mul_pos_right (by linarith [hgn.1, this]) H.ht.le)
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set R := r / h
  set E := e / u; set δ := 1 - b - r * E; set J := t - E
  have hs1_pos : 0 < s - 1 := by linarith only [hs]
  have hε_pos : 0 < ε := div_pos one_pos hs1_pos
  have hg1 : 1 < g := by dsimp only [g]; linarith only [hck]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos H.he hu_pos
  have hR1 : 1 < R := by
    dsimp only [R, r, ε]
    rw [one_lt_div H.hh]
    have : (a - h) * (1 / (s - 1)) = (a - h) / (s - 1) := by ring
    rw [this, lt_div_iff₀ hs1_pos]; linarith only [hgn.2]
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1
  have hr_pos : 0 < r := by
    have : h < r := (one_lt_div H.hh).mp hR1; linarith only [H.hh, this]
  have hJ_pos : 0 < J := by
    dsimp only [J, E, u, g, ε]
    rw [sub_pos, div_lt_iff₀ (mul_pos hg_pos hε_pos)]
    have h1' : (s - 1) * e < t * (1 + c - k) := by linarith only [hgn.1, H.ht]
    have h2' := div_lt_div_of_pos_right h1' hs1_pos
    have hl : (s - 1) * e / (s - 1) = e := by field_simp [hs1_pos.ne']
    have hr : t * (1 + c - k) / (s - 1) = t * ((1 + c - k) * (1 / (s - 1))) := by ring
    linarith only [h2', hl, hr]
  have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
  have hδ_nn : 0 ≤ δ := by
    have : r * E = (a - h) / g * e := by dsimp only [r, E, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
    dsimp only [δ]; rw [this]; linarith only [hδ_pos]
  have hba : b < a := by
    have hb_lt1 : b < 1 := by nlinarith only [hδ_nn, hr_pos, hE_pos]
    linarith only [hb_lt1, ha64]
  -- Vector & Gram definitions in the (s-1)-rescaled frame
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set nu := ⟪X, Y_v⟫ / YY; set v := ⟪Z, Y_v⟫ / YY; set w := v - nu; set x_ := g * nu / u + E
  set F := g • X + e • Y_v
  set B_old := F - (g * nu + e) • Y_v
  set H_v := P - w • Y_v
  set Nn := ⟪B_old, B_old⟫ / YY / u ^ 2
  set Dn := ⟪B_old, H_v⟫ / YY / u
  set Ln := ⟪H_v, H_v⟫ / YY
  set pn := ⟪P, P⟫ / YY
  set qn := ⟪Y_v - X, P⟫ / YY
  have hx_eq_alt : x_ = (s - 1) * nu + E := by
    dsimp only [x_, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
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
  have hBB : ⟪B_old, B_old⟫ = u ^ 2 * Nn * YY := by
    dsimp only [Nn]; field_simp [hu_pos.ne', hYY_ne]
  have hBH : ⟪B_old, H_v⟫ = u * Dn * YY := by
    dsimp only [Dn]; field_simp [hu_pos.ne', hYY_ne]
  have hHB : ⟪H_v, B_old⟫ = u * Dn * YY := by rw [real_inner_comm]; exact hBH
  have hHH : ⟪H_v, H_v⟫ = Ln * YY := by dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hX_BH : X = (1 / g) • B_old + nu • Y_v := by
    dsimp only [B_old, F]
    rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul,
        smul_smul, smul_smul]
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
    · congr 1; dsimp only [u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
    · congr 1; rw [hx_eq_alt]; dsimp only [ε]; field_simp [hs1_pos.ne']; ring
  have hP_BH : P = H_v + w • Y_v := by dsimp only [H_v]; module
  -- Non-degeneracy of B_old ⇒ 0 < Nn, and P ≠ 0 ⇒ 0 < pn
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
  -- Unpack CoreRowsN and OB6
  have hC_raw := hCR hs hq hJ htcse hm1ne
  dsimp only at hC_raw
  obtain ⟨hYT_raw, hUY_raw, hEP_raw, hOAP_raw, hAXn_raw, hAXp_raw, -, hW18_raw, -, -, hZV_raw, hv_raw, hflt_raw, hfge_raw⟩ := hC_raw
  have hBC_raw : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.2
  -- Scalar translations for a64_basic
  have hYT_sc : w ≤ (a - h) / (s - 1) / h * x_ := by
    have hev : ⟪Y_v, TT x a h c e k⟫ = (h * g * w - (a - h) * (g * nu + e)) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ, hYX, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, g]; ring
    rw [hev] at hYT_raw
    have hle : h * g * w ≤ (a - h) * (g * nu + e) := by
      by_contra hc; push Not at hc
      linarith only [hYT_raw, mul_pos (sub_pos.2 hc) hYY_pos]
    have hx_m : g * nu + e = u * x_ := by
      rw [hx_eq_alt]; dsimp only [u, E, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
    rw [hx_m] at hle
    have hdiv := div_le_div_of_nonneg_right hle (mul_pos H.hh hg_pos).le
    calc w = h * g * w / (h * g) := by field_simp [H.hh.ne', hg_pos.ne']
      _ ≤ (a - h) * (u * x_) / (h * g) := hdiv
      _ = (a - h) / (s - 1) / h * x_ := by dsimp only [u, ε]; field_simp [H.hh.ne', hg_pos.ne', hs1_pos.ne']
  have hUY_raw_sc : s * nu + t ≤ v := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y_v := by
      dsimp only [Z, X, Y_v]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hev : ⟪x 3 - x 6, Y_v⟫ = (v - s * nu - t) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    rw [hev] at hUY_raw
    by_contra hc; push Not at hc
    have hneg : v - s * nu - t < 0 := by linarith only [hc]
    linarith only [hUY_raw, mul_neg_of_neg_of_pos hneg hYY_pos]
  have hUY_sc : t - e / (g / (s - 1)) + x_ ≤ w := by
    have heq : t - e / (g / (s - 1)) + x_ = t + (s - 1) * nu := by
      rw [hx_eq_alt]; dsimp only [E, u, ε]
      have : g * (1 / (s - 1)) = g / (s - 1) := by ring
      rw [this]; ring
    rw [heq]; dsimp only [w]; linarith only [hUY_raw_sc]
  have hv_le : a * v ≤ b := by
    change a * ⟪Z, Y_v⟫ ≤ b * YY at hv_raw
    rw [hZY] at hv_raw
    by_contra hc; push Not at hc
    linarith only [hv_raw, mul_lt_mul_of_pos_right hc hYY_pos]
  have hOB_sc : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) := by
    have eB : x 4 - x 6 = (-1 / u) • B_old + (-(t + (s - 1) * nu)) • Y_v := by
      have h1' : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
      have hR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      rw [h1', hR, show X - (s • X + t • Y_v) = (1 - s) • X + (-t) • Y_v by module, hX_BH']
      have hcoef1 : (1 - s) * (ε / u) = -1 / u := by dsimp only [ε]; field_simp [hs1_pos.ne']; ring
      have hcoef2 : (1 - s) * (ε * (x_ - E)) + -t = -(t + (s - 1) * nu) := by
        rw [hx_eq_alt]; dsimp only [ε]; field_simp [hs1_pos.ne']; ring
      rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
    have eC : x 5 - x 6 = (-(1 + ε) / u) • B_old + (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) • Y_v := by
      have h1' : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
      have hR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      rw [h1', hR, show Y_v - (s • X + t • Y_v) = (-s) • X + (1 - t) • Y_v by module, hX_BH']
      have hcoef1 : -s * (ε / u) = -(1 + ε) / u := by dsimp only [ε]; field_simp [hs1_pos.ne']; ring
      have hcoef2 : -s * (ε * (x_ - E)) + (1 - t) =
          1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))) := by
        have hE' : e / (g / (s - 1)) = E := by dsimp only [E, u, ε]; ring
        rw [hE', hx_eq_alt]; dsimp only [ε]; field_simp [hs1_pos.ne']; ring
      rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
    have hdot : ⟪x 4 - x 6, x 5 - x 6⟫ =
        ((1 + ε) * Nn - (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))))) * YY := by
      rw [eB, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hBY, hYB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hBC_raw
    by_contra hc; push Not at hc
    linarith only [hBC_raw, mul_pos (sub_pos.2 hc) hYY_pos]
  have hCP_sc : w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) ≤ (1 + ε) * Dn := by
    have eC : x 5 - x 6 = (-(1 + ε) / u) • B_old + (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) • Y_v := by
      have h1' : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
      have hR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      rw [h1', hR, show Y_v - (s • X + t • Y_v) = (-s) • X + (1 - t) • Y_v by module, hX_BH']
      have hcoef1 : -s * (ε / u) = -(1 + ε) / u := by dsimp only [ε]; field_simp [hs1_pos.ne']; ring
      have hcoef2 : -s * (ε * (x_ - E)) + (1 - t) =
          1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))) := by
        have hE' : e / (g / (s - 1)) = E := by dsimp only [E, u, ε]; ring
        rw [hE', hx_eq_alt]; dsimp only [ε]; field_simp [hs1_pos.ne']; ring
      rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
    have hdot : ⟪x 5 - x 6, P⟫ =
        (w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) - (1 + ε) * Dn) * YY := by
      rw [eC, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hBY, hYH, hBH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hCP_raw
    by_contra hc; push Not at hc
    linarith only [hCP_raw, mul_pos (sub_pos.2 hc) hYY_pos]
  have hEP_sc : (a - h) / (s - 1) / h * Dn +
      ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln := by
    have eOY : x 0 - x 5 = h • H_v + (-r / u) • B_old + (h * w - r * x_ - δ) • Y_v := by
      have eO : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [show x 0 - x 5 = (x 0 - x 1) - Y_v by dsimp only [Y_v]; module, eO, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v - 1 = h * w - r * x_ - δ := by
        have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
        rw [hv_eq]; dsimp only [r, δ]; ring
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) - Y_v
          = h • H_v + ((-a) * (ε / u) + h * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v - 1) • Y_v := by module
        _ = h • H_v + (-r / u) • B_old + (h * w - r * x_ - δ) • Y_v := by
            rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
    have hdot : ⟪x 0 - x 5, P⟫ = (h * Ln - r * Dn + (h * w - r * x_ - δ) * w) * YY := by
      rw [eOY, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hYH, hBY, hBH, hHH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hEP_raw
    have hge : 0 ≤ h * Ln - r * Dn + (h * w - r * x_ - δ) * w := by
      by_contra hc; push Not at hc
      linarith only [hEP_raw, mul_neg_of_neg_of_pos hc hYY_pos]
    have hdiv := div_le_div_of_nonneg_right (show r * Dn + (r * x_ - h * w + δ) * w ≤ h * Ln by linarith only [hge]) H.hh.le
    calc (a - h) / (s - 1) / h * Dn +
            ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w
        = (r * Dn + (r * x_ - h * w + δ) * w) / h := by
          have hE' : e / (g / (s - 1)) = E := by dsimp only [E, u, ε]; ring
          rw [hE']; dsimp only [r, δ, ε]; field_simp [H.hh.ne', hs1_pos.ne']
      _ ≤ h * Ln / h := hdiv
      _ = Ln := by field_simp [H.hh.ne']
  have hZV_sc : Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn := by
    set z_v := ⟪x 0 - x 1, Y_v⟫ / YY
    have eO : x 0 - x 1 = h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v := by
      have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eO0, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v = 1 - δ - r * x_ + h * w := by
        have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
        rw [hv_eq]; dsimp only [r, δ]; ring
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v)
          = h • H_v + ((-a) * (ε / u) + h * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v) • Y_v := by module
        _ = h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v := by
            rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
    have hz_eq : z_v = 1 - δ - r * x_ + h * w := by
      dsimp only [z_v]; rw [eO, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hHY, hBY, show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]; ring
    have eV : (1 / h) • ((x 0 - x 1) - z_v • Y_v) = H_v + (-R / u) • B_old := by
      rw [eO, hz_eq]
      calc (1 / h) • (h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v -
              (1 - δ - r * x_ + h * w) • Y_v)
          = ((1 / h) * h) • H_v + ((1 / h) * (-r / u)) • B_old := by module
        _ = H_v + (-R / u) • B_old := by
            rw [one_div_mul_cancel H.hh.ne', one_smul]; congr 2; dsimp only [R]; ring
    have hdot : ⟪Z, (1 / h) • ((x 0 - x 1) - z_v • Y_v)⟫ =
        (Ln - (R - ε) * Dn - R * ε * Nn) * YY := by
      rw [eV, hZ_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHH, hHB, hBH, hBB, hHY, hBY, hYH, hYB]
      dsimp only [u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
    rw [hdot] at hZV_raw
    have hle : Ln - (R - ε) * Dn - R * ε * Nn ≤ 0 := by
      by_contra hc; push Not at hc
      linarith only [hZV_raw, mul_pos hc hYY_pos]
    have hR_eq : (a - h) / (s - 1) / h = R := by dsimp only [R, r, ε]; ring
    rw [hR_eq]; linarith only [hle]
  have hAX_neg_sc : nu ≤ 0 →
      k * Dn - (c - k) / (s - 1) * Nn + (x_ - e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0 := by
    intro hnu
    have hAX' := hAXn_raw (by rw [hXY]; exact mul_nonpos_of_nonpos_of_nonneg hnu hYY_pos.le)
    have eA : x 2 - x 1 = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
      have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eA0, hX_BH', hZ_BH]
      have hcY : -c * (ε * (x_ - E)) + -e + k * v = k * w - C * x_ - ε * E := by
        have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
        have hεE : (c - k) * ε * E - e = -ε * E := by
          dsimp only [E, u, g, ε]
          have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
          field_simp [hs1_pos.ne', hne_g]; ring
        rw [hv_eq]; dsimp only [C]; linarith only [hεE]
      calc (-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v)
          = k • H_v + ((-c) * (ε / u) + k * (1 / g)) • B_old + (-c * (ε * (x_ - E)) + -e + k * v) • Y_v := by module
        _ = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
            rw [hcY]; congr 2; dsimp only [C, u, g, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
    have hdot : ⟪x 2 - x 1, X⟫ =
        ε * (k * Dn - C * Nn + (x_ - E) * (k * w - C * x_ - ε * E)) * YY := by
      rw [eA, hX_BH']
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hYH, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hAX'
    have hle : k * Dn - C * Nn + (x_ - E) * (k * w - C * x_ - ε * E) ≤ 0 := by
      by_contra hc; push Not at hc
      linarith only [hAX', mul_pos (mul_pos hε_pos hc) hYY_pos]
    have hC_eq : (c - k) / (s - 1) = C := by dsimp only [C, ε]; ring
    have hE_eq : e / (g / (s - 1)) = E := by dsimp only [E, u, ε]; ring
    rw [hC_eq, hE_eq]; exact hle
  have hAX_pos_sc : 0 ≤ nu → k * Dn - (c - k) / (s - 1) * Nn ≤ 0 := by
    intro hnu
    have hAX' := hAXp_raw (by rw [hXY]; exact mul_nonneg hnu hYY_pos.le)
    have eA : x 2 - x 1 = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
      have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eA0, hX_BH', hZ_BH]
      have hcY : -c * (ε * (x_ - E)) + -e + k * v = k * w - C * x_ - ε * E := by
        have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
        have hεE : (c - k) * ε * E - e = -ε * E := by
          dsimp only [E, u, g, ε]
          have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
          field_simp [hs1_pos.ne', hne_g]; ring
        rw [hv_eq]; dsimp only [C]; linarith only [hεE]
      calc (-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v)
          = k • H_v + ((-c) * (ε / u) + k * (1 / g)) • B_old + (-c * (ε * (x_ - E)) + -e + k * v) • Y_v := by module
        _ = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
            rw [hcY]; congr 2; dsimp only [C, u, g, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
    have hdot : ⟪x 2 - x 1, nu • Y_v - X⟫ = ε * (C * Nn - k * Dn) * YY := by
      have hperp : nu • Y_v - X = (-(ε / u)) • B_old := by
        rw [hX_BH]
        have h1g : (1 : ℝ) / g = ε / u := by dsimp only [u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
        rw [h1g]; module
      rw [eA, hperp]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hHY, hHB, hBB, hYB]
      field_simp [hu_pos.ne']; ring
    have hAX'' : 0 ≤ YY * ⟪x 2 - x 1, nu • Y_v - X⟫ := by
      have heq : ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - YY • (x 4 - x 1) = YY • (nu • Y_v - X) := by
        rw [hXY]; dsimp only [X, Y_v]; module
      rwa [heq, real_inner_smul_right] at hAX'
    rw [hdot] at hAX''
    have hge : 0 ≤ C * Nn - k * Dn := by
      by_contra hc; push Not at hc
      linarith only [hAX'', mul_neg_of_pos_of_neg hYY_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos hc) hYY_pos)]
    have hC_eq : (c - k) / (s - 1) = C := by dsimp only [C, ε]; ring
    rw [hC_eq]; linarith only [hge]
  -- Apply a64_basic (6)–(9)
  have hδ_nn' : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) := by
    have : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
    rw [this]; exact hδ_nn
  have hE_eq_u : e / (g / (s - 1)) = E := by
    dsimp only [E, u, ε]; congr 1; ring
  have hJ_pos' : 0 < t - e / (g / (s - 1)) := by rwa [hE_eq_u]
  have hE_pos' : 0 < e / (g / (s - 1)) := by rwa [hE_eq_u]
  have hR1' : 1 < (a - h) / (s - 1) / h := by
    have : (a - h) / (s - 1) / h = R := by dsimp only [R, r, ε]; ring
    rwa [this]
  obtain ⟨hx_pos, hx_le_w, hw_ub, hv_ub, hz_pos, hz_le1,
          hN_le_w, hN_le_D, hD_lb_ex, hD_le_RN, hδ_ub, hRD_le_L, hL_le_Rstar,
          hkD_ub, hD_Ckw⟩ :=
    a64_basic H.ha H.hb H.hc H.he H.hh H.hk hs H.ht ht h1 hhk hba hδ_nn' hJ_pos' hR1' hck
      rfl (by rw [hx_eq_alt]; congr 2; dsimp only [E, u, ε]; ring)
      hYT_sc hUY_sc hv_le hOB_sc hCP_sc hEP_sc hZV_sc hAX_neg_sc hAX_pos_sc hNn_pos
  have hw_pos : 0 < w := lt_of_lt_of_le hx_pos hx_le_w
  have hDn_pos : 0 < Dn := lt_of_lt_of_le hNn_pos hN_le_D
  -- Apply a64_scale (10)–(11)
  have hδ_ub' : 1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) ≤ (a - h) / (s - 1) * (1 / (s - 1)) := by
    have hl : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
    have hr : (a - h) / (s - 1) * (1 / (s - 1)) = r * ε := by dsimp only [r, ε]; ring
    rw [hl, hr]; exact hδ_ub
  have hz_le1' : 1 - (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1 := by
    have h1' : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
    have h2' : (a - h) / (s - 1) = r := by dsimp only [r, ε]; ring
    rw [h1', h2']; exact hz_le1
  obtain ⟨hr_h, hs_gt, hε_lt, hr_hh, hr_le, hδ_lt, hzv_gt, hv_64, hw_64⟩ :=
    a64_scale ha64 H.hb H.hc H.he H.hh h1 hs hck hδ_nn' hE_pos'
      rfl (by rw [hx_eq_alt]; congr 2; dsimp only [E, u, ε]; ring)
      hUY_raw_sc hE01 hw_ub hv_ub hw_pos hδ_ub' hx_le_w hz_le1' hR1'
  -- Derived bound D ≥ 0.95 w from (7) and (11)
  have hD_lb : (95 : ℝ) / 100 * w ≤ Dn := by
    have h1' : (95 : ℝ) / 100 ≤ (1 - v) / (1 + ε) := by
      rw [le_div_iff₀ (by linarith only [hε_pos])]
      nlinarith only [hv_64, hε_lt]
    exact le_trans (by
      have := mul_le_mul_of_nonneg_right h1' hw_pos.le
      have heq : (1 - v) / (1 + ε) * w = (1 - v) * w / (1 + ε) := by ring
      linarith only [this, heq]) hD_lb_ex
  -- X.P > 0 from CP_nonpos: Cc.P ≤ 0 ⇒ (1 - t) w / s ≤ X.P
  have hXP_pos : 0 < ⟪X, P⟫ / YY := by
    have eC' : x 5 - x 6 = (1 - t) • Y_v - s • X := by
      dsimp only [X, Y_v]; rw [N.x5, N.x6, N.x4, N.x1]; simp only [nfP]; module
    have hdot : ⟪x 5 - x 6, P⟫ = (1 - t) * w * YY - s * ⟪X, P⟫ := by
      rw [eC', inner_sub_left, real_inner_smul_left, real_inner_smul_left, hYP]; ring
    rw [hdot] at hCP_raw
    have hpos : 0 < (1 - t) * w * YY := mul_pos (mul_pos (by linarith only [ht]) hw_pos) hYY_pos
    have : 0 < s * ⟪X, P⟫ := by linarith only [hCP_raw, hpos]
    exact div_pos (pos_of_mul_pos_right this H.hs.le) hYY_pos
  -- Case split: k < 1 vs 1 ≤ k
  rcases hbranch with hk1 | ⟨hk1, hSZS_raw, hFar_raw, hAK_raw⟩
  · -- Branch 1: k < 1
    obtain ⟨hHK_lt, hca⟩ := hK2S.2 hk1
    have hCr : C < r := by dsimp only [C, r]; nlinarith only [hca, hhk, hε_pos]
    have hden_pos : 0 < c * (1 - h) - a * (1 - k) := by linarith only [hq]
    set lam18 := (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k))
    have hW18_sc : (lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) ≤ (r + ε) * Nn + (1 - h) * Dn := by
      have hW18' : ⟪x 0 - x 3, X + lam18 • Y_v⟫ ≤ 0 := by
        have hlam_eq : (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h)) = lam18 := by
          dsimp only [lam18]; congr 1; ring
        have h0 := hW18_raw hk1; rwa [hlam_eq] at h0
      have eOZ : x 0 - x 3 = (h - 1) • H_v + (-(r + ε) / u) • B_old + (1 - δ - r * x_ + h * w - v) • Y_v := by
        have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 0 - x 3 = (x 0 - x 1) - Z by dsimp only [Z]; module, eO0, hX_BH', hZ_BH]
        have hcY : -a * (ε * (x_ - E)) + b + h * v - v = 1 - δ - r * x_ + h * w - v := by
          have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
          rw [hv_eq]; dsimp only [r, δ]; ring
        calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) -
                (H_v + (1 / g) • B_old + v • Y_v)
            = (h - 1) • H_v + ((-a) * (ε / u) + (h - 1) * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v - v) • Y_v := by module
          _ = (h - 1) • H_v + (-(r + ε) / u) • B_old + (1 - δ - r * x_ + h * w - v) • Y_v := by
              rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
      have eXlam : X + lam18 • Y_v = (ε / u) • B_old + (ε * (x_ + lam18 / ε - E)) • Y_v := by
        rw [hX_BH', add_assoc, ← add_smul]; congr 2; field_simp [hε_pos.ne']; ring
      have hdot : ⟪x 0 - x 3, X + lam18 • Y_v⟫ =
          ε * ((x_ + lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) - (r + ε) * Nn - (1 - h) * Dn) * YY := by
        rw [eOZ, eXlam]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hHY, hYH, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hu_pos.ne']; ring
      rw [hdot] at hW18'
      have hle : (x_ + lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) - (r + ε) * Nn - (1 - h) * Dn ≤ 0 := by
        by_contra hc; push Not at hc
        linarith only [hW18', mul_pos (mul_pos hε_pos (sub_pos.2 hc)) hYY_pos]
      have hx_zv : 0 ≤ x_ * (1 - δ - r * x_ + h * w - v) := mul_nonneg hx_pos.le (by linarith only [hzv_gt])
      linarith only [hle, hx_zv]
    obtain ⟨hW18_bd, hk_gt⟩ := a64_wall18_lt ha64 H.hb H.hc H.he H.hh h1 H.hk hk1 hhk hca hck
      hs hw_pos hw_ub hN_le_w hD_Ckw hε_lt hr_hh hδ_lt hzv_gt hden_pos hW18_sc
    have hOA_bd : (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε := by
      have eOA : x 0 - x 2 = (h - k) • H_v + ((C - r) / u) • B_old + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) • Y_v := by
        have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, eO0, eA0, hX_BH', hZ_BH]
        have hcY : -a * (ε * (x_ - E)) + b + h * v - (-c * (ε * (x_ - E)) + -e + k * v) =
            (1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E) := by
          have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
          have hεE : (c - k) * ε * E - e = -ε * E := by
            dsimp only [E, u, g, ε]
            have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
            field_simp [hs1_pos.ne', hne_g]; ring
          rw [hv_eq]; dsimp only [r, C, δ]; linarith only [hεE]
        calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) -
              ((-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v))
            = (h - k) • H_v + ((c - a + h - k) * (1 / g)) • B_old +
                (-a * (ε * (x_ - E)) + b + h * v - (-c * (ε * (x_ - E)) + -e + k * v)) • Y_v := by
              have h1g : (1 : ℝ) / g = ε / u := by dsimp only [u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
              rw [h1g]; module
          _ = (h - k) • H_v + ((C - r) / u) • B_old + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) • Y_v := by
              rw [hcY]; congr 2; dsimp only [C, r, u, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
      have hdot : ⟪x 0 - x 2, P⟫ =
          ((C - r) * Dn + (h - k) * Ln + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w) * YY := by
        rw [eOA, hP_BH]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hHY, hYH, hBY, hBH, hHH, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hu_pos.ne']; ring
      rw [hdot] at hOAP_raw
      have hge : 0 ≤ (C - r) * Dn + (h - k) * Ln + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w := by
        by_contra hc; push Not at hc
        linarith only [hOAP_raw, mul_neg_of_neg_of_pos (sub_neg.2 hc) hYY_pos]
      have hzA_ub : (1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E) ≤ 1 + ε := by
        have : 0 ≤ (k - h) * w := mul_nonneg (by linarith only [hhk]) hw_pos.le
        have : 0 ≤ (r - C) * x_ := mul_nonneg (by linarith only [hCr]) hx_pos.le
        have : ε * E ≤ ε := by nlinarith only [hε_pos, hE_lt1]
        linarith only [hδ_nn, ‹0 ≤ (k - h) * w›, ‹0 ≤ (r - C) * x_›, ‹ε * E ≤ ε›]
      have hstep : (k * R - C) * Dn ≤ (1 + ε) * w := by
        have hr_eq : r = h * R := by dsimp only [R]; field_simp [H.hh.ne']
        have h1' : (k - h) * (R * Dn) ≤ (k - h) * Ln := mul_le_mul_of_nonneg_left hRD_le_L (by linarith only [hhk])
        have h2' := mul_le_mul_of_nonneg_right hzA_ub hw_pos.le
        have h3' : (k * R - C) * Dn ≤ (1 - δ - r * x_ + h * w - (k * w - C * x_ - ε * E)) * w := by
          have hid : (C - r) * Dn + (h - k) * Ln = -(k * R - C) * Dn + (k - h) * (R * Dn - Ln) := by
            rw [hr_eq]; ring
          linarith only [hge, hid, h1']
        linarith only [h3', h2']
      have hkR_C : 0 ≤ k * R - C := by
        have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
          have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
          dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_pos.ne', hne_g]; ring
        have hu_lt_kR : u < k * R := by
          have hpos1 : 0 < h * (g * (k * R / u - 1)) := by linarith only [hK2S.1, hK_eq]
          have hpos2 : 0 < k * R / u - 1 := pos_of_mul_pos_right (pos_of_mul_pos_right hpos1 H.hh.le) hg_pos.le
          exact (one_lt_div hu_pos).mp (by linarith only [hpos2])
        have hC_eq : C = u - ε := by dsimp only [C, u, g]; ring
        rw [hC_eq]; linarith only [hu_lt_kR, hε_pos]
      have hD_mul := mul_le_mul_of_nonneg_left hD_lb_ex hkR_C
      have heq : (k * R - C) * ((1 - v) * w / (1 + ε)) = (k * R - C) * ((1 - v) / (1 + ε)) * w := by ring
      have : (k * R - C) * ((1 - v) / (1 + ε)) * w ≤ (1 + ε) * w := by linarith only [hD_mul, hstep, heq]
      exact le_of_mul_le_mul_right this hw_pos
    obtain ⟨hkR_lt, hR_lt⟩ := a64_ratio_lt H.hh h1 H.hk hk1 hhk hCr hε_pos hε_lt hv_64 hr_hh hW18_bd hOA_bd
    have hC_lt : C < (217 : ℝ) / 100 := by linarith only [hCr, hr_le]
    have hkR_lt_u1 : 1 ≤ k → k * R < u + 1 := fun h => absurd h (not_le_of_gt hk1)
    have hfar_lt_sc : u ^ 2 * Nn ≤ (2 * k - 1) * u * Dn + k * (1 - k) * Ln + w ^ 2 / 4 := by
      have eAX : x 2 - x 4 = k • H_v + (-u / u) • B_old + (k * w - u * x_) • Y_v := by
        have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, eA0, hX_BH', hZ_BH]
        have hcY : -c * (ε * (x_ - E)) + -e + k * v - ε * (x_ - E) = k * w - u * x_ := by
          have hv_eq : v = w + ε * (x_ - E) := by rw [hx_eq_alt]; dsimp only [w, ε]; field_simp [hs1_pos.ne']; ring
          have huE : u * E = e := by dsimp only [E]; field_simp [hu_pos.ne']
          have hck_u : (c - k + 1) * ε = u := by dsimp only [u, g]; ring
          rw [hv_eq]; nlinarith only [huE, hck_u]
        calc (-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v) -
              ((ε / u) • B_old + (ε * (x_ - E)) • Y_v)
            = k • H_v + ((-c - 1) * (ε / u) + k * (1 / g)) • B_old +
                (-c * (ε * (x_ - E)) + -e + k * v - ε * (x_ - E)) • Y_v := by module
          _ = k • H_v + (-u / u) • B_old + (k * w - u * x_) • Y_v := by
              rw [hcY]; congr 2; dsimp only [u, g, ε]; field_simp [hs1_pos.ne', hg_pos.ne']; ring
      have eAZ : x 2 - x 3 = (k - 1) • H_v + (-u / u) • B_old + ((k - 1) * w - u * x_) • Y_v := by
        rw [show x 2 - x 3 = (x 2 - x 4) - P by dsimp only [P]; module, eAX, hP_BH]; module
      have hdot : ⟪x 2 - x 4, x 2 - x 3⟫ =
          (u ^ 2 * Nn - (2 * k - 1) * u * Dn + k * (k - 1) * Ln +
            (k * w - u * x_) * ((k - 1) * w - u * x_)) * YY := by
        rw [eAX, eAZ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hHY, hYH, hBY, hYB, hBH, hHB, hHH, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hu_pos.ne']; ring
      rw [hdot] at hflt_raw
      have hle : u ^ 2 * Nn - (2 * k - 1) * u * Dn + k * (k - 1) * Ln +
          (k * w - u * x_) * ((k - 1) * w - u * x_) ≤ 0 := by
        by_contra hc; push Not at hc
        linarith only [hflt_raw hk1, mul_pos hc hYY_pos]
      have hsq : -(k * w - u * x_) * ((k - 1) * w - u * x_) ≤ w ^ 2 / 4 := by
        nlinarith only [sq_nonneg (u * x_ - (2 * k - 1) * w / 2)]
      linarith only [hle, hsq]
    have hexc := a64_excursion_lt hk_gt hk1 hε_pos (by dsimp only [C, u, g]; ring)
      hR1 hR_lt rfl hkR_lt hε_lt hL_le_Rstar hw_64 hw_pos hD_lb hNn_pos rfl hfar_lt_sc
    exact a64_needle_close N hN LtN H.hh h1 H.hk H.he hs ht hhk hck hYY_pos
      rfl rfl rfl (by rw [hx_eq_alt])
      rfl rfl rfl rfl rfl hNn_pos hDn_pos hpn_pos hN_le_D hN_le_w hD_lb hD_lb_ex
      hw_pos hw_64 hv_64 hx_pos hx_le_w hUY_raw_sc hz_le1 hr_h hε_lt hR1 hR_lt
      hkR_lt_u1 hC_lt hD_le_RN hRD_le_L hL_le_Rstar hE_lt1 hJ_pos
      (by have : (a - h) * (1 / (s - 1)) / h = (a - h) / (s - 1) / h := by ring
          rwa [this])
      hXP_pos
      1 ((18 : ℝ) / 100) (max_eq_left hk1.le).symm hexc (Or.inl ⟨rfl, rfl⟩)
  · -- Branch 2: 1 ≤ k
    have hkR_gt_u : u < k * R := by
      have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
        have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_pos.ne', hne_g]; ring
      have : 0 < h * (g * (k * R / u - 1)) := by linarith only [hK2S.1, hK_eq]
      have : 1 < k * R / u := by linarith only [pos_of_mul_pos_right (pos_of_mul_pos_right this H.hh.le) hg_pos.le]
      exact (one_lt_div hu_pos).mp this
    have hkR_lt_u1 : k * R < u + 1 := by
      have hK_eq : h * s - (k * a - h * c) = h * ((u + 1) - k * R) / ε := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_pos.ne']; ring
      have hpos1 : 0 < h * ((u + 1) - k * R) / ε := by linarith only [hSZS_raw, hK_eq]
      have hpos2 : 0 < h * ((u + 1) - k * R) := (div_pos_iff_of_pos_right hε_pos).mp hpos1
      have hpos3 : 0 < (u + 1) - k * R := pos_of_mul_pos_right hpos2 H.hh.le
      linarith only [hpos3]
    have hfar_wall_sc : (k * (1 - δ) + h * ε * E) * (u - (k - 1) * R) ≤ r * (1 - k * δ / h + ε * E) := by
      have hden_pos : 0 < g * h / ε := div_pos (mul_pos hg_pos H.hh) hε_pos
      have h1' : (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) / (g * h / ε) ≤
          (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h / ε) :=
        div_le_div_of_nonneg_right hFar_raw hden_pos.le
      have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
      have hf1 : (g * (k * b + h * e) + e * (k * a - h * c)) / g = k * (1 - δ) + h * ε * E := by
        dsimp only [δ, r, E, u, g, ε]; field_simp [hne_g, hs1_pos.ne']; ring
      have hf2 : ε * (h * c + a * (1 - k)) / h = u - (k - 1) * R := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_pos.ne']; ring
      have hf3 : (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h) = 1 - k * δ / h + ε * E := by
        dsimp only [δ, r, E, u, g, ε]; field_simp [hne_g, H.hh.ne', hs1_pos.ne']; ring
      have hLHS_id : (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) / (g * h / ε) =
          (k * (1 - δ) + h * ε * E) * (u - (k - 1) * R) := by
        rw [← hf1, ← hf2]; field_simp [hg_pos.ne', H.hh.ne', hε_pos.ne']
      have hRHS_id : (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h / ε) =
          r * (1 - k * δ / h + ε * E) := by
        rw [← hf3]; dsimp only [r]; field_simp [hg_pos.ne', H.hh.ne', hε_pos.ne']
      rw [← hLHS_id, ← hRHS_id]; exact h1'
    have hC_eq : C = u - ε := by dsimp only [C, u, g]; ring
    obtain ⟨-, hR_lt, hk_lt, hC_lt⟩ := a64_ratio_ge (C := C) ha64 H.hh h1 hk1 hε_pos hε_lt hE_pos hE_lt1 hδ_nn
      hR1 hu_pos hr_hh hr_le hC_eq hkR_gt_u hkR_lt_u1 hAK_raw hfar_wall_sc
    have hfar_ge_sc : u ^ 2 * Nn ≤ k * u * Dn + k ^ 2 * w ^ 2 / 4 := by
      have hF_eq' : F = B_old + (u * x_) • Y_v := by
        dsimp only [B_old]
        have hx_m : g * nu + e = u * x_ := by
          rw [hx_eq_alt]; dsimp only [u, E, ε]; field_simp [hs1_pos.ne', hg_pos.ne']
        rw [hx_m]; module
      have hdot : ⟪F, F⟫ - k * ⟪F, P⟫ = (u ^ 2 * Nn - k * u * Dn + u * x_ * (u * x_ - k * w)) * YY := by
        rw [hF_eq', hP_BH]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hBY, hYB, hYH, hBH, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
        ring
      have hraw : ⟪F, F⟫ - k * ⟪F, P⟫ ≤ 0 := by linarith only [hfge_raw hk1]
      rw [hdot] at hraw
      have hle : u ^ 2 * Nn - k * u * Dn + u * x_ * (u * x_ - k * w) ≤ 0 := by
        by_contra hc; push Not at hc
        linarith only [hraw, mul_pos (sub_pos.2 hc) hYY_pos]
      have hsq : -u * x_ * (u * x_ - k * w) ≤ k ^ 2 * w ^ 2 / 4 := by
        nlinarith only [sq_nonneg (u * x_ - k * w / 2)]
      linarith only [hle, hsq]
    have hexc := a64_excursion_ge hk1 hk_lt hε_pos hC_eq
      hw_64 hw_pos hD_lb hNn_pos rfl hfar_ge_sc
    have hC_lt' : (c - k) * (1 / (s - 1)) < (217 : ℝ) / 100 := hC_lt
    exact a64_needle_close N hN LtN H.hh h1 H.hk H.he hs ht hhk hck hYY_pos
      rfl rfl rfl (by rw [hx_eq_alt])
      rfl rfl rfl rfl rfl hNn_pos hDn_pos hpn_pos hN_le_D hN_le_w hD_lb hD_lb_ex
      hw_pos hw_64 hv_64 hx_pos hx_le_w hUY_raw_sc hz_le1 hr_h hε_lt hR1 hR_lt
      (fun _ => hkR_lt_u1) hC_lt' hD_le_RN hRD_le_L hL_le_Rstar hE_lt1 hJ_pos
      (by have : (a - h) * (1 / (s - 1)) / h = (a - h) / (s - 1) / h := by ring
          rwa [this])
      hXP_pos
      k ((5 : ℝ) / 1000) (max_eq_right hk1).symm hexc (Or.inr ⟨hk_lt.le, rfl⟩)

/-- **`wallA64Lt_of`** (`HT498a`, `k < 1` half — needs NO `WallAKN`). -/
theorem wallA64Lt_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hE01 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0)) :
    WallA64LtN N := by
  intro hs hq hJ htcse hm1ne hk1
  by_contra hge
  push Not at hge
  exact wallA64_core N hN hD ht hMH hA hOS hGN hCR hs hq hJ htcse hm1ne
    (hδ_of hs hq hJ htcse hm1ne) (hK2S hs hq hJ htcse hm1ne) (hE01 hs hq hJ htcse hm1ne)
    (Or.inl hk1) hge

/-- **`wallA64_of`** (`HT498a`, full `A193` §1–§2): on the main side, off ties, `-N.a0 < 64`. -/
theorem wallA64_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hE01 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0))
    (hAK : WallAK.WallAKN N) :
    WallA64N N := by
  intro hs hq hJ htcse hm1ne
  by_contra hge
  push Not at hge
  rcases lt_or_ge N.h2 1 with hk1 | hk1
  · exact wallA64_core N hN hD ht hMH hA hOS hGN hCR hs hq hJ htcse hm1ne
      (hδ_of hs hq hJ htcse hm1ne) (hK2S hs hq hJ htcse hm1ne) (hE01 hs hq hJ htcse hm1ne)
      (Or.inl hk1) hge
  · exact wallA64_core N hN hD ht hMH hA hOS hGN hCR hs hq hJ htcse hm1ne
      (hδ_of hs hq hJ htcse hm1ne) (hK2S hs hq hJ htcse hm1ne) (hE01 hs hq hJ htcse hm1ne)
      (Or.inr ⟨hk1, hSZS hs hq hJ htcse hm1ne hk1, hFar hs hq hJ htcse hm1ne hk1,
        (hAK hs hq hJ htcse hm1ne hk1).2⟩) hge

end Minimality.H29.WallA64
