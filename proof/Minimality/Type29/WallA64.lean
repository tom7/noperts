module

public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallA185
public import Minimality.Type29.WallNeedle
public import Minimality.Type29.WallAK

/-!
# Type 29: Finite cutoff `a < 64` (`WallA64N`, Astra `A193` §1–§2, `HT498a`)

On the main side, off the two ties, `64 ≤ a` implies Rupert via the explicit
needle gap `(23)` with NO fitted box constants and NO hypothesis on `R`.

Split into committed steps:
1. Scalar estimates `a64_basic`, `a64_scale`, `a64_ratio_lt`, `a64_ratio_ge`,
   `a64_excursion_lt`, `a64_excursion_ge`, and the tangent-line gap `a64_gap` `(23)`.
2. `WallA64LtN` / `wallA64Lt_of` (`k < 1` half — needs no `WallAKN`).
3. `WallA64N` / `wallA64_of` (full `a < 64`, adding `k ≥ 1` via `WallAK.WallAKN`).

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

namespace Minimality.H29.WallA64

/-! ## Step 1: Scalar estimates (`A193` §1a–§1e and §2a, §2c) -/

/-- **`a64_basic`** (`A193` §1a `(6)–(9)`): basic Gram estimates in the `(s - 1)`-rescaled frame. -/
theorem a64_basic {a b h c e k s t nu v w x_ N D L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hh : 0 < h) (hk : 0 < k)
    (hs1 : 1 < s) (ht1 : t < 1)
    (hba : b < a)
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
    let E := e / u; let δ := 1 - b - r * E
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

/-! ## Step 2 & 3: `a64_needle_close`, `WallA64LtN`, and `WallA64N` -/

end Minimality.H29.WallA64
