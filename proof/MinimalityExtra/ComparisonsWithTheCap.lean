module

public import MinimalityExtra.NineInequalities
public import MinimalityExtra.NumbersForTheOtherComparisons

@[expose] public section

/-!
# The linear motion: five comparisons with the bounds `DL`, `Dm` and `Xl`

The notation is that of `Shape` and `Rows` in `MinimalityExtra.NineInequalities`, with `⟪w, m⟫ = 1`, and that of `ComparisonsWithTheCorner`. We write
`u = b·v`, `t = 1 - al`, `s = e - 1 + al`, `ρ = 1 - u`, `τ = κ/u`, `x = u/2`, `p = mm`. The motion has the constants `63/20` and `7/5`
(a range where the proof allows it). The slope of the side `25` is `D = t/(s + x)`, and `μ` is `cmμ`.

* `AM < DL` and `AM < Dm`: any constants `a1`, `a2` with `a1 - a2 = 7/4`.
* `XL < DL`: the constants `63/20`, `7/5`. `XL < Dm`: the same, with the further inequality of `row13`.
* `XL < Xl`: `a1 ≥ 63/20`, with `row13` and the inequality `NL` in the products.

`row12_of` proves the inequality that `AM < Dm` needs beyond `Rows`, from the solid.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews Minimality.OneCloseOuterFace

namespace Minimality.NineInequalities

open Cm (Numbers)

/-! ### The comparisons for `Shape` and `Rows` -/

variable {al be e b v κ z y n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw : ℝ}

/-- The product of the first view with `w`. This inequality is not in `Rows`. -/
theorem row12_of {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e' f g : ℝ³} (hS : Solid x) (F : Frame x d b e' f g) (hN : ¬ IsLocallyRupert (univ.image x))
    (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    ⟪x 1 - x 0, x 3 - x 0⟫ ≤ d 2 * (1 / b 2 1) * ⟪x 2 - x 0, x 3 - x 0⟫ + d 3 / b 3 1 * ⟪x 3 - x 0, x 3 - x 0⟫ := by
  have R := ranked hS F hN h12 h23 h3 ne
  have b21 := F.T.cj.b0
  have b31 := F.T.ck.b0
  have H := (first hS F hN R (y := d 2 / b 2 1) (z := d 3 / b 3 1) (mul_div_cancel₀ _ b21.ne') (mul_div_cancel₀ _ b31.ne')).2.1
  rw [inner_dir] at H
  rw [mul_one_div]
  simp only [real_inner_comm (x 3 - x 0) (x 1 - x 0), real_inner_comm (x 3 - x 0) (x 2 - x 0)] at H ⊢
  linarith

/-- The products of the caps in the numbers: `f(L)`, and the heights. -/
private theorem caps_eq (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) :
    (b * v / 2 * Lm + Lw - Ll) / h
        = ((1 + b * v * (κ / (b * v))) * (be + (e - 1 + al) + ((1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al))))
          - b * v / 2 * ((be - y) * mm) - (be - y) * ((1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n))
          + (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * ((1 - al) * (Mw / n) - y * (Mm / n) - (Mw - Ml) / n)) / (be + (e - 1 + al))
      ∧ Lw / h = (be + (e - 1 + al) + ((1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al)))) / (be + (e - 1 + al))
      ∧ Lm / h = (be - y) * mm / (be + (e - 1 + al))
      ∧ (b * v / 2 * Mm + Mw - Ml) / n = b * v / 2 * (Mm / n) + (Mw - Ml) / n
      ∧ b * v / 2 * mm + 1 - lm = 1 + b * v * (κ / (b * v)) - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n) - b * v / 2 * mm := by
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ S.u0.ne'
  have en' : 1 + κ - b * v * (1 - 1 / b) = n := by
    have := S.b0.ne'
    have := S.v0.ne'
    rw [R.en]; field_simp; ring
  have eLm : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  have eLw : be + (e - 1 + al) + ((1 - (1 - al)) * (ww - lw) - (1 - al) * (lw - 1) - (e - 1 + al + (1 - al))) = Lw := by
    rw [R.eLw]; ring
  have eN : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
  have eV : n * ((1 - al) * (Mw / n) - y * (Mm / n) - (Mw - Ml) / n) = Ml - al * Mw - y * Mm := by
    have := n0.ne'
    field_simp
    ring
  refine ⟨?_, by rw [eLw, R.eh], by rw [eLm, R.eh], by ring, ?_⟩
  · rw [eκ, en', eLw, eN, eV, ← R.eh, ← eLm]
    congr 1
    rw [R.eLl, R.eLm, R.eLw, R.eMl, R.eMm, R.eMw, R.ey]; ring
  · rw [eκ, en', eN, R.eMm, R.ey]; ring

/-- `s + t ≤ 1` and `(1 - 1/b)y ≤ t`. -/
private theorem level_num (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (S : Shape al be e b v κ z) :
    (1 - 1 / b) * y ≤ 1 - al := by
  have b0 := S.b0
  have e1 : (1 - 1 / b) * y = (b - 1) * y / b := by
    have := b0.ne'
    field_simp
  rw [e1, div_le_iff₀ b0]
  linarith [R.level]

/-- `AM < DL` and `AM < Dm`, for all constants with `a1 - a2 = 7/4`. -/
theorem am_comparisons (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw)
    {a1 a2 : ℝ} (ha : a1 - a2 = 7 / 4) :
    let θ := cmθ a1 al e b v
    let c₂ := cmc a2 b v
    let D := (1 - al) / (e - 1 + al + b * v / 2)
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    (Mm / n + c₂ * fM) - D * (θ * fM - Mw / n) < (Lm / h + c₂ * fL) - D * (θ * fL - Lw / h)
      ∧ (e ≤ 1 → lw ≤ b * v * 1 + z * ww →
        (Mm / n + c₂ * fM) - D * (θ * fM - Mw / n) < (mm + c₂ * fm) - D * (θ * fm - 1)) := by
  intro θ c₂ D fm fM fL
  have H := numbers_of_rows S R
  obtain ⟨cL, cW, cm, cM, cfm⟩ := caps_eq R S
  have u0 := S.u0
  have t0 : 0 < 1 - al := by linarith [S.al1]
  have s0 := S.s0
  have x0 : 0 < b * v / 2 := div_pos u0 two_pos
  have sx : 0 < e - 1 + al + b * v / 2 := by linarith
  have cD : c₂ - D * θ = (1 - 7 * (1 - b * v) / 4) / (b * v / 2) := by
    have e1 : a1 = a2 + 7 / 4 := by linarith
    have := S.b0.ne'
    have := S.v0.ne'
    have := t0.ne'
    have c : (e - 1 + al) * 2 + b * v ≠ 0 := by linarith
    have c' : e - 1 + al + b * v / 2 ≠ 0 := sx.ne'
    simp only [c₂, D, θ, cmθ, cmc, e1]
    field_simp
    ring
  have key : ∀ q f w : ℝ, (q + c₂ * f) - D * (θ * f - w) - ((Mm / n + c₂ * fM) - D * (θ * fM - Mw / n))
      = (q - Mm / n) + (1 - 7 * (1 - b * v) / 4) / (b * v / 2) * (f - fM) + D * (w - Mw / n) := by
    intro q f w
    rw [← cD]; ring
  have pos : ∀ E : ℝ, 0 < E → ∀ X : ℝ, E = b * v / 2 * X → 0 < X := fun E hE X e =>
    pos_of_mul_pos_right (e ▸ hE) x0.le
  refine ⟨?_, fun e1 row12 => ?_⟩
  · have k := Dm.am_dl H
    rw [← cL, ← cm, ← cW, ← cM] at k
    have k' := pos _ k ((Lm / h - Mm / n) + (1 - 7 * (1 - b * v) / 4) / (b * v / 2) * (fL - fM) + D * (Lw / h - Mw / n)) (by
      have := S.b0.ne'
      have := S.v0.ne'
      have c' : e - 1 + al + b * v / 2 ≠ 0 := sx.ne'
      have c : (e - 1 + al) * 2 + b * v ≠ 0 := by linarith
      simp only [D, fM, fL]
      field_simp
      ring)
    linarith [key (Lm / h) fL (Lw / h)]
  · have u0' := u0.ne'
    have r12 : (lw - 1) * (1 - (e - 1 + al) * (κ / (b * v)))
        ≤ (e - 1 + al) * (κ / (b * v) * (ww - lw)) + (e - 1 + al) * (κ / (b * v)) - (1 - b * v) := by
      have h1 : z ≤ κ / (b * v) * (e - 1 + al) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ u0]; exact S.zs
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ww by linarith [R.mw0, R.mwlw, R.lwww])
      linear_combination row12 + h2
    have k := Dm.am_dm H (by linarith) r12
    have k' := pos _ k ((mm - Mm / n) + (1 - 7 * (1 - b * v) / 4) / (b * v / 2) * (fm - fM) + D * (1 - Mw / n)) (by
      have eg : fm = 1 + b * v * (κ / (b * v)) - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n) - b * v / 2 * mm := cfm
      have em : fM = b * v / 2 * (Mm / n) + (Mw - Ml) / n := cM
      have em' : mm = (1 + b * v * (κ / (b * v)) - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n) - fm) / (b * v / 2) := by
        rw [eg]
        have := S.b0.ne'
        have := S.v0.ne'
        field_simp
        ring
      have c' : e - 1 + al + b * v / 2 ≠ 0 := sx.ne'
      have c : (e - 1 + al) * 2 + b * v ≠ 0 := by linarith
      rw [em]
      simp only [D]
      have i : 7 * (1 - b * v) / 4 * (b * v / 2) * mm + (1 - 7 * (1 - b * v) / 4) * (1 + b * v * (κ / (b * v)) - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n))
          = b * v / 2 * mm + (1 - 7 * (1 - b * v) / 4) * fm := by rw [eg]; ring
      rw [i]
      have := S.b0.ne'
      have := S.v0.ne'
      field_simp
      ring)
    linarith [key mm fm 1]

/-- `XL < DL`. -/
theorem xl_dl_rows (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (e1 : e ≤ 1) :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    (Mm / n + c₂ * fM) + μ * (θ * fM - Mw / n) < (Lm / h + c₂ * fL) + μ * (θ * fL - Lw / h) := by
  intro θ c₂ μ fM fL
  have H := numbers_of_rows S R
  obtain ⟨cL, cW, cm, cM, -⟩ := caps_eq R S
  have u0 := S.u0
  have x0 : 0 < b * v / 2 := div_pos u0 two_pos
  have t0 : 0 < 1 - al := by linarith [S.al1]
  have k := Dm.xl_dl H (by linarith) (level_num R S)
  rw [← cL, ← cm, ← cW, ← cM] at k
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have eμ : 2 * (1 - 1 / b) / (1 + (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b))) = μ := by
    have en' : 1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b) = n := by
      have := S.b0.ne'
      have := S.v0.ne'
      rw [R.en]; field_simp; ring
    rw [en']; rfl
  rw [eμ] at k
  have k' : 0 < (Lm / h - Mm / n) + (c₂ + μ * θ) * (fL - fM) - μ * (Lw / h - Mw / n) := by
    refine pos_of_mul_pos_right (a := b * v / 2) (k.trans_eq ?_) x0.le
    have ec : b * v / 2 * (c₂ + μ * θ) = 1 + 7 * (1 - b * v) / 5 + μ * (63 * (1 - b * v) * (e - 1 + al + b * v / 2) / (20 * (1 - al))) := by
      have := S.b0.ne'
      have := S.v0.ne'
      have := t0.ne'
      simp only [c₂, θ, cmθ, cmc]
      field_simp
    rw [← ec]
    simp only [fM, fL]
    ring
  linear_combination k'

/-- `XL < Dm`, with a further inequality `row13` in the products as a hypothesis. -/
theorem xl_dm_rows (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (e1 : e ≤ 1)
    (row13 : (Mw - Ml) + be * Mm ≤ (b * v + (e - 1 + al))
      * (κ / (b * v) * (ww - lw) - (Lm - (al + κ)) + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be))) :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let D := (1 - al) / (e - 1 + al + b * v / 2)
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    (Mm / n + c₂ * fM) + μ * (θ * fM - Mw / n) < (mm + c₂ * fm) - D * (θ * fm - 1) + (D + μ) * (θ * fL - Lw / h) := by
  intro θ c₂ μ D fm fM fL
  have H := numbers_of_rows S R
  obtain ⟨cL, cW, cm, cM, cfm⟩ := caps_eq R S
  have u0 := S.u0
  have u0' := u0.ne'
  have x0 : 0 < b * v / 2 := div_pos u0 two_pos
  have t0 : 0 < 1 - al := by linarith [S.al1]
  have sx : 0 < e - 1 + al + b * v / 2 := by linarith [S.s0]
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ u0'
  have en' : 1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b) = n := by
    have := S.b0.ne'
    have := S.v0.ne'
    rw [R.en]; field_simp; ring
  have eLm : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  have r13 : (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * ((Mw - Ml) / n)
      + be * ((1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n))
      ≤ (b * v + (e - 1 + al)) * (κ / (b * v) * (ww - lw) - ((be - y) * mm - (1 + b * v * (κ / (b * v)) - (1 - al)))
        + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be)) := by
    rw [en', mul_div_cancel₀ _ n0.ne', mul_div_cancel₀ _ n0.ne', eκ, ← eLm, show 1 + κ - (1 - al) = al + κ by ring]
    exact row13
  have k := Dm.xl_dm H (by linarith) (level_num R S) r13
  rw [← cL, ← cW, ← cM, en'] at k
  have eμ : 2 * (1 - 1 / b) / (1 + n) = μ := rfl
  rw [eμ] at k
  have eDθ : D * θ = 63 / 20 * (1 - b * v) / (b * v / 2) := by
    have h1 : ∀ τ' σ x r a : ℝ, τ' ≠ 0 → σ ≠ 0 → x ≠ 0 → τ' / σ * (a * r * σ / (τ' * x)) = a * r / x := fun τ' σ x r a _ _ _ => by
      field_simp
    exact h1 (1 - al) (e - 1 + al + b * v / 2) (b * v / 2) (1 - b * v) (63 / 20) t0.ne' sx.ne' x0.ne'
  have cD : c₂ - D * θ = (1 - 7 * (1 - b * v) / 4) / (b * v / 2) := by
    rw [eDθ]
    simp only [c₂, cmc]
    ring
  have k' : 0 < (mm - Mm / n) + (1 - 7 * (1 - b * v) / 4) / (b * v / 2) * (fm - fM) + D * (1 - Mw / n)
      + (D + μ) * (θ * (fL - fM) - (Lw / h - Mw / n)) := by
    refine pos_of_mul_pos_right (a := b * v / 2) (k.trans_eq ?_) x0.le
    have efm : fm = 1 + κ - n * (Mm / n) - b * v / 2 * mm := by
      have h := cfm
      rw [en', eκ] at h
      exact h
    have i : 7 * (1 - b * v) / 4 * (b * v / 2) * mm + (1 - 7 * (1 - b * v) / 4) * (1 + b * v * (κ / (b * v)) - n * (Mm / n))
        = b * v / 2 * mm + (1 - 7 * (1 - b * v) / 4) * fm := by rw [efm, eκ]; ring
    have ex : b * v / 2 / (e - 1 + al + b * v / 2) * (1 - al) = b * v / 2 * D := by simp only [D]; ring
    have exθ : b * v / 2 * θ = 63 * (1 - b * v) * (e - 1 + al + b * v / 2) / (20 * (1 - al)) := by
      have h1 : ∀ τ' σ x r : ℝ, τ' ≠ 0 → x ≠ 0 → x * (63 / 20 * r * σ / (τ' * x)) = 63 * r * σ / (20 * τ') := fun τ' σ x r _ _ => by
        field_simp
      exact h1 (1 - al) (e - 1 + al + b * v / 2) (b * v / 2) (1 - b * v) t0.ne' x0.ne'
    have eL : 1 + 7 * (1 - b * v) / 5 + μ * (63 * (1 - b * v) * (e - 1 + al + b * v / 2) / (20 * (1 - al))) - (1 - 7 * (1 - b * v) / 4)
        = b * v / 2 * ((D + μ) * θ) := by
      have c1 : b * v / 2 * (D * θ) = 63 / 20 * (1 - b * v) := by rw [eDθ]; exact mul_div_cancel₀ _ x0.ne'
      rw [← exθ]
      linear_combination (-1 : ℝ) * c1
    have eT : (1 - al) * (b * v / 2 / (e - 1 + al + b * v / 2)) = b * v / 2 * D := by simp only [D]; ring
    rw [i, eL, eT, show (b * v / 2 * Mm + Mw - Ml) / n = fM from rfl]
    have c1 : b * v / 2 * ((1 - 7 * (1 - b * v) / 4) / (b * v / 2)) = 1 - 7 * (1 - b * v) / 4 := mul_div_cancel₀ _ x0.ne'
    linear_combination (fm - fM) * (-c1)
  have key : (mm + c₂ * fm) - D * (θ * fm - 1) - ((Mm / n + c₂ * fM) - D * (θ * fM - Mw / n))
      = (mm - Mm / n) + (1 - 7 * (1 - b * v) / 4) / (b * v / 2) * (fm - fM) + D * (1 - Mw / n) := by
    rw [← cD]; ring
  linarith only [k', key]

/-- `XL < Xl`, that is `X_l < X_L`, with the inequalities `row13` and `NL` in the products as hypotheses. -/
theorem xl_xl_rows (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (e1 : e ≤ 1)
    (row13 : (Mw - Ml) + be * Mm ≤ (b * v + (e - 1 + al))
      * (κ / (b * v) * (ww - lw) - (Lm - (al + κ)) + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be)))
    (NL : (ww - lw) * (κ + (1 - b * v) * mm - Mm) ≤ (lw - 1) * (lm - 1)) {a1 : ℝ} (ha1 : 63 / 20 ≤ a1) :
    let θ := cmθ a1 al e b v
    let fl := b * v / 2 * lm + lw - ll
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    θ * fl - lw < θ * fL - Lw / h := by
  intro θ fl fL
  have H := numbers_of_rows S R
  obtain ⟨cL, cW, -, -, -⟩ := caps_eq R S
  have u0 := S.u0
  have u0' := u0.ne'
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ u0'
  have en' : 1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b) = n := by
    have := S.b0.ne'
    have := S.v0.ne'
    rw [R.en]; field_simp; ring
  have eLm : Lm = (be - y) * mm := by rw [R.eLm, R.ey]; ring
  have eN : n * (Mm / n) = Mm := mul_div_cancel₀ _ n0.ne'
  have eV : n * ((Mw - Ml) / n) = Mw - Ml := mul_div_cancel₀ _ n0.ne'
  have r13 : (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * ((Mw - Ml) / n)
      + be * ((1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n))
      ≤ (b * v + (e - 1 + al)) * (κ / (b * v) * (ww - lw) - ((be - y) * mm - (1 + b * v * (κ / (b * v)) - (1 - al)))
        + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be)) := by
    rw [en', eV, eN, eκ, ← eLm, show 1 + κ - (1 - al) = al + κ by ring]
    exact row13
  have r10 : (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * ((Mw - Ml) / n)
      ≤ (b * v + (e - 1 + al)) * (κ / (b * v) * (ww - lw)) := by
    rw [en', eV]
    have h1 : z ≤ κ / (b * v) * (e - 1 + al) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ u0]; exact S.zs
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ww - lw by linarith [R.lwww])
    have eMl : ll - b * v * lm = Ml - κ * lw := by rw [R.eMl]; ring
    have eMw : Mw = lw - b * v + κ * ww := by rw [R.eMw]; ring
    have e : (b * v + (e - 1 + al)) * (κ / (b * v) * (ww - lw)) = κ * (ww - lw) + κ / (b * v) * (e - 1 + al) * (ww - lw) := by
      have := S.b0.ne'
      have := S.v0.ne'
      field_simp
    have f1 := R.first1
    rw [e]; linear_combination f1 + h2 + eMl + eMw
  have rNL : (ww - lw) * (b * v * (κ / (b * v)) + (1 - b * v) * mm - (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * (Mm / n))
      ≤ (lw - 1) * (y * mm - (1 - al)) := by
    have eA : y * mm - (1 - al) = lm - 1 := by rw [R.ey]; ring
    rw [en', eN, eκ, eA]
    exact NL
  have k := Dm.xl_xl H (by linarith) r10 r13 rNL ha1
  rw [← cL, ← cW] at k
  have eθ : a1 * (1 - b * v) * (e - 1 + al + b * v / 2) / ((1 - al) * (b * v / 2)) = θ := rfl
  rw [eθ] at k
  have efl : b * v / 2 * (1 - (y * mm - (1 - al))) - b * v * (κ / (b * v) * (ww - lw))
      + (1 + b * v * (κ / (b * v)) - b * v * (1 - 1 / b)) * ((Mw - Ml) / n) = fl := by
    have e : b * v * (κ / (b * v) * (ww - lw)) = κ * (ww - lw) := by rw [← mul_assoc, eκ]
    rw [en', eV, e]
    have eMw : Mw = lw - b * v + κ * ww := by rw [R.eMw]; ring
    simp only [fl]
    rw [eMw, R.eMl, R.ey]; ring
  rw [efl] at k
  linear_combination k

/-! ### Examples for the hypotheses -/

/-- At `rows_example_large` (`e = 7/10`, `τ = 7/10`) all further hypotheses hold. -/
example := am_comparisons rows_example_large.1 rows_example_large.2 (a1 := 63 / 20) (a2 := 7 / 5) (by norm_num)

example := (am_comparisons rows_example_large.1 rows_example_large.2 (a1 := 63 / 20) (a2 := 7 / 5) (by norm_num)).2 (by norm_num) (by norm_num)

example := xl_dl_rows rows_example_large.1 rows_example_large.2 (by norm_num)

example := xl_dm_rows rows_example_large.1 rows_example_large.2 (by norm_num) (by norm_num)

example := xl_xl_rows rows_example_large.1 rows_example_large.2 (by norm_num) (by norm_num) (by norm_num) (a1 := 63 / 20) le_rfl

end Minimality.NineInequalities
