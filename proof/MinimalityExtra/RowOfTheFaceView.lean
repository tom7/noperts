module

public import MinimalityExtra.NineInequalities
public import MinimalityExtra.ComparisonsWithTheCap

@[expose] public section

/-!
# The row that `XL < Dm` and `XL < Xl` need beyond `Rows`

The notation is that of `Shape` and `Rows` in `MinimalityExtra.NineInequalities`. We write `u = b·v`, `s = e - 1 + al`, `τ = κ/u` and
`r = l - be·m - (1 - be)·w`. The inequality is the hypothesis `row13` of `xl_dm_rows` and `xl_xl_rows`.

It follows from three facts. The cap `4` is on the far side of the base from `r`; the product `⟪m, r⟫` is not positive, so the coefficient of `m`
in the direction of the cap `4` can be lowered to `z/τ`; and `row12_of`, the product of the first view with `w`.

* `row13_rows`: the inequality in the products, for any `⟪m, w⟫`.
* `row13_of`: from the solid, in products divided by `⟪m, w⟫`.
* `rows_all_of`: `Shape`, `Rows` with `⟪m, w⟫ = 1`, the inequality of `row12_of` and `row13`, all from the solid.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews Minimality.OneCloseOuterFace

namespace Minimality.NineInequalities

variable {al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw : ℝ}

/-- `Rows` is homogeneous in the products. -/
theorem Rows.div (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw) {c : ℝ} (c0 : 0 < c) :
    Rows al be e b v κ z y n h (ll / c) (lm / c) (lw / c) (mm / c) (mw / c) (ww / c) (Ll / c) (Lm / c) (Lw / c) (Ml / c) (Mm / c) (Mw / c) := by
  have i := (inv_pos.2 c0).le
  have pos : ∀ {a : ℝ}, 0 ≤ a → 0 ≤ a / c := fun a0 => div_nonneg a0 c0.le
  have le : ∀ {p q : ℝ}, p ≤ q → p / c ≤ q / c := fun k => div_le_div_of_nonneg_right k c0.le
  have lt : ∀ {p q : ℝ}, p < q → p / c < q / c := fun k => div_lt_div_of_pos_right k c0
  refine ⟨R.en, R.eh, by rw [R.ey]; ring, by rw [R.eLl]; ring, by rw [R.eLm]; ring, by rw [R.eLw]; ring, by rw [R.eMl]; ring,
    by rw [R.eMm]; ring, by rw [R.eMw]; ring, div_pos R.mw0 c0, div_pos R.mm0 c0, lt R.mwlw, lt R.lwlm, lt R.lwww,
    (pos R.third).trans_eq (by ring), le R.foot, ?_, (pos R.angle).trans_eq (by ring), (le R.low).trans_eq (by ring), le R.side,
    (pos R.second).trans_eq (by ring), (pos R.first1).trans_eq (by ring), (le R.first2).trans_eq (by ring), ?_, R.level⟩
  · exact (mul_div_assoc _ _ _).symm.trans_le (le R.edge)
  · exact (mul_div_assoc _ _ _).symm.trans_le ((le R.caps).trans_eq (by ring))

/-- **Row 13 in the products.** `h12` is the inequality of `row12_of`, and `hcap` says that `⟪r, l + (z/τ)·m - z·w⟫ ≥ 0`. -/
theorem row13_rows (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm mw ww Ll Lm Lw Ml Mm Mw)
    (h12 : lw ≤ b * v * mw + z * ww)
    (hcap : 0 ≤ (ll - be * lm - (1 - be) * lw) + z * (b * v) / κ * (lm - be * mm - (1 - be) * mw) - z * (lw - be * mw - (1 - be) * ww)) :
    (Mw - Ml) + be * Mm ≤ (b * v + (e - 1 + al))
      * (κ / (b * v) * (ww - lw) - (Lm - (al + κ) * mw) + κ / (b * v) * (1 - b * v) * mw - (1 + κ / (b * v)) * (1 - be) * mw) := by
  have u0 := S.u0
  have κ0 := S.κ0
  have be0 : 0 < be := u0.trans S.ube
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have lw0 : 0 < lw := R.mw0.trans R.mwlw
  have Mm0 : 0 ≤ Mm := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.2 S.b1) (mul_pos n0 lw0).le).trans (R.cap_ge S)) S.b0
  set σ := z * (b * v) / κ with hσ
  have σ0 : 0 ≤ σ := div_nonneg (mul_nonneg S.z0.le u0.le) κ0.le
  have σs : σ ≤ e - 1 + al := by
    rw [hσ, div_le_iff₀ κ0]; linarith [S.zs]
  have eσ : σ * (κ / (b * v)) = z := by
    have := S.b0.ne'
    have := S.v0.ne'
    have := κ0.ne'
    rw [hσ]; field_simp
  set B := κ / (b * v) * (ww - lw) - (Lm - (al + κ) * mw) + κ / (b * v) * (1 - b * v) * mw - (1 + κ / (b * v)) * (1 - be) * mw with hB
  have id : (b * v + σ) * B - be * Mm - (Mw - Ml)
      = ((ll - be * lm - (1 - be) * lw) + σ * (lm - be * mm - (1 - be) * mw) - z * (lw - be * mw - (1 - be) * ww))
        + be * (b * v * mw + z * ww - lw) := by
    have eκ : b * v * (κ / (b * v)) = κ := mul_div_cancel₀ _ u0.ne'
    have eLm : Lm = -lm + be * mm + al * mw := R.eLm
    rw [hB]
    generalize hτ : κ / (b * v) = τ at eσ eκ ⊢
    rw [R.eMm, R.eMw, R.eMl, eLm, R.ey, ← eκ, ← eσ]
    ring
  have k : 0 ≤ (b * v + σ) * B - be * Mm - (Mw - Ml) := by
    rw [id]; exact add_nonneg hcap (mul_nonneg be0.le (sub_nonneg.2 h12))
  have v0 : 0 ≤ Mw - Ml := sub_nonneg.2 R.side
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_right (by linarith [mul_nonneg be0.le Mm0]) (show 0 < b * v + σ by linarith)
  have := mul_le_mul_of_nonneg_right (show b * v + σ ≤ b * v + (e - 1 + al) by linarith) B0
  linarith

/-- **Row 13 from the solid**, in the products divided by `⟪m, w⟫`. This is the hypothesis `row13` of `xl_dm_rows` and `xl_xl_rows`
for the numbers of `rows_all_of`. -/
theorem row13_of {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e' f g : ℝ³} (hS : Solid x) (F : Frame x d b e' f g) (hN : ¬ IsLocallyRupert (univ.image x))
    (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    let N := ⟪x 2 - x 0, x 3 - x 0⟫
    let al := b 1 3 / d 1
    let be := b 1 2 / d 1
    let e := 1 / d 1
    let v := 1 / b 2 1
    let κ := b 2 3 / b 2 1
    let Lm := D d b 1 2 3 / d 1 * ⟪x 2 - x 0, x 5 - x 0⟫
    let Ml := D d b 2 1 3 / b 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫
    let Mm := D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫
    let Mw := D d b 2 1 3 / b 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫
    (Mw / N - Ml / N) + be * (Mm / N) ≤ (d 2 * v + (e - 1 + al))
      * (κ / (d 2 * v) * (⟪x 3 - x 0, x 3 - x 0⟫ / N - ⟪x 1 - x 0, x 3 - x 0⟫ / N) - (Lm / N - (al + κ))
        + κ / (d 2 * v) * (1 - d 2 * v) - (1 + κ / (d 2 * v)) * (1 - be)) := by
  intro N al be e v κ Lm Ml Mm Mw
  have R := ranked hS F hN h12 h23 h3 ne
  have P := prods hS F hN R
  have S := shape_of hS F hN h12 h23 h3 ne
  obtain ⟨y, W⟩ := rows_of hS F hN h12 h23 h3 ne
  have row12 := row12_of hS F hN h12 h23 h3 ne
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  have b23 := F.T.cj.b1
  have b31 := F.T.ck.b0
  -- the cap `4`
  have cap := P.cap
  rw [inner_dir] at cap
  have c4 := F.T.ck.inner
  set W4 := x 4 - x 0 with hW4
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set r := l - be • m - (1 - be) • w with hr
  have er : ∀ q : ℝ³, ⟪q, r⟫ = ⟪q, l⟫ - be * ⟪q, m⟫ - (1 - be) * ⟪q, w⟫ := fun q => by
    simp only [hr, inner_sub_right, real_inner_smul_right]
  have cap0 : 0 ≤ ⟪r, W4⟫ := by
    rw [real_inner_comm, er]; simp only [be]; linarith
  set si := b 3 2 / b 3 1 with hsi
  set ze := d 3 / b 3 1 with hze
  have k1 : 0 ≤ ⟪r, l⟫ + si * ⟪r, m⟫ - ze * ⟪r, w⟫ := by
    have e1 : D d b 3 1 2 / b 3 1 * ⟪r, W4⟫ = ⟪r, l⟫ + si * ⟪r, m⟫ - ze * ⟪r, w⟫ := by
      have := b31.ne'
      simp only [hsi, hze]
      field_simp
      linear_combination c4 r
    exact e1 ▸ mul_nonneg (div_pos F.T.ck.D0 b31).le cap0
  have rm : ⟪r, m⟫ ≤ 0 := by
    have foot := W.foot_ge S
    have eLm := W.eLm
    have rmm : ⟪r, m⟫ = ⟪l, m⟫ - be * ⟪m, m⟫ - (1 - be) * N := by
      rw [real_inner_comm, er, real_inner_comm l m]
    rw [rmm]
    have := mul_nonneg (show 0 ≤ b 2 3 / b 2 1 + (1 - be) by
      have := div_pos b23 b21
      have : be ≤ 1 := S.be1
      linarith) (show 0 ≤ N from P.N0.le)
    simp only [be] at this ⊢
    linear_combination foot + eLm + this
  have σsi : ze * (d 2 * v) / κ ≤ si := by
    have e1 : ze * (d 2 * v) / κ = d 3 * d 2 / (b 3 1 * b 2 3) := by
      have := b21.ne'
      have := b23.ne'
      have := b31.ne'
      simp only [hze, v, κ]; field_simp
    rw [e1, hsi, div_le_div_iff₀ (mul_pos b31 b23) b31]
    have := mul_le_mul_of_nonneg_right (F.T.jk).le b31.le
    linarith
  have k2 : 0 ≤ ⟪r, l⟫ + ze * (d 2 * v) / κ * ⟪r, m⟫ - ze * ⟪r, w⟫ := by
    linarith [mul_le_mul_of_nonpos_right σsi rm]
  have rl : ⟪r, l⟫ = ⟪l, l⟫ - be * ⟪l, m⟫ - (1 - be) * ⟪l, w⟫ := by rw [real_inner_comm, er]
  have rm' : ⟪r, m⟫ = ⟪l, m⟫ - be * ⟪m, m⟫ - (1 - be) * N := by rw [real_inner_comm, er, real_inner_comm l m]
  have rw' : ⟪r, w⟫ = ⟪l, w⟫ - be * N - (1 - be) * ⟪w, w⟫ := by
    rw [real_inner_comm, er, real_inner_comm l w, real_inner_comm m w]
  rw [rl, rm', rw'] at k2
  have key := row13_rows S W row12 k2
  have N0 : 0 < N := P.N0
  have := div_le_div_of_nonneg_right key N0.le
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · simp only [Mw, Ml, Mm, be]; ring
  · have := N0.ne'
    simp only [Lm, al, κ, v, e, be]
    field_simp
    ring

/-- **All the inequalities from the solid**, with `⟪m, w⟫ = 1` after division: `Shape`, `Rows`, the inequality of `row12_of` and `row13`. -/
theorem rows_all_of {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e' f g : ℝ³} (hS : Solid x) (F : Frame x d b e' f g) (hN : ¬ IsLocallyRupert (univ.image x))
    (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    let N := ⟪x 2 - x 0, x 3 - x 0⟫
    let al := b 1 3 / d 1
    let be := b 1 2 / d 1
    let e := 1 / d 1
    let v := 1 / b 2 1
    let κ := b 2 3 / b 2 1
    let z := d 3 / b 3 1
    let n := D d b 2 1 3 / b 2 1
    let h := D d b 1 2 3 / d 1
    let ll := ⟪x 1 - x 0, x 1 - x 0⟫ / N
    let lm := ⟪x 1 - x 0, x 2 - x 0⟫ / N
    let lw := ⟪x 1 - x 0, x 3 - x 0⟫ / N
    let mm := ⟪x 2 - x 0, x 2 - x 0⟫ / N
    let ww := ⟪x 3 - x 0, x 3 - x 0⟫ / N
    let Ll := D d b 1 2 3 / d 1 * ⟪x 1 - x 0, x 5 - x 0⟫ / N
    let Lm := D d b 1 2 3 / d 1 * ⟪x 2 - x 0, x 5 - x 0⟫ / N
    let Lw := D d b 1 2 3 / d 1 * ⟪x 3 - x 0, x 5 - x 0⟫ / N
    let Ml := D d b 2 1 3 / b 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫ / N
    let Mm := D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫ / N
    let Mw := D d b 2 1 3 / b 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ / N
    ∃ y, Shape al be e (d 2) v κ z ∧ Rows al be e (d 2) v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw
      ∧ lw ≤ d 2 * v * 1 + z * ww
      ∧ (Mw - Ml) + be * Mm ≤ (d 2 * v + (e - 1 + al))
          * (κ / (d 2 * v) * (ww - lw) - (Lm - (al + κ)) + κ / (d 2 * v) * (1 - d 2 * v) - (1 + κ / (d 2 * v)) * (1 - be)) := by
  intro N al be e v κ z n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw
  have P := prods hS F hN (ranked hS F hN h12 h23 h3 ne)
  have N0 : 0 < N := P.N0
  obtain ⟨y, W⟩ := rows_of hS F hN h12 h23 h3 ne
  have W1 := W.div N0
  rw [show ⟪x 2 - x 0, x 3 - x 0⟫ / N = 1 from div_self N0.ne'] at W1
  refine ⟨y, shape_of hS F hN h12 h23 h3 ne, W1, ?_, row13_of hS F hN h12 h23 h3 ne⟩
  have k := div_le_div_of_nonneg_right (row12_of hS F hN h12 h23 h3 ne) N0.le
  refine k.trans_eq ?_
  have := N0.ne'
  simp only [v, z, ww]
  change _ = d 2 * (1 / b 2 1) * 1 + d 3 / b 3 1 * (⟪x 3 - x 0, x 3 - x 0⟫ / N)
  field_simp
  simp only [N]

/-- The hypotheses of `row13_rows` hold at `rows_example_large`. -/
example := row13_rows rows_example_large.1 rows_example_large.2 (by norm_num) (by norm_num)

end Minimality.NineInequalities
