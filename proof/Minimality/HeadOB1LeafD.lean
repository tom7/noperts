module

public import Minimality.HeadOB1LeafC

@[expose] public section

set_option autoImplicit false

namespace Minimality.HeadOB1LeafD

open scoped Matrix
open Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadRowsC0234
  Minimality.HeadOB1Leaf Minimality.HeadOB1LeafC

private lemma quad_peak_pos (A4 W p b ap qb : ℝ)
    (hA4 : 0 < A4) (hW : 0 < W) (hp : 0 < p) (hb : 0 < b)
    (hAW : b * p < A4 * W) (hap : 0 < ap) (hqb : 0 ≤ qb) (hgap : qb < ap)
    (hD : 0 < A4 * W * ap - b * p * qb) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ A4 * ap - u * p ∧ 0 ≤ u * W - b * qb ∧
      (0 < A4 * ap - u * p ∨ 0 < u * W - b * qb) ∧
      (A4 * W * ap - b * p * qb > 0 →
       (u * (W - p) + A4 * qb - b * ap) ^ 2 ≤ 4 * (A4 * ap - u * p) * (u * W - b * qb)) := by
  let u : ℝ := (2 * A4 * W * ap - A4 * W * qb + A4 * p * qb + W * ap * b - ap * b * p + 2 * b * p * qb) /
    (W + p) ^ 2
  let c0 : ℝ := A4 * ap - u * p
  let c1 : ℝ := u * W - b * qb
  let h : ℝ := u * (W - p) + A4 * qb - b * ap
  have hWp : 0 < W + p := by linarith
  have hq_quad : 4 * c0 * c1 - h ^ 2 =
      4 * (A4 + b) * (ap - qb) * (A4 * W - b * p) * (W * ap + p * qb) / (W + p) ^ 2 := by
    dsimp [c0, c1, h, u]
    field_simp
    ring
  have hq_pos : 0 < 4 * c0 * c1 - h ^ 2 := by
    rw [hq_quad]
    have hwap : 0 < W * ap + p * qb := by nlinarith
    exact div_pos (mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.2 hgap)) (sub_pos.2 hAW)) hwap)
      (sq_pos_of_pos hWp)
  have hc01 : 0 < c0 * c1 := by nlinarith [sq_nonneg h]
  have hlin : W * c0 + p * c1 = A4 * W * ap - b * p * qb := by dsimp [c0, c1]; ring
  have hc0_pos : 0 < c0 := by
    by_contra hn; push Not at hn
    have hc1_nonpos : c1 ≤ 0 := by nlinarith
    nlinarith
  have hc1_pos : 0 < c1 := by
    by_contra hn; push Not at hn
    nlinarith
  have hu_pos : 0 ≤ u := by
    have : 0 ≤ b * qb := mul_nonneg hb.le hqb
    have h1 : 0 < u * W := by dsimp [c1] at hc1_pos; linarith
    nlinarith
  exact ⟨u, hu_pos, hc0_pos.le, hc1_pos.le, Or.inl hc0_pos, fun _ => by linarith⟩

section wrap
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

/-- Removing `hcase` from `head_ob1_rupert` under `hqb : Y 4 1 ≤ Y 3 1` (`q ≥ b`).
When `a - p ≤ q - b`, we have `0 < h1` and `a > p`, so `head_ob1_rupert` (1A) applies.
When `q - b < a - p`, the quadratic `4 c0(u) c1(u) - h(u)^2` has positive discriminant
`16 (A4 + b) (A4 W - b p) ((a - p) - (q - b)) (W (a - p) + p (q - b)) > 0`, so its
vertex `u_peak` satisfies `head_ob1_rupert_C` (1C). -/
theorem head_ob1_rupert_D (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1) (hc : 1 < Y 4 2)
    (h42 : Y 4 2 * dg Y < Y 3 2 * (-dB2 Y))
    (h52 : Y 5 2 * dg Y < Y 3 2 * ((-dB2 Y) - (-dB5 Y)))
    (h41 : 0 < Y 4 2 * dE0 Y + Y 4 1 * (Y 3 2 - Y 4 2))
    (hrc : Y 4 2 ≤ Y 3 2)
    (hD : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0)
      - Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1))
    (hqb : Y 4 1 ≤ Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  have hp := H.p30
  have hb := H.p41
  have hap : Y 3 0 < Y 4 0 := by
    have h1 : 0 ≤ Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1) := by
      exact mul_nonneg (mul_nonneg hb.le hp.le) (sub_nonneg.2 hqb)
    have h2 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) := by linarith
    have h3 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) := mul_pos hA4 hW
    nlinarith
  by_cases hgap : Y 4 0 - Y 3 0 ≤ Y 3 1 - Y 4 1
  · have hh1 : 0 ≤ (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * ((Y 3 1 + Y 3 2 - 1) - Y 3 0)
        + Y 3 0 * ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0)) := by
      have hid : (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * ((Y 3 1 + Y 3 2 - 1) - Y 3 0)
          + Y 3 0 * ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0)) =
          ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0) * (Y 4 0 - Y 3 0) +
          (Y 4 0 + Y 4 2 - 1) * Y 3 0 * ((Y 3 1 - Y 4 1) - (Y 4 0 - Y 3 0)) := by ring
      rw [hid]
      nlinarith [mul_pos (sub_pos.2 hAW) (sub_pos.2 hap),
                 mul_nonneg (mul_pos hA4 hp).le (sub_nonneg.2 hgap)]
    exact head_ob1_rupert H hW hr hAW hLam h31 h35 h45 hA4 hc h42 h52 h41 hrc hD
      (Or.inl ⟨hh1, hap⟩) E hE o01 o02 o12
  · push Not at hgap
    obtain ⟨u, hu0, hc0, hc1, hpos, hquad⟩ :=
      quad_peak_pos (Y 4 0 + Y 4 2 - 1) (Y 3 1 + Y 3 2 - 1) (Y 3 0) (Y 4 1)
        (Y 4 0 - Y 3 0) (Y 3 1 - Y 4 1) hA4 hW hp hb hAW (sub_pos.2 hap) (sub_nonneg.2 hqb)
        hgap hD
    exact head_ob1_rupert_C H hW hr hAW hLam h31 h35 h45 hA4 hc h42 h52 h41 hrc
      ⟨u, hu0, hc0, hc1, hpos, Or.inr (hquad hD)⟩
      E hE o01 o02 o12

end wrap

/-! ## Explicit counterexample showing `(h1 ≥ 0 ∧ a > p) ∨ (h2 ≥ 0 ∧ q ≥ b)` is false -/

/-- Exact rational head point with `s = 106/125, t = 143/500`, `Y 4 = (71/200, 271/1000, 1019/1000)`,
`Y 5 = (291/500, 89/500, 82/125)`, where all `Facts`, `c ≤ r`, `q ≥ b`, `hD > 0`, `C0234a`, `C0234b`
hypotheses hold strictly, yet `h1 < 0` and `h2 < 0`. -/
noncomputable def Y_neg12 : Fin 7 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![83373 / 250000, 70179 / 250000, 65733 / 62500]
  | 4 => ![71 / 200, 271 / 1000, 1019 / 1000]
  | 5 => ![291 / 500, 89 / 500, 82 / 125]
  | 6 => ![0, 0, 1]

lemma facts_neg12 : Facts Y_neg12 (106 / 125) (143 / 500) where
  hY0 := rfl
  hY1 := rfl
  hY2 := rfl
  hY6 := rfl
  hx3 := by ext i; fin_cases i <;> simp [Y_neg12] <;> norm_num
  hs := by norm_num
  ht := by norm_num
  hst := by norm_num
  p30 := by simp [Y_neg12]
  p31 := by simp [Y_neg12]
  p32 := by simp [Y_neg12]
  p40 := by simp [Y_neg12]
  p41 := by simp [Y_neg12]
  p42 := by simp [Y_neg12]
  p50 := by simp [Y_neg12]
  p51 := by simp [Y_neg12]
  p52 := by simp [Y_neg12]
  a1 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  a2 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  a6 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  b1 := by simp [Y_neg12, Matrix.det_fin_three]
  b2 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  b3 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  b5 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  c1 := by simp [Y_neg12, Matrix.det_fin_three]
  c3 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  c4 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  c6 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  d0 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  d1 := by simp [Y_neg12, Matrix.det_fin_three]
  d4 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  d5 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  e0 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  e1 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  e2 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  e5 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  f0 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  f1 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  f4 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num
  f6 := by simp [Y_neg12, Matrix.det_fin_three]; norm_num

/-- At `Y_neg12`, all hypotheses of `head_ob1_rupert_D` hold, while both `h1 < 0` and `h2 < 0`. -/
theorem Y_neg12_both_neg :
    (0 < Y_neg12 3 1 + Y_neg12 3 2 - 1 ∧ 1 < Y_neg12 3 2 ∧
     Y_neg12 4 1 * Y_neg12 3 0 < (Y_neg12 4 0 + Y_neg12 4 2 - 1) * (Y_neg12 3 1 + Y_neg12 3 2 - 1) ∧
     0 < (1 - Y_neg12 3 2) * dA2 Y_neg12 + Y_neg12 3 2 * dA6 Y_neg12 ∧
     0 < (Y_neg12 4 2 - Y_neg12 3 2) * Y_neg12 3 0 + Y_neg12 3 2 * dH4 Y_neg12 ∧
     0 < (Y_neg12 4 2 - Y_neg12 3 2) * dH5 Y_neg12 + dH4 Y_neg12 * (Y_neg12 3 2 - Y_neg12 5 2) ∧
     Y_neg12 5 2 * (dH0 Y_neg12 - dH4 Y_neg12) < Y_neg12 4 2 * (dH0 Y_neg12 - dH5 Y_neg12)) ∧
    (0 < Y_neg12 4 0 + Y_neg12 4 2 - 1 ∧ 1 < Y_neg12 4 2 ∧
     Y_neg12 4 2 * dg Y_neg12 < Y_neg12 3 2 * (-dB2 Y_neg12) ∧
     Y_neg12 5 2 * dg Y_neg12 < Y_neg12 3 2 * ((-dB2 Y_neg12) - (-dB5 Y_neg12)) ∧
     0 < Y_neg12 4 2 * dE0 Y_neg12 + Y_neg12 4 1 * (Y_neg12 3 2 - Y_neg12 4 2)) ∧
    (Y_neg12 4 2 ≤ Y_neg12 3 2 ∧
     0 < (Y_neg12 4 0 + Y_neg12 4 2 - 1) * (Y_neg12 3 1 + Y_neg12 3 2 - 1) * (Y_neg12 4 0 - Y_neg12 3 0)
       - Y_neg12 4 1 * Y_neg12 3 0 * (Y_neg12 3 1 - Y_neg12 4 1) ∧
     Y_neg12 4 1 ≤ Y_neg12 3 1) ∧
    ((Y_neg12 4 0 + Y_neg12 4 2 - 1) * (Y_neg12 4 0 - Y_neg12 3 0) * ((Y_neg12 3 1 + Y_neg12 3 2 - 1) - Y_neg12 3 0)
        + Y_neg12 3 0 * ((Y_neg12 4 0 + Y_neg12 4 2 - 1) * (Y_neg12 3 1 - Y_neg12 4 1)
          - Y_neg12 4 1 * (Y_neg12 4 0 - Y_neg12 3 0)) < 0 ∧
     Y_neg12 4 1 * (Y_neg12 3 1 - Y_neg12 4 1) * ((Y_neg12 3 1 + Y_neg12 3 2 - 1) - Y_neg12 3 0)
        + (Y_neg12 3 1 + Y_neg12 3 2 - 1) * ((Y_neg12 4 0 + Y_neg12 4 2 - 1) * (Y_neg12 3 1 - Y_neg12 4 1)
          - Y_neg12 4 1 * (Y_neg12 4 0 - Y_neg12 3 0)) < 0) := by
  simp [Y_neg12, dA2, dA6, dH0, dH4, dH5, dg, dB2, dB5, dE0, Matrix.det_fin_three]
  norm_num

/-- `head_ob1_rupert_D` still closes `Y_neg12` (with `E = 1`). -/
example : IsRupert ((Finset.univ.image Y_neg12).image (emb (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3⟩, _⟩ := Y_neg12_both_neg
  exact head_ob1_rupert_D facts_neg12 a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 c1 c2 c3
    1 (by simp) (by simp) (by simp) (by simp)

end Minimality.HeadOB1LeafD
