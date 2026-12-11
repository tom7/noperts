module

public import Minimality.HeadOB1LeafD
public import Minimality.K02General

@[expose] public section

set_option autoImplicit false

namespace Minimality.HeadOB1Leaf2

open scoped Matrix
open Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadRowsC0234
  Minimality.HeadOB1Leaf Minimality.HeadOB1LeafD Minimality.K02General

/-! ## General 2-row PD contradiction (Carbon A235 (1D)) -/

private lemma core_2row_PD (p W C00 C01 C11 g00 g11 g01 : ℝ)
    (hRa : 0 ≤ p * g00 + (W - p) * g01 - W * g11)
    (hC : 0 ≤ C00 * g00 + C01 * g01 + C11 * g11)
    (n01 : g01 ≤ 0) (hg0 : 0 < g00) (hg1 : 0 < g11) (hpd : g01 ^ 2 < g00 * g11)
    (hcomb : ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ -C00 - u * p ∧ 0 ≤ u * W - C11 ∧
      (0 < -C00 - u * p ∨ 0 < u * W - C11) ∧
      (0 ≤ u * (W - p) + C01 ∨
       (u * (W - p) + C01) ^ 2 ≤ 4 * (-C00 - u * p) * (u * W - C11))) : False := by
  obtain ⟨u, hu0, hc0, hc1, hpos, hquad⟩ := hcomb
  have hid : u * (p * g00 + (W - p) * g01 - W * g11) + (C00 * g00 + C01 * g01 + C11 * g11) =
      -((-C00 - u * p) * g00 + (u * W - C11) * g11 - (u * (W - p) + C01) * g01) := by ring
  have h1 : 0 ≤ u * (p * g00 + (W - p) * g01 - W * g11) + (C00 * g00 + C01 * g01 + C11 * g11) :=
    add_nonneg (mul_nonneg hu0 hRa) hC
  rcases hquad with hh | hh
  · have hsum : 0 < (-C00 - u * p) * g00 + (u * W - C11) * g11 := by
      rcases hpos with hp | hp <;>
        nlinarith [mul_pos hp hg0, mul_pos hp hg1, mul_nonneg hc0 hg0.le, mul_nonneg hc1 hg1.le]
    nlinarith [mul_nonneg hh (neg_nonneg.2 n01)]
  · have hposQ := posQ (-C00 - u * p) (u * W - C11) (u * (W - p) + C01) g00 g11 g01
      hc0 hc1 hh hpd hg0 hg1 hpos
    linarith

private lemma exists_u_of_2row (p W C00 C01 C11 : ℝ)
    (hp : 0 < p) (hW : 0 < W)
    (hC00 : C00 ≤ 0)
    (hDel1D : 0 < -(W * C00 + p * C11))
    (hWVP : 0 < -(C00 * W ^ 2 - C01 * W * p + C11 * p ^ 2))
    (hu_peak : 0 ≤ 2 * (-C00 * W + p * C11) - (W - p) * C01) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ -C00 - u * p ∧ 0 ≤ u * W - C11 ∧
      (0 < -C00 - u * p ∨ 0 < u * W - C11) ∧
      (0 ≤ u * (W - p) + C01 ∨
       (u * (W - p) + C01) ^ 2 ≤ 4 * (-C00 - u * p) * (u * W - C11)) := by
  by_cases hsum : 0 ≤ C00 + C01 + C11
  · refine ⟨-C00 / p, div_nonneg (neg_nonneg.2 hC00) hp.le, ?_, ?_, Or.inr ?_, Or.inl ?_⟩
    · have : -C00 - (-C00 / p) * p = 0 := by field_simp; ring
      linarith
    · have : (-C00 / p) * W - C11 = -(W * C00 + p * C11) / p := by field_simp; ring
      rw [this]; exact (div_pos hDel1D hp).le
    · have : (-C00 / p) * W - C11 = -(W * C00 + p * C11) / p := by field_simp; ring
      rw [this]; exact div_pos hDel1D hp
    · have : (-C00 / p) * (W - p) + C01 = (p * (C00 + C01 + C11) - (W * C00 + p * C11)) / p := by
        field_simp; ring
      rw [this]
      exact div_nonneg (by nlinarith [mul_nonneg hp.le hsum]) hp.le
  · push Not at hsum
    let u : ℝ := (2 * (-C00 * W + p * C11) - (W - p) * C01) / (W + p) ^ 2
    let c0 : ℝ := -C00 - u * p
    let c1 : ℝ := u * W - C11
    let h : ℝ := u * (W - p) + C01
    have hWp : 0 < W + p := by linarith
    have hq_quad : 4 * c0 * c1 - h ^ 2 =
        4 * (C00 + C01 + C11) * (C00 * W ^ 2 - C01 * W * p + C11 * p ^ 2) / (W + p) ^ 2 := by
      dsimp [c0, c1, h, u]
      field_simp
      ring
    have hq_pos : 0 < 4 * c0 * c1 - h ^ 2 := by
      rw [hq_quad]
      have hnum : 0 < 4 * (C00 + C01 + C11) * (C00 * W ^ 2 - C01 * W * p + C11 * p ^ 2) := by
        nlinarith [mul_pos (neg_pos.2 hsum) hWVP]
      exact div_pos hnum (sq_pos_of_pos hWp)
    have hc01 : 0 < c0 * c1 := by nlinarith [sq_nonneg h]
    have hlin : W * c0 + p * c1 = -(W * C00 + p * C11) := by dsimp [c0, c1]; ring
    have hc0_pos : 0 < c0 := by
      by_contra hn; push Not at hn
      have hc1_nonpos : c1 ≤ 0 := by nlinarith
      nlinarith
    have hc1_pos : 0 < c1 := by
      by_contra hn; push Not at hn
      nlinarith
    exact ⟨u, div_nonneg hu_peak (sq_nonneg (W + p)), hc0_pos.le, hc1_pos.le, Or.inl hc0_pos,
      Or.inr (by linarith)⟩

/-! ## Expansion of `K02General` row `R_B` and cancellation with `R_b` -/

noncomputable def RB_G00 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det * (Y 6 0 - Y 2 0) +
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 2]).det * (Y 3 0 - Y 2 0)

noncomputable def RB_G01 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  ((Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det * (Y 6 0 - Y 2 0) -
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 2]).det * (Y 3 0 - Y 2 0)) +
  (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det * (Y 6 1 - Y 2 1) +
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 2]).det * (Y 3 1 - Y 2 1))

noncomputable def RB_G11 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det * (Y 6 1 - Y 2 1) -
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 2]).det * (Y 3 1 - Y 2 1)

lemma rowB_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) :
    (G *ᵥ (Y 2 - Y 0)) ⬝ᵥ rhoG Y =
      RB_G00 Y * G 0 0 + RB_G01 Y * G 0 1 + RB_G11 Y * G 1 1 +
      (-Y 5 2 * dH0 Y) * G 0 2 + (Y 5 2 * dH0 Y) * G 1 2 := by
  simp only [rhoG, RB_G00, RB_G01, RB_G11, dH0, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, H.hY0, H.hY2, H.hY6, hs 1 0, hs 2 0, hs 2 1,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

noncomputable def C00_K02 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 5 2 * dH0 Y * (Y 4 0 + Y 4 2 - 1) * (Y 3 0 - Y 4 0) +
    (Y 4 0 + Y 4 2 - 1) * (Y 3 2 - Y 4 2) * RB_G00 Y

noncomputable def C01_K02 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 5 2 * dH0 Y * ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) + Y 4 1 * (Y 3 0 - Y 4 0)) +
    (Y 4 0 + Y 4 2 - 1) * (Y 3 2 - Y 4 2) * RB_G01 Y

noncomputable def C11_K02 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 5 2 * dH0 Y * (Y 4 1 * (Y 3 1 - Y 4 1)) +
    (Y 4 0 + Y 4 2 - 1) * (Y 3 2 - Y 4 2) * RB_G11 Y

section wrap
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

/-- Second OB1 head leaf using `K02General` instead of `G02 ≤ 0` (Carbon A235 (1D)). -/
theorem head_ob1_rupert_K02 (H : Facts Y s t)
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
    (hDel : 0 < DelG Y) (hWD : 0 < WDG Y)
    (hd4 : Minimality.TailFlipFacet.dD Y 4 ≤ Minimality.TailFlipFacet.dD Y 0)
    (hd5 : Minimality.TailFlipFacet.dD Y 5 < Minimality.TailFlipFacet.dD Y 0)
    (hcK : Minimality.SeamRowK02.cK Y 6 < Minimality.SeamRowK02.cK Y 3)
    (hrc : Y 4 2 ≤ Y 3 2)
    (hC00 : C00_K02 Y ≤ 0)
    (hDel1D : 0 < -((Y 3 1 + Y 3 2 - 1) * C00_K02 Y + Y 3 0 * C11_K02 Y))
    (hWVP : 0 < -(C00_K02 Y * (Y 3 1 + Y 3 2 - 1) ^ 2 -
      C01_K02 Y * (Y 3 1 + Y 3 2 - 1) * Y 3 0 + C11_K02 Y * Y 3 0 ^ 2))
    (hu_peak : 0 ≤ 2 * (-C00_K02 Y * (Y 3 1 + Y 3 2 - 1) + Y 3 0 * C11_K02 Y) -
      ((Y 3 1 + Y 3 2 - 1) - Y 3 0) * C01_K02 Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rb := c0234b_of_not_rupert H hA4 hc hAW h42 h52 h41 E hE hnot
  have rB := k02_gen_of_not_rupert H hDel hWD hW hd4 hd5 hcK E hE hnot
  have hs := gram_symm239 E
  rw [rowa_eq H _ hs] at ra
  rw [rowb_eq _ hs] at rb
  rw [rowB_eq H _ hs] at rB
  have hf := H.p52
  have hd0 : 0 < dH0 Y := H.d0
  have hrc' : 0 ≤ Y 3 2 - Y 4 2 := sub_nonneg.2 hrc
  have hA4b : 0 < Y 4 0 + Y 4 2 - 1 + Y 4 1 := by linarith [H.p41]
  have hcomb_eq :
      Y 5 2 * dH0 Y * ((Y 4 0 + Y 4 2 - 1) * (Y 3 0 - Y 4 0) * (Eᵀ * E) 0 0
        + ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) + Y 4 1 * (Y 3 0 - Y 4 0)) * (Eᵀ * E) 0 1
        + Y 4 1 * (Y 3 1 - Y 4 1) * (Eᵀ * E) 1 1 + (Y 4 0 + Y 4 2 - 1) * (Y 3 2 - Y 4 2) * (Eᵀ * E) 0 2
        + Y 4 1 * (Y 3 2 - Y 4 2) * (Eᵀ * E) 1 2) +
      (Y 4 0 + Y 4 2 - 1) * (Y 3 2 - Y 4 2) * (RB_G00 Y * (Eᵀ * E) 0 0 + RB_G01 Y * (Eᵀ * E) 0 1 +
        RB_G11 Y * (Eᵀ * E) 1 1 + (-Y 5 2 * dH0 Y) * (Eᵀ * E) 0 2 + (Y 5 2 * dH0 Y) * (Eᵀ * E) 1 2) +
      Y 5 2 * dH0 Y * (Y 3 2 - Y 4 2) * (Y 4 0 + Y 4 2 - 1 + Y 4 1) * (-(Eᵀ * E) 1 2) =
      C00_K02 Y * (Eᵀ * E) 0 0 + C01_K02 Y * (Eᵀ * E) 0 1 + C11_K02 Y * (Eᵀ * E) 1 1 := by
    dsimp [C00_K02, C01_K02, C11_K02]
    ring
  have hC_nonneg : 0 ≤ C00_K02 Y * (Eᵀ * E) 0 0 + C01_K02 Y * (Eᵀ * E) 0 1 + C11_K02 Y * (Eᵀ * E) 1 1 := by
    rw [← hcomb_eq]
    have t1 := mul_nonneg (mul_pos hf hd0).le rb
    have t2 := mul_nonneg (mul_nonneg hA4.le hrc') rB
    have t3 : 0 ≤ Y 5 2 * dH0 Y * (Y 3 2 - Y 4 2) * (Y 4 0 + Y 4 2 - 1 + Y 4 1) * (-(Eᵀ * E) 1 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hf hd0).le hrc') hA4b.le) (neg_nonneg.2 o12)
    linarith
  have hex := exists_u_of_2row (Y 3 0) (Y 3 1 + Y 3 2 - 1) (C00_K02 Y) (C01_K02 Y) (C11_K02 Y)
    H.p30 hW hC00 hDel1D hWVP hu_peak
  exact core_2row_PD (Y 3 0) (Y 3 1 + Y 3 2 - 1) (C00_K02 Y) (C01_K02 Y) (C11_K02 Y)
    ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 0 1) ra hC_nonneg o01
    (HeadOB1Leaf.gram_diag_pos E hE 0) (HeadOB1Leaf.gram_diag_pos E hE 1)
    (HeadOB1LeafC.gram_det01_pos E hE) hex

end wrap

/-! ## Exact rational satisfiability check (with `G02 > 0`) -/

/-- Exact rational head point with `s = 7/5, t = 2`, `Y 4 = (6/5, 1, 19/10)`,
`Y 5 = (9/10, 2/5, 1/5)`, `Y 3 = (27/25, 11/5, 153/50)`. -/
noncomputable def Y_k02 : Fin 7 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![27 / 25, 11 / 5, 153 / 50]
  | 4 => ![6 / 5, 1, 19 / 10]
  | 5 => ![9 / 10, 2 / 5, 1 / 5]
  | 6 => ![0, 0, 1]

lemma facts_k02 : Facts Y_k02 (7 / 5) 2 where
  hY0 := rfl
  hY1 := rfl
  hY2 := rfl
  hY6 := rfl
  hx3 := by ext i; fin_cases i <;> simp [Y_k02] <;> norm_num
  hs := by norm_num
  ht := by norm_num
  hst := by norm_num
  p30 := by simp [Y_k02]
  p31 := by simp [Y_k02]
  p32 := by simp [Y_k02]
  p40 := by simp [Y_k02]
  p41 := by simp [Y_k02]
  p42 := by simp [Y_k02]
  p50 := by simp [Y_k02]
  p51 := by simp [Y_k02]
  p52 := by simp [Y_k02]
  a1 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  a2 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  a6 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  b1 := by simp [Y_k02, Matrix.det_fin_three]
  b2 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  b3 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  b5 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  c1 := by simp [Y_k02, Matrix.det_fin_three]
  c3 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  c4 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  c6 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  d0 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  d1 := by simp [Y_k02, Matrix.det_fin_three]
  d4 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  d5 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  e0 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  e1 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  e2 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  e5 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  f0 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  f1 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  f4 := by simp [Y_k02, Matrix.det_fin_three]; norm_num
  f6 := by simp [Y_k02, Matrix.det_fin_three]; norm_num

/-- Exact satisfiability check for `head_ob1_rupert_K02` at `Y_k02` with `G02 = 1 > 0`. -/
example :
    let E : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, -(1 / 2); 0, 0, 1]
    0 < (Eᵀ * E) 0 2 ∧ IsRupert ((Finset.univ.image Y_k02).image (emb E)) := by
  intro E
  have hG02 : 0 < (Eᵀ * E) 0 2 := by
    simp [E, Matrix.mul_apply, Fin.sum_univ_three]
  have h1 :
      (0 < Y_k02 3 1 + Y_k02 3 2 - 1 ∧ 1 < Y_k02 3 2 ∧
       Y_k02 4 1 * Y_k02 3 0 < (Y_k02 4 0 + Y_k02 4 2 - 1) * (Y_k02 3 1 + Y_k02 3 2 - 1) ∧
       0 < (1 - Y_k02 3 2) * dA2 Y_k02 + Y_k02 3 2 * dA6 Y_k02 ∧
       0 < (Y_k02 4 2 - Y_k02 3 2) * Y_k02 3 0 + Y_k02 3 2 * dH4 Y_k02 ∧
       0 < (Y_k02 4 2 - Y_k02 3 2) * dH5 Y_k02 + dH4 Y_k02 * (Y_k02 3 2 - Y_k02 5 2) ∧
       Y_k02 5 2 * (dH0 Y_k02 - dH4 Y_k02) < Y_k02 4 2 * (dH0 Y_k02 - dH5 Y_k02)) ∧
      (0 < Y_k02 4 0 + Y_k02 4 2 - 1 ∧ 1 < Y_k02 4 2 ∧
       Y_k02 4 2 * dg Y_k02 < Y_k02 3 2 * (-dB2 Y_k02) ∧
       Y_k02 5 2 * dg Y_k02 < Y_k02 3 2 * ((-dB2 Y_k02) - (-dB5 Y_k02)) ∧
       0 < Y_k02 4 2 * dE0 Y_k02 + Y_k02 4 1 * (Y_k02 3 2 - Y_k02 4 2)) := by
    simp [Y_k02, dA2, dA6, dH0, dH4, dH5, dg, dB2, dB5, dE0, Matrix.det_fin_three]; norm_num
  have h2 :
      (0 < DelG Y_k02 ∧ 0 < WDG Y_k02 ∧
       Minimality.TailFlipFacet.dD Y_k02 4 ≤ Minimality.TailFlipFacet.dD Y_k02 0 ∧
       Minimality.TailFlipFacet.dD Y_k02 5 < Minimality.TailFlipFacet.dD Y_k02 0 ∧
       Minimality.SeamRowK02.cK Y_k02 6 < Minimality.SeamRowK02.cK Y_k02 3 ∧
       Y_k02 4 2 ≤ Y_k02 3 2) ∧
      (C00_K02 Y_k02 ≤ 0 ∧
       0 < -((Y_k02 3 1 + Y_k02 3 2 - 1) * C00_K02 Y_k02 + Y_k02 3 0 * C11_K02 Y_k02) ∧
       0 < -(C00_K02 Y_k02 * (Y_k02 3 1 + Y_k02 3 2 - 1) ^ 2 -
         C01_K02 Y_k02 * (Y_k02 3 1 + Y_k02 3 2 - 1) * Y_k02 3 0 +
         C11_K02 Y_k02 * Y_k02 3 0 ^ 2) ∧
       0 ≤ 2 * (-C00_K02 Y_k02 * (Y_k02 3 1 + Y_k02 3 2 - 1) + Y_k02 3 0 * C11_K02 Y_k02) -
         ((Y_k02 3 1 + Y_k02 3 2 - 1) - Y_k02 3 0) * C01_K02 Y_k02) := by
    simp [Y_k02, DelG, WDG, Minimality.TailFlipFacet.dD, Minimality.SeamRowK02.cK,
      C00_K02, C01_K02, C11_K02, RB_G00, RB_G01, RB_G11, dH0, Matrix.det_fin_three]; norm_num
  have hE : 0 < E.det := by simp [E, Matrix.det_fin_three]
  have o01 : (Eᵀ * E) 0 1 ≤ 0 := by
    simp [E, Matrix.mul_apply, Fin.sum_univ_three]
  have o12 : (Eᵀ * E) 1 2 ≤ 0 := by
    simp [E, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5⟩⟩ := h1
  obtain ⟨⟨k1, k2, k3, k4, k5, k6⟩, ⟨m1, m2, m3, m4⟩⟩ := h2
  exact ⟨hG02, head_ob1_rupert_K02 facts_k02 a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5
    k1 k2 k3 k4 k5 k6 m1 m2 m3 m4 E hE o01 o12⟩

end Minimality.HeadOB1Leaf2
