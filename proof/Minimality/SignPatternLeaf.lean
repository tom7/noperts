module

public import Minimality.HeadRowsB
public import Minimality.K02General
public import Minimality.HeadOB1LeafD

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.SignPatternLeaf

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadRowsC0234
  Minimality.HeadOB1Leaf Minimality.HeadRowsB Minimality.K02General

/-- Generic sign-pattern leaf: nonnegative rows `R j` with nonnegative multipliers `lam j` whose
combination is `∑ N_ij G_ij` with `N_ii ≤ 0`, `N_ij ≥ 0` (i<j), trace `< 0`, against `G_ii > 0`,
`G_ij ≤ 0`: contradiction. -/
theorem sign_pattern_leaf {k : ℕ} (R lam : Fin k → ℝ) (hR : ∀ j, 0 ≤ R j) (hl : ∀ j, 0 ≤ lam j)
    (N00 N11 N22 N01 N02 N12 g00 g11 g22 g01 g02 g12 : ℝ)
    (hid : ∑ j, lam j * R j =
      N00 * g00 + N11 * g11 + N22 * g22 + N01 * g01 + N02 * g02 + N12 * g12)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0)
    (h01 : 0 ≤ N01) (h02 : 0 ≤ N02) (h12 : 0 ≤ N12) (htr : N00 + N11 + N22 < 0)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hsum : 0 ≤ ∑ j, lam j * R j := Finset.sum_nonneg fun j _ => mul_nonneg (hl j) (hR j)
  have t00 := mul_nonpos_of_nonpos_of_nonneg h00 p00.le
  have t11 := mul_nonpos_of_nonpos_of_nonneg h11 p11.le
  have t22 := mul_nonpos_of_nonpos_of_nonneg h22 p22.le
  have t01 := mul_nonpos_of_nonneg_of_nonpos h01 o01
  have t02 := mul_nonpos_of_nonneg_of_nonpos h02 o02
  have t12 := mul_nonpos_of_nonneg_of_nonpos h12 o12
  have hneg : N00 * g00 + N11 * g11 + N22 * g22 < 0 := by
    by_cases a : N00 < 0
    · nlinarith [mul_pos (neg_pos.2 a) p00]
    by_cases b : N11 < 0
    · nlinarith [mul_pos (neg_pos.2 b) p11]
    have c : N22 < 0 := by linarith
    nlinarith [mul_pos (neg_pos.2 c) p22]
  linarith

/-- Three-row form on real Gram entries. -/
theorem sign_pattern_leaf3 (R1 R2 R3 l1 l2 l3 : ℝ)
    (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (N00 N11 N22 N01 N02 N12 g00 g11 g22 g01 g02 g12 : ℝ)
    (hid : l1 * R1 + l2 * R2 + l3 * R3 =
      N00 * g00 + N11 * g11 + N22 * g22 + N01 * g01 + N02 * g02 + N12 * g12)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0)
    (h01 : 0 ≤ N01) (h02 : 0 ≤ N02) (h12 : 0 ≤ N12) (htr : N00 + N11 + N22 < 0)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  refine sign_pattern_leaf ![R1, R2, R3] ![l1, l2, l3] ?_ ?_ N00 N11 N22 N01 N02 N12 g00 g11 g22
    g01 g02 g12 ?_ h00 h11 h22 h01 h02 h12 htr p00 p11 p22 o01 o02 o12
  · intro j; fin_cases j <;> simpa
  · intro j; fin_cases j <;> simpa
  · simpa [Fin.sum_univ_three] using hid

/-- Same, against `G = Eᵀ E` with `0 < det E` and the OB1 signs. -/
theorem sign_pattern_leaf_E3 (R1 R2 R3 l1 l2 l3 : ℝ)
    (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (N00 N11 N22 N01 N02 N12 : ℝ)
    (hid : l1 * R1 + l2 * R2 + l3 * R3 =
      N00 * (Eᵀ * E) 0 0 + N11 * (Eᵀ * E) 1 1 + N22 * (Eᵀ * E) 2 2 + N01 * (Eᵀ * E) 0 1
        + N02 * (Eᵀ * E) 0 2 + N12 * (Eᵀ * E) 1 2)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0)
    (h01 : 0 ≤ N01) (h02 : 0 ≤ N02) (h12 : 0 ≤ N12) (htr : N00 + N11 + N22 < 0)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) : False :=
  sign_pattern_leaf3 R1 R2 R3 l1 l2 l3 hR1 hR2 hR3 hl1 hl2 hl3 N00 N11 N22 N01 N02 N12 _ _ _ _ _ _
    hid h00 h11 h22 h01 h02 h12 htr
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

/-! ## Leaf C0234A + K02G + C0234C -/

/-- Core: multipliers `(-p D1, f (W+p), p r)` with `D1 < 0`, `W = q + r - 1`. -/
theorem core_aKc (p q r d e f g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hr : 1 < r) (hq : q < 1) (hf : 0 < f) (hW : 0 < q + r - 1)
    (hD1 : -r * (d + e - 1) + f * (p + q - 1) < 0)
    (ra : 0 ≤ p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
    (rc : 0 ≤ p ^ 2 * g00 + p * ((q + r - 1) + (q - 1)) * g01 + (q + r - 1) * (q - 1) * g11
      + p * r * g02 + (q + r - 1) * r * g12)
    (rK : 0 ≤ -(-(1 - d - e - f) * p) * g00
      + (-(-r * (d + e - 1) + f * (p + q - 1)) - (1 - d - e - f) * (q - 1)) * g11
      + ((-(1 - d - e - f) * p) - (-(-r * (d + e - 1) + f * (p + q - 1)) - (1 - d - e - f) * (q - 1))) * g01
      - ((-r * (d + e - 1) + f * (p + q - 1)) - (1 - d - e - f) * r) * g02
      + ((-r * (d + e - 1) + f * (p + q - 1)) - (1 - d - e - f) * r) * g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hWp : 0 < (q + r - 1) + p := by linarith
  have hZ : 0 < f * ((q + r - 1) + p) := mul_pos hf hWp
  refine sign_pattern_leaf3 _ _ _ (-p * (-r * (d + e - 1) + f * (p + q - 1))) (f * ((q + r - 1) + p))
    (p * r) ra rc rK ?_ hZ.le (mul_pos hp (by linarith)).le
    0 ((q - 1) * ((q + r - 1) + p) * (f * ((q + r - 1) + p))) 0
    (p * ((q + r - 1) + p) * (f * ((q + r - 1) + p))) 0
    (r * (f * ((q + r - 1) + p)) * ((q + r - 1) + p)) g00 g11 g22 g01 g02 g12 ?_ le_rfl ?_ le_rfl ?_
    le_rfl ?_ ?_ p00 p11 p22 o01 o02 o12
  · have := neg_pos.2 hD1; nlinarith [mul_pos hp this]
  · ring
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hWp.le) hZ.le
  · exact (mul_pos (mul_pos hp hWp) hZ).le
  · exact (mul_pos (mul_pos (by linarith) hZ) hWp).le
  · have := mul_pos (mul_pos (by linarith : 0 < 1 - q) hWp) hZ
    nlinarith

lemma rowK_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) :
    (G *ᵥ (Y 2 - Y 0)) ⬝ᵥ rhoG Y =
      -(-(1 - Y 5 0 - Y 5 1 - Y 5 2) * Y 3 0) * G 0 0
      + (-(-Y 3 2 * (Y 5 0 + Y 5 1 - 1) + Y 5 2 * (Y 3 0 + Y 3 1 - 1))
          - (1 - Y 5 0 - Y 5 1 - Y 5 2) * (Y 3 1 - 1)) * G 1 1
      + ((-(1 - Y 5 0 - Y 5 1 - Y 5 2) * Y 3 0) - (-(-Y 3 2 * (Y 5 0 + Y 5 1 - 1)
          + Y 5 2 * (Y 3 0 + Y 3 1 - 1)) - (1 - Y 5 0 - Y 5 1 - Y 5 2) * (Y 3 1 - 1))) * G 0 1
      - ((-Y 3 2 * (Y 5 0 + Y 5 1 - 1) + Y 5 2 * (Y 3 0 + Y 3 1 - 1))
          - (1 - Y 5 0 - Y 5 1 - Y 5 2) * Y 3 2) * G 0 2
      + ((-Y 3 2 * (Y 5 0 + Y 5 1 - 1) + Y 5 2 * (Y 3 0 + Y 3 1 - 1))
          - (1 - Y 5 0 - Y 5 1 - Y 5 2) * Y 3 2) * G 1 2 := by
  simp only [rhoG, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, H.hY0, H.hY2, H.hY6, hs 1 0, hs 2 0, hs 2 1, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Leaf `C0234A + K02G + C0234C`: Facts, the three rows' hypotheses, the head literal `q < 1`,
and OB1 give `IsRupert`; no further multiplier condition. -/
theorem head_ob1_rupert_aKc {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    (hDel : 0 < DelG Y) (hWD : 0 < WDG Y)
    (h4 : Minimality.TailFlipFacet.dD Y 4 ≤ Minimality.TailFlipFacet.dD Y 0)
    (h5 : Minimality.TailFlipFacet.dD Y 5 < Minimality.TailFlipFacet.dD Y 0)
    (hc : Minimality.SeamRowK02.cK Y 6 < Minimality.SeamRowK02.cK Y 3)
    (hq : Y 3 1 < 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rc := c0234c_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rK := k02_gen_of_not_rupert H hDel hWD hW h4 h5 hc E hE hnot
  have hs := gram_symm239 E
  rw [HeadOB1Leaf.rowa_eq H _ hs] at ra
  rw [rowc_eq H _ hs] at rc
  rw [rowK_eq H _ hs] at rK
  have hD1 : -Y 3 2 * (Y 5 0 + Y 5 1 - 1) + Y 5 2 * (Y 3 0 + Y 3 1 - 1) < 0 := by
    have h := H.c3
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2] at h
    have hx := H.hx3
    nlinarith [h]
  exact core_aKc (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) (Y 5 2) _ _ _ _ _ _ H.p30 hr hq H.p52 hW hD1
    ra (by linarith [rc, rowc_eq H (Eᵀ * E) hs]) rK
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

/-- Satisfiability: the exact head shape `Yc` (HeadRowsB, s208headM16_004885) meets every hypothesis of
`head_ob1_rupert_aKc` (all but `E`, which is any OB1 frame). -/
theorem aKc_hyps_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 2 ∧
      Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
      0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y ∧
      0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y ∧
      0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) ∧
      Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y) ∧
      0 < DelG Y ∧ 0 < WDG Y ∧
      Minimality.TailFlipFacet.dD Y 4 ≤ Minimality.TailFlipFacet.dD Y 0 ∧
      Minimality.TailFlipFacet.dD Y 5 < Minimality.TailFlipFacet.dD Y 0 ∧
      Minimality.SeamRowK02.cK Y 6 < Minimality.SeamRowK02.cK Y 3 ∧ Y 3 1 < 1 := by
  refine ⟨Yc, _, _, facts_c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yc, dA2, dA6, dH0, dH4, dH5, DelG, WDG, Minimality.TailFlipFacet.dD,
    Minimality.SeamRowK02.cK, Matrix.det_fin_three] <;> norm_num

end Minimality.SignPatternLeaf
