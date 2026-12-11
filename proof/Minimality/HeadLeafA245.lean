module

public import Minimality.HeadLeafA260

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.HeadLeafA245

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf Minimality.TailFlipFacet Minimality.HeadRowsC Minimality.HeadRowsD
  Minimality.HeadRowsC0234 Minimality.HeadRowsB Minimality.HeadRowsC01635 Minimality.HeadK06
  Minimality.RowC01234N Minimality.HeadLeafA260

theorem hid245 (p q r b d e f A a2 a6 g00 g11 g22 g01 g02 g12 : ℝ) :
  (a2 * l260R p q r d e) * l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b) g00 g11 g22 g01 g02 g12
  + (e * l260D p q r b A a2 a6) * l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12
  + ((b * l260d0 p q r + (1 - q) * l260B2 A b) * l260R p q r d e) * l260row 1 0 0 (p * (a2 - a6)) (l260Lam q a2 a6) (-(l260Lam2 r a2 a6)) g00 g11 g22 g01 g02 g12
  + ((q + r - 1) * l260D p q r b A a2 a6) * l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12
  = 0 * g00 + 0 * g11 + (l260K4 p q r A b * a2 * l260R p q r d e - r * f * (q + r - 1) * l260D p q r b A a2 a6) * g22
  + 0 * g01 + (p * (l260B2 A b * a2 * l260R p q r d e - f * (q + r - 1) * l260D p q r b A a2 a6)) * g02
  + (b * l260d0 p q r * a2 * l260R p q r d e + (1 - q) * f * (q + r - 1) * l260D p q r b A a2 a6) * g12 := by
  simp only [l260row]
  unf260
  ring

theorem core245 (p q r b d e f A a2 a6 g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hq : q < 1) (hW : 0 < q + r - 1) (hb : 0 < b) (hf : 0 < f)
    (he : 0 < e) (hB2 : 0 < A + b) (hK4 : 0 < l260K4 p q r A b)
    (hL : 0 < l260Lam2 r a2 a6) (ha : a6 ≤ a2)
    (hL1 : f * l260W q r * l260D p q r b A a2 a6 ≤ a2 * l260B2 A b * l260R p q r d e)
    (hL2 : a2 * l260R p q r d e * l260K4 p q r A b < r * f * l260W q r * l260D p q r b A a2 a6)
    (r1 : 0 ≤ l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b)
      g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l260row 1 0 0 (p * (a2 - a6)) (l260Lam q a2 a6) (-(l260Lam2 r a2 a6))
      g00 g11 g22 g01 g02 g12)
    (r4 : 0 ≤ l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hq' : 0 < 1 - q := by linarith
  have hD : 0 < l260D p q r b A a2 a6 := by
    rw [l260_D_eq]
    exact add_pos_of_pos_of_nonneg (mul_pos hB2 hL) (mul_nonneg hK4.le (sub_nonneg.2 ha))
  have hLq : 0 < l260Lq q r a2 a6 := by
    rw [l260_Lq_eq]
    exact add_pos_of_pos_of_nonneg hL (mul_nonneg hq'.le (sub_nonneg.2 ha))
  have ha2 : 0 < a2 := by
    have : a2 = l260Lq q r a2 a6 + (q + r - 1) * (a2 - a6) := by unf260; ring
    rw [this]; exact add_pos_of_pos_of_nonneg hLq (mul_nonneg hW.le (sub_nonneg.2 ha))
  have hWD : 0 < f * l260W q r * l260D p q r b A a2 a6 := mul_pos (mul_pos hf hW) hD
  have hR : 0 < l260R p q r d e := by
    have h1 : 0 < a2 * l260B2 A b * l260R p q r d e := lt_of_lt_of_le hWD hL1
    exact (pos_iff_pos_of_mul_pos h1).1 (mul_pos ha2 hB2)
  have hd0 : 0 < l260d0 p q r := by unfold l260d0; linarith
  have hgg : 0 < b * l260d0 p q r + (1 - q) * l260B2 A b :=
    add_pos (mul_pos hb hd0) (mul_pos hq' hB2)
  have h1 : 0 ≤ a2 * l260R p q r d e := (mul_pos ha2 hR).le
  have h2 : 0 ≤ e * l260D p q r b A a2 a6 := (mul_pos he hD).le
  have h3 : 0 ≤ (b * l260d0 p q r + (1 - q) * l260B2 A b) * l260R p q r d e := (mul_pos hgg hR).le
  have h4 : 0 ≤ (q + r - 1) * l260D p q r b A a2 a6 := (mul_pos hW hD).le
  have hN02 : 0 ≤ p * (l260B2 A b * a2 * l260R p q r d e - f * (q + r - 1) * l260D p q r b A a2 a6) := by
    have : f * (q + r - 1) * l260D p q r b A a2 a6 ≤ l260B2 A b * a2 * l260R p q r d e := by
      unfold l260W at hL1; nlinarith [hL1]
    exact mul_nonneg hp.le (sub_nonneg.2 this)
  have hN12 : 0 ≤ b * l260d0 p q r * a2 * l260R p q r d e + (1 - q) * f * (q + r - 1) * l260D p q r b A a2 a6 := by
    have := mul_nonneg (mul_pos hb hd0).le h1
    have := mul_nonneg (mul_pos hq' hf).le (mul_pos hW hD).le
    nlinarith
  have hN22 : l260K4 p q r A b * a2 * l260R p q r d e - r * f * (q + r - 1) * l260D p q r b A a2 a6 < 0 := by
    unfold l260W at hL2; nlinarith [hL2]
  refine sign_pattern_leaf
    ![l260row (-1) 0 1 (p * l260B2 A b) (b * l260d0 p q r) (l260K4 p q r A b) g00 g11 g22 g01 g02 g12,
      l260row p (q - 1) r p (q + r - 1) 0 g00 g11 g22 g01 g02 g12,
      l260row 1 0 0 (p * (a2 - a6)) (l260Lam q a2 a6) (-(l260Lam2 r a2 a6)) g00 g11 g22 g01 g02 g12,
      l260row (d - 1) e f (-p) (1 - q) (-r) g00 g11 g22 g01 g02 g12]
    ![a2 * l260R p q r d e, e * l260D p q r b A a2 a6,
      (b * l260d0 p q r + (1 - q) * l260B2 A b) * l260R p q r d e,
      (q + r - 1) * l260D p q r b A a2 a6] ?_ ?_
    0 0 (l260K4 p q r A b * a2 * l260R p q r d e - r * f * (q + r - 1) * l260D p q r b A a2 a6)
    0 (p * (l260B2 A b * a2 * l260R p q r d e - f * (q + r - 1) * l260D p q r b A a2 a6))
    (b * l260d0 p q r * a2 * l260R p q r d e + (1 - q) * f * (q + r - 1) * l260D p q r b A a2 a6)
    g00 g11 g22 g01 g02 g12 ?_ le_rfl le_rfl hN22.le le_rfl hN02 hN12 (by linarith)
    p00 p11 p22 o01 o02 o12
  · intro j; fin_cases j <;> simp [r1, r2, r3, r4]
  · intro j; fin_cases j <;> simp [h1, h2, h3, h4]
  · have := hid245 p q r b d e f A a2 a6 g00 g11 g22 g01 g02 g12
    simp [Fin.sum_univ_four]
    linarith [this]

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem head_ob1_rupert_A245 (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234C
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C01234N_A
    (ha : dA6 Y ≤ dA2 Y)
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1))
    -- C01635A
    (hq : Y 3 1 < 1) (hd : dH5 Y ≤ dH0 Y) (hconv : Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1)
    -- window literals
    (hL1 : Y 5 2 * l260W (Y 3 1) (Y 3 2) *
        l260D (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 4 0 + Y 4 2 - 1) (dA2 Y) (dA6 Y) ≤
      dA2 Y * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1))
    (hL2 : dA2 Y * l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) *
        l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) <
      Y 3 2 * Y 5 2 * l260W (Y 3 1) (Y 3 2) *
        l260D (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 4 0 + Y 4 2 - 1) (dA2 Y) (dA6 Y))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rd⟩ := rowsA0_260 H hDel hg hW hr hAW hLam h31 h35 h45 hq hd hconv E hE hnot
  have rc := rowN260 H hq hLam ha hN E hE hnot
  have hB2 : 0 < l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    have h := H.b2
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at h
    unfold l260B2; nlinarith [h]
  have hK4 : 0 < l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) := by
    unfold l260K4; linarith
  exact core245 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (Y 4 0 + Y 4 2 - 1)
    (dA2 Y) (dA6 Y) _ _ _ _ _ _ H.p30 hq hW H.p41 H.p52 H.p51 hB2 hK4 hLam ha
    (by simpa [mul_assoc] using hL1) (by simpa [mul_assoc, mul_comm, mul_left_comm] using hL2)
    ra rb rc rd
    (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

end Ylayer

noncomputable def l245Y : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![254746838749/250000000000, 124972674721/125000000000, 149453217929/125000000000], ![786763/1000000, 154567/500000, 185413/250000], ![1193931/1000000, 175559/500000, 25499/250000], ![0, 0, 1]]

lemma l245_facts : Facts l245Y (1388659/1000000) (1624809/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l245Y] <;> norm_num)
  | (simp [l245Y, Matrix.det_fin_three]; try norm_num)

/-- Facts, all rows' hypotheses and both window literals hold at one shape (fresh pool shape
s208headM275001_000152, HT181 = 1). -/
theorem l245_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
        ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
          (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2 ∧
       0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 2 ∧
       Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
       0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y ∧
       0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y ∧
       0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) ∧
       Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y)) ∧
      (Y 3 1 < 1 ∧ dH5 Y ≤ dH0 Y ∧ Y 3 1 * (Y 5 0 - 1) ≤ Y 3 0 * Y 5 1) ∧
      (dA6 Y ≤ dA2 Y ∧ 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)) ∧
      (Y 5 2 * l260W (Y 3 1) (Y 3 2) *
        l260D (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 4 0 + Y 4 2 - 1) (dA2 Y) (dA6 Y) ≤
       dA2 Y * l260B2 (Y 4 0 + Y 4 2 - 1) (Y 4 1) *
        l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) ∧
       dA2 Y * l260R (Y 3 0) (Y 3 1) (Y 3 2) (Y 5 0) (Y 5 1) *
        l260K4 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0 + Y 4 2 - 1) (Y 4 1) <
       Y 3 2 * Y 5 2 * l260W (Y 3 1) (Y 3 2) *
        l260D (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 1) (Y 4 0 + Y 4 2 - 1) (dA2 Y) (dA6 Y)) := by
  refine ⟨l245Y, _, _, l245_facts, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals (simp [l245Y, l260W, l260B2, l260K4, l260g, l260d0, l260R, l260Lam, l260Lam2, l260D,
    dA2, dA6, dH0, dH4, dH5, Matrix.det_fin_three])
  all_goals norm_num

end Minimality.HeadLeafA245
