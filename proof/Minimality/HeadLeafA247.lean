module

public import Minimality.HeadRowsD
public import Minimality.SignPatternLeaf

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadLeafA247

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadRowsC0234
  Minimality.HeadRowsD Minimality.SignPatternLeaf

/-- `Ex = eD2 - eD1`. -/
noncomputable def l247Ex (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Minimality.HeadRowsB.eD Y 2 - Minimality.HeadRowsB.eD Y 1
/-- `Ey = eD1 - eD0`. -/
noncomputable def l247Ey (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Minimality.HeadRowsB.eD Y 1 - Minimality.HeadRowsB.eD Y 0
/-- `Delta_AM = Ex W (a-p) - Ey p (q-b)`. -/
noncomputable def l247Delta (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  l247Ex Y * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) - l247Ey Y * Y 3 0 * (Y 3 1 - Y 4 1)
/-- `2 p N01(t1)`, `Ex` form of `h1`. -/
noncomputable def l247H1 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  l247Ex Y * (Y 4 0 - Y 3 0) * ((Y 3 1 + Y 3 2 - 1) - Y 3 0)
    + Y 3 0 * ((Y 3 0 - Y 4 0) * l247Ey Y + (Y 3 1 - Y 4 1) * l247Ex Y)

/-- Real core. -/
theorem core271 (p q r a b c Ex Ey g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hW : 0 < q + r - 1) (hr : 1 < r) (hc : c < 1) (hEx : 0 < Ex) (hEy : 0 < Ey)
    (hqb : b ≤ q)
    (hD : 0 < Ex * (q + r - 1) * (a - p) - Ey * p * (q - b))
    (hH : 0 ≤ Ex * (a - p) * ((q + r - 1) - p) + p * ((p - a) * Ey + (q - b) * Ex))
    (ra : 0 ≤ p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
    (rd : 0 ≤ (p - a) * Ex * g00 + (q - b) * Ey * g11 + (r - c) * 0 * g22
      + ((p - a) * Ey + (q - b) * Ex) * g01 + ((p - a) * 0 + (r - c) * Ex) * g02
      + ((q - b) * 0 + (r - c) * Ey) * g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hap : 0 < a - p := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hEx hW, mul_nonneg (mul_nonneg hEy.le hp.le) (sub_nonneg.2 hqb),
      mul_nonneg (mul_pos hEx hW).le (neg_nonneg.2 h)]
  have hrc : 0 < r - c := by linarith
  refine sign_pattern_leaf3 _ _ _ (Ex * (a - p)) p 0 ra rd le_rfl
    (mul_pos hEx hap).le hp.le le_rfl
    0 (-(Ex * (q + r - 1) * (a - p) - Ey * p * (q - b))) 0
    (Ex * (a - p) * ((q + r - 1) - p) + p * ((p - a) * Ey + (q - b) * Ex))
    (p * Ex * (r - c)) (p * Ey * (r - c)) g00 g11 g22 g01 g02 g12 ?_ le_rfl (by linarith) le_rfl
    hH (mul_pos (mul_pos hp hEx) hrc).le (mul_pos (mul_pos hp hEy) hrc).le (by linarith)
    p00 p11 p22 o01 o02 o12
  ring

lemma rowD_eq {Y : Fin 7 → Fin 3 → ℝ} (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, G i j = G j i) :
    (G *ᵥ (Y 3 - Y 4)) ⬝ᵥ rho4m Y =
      (Y 3 0 - Y 4 0) * l247Ex Y * G 0 0 + (Y 3 1 - Y 4 1) * l247Ey Y * G 1 1
      + (Y 3 2 - Y 4 2) * 0 * G 2 2
      + ((Y 3 0 - Y 4 0) * l247Ey Y + (Y 3 1 - Y 4 1) * l247Ex Y) * G 0 1
      + ((Y 3 0 - Y 4 0) * 0 + (Y 3 2 - Y 4 2) * l247Ex Y) * G 0 2
      + ((Y 3 1 - Y 4 1) * 0 + (Y 3 2 - Y 4 2) * l247Ey Y) * G 1 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rho4m, l247Ex, l247Ey, hs 1 0, hs 2 0,
    hs 2 1]
  ring

/-- Two-row head leaf `C0234A + C0234M`. -/
theorem head_ob1_rupert_A247 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- C0234A
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C0234M
    (h21 : Minimality.HeadRowsB.eD Y 1 < Minimality.HeadRowsB.eD Y 2)
    (h10 : Minimality.HeadRowsB.eD Y 0 < Minimality.HeadRowsB.eD Y 1)
    (hc : Y 4 2 < 1)
    (hl : Y 5 2 * Minimality.HeadRowsB.eD Y 2
      < Y 3 2 * (Minimality.HeadRowsB.eD Y 2 - Minimality.HeadRowsB.eD Y 5))
    -- leaf literals
    (hqb : Y 4 1 ≤ Y 3 1) (hDel : 0 < l247Delta Y) (hH1 : 0 ≤ l247H1 Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rd := c0234_E02v1_E34v6m_of_not_rupert H h21 h10 hr hc hl E hE hnot
  have hs := Minimality.HeadOB1Leaf.gram_symm239 E
  rw [Minimality.HeadOB1Leaf.rowa_eq H _ hs] at ra
  rw [rowD_eq _ hs] at rd
  exact core271 (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (l247Ex Y) (l247Ey Y) _ _ _ _ _ _
    H.p30 hW hr hc (sub_pos.2 h21) (sub_pos.2 h10) hqb hDel hH1 ra rd
    (Minimality.HeadOB1Leaf.gram_diag_pos E hE 0) (Minimality.HeadOB1Leaf.gram_diag_pos E hE 1) (Minimality.HeadOB1Leaf.gram_diag_pos E hE 2) o01 o02 o12

/-! ## Satisfiability: closer `s208headB12_000733` -/

noncomputable def Yq271 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![116438932887/500000000000, 853771286379/1000000000000, 28098098717/20000000000],
    ![15031/25000, 55987/200000, 894649/1000000],
    ![293353/500000, 1023941/1000000, 95619/500000], ![0, 0, 1]]

lemma facts_Yq271 : Facts Yq271 (92407/62500) (429599/1000000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yq271] <;> try norm_num)
  | (simp [Yq271, Matrix.det_fin_three]; try norm_num)

theorem A247_hyps_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ 1 < Y 3 2 ∧
        Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) ∧
        0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y ∧
        0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y ∧
        0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2) ∧
        Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y)) ∧
      (Minimality.HeadRowsB.eD Y 1 < Minimality.HeadRowsB.eD Y 2 ∧
        Minimality.HeadRowsB.eD Y 0 < Minimality.HeadRowsB.eD Y 1 ∧ Y 4 2 < 1 ∧
        Y 5 2 * Minimality.HeadRowsB.eD Y 2
          < Y 3 2 * (Minimality.HeadRowsB.eD Y 2 - Minimality.HeadRowsB.eD Y 5)) ∧
      Y 4 1 ≤ Y 3 1 ∧ 0 < l247Delta Y ∧ 0 ≤ l247H1 Y := by
  refine ⟨Yq271, _, _, facts_Yq271, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
  (simp [Yq271, dA2, dA6, dH0, dH4, dH5, Minimality.HeadRowsB.eD, l247Delta, l247H1,
    l247Ex, l247Ey, Matrix.det_fin_three]) <;>
  norm_num

end Minimality.HeadLeafA247
