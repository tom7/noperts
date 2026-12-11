module

public import Minimality.SignPatternLeaf
public import Minimality.HeadK06
public import Minimality.HeadRowsD

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadLeafA249

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf Minimality.TailFlipFacet Minimality.HeadRowsC Minimality.HeadRowsD
  Minimality.HeadK06

def l249row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

lemma l249row_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) (σ ρ : Fin 3 → ℝ) :
    (G *ᵥ σ) ⬝ᵥ ρ = l249row (σ 0) (σ 1) (σ 2) (ρ 0) (ρ 1) (ρ 2) (G 0 0) (G 1 1) (G 2 2)
      (G 0 1) (G 0 2) (G 1 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, l249row, hs 1 0, hs 2 0, hs 2 1]
  ring

/-- Abstract core: p = x3_0, b = x4_1, d e f = x5, W = q + r - 1, B2, K4, u = d61, v = d10,
multipliers m1 m2 m3 (m3 = 1 normalisation, unscaled here). -/
theorem core249 (p b d e f W B2 K4 u v m1 m2 m3 g00 g11 g22 g01 g02 g12 : ℝ)
    (hb : 0 < b) (hd0 : 0 < p + W) (he : 0 < e) (hW : 0 < W)
    (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3)
    (hN00 : -(p * B2) * m1 + u * m2 + p * (d - 1) * m3 ≤ 0)
    (hN22 : K4 * m1 - v * m2 + f * W * m3 ≤ 0)
    (htr : (-(p * B2) * m1 + u * m2 + p * (d - 1) * m3) + (K4 * m1 - v * m2 + f * W * m3) < 0)
    (hN01 : 0 ≤ -(b * (p + W)) * m1 + p * e * m3)
    (hN02 : 0 ≤ (p * B2 - K4) * m1 + (v - u) * m2 + (p * f + W * (d - 1)) * m3)
    (r1 : 0 ≤ l249row (-1) 0 1 (p * B2) (b * (p + W)) K4 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l249row 1 0 (-1) u 0 v g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l249row (d - 1) e f p 0 W g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hN12 : 0 ≤ b * (p + W) * m1 + e * W * m3 :=
    add_nonneg (mul_nonneg (mul_pos hb hd0).le h1) (mul_nonneg (mul_pos he hW).le h3)
  refine sign_pattern_leaf3 _ _ _ m1 m2 m3 r1 r2 r3 h1 h2 h3
    (-(p * B2) * m1 + u * m2 + p * (d - 1) * m3) 0 (K4 * m1 - v * m2 + f * W * m3)
    (-(b * (p + W)) * m1 + p * e * m3) ((p * B2 - K4) * m1 + (v - u) * m2 + (p * f + W * (d - 1)) * m3)
    (b * (p + W) * m1 + e * W * m3) g00 g11 g22 g01 g02 g12 ?_ hN00 le_rfl hN22 hN01 hN02 hN12
    (by linarith) p00 p11 p22 o01 o02 o12
  unfold l249row
  ring

/-! ## Y layer -/

noncomputable def l249W (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 1 + Y 3 2 - 1
noncomputable def l249B2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 + Y 4 1 + Y 4 2 - 1
noncomputable def l249K4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := l249W Y * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * Y 3 0
noncomputable def l249u (Y : Fin 7 → Fin 3 → ℝ) : ℝ := FF7 Y 1 - FF7 Y 6
noncomputable def l249v (Y : Fin 7 → Fin 3 → ℝ) : ℝ := FF7 Y 0 - FF7 Y 1

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

/-- The three rows of the leaf, as `l249row` statements. -/
theorem rows249 (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0536
    (hq : Y 3 1 < 1) (he : 1 < Y 5 1) (h01 : FF7 Y 1 < FF7 Y 0) (h16 : FF7 Y 6 < FF7 Y 1)
    (h4 : Y 4 1 * FF7 Y 0 < Y 5 1 * (FF7 Y 0 - FF7 Y 4))
    (h5 : 0 < Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6)
    -- C0526H
    (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ l249row (-1) 0 1 (Y 3 0 * l249B2 Y) (Y 4 1 * (Y 3 0 + l249W Y)) (l249K4 Y)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l249row 1 0 (-1) (l249u Y) 0 (l249v Y)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l249row (Y 5 0 - 1) (Y 5 1) (Y 5 2) (Y 3 0) 0 (l249W Y)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) := by
  have hs := gram_symm239 E
  have ra := k06_of_not_rupert H hDel hg E hE hnot
  have rb := c0536_of_not_rupert H hq he h01 h16 h4 h5 E hE hnot
  have rc := c0526h_of_not_rupert H hq hW hl1 hl2 hl3 E hE hnot
  rw [l249row_eq _ hs] at ra rb rc
  refine ⟨?_, ?_, ?_⟩
  · convert ra using 2 <;> simp [l249B2, l249W, l249K4, H.hY0, H.hY6]; ring
  · convert rb using 2 <;> simp [l249u, l249v, rho7, H.hY0, H.hY6]
  · convert rc using 2 <;> simp [l249W, rho2a, H.hY0]

end Ylayer

/-- Vertex A at `mu1 = mu1* = p e / (b d0)`: `N00 = N01 = 0`, `N22 < 0`. Multipliers
`(p e d61, p (p e B2 + b d0 (1 - d)), b d0 d61)`. -/
theorem head_ob1_rupert_A249A {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hq : Y 3 1 < 1) (he : 1 < Y 5 1) (h01 : FF7 Y 1 < FF7 Y 0) (h16 : FF7 Y 6 < FF7 Y 1)
    (h4 : Y 4 1 * FF7 Y 0 < Y 5 1 * (FF7 Y 0 - FF7 Y 4))
    (h5 : 0 < Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6)
    (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    -- vertex literals: m2 >= 0, G > 0 (N22 < 0), 2 N02 >= 0
    (hm2 : 0 ≤ Y 3 0 * Y 5 1 * l249B2 Y + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0))
    (hG : l249u Y * (Y 3 0 * Y 5 1 * l249K4 Y + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
      < l249v Y * Y 3 0 * (Y 3 0 * Y 5 1 * l249B2 Y + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0)))
    (hN02 : 0 ≤ (Y 3 0 * l249B2 Y - l249K4 Y) * (Y 3 0 * Y 5 1 * l249u Y)
      + (l249v Y - l249u Y) * (Y 3 0 * (Y 3 0 * Y 5 1 * l249B2 Y
          + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0)))
      + (Y 3 0 * Y 5 2 + l249W Y * (Y 5 0 - 1)) * (Y 4 1 * (Y 3 0 + l249W Y) * l249u Y))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rc⟩ := rows249 H hDel hg hq he h01 h16 h4 h5 hW hl1 hl2 hl3 E hE hnot
  have hp := H.p30
  have hb := H.p41
  have he' : 0 < Y 5 1 := H.p51
  have hW' : 0 < l249W Y := hW
  have hd0 : 0 < Y 3 0 + l249W Y := by linarith
  have hu : 0 < l249u Y := by unfold l249u; linarith
  have hbd : 0 < Y 4 1 * (Y 3 0 + l249W Y) := mul_pos hb hd0
  refine core249 (Y 3 0) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (l249W Y) (l249B2 Y) (l249K4 Y)
    (l249u Y) (l249v Y) (Y 3 0 * Y 5 1 * l249u Y)
    (Y 3 0 * (Y 3 0 * Y 5 1 * l249B2 Y + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0)))
    (Y 4 1 * (Y 3 0 + l249W Y) * l249u Y) _ _ _ _ _ _ hb hd0 he' hW'
    (mul_nonneg (mul_pos hp he').le hu.le) (mul_nonneg hp.le hm2) (mul_nonneg hbd.le hu.le)
    (le_of_eq (by ring)) (by nlinarith [hG, hp]) (by nlinarith [hG, hp]) (le_of_eq (by ring))
    hN02 ra rb rc (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

/-- Vertex B at `mu1 = mu1*`: `N22 = N01 = 0`, `N00 < 0`. Multipliers
`(p e d10, p e K4 + b d0 f W, b d0 d10)`. -/
theorem head_ob1_rupert_A249B {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    (hq : Y 3 1 < 1) (he : 1 < Y 5 1) (h01 : FF7 Y 1 < FF7 Y 0) (h16 : FF7 Y 6 < FF7 Y 1)
    (h4 : Y 4 1 * FF7 Y 0 < Y 5 1 * (FF7 Y 0 - FF7 Y 4))
    (h5 : 0 < Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6)
    (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    (hm2 : 0 ≤ Y 3 0 * Y 5 1 * l249K4 Y + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
    (hG : l249u Y * (Y 3 0 * Y 5 1 * l249K4 Y + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
      < l249v Y * Y 3 0 * (Y 3 0 * Y 5 1 * l249B2 Y + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0)))
    (hN02 : 0 ≤ (Y 3 0 * l249B2 Y - l249K4 Y) * (Y 3 0 * Y 5 1 * l249v Y)
      + (l249v Y - l249u Y) * (Y 3 0 * Y 5 1 * l249K4 Y
          + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
      + (Y 3 0 * Y 5 2 + l249W Y * (Y 5 0 - 1)) * (Y 4 1 * (Y 3 0 + l249W Y) * l249v Y))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rc⟩ := rows249 H hDel hg hq he h01 h16 h4 h5 hW hl1 hl2 hl3 E hE hnot
  have hp := H.p30
  have hb := H.p41
  have he' : 0 < Y 5 1 := H.p51
  have hW' : 0 < l249W Y := hW
  have hd0 : 0 < Y 3 0 + l249W Y := by linarith
  have hv : 0 < l249v Y := by unfold l249v; linarith
  have hbd : 0 < Y 4 1 * (Y 3 0 + l249W Y) := mul_pos hb hd0
  refine core249 (Y 3 0) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (l249W Y) (l249B2 Y) (l249K4 Y)
    (l249u Y) (l249v Y) (Y 3 0 * Y 5 1 * l249v Y)
    (Y 3 0 * Y 5 1 * l249K4 Y + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
    (Y 4 1 * (Y 3 0 + l249W Y) * l249v Y) _ _ _ _ _ _ hb hd0 he' hW'
    (mul_nonneg (mul_pos hp he').le hv.le) hm2 (mul_nonneg hbd.le hv.le)
    (by nlinarith [hG, hp]) (le_of_eq (by ring)) (by nlinarith [hG, hp]) (le_of_eq (by ring))
    hN02 ra rb rc (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2) o01 o02 o12

/-! ## Satisfiability: shape `s208headB12_003777` (closers.shapes), covered by both vertices -/

noncomputable def l249Y0 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![250623302397/500000000000, 964888409433/1000000000000, 11325428939/15625000000],
    ![227549/500000, 230471/1000000, 277387/250000],
    ![158409/200000, 57141/50000, 16643/1000000], ![0, 0, 1]]

lemma l249_facts_Y0 : Facts l249Y0 (642543/1000000) (178681/250000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l249Y0] <;> norm_num)
  | (simp [l249Y0, Matrix.det_fin_three]; try norm_num)

/-- Both vertex theorems are satisfiable together: every hypothesis (rows, vertex literals) holds. -/
theorem l249_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧
      (0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
        ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
          (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2 ∧
       0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) ∧
      (Y 3 1 < 1 ∧ 1 < Y 5 1 ∧ FF7 Y 1 < FF7 Y 0 ∧ FF7 Y 6 < FF7 Y 1 ∧
       Y 4 1 * FF7 Y 0 < Y 5 1 * (FF7 Y 0 - FF7 Y 4) ∧
       0 < Y 3 1 * (FF7 Y 4 - FF7 Y 6) + Y 4 1 * FF7 Y 6) ∧
      (0 < Y 3 1 + Y 3 2 - 1 ∧ dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0 ∧
       0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0 ∧ 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4) ∧
      (l249u Y * (Y 3 0 * Y 5 1 * l249K4 Y + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
        < l249v Y * Y 3 0 * (Y 3 0 * Y 5 1 * l249B2 Y + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0))) ∧
      -- vertex A literals
      (0 ≤ Y 3 0 * Y 5 1 * l249B2 Y + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0) ∧
       0 ≤ (Y 3 0 * l249B2 Y - l249K4 Y) * (Y 3 0 * Y 5 1 * l249u Y)
        + (l249v Y - l249u Y) * (Y 3 0 * (Y 3 0 * Y 5 1 * l249B2 Y
            + Y 4 1 * (Y 3 0 + l249W Y) * (1 - Y 5 0)))
        + (Y 3 0 * Y 5 2 + l249W Y * (Y 5 0 - 1)) * (Y 4 1 * (Y 3 0 + l249W Y) * l249u Y)) ∧
      -- vertex B literals
      (0 ≤ Y 3 0 * Y 5 1 * l249K4 Y + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y ∧
       0 ≤ (Y 3 0 * l249B2 Y - l249K4 Y) * (Y 3 0 * Y 5 1 * l249v Y)
        + (l249v Y - l249u Y) * (Y 3 0 * Y 5 1 * l249K4 Y
            + Y 4 1 * (Y 3 0 + l249W Y) * Y 5 2 * l249W Y)
        + (Y 3 0 * Y 5 2 + l249W Y * (Y 5 0 - 1)) * (Y 4 1 * (Y 3 0 + l249W Y) * l249v Y)) := by
  refine ⟨l249Y0, _, _, l249_facts_Y0, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals (simp [l249Y0, FF7, dD, l249u, l249v, l249W, l249B2, l249K4, Matrix.det_fin_three])
  all_goals norm_num

end Minimality.HeadLeafA249
