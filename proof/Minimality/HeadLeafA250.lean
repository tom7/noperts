module

public import Minimality.SignPatternLeaf
public import Minimality.HeadK06
public import Minimality.HeadRowsD

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadLeafA250

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadOB1Leaf
  Minimality.SignPatternLeaf Minimality.TailFlipFacet Minimality.HeadRowsC Minimality.HeadRowsD
  Minimality.HeadK06 Minimality.HeadRowsB Minimality.HeadRowsC0234

def l250row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

lemma l250row_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) (σ ρ : Fin 3 → ℝ) :
    (G *ᵥ σ) ⬝ᵥ ρ = l250row (σ 0) (σ 1) (σ 2) (ρ 0) (ρ 1) (ρ 2) (G 0 0) (G 1 1) (G 2 2)
      (G 0 1) (G 0 2) (G 1 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, l250row, hs 1 0, hs 2 0, hs 2 1]
  ring

/-! ## Polynomials -/

/-- `B1 = p B2 - K4`. -/
def l250B1 (p B2 K4 : ℝ) : ℝ := p * B2 - K4
/-- `B4 = (d-1) W + f p`. -/
def l250B4 (p d f W : ℝ) : ℝ := (d - 1) * W + f * p
/-- `C4 = (d+e-1) p - (d-1) W`. -/
def l250C4 (p d e W : ℝ) : ℝ := (d + e - 1) * p - (d - 1) * W
/-- `A1 = E21 W B2 - e1 K4`. -/
def l250A1 (W B2 K4 e1 E21 : ℝ) : ℝ := E21 * W * B2 - e1 * K4
/-- `A4 = W ((1-d) E21 - e1 f)`. -/
def l250A4 (W d f e1 E21 : ℝ) : ℝ := W * ((1 - d) * E21 - e1 * f)
/-- `Delta0 = A1 C4 + A4 B1`. -/
def l250D0 (p d e f W B2 K4 e1 E21 : ℝ) : ℝ :=
  l250A1 W B2 K4 e1 E21 * l250C4 p d e W + l250A4 W d f e1 E21 * l250B1 p B2 K4
/-- `Delta2 = A4 B1 - A1 B4`. -/
def l250D2 (p d f W B2 K4 e1 E21 : ℝ) : ℝ :=
  l250A4 W d f e1 E21 * l250B1 p B2 K4 - l250A1 W B2 K4 e1 E21 * l250B4 p d f W

/-! ## Abstract core -/

theorem core250 (p b d e f W B2 K4 e1 E21 m1 m2 m3 m4 g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hW : 0 < W) (hds : 0 < d + e + f - 1) (hK : K4 = B2 * W - b * (p + W))
    (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3) (h4 : 0 ≤ m4)
    (hN00 : -(p * B2) * m1 + p * m2 + p * (d - 1) * m4 ≤ 0)
    (hN11 : -W * m2 + e1 * m3 ≤ 0)
    (hN22 : K4 * m1 - E21 * m3 + f * W * m4 ≤ 0)
    (htr : (-(p * B2) * m1 + p * m2 + p * (d - 1) * m4) + (-W * m2 + e1 * m3)
      + (K4 * m1 - E21 * m3 + f * W * m4) < 0)
    (hc01 : 0 ≤ -(b * (p + W)) * m1 + (W - p) * m2 + e * p * m4)
    (hc02 : 0 ≤ (p * B2 - K4) * m1 + ((d - 1) * W + f * p) * m4)
    (r1 : 0 ≤ l250row (-1) 0 1 (p * B2) (b * (p + W)) K4 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l250row 1 (-1) 0 p W 0 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l250row 0 (-1) 1 0 (-e1) (-E21) g00 g11 g22 g01 g02 g12)
    (r4 : 0 ≤ l250row (d - 1) e f p 0 W g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  have hc12 : 0 ≤ b * (p + W) * m1 + (E21 - e1) * m3 + e * W * m4 := by
    have key : p * (b * (p + W) * m1 + (E21 - e1) * m3 + e * W * m4) =
        p * W * (d + e + f - 1) * m4 - W * (-(p * B2) * m1 + p * m2 + p * (d - 1) * m4)
          - p * (-W * m2 + e1 * m3) - p * (K4 * m1 - E21 * m3 + f * W * m4) := by
      subst hK; ring
    have : 0 ≤ p * (b * (p + W) * m1 + (E21 - e1) * m3 + e * W * m4) := by
      rw [key]
      have a1 : 0 ≤ p * W * (d + e + f - 1) * m4 :=
        mul_nonneg (mul_nonneg (mul_pos hp hW).le hds.le) h4
      nlinarith [mul_nonneg hW.le (neg_nonneg.2 hN00), mul_nonneg hp.le (neg_nonneg.2 hN11),
        mul_nonneg hp.le (neg_nonneg.2 hN22)]
    exact nonneg_of_mul_nonneg_right this hp
  refine sign_pattern_leaf
    ![l250row (-1) 0 1 (p * B2) (b * (p + W)) K4 g00 g11 g22 g01 g02 g12,
      l250row 1 (-1) 0 p W 0 g00 g11 g22 g01 g02 g12,
      l250row 0 (-1) 1 0 (-e1) (-E21) g00 g11 g22 g01 g02 g12,
      l250row (d - 1) e f p 0 W g00 g11 g22 g01 g02 g12] ![m1, m2, m3, m4] ?_ ?_
    (-(p * B2) * m1 + p * m2 + p * (d - 1) * m4) (-W * m2 + e1 * m3)
    (K4 * m1 - E21 * m3 + f * W * m4)
    (-(b * (p + W)) * m1 + (W - p) * m2 + e * p * m4)
    ((p * B2 - K4) * m1 + ((d - 1) * W + f * p) * m4)
    (b * (p + W) * m1 + (E21 - e1) * m3 + e * W * m4) g00 g11 g22 g01 g02 g12 ?_ hN00 hN11 hN22
    hc01 hc02 hc12 htr p00 p11 p22 o01 o02 o12
  · intro j; fin_cases j <;> simp [r1, r2, r3, r4]
  · intro j; fin_cases j <;> simp [h1, h2, h3, h4]
  · simp only [Fin.sum_univ_four]
    simp [l250row]
    ring

theorem v1b250 (p b d e f W B2 K4 e1 E21 g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hf : 0 < f) (hW : 0 < W) (he1 : 0 < e1) (hE : 0 < E21)
    (hds : 0 < d + e + f - 1) (hK : K4 = B2 * W - b * (p + W)) (hK4 : 0 < K4)
    (hB1 : 0 < l250B1 p B2 K4) (hC4 : 0 ≤ l250C4 p d e W)
    (hD0 : 0 < l250D0 p d e f W B2 K4 e1 E21)
    (r1 : 0 ≤ l250row (-1) 0 1 (p * B2) (b * (p + W)) K4 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l250row 1 (-1) 0 p W 0 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l250row 0 (-1) 1 0 (-e1) (-E21) g00 g11 g22 g01 g02 g12)
    (r4 : 0 ≤ l250row (d - 1) e f p 0 W g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  unfold l250B1 at hB1
  unfold l250C4 at hC4
  have hm3 : 0 ≤ K4 * ((d + e - 1) * p - (d - 1) * W) + f * W * (p * B2 - K4) :=
    add_nonneg (mul_nonneg hK4.le hC4) (mul_pos (mul_pos hf hW) hB1).le
  have key : W * (E21 * (e * p * B2 - (d - 1) * b * (p + W))) =
      e1 * (K4 * ((d + e - 1) * p - (d - 1) * W) + f * W * (p * B2 - K4))
        + l250D0 p d e f W B2 K4 e1 E21 := by
    subst hK
    simp only [l250D0, l250A1, l250A4, l250C4, l250B1]
    ring
  have hm2 : 0 ≤ E21 * (e * p * B2 - (d - 1) * b * (p + W)) := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hW h, mul_nonneg he1.le hm3]
  have e00 : -(p * B2) * (E21 * ((d + e - 1) * p - (d - 1) * W)) +
      p * (E21 * (e * p * B2 - (d - 1) * b * (p + W))) + p * (d - 1) * (E21 * (p * B2 - K4)) = 0 := by
    subst hK; ring
  have e22 : K4 * (E21 * ((d + e - 1) * p - (d - 1) * W)) -
      E21 * (K4 * ((d + e - 1) * p - (d - 1) * W) + f * W * (p * B2 - K4)) +
      f * W * (E21 * (p * B2 - K4)) = 0 := by ring
  have e11 : -W * (E21 * (e * p * B2 - (d - 1) * b * (p + W))) +
      e1 * (K4 * ((d + e - 1) * p - (d - 1) * W) + f * W * (p * B2 - K4)) =
      -l250D0 p d e f W B2 K4 e1 E21 := by linarith [key]
  refine core250 p b d e f W B2 K4 e1 E21 (E21 * ((d + e - 1) * p - (d - 1) * W))
    (E21 * (e * p * B2 - (d - 1) * b * (p + W)))
    (K4 * ((d + e - 1) * p - (d - 1) * W) + f * W * (p * B2 - K4)) (E21 * (p * B2 - K4))
    g00 g11 g22 g01 g02 g12 hp hW hds hK (mul_nonneg hE.le hC4) hm2 hm3 (mul_pos hE hB1).le
    ?_ ?_ ?_ ?_ ?_ ?_ r1 r2 r3 r4 p00 p11 p22 o01 o02 o12
  · exact e00.le
  · linarith
  · exact e22.le
  · linarith
  · subst hK; apply le_of_eq; ring
  · have : (p * B2 - K4) * (E21 * ((d + e - 1) * p - (d - 1) * W)) +
        ((d - 1) * W + f * p) * (E21 * (p * B2 - K4)) =
        E21 * (p * B2 - K4) * (d + e + f - 1) * p := by ring
    rw [this]
    exact (mul_pos (mul_pos (mul_pos hE hB1) hds) hp).le

theorem v2b250 (p b d e f W B2 K4 e1 E21 g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hf : 0 < f) (hW : 0 < W) (he1 : 0 < e1) (hE : 0 < E21)
    (hds : 0 < d + e + f - 1) (hK : K4 = B2 * W - b * (p + W)) (hK4 : 0 < K4)
    (hB1 : l250B1 p B2 K4 < 0) (hB4 : 0 ≤ l250B4 p d f W)
    (hD2 : l250D2 p d f W B2 K4 e1 E21 < 0)
    (r1 : 0 ≤ l250row (-1) 0 1 (p * B2) (b * (p + W)) K4 g00 g11 g22 g01 g02 g12)
    (r2 : 0 ≤ l250row 1 (-1) 0 p W 0 g00 g11 g22 g01 g02 g12)
    (r3 : 0 ≤ l250row 0 (-1) 1 0 (-e1) (-E21) g00 g11 g22 g01 g02 g12)
    (r4 : 0 ≤ l250row (d - 1) e f p 0 W g00 g11 g22 g01 g02 g12)
    (p00 : 0 < g00) (p11 : 0 < g11) (p22 : 0 < g22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0) : False := by
  unfold l250B1 at hB1
  unfold l250B4 at hB4
  have hm3 : 0 ≤ K4 * ((d - 1) * W + f * p) - W * f * (p * B2 - K4) :=
    by nlinarith [mul_nonneg hK4.le hB4, mul_pos (mul_pos hW hf) (neg_pos.2 hB1)]
  have key : W * (E21 * ((d - 1) * (p * B2 + b * (p + W)) + f * p * B2)) =
      e1 * (K4 * ((d - 1) * W + f * p) - W * f * (p * B2 - K4))
        - l250D2 p d f W B2 K4 e1 E21 := by
    subst hK
    simp only [l250D2, l250A1, l250A4, l250B4, l250B1]
    ring
  have hm2 : 0 ≤ E21 * ((d - 1) * (p * B2 + b * (p + W)) + f * p * B2) := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hW h, mul_nonneg he1.le hm3]
  have e00 : -(p * B2) * (E21 * ((d - 1) * W + f * p)) +
      p * (E21 * ((d - 1) * (p * B2 + b * (p + W)) + f * p * B2)) +
      p * (d - 1) * (E21 * (-(p * B2 - K4))) = 0 := by subst hK; ring
  have e22 : K4 * (E21 * ((d - 1) * W + f * p)) -
      E21 * (K4 * ((d - 1) * W + f * p) - W * f * (p * B2 - K4)) +
      f * W * (E21 * (-(p * B2 - K4))) = 0 := by ring
  have e11 : -W * (E21 * ((d - 1) * (p * B2 + b * (p + W)) + f * p * B2)) +
      e1 * (K4 * ((d - 1) * W + f * p) - W * f * (p * B2 - K4)) =
      l250D2 p d f W B2 K4 e1 E21 := by linarith [key]
  refine core250 p b d e f W B2 K4 e1 E21 (E21 * ((d - 1) * W + f * p))
    (E21 * ((d - 1) * (p * B2 + b * (p + W)) + f * p * B2))
    (K4 * ((d - 1) * W + f * p) - W * f * (p * B2 - K4)) (E21 * (-(p * B2 - K4)))
    g00 g11 g22 g01 g02 g12 hp hW hds hK (mul_nonneg hE.le hB4) hm2 hm3
    (mul_pos hE (neg_pos.2 hB1)).le
    ?_ ?_ ?_ ?_ ?_ ?_ r1 r2 r3 r4 p00 p11 p22 o01 o02 o12
  · exact e00.le
  · linarith
  · exact e22.le
  · linarith
  · have : (-(b * (p + W))) * (E21 * ((d - 1) * W + f * p)) +
        (W - p) * (E21 * ((d - 1) * (p * B2 + b * (p + W)) + f * p * B2)) +
        e * p * (E21 * (-(p * B2 - K4))) =
        E21 * (-(p * B2 - K4)) * (d + e + f - 1) * p := by subst hK; ring
    rw [this]
    exact (mul_pos (mul_pos (mul_pos hE (neg_pos.2 hB1)) hds) hp).le
  · apply le_of_eq; subst hK; ring


/-! ## Y layer -/

noncomputable def l250W (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 3 1 + Y 3 2 - 1
noncomputable def l250B2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 + Y 4 1 + Y 4 2 - 1
noncomputable def l250K4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem rows250 (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234A
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C2536
    (hA : eD Y 1 < eD Y 2) (hB : Y 4 0 < Y 3 0)
    (hC : -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2)
    (hD : 0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2)
    (hE5 : 0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2)
    -- C0526H
    (hq : Y 3 1 < 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ l250row (-1) 0 1 (Y 3 0 * l250B2 Y) (Y 4 1 * (Y 3 0 + l250W Y)) (l250K4 Y)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l250row 1 (-1) 0 (Y 3 0) (l250W Y) 0
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l250row 0 (-1) 1 0 (-eD Y 1) (-(eD Y 2 - eD Y 1))
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) ∧
    0 ≤ l250row (Y 5 0 - 1) (Y 5 1) (Y 5 2) (Y 3 0) 0 (l250W Y)
        ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 2 2) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) := by
  have hs := gram_symm239 E
  have ra := k06_of_not_rupert H hDel hg E hE hnot
  have rb := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rc := c2536_of_not_rupert H hA hB hC hD hE5 E hE hnot
  have rd := c0526h_of_not_rupert H hq hW hl1 hl2 hl3 E hE hnot
  rw [l250row_eq _ hs] at ra rb rc rd
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert ra using 2 <;> simp [l250B2, l250W, l250K4, H.hY0, H.hY6]
  · convert rb using 2 <;> simp [l250W, H.hY0, H.hY2]
  · convert rc using 2 <;> simp [H.hY2, H.hY6]
  · convert rd using 2 <;> simp [l250W, rho2a, H.hY0]

theorem dsum250 (H : Facts Y s t) : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := by
  have h := H.c6
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at h
  nlinarith [h]

theorem hK250 (Y : Fin 7 → Fin 3 → ℝ) :
    l250K4 Y = l250B2 Y * l250W Y - Y 4 1 * (Y 3 0 + l250W Y) := by
  simp only [l250K4, l250B2, l250W]; ring

/-- Vertex V1b. -/
theorem head_ob1_rupert_A250_V1b {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234A
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C2536
    (hA : eD Y 1 < eD Y 2) (hB : Y 4 0 < Y 3 0)
    (hC : -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2)
    (hD : 0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2)
    (hE5 : 0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2)
    -- C0526H
    (hq : Y 3 1 < 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    -- vertex literals
    (hB1 : 0 < l250B1 (Y 3 0) (l250B2 Y) (l250K4 Y))
    (hC4 : 0 ≤ l250C4 (Y 3 0) (Y 5 0) (Y 5 1) (l250W Y))
    (hD0 : 0 < l250D0 (Y 3 0) (Y 5 0) (Y 5 1) (Y 5 2) (l250W Y) (l250B2 Y) (l250K4 Y)
      (eD Y 1) (eD Y 2 - eD Y 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rc, rd⟩ := rows250 H hDel hg hW hr hAW hLam h31 h35 h45 hA hB hC hD hE5 hq
    hl1 hl2 hl3 E hE hnot
  have hK4 : 0 < l250K4 Y := by unfold l250K4; linarith
  have hds : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := dsum250 H
  exact v1b250 (Y 3 0) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (l250W Y) (l250B2 Y) (l250K4 Y)
    (eD Y 1) (eD Y 2 - eD Y 1) _ _ _ _ _ _ H.p30 H.p52 hW H.e1 (by linarith) hds (hK250 Y) hK4
    hB1 hC4 hD0 ra rb rc rd (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2)
    o01 o02 o12

/-- Vertex V2b. -/
theorem head_ob1_rupert_A250_V2b {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    -- K06
    (hDel : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) * (Y 5 0 + Y 5 1 - 1) -
      ((Y 3 1 + Y 3 2 - 1) * Y 4 1 * Y 5 2 + (Y 4 0 + Y 4 2 - 1) * Y 3 0 * Y 5 2 +
        (Y 5 0 + Y 5 1 - 1) * Y 3 0 * Y 4 1) - 2 * Y 3 0 * Y 4 1 * Y 5 2)
    (hg : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det)
    -- C0234A
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hr : 1 < Y 3 2)
    (hAW : Y 4 1 * Y 3 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1))
    (hLam : 0 < (1 - Y 3 2) * dA2 Y + Y 3 2 * dA6 Y)
    (h31 : 0 < (Y 4 2 - Y 3 2) * Y 3 0 + Y 3 2 * dH4 Y)
    (h35 : 0 < (Y 4 2 - Y 3 2) * dH5 Y + dH4 Y * (Y 3 2 - Y 5 2))
    (h45 : Y 5 2 * (dH0 Y - dH4 Y) < Y 4 2 * (dH0 Y - dH5 Y))
    -- C2536
    (hA : eD Y 1 < eD Y 2) (hB : Y 4 0 < Y 3 0)
    (hC : -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2)
    (hD : 0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2)
    (hE5 : 0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2)
    -- C0526H
    (hq : Y 3 1 < 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    -- vertex literals
    (hB1 : l250B1 (Y 3 0) (l250B2 Y) (l250K4 Y) < 0)
    (hB4 : 0 ≤ l250B4 (Y 3 0) (Y 5 0) (Y 5 2) (l250W Y))
    (hD2 : l250D2 (Y 3 0) (Y 5 0) (Y 5 2) (l250W Y) (l250B2 Y) (l250K4 Y)
      (eD Y 1) (eD Y 2 - eD Y 1) < 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  obtain ⟨ra, rb, rc, rd⟩ := rows250 H hDel hg hW hr hAW hLam h31 h35 h45 hA hB hC hD hE5 hq
    hl1 hl2 hl3 E hE hnot
  have hK4 : 0 < l250K4 Y := by unfold l250K4; linarith
  have hds : 0 < Y 5 0 + Y 5 1 + Y 5 2 - 1 := dsum250 H
  exact v2b250 (Y 3 0) (Y 4 1) (Y 5 0) (Y 5 1) (Y 5 2) (l250W Y) (l250B2 Y) (l250K4 Y)
    (eD Y 1) (eD Y 2 - eD Y 1) _ _ _ _ _ _ H.p30 H.p52 hW H.e1 (by linarith) hds (hK250 Y) hK4
    hB1 hB4 hD2 ra rb rc rd (gram_diag_pos E hE 0) (gram_diag_pos E hE 1) (gram_diag_pos E hE 2)
    o01 o02 o12

end Ylayer

/-! ## Satisfiability -/

noncomputable def l250Y1b : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![355657863373/250000000000, 6517058753/10000000000, 517817291149/500000000000],
    ![183699/200000, 11039/50000, 380037/500000], ![791567/500000, 1541/4000, 5141/1000000], ![0, 0, 1]]

lemma l250_facts_Y1b : Facts l250Y1b (33909/25000) (457169/500000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l250Y1b] <;> norm_num)
  | (simp [l250Y1b, Matrix.det_fin_three]; try norm_num)

/-- Satisfiability of every hypothesis of `head_ob1_rupert_A250_V1b` (Facts, the four rows' hypotheses, the vertex
literals), on a minimal-closer shape. -/
theorem l250_instance_1b :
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
      (eD Y 1 < eD Y 2 ∧ Y 4 0 < Y 3 0 ∧
       -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2 ∧
       0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2 ∧
       0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2) ∧
      (Y 3 1 < 1 ∧ dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0 ∧ 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0 ∧
       0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4) ∧
      (0 < l250B1 (Y 3 0) (l250B2 Y) (l250K4 Y) ∧
       0 ≤ l250C4 (Y 3 0) (Y 5 0) (Y 5 1) (l250W Y) ∧
       0 < l250D0 (Y 3 0) (Y 5 0) (Y 5 1) (Y 5 2) (l250W Y) (l250B2 Y) (l250K4 Y)
        (eD Y 1) (eD Y 2 - eD Y 1)) := by
  refine ⟨l250Y1b, _, _, l250_facts_Y1b, ?_⟩
  simp only [l250Y1b, l250B1, l250C4, l250A1, l250A4, l250D0, l250W, l250B2,
    l250K4, eD, cD6, dA2, dA6, dH0, dH4, dH5, dD, Matrix.det_fin_three]
  norm_num

noncomputable def l250Y2b : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![38610357671/50000000000, 109978844533/200000000000, 326064789749/200000000000],
    ![347237/500000, 118303/1000000, 1151003/1000000], ![1136077/1000000, 277709/1000000, 39943/1000000], ![0, 0, 1]]

lemma l250_facts_Y2b : Facts l250Y2b (273589/200000) (139737/100000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [l250Y2b] <;> norm_num)
  | (simp [l250Y2b, Matrix.det_fin_three]; try norm_num)

/-- Satisfiability of every hypothesis of `head_ob1_rupert_A250_V2b` (Facts, the four rows' hypotheses, the vertex
literals), on a minimal-closer shape. -/
theorem l250_instance_2b :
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
      (eD Y 1 < eD Y 2 ∧ Y 4 0 < Y 3 0 ∧
       -cD6 Y * eD Y 1 < (Y 5 0 + Y 5 1 - 1) * eD Y 2 ∧
       0 < Y 3 0 * eD Y 5 + (Y 5 0 - Y 3 0) * eD Y 2 ∧
       0 < Y 4 0 * eD Y 5 + (Y 5 0 - Y 4 0) * eD Y 2) ∧
      (Y 3 1 < 1 ∧ dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0 ∧ 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0 ∧
       0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4) ∧
      (l250B1 (Y 3 0) (l250B2 Y) (l250K4 Y) < 0 ∧
       0 ≤ l250B4 (Y 3 0) (Y 5 0) (Y 5 2) (l250W Y) ∧
       l250D2 (Y 3 0) (Y 5 0) (Y 5 2) (l250W Y) (l250B2 Y) (l250K4 Y)
        (eD Y 1) (eD Y 2 - eD Y 1) < 0) := by
  refine ⟨l250Y2b, _, _, l250_facts_Y2b, ?_⟩
  simp only [l250Y2b, l250B1, l250B4, l250A1, l250A4, l250D2, l250W, l250B2,
    l250K4, eD, cD6, dA2, dA6, dH0, dH4, dH5, dD, Matrix.det_fin_three]
  norm_num


end Minimality.HeadLeafA250
