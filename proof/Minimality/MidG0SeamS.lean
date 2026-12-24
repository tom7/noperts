module

public import MathlibSubset
public import Minimality.MidG0SeamR

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamS

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4

/-- S1 (pure algebra on Gram entries). -/
private theorem s1_false (G00 G01 G02 G12 G22 d e f : ℝ) (h0 : 0 < G00) (h2 : 0 < G22) (o : G02 ≤ 0)
    (he : 0 < e) (hf : 0 < f) (hd : d ≤ 1)
    (ha56 : (d - 1) * (G02 - G00) + e * (G12 - G01) + f * (G22 - G02) ≤ 0)
    (h21 : G01 - G12 ≤ 0) : False := by
  have a : 0 ≤ (1 - d) * (G00 - G02) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ e * (G12 - G01) := mul_nonneg he.le (by linarith)
  have c : 0 < f * (G22 - G02) := mul_pos hf (by linarith)
  nlinarith

/-- S2 (pure algebra on Gram entries). -/
private theorem s2_false (G00 G01 G02 G12 G22 a b c p q r : ℝ) (h0 : 0 < G00) (h2 : 0 < G22)
    (o : G02 ≤ 0) (hp : p ≤ a) (hq : b ≤ q) (hr : c ≤ r)
    (hs : p < a ∨ c < r)
    (h43 : (a - p) * (G00 - G02) + (b - q) * (G01 - G12) + (c - r) * (G02 - G22) ≤ 0)
    (h21 : G01 - G12 ≤ 0) : False := by
  have A : 0 ≤ (a - p) * (G00 - G02) := mul_nonneg (by linarith) (by linarith)
  have B : 0 ≤ (b - q) * (G01 - G12) := mul_nonneg_of_nonpos_of_nonpos (by linarith) h21
  have C : 0 ≤ (c - r) * (G02 - G22) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  rcases hs with h | h
  · have : 0 < (a - p) * (G00 - G02) := mul_pos (by linarith) (by linarith)
    linarith
  · have : 0 < (c - r) * (G02 - G22) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith

theorem frame_decomp209 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i : Fin 7) :
    x i - x 1 = frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
  have h := frame_eq x 1 0 2 6 hE i
  have : x i - x 1 = emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) := by
    rw [sub_eq_iff_eq_add']; exact h
  rw [this]
  ext j
  simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem frameE_det_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]; exact T.det_ne

/-- Inner product of two frame combinations. -/
private theorem inner_comb (w0 w1 w2 : ℝ³) (a b c a' b' c' : ℝ) :
    ⟪a • w0 + b • w1 + c • w2, a' • w0 + b' • w1 + c' • w2⟫ =
      a * a' * ⟪w0, w0⟫ + (a * b' + b * a') * ⟪w0, w1⟫ + (a * c' + c * a') * ⟪w0, w2⟫
      + b * b' * ⟪w1, w1⟫ + (b * c' + c * b') * ⟪w1, w2⟫ + c * c' * ⟪w2, w2⟫ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm w1 w0, real_inner_comm w2 w0, real_inner_comm w2 w1]
  simp only [RCLike.conj_to_real]
  ring

/-- `MidG0SeamR6` with `1 < a5` and not the S2 shape condition. -/
def MidG0SeamR6' : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
  ⟪F.N 6, x 6 - x 0⟫ ≤ 0 → 0 ≤ ⟪F.N 4, x 5 - x 2⟫ →
  ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 → ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
  ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ → ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫ →
  ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫ →
  ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫ →
  1 < frameY x 1 0 2 6 5 0 →
  ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)) →
  HasInwardMotion (univ.image x)

/-- Shared setup: the Gram entries and the h-expansions. -/
private theorem setup {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x) :
    let Y := frameY x 1 0 2 6
    let G00 := ⟪x 0 - x 1, x 0 - x 1⟫
    let G01 := ⟪x 0 - x 1, x 2 - x 1⟫
    let G02 := ⟪x 0 - x 1, x 6 - x 1⟫
    let G12 := ⟪x 2 - x 1, x 6 - x 1⟫
    let G22 := ⟪x 6 - x 1, x 6 - x 1⟫
    0 < G00 ∧ 0 < G22 ∧ G02 ≤ 0 ∧ 0 < Y 5 1 ∧ 0 < Y 5 2 ∧
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → G01 - G12 ≤ 0) ∧
    (⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
      (Y 5 0 - 1) * (G02 - G00) + Y 5 1 * (G12 - G01) + Y 5 2 * (G22 - G02) ≤ 0) ∧
    (⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫ →
      (Y 4 0 - Y 3 0) * (G00 - G02) + (Y 4 1 - Y 3 1) * (G01 - G12)
        + (Y 4 2 - Y 3 2) * (G02 - G22) ≤ 0) := by
  intro Y G00 G01 G02 G12 G22
  have hE := frameE_det_ne F
  have hx := EdgeViewLink.inj_of_fac24 F
  have d : ∀ i, x i - x 1 = Y i 0 • (x 0 - x 1) + Y i 1 • (x 2 - x 1) + Y i 2 • (x 6 - x 1) :=
    fun i => frame_decomp209 hE i
  have n01 : x 0 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  have n61 : x 6 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := hx h; exact absurd this (by decide))
  have g00 : 0 < G00 := real_inner_self_pos.2 n01
  have g22 : 0 < G22 := real_inner_self_pos.2 n61
  have g02 : G02 ≤ 0 := hO.2.1
  refine ⟨g00, g22, g02, coord_pos_1 F 5 (by decide), coord_pos_0 F 5 (by decide), ?_, ?_, ?_⟩
  · intro h
    have e1 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    have : ⟪x 2 - x 1, x 0 - x 6⟫ ≤ 0 := by
      rw [inner_sub_left]; linarith
    rw [e1, inner_sub_right] at this
    have c : ⟪x 2 - x 1, x 0 - x 1⟫ = G01 := real_inner_comm _ _
    linarith
  · intro h
    have e1 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
    rw [e1, e2, d 5] at h
    have q := inner_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (Y 5 0 - 1) (Y 5 1) (Y 5 2) (-1) 0 1
    have e3 : (Y 5 0 • (x 0 - x 1) + Y 5 1 • (x 2 - x 1) + Y 5 2 • (x 6 - x 1)) - (x 0 - x 1)
        = (Y 5 0 - 1) • (x 0 - x 1) + Y 5 1 • (x 2 - x 1) + Y 5 2 • (x 6 - x 1) := by
      ext j; simp; ring
    have e4 : (x 6 - x 1) - (x 0 - x 1) = (-1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1)
        + (1:ℝ) • (x 6 - x 1) := by ext j; simp
    rw [e3, e4, q] at h
    have c01 : ⟪x 2 - x 1, x 0 - x 1⟫ = G01 := real_inner_comm _ _
    have c02 : ⟪x 6 - x 1, x 0 - x 1⟫ = G02 := real_inner_comm _ _
    have c12 : ⟪x 6 - x 1, x 2 - x 1⟫ = G12 := real_inner_comm _ _
    nlinarith [h]
  · intro h
    have e1 : x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) := by abel
    have e0 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    have h' : ⟪x 4 - x 3, x 0 - x 6⟫ ≤ 0 := by
      rw [inner_sub_left]; linarith
    rw [e1, e0, d 4, d 3] at h'
    have q := inner_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (Y 4 0 - Y 3 0) (Y 4 1 - Y 3 1)
      (Y 4 2 - Y 3 2) 1 0 (-1)
    have e3 : (Y 4 0 • (x 0 - x 1) + Y 4 1 • (x 2 - x 1) + Y 4 2 • (x 6 - x 1)) -
        (Y 3 0 • (x 0 - x 1) + Y 3 1 • (x 2 - x 1) + Y 3 2 • (x 6 - x 1))
        = (Y 4 0 - Y 3 0) • (x 0 - x 1) + (Y 4 1 - Y 3 1) • (x 2 - x 1)
          + (Y 4 2 - Y 3 2) • (x 6 - x 1) := by ext j; simp; ring
    have e4 : (x 0 - x 1) - (x 6 - x 1) = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1)
        + (-1:ℝ) • (x 6 - x 1) := by ext j; simp
    rw [e3, e4, q] at h'
    have c01 : ⟪x 2 - x 1, x 0 - x 1⟫ = G01 := real_inner_comm _ _
    have c02 : ⟪x 6 - x 1, x 0 - x 1⟫ = G02 := real_inner_comm _ _
    have c12 : ⟪x 6 - x 1, x 2 - x 1⟫ = G12 := real_inner_comm _ _
    nlinarith [h']


theorem midG0SeamR6_of_S (o : MidG0SeamR6') : MidG0SeamR.MidG0SeamR6 := by
  intro x F s t hM hg h5 h60 hN6 hN4 ha5 ha56 h30 h40 h21 h43 h40'
  obtain ⟨⟨hO, _⟩, _⟩ := id hM
  obtain ⟨g00, g22, g02, he, hf, k21, k56, k43⟩ := setup F hO
  by_cases h1 : 1 < frameY x 1 0 2 6 5 0
  swap
  · exact (s1_false _ _ _ _ _ _ _ _ g00 g22 g02 he hf (not_lt.1 h1) (k56 ha56) (k21 h21)).elim
  by_cases hS : (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))
  · obtain ⟨hp, hq, hr, hs⟩ := hS
    exact (s2_false _ _ _ _ _ _ _ _ _ _ _ g00 g22 g02 hp hq hr hs (k43 h43) (k21 h21)).elim
  · exact o x F s t hM hg h5 h60 hN6 hN4 ha5 ha56 h30 h40 h21 h43 h40' h1 hS

end Minimality.MidG0SeamS
