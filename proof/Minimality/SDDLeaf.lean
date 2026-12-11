module

public import Minimality.Stieltjes
public import Minimality.SignPatternLeaf

@[expose] public section

set_option autoImplicit false

open Matrix

namespace Minimality.SDDLeaf

/-- bracket sign: `N_aa y^2 - N_ab x y + N_bb x^2 ≤ 0`. -/
theorem bracket_nonpos (Naa Nbb Nab x y : ℝ) (ha : Naa ≤ 0) (hb : Nbb ≤ 0)
    (h : 0 ≤ Nab ∨ Nab ^ 2 ≤ 4 * Naa * Nbb) (hx : 0 < x) (hy : 0 < y) :
    Naa * y ^ 2 - Nab * x * y + Nbb * x ^ 2 ≤ 0 := by
  rcases h with h | h
  · have := mul_nonneg (mul_nonneg h hx.le) hy.le
    nlinarith [mul_nonneg (neg_nonneg.2 ha) (sq_nonneg y), mul_nonneg (neg_nonneg.2 hb) (sq_nonneg x)]
  · by_contra hc
    push Not at hc
    set s := -(Naa * y ^ 2 + Nbb * x ^ 2) with hs
    have s0 : 0 ≤ s := by
      have := mul_nonneg (neg_nonneg.2 ha) (sq_nonneg y)
      have := mul_nonneg (neg_nonneg.2 hb) (sq_nonneg x)
      rw [hs]; nlinarith
    have ht : s < -(Nab * x * y) := by rw [hs]; linarith
    have h1 : s ^ 2 < (Nab * x * y) ^ 2 := by nlinarith
    have h2 : (Nab * x * y) ^ 2 ≤ 4 * Naa * Nbb * (x * y) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h (sq_nonneg (x * y)); nlinarith
    have h3 : 4 * Naa * Nbb * (x * y) ^ 2 ≤ s ^ 2 := by
      rw [hs]; nlinarith [sq_nonneg (Naa * y ^ 2 - Nbb * x ^ 2)]
    linarith

/-- Real-variable core: `d > 0` and `G d = 1` row by row. -/
theorem sdd_core (N00 N11 N22 N01 N02 N12 g00 g11 g22 g01 g02 g12 d0 d1 d2 : ℝ)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0) (htr : N00 + N11 + N22 < 0)
    (c01 : 0 ≤ N01 ∨ N01 ^ 2 ≤ 4 * N00 * N11) (c02 : 0 ≤ N02 ∨ N02 ^ 2 ≤ 4 * N00 * N22)
    (c12 : 0 ≤ N12 ∨ N12 ^ 2 ≤ 4 * N11 * N22)
    (o01 : g01 ≤ 0) (o02 : g02 ≤ 0) (o12 : g12 ≤ 0)
    (p0 : 0 < d0) (p1 : 0 < d1) (p2 : 0 < d2)
    (r0 : g00 * d0 + g01 * d1 + g02 * d2 = 1) (r1 : g01 * d0 + g11 * d1 + g12 * d2 = 1)
    (r2 : g02 * d0 + g12 * d1 + g22 * d2 = 1) :
    N00 * g00 + N11 * g11 + N22 * g22 + N01 * g01 + N02 * g02 + N12 * g12 < 0 := by
  have e0 : g00 = (1 - g01 * d1 - g02 * d2) / d0 := by field_simp; linarith
  have e1 : g11 = (1 - g01 * d0 - g12 * d2) / d1 := by field_simp; linarith
  have e2 : g22 = (1 - g02 * d0 - g12 * d1) / d2 := by field_simp; linarith
  have key : N00 * g00 + N11 * g11 + N22 * g22 + N01 * g01 + N02 * g02 + N12 * g12 =
      N00 / d0 + N11 / d1 + N22 / d2
      + (-g01) / (d0 * d1) * (N00 * d1 ^ 2 - N01 * d0 * d1 + N11 * d0 ^ 2)
      + (-g02) / (d0 * d2) * (N00 * d2 ^ 2 - N02 * d0 * d2 + N22 * d0 ^ 2)
      + (-g12) / (d1 * d2) * (N11 * d2 ^ 2 - N12 * d1 * d2 + N22 * d1 ^ 2) := by
    rw [e0, e1, e2]; field_simp; ring
  rw [key]
  have b01 := bracket_nonpos N00 N11 N01 d0 d1 h00 h11 c01 p0 p1
  have b02 := bracket_nonpos N00 N22 N02 d0 d2 h00 h22 c02 p0 p2
  have b12 := bracket_nonpos N11 N22 N12 d1 d2 h11 h22 c12 p1 p2
  have t01 : (-g01) / (d0 * d1) * (N00 * d1 ^ 2 - N01 * d0 * d1 + N11 * d0 ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity)) b01
  have t02 : (-g02) / (d0 * d2) * (N00 * d2 ^ 2 - N02 * d0 * d2 + N22 * d0 ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity)) b02
  have t12 : (-g12) / (d1 * d2) * (N11 * d2 ^ 2 - N12 * d1 * d2 + N22 * d1 ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity)) b12
  have u0 : N00 / d0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h00 p0.le
  have u1 : N11 / d1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h11 p1.le
  have u2 : N22 / d2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h22 p2.le
  have hneg : N00 / d0 + N11 / d1 + N22 / d2 < 0 := by
    by_cases a : N00 < 0
    · have := div_neg_of_neg_of_pos a p0; linarith
    by_cases b : N11 < 0
    · have := div_neg_of_neg_of_pos b p1; linarith
    have c : N22 < 0 := by linarith
    have := div_neg_of_neg_of_pos c p2; linarith
  linarith

/-- **SDD leaf (value form).** -/
theorem sdd_value (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef)
    (o01 : G 0 1 ≤ 0) (o02 : G 0 2 ≤ 0) (o12 : G 1 2 ≤ 0)
    (N00 N11 N22 N01 N02 N12 : ℝ)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0) (htr : N00 + N11 + N22 < 0)
    (c01 : 0 ≤ N01 ∨ N01 ^ 2 ≤ 4 * N00 * N11) (c02 : 0 ≤ N02 ∨ N02 ^ 2 ≤ 4 * N00 * N22)
    (c12 : 0 ≤ N12 ∨ N12 ^ 2 ≤ 4 * N11 * N22) :
    N00 * G 0 0 + N11 * G 1 1 + N22 * G 2 2 + N01 * G 0 1 + N02 * G 0 2 + N12 * G 1 2 < 0 := by
  have hoff : ∀ i j : Fin 3, i ≠ j → G i j ≤ 0 := by
    intro i j hij
    have s' : ∀ i j, G j i = G i j := fun i j => by
      simpa using hG.isHermitian.apply i j
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first | assumption | (rw [s']; assumption)
  have hpos := Minimality.Stieltjes.stieltjes_inv_mulVec_ones_pos G hG hoff
  have hmul : G *ᵥ (G⁻¹ *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv G hG.det_pos.ne'.isUnit, one_mulVec]
  have s' : ∀ i j, G j i = G i j := fun i j => by
    simpa using hG.isHermitian.apply i j
  have row : ∀ i, ∑ j, G i j * (G⁻¹ *ᵥ fun _ => (1 : ℝ)) j = 1 := fun i => by
    have := congr_fun hmul i
    simpa [mulVec, dotProduct] using this
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  simp only [Fin.sum_univ_three] at r0 r1 r2
  rw [s' 0 1] at r1
  rw [s' 0 2, s' 1 2] at r2
  exact sdd_core N00 N11 N22 N01 N02 N12 _ _ _ _ _ _ _ _ _ h00 h11 h22 htr c01 c02 c12 o01 o02 o12
    (hpos 0) (hpos 1) (hpos 2) r0 r1 r2

/-- **SDD leaf (rows form).** -/
theorem sdd_pattern_leaf {k : ℕ} (R lam : Fin k → ℝ) (hR : ∀ j, 0 ≤ R j) (hl : ∀ j, 0 ≤ lam j)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef)
    (o01 : G 0 1 ≤ 0) (o02 : G 0 2 ≤ 0) (o12 : G 1 2 ≤ 0)
    (N00 N11 N22 N01 N02 N12 : ℝ)
    (hid : ∑ j, lam j * R j =
      N00 * G 0 0 + N11 * G 1 1 + N22 * G 2 2 + N01 * G 0 1 + N02 * G 0 2 + N12 * G 1 2)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0) (htr : N00 + N11 + N22 < 0)
    (c01 : 0 ≤ N01 ∨ N01 ^ 2 ≤ 4 * N00 * N11) (c02 : 0 ≤ N02 ∨ N02 ^ 2 ≤ 4 * N00 * N22)
    (c12 : 0 ≤ N12 ∨ N12 ^ 2 ≤ 4 * N11 * N22) : False := by
  have hsum : 0 ≤ ∑ j, lam j * R j := Finset.sum_nonneg fun j _ => mul_nonneg (hl j) (hR j)
  have := sdd_value G hG o01 o02 o12 N00 N11 N22 N01 N02 N12 h00 h11 h22 htr c01 c02 c12
  linarith

/-- Generalization: the sign-pattern hypotheses (N_ab ≥ 0) give the SDD ones. -/
theorem sdd_of_signPattern {k : ℕ} (R lam : Fin k → ℝ) (hR : ∀ j, 0 ≤ R j) (hl : ∀ j, 0 ≤ lam j)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : G.PosDef)
    (o01 : G 0 1 ≤ 0) (o02 : G 0 2 ≤ 0) (o12 : G 1 2 ≤ 0)
    (N00 N11 N22 N01 N02 N12 : ℝ)
    (hid : ∑ j, lam j * R j =
      N00 * G 0 0 + N11 * G 1 1 + N22 * G 2 2 + N01 * G 0 1 + N02 * G 0 2 + N12 * G 1 2)
    (h00 : N00 ≤ 0) (h11 : N11 ≤ 0) (h22 : N22 ≤ 0)
    (h01 : 0 ≤ N01) (h02 : 0 ≤ N02) (h12 : 0 ≤ N12) (htr : N00 + N11 + N22 < 0) : False :=
  sdd_pattern_leaf R lam hR hl G hG o01 o02 o12 N00 N11 N22 N01 N02 N12 hid h00 h11 h22 htr
    (Or.inl h01) (Or.inl h02) (Or.inl h12)

/-! Non-vacuity. -/

/-- OB1 matrix g_aa = 1, g_ab = -2/5. -/
noncomputable def G0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2/5, -2/5; -2/5, 1, -2/5; -2/5, -2/5, 1]

theorem G0_posDef : G0.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G0, conjTranspose_apply]
  · intro x hx
    have : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
    have hp : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rcases this with h | h | h
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (x 1), sq_nonneg (x 0)]
    simp [G0, dotProduct, mulVec, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

/-- Instance: N_aa = -1, N_ab = -2 (equality in the discriminant), G0 satisfies all hypotheses;
value = -3 + 6 * 2/5 = -3/5 < 0. -/
example : (-1 : ℝ) * G0 0 0 + (-1) * G0 1 1 + (-1) * G0 2 2 + (-2) * G0 0 1 + (-2) * G0 0 2
    + (-2) * G0 1 2 < 0 ∧ G0.PosDef := by
  refine ⟨?_, G0_posDef⟩
  have := sdd_value G0 G0_posDef (by simp [G0]; norm_num) (by simp [G0]; norm_num)
    (by simp [G0]; norm_num) (-1) (-1) (-1) (-2) (-2) (-2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inr (by norm_num)) (Or.inr (by norm_num))
    (Or.inr (by norm_num))
  exact this

/-- PD matters: g_aa = 1, g_ab = -9/10 (2x2 minors positive, 3x3 det = 1 - 3*.81 - 2*.729 < 0)
gives a positive value. Polynomial only. -/
example : (-1 : ℝ) * 1 + (-1) * 1 + (-1) * 1 + (-2) * (-9/10) + (-2) * (-9/10) + (-2) * (-9/10) > 0 := by
  norm_num
example : (0 : ℝ) < 1 * 1 - (9/10) ^ 2 ∧
    1 * (1 * 1 - (-9/10) * (-9/10)) - (-9/10) * ((-9/10) * 1 - (-9/10) * (-9/10))
      + (-9/10) * ((-9/10) * (-9/10) - 1 * (-9/10)) < 0 := by norm_num

end Minimality.SDDLeaf

