module

public import Minimality.HeadRowsC0234

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace Minimality.HeadOB1Leaf

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadRowsC0234

/-- pure algebra (1A): kills G00. a = x4_0, b = x4_1, c = x4_2, (p,q,r) = x3, A4 = a+c-1, W = q+r-1 -/
lemma coreA (a b c p q r g00 g11 g01 g02 g12 : ℝ)
    (hRa : 0 ≤ p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
    (hRb : 0 ≤ (a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
    (hA4 : 0 < a + c - 1) (hp : 0 < p) (hb : 0 < b) (hap : p < a) (hrc : c ≤ r)
    (hD : 0 < (a + c - 1) * (q + r - 1) * (a - p) - b * p * (q - b))
    (h1 : 0 ≤ (a + c - 1) * (a - p) * ((q + r - 1) - p)
      + p * ((a + c - 1) * (q - b) - b * (a - p)))
    (n01 : g01 ≤ 0) (n02 : g02 ≤ 0) (n12 : g12 ≤ 0) (hg11 : 0 < g11) : False := by
  have id : (a + c - 1) * (a - p) * (p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
      + p * ((a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
      + ((a + c - 1) * (a - p) * ((q + r - 1) - p)
      + p * ((a + c - 1) * (q - b) - b * (a - p))) * (-g01)
      + p * (a + c - 1) * (r - c) * (-g02) + p * b * (r - c) * (-g12)
      = -((a + c - 1) * (q + r - 1) * (a - p) - b * p * (q - b)) * g11 := by ring
  have t1 : 0 ≤ (a + c - 1) * (a - p) * (p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11) :=
    mul_nonneg (mul_pos hA4 (sub_pos.2 hap)).le hRa
  have t2 := mul_nonneg hp.le hRb
  have t3 := mul_nonneg h1 (neg_nonneg.2 n01)
  have t4 := mul_nonneg (mul_nonneg (mul_nonneg hp.le hA4.le) (sub_nonneg.2 hrc)) (neg_nonneg.2 n02)
  have t5 := mul_nonneg (mul_nonneg (mul_nonneg hp.le hb.le) (sub_nonneg.2 hrc)) (neg_nonneg.2 n12)
  nlinarith [mul_pos hD hg11]

/-- (1B): kills G11. needs q >= b. -/
lemma coreB (a b c p q r g00 g11 g01 g02 g12 : ℝ)
    (hRa : 0 ≤ p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
    (hRb : 0 ≤ (a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
    (hA4 : 0 < a + c - 1) (hW : 0 < q + r - 1) (hb : 0 < b) (hqb : b ≤ q) (hrc : c ≤ r)
    (hD : 0 < (a + c - 1) * (q + r - 1) * (a - p) - b * p * (q - b))
    (h2 : 0 ≤ b * (q - b) * ((q + r - 1) - p)
      + (q + r - 1) * ((a + c - 1) * (q - b) - b * (a - p)))
    (n01 : g01 ≤ 0) (n02 : g02 ≤ 0) (n12 : g12 ≤ 0) (hg00 : 0 < g00) : False := by
  have id : b * (q - b) * (p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
      + (q + r - 1) * ((a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
      + (b * (q - b) * ((q + r - 1) - p)
      + (q + r - 1) * ((a + c - 1) * (q - b) - b * (a - p))) * (-g01)
      + (q + r - 1) * (a + c - 1) * (r - c) * (-g02) + (q + r - 1) * b * (r - c) * (-g12)
      = -((a + c - 1) * (q + r - 1) * (a - p) - b * p * (q - b)) * g00 := by ring
  have t1 := mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hqb)) hRa
  have t2 := mul_nonneg hW.le hRb
  have t3 := mul_nonneg h2 (neg_nonneg.2 n01)
  have t4 := mul_nonneg (mul_nonneg (mul_nonneg hW.le hA4.le) (sub_nonneg.2 hrc)) (neg_nonneg.2 n02)
  have t5 := mul_nonneg (mul_nonneg (mul_nonneg hW.le hb.le) (sub_nonneg.2 hrc)) (neg_nonneg.2 n12)
  nlinarith [mul_pos hD hg00]

/-- (1C): both h1, h2 < 0 allowed. t in [b(q-b)/W, A4(a-p)/p] given as parameter with
 c0 = A4(a-p) - t p >= 0, c1 = t W - b(q-b) >= 0, h(t) = t(W-p)+A4(q-b)-b(a-p), and either
 h t >= 0 or 4 c0 c1 >= h^2 (with PD G01^2 < G00 G11, c0 c1 > 0 ... ) -/
lemma coreC (a b c p q r g00 g11 g01 g02 g12 t : ℝ)
    (hRa : 0 ≤ p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
    (hRb : 0 ≤ (a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
    (hA4 : 0 < a + c - 1) (hb : 0 < b) (hrc : c ≤ r) (ht : 0 ≤ t)
    (c0 : 0 ≤ (a + c - 1) * (a - p) - t * p) (c1 : 0 ≤ t * (q + r - 1) - b * (q - b))
    (hc : 0 < ((a + c - 1) * (a - p) - t * p) * g00 + (t * (q + r - 1) - b * (q - b)) * g11 
        - (t * ((q + r - 1) - p) + (a + c - 1) * (q - b) - b * (a - p)) * g01 ∨
      (0 ≤ t * ((q + r - 1) - p) + (a + c - 1) * (q - b) - b * (a - p) ∧
       0 < ((a + c - 1) * (a - p) - t * p) * g00 + (t * (q + r - 1) - b * (q - b)) * g11))
    (n01 : g01 ≤ 0) (n02 : g02 ≤ 0) (n12 : g12 ≤ 0) : False := by
  have id : t * (p * g00 + ((q + r - 1) - p) * g01 - (q + r - 1) * g11)
      + ((a + c - 1) * (p - a) * g00 + ((a + c - 1) * (q - b) + b * (p - a)) * g01
      + b * (q - b) * g11 + (a + c - 1) * (r - c) * g02 + b * (r - c) * g12)
      + (a + c - 1) * (r - c) * (-g02) + b * (r - c) * (-g12)
      = -(((a + c - 1) * (a - p) - t * p) * g00 + (t * (q + r - 1) - b * (q - b)) * g11
        - (t * ((q + r - 1) - p) + (a + c - 1) * (q - b) - b * (a - p)) * g01) := by ring
  have t1 := mul_nonneg ht hRa
  have t4 := mul_nonneg (mul_nonneg hA4.le (sub_nonneg.2 hrc)) (neg_nonneg.2 n02)
  have t5 := mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hrc)) (neg_nonneg.2 n12)
  rcases hc with hc | ⟨hh, hd⟩
  · nlinarith
  · nlinarith [mul_nonneg hh (neg_nonneg.2 n01)]



lemma posQ (c0 c1 h g00 g11 g01 : ℝ) (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (hh : h ^ 2 ≤ 4 * c0 * c1)
    (hpd : g01 ^ 2 < g00 * g11) (hg0 : 0 < g00) (hg1 : 0 < g11) (hc : 0 < c0 ∨ 0 < c1) :
    0 < c0 * g00 + c1 * g11 - h * g01 := by
  by_contra hn
  push Not at hn
  have hS : 0 < c0 * g00 + c1 * g11 := by
    rcases hc with hc | hc <;> nlinarith [mul_pos hc hg0, mul_pos hc hg1, mul_nonneg h0 hg0.le, mul_nonneg h1 hg1.le]
  have hS2 : 4 * c0 * c1 * (g00 * g11) ≤ (c0 * g00 + c1 * g11) ^ 2 := by
    nlinarith [sq_nonneg (c0 * g00 - c1 * g11)]
  have h3 : h ^ 2 * (g00 * g11) ≤ (c0 * g00 + c1 * g11) ^ 2 := by
    nlinarith [mul_pos hg0 hg1]
  have h4 : (c0 * g00 + c1 * g11) ^ 2 ≤ (h * g01) ^ 2 := by
    nlinarith
  have h5 : h ^ 2 * (g00 * g11 - g01 ^ 2) ≤ 0 := by nlinarith
  have h6 : h = 0 := by
    by_contra hne
    have : 0 < h ^ 2 := by positivity
    nlinarith [mul_pos this (sub_pos.2 hpd)]
  subst h6
  nlinarith



section wrap
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

lemma gram_symm239 (E : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : (Eᵀ * E) i j = (Eᵀ * E) j i := by
  simp [Matrix.mul_apply, mul_comm]

lemma gram_diag_pos (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) (i : Fin 3) :
    0 < (Eᵀ * E) i i := by
  by_contra hn
  push Not at hn
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hn
  have e0 : E 0 i = 0 := by nlinarith [sq_nonneg (E 0 i), sq_nonneg (E 1 i), sq_nonneg (E 2 i)]
  have e1 : E 1 i = 0 := by nlinarith [sq_nonneg (E 0 i), sq_nonneg (E 1 i), sq_nonneg (E 2 i)]
  have e2 : E 2 i = 0 := by nlinarith [sq_nonneg (E 0 i), sq_nonneg (E 1 i), sq_nonneg (E 2 i)]
  rw [Matrix.det_fin_three] at hE
  fin_cases i <;> simp [e0, e1, e2] at hE ⊢ <;> simp_all

lemma rowa_eq (H : Facts Y s t) (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) :
    (G *ᵥ (Y 0 - Y 2)) ⬝ᵥ ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0] =
      Y 3 0 * G 0 0 + ((Y 3 1 + Y 3 2 - 1) - Y 3 0) * G 0 1 - (Y 3 1 + Y 3 2 - 1) * G 1 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, H.hY0, H.hY2, hs 1 0]
  ring

lemma rowb_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i) :
    (G *ᵥ (Y 3 - Y 4)) ⬝ᵥ ![Y 4 0 + Y 4 2 - 1, Y 4 1, 0] =
      (Y 4 0 + Y 4 2 - 1) * (Y 3 0 - Y 4 0) * G 0 0
      + ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) + Y 4 1 * (Y 3 0 - Y 4 0)) * G 0 1
      + Y 4 1 * (Y 3 1 - Y 4 1) * G 1 1 + (Y 4 0 + Y 4 2 - 1) * (Y 3 2 - Y 4 2) * G 0 2
      + Y 4 1 * (Y 3 2 - Y 4 2) * G 1 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
  ring

/-- Head leaf: rows c0234a, c0234b + OB1 signs.  Case (1A) or (1B). -/
theorem head_ob1_rupert (H : Facts Y s t)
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
    (hcase : (0 ≤ (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * ((Y 3 1 + Y 3 2 - 1) - Y 3 0)
        + Y 3 0 * ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0)) ∧
        Y 3 0 < Y 4 0) ∨
      (0 ≤ Y 4 1 * (Y 3 1 - Y 4 1) * ((Y 3 1 + Y 3 2 - 1) - Y 3 0)
        + (Y 3 1 + Y 3 2 - 1) * ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0)) ∧
        Y 4 1 ≤ Y 3 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rb := c0234b_of_not_rupert H hA4 hc hAW h42 h52 h41 E hE hnot
  have hs := gram_symm239 E
  rw [rowa_eq H _ hs] at ra
  rw [rowb_eq _ hs] at rb
  have hp := H.p30
  have hb := H.p41
  rcases hcase with ⟨h1, hap⟩ | ⟨h2, hqb⟩
  · exact coreA _ _ _ _ _ _ _ _ _ _ _ ra rb hA4 hp hb hap hrc hD h1 o01 o02 o12
      (gram_diag_pos E hE 1)
  · exact coreB _ _ _ _ _ _ _ _ _ _ _ ra rb hA4 hW hb hqb hrc hD h2 o01 o02 o12
      (gram_diag_pos E hE 0)

end wrap



lemma extra_ex :
    Yex 4 2 ≤ Yex 3 2 ∧
    0 < (Yex 4 0 + Yex 4 2 - 1) * (Yex 3 1 + Yex 3 2 - 1) * (Yex 4 0 - Yex 3 0)
      - Yex 4 1 * Yex 3 0 * (Yex 3 1 - Yex 4 1) ∧
    (0 ≤ (Yex 4 0 + Yex 4 2 - 1) * (Yex 4 0 - Yex 3 0) * ((Yex 3 1 + Yex 3 2 - 1) - Yex 3 0)
        + Yex 3 0 * ((Yex 4 0 + Yex 4 2 - 1) * (Yex 3 1 - Yex 4 1) - Yex 4 1 * (Yex 4 0 - Yex 3 0)) ∧
        Yex 3 0 < Yex 4 0) ∧
    (0 ≤ Yex 4 1 * (Yex 3 1 - Yex 4 1) * ((Yex 3 1 + Yex 3 2 - 1) - Yex 3 0)
        + (Yex 3 1 + Yex 3 2 - 1) * ((Yex 4 0 + Yex 4 2 - 1) * (Yex 3 1 - Yex 4 1)
          - Yex 4 1 * (Yex 4 0 - Yex 3 0)) ∧ Yex 4 1 ≤ Yex 3 1) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Yex] <;> norm_num

/-- instance: all hypotheses hold at the exact head point with E = 1 (OB1 trivially: Gram = 1). -/
example : IsRupert ((Finset.univ.image Yex).image (emb (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hyps3_ex
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hyps4_ex
  obtain ⟨c1, c2, c3, c4⟩ := extra_ex
  exact head_ob1_rupert facts_ex a1 a2 a3 a4 a5 a6 a7 b1 b2 b4 b5 b6 c1 c2 (Or.inl c3)
    1 (by simp) (by simp) (by simp) (by simp)

end Minimality.HeadOB1Leaf
