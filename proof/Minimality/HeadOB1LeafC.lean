module

public import Minimality.HeadOB1Leaf

@[expose] public section

set_option autoImplicit false

namespace Minimality.HeadOB1LeafC

open scoped Matrix
open Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.HeadRowsC0234 Minimality.HeadOB1Leaf

lemma gram_det01_pos (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    ((Eᵀ * E) 0 1) ^ 2 < (Eᵀ * E) 0 0 * (Eᵀ * E) 1 1 := by
  by_contra hn
  push Not at hn
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hn
  have hlag :
      (E 0 0 * E 0 0 + E 1 0 * E 1 0 + E 2 0 * E 2 0) *
        (E 0 1 * E 0 1 + E 1 1 * E 1 1 + E 2 1 * E 2 1) -
      (E 0 0 * E 0 1 + E 1 0 * E 1 1 + E 2 0 * E 2 1) ^ 2 =
      (E 0 0 * E 1 1 - E 1 0 * E 0 1) ^ 2 +
      (E 0 0 * E 2 1 - E 2 0 * E 0 1) ^ 2 +
      (E 1 0 * E 2 1 - E 2 0 * E 1 1) ^ 2 := by ring
  have m01 : E 0 0 * E 1 1 - E 1 0 * E 0 1 = 0 := by
    nlinarith [sq_nonneg (E 0 0 * E 1 1 - E 1 0 * E 0 1),
               sq_nonneg (E 0 0 * E 2 1 - E 2 0 * E 0 1),
               sq_nonneg (E 1 0 * E 2 1 - E 2 0 * E 1 1)]
  have m02 : E 0 0 * E 2 1 - E 2 0 * E 0 1 = 0 := by
    nlinarith [sq_nonneg (E 0 0 * E 1 1 - E 1 0 * E 0 1),
               sq_nonneg (E 0 0 * E 2 1 - E 2 0 * E 0 1),
               sq_nonneg (E 1 0 * E 2 1 - E 2 0 * E 1 1)]
  have m12 : E 1 0 * E 2 1 - E 2 0 * E 1 1 = 0 := by
    nlinarith [sq_nonneg (E 0 0 * E 1 1 - E 1 0 * E 0 1),
               sq_nonneg (E 0 0 * E 2 1 - E 2 0 * E 0 1),
               sq_nonneg (E 1 0 * E 2 1 - E 2 0 * E 1 1)]
  have hdet0 : E.det = 0 := by
    rw [Matrix.det_fin_three]
    linear_combination E 2 2 * m01 - E 1 2 * m02 + E 0 2 * m12
  linarith

section wrap
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

/-- Head leaf (1C): wires `coreC` and `posQ` into an `IsRupert` theorem using PD of `Eᵀ * E`. -/
theorem head_ob1_rupert_C (H : Facts Y s t)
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
    (hC : ∃ u : ℝ, 0 ≤ u ∧
      0 ≤ (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) - u * Y 3 0 ∧
      0 ≤ u * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * (Y 3 1 - Y 4 1) ∧
      (0 < (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) - u * Y 3 0 ∨
       0 < u * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * (Y 3 1 - Y 4 1)) ∧
      (0 ≤ u * ((Y 3 1 + Y 3 2 - 1) - Y 3 0) + (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1)
          - Y 4 1 * (Y 4 0 - Y 3 0) ∨
       (u * ((Y 3 1 + Y 3 2 - 1) - Y 3 0) + (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1)
          - Y 4 1 * (Y 4 0 - Y 3 0)) ^ 2 ≤
         4 * ((Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) - u * Y 3 0) *
             (u * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * (Y 3 1 - Y 4 1))))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  by_contra hnot
  have ra := c0234a_of_not_rupert H hW hr hAW hLam h31 h35 h45 E hE hnot
  have rb := c0234b_of_not_rupert H hA4 hc hAW h42 h52 h41 E hE hnot
  have hs := gram_symm239 E
  rw [rowa_eq H _ hs] at ra
  rw [rowb_eq _ hs] at rb
  obtain ⟨u, hu0, hc0, hc1, hpos, hquad⟩ := hC
  have hg0 := gram_diag_pos E hE 0
  have hg1 := gram_diag_pos E hE 1
  have hpd := gram_det01_pos E hE
  have hcases :
      0 < ((Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) - u * Y 3 0) * (Eᵀ * E) 0 0 +
          (u * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * (Y 3 1 - Y 4 1)) * (Eᵀ * E) 1 1 -
          (u * ((Y 3 1 + Y 3 2 - 1) - Y 3 0) + (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) -
            Y 4 1 * (Y 4 0 - Y 3 0)) * (Eᵀ * E) 0 1 ∨
      (0 ≤ u * ((Y 3 1 + Y 3 2 - 1) - Y 3 0) + (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) -
          Y 4 1 * (Y 4 0 - Y 3 0) ∧
       0 < ((Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) - u * Y 3 0) * (Eᵀ * E) 0 0 +
          (u * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * (Y 3 1 - Y 4 1)) * (Eᵀ * E) 1 1) := by
    rcases hquad with hh | hh
    · right
      refine ⟨hh, ?_⟩
      rcases hpos with hp | hp <;>
        nlinarith [mul_pos hp hg0, mul_pos hp hg1, mul_nonneg hc0 hg0.le, mul_nonneg hc1 hg1.le]
    · left
      exact posQ _ _ _ _ _ _ hc0 hc1 hh hpd hg0 hg1 hpos
  exact coreC (Y 4 0) (Y 4 1) (Y 4 2) (Y 3 0) (Y 3 1) (Y 3 2)
    ((Eᵀ * E) 0 0) ((Eᵀ * E) 1 1) ((Eᵀ * E) 0 1) ((Eᵀ * E) 0 2) ((Eᵀ * E) 1 2) u
    ra rb hA4 H.p41 hrc hu0 hc0 hc1 hcases o01 o02 o12

/-- Midpoint corollary of `head_ob1_rupert_C`:
`u* = (b(q - b)/W + A4(a - p)/p) / 2` with pure polynomial shape conditions. -/
theorem head_ob1_rupert_C_mid (H : Facts Y s t)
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
    (ht0 : 0 ≤ Y 4 1 * (Y 3 1 - Y 4 1) * Y 3 0 +
      (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * (Y 3 1 + Y 3 2 - 1))
    (hmid : 0 ≤ (Y 4 1 * (Y 3 1 - Y 4 1) * Y 3 0 +
        (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * (Y 3 1 + Y 3 2 - 1)) *
        ((Y 3 1 + Y 3 2 - 1) - Y 3 0) +
        2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0 *
          ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0)) ∨
      ((Y 4 1 * (Y 3 1 - Y 4 1) * Y 3 0 +
        (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * (Y 3 1 + Y 3 2 - 1)) *
        ((Y 3 1 + Y 3 2 - 1) - Y 3 0) +
        2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0 *
          ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0))) ^ 2 ≤
      4 * (Y 3 1 + Y 3 2 - 1) * Y 3 0 *
        ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
          Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) ^ 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (o01 : (Eᵀ * E) 0 1 ≤ 0) (o02 : (Eᵀ * E) 0 2 ≤ 0) (o12 : (Eᵀ * E) 1 2 ≤ 0) :
    IsRupert ((Finset.univ.image Y).image (emb E)) := by
  have hp := H.p30
  let u : ℝ := (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
    (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2
  refine head_ob1_rupert_C H hW hr hAW hLam h31 h35 h45 hA4 hc h42 h52 h41 hrc
    ⟨u, ?_, ?_, ?_, Or.inl ?_, ?_⟩ E hE o01 o02 o12
  · have hu : u = (Y 4 1 * (Y 3 1 - Y 4 1) * Y 3 0 +
        (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * (Y 3 1 + Y 3 2 - 1)) /
        (2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0) := by
      dsimp [u]; field_simp
    rw [hu]; exact div_nonneg ht0 (by positivity)
  · have hp := H.p30
    have hw : (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) -
        (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
         (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2 * Y 3 0 =
        ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
          Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * (Y 3 1 + Y 3 2 - 1)) := by
      field_simp; ring
    rw [hw]; exact div_nonneg hD.le (by positivity)
  · have hp := H.p30
    have hw : (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
         (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2 * (Y 3 1 + Y 3 2 - 1) -
        Y 4 1 * (Y 3 1 - Y 4 1) =
        ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
          Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * Y 3 0) := by
      field_simp; ring
    rw [hw]; exact div_nonneg hD.le (by positivity)
  · have hp := H.p30
    have hw : (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) -
        (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
         (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2 * Y 3 0 =
        ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
          Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * (Y 3 1 + Y 3 2 - 1)) := by
      field_simp; ring
    rw [hw]; exact div_pos hD (by positivity)
  · have hp := H.p30
    have hnum :
        (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
          (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2 * ((Y 3 1 + Y 3 2 - 1) - Y 3 0) +
          (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0) =
        ((Y 4 1 * (Y 3 1 - Y 4 1) * Y 3 0 +
          (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) * (Y 3 1 + Y 3 2 - 1)) *
          ((Y 3 1 + Y 3 2 - 1) - Y 3 0) +
          2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0 *
            ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 - Y 4 1) - Y 4 1 * (Y 4 0 - Y 3 0))) /
          (2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0) := by
      field_simp; ring
    have hc0 : (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) -
        (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
         (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2 * Y 3 0 =
        ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
          Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * (Y 3 1 + Y 3 2 - 1)) := by
      field_simp; ring
    have hc1 : (Y 4 1 * (Y 3 1 - Y 4 1) / (Y 3 1 + Y 3 2 - 1) +
         (Y 4 0 + Y 4 2 - 1) * (Y 4 0 - Y 3 0) / Y 3 0) / 2 * (Y 3 1 + Y 3 2 - 1) -
        Y 4 1 * (Y 3 1 - Y 4 1) =
        ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
          Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * Y 3 0) := by
      field_simp; ring
    rcases hmid with h | h
    · left; rw [hnum]; exact div_nonneg h (by positivity)
    · right
      rw [hnum, hc0, hc1, div_pow]
      have hden : 0 < (2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0) ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      have h4 :
          4 * (((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
              Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * (Y 3 1 + Y 3 2 - 1))) *
            (((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
              Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) / (2 * Y 3 0)) *
            (2 * (Y 3 1 + Y 3 2 - 1) * Y 3 0) ^ 2 =
          4 * (Y 3 1 + Y 3 2 - 1) * Y 3 0 *
            ((Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) * (Y 4 0 - Y 3 0) -
              Y 4 1 * Y 3 0 * (Y 3 1 - Y 4 1)) ^ 2 := by
        field_simp
      linarith

end wrap

/-- Exact satisfiability check for `head_ob1_rupert_C_mid` at `Yex`, `E = 1`. -/
example : IsRupert ((Finset.univ.image Yex).image (emb (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hyps3_ex
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hyps4_ex
  obtain ⟨c1, c2, _, _⟩ := extra_ex
  have ht0 : 0 ≤ Yex 4 1 * (Yex 3 1 - Yex 4 1) * Yex 3 0 +
      (Yex 4 0 + Yex 4 2 - 1) * (Yex 4 0 - Yex 3 0) * (Yex 3 1 + Yex 3 2 - 1) := by
    simp [Yex]; norm_num
  have hmid : 0 ≤ (Yex 4 1 * (Yex 3 1 - Yex 4 1) * Yex 3 0 +
      (Yex 4 0 + Yex 4 2 - 1) * (Yex 4 0 - Yex 3 0) * (Yex 3 1 + Yex 3 2 - 1)) *
      ((Yex 3 1 + Yex 3 2 - 1) - Yex 3 0) +
      2 * (Yex 3 1 + Yex 3 2 - 1) * Yex 3 0 *
        ((Yex 4 0 + Yex 4 2 - 1) * (Yex 3 1 - Yex 4 1) - Yex 4 1 * (Yex 4 0 - Yex 3 0)) := by
    simp [Yex]; norm_num
  exact head_ob1_rupert_C_mid facts_ex a1 a2 a3 a4 a5 a6 a7 b1 b2 b4 b5 b6 c1 c2
    ht0 (Or.inl hmid) 1 (by simp) (by simp) (by simp) (by simp)

end Minimality.HeadOB1LeafC
