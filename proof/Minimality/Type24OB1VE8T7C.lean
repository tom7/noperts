module

public import Minimality.Type24OB1VE8T7B

/-!
# Type24OB1VE8T7C

OB1 VE8 T7b shape facts, second part: S1' ve8_v3_cone5 (v3 in the cone of x3 - x5, x0 - x5; needs only b3 > 1 and <N3, a2u> <= 0: CbarIn and h4 < h0 were unused and dropped) and S2 in the strict case ve8_twin_end_pos_w (twin b3' < 1; the tie b3' = 1 makes the first form 0, so the stated S2 with b3' <= 1 is false there, w63_facings_c3eq1). HR-REVIEW-1201 OB1 VE8 T7B CERTIFICATE.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone


/-! ## S1': v3 in the cone of x3 - x5, x0 - x5 -/

theorem ve8_cone5_N_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ⟪F.N 2, a2v3 x F⟫ < 0 ∧ ⟪F.N 6, a2v3 x F⟫ < 0 := by
  have h3 := faceV3_N3_E1 F hb3 hN3
  have h0 := a236_N3_E0 F
  have n2a : ⟪F.N 2, x 3 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 3 (by decide)]
  have n2b : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have n6a : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 2 (by decide), F.zero 6 3 (by decide)]; ring
  have n6b : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have hP : 0 < ⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by linarith
  have m2 := faceV3_v3_mul F h3 (F.N 2)
  have m6 := faceV3_v3_mul F h3 (F.N 6)
  constructor
  · by_contra hc; push Not at hc
    nlinarith [mul_nonneg hP.le hc, mul_pos h0 (neg_pos.2 n2b), mul_pos (neg_pos.2 h3) (neg_pos.2 n2a)]
  · by_contra hc; push Not at hc
    rw [n6a] at m6
    nlinarith [mul_nonneg hP.le hc, mul_pos h0 (neg_pos.2 n6b)]

theorem ve8_cone5_span {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (D : ℝ³) (h2 : ⟪F.N 2, D⟫ = 0) (h3 : ⟪F.N 3, D⟫ = 0)
    (h6 : ⟪F.N 6, D⟫ = 0) : D = 0 := by
  have i : ∀ t a b, ⟪F.N t, x a - x b⟫ = F.f t (x a) - F.f t (x b) := fun t a b => F.inner_sub t a b
  have z := F.zero
  have ng := F.neg
  have a2 : ⟪F.N 2, x 3 - x 5⟫ < 0 := by
    rw [i, z 2 5 (by decide)]; linarith [ng 2 3 (by decide)]
  have a3 : ⟪F.N 3, x 2 - x 5⟫ < 0 := by
    rw [i, z 3 5 (by decide)]; linarith [ng 3 2 (by decide)]
  have a6 : ⟪F.N 6, x 0 - x 5⟫ < 0 := by
    rw [i, z 6 5 (by decide)]; linarith [ng 6 0 (by decide)]
  have b : ∀ t a, a ∈ s0x_S24 t → 5 ∈ s0x_S24 t → ⟪F.N t, x a - x 5⟫ = 0 := by
    intro t a ha h5; rw [i, z t a ha, z t 5 h5]; ring
  have li : LinearIndependent ℝ ![x 3 - x 5, x 2 - x 5, x 0 - x 5] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (x 3 - x 5) + g 1 • (x 2 - x 5) + g 2 • (x 0 - x 5) = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have e2 := congrArg (fun w => ⟪F.N 2, w⟫) hg'
    have e3 := congrArg (fun w => ⟪F.N 3, w⟫) hg'
    have e6 := congrArg (fun w => ⟪F.N 6, w⟫) hg'
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at e2 e3 e6
    rw [b 2 2 (by decide) (by decide), b 2 0 (by decide) (by decide)] at e2
    rw [b 3 3 (by decide) (by decide), b 3 0 (by decide) (by decide)] at e3
    rw [b 6 2 (by decide) (by decide), b 6 3 (by decide) (by decide)] at e6
    intro j
    fin_cases j
    · simp only [Fin.zero_eta]
      have : g 0 * ⟪F.N 2, x 3 - x 5⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    · have : g 1 * ⟪F.N 3, x 2 - x 5⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    · have : g 2 * ⟪F.N 6, x 0 - x 5⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
  have sp := li.span_eq_top_of_card_eq_finrank (by simp)
  have hD : D ∈ Submodule.span ℝ (Set.range ![x 3 - x 5, x 2 - x 5, x 0 - x 5]) := by
    rw [sp]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hD
  have hg' : g 0 • (x 3 - x 5) + g 1 • (x 2 - x 5) + g 2 • (x 0 - x 5) = D := by
    simpa [Fin.sum_univ_three] using hg
  have e2 := congrArg (fun w => ⟪F.N 2, w⟫) hg'
  have e3 := congrArg (fun w => ⟪F.N 3, w⟫) hg'
  have e6 := congrArg (fun w => ⟪F.N 6, w⟫) hg'
  clear hg
  simp only [inner_add_right, real_inner_smul_right] at e2 e3 e6
  rw [b 2 2 (by decide) (by decide), b 2 0 (by decide) (by decide), h2] at e2
  rw [b 3 3 (by decide) (by decide), b 3 0 (by decide) (by decide), h3] at e3
  rw [b 6 2 (by decide) (by decide), b 6 3 (by decide) (by decide), h6] at e6
  have g0 : g 0 = 0 := by
    have : g 0 * ⟪F.N 2, x 3 - x 5⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have g1 : g 1 = 0 := by
    have : g 1 * ⟪F.N 3, x 2 - x 5⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have g2 : g 2 = 0 := by
    have : g 2 * ⟪F.N 6, x 0 - x 5⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [← hg', g0, g1, g2]; simp

theorem ve8_v3_cone5 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ∃ lam kap : ℝ, 0 < lam ∧ 0 < kap ∧ a2v3 x F = lam • (x 3 - x 5) + kap • (x 0 - x 5) := by
  obtain ⟨s2, s6⟩ := ve8_cone5_N_signs F hb3 hN3
  have h3 := faceV3_N3_E1 F hb3 hN3
  have v3 := a2v3_N3 F h3
  have d2 : ⟪F.N 2, x 3 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]
  have d6 : ⟪F.N 6, x 0 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  refine ⟨⟪F.N 2, a2v3 x F⟫ / ⟪F.N 2, x 3 - x 5⟫, ⟪F.N 6, a2v3 x F⟫ / ⟪F.N 6, x 0 - x 5⟫,
    div_pos_of_neg_of_neg s2 d2, div_pos_of_neg_of_neg s6 d6, ?_⟩
  have b : ∀ t a, a ∈ s0x_S24 t → 5 ∈ s0x_S24 t → ⟪F.N t, x a - x 5⟫ = 0 := by
    intro t a ha h5; rw [F.inner_sub, F.zero t a ha, F.zero t 5 h5]; ring
  have d2' := d2.ne
  have d6' := d6.ne
  rw [← sub_eq_zero]
  apply ve8_cone5_span F
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [b 2 0 (by decide) (by decide)]
    field_simp
    ring
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [b 3 3 (by decide) (by decide), b 3 0 (by decide) (by decide), v3]; ring
  · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [b 6 3 (by decide) (by decide)]
    field_simp
    ring

/-- The twin's oblique coordinate at `3` is `oblX6 x 3` (the twin swaps vertices 2 and 6). -/
theorem ve8_twin_end_pos_tw (x : Fin 7 → ℝ³) : oblX2 (x ∘ Sym.pi24) 3 = oblX6 x 3 := by
  have e0 : Sym.pi24 0 = 0 := rfl
  have e1 : Sym.pi24 1 = 1 := rfl
  have e2 : Sym.pi24 2 = 6 := rfl
  have e3 : Sym.pi24 3 = 3 := rfl
  have e6 : Sym.pi24 6 = 2 := rfl
  have hd : det24 (x ∘ Sym.pi24) = - det24 x := by
    unfold det24 vol3
    simp only [Function.comp_apply, e0, e1, e2, e6]
    ring
  have hn : vol3 ((x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 1) ((x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 1)
      ((x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 1) = - vol3 (x 0 - x 1) (x 2 - x 1) (x 3 - x 1) := by
    unfold vol3
    simp only [Function.comp_apply, e0, e1, e3, e6]
    ring
  unfold oblX2 oblX6
  rw [hd, hn, neg_div_neg_eq]

/-- Strict-at-`3` variant: the twin hypothesis `oblX2 (x ∘ pi24) 3 ≤ 1` is strengthened to `< 1`.
The four twin facet forms at `x 3 - x 6` are then all positive by `w63_facings`. -/
theorem ve8_twin_end_pos_w (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hb3' : oblX2 (x ∘ Sym.pi24) 3 < 1) :
    0 < ⟪(Sym.sym24 F).N 1, x 3 - x 6⟫ ∧ 0 < ⟪(Sym.sym24 F).N 3, x 3 - x 6⟫ ∧
      0 < ⟪(Sym.sym24 F).N 4, x 3 - x 6⟫ ∧ 0 < ⟪(Sym.sym24 F).N 8, x 3 - x 6⟫ := by
  have h := Minimality.T24.A20.w63_facings F hC (by rw [← ve8_twin_end_pos_tw]; exact hb3')
  obtain ⟨h0, -, h2, h3, -, -, h6, -, -⟩ := h
  exact ⟨h0, h3, h2, h6⟩


end Minimality.T24.Cell
