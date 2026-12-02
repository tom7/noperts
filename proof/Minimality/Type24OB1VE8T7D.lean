module

public import Minimality.Type24OB1VE8T7C

/-!
# Type24OB1VE8T7D

OB1 VE8 T7b: no rim alternation at v3. A65 is impossible by positive-definiteness (v3 in the cone of x3 - x5, x0 - x5); A03 is impossible for twin b3' < 1 by the twin witnesses at x3 - x6 (HR-REVIEW-1201 OB1 VE8 T7B CERTIFICATE). OB1 and the x-side A236E are not used. The tie b3' = 1 is open. Workflow lean-tiered: Haiku 2/2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

-- from h_ve8_v3_noA65_1.lean
theorem ve8_v3_noA65_key (v a b c : ℝ³) (lam kap : ℝ) (hv : v = lam • (a - c) + kap • (b - c)) :
    ⟪v, v⟫ = lam * (⟪a, v⟫ - ⟪c, v⟫) + kap * (⟪b, v⟫ - ⟪c, v⟫) := by
  have e : ⟪v, v⟫ = ⟪lam • (a - c) + kap • (b - c), v⟫ := by rw [← hv]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left]

theorem ve8_v3_noA65 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ¬ (⟪x 0, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫ ∧ ⟪x 3, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫ ∧
        ⟪x 0, a2v3 x F⟫ < ⟪x 5, a2v3 x F⟫ ∧ ⟪x 3, a2v3 x F⟫ < ⟪x 5, a2v3 x F⟫) := by
  rintro ⟨-, -, h0, h3⟩
  obtain ⟨lam, kap, hl, hk, hv⟩ := ve8_v3_cone5 x F hb3 hN3
  have key := ve8_v3_noA65_key (a2v3 x F) (x 3) (x 0) (x 5) lam kap hv
  have p1 : lam * (⟪x 3, a2v3 x F⟫ - ⟪x 5, a2v3 x F⟫) < 0 :=
    mul_neg_of_pos_of_neg hl (by linarith)
  have p2 : kap * (⟪x 0, a2v3 x F⟫ - ⟪x 5, a2v3 x F⟫) < 0 :=
    mul_neg_of_pos_of_neg hk (by linarith)
  have hpos := real_inner_self_nonneg (x := a2v3 x F)
  linarith

-- from h_ve8_v3_noA03_w_1.lean
theorem ve8_v3_noA03_w_rep (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    ∃ l : ℝ, 0 < l ∧ a2v3 x F = (x 3 - x 2) - l • (x 3 - x 6) := by
  have h3 := faceV3_N3_E1 F hb3 hN3
  obtain ⟨hl0, -⟩ := l3_mem F h3
  refine ⟨l3 F, hl0, ?_⟩
  simp only [a2v3, a236Seg]
  module

theorem ve8_v3_noA03_w_pos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h63 : ⟪x 6, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫) :
    0 < ⟪x 3 - x 2, x 3 - x 6⟫ := by
  obtain ⟨l, hl, hv⟩ := ve8_v3_noA03_w_rep x F hb3 hN3
  have e : x 3 - x 2 = a2v3 x F + l • (x 3 - x 6) := by
    rw [hv, sub_add_cancel]
  have hvu : 0 < ⟪a2v3 x F, x 3 - x 6⟫ := by
    rw [inner_sub_right]
    linarith [real_inner_comm (a2v3 x F) (x 3), real_inner_comm (a2v3 x F) (x 6)]
  have hs : 0 ≤ ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_nonneg
  rw [e, inner_add_left, real_inner_smul_left]
  linarith [mul_nonneg hl.le hs]

theorem ve8_v3_noA03_w (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hb3' : oblX2 (x ∘ Sym.pi24) 3 < 1) (h4 : h236 x 4 < h236 x 0) :
    ¬ (⟪x 6, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫ ∧ ⟪x 6, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫ ∧
        ⟪x 5, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫ ∧ ⟪x 5, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫) := by
  rintro ⟨-, h63, -, -⟩
  have hpos := ve8_v3_noA03_w_pos x F hb3 hN3 h63
  obtain ⟨β, γ, hβ, hγ, hv⟩ := ve8_v3_cone x F hC hb3 hN3 h4
  have hu : 0 < ⟪x 3 - x 6, a2v3 x F⟫ := by
    rw [inner_sub_left]; linarith
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hu
  unfold A236E at hA'
  obtain ⟨-, -, hP3, hP4, -, -⟩ := hA'
  obtain ⟨k1, k3, k4, k8⟩ := ve8_twin_end_pos_w x F hC hb3'
  by_cases hA : 0 < ⟪x 3 - x 6, x 4 - x 3⟫
  · apply hP4
    refine ve8_twin_piece_of_end x F ![x 3 - x 2, x 4 - x 3] k1 k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 3 - x 2, x 3 - x 6⟫
      exact hpos
    · show 0 < ⟪x 4 - x 3, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 3)]
  · have hA := not_lt.1 hA
    have hb : 0 < ⟪x 3 - x 6, x 4 - x 0⟫ := by
      by_contra hc0
      have hc := not_lt.1 hc0
      nlinarith [mul_nonneg hβ.le (by linarith : (0:ℝ) ≤ -⟪x 3 - x 6, x 4 - x 3⟫),
        mul_nonneg hγ.le (by linarith : (0:ℝ) ≤ -⟪x 3 - x 6, x 4 - x 0⟫)]
    have hc : 0 < ⟪x 3 - x 6, x 3 - x 0⟫ := by
      have e : x 3 - x 0 = (x 4 - x 0) - (x 4 - x 3) := by abel
      rw [e, inner_sub_right]
      linarith
    apply hP3
    refine ve8_twin_piece_of_end x F ![x 4 - x 0, x 3 - x 0] k1 k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 4 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0)]
    · show 0 < ⟪x 3 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 3 - x 0)]

end Minimality.T24.Cell
