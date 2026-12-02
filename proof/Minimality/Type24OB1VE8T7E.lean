module

public import Minimality.Type24OB1VE8T7D
public import Minimality.Type24OB1VE8T7
public import Minimality.Type24C3One

/-!
# Type24OB1VE8T7E

OB1 VE8 T7: the twin tie b3' = 1 for T7b (ve8_twin_end_tie, ve8_twin_piece_of_end_tie, ve8_v3_noA03_tie) and ve8_t7_alone_of_tie = ve8_t7_alone up to the rim-tie case T7c (hypothesis hT; SAMPLED: 0536.t7 closes on every tie sample; the crown in hV is needed, HR-REVIEW-1201 OB1 VE8 T7 TIE AND T7C).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

/-- (P1a, ARGUMENT from `w63_facings_c3eq1`) On the twin tie `b₃' = 1` the twin facet form `1'` (= `F.N 0`) vanishes at
`u = x₃ - x₆` and rises to the other end `x₂ - x₆`; the forms `3', 4', 8'` are positive at `u`. -/
theorem ve8_twin_end_tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (hb3' : oblX2 (x ∘ Sym.pi24) 3 = 1) :
    ⟪(Sym.sym24 F).N 1, x 3 - x 6⟫ = 0 ∧ 0 < ⟪(Sym.sym24 F).N 1, x 2 - x 6⟫ ∧
      0 < ⟪(Sym.sym24 F).N 3, x 3 - x 6⟫ ∧ 0 < ⟪(Sym.sym24 F).N 4, x 3 - x 6⟫ ∧
      0 < ⟪(Sym.sym24 F).N 8, x 3 - x 6⟫ := by
  have hc3 : oblX6 x 3 = 1 := by rw [← ve8_twin_end_pos_tw]; exact hb3'
  obtain ⟨h0, -, h2, h3, -, -, h6, -, -⟩ := Minimality.T24.A20.w63_facings_c3eq1 F hc3
  refine ⟨h0, ?_, h3, h2, h6⟩
  show 0 < ⟪F.N 0, x 2 - x 6⟫
  rw [F.inner_sub, F.zero 0 2 (by decide)]
  linarith [F.neg 0 6 (by decide)]

/-- (P1b, ARGUMENT, `segLet` algebra) `ve8_twin_piece_of_end` with the form `1'` only weakly positive at `u` but
positive at the other end `x₂ - x₆` (SegLet: rising form `1'`, the others positive at `u`). -/
theorem ve8_twin_piece_of_end_tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) {k : ℕ} (P : Fin k → ℝ³)
    (h1 : ⟪(Sym.sym24 F).N 1, x 3 - x 6⟫ = 0) (h1' : 0 < ⟪(Sym.sym24 F).N 1, x 2 - x 6⟫)
    (h3 : 0 < ⟪(Sym.sym24 F).N 3, x 3 - x 6⟫)
    (h4 : 0 < ⟪(Sym.sym24 F).N 4, x 3 - x 6⟫) (h8 : 0 < ⟪(Sym.sym24 F).N 8, x 3 - x 6⟫)
    (hP : ∀ j, 0 < ⟪P j, x 3 - x 6⟫) : A236Piece (Sym.sym24 F) P := by
  have key : SegLet (Sum.elim (a236Fac (Sym.sym24 F)) P) (x 3 - x 6) (x 2 - x 6) := by
    refine ⟨?_, ?_⟩
    · intro i
      rcases i with j | j
      · fin_cases j
        · exact Or.inr h1'
        · exact Or.inl h3
        · exact Or.inl h4
        · exact Or.inl h8
      · exact Or.inl (hP j)
    · intro i j hi0 _ hi1 hj0
      rcases i with i | i
      · fin_cases i
        · show ⟪(Sym.sym24 F).N 1, x 3 - x 6⟫ * ⟪Sum.elim (a236Fac (Sym.sym24 F)) P j, x 2 - x 6⟫ -
              ⟪(Sym.sym24 F).N 1, x 2 - x 6⟫ * ⟪Sum.elim (a236Fac (Sym.sym24 F)) P j, x 3 - x 6⟫ < 0
          rw [h1]
          nlinarith [mul_pos h1' hj0]
        · exact absurd hi0 (not_le.mpr h3)
        · exact absurd hi0 (not_le.mpr h4)
        · exact absurd hi0 (not_le.mpr h8)
      · exact absurd hi0 (not_le.mpr (hP i))
  exact key

/-- (P1, EXACT per sample: 741 tie shapes, 0 nonclosed) `ve8_v3_noA03_w` at the twin tie `b₃' = 1`. -/
theorem ve8_v3_noA03_tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hb3' : oblX2 (x ∘ Sym.pi24) 3 = 1) (h4 : h236 x 4 < h236 x 0) :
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
  obtain ⟨k1, k1', k3, k4, k8⟩ := ve8_twin_end_tie x F hb3'
  by_cases hA : 0 < ⟪x 3 - x 6, x 4 - x 3⟫
  · apply hP4
    refine ve8_twin_piece_of_end_tie x F ![x 3 - x 2, x 4 - x 3] k1 k1' k3 k4 k8 ?_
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
    refine ve8_twin_piece_of_end_tie x F ![x 4 - x 0, x 3 - x 0] k1 k1' k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 4 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0)]
    · show 0 < ⟪x 3 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 3 - x 0)]

/-- (P3) `ve8_t7_alone` up to the rim-tie case T7c (hypothesis `hT`, SAMPLED: the crown in `hV` is needed there): T7a,
T7b (`noA65`, `noA03_w`, `noA03_tie`) and the LEAN germ lemma `not_wallE_c0536t7_of_v3_le`. -/
theorem ve8_t7_alone_of_tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hV : OB1VRes x F)
    (hE : OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F)) (h4 : h236 x 4 < h236 x 0)
    (hT : (⟪x 0, a2v3 x F⟫ = ⟪x 6, a2v3 x F⟫ ∨ ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫ ∨
      ⟪x 3, a2v3 x F⟫ = ⟪x 5, a2v3 x F⟫ ∨ ⟪x 5, a2v3 x F⟫ = ⟪x 0, a2v3 x F⟫) →
      ¬ WallE_cell0536_t7_32_62 x F) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hb3, hN3, -⟩ := id hV
  have hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1 := hE.1
  by_cases htie : ⟪x 0, a2v3 x F⟫ = ⟪x 6, a2v3 x F⟫ ∨ ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫ ∨
      ⟪x 3, a2v3 x F⟫ = ⟪x 5, a2v3 x F⟫ ∨ ⟪x 5, a2v3 x F⟫ = ⟪x 0, a2v3 x F⟫
  · exact hT htie
  · simp only [not_or] at htie
    obtain ⟨e06, e63, e35, e50⟩ := htie
    have n65 := ve8_v3_noA65 x F hb3 hN3
    have n03 : ¬ (⟪x 6, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫ ∧ ⟪x 6, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫ ∧
        ⟪x 5, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫ ∧ ⟪x 5, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫) := by
      rcases hb3'.lt_or_eq with h | h
      · exact ve8_v3_noA03_w x F hC hA' hb3 hN3 h h4
      · exact ve8_v3_noA03_tie x F hC hA' hb3 hN3 h h4
    refine not_wallE_c0536t7_of_v3_le F hb3 (faceV3_N3_E1 F hb3 hN3) (faceV3_N1_v3 F hb3 hN3)
      (ve8_N4_v3_pos x F hb3 hN3 h4) ?_
    refine ⟨Ne.symm e06, Ne.symm e63, Ne.symm e35, Ne.symm e50, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩
      exact n65 ⟨a, b, d, c⟩
    · rintro ⟨a, b, c, d⟩
      exact n03 ⟨a, b, d, c⟩

end Minimality.T24.Cell
