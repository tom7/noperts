module

public import Minimality.Type24OB1VE8T7F

/-!
# Type24OB1VE8D06

OB1 VE8 T7c sign D06: 0 < <x0 - x6, x3 - x6> on the twin side b3' <= 1 under OB1 and the first twin A236E piece (Carbon A134 part 1; the tie z0 = z6, b3 > 1, <N3,a2u> <= 0 and h4 < h0 are not needed). (workflow lean-tiered: haiku 1/1; Haiku proved ve8_D06).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

/-- The triangle `0 3 5` of the face `0345` is non-degenerate. -/

-- from h_ve8_D06_1.lean
theorem ve8_D06_facets (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hb3 : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) (i : Fin 4) :
    0 < ⟪a236Fac (Sym.sym24 F) i, x 3 - x 6⟫ ∨
      (⟪a236Fac (Sym.sym24 F) i, x 3 - x 6⟫ = 0 ∧ 0 < ⟪a236Fac (Sym.sym24 F) i, x 2 - x 6⟫) := by
  rcases hb3.lt_or_eq with hlt | heq
  · obtain ⟨h1, h3, h4, h8⟩ := ve8_twin_end_pos_w x F hC hlt
    fin_cases i
    · exact Or.inl h1
    · exact Or.inl h3
    · exact Or.inl h4
    · exact Or.inl h8
  · obtain ⟨h1, h1', h3, h4, h8⟩ := ve8_twin_end_tie x F heq
    fin_cases i
    · exact Or.inr ⟨h1, h1'⟩
    · exact Or.inl h3
    · exact Or.inl h4
    · exact Or.inl h8

theorem ve8_D06_piece (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hb3 : oblX2 (x ∘ Sym.pi24) 3 ≤ 1)
    (hp : 0 < ⟪x 1 - x 0, x 3 - x 6⟫ ∨ (⟪x 1 - x 0, x 3 - x 6⟫ = 0 ∧ 0 < ⟪x 1 - x 0, x 2 - x 6⟫)) :
    A236Piece (Sym.sym24 F) ![x 1 - x 0] := by
  show SegLet (Sum.elim (a236Fac (Sym.sym24 F)) ![x 1 - x 0]) (x 3 - x 6) (x 2 - x 6)
  refine segLet_of_germ_rise _ _ _ (le_refl (0:ℝ)) zero_lt_one ?_
  intro i
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rcases i with j | j
  · exact ve8_D06_facets x F hC hb3 j
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rcases hp with hp | ⟨h0, hr⟩
    · exact Or.inl hp
    · exact Or.inr ⟨h0, hr⟩

theorem ve8_D06_ip (y0 y2 y6 : ℝ³) (a b d : ℝ) :
    ⟪y0 - y6, a • y0 + b • y2 + d • y6⟫ = a * ⟪y0, y0⟫ + b * ⟪y0, y2⟫ + d * ⟪y0, y6⟫
      - a * ⟪y0, y6⟫ - b * ⟪y2, y6⟫ - d * ⟪y6, y6⟫ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y0 y6, real_inner_comm y2 y6]
  ring

theorem ve8_D06_ip2 (y0 y2 y6 : ℝ³) (a b d : ℝ) :
    ⟪y0, a • y0 + b • y2 + d • y6⟫ = a * ⟪y0, y0⟫ + b * ⟪y0, y2⟫ + d * ⟪y0, y6⟫ := by
  simp only [inner_add_right, real_inner_smul_right]

theorem ve8_D06_alg (a b c J B M P Q R G Ii : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1)
    (hG : 0 < G) (hJ : J ≤ 0) (hB : B ≤ 0) (hM : 0 ≤ M)
    (hQ : Q = -P + (-(a * J)) + (-(b * B)) + (1 - c) * M)
    (hP : P = -(a * G) - b * Ii + (1 - c) * J)
    (hR : R = -Ii + J)
    (hP0 : P ≤ 0) (hR0 : P = 0 → R ≤ 0) : 0 < Q := by
  by_contra hQ0
  push_neg at hQ0
  have h2 : 0 ≤ -(a * J) := by nlinarith [mul_nonneg ha.le (neg_nonneg.2 hJ)]
  have h3 : 0 ≤ -(b * B) := by nlinarith [mul_nonneg hb.le (neg_nonneg.2 hB)]
  have h4 : 0 ≤ (1 - c) * M := mul_nonneg (by linarith) hM
  have hPz : P = 0 := by linarith
  have haJ : a * J = 0 := by linarith
  have hJz : J = 0 := (mul_eq_zero.1 haJ).resolve_left (ne_of_gt ha)
  have hR' : R ≤ 0 := hR0 hPz
  have hPe : 0 = -(a * G) - b * Ii := by
    rw [← hPz, hP, hJz]; ring
  have hbR : b * R = a * G := by
    rw [hR]; linear_combination (-1 : ℝ) * hPe + b * hJz
  have hpos : 0 < b * R := by rw [hbR]; exact mul_pos ha hG
  have : b * R ≤ 0 := by nlinarith [mul_nonneg hb.le (neg_nonneg.2 hR')]
  linarith

theorem ve8_D06 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : H24K.SAT.OB1 x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) :
    0 < ⟪x 0 - x 6, x 3 - x 6⟫ := by
  have hA1 : ¬ A236Piece (Sym.sym24 F) ![x 1 - x 0] := hA'.1
  have hc' : oblX6 x 3 ≤ 1 := by rw [← ve8_twin_end_pos_tw]; exact hb3'
  have ha : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 3 := (M4.type24OfFac F).X2_pos (v := 3) (by decide)
  have hr3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1)
      + oblX6 x 3 • (x 6 - x 1) := by
    first
    | exact (M4.type24OfFac F).rep 3
    | (rw [(M4.type24OfFac F).rep 3]; abel)
  obtain ⟨-, hJ, hB⟩ := hO
  have hy0 : x 0 - x 1 ≠ 0 := by
    intro h
    apply (M4.type24OfFac F).det_ne
    rw [det24, h]
    simp [vol3]
  have hG : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.mpr hy0
  have hM : 0 ≤ ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_nonneg
  have hu : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1)
      + (oblX6 x 3 - 1) • (x 6 - x 1) := by
    have e : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [e, hr3]; module
  have e1 : x 1 - x 0 = -(x 0 - x 1) := (neg_sub _ _).symm
  have e2 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  have e3 : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
  have hP : ⟪x 1 - x 0, x 3 - x 6⟫ = -(oblX0 x 3 * ⟪x 0 - x 1, x 0 - x 1⟫)
      - oblX2 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ + (1 - oblX6 x 3) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [hu, e1, inner_neg_left, ve8_D06_ip2]; ring
  have hQ : ⟪x 0 - x 6, x 3 - x 6⟫ = -⟪x 1 - x 0, x 3 - x 6⟫
      + (-(oblX0 x 3 * ⟪x 0 - x 1, x 6 - x 1⟫)) + (-(oblX2 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫))
      + (1 - oblX6 x 3) * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [e3, hu, e1, ve8_D06_ip, inner_neg_left, ve8_D06_ip2]; ring
  have hR : ⟪x 1 - x 0, x 2 - x 6⟫ = -⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [e1, e2, inner_neg_left, inner_sub_right]; ring
  have hP0 : ⟪x 1 - x 0, x 3 - x 6⟫ ≤ 0 := by
    by_contra h
    push_neg at h
    exact hA1 (ve8_D06_piece x F hC hb3' (Or.inl h))
  have hR0 : ⟪x 1 - x 0, x 3 - x 6⟫ = 0 → ⟪x 1 - x 0, x 2 - x 6⟫ ≤ 0 := by
    intro h0
    by_contra h
    push_neg at h
    exact hA1 (ve8_D06_piece x F hC hb3' (Or.inr ⟨h0, h⟩))
  exact ve8_D06_alg (a := oblX0 x 3) (b := oblX2 x 3) (c := oblX6 x 3)
    (J := ⟪x 0 - x 1, x 6 - x 1⟫) (B := ⟪x 2 - x 1, x 6 - x 1⟫) (M := ⟪x 6 - x 1, x 6 - x 1⟫)
    (P := ⟪x 1 - x 0, x 3 - x 6⟫) (Q := ⟪x 0 - x 6, x 3 - x 6⟫) (R := ⟪x 1 - x 0, x 2 - x 6⟫)
    (G := ⟪x 0 - x 1, x 0 - x 1⟫) (Ii := ⟪x 0 - x 1, x 2 - x 1⟫)
    ha hb hc' hG hJ hB hM hQ hP hR hP0 hR0

end Minimality.T24.Cell
