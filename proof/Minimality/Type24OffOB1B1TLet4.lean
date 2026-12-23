module

public import Minimality.Type24OffOB1B1TLet3

/-!
# Type 24 off-`OB1`: three more `B1T` X6 letters are automatic (2026-12-01)

nopert229 notes/RISK-OFFOB1-1201.md (B1T TIE STRATA VS CBARIN, part A).  On `X6` (`f3 x6 < f3 x2`) with `a4 >= 1`, `B3`, `B4`:
`f3 x6 < f3 x1` (`sp6_f3_x6_lt_x1`, from `(b4 c5 - b5 c4)(f3 x6 - f3 x1) = f3 x1 * sigma`, `sigma = (a5-1) b4 - (a4-1) b5 < 0`);
with not `HlexB1`, the tie and `a4, a5 >= 1`: `<x1, sp4U> < <x6, sp4U>` (`sp4_x1_lt_x6`).  Neither needs `CbarIn`.  So the letters
`f3 x6 ≠ f3 x1`, the foot clause and `<x1, sp4U> ≠ <x6, sp4U>` of `B1TLet3` hold; `B1TLet4` drops them and `B1TCut4` is the cut.
Proofs by the Haiku arms of the Lean-MCP pilot round 2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Pure algebra for the Gram step of `sp4_x1_lt_x6`. -/
private theorem sp4_alg_aux (a4 a5 b4 b5 c4 c5 Z0 Z2 Z6 Gm : ℝ) (h4 : 1 ≤ a4) (h5 : 1 ≤ a5)
    (hb5 : 0 < b5) (hc5 : 0 < c5) (hGm : 0 < Gm)
    (Ea : Gm = (a4 - 1) * Z0 + b4 * Z2 + c4 * Z6) (Eb : 0 = (a5 - 1) * Z0 + b5 * Z2 + c5 * Z6)
    (hZ62 : Z2 ≤ Z6) (hZ64 : Z0 + Gm ≤ Z6) : 0 < Z6 := by
  by_contra hh
  push Not at hh
  have hZ2 : Z2 ≤ 0 := by linarith
  have hZ0 : Z0 < 0 := by linarith
  have p1 : (a5 - 1) * Z0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hZ0.le
  have p2 : b5 * Z2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb5.le hZ2
  have p3 : c5 * Z6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc5.le hh
  have q2 : b5 * Z2 = 0 := by linarith
  have q3 : c5 * Z6 = 0 := by linarith
  have q1 : (a5 - 1) * Z0 = 0 := by linarith
  have hZ2e : Z2 = 0 := (mul_eq_zero.1 q2).resolve_left hb5.ne'
  have hZ6e : Z6 = 0 := (mul_eq_zero.1 q3).resolve_left hc5.ne'
  have p4 : (a4 - 1) * Z0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hZ0.le
  have hG : Gm = (a4 - 1) * Z0 := by rw [Ea, hZ2e, hZ6e]; ring
  linarith

theorem sp6_f3_x6_lt_x1 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hX6 : F.f 3 (x 6) < F.f 3 (x 2)) :
    F.f 3 (x 6) < F.f 3 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  have P : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hW := w_neg_of_X6 F hB3 hB4 hX6
  have hDneg : oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 < 0 := by
    have b4p := T.X2_pos (v := 4) (by decide)
    have c4p := T.X6_pos (v := 4) (by decide)
    have a4p := T.X0_pos (v := 4) (by decide)
    have a5p := T.X0_pos (v := 5) (by decide)
    have : oblX0 x 4 * oblX0 x 5 * (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) < 0 := by
      linarith only [mul_pos (mul_pos a5p b4p) hB4, mul_pos (mul_pos a5p c4p) hB3, a5p, b4p, hB4,
        c4p, hB3]
    by_contra hh
    push Not at hh
    linarith only [mul_nonneg (mul_pos a4p a5p).le hh, this, a4p, a5p, hh]
  have key : (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) * (F.f 3 (x 6) - F.f 3 (x 1)) =
      F.f 3 (x 1) * ((oblX0 x 5 - 1) * oblX2 x 4 - (oblX0 x 4 - 1) * oblX2 x 5) := by
    linear_combination (oblX2 x 5) * e4 - (oblX2 x 4) * e5
  have hσ : (oblX0 x 5 - 1) * oblX2 x 4 - (oblX0 x 4 - 1) * oblX2 x 5 < 0 := by
    by_contra hσ
    push Not at hσ
    have hyc : (oblX0 x 5 - 1) * oblX6 x 4 < (oblX0 x 4 - 1) * oblX6 x 5 := by
      linarith only [hW, hσ]
    have hbb : oblX2 x 4 < oblX2 x 5 := by linarith only [hB3, hσ]
    have hyx : oblX0 x 4 - 1 ≤ oblX0 x 5 - 1 := by
      by_contra h
      push Not at h
      linarith only [mul_pos (sub_pos.2 h) (T.X2_pos (v := 4) (by decide)),
        mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hbb.le), hσ, h, h4, hbb]
    have hcc : oblX6 x 5 < oblX6 x 4 := by linarith only [hB4, hW, hσ]
    linarith only [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hcc.le),
      mul_nonneg (sub_nonneg.2 hyx) (T.X6_pos (v := 4) (by decide)).le, hW, hσ, h4, hcc, hyx]
  have hpos : 0 < (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    rw [key]
    exact mul_pos_of_neg_of_neg P hσ
  have hneg : F.f 3 (x 6) - F.f 3 (x 1) < 0 := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 hDneg.le) h, hpos, hDneg, h]
  linarith

theorem sp4_x1_lt_x6 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    ⟪x 1, sp4U x⟫ < ⟪x 6, sp4U x⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD := T.det_ne
  have hc := sp4_c_pos F hnH
  have hGm := sp4_gamma_pos F hc
  have hx6 := sp4_x6x4 hnH hT
  have t5 : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by
    rw [inner_sub_left]; linarith [hT.1, hT.2]
  have t4 : 0 ≤ ⟪x 6 - x 2, x 4 - x 0⟫ := by
    by_contra hc'
    push Not at hc'
    apply hnH
    refine ⟨2, by simp, 6, by simp, Or.inr ⟨?_, ?_⟩⟩
    · rw [← neg_sub, inner_neg_left, t5, neg_zero]
    · rw [← neg_sub, inner_neg_left]; linarith
  have h64 : 0 ≤ ⟪x 6 - x 4, sp4U x⟫ := by
    rw [sp4_inner, hx6.1, mul_zero, sub_zero]
    exact mul_nonneg (sp4_P_pos F).le hx6.2
  have h62 : 0 ≤ ⟪x 6 - x 2, sp4U x⟫ := by
    rw [sp4_inner, t5, mul_zero, sub_zero]
    exact mul_nonneg (sp4_P_pos F).le t4
  have hsub : ∀ a b : Fin 7, ⟪x a - x b, sp4U x⟫ = ⟪x a - x 1, sp4U x⟫ - ⟪x b - x 1, sp4U x⟫ := by
    intro a b
    rw [← inner_sub_left]
    congr 1
    abel
  have ea : ⟪x 4 - x 0, sp4U x⟫ = ⟪x 4 - x 1, sp4U x⟫ - ⟪x 0 - x 1, sp4U x⟫ := hsub 4 0
  have e64 := hsub 6 4
  have e62 := hsub 6 2
  have o4 := obl_inner hD 4 (sp4U x)
  have o5 := obl_inner hD 5 (sp4U x)
  have eb := sp4_e5u x
  rw [hsub 5 0, o5] at eb
  have key := sp4_alg_aux (oblX0 x 4) (oblX0 x 5) (oblX2 x 4) (oblX2 x 5) (oblX6 x 4) (oblX6 x 5)
    ⟪x 0 - x 1, sp4U x⟫ ⟪x 2 - x 1, sp4U x⟫ ⟪x 6 - x 1, sp4U x⟫ ⟪x 4 - x 0, sp4U x⟫ h4 h5
    (T.X2_pos (v := 5) (by decide)) (T.X6_pos (v := 5) (by decide)) hGm
    (by rw [ea, o4]; ring) (by linear_combination (-1 : ℝ) * eb) (by linarith [e62, h62])
    (by linarith [ea, e64, h64])
  have hfin : ⟪x 6 - x 1, sp4U x⟫ = ⟪x 6, sp4U x⟫ - ⟪x 1, sp4U x⟫ := inner_sub_left _ _ _
  linarith [key, hfin]

/-- `B1TLet3` minus the three conjuncts that are automatic on `X6`. -/
def B1TLet4 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, sp4U x⟫ < 0 ∨
    (0 < ⟪F.N 1, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 0, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 3, sp4U x⟫)

theorem b1tLet3_of_let4 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hB4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hX6 : F.f 3 (x 6) < F.f 3 (x 2))
    (hL : B1TLet4 F) : B1TLet3 F := by
  unfold B1TLet4 at hL
  unfold B1TLet3
  rcases hL with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · have hf := sp6_f3_x6_lt_x1 F h4 hB3 hB4 hX6
    have hs := sp4_x1_lt_x6 F hnH hT h4 h5
    exact Or.inr ⟨h1, hf.ne, fun hh => (lt_asymm hh hf).elim, h2, h3, hs.ne⟩


/-- **`B1TCut4`**: the letters `B1TLet4` fail on `B1T` with `X6` (hypotheses as `B1TCut3`, plus `a5 ≥ 1`). -/
def B1TCut4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    kOm x < 0 → 1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 → 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
    0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
    F.f 3 (x 6) < F.f 3 (x 2) → ¬ B1TLet4 F

private theorem b1tCut4_of_cut3 {F : S0xFac 9 s0x_S24 x} (h : B1TCut3 F) : B1TCut4 F :=
  fun s t hd hs hnH hT hK h4 h5 hB3 hB4 hX hL =>
    h s t hd hs hnH hT hK h4 hB3 hB4 hX (b1tLet3_of_let4 F hnH hT h4 h5 hB3 hB4 hX hL)

/-- **On the hole, `B1TCut4` holds on both sides.** -/
theorem b1tCut4_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TCut4 F ∧ B1TCut4 (sym24 F) :=
  ⟨b1tCut4_of_cut3 (b1tCut3_of_hole hF).1, b1tCut4_of_cut3 (b1tCut3_of_hole hF).2⟩

end Minimality.T24.OSpec
