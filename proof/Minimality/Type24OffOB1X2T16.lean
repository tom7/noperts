module

public import Minimality.Type24OffOB1Res29

/-!
# Type24OffOB1X2T16

B1T X2 tie closer X16: x2_t16 (view 5:023:+++; nopert229 notes/RISK-OFFOB1-1201.md X2 TIES SPEC). Final call lexAny_of_view with view L = ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5], cycle ![0,2,6,4], viewOK by decide (Vcheck). Only the a5 > 1 variant is needed: a5 = 1 is contradictory (x16_kappa: (a5-1)*<x0-x1,w> = b5*<w,w> with b5 > 0 from X2_pos). Facet facts: f5 x5 = a5 f5 x0 (inner rep with N5, zeros at 1,2,6) gives <N5,x0-x5> > 0; f7 from b1tx2_f50; f8 by the same argument with zeros at 3,4 and s < 1. Rim facts from sp4_c_pos, the tie Q45TieLocusB1, and b1tx2_e5. Kappa: <x2-x5,x6-x2> = -n - u0 < 0 from the representation of x5 with w = x6-x2. (workflow x2-ties-v3: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

def x16Rim : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

theorem x16_view : viewOK ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] x16Rim
    ({0, 1, 4, 5} : Finset (Fin 9)) ({2, 3, 6, 7, 8} : Finset (Fin 9))
    [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)]
    [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] [] [] = true := by
  decide

/-- `<x v - x 0, x 0 - x 5> = - <x v - x 0, x 5 - x 0>`. -/
theorem x16_neg (v : Fin 7) :
    ⟪x v - x 0, x 0 - x 5⟫ = -⟪x v - x 0, x 5 - x 0⟫ := by
  rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]

theorem x16_f5 (F : S0xFac 9 s0x_S24 x) : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
  have T := M4.type24OfFac F
  have R5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have h := congrArg (fun v : ℝ³ => ⟪F.N 5, v⟫) R5
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 5 1 (by decide),
    F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
  linear_combination h

theorem x16_f5pos (F : S0xFac 9 s0x_S24 x) (h5 : 1 < oblX0 x 5) : 0 < ⟪F.N 5, x 0 - x 5⟫ := by
  rw [F.inner_sub 5 0 5, x16_f5 F]
  have n0 := F.neg 5 0 (by decide)
  have h1 : 1 - oblX0 x 5 < 0 := by linarith
  have := mul_pos_of_neg_of_neg h1 n0
  nlinarith

theorem x16_f7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) : ⟪F.N 7, x 0 - x 5⟫ < 0 := by
  rw [F.inner_sub 7 0 5]
  have := b1tx2_f50 F hd hs1
  linarith

theorem x16_f8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (ht : 0 < t) :
    ⟪F.N 8, x 0 - x 5⟫ < 0 := by
  have h := congrArg (fun v => ⟪F.N 8, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at h
  have n0 := F.neg 8 0 (by decide)
  have key : t * (F.f 8 (x 5) - F.f 8 (x 0)) = (s - 1) * F.f 8 (x 0) := by
    linear_combination (-1 : ℝ) * h
  have hp : 0 < (s - 1) * F.f 8 (x 0) := mul_pos_of_neg_of_neg (by linarith) n0
  have hq : 0 < t * (F.f 8 (x 5) - F.f 8 (x 0)) := by rw [key]; exact hp
  have hr := pos_of_mul_pos_right hq ht.le
  rw [F.inner_sub 8 0 5]
  linarith

theorem x16_r2 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    ⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
  have c := sp4_c_pos F hnH
  have e := x16_neg (x := x) 2
  have h' : ⟪x 2 - x 0, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫ - ⟪x 0, x 0 - x 5⟫ := by
    rw [inner_sub_left]
  have T2 := hT.1
  have e2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left]; rw [T2]
  rw [e2] at e
  linarith

theorem x16_r4 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) :
    ⟪x 4, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
  have c := sp4_c_pos F hnH
  have e := x16_neg (x := x) 4
  have h' : ⟪x 4 - x 0, x 0 - x 5⟫ = ⟪x 4, x 0 - x 5⟫ - ⟪x 0, x 0 - x 5⟫ := by
    rw [inner_sub_left]
  linarith

theorem x16_r6 (hT : Q45TieLocusB1 x) :
    ⟪x 6, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫ := by
  have e' : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by
    rw [real_inner_comm]; exact b1tx2_e5 hT
  have h : ⟪x 6 - x 2, x 0 - x 5⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right, e', neg_zero]
  rw [inner_sub_left] at h
  linarith

theorem x16_kappa (F : S0xFac 9 s0x_S24 x) (hT : ⟪x 1 - x 6, x 6 - x 2⟫ = 0)
    (hR' : ⟪x 5 - x 0, x 6 - x 2⟫ = 0) (hb5 : 0 < oblX2 x 5) (h5 : 1 ≤ oblX0 x 5) :
    1 < oblX0 x 5 ∧ ⟪x 2 - x 5, x 6 - x 2⟫ < 0 := by
  have T := M4.type24OfFac F
  have R5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hn : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (Minimality.T24.ViewGen.sub_ne_zero_of_ne F (by decide))
  have hu6 : ⟪x 6 - x 1, x 6 - x 2⟫ = 0 := by
    rw [show x 6 - x 1 = -(x 1 - x 6) by abel, inner_neg_left, hT, neg_zero]
  have hu2 : ⟪x 2 - x 1, x 6 - x 2⟫ = -⟪x 6 - x 2, x 6 - x 2⟫ := by
    have e : x 2 - x 1 = (x 6 - x 1) - (x 6 - x 2) := by abel
    rw [e, inner_sub_left, hu6, zero_sub]
  have hu0 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫ := by
    have e : x 5 - x 1 = (x 5 - x 0) + (x 0 - x 1) := by abel
    rw [e, inner_add_left, hR', zero_add]
  have hrep := congrArg (fun v : ℝ³ => ⟪v, x 6 - x 2⟫) R5
  simp only [inner_add_left, real_inner_smul_left] at hrep
  have key : (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 6 - x 2⟫
      = oblX2 x 5 * ⟪x 6 - x 2, x 6 - x 2⟫ := by
    linear_combination hu0 - hrep - oblX2 x 5 * hu2 - oblX6 x 5 * hu6
  have ha : 1 < oblX0 x 5 := by
    rcases h5.eq_or_lt with h | h
    · exfalso
      rw [← h] at key
      nlinarith [mul_pos hb5 hn]
    · exact h
  refine ⟨ha, ?_⟩
  have hk : ⟪x 2 - x 5, x 6 - x 2⟫
      = -⟪x 6 - x 2, x 6 - x 2⟫ - ⟪x 0 - x 1, x 6 - x 2⟫ := by
    have e : x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) := by abel
    rw [e, inner_sub_left, hu2, hu0]
  have e2 : (oblX0 x 5 - 1) * (-⟪x 6 - x 2, x 6 - x 2⟫ - ⟪x 0 - x 1, x 6 - x 2⟫)
      = -(⟪x 6 - x 2, x 6 - x 2⟫ * (oblX0 x 5 - 1 + oblX2 x 5)) := by
    linear_combination (-1 : ℝ) * key
  have hpos : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ * (oblX0 x 5 - 1 + oblX2 x 5) :=
    mul_pos hn (by linarith)
  have hm : (oblX0 x 5 - 1) * (-⟪x 6 - x 2, x 6 - x 2⟫ - ⟪x 0 - x 1, x 6 - x 2⟫) < 0 := by
    rw [e2]; linarith
  rw [hk]
  exact neg_of_mul_neg_right hm (by linarith)

theorem x2_t16 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hR : ResB1T x s) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (hT : ⟪x 1 - x 6, x 6 - x 2⟫ = 0) : Gen.LexAny F := by
  have hs1 : s < 1 := hR.2.1
  have hnH : ¬ HlexB1 x := hR.2.2.2.1
  have hQ : Q45TieLocusB1 x := hR.2.2.2.2
  have hb5 : 0 < oblX2 x 5 := (M4.type24OfFac F).X2_pos (v := 5) (by decide)
  have hR' : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := b1tx2_e5 hQ
  obtain ⟨ha, hk⟩ := x16_kappa F hT hR' hb5 h5
  have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] := by
    unfold FacFacts AllP
    exact ⟨x16_f5pos F ha, x16_f7 F hd hs1, x16_f8 F hd hs1 ht⟩
  have hrf : RimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨x16_r2 F hnH hQ, x16_r4 F hnH, x16_r6 hQ, ?_⟩
    show ⟪x 6, x 2 - x 5⟫ < ⟪x 2, x 2 - x 5⟫
    have e : ⟪x 6, x 2 - x 5⟫ - ⟪x 2, x 2 - x 5⟫ = ⟪x 2 - x 5, x 6 - x 2⟫ := by
      rw [← inner_sub_left, real_inner_comm]
    linarith
  exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x16Rim
    ({0, 1, 4, 5} : Finset (Fin 9)) ({2, 3, 6, 7, 8} : Finset (Fin 9))
    [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] hff
    [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
    [] trivial [] trivial x16_view

end Minimality.T24.OSpec
