module

public import Minimality.Type24OffOB1Res29

/-!
# Type24OffOB1X2T60

B1T X2 tie closer X60: x2_t60 (view 5:023:+++; nopert229 notes/RISK-OFFOB1-1201.md X2 TIES SPEC). View 5:023:+++ (L = pair 0 5, pair 2 5, pair 3 5; cycle 0,2,6,4) with facet facts f5 by a5 (x60_f5, split on 1 = a5 / 1 < a5), f7 via b1tx2_f50, f8 via the N8 identity with f3 = f4 = 0 (x60_f8). Rim facts: tie (Q45TieLocusB1) plus sp4_c_pos for the first two, b1tx2_e5 for the zero fact, and kappa = <x6-x2,x2-x5> < 0 from hT and the tie identity (kappa = -|x6-x2|^2). Final call lexAny_of_view with viewOK by decide. (workflow x2-ties-v3: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

open Minimality.T24.ViewGen Minimality.T24.M4 Minimality.LexCell

def x60Cyc : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def x60U : Finset (Fin 9) := {0, 1, 4, 5}
def x60Dn : Finset (Fin 9) := {2, 3, 6, 7, 8}

theorem x60_f5 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 0 - x 5⟫ = (oblX0 x 5 - 1) * (-F.f 5 (x 0)) := by
  have T := M4.type24OfFac F
  have R5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have h := congrArg (fun v : ℝ³ => ⟪F.N 5, v⟫) R5
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 5 5 1, F.inner_sub 5 0 1, F.inner_sub 5 2 1, F.inner_sub 5 6 1, F.zero 5 1 (by decide),
    F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
  rw [F.inner_sub 5 0 5]
  linear_combination (-1 : ℝ) * h

theorem x60_f5pos (F : S0xFac 9 s0x_S24 x) (h : 1 < oblX0 x 5) : 0 < ⟪F.N 5, x 0 - x 5⟫ := by
  rw [x60_f5 F]
  exact mul_pos (by linarith) (by linarith [F.neg 5 0 (by decide)])

theorem x60_f5zero (F : S0xFac 9 s0x_S24 x) (h : oblX0 x 5 = 1) : ⟪F.N 5, x 0 - x 5⟫ = 0 := by
  rw [x60_f5 F, h]; ring

theorem x60_f7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) : ⟪F.N 7, x 0 - x 5⟫ < 0 := by
  have := b1tx2_f50 F hd hs1
  rw [F.inner_sub 7 0 5]
  linarith

theorem x60_f8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (ht : 0 < t) :
    ⟪F.N 8, x 0 - x 5⟫ < 0 := by
  have h := congrArg (fun v : ℝ³ => ⟪F.N 8, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.inner_sub 8 5 0, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at h
  have hneg := F.neg 8 0 (by decide)
  have key : t * (F.f 8 (x 5) - F.f 8 (x 0)) = (1 - s) * (-F.f 8 (x 0)) := by
    linear_combination (-1 : ℝ) * h
  have hpos : 0 < t * (F.f 8 (x 5) - F.f 8 (x 0)) := by
    rw [key]; exact mul_pos (by linarith) (by linarith)
  have h5 := pos_of_mul_pos_right hpos ht.le
  rw [F.inner_sub 8 0 5]
  linarith

theorem x2_t60 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hR : ResB1T x s) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (hT : ⟪x 6 - x 0, x 6 - x 2⟫ = 0) : Gen.LexAny F := by
  have hs1 : s < 1 := hR.2.1
  have hnH : ¬ HlexB1 x := hR.2.2.2.1
  have hTie : Q45TieLocusB1 x := hR.2.2.2.2
  have e5 : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := b1tx2_e5 hTie
  have hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := sp4_c_pos F hnH
  have hn : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hz : ⟪x 6 - x 2, x 0 - x 5⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
    linarith [real_inner_comm (x 6 - x 2) (x 5 - x 0)]
  have hkap : ⟪x 6 - x 2, x 2 - x 5⟫ < 0 := by
    have key : ⟪x 6 - x 2, x 2 - x 5⟫
        = -⟪x 6 - x 2, x 6 - x 2⟫ + ⟪x 6 - x 0, x 6 - x 2⟫ - ⟪x 5 - x 0, x 6 - x 2⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      linarith [real_inner_comm (x 2) (x 6), real_inner_comm (x 5) (x 6),
        real_inner_comm (x 2) (x 5), real_inner_comm (x 0) (x 6), real_inner_comm (x 0) (x 2)]
    rw [key, hT, e5]
    linarith
  have h2 : ⟪x 2 - x 0, x 0 - x 5⟫ = -⟪x 2 - x 0, x 5 - x 0⟫ := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have h4 : ⟪x 4 - x 0, x 0 - x 5⟫ = -⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have a2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := inner_sub_left _ _ _
  have a4 : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := inner_sub_left _ _ _
  have b2' : ⟪x 2 - x 0, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫ - ⟪x 0, x 0 - x 5⟫ := inner_sub_left _ _ _
  have b4' : ⟪x 4 - x 0, x 0 - x 5⟫ = ⟪x 4, x 0 - x 5⟫ - ⟪x 0, x 0 - x 5⟫ := inner_sub_left _ _ _
  have tie2 : ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := hTie.1
  have r1 : ⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by linarith
  have r2 : ⟪x 4, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by linarith
  have r3 : ⟪x 6, x 0 - x 5⟫ = ⟪x 2, x 0 - x 5⟫ := by
    have h7 : ⟪x 6 - x 2, x 0 - x 5⟫ = ⟪x 6, x 0 - x 5⟫ - ⟪x 2, x 0 - x 5⟫ := inner_sub_left _ _ _
    linarith
  have r4 : ⟪x 6, x 2 - x 5⟫ < ⟪x 2, x 2 - x 5⟫ := by
    have h8 : ⟪x 6 - x 2, x 2 - x 5⟫ = ⟪x 6, x 2 - x 5⟫ - ⟪x 2, x 2 - x 5⟫ := inner_sub_left _ _ _
    linarith
  have f7 : ⟪F.N 7, x 0 - x 5⟫ < 0 := x60_f7 F hd hs1
  have f8 : ⟪F.N 8, x 0 - x 5⟫ < 0 := x60_f8 F hd hs1 ht
  have hrf : RimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] := by
    unfold RimFacts CnfP AllP AnyP
    exact ⟨r1, r2, r3, r4⟩
  rcases h5.eq_or_lt with h | h
  · have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .zero), (7, 0, .neg), (8, 0, .neg)] := by
      unfold FacFacts AllP
      exact ⟨x60_f5zero F h.symm, f7, f8⟩
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x60Cyc x60U x60Dn
      [(5, 0, .zero), (7, 0, .neg), (8, 0, .neg)] hff
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
      [] trivial [] trivial (by decide)
  · have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] := by
      unfold FacFacts AllP
      exact ⟨x60_f5pos F h, f7, f8⟩
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x60Cyc x60U x60Dn
      [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] hff
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
      [] trivial [] trivial (by decide)

end Minimality.T24.OSpec
