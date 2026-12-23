module

public import MathlibSubset
public import Minimality.Type24OffOB1K0Asm

/-!
# Type24OffOB1K0TieW1

ResK0K leaf T1: lexAny_of_w1_tie. View L = lex(x2-x5, x3-x5, x0-x5), cycle 0,2,3,4, lf = [(4,true)], rf = three Radon clauses. Facets: f1(x2-x5) > 0 and f8(x2-x5) = 0 from Tcol a5(x6-x4) = a4(x2-x5) (frame expansion plus hD and k0_Kaff_zero). Level 1 of facet 4 is (1-t) f4(x0-x5), and level 2 is f4(x0-x5) > 0, so LexPos3 splits on t < 1 versus t = 1. Rim clauses come from the identity (s+t-1)(z0-z4)+(z3-z4) = t(z5-z4) and the sign of z5-z4 from hI.2.2. The final call is lexAny_of_view with hok by decide. (workflow k0-leaves-v2: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def t1Cyc : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def t1U : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
def t1Dn : Finset (Fin 9) := {2, 3, 6}

private theorem t1_a4 (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 4 :=
  (M4.type24OfFac F).X0_pos (v := 4) (by decide)

private theorem t1_a5 (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 5 :=
  (M4.type24OfFac F).X0_pos (v := 5) (by decide)

private theorem t1_vec (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) :
    oblX0 x 5 • (x 6 - x 4) = oblX0 x 4 • (x 2 - x 5) := by
  have T := M4.type24OfFac F
  have hK : oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1) = 0 :=
    k0_Kaff_zero F hkJ
  have hD' : oblX0 x 4 * (oblX2 x 5 - 1) - oblX0 x 5 * oblX2 x 4 = 0 := hD
  have z1 : oblX0 x 5 * oblX2 x 4 - oblX0 x 4 * (oblX2 x 5 - 1) = 0 := by
    linear_combination (-1 : ℝ) * hD'
  have z2 : oblX0 x 5 * (oblX6 x 4 - 1) - oblX0 x 4 * oblX6 x 5 = 0 := by
    linear_combination hK - z1
  have R4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have R5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have V : oblX0 x 5 • (x 6 - x 4) - oblX0 x 4 • (x 2 - x 5)
      = (-(oblX0 x 5 * oblX2 x 4 - oblX0 x 4 * (oblX2 x 5 - 1))) • (x 2 - x 1)
        + (-(oblX0 x 5 * (oblX6 x 4 - 1) - oblX0 x 4 * oblX6 x 5)) • (x 6 - x 1) := by
    linear_combination (norm := module) (-oblX0 x 5) • R4 + oblX0 x 4 • R5
  have key : oblX0 x 5 • (x 6 - x 4) - oblX0 x 4 • (x 2 - x 5) = 0 := by
    rw [V, z1, z2]; simp
  exact sub_eq_zero.1 key

private theorem t1_inner (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) (t : Fin 9) :
    oblX0 x 5 * ⟪F.N t, x 6 - x 4⟫ = oblX0 x 4 * ⟪F.N t, x 2 - x 5⟫ := by
  have h := congrArg (fun v : ℝ³ => ⟪F.N t, v⟫) (t1_vec F hkJ hD)
  simpa only [real_inner_smul_right] using h

private theorem t1_xzero (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) (t : Fin 9) (h6 : F.f t (x 6) = 0) (h4 : F.f t (x 4) = 0) :
    ⟪F.N t, x 2 - x 5⟫ = 0 := by
  have hi := t1_inner F hkJ hD t
  have h := F.inner_sub t 6 4
  rw [h6, h4, sub_self] at h
  rw [h, mul_zero] at hi
  rcases mul_eq_zero.1 hi.symm with h' | h'
  · exact absurd h' (t1_a4 F).ne'
  · exact h'

private theorem t1_f1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) : 0 < ⟪F.N 1, x 2 - x 5⟫ := by
  have hi := t1_inner F hkJ hD 1
  have h6 := F.inner_sub 1 6 4
  rw [F.zero 1 6 (by decide)] at h6
  have hn := F.neg 1 4 (by decide)
  have hp : 0 < oblX0 x 4 * ⟪F.N 1, x 2 - x 5⟫ := by
    rw [← hi, h6]
    exact mul_pos (t1_a5 F) (by linarith)
  exact pos_of_mul_pos_right hp (t1_a4 F).le

private theorem t1_f8 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) : ⟪F.N 8, x 2 - x 5⟫ = 0 :=
  t1_xzero F hkJ hD 8 (F.zero 8 6 (by decide)) (F.zero 8 4 (by decide))

private theorem t1_f4z (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) : ⟪F.N 4, x 2 - x 5⟫ = 0 :=
  t1_xzero F hkJ hD 4 (F.zero 4 6 (by decide)) (F.zero 4 4 (by decide))

private theorem t1_b (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 4, x 3 - x 5⟫ = (1 - t) * ⟪F.N 4, x 0 - x 5⟫ := by
  have hv : x 3 - x 5 = s • (x 4 - x 0) + (1 - t) • (x 0 - x 5) := by
    rw [show x 3 - x 5 = (x 3 - x 0) + (x 0 - x 5) by abel, hdec]; module
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 4 4 0, F.inner_sub 4 0 5,
    F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
  ring

private theorem t1_c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 0 - x 5⟫ := by
  rw [F.inner_sub 4 0 5, F.zero 4 0 (by decide)]
  have := F.neg 4 5 (by decide)
  linarith

private theorem t1_lf (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hD : k0DK x = 0) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : t ≤ 1) :
    0 < ⟪F.N 4, x 2 - x 5⟫ ∨ (⟪F.N 4, x 2 - x 5⟫ = 0 ∧
      (0 < ⟪F.N 4, x 3 - x 5⟫ ∨ (⟪F.N 4, x 3 - x 5⟫ = 0 ∧ 0 < ⟪F.N 4, x 0 - x 5⟫))) := by
  have e0 := t1_f4z F hkJ hD
  have hb := t1_b F hdec
  have hc := t1_c F
  right
  refine ⟨e0, ?_⟩
  rcases ht1.lt_or_eq with h | h
  · left; rw [hb]; exact mul_pos (by linarith) hc
  · right; refine ⟨?_, hc⟩; rw [hb, h]; ring

private theorem t1_E (F : S0xFac 9 s0x_S24 x) (hI : K0RegI F) : 0 < ⟪x 5 - x 4, x 2 - x 5⟫ := by
  obtain ⟨-, -, h⟩ := hI
  have e : x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) := by abel
  rw [e, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [real_inner_comm (x 2 - x 4) (x 5 - x 4)]

private theorem t1_rims (F : S0xFac 9 s0x_S24 x) (hI : K0RegI F) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) :
    ⟪x 4, x 2 - x 5⟫ < ⟪x 2, x 2 - x 5⟫ ∧
    (⟪x 4, x 2 - x 5⟫ < ⟪x 0, x 2 - x 5⟫ ∨ ⟪x 4, x 2 - x 5⟫ < ⟪x 3, x 2 - x 5⟫) ∧
    (⟪x 0, x 2 - x 5⟫ < ⟪x 2, x 2 - x 5⟫ ∨ ⟪x 3, x 2 - x 5⟫ < ⟪x 2, x 2 - x 5⟫) := by
  have hE := t1_E F hI
  have hE' : 0 < ⟪x 5, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫ := by rw [← inner_sub_left]; exact hE
  have hW : 0 < ⟪x 2 - x 5, x 2 - x 5⟫ :=
    real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have e52 : ⟪x 2, x 2 - x 5⟫ - ⟪x 5, x 2 - x 5⟫ = ⟪x 2 - x 5, x 2 - x 5⟫ := by
    rw [← inner_sub_left]
  have hr : ⟪x 3 - x 0, x 2 - x 5⟫
      = s * ⟪x 4 - x 0, x 2 - x 5⟫ + t * ⟪x 5 - x 0, x 2 - x 5⟫ := by
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [inner_sub_left] at hr
  have hm : 0 < s + t - 1 := by linarith
  have key : (s + t - 1) * (⟪x 0, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫)
      + (⟪x 3, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫)
      = t * (⟪x 5, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫) := by
    linear_combination hr
  have key3 : (s + t - 1) * (⟪x 2, x 2 - x 5⟫ - ⟪x 0, x 2 - x 5⟫)
      + (⟪x 2, x 2 - x 5⟫ - ⟪x 3, x 2 - x 5⟫)
      = s * (⟪x 2, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫) + t * (⟪x 2, x 2 - x 5⟫ - ⟪x 5, x 2 - x 5⟫) := by
    linear_combination (-1 : ℝ) * hr
  have p1 : 0 < s * (⟪x 2, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫) := mul_pos hs (by linarith)
  have p2 : 0 < t * (⟪x 2, x 2 - x 5⟫ - ⟪x 5, x 2 - x 5⟫) := mul_pos ht (by linarith)
  have q2 : 0 < t * (⟪x 5, x 2 - x 5⟫ - ⟪x 4, x 2 - x 5⟫) := mul_pos ht hE'
  refine ⟨by linarith, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨h0, h3⟩ := hc
    nlinarith [mul_nonneg hm.le (sub_nonneg.2 h0)]
  · by_contra hc
    push Not at hc
    obtain ⟨h0, h3⟩ := hc
    nlinarith [mul_nonneg hm.le (sub_nonneg.2 h0)]

theorem lexAny_of_w1_tie (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hI : K0RegI F) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hD : k0DK x = 0)
    (ht1 : t ≤ 1) : Gen.LexAny F := by
  have hff : FacFacts F ![Lev.pair 2 5, Lev.pair 3 5, Lev.pair 0 5] ![0, 0, 0]
      [(1, 0, .pos), (8, 0, .zero)] := by
    unfold FacFacts AllP
    exact ⟨t1_f1 F hkJ hD, t1_f8 F hkJ hD⟩
  have hrf : RimFacts F ![Lev.pair 2 5, Lev.pair 3 5, Lev.pair 0 5] ![0, 0, 0]
      [[(4, 2, 0, .neg)], [(4, 0, 0, .neg), (4, 3, 0, .neg)], [(0, 2, 0, .neg), (3, 2, 0, .neg)]] := by
    obtain ⟨r1, r2, r3⟩ := t1_rims F hI hdec hs ht hst
    unfold RimFacts CnfP AllP AnyP
    exact ⟨r1, r2, r3⟩
  have hlf : LexFacFacts F ![Lev.pair 2 5, Lev.pair 3 5, Lev.pair 0 5] ![0, 0, 0] [(4, true)] := by
    unfold LexFacFacts AllP FacLex
    exact t1_lf F hkJ hD hdec ht1
  exact lexAny_of_view F ![Lev.pair 2 5, Lev.pair 3 5, Lev.pair 0 5] ![0, 0, 0] t1Cyc t1U t1Dn
    [(1, 0, .pos), (8, 0, .zero)] hff
    [[(4, 2, 0, .neg)], [(4, 0, 0, .neg), (4, 3, 0, .neg)], [(0, 2, 0, .neg), (3, 2, 0, .neg)]] hrf
    [(4, true)] hlf [] trivial (by decide)

end Minimality.T24.OSpec
