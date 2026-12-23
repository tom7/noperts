module

public import MathlibSubset
public import Minimality.Type24OffOB1K0Asm
public import Minimality.Type24OffOB1K0Branch2b2

/-!
# Type24OffOB1K0TieGap

ResK0K assembly leaf M7: lexAny_of_v4036_tiegap. View 4:036 = lex(x0-x4, x3-x4, x6-x4), rim (0,5,2,6) at level 1 only. Facets: 0,1,2,3,4,8 by membership; 5, 6, 7 explicit: facet 5 from a4 > 1 and f5(x0) < 0; facet 6 from hdec and f6(x3) = f6(x5) = 0; facet 7 from the oblique rep of x3 with f7(x3) = 0 and K_aff = 0 (linear_combination). Rim z0>z5 from (1+s-t)(z0-z5) = (w3-w5) + s|x0-x4|^2 + (1-t)|x5-x0|^2; z0>z6 and z2<z5 from the decomposition (k0_dec2 and K0DecK) with B = <x0-x4,x5-x4> < 0. Compiles, exit 0, axioms propext, Classical.choice, Quot.sound. (workflow k0-leaves-haiku-escalation, haiku:PARTIAL).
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

def m7Cyc : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def m7U : Finset (Fin 9) := {0, 1, 2, 5}
def m7Dn : Finset (Fin 9) := {3, 4, 6, 7, 8}

private theorem m7_radon {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ³) :
    ⟪w, x 3 - x 0⟫ = s * ⟪w, x 4 - x 0⟫ + t * ⟪w, x 5 - x 0⟫ := by
  rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]

private theorem m7_NN (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, F.N 3⟫ := by
  apply real_inner_self_pos.2
  intro h0
  have h := F.hN 3 (x 6) (x 4)
  rw [h0, inner_zero_left, F.zero 3 4 (by decide)] at h
  have := F.neg 3 6 (by decide)
  linarith

private theorem m7_fac5 (F : S0xFac 9 s0x_S24 x) (ha : 1 < oblX0 x 4) : 0 < ⟪F.N 5, x 0 - x 4⟫ := by
  have e4 := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4
  have h := F.hN 5 (x 0) (x 4)
  have h0 := F.neg 5 0 (by decide)
  linarith only [mul_pos (sub_pos.2 ha) (neg_pos.2 h0), e4, h, ha, h0]

private theorem m7_fac6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : t < 1) : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
  have h3 := F.hN 6 (x 3) (x 0)
  have h5 := F.hN 6 (x 5) (x 0)
  have h4 := F.hN 6 (x 4) (x 0)
  have hr := m7_radon hdec (F.N 6)
  rw [F.zero 6 3 (by decide)] at h3
  rw [F.zero 6 5 (by decide)] at h5
  have f0 := F.neg 6 0 (by decide)
  have hneg : ⟪F.N 6, x 0 - x 4⟫ = -⟪F.N 6, x 4 - x 0⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [← h5, ← h3] at hr
  have hP : s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * (-F.f 6 (x 0)) := by
    linear_combination (-1 : ℝ) * hr
  have hpos : 0 < s * ⟪F.N 6, x 4 - x 0⟫ := by
    rw [hP]; exact mul_pos (by linarith) (neg_pos.2 f0)
  have hP' : 0 < ⟪F.N 6, x 4 - x 0⟫ := pos_of_mul_pos_right hpos hs.le
  rw [hneg]; linarith

private theorem m7_fac7 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (ht1 : t ≤ 1) (h4 : 1 ≤ oblX0 x 4) : ⟪F.N 7, x 0 - x 4⟫ < 0 := by
  have T := M4.type24OfFac F
  have hK : oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) - oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1) = 0 :=
    k0_Kaff_zero F hkJ
  have hu : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have R4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have R5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hv3 : x 3 - x 1 = (1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) • (x 0 - x 1)
      + (s * oblX2 x 4 + t * oblX2 x 5) • (x 2 - x 1) + (s * oblX6 x 4 + t * oblX6 x 5) • (x 6 - x 1) := by
    have h3 : x 3 - x 1 = (x 0 - x 1) + s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) := by
      have h1 : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
      rw [h1, hdec]; module
    rw [h3, R4, R5]; module
  have hN3 := F.hN 7 (x 3) (x 1)
  rw [F.zero 7 3 (by decide), hv3] at hN3
  simp only [inner_add_right, real_inner_smul_right] at hN3
  have i0 := F.hN 7 (x 0) (x 1)
  have i2 := F.hN 7 (x 2) (x 1)
  have i6 := F.hN 7 (x 6) (x 1)
  rw [F.zero 7 2 (by decide)] at i2
  rw [F.zero 7 6 (by decide)] at i6
  rw [← i0, ← i2, ← i6] at hN3
  have hE : F.f 7 (x 1) + (1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * (F.f 7 (x 0) - F.f 7 (x 1))
      - (s * oblX2 x 4 + t * oblX2 x 5 + (s * oblX6 x 4 + t * oblX6 x 5)) * F.f 7 (x 1) = 0 := by
    linear_combination (-1 : ℝ) * hN3
  have hg4 : F.f 7 (x 4) = oblX0 x 4 * F.f 7 (x 0)
      + (1 - oblX0 x 4 - oblX2 x 4 - oblX6 x 4) * F.f 7 (x 1) := by
    rw [fac_eval F 7 4, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  have hDv : ⟪F.N 7, x 0 - x 4⟫ = (1 - oblX0 x 4) * F.f 7 (x 0)
      - (1 - oblX0 x 4 - oblX2 x 4 - oblX6 x 4) * F.f 7 (x 1) := by
    have h := F.hN 7 (x 0) (x 4)
    rw [hg4] at h
    linear_combination (-1 : ℝ) * h
  have key : (s * oblX0 x 4 + t * oblX0 x 5) * ⟪F.N 7, x 0 - x 4⟫
      = ((1 - t) * oblX0 x 4 + t * oblX0 x 5) * F.f 7 (x 0) := by
    linear_combination (s * oblX0 x 4 + t * oblX0 x 5) * hDv + (-oblX0 x 4) * hE
      + (t * F.f 7 (x 1)) * hK
  have hf0 := F.neg 7 0 (by decide)
  have hp1 : 0 ≤ oblX0 x 4 := by linarith
  have hpos : 0 < (1 - t) * oblX0 x 4 + t * oblX0 x 5 := by
    linarith only [mul_nonneg (sub_nonneg.2 ht1) hp1, mul_pos ht hu, ht1, hp1, ht, hu]
  have hsp : 0 < s * oblX0 x 4 + t * oblX0 x 5 := by
    linarith only [mul_pos hs (by linarith : (0:ℝ) < oblX0 x 4), mul_pos ht hu, h4, hs, ht,
      hu]
  have hR : ((1 - t) * oblX0 x 4 + t * oblX0 x 5) * F.f 7 (x 0) < 0 := mul_neg_of_pos_of_neg hpos hf0
  rw [← key] at hR
  exact neg_of_mul_neg_right hR hsp.le

private theorem m7_rim (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hI : K0RegI F) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (hst : 1 < s + t) (ht1 : t < 1)
    (hw3 : ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫) :
    ⟪x 5, x 0 - x 4⟫ < ⟪x 0, x 0 - x 4⟫ ∧ ⟪x 6, x 0 - x 4⟫ < ⟪x 0, x 0 - x 4⟫ ∧
      ⟪x 2, x 0 - x 4⟫ < ⟪x 5, x 0 - x 4⟫ := by
  obtain ⟨hdecK, hT6, hT2⟩ := hI
  have hdec2 := k0_dec2 F hkJ hdecK
  have hNN := m7_NN F
  have hL : 0 < ⟪x 5 - x 4, x 5 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hn : 0 < ‖x 5 - x 4‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq]; exact hL
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hQ : 0 ≤ ⟪(x 5 - x 4) - (x 0 - x 4), (x 5 - x 4) - (x 0 - x 4)⟫ := real_inner_self_nonneg
  have cB : ⟪x 5 - x 4, x 0 - x 4⟫ = ⟪x 0 - x 4, x 5 - x 4⟫ := real_inner_comm _ _
  have hv : x 3 - x 5 = s • (-(x 0 - x 4)) + t • ((x 5 - x 4) - (x 0 - x 4)) + ((x 0 - x 4) - (x 5 - x 4)) := by
    have h1 : x 3 - x 5 = (x 3 - x 0) + (x 0 - x 4) - (x 5 - x 4) := by abel
    rw [h1, hdec]; module
  have hW : ⟪x 3 - x 5, x 5 - x 4⟫ = (1 - s - t) * ⟪x 0 - x 4, x 5 - x 4⟫
      + (t - 1) * ⟪x 5 - x 4, x 5 - x 4⟫ := by
    rw [hv]; simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]; ring
  have hWpos : 0 < ⟪x 3 - x 5, x 5 - x 4⟫ := by rw [inner_sub_left]; linarith
  have hB : ⟪x 0 - x 4, x 5 - x 4⟫ < 0 := by
    by_contra hB0
    push Not at hB0
    linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ s + t - 1) hB0,
      mul_nonneg (sub_nonneg.2 ht1.le) hL.le, hst, hW, hWpos, hB0, ht1, hL]
  have hQ' : ⟪(x 5 - x 4) - (x 0 - x 4), (x 5 - x 4) - (x 0 - x 4)⟫
      = ⟪x 5 - x 4, x 5 - x 4⟫ - 2 * ⟪x 0 - x 4, x 5 - x 4⟫ + ⟪x 0 - x 4, x 0 - x 4⟫ := by
    rw [inner_sub_left (x 5 - x 4) (x 0 - x 4), inner_sub_right (x 5 - x 4) (x 5 - x 4) (x 0 - x 4), inner_sub_right (x 0 - x 4) (x 5 - x 4) (x 0 - x 4)]
    linarith [real_inner_comm (x 0 - x 4) (x 5 - x 4)]
  have e1 : (1 + s - t) * (⟪x 0 - x 4, x 0 - x 4⟫ - ⟪x 0 - x 4, x 5 - x 4⟫)
      = ⟪x 3 - x 5, x 5 - x 4⟫ + s * ⟪x 0 - x 4, x 0 - x 4⟫
        + (1 - t) * ⟪(x 5 - x 4) - (x 0 - x 4), (x 5 - x 4) - (x 0 - x 4)⟫ := by
    rw [hQ', hW]; ring
  have hz5 : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ - ⟪x 0 - x 4, x 5 - x 4⟫ := by
    have hp : 0 < 1 + s - t := by linarith
    have hpos : 0 < (1 + s - t) * (⟪x 0 - x 4, x 0 - x 4⟫ - ⟪x 0 - x 4, x 5 - x 4⟫) := by
      rw [e1]; linarith only [mul_pos hs hA, mul_nonneg (sub_nonneg.2 ht1.le) hQ, hWpos, hs, hA, ht1, hQ]
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg hp.le (neg_nonneg.2 hc), hA, hB, hc]
  -- decomposition inner products with a = x 0 - x 4
  have n3a : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    have h := F.hN 3 (x 0) (x 4)
    rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at h
    linarith
  have c6 := congrArg (fun v : ℝ³ => ⟪v, x 0 - x 4⟫) hdecK
  simp only [inner_add_left, real_inner_smul_left] at c6
  rw [n3a, mul_zero, add_zero, cB] at c6
  have c2 := congrArg (fun v : ℝ³ => ⟪v, x 0 - x 4⟫) hdec2
  simp only [inner_add_left, real_inner_smul_left] at c2
  rw [n3a, mul_zero, add_zero, cB] at c2
  have hD6 : ⟪x 6 - x 4, x 0 - x 4⟫ < 0 := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (mul_pos hn hNN).le h, mul_neg_of_pos_of_neg (mul_pos hT6 hNN) hB,
      c6, hn, hNN, h, hT6, hB]
  have hD2 : ⟪x 2 - x 4, x 0 - x 4⟫ - ⟪x 0 - x 4, x 5 - x 4⟫ < 0 := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (mul_pos hn hNN).le h,
      mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hT2) hNN) hB, c2, hn, hNN, h, hT2, hB]
  have hz6 : 0 < ⟪x 0 - x 6, x 0 - x 4⟫ := by
    rw [show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left]
    linarith
  have hz25 : ⟪x 2 - x 5, x 0 - x 4⟫ < 0 := by
    rw [show x 2 - x 5 = (x 2 - x 4) - (x 5 - x 4) by abel, inner_sub_left, cB]
    linarith
  have h05 : ⟪x 0 - x 5, x 0 - x 4⟫ = ⟪x 0 - x 4, x 0 - x 4⟫ - ⟪x 0 - x 4, x 5 - x 4⟫ := by
    rw [show x 0 - x 5 = (x 0 - x 4) - (x 5 - x 4) by abel, inner_sub_left, cB]
  refine ⟨?_, ?_, ?_⟩
  · have := hz5; rw [← h05, inner_sub_left] at this; linarith
  · have := hz6; rw [inner_sub_left] at this; linarith
  · have := hz25; rw [inner_sub_left] at this; linarith

theorem lexAny_of_v4036_tiegap (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hI : K0RegI F) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (ht : 0 < t) (hst : 1 < s + t) (h4 : 1 < oblX0 x 4)
    (ht1 : t < 1) (hw3 : ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫) : Gen.LexAny F := by
  obtain ⟨r1, r2, r3⟩ := m7_rim F hkJ hI hdec hs hst ht1 hw3
  have f5 := m7_fac5 F h4
  have f6 := m7_fac6 F hdec hs ht1
  have f7 := m7_fac7 F hkJ hdec hs ht ht1.le (by linarith)
  have hff : FacFacts F ![Lev.pair 0 4, Lev.pair 3 4, Lev.pair 6 4] ![0, 0, 0]
      [(5, 0, .pos), (6, 0, .neg), (7, 0, .neg)] := by
    unfold FacFacts AllP; exact ⟨f5, f6, f7⟩
  have hrf : RimFacts F ![Lev.pair 0 4, Lev.pair 3 4, Lev.pair 6 4] ![0, 0, 0]
      [[(0, 5, 0, .pos)], [(0, 6, 0, .pos)], [(2, 5, 0, .neg)]] := by
    unfold RimFacts CnfP AllP AnyP; exact ⟨r1, r2, r3⟩
  exact lexAny_of_view F ![Lev.pair 0 4, Lev.pair 3 4, Lev.pair 6 4] ![0, 0, 0] m7Cyc m7U m7Dn
    [(5, 0, .pos), (6, 0, .neg), (7, 0, .neg)] hff
    [[(0, 5, 0, .pos)], [(0, 6, 0, .pos)], [(2, 5, 0, .neg)]] hrf [] trivial [] trivial (by decide)

end Minimality.T24.OSpec
