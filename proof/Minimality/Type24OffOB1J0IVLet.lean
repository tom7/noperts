module

public import Minimality.Type24OffOB1J0Wf6
public import Minimality.Type24OffOB1J0LetH
public import Minimality.Type24OffOB1J0LetE
public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1J0LetD

/-!
# Type24OffOB1J0IVLet

J0 regime IV letters (RISK-OFFOB1-1201 J0 REGIME IV LETTERS): j0r4_Wf6le (W view with wC <= 0, facet 6 whole-facet lex) and j0r4_WIV; j0r4_VBCmA3 / j0r4_VBCm4 (VBCm without 1 < s, nC2 <= 0); j0r4_VBCmA2 (f5 up, rim 0 5 3 6 1); j0r4_VBCpC1 (class C1: f0 f1 f2 down, f5 up, f6 down); j0r4_D23p_f1_down.  Not landed: j0r4_D23pB (rim clause hz sampled only).  Coverage on 1510 fresh shapes: 727 of 20426 open regime IV faces left (3.6 %).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME IV LETTERS (2026-12-02, scratch; nopert229/notes/RISK-OFFOB1-1201.md "J0 REGIME IV LETTERS (2026-12-02)").
j0r4_Wf6le, j0r4_WIV, j0r4_VBCmA3, j0r4_VBCm4, j0r4_VBCmA2, j0r4_VBCpC1 are PROVED (no sorry); j0r4_D23pB (one sorry, rim clause hz) is NOT landed: spec in /mnt/nopert-data/scratch/j0iv/spec/T_j0r4_D23pB.txt. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- facet 6 is lex-positive at the view W when wC <= 0, t > 1: level 1 >= 0, and level 2 (= <N6, x0 - x4>) > 0. -/
theorem j0r4_f6_lexpos_of_hw (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) (ht1 : 1 < t)
    (hw : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t ≤ 0) :
    LexPos3 ⟪F.N 6, wV1 x⟫ ⟪F.N 6, x 0 - x 4⟫ ⟪F.N 6, x 4 - x 3⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc h3 hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  have key := j0lb_f6key (A := vmA x) (C := vmC x) (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (s := s) (t := t) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  have hw' : (t - 1) * vmC x * vmGa x + vmA x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) ≤ 0 := by
    have : (t - 1) * vmC x * vmGa x + vmA x * a131nC6 x s t ≤ 0 := by linarith
    exact this
  -- X := -(C nA) - A nC >= 0
  have hX : 0 ≤ -(vmC x * (F.f 6 (x 0) - F.f 6 (x 4))) - vmA x * (F.f 6 (x 6) - F.f 6 (x 4)) := by
    by_contra hn
    push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hmg hn, key, mul_nonneg hP.le (neg_nonneg.2 hw')]
  have hnA : 0 < F.f 6 (x 0) - F.f 6 (x 4) := by
    have e5' : t * (-F.f 6 (x 4)) = (-F.f 6 (x 4)) + (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) := by
      linear_combination e5
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hm.le (neg_nonneg.2 hn), mul_pos hP (sub_pos.2 ht1)]
  have hpair := w_pair F 6
  have hN : 0 ≤ ⟪F.N 6, wV1 x⟫ := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos (neg_pos.2 hn) (mul_pos hA hC)]
  have hnA' : ⟪F.N 6, x 0 - x 4⟫ = F.f 6 (x 0) - F.f 6 (x 4) := F.inner_sub 6 0 4
  rcases hN.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl (by rw [hnA']; exact hnA)⟩

theorem j0r4_Wf6le (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (hs1 : s < 1) (ht1 : 1 < t)
    (hw : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t ≤ 0)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hm : (s + t - 1) ≤ t * (vmAl x + vmGa x)) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hRA' := hRA
  obtain ⟨h1, h2, h3⟩ := hRA'
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  obtain ⟨l60, hd52, -, -, -⟩ := j0lb_lex F hRA hd ht0 hm0 hs1
  have l25 : LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 5) := by
    show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    rcases hm.lt_or_eq with hlt | heq
    · left
      have : 0 < t * (⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫) := by rw [hd52]; linarith
      have := (mul_pos_iff_of_pos_left ht0).1 this
      linarith
    · right
      refine ⟨?_, Or.inl ?_⟩
      · have : t * (⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫) = 0 := by rw [hd52]; linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h ht0.ne'
        · exact h
      · -- level 2: <x5 - x2, x0 - x4> = A (m/t - al) = A ga > 0
        obtain ⟨hCA, hCB⟩ := vm_orth hc hd
        have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h3
        have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
        have a5 : t * ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x := by
          have e := congrArg (fun w => ⟪w, x 0 - x 4⟫) (w_t5 hd)
          simp only [inner_add_left, real_inner_smul_left] at e
          rw [hBA, hA'] at e; linarith
        obtain ⟨hA, -, -⟩ := vm_ABC_pos F
        have hAne := hA.ne'
        have a2 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
        have hga := vm_gamma_pos F hc h3 hd
        have d : ⟪x 5, x 0 - x 4⟫ - ⟪x 2, x 0 - x 4⟫ = ⟪x 5 - x 4, x 0 - x 4⟫ - ⟪x 2 - x 4, x 0 - x 4⟫ := by
          rw [← inner_sub_left, ← inner_sub_left, show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel]
        rw [d, a2]
        have : 0 < t * (⟪x 5 - x 4, x 0 - x 4⟫ - vmAl x * vmA x) := by nlinarith [mul_pos hA hga]
        have := (mul_pos_iff_of_pos_left ht0).1 this
        linarith
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  refine lexAny_of_view F wL (wFr x) wRim ({3, 4, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (7, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4,
      w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
    [] trivial [(4, true), (6, true)] ?_ [[(6, 0)], [(2, 5)]] ⟨l60, l25⟩ (by decide)
  refine ⟨?_, j0r4_f6_lexpos_of_hw F hRA hd hm0 ht1 hw⟩
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩


/-- WIV = W_tgt1 without hx6 (regime IV, s < 1, t > 1): hx6 is exactly `0 < wC`; wC <= 0 is j0r4_Wf6le. -/
theorem j0r4_WIV (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : s < 1) (ht1 : 1 < t) (hbg : 1 < vmBe x + vmGa x)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hm : (s + t - 1) ≤ t * (vmAl x + vmGa x)) : Gen.LexAny F := by
  by_cases hw : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t ≤ 0
  · exact j0r4_Wf6le F hRA hd ht0 hst h4 hs1 ht1 hw hx0 hx2 hx7 hm
  · push Not at hw
    exact a131_W_tgt1 F hRA hd hs ht0 hst h4 h5 hs1 ht1 hbg hx0 hx2 (fun _ => by linarith) hx7 hm

set_option maxHeartbeats 4000000 in
theorem j0r4_vfacets_f2up (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hf2 : 0 ≤ vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) :
    ⟪F.N 0, j0lbV x⟫ < 0 ∧ ⟪F.N 1, j0lbV x⟫ < 0 ∧ 0 ≤ ⟪F.N 2, j0lbV x⟫ ∧ ⟪F.N 3, j0lbV x⟫ < 0 ∧
    ⟪F.N 4, j0lbV x⟫ < 0 ∧ ⟪F.N 5, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 6, j0lbV x⟫ ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧
    ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have ha4 := vm_a4_pos F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- f0
    have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
      have e := fac_eval F 0 5
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 0
    rw [F.zero 0 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4) := by nlinarith
    have eq : vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
        F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4)) := by
      have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
        rw [c4]; linear_combination (-1) * e5
      rw [c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f1
    have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
      have e := fac_eval F 1 4
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
      have e := fac_eval F 1 5
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 1
    rw [F.zero 1 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4 := by nlinarith
    have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
        F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4) := by
      rw [F.zero 1 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f2 (up: level 1 >= 0)
    have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB'
    have key : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
        (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
      linear_combination vmC x * vmGa x * hB' + vmB x * hh
    have h0 : 0 ≤ vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) := by
      rw [key]; exact mul_nonneg hP.le hf2
    have hY : 0 ≤ vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4)) :=
      (mul_nonneg_iff_of_pos_left hga).1 h0
    have hpair := j0lb_vpair F 2
    by_contra hn
    push Not at hn
    nlinarith [mul_pos (neg_pos.2 hn) (mul_pos hB hC)]
  · -- f3
    have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 g)]
  · -- f4
    have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos hC (neg_pos.2 g)]
  · -- f5
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
      have e := fac_eval F 5 5
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 5
    rw [c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4 := by nlinarith
    have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
        F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
        F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4) := by
      rw [F.zero 5 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f6
    have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    have e5 := w_e5 F hd 6
    have e2 := w_e2 F hc h3 hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    apply j0lb_vpos F
    have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
    have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
      (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
      (by linear_combination e5) (by linear_combination e2)
    have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
    have key : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
        (-F.f 6 (x 4)) * (vmC x * ((s + t - 1) * vmGa x) +
          vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x)) := by
      rw [F.zero 6 3 (by decide)]
      linear_combination vmB x * hn
    have hbr : 0 < vmC x * ((s + t - 1) * vmGa x) + vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) := by
      have h6' := hf6; unfold a131nC6 at h6'; linarith
    have : 0 < (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) := by
      rw [key]; exact mul_pos hP hbr
    exact (mul_pos_iff_of_pos_left hmg).1 this
  · -- f7
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]
  · -- f8
    have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'

def j0r4RimA3 : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]

theorem j0r4_vlex_A3 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : 1 < t) (hbe : 1 ≤ t * vmBe x) :
    LexLt3 (lexZ F j0lbLV (j0lbFrV x) 0) (lexZ F j0lbLV (j0lbFrV x) 2) ∧
    LexLt3 (lexZ F j0lbLV (j0lbFrV x) 0) (lexZ F j0lbLV (j0lbFrV x) 5) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hga := vm_gamma_pos F hc h3 hd
  have ht0 : 0 < t := by linarith
  have hbe0 : 0 < vmBe x := by nlinarith
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hAB : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have v3 : ⟪x 3 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBB, hBC]; field_simp; ring
  have v0 : ⟪x 0 - x 4, j0lbV x⟫ = 0 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h3, hAB]; ring
  have v2 : ⟪x 2 - x 4, j0lbV x⟫ = vmBe x + vmGa x := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
    have e2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
    rw [e1, e2]; field_simp
  have v5 : t * ⟪x 5 - x 4, j0lbV x⟫ = 1 := by
    have e := congrArg (fun w => ⟪w, j0lbV x⟫) (w_t5 hd)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [v3, v0] at e; linarith
  have d02 : ⟪x 2, j0lbV x⟫ - ⟪x 0, j0lbV x⟫ = ⟪x 2 - x 4, j0lbV x⟫ - ⟪x 0 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel]
  have d05 : ⟪x 5, j0lbV x⟫ - ⟪x 0, j0lbV x⟫ = ⟪x 5 - x 4, j0lbV x⟫ - ⟪x 0 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel]
  refine ⟨?_, ?_⟩
  · show LexLt3 (⟪x 0, j0lbV x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 4 - x 3⟫) (⟪x 2, j0lbV x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [d02, v2, v0]
    linarith
  · show LexLt3 (⟪x 0, j0lbV x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 4 - x 3⟫) (⟪x 5, j0lbV x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [d05, v0]
    have : 0 < t * ⟪x 5 - x 4, j0lbV x⟫ := by rw [v5]; norm_num
    have := (mul_pos_iff_of_pos_left ht0).1 this
    linarith

/-- VBCm cell A3: the facet-2 sign of `j0res_vbcm_s` flipped (cl5 <= 0 = `0 <= hf2`), other four forms as in j0res_vbcm_s. -/
theorem j0r4_VBCmA3 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (ht1 : 1 < t) (hf2 : 0 ≤ vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) (hbe : 1 ≤ t * vmBe x)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := sub_pos.2 hst
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    j0r4_vfacets_f2up F hRA hd hm0 hf2 hc0 hb1 ha5 hf6
  obtain ⟨-, l53, l36⟩ := j0lb_vlex F hRA hd ht1 hbe
  obtain ⟨l02, l05⟩ := j0r4_vlex_A3 F hRA hd ht1 hbe
  have f2l : LexPos3 ⟪F.N 2, j0lbV x⟫ ⟪F.N 2, x 0 - x 4⟫ ⟪F.N 2, x 4 - x 3⟫ := by
    rcases g2.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, Or.inl ?_⟩
      rw [F.inner_sub 2 0 4, F.zero 2 0 (by decide)]
      linarith [F.neg 2 4 (by decide)]
  refine lexAny_of_view F j0lbLV (j0lbFrV x) j0r4RimA3 ({2, 6, 7} : Finset (Fin 9))
    ({0, 1, 3, 4, 5, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero)]
    ⟨g0, g1, g3, g4, g5, g6, g7, g8⟩ [] trivial [(2, true)] f2l [[(0, 2)], [(0, 5)], [(5, 3)], [(3, 6)]]
    ⟨l02, l05, l53, l36⟩ (by decide)

/-- VBCmX without `1 < s` and without `nC2 <= 0`: the four forms hc0 hb1 ha5 hf6 > 0 (t > 1, t be >= 1) suffice, either sign of facet 2. -/
theorem j0r4_VBCm4 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (ht1 : 1 < t) (hbe : 1 ≤ t * vmBe x)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) : Gen.LexAny F := by
  by_cases hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0
  · exact j0res_vbcm_s F hRA hd hst ht1 hf2 hbe hc0 hb1 ha5 hf6
  · exact j0r4_VBCmA3 F hRA hd hst ht1 (not_lt.1 hf2) hbe hc0 hb1 ha5 hf6

set_option maxHeartbeats 4000000 in
theorem j0r4_vfacets_A2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hf2 : 0 ≤ vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s)
    (hc0 : vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ≤ (oblX6 x 4 - 1) * vmB x)
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x)
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) :
    LexPos3 ⟪F.N 0, j0lbV x⟫ ⟪F.N 0, x 0 - x 4⟫ ⟪F.N 0, x 4 - x 3⟫ ∧ ⟪F.N 1, j0lbV x⟫ < 0 ∧
    LexPos3 ⟪F.N 2, j0lbV x⟫ ⟪F.N 2, x 0 - x 4⟫ ⟪F.N 2, x 4 - x 3⟫ ∧ ⟪F.N 3, j0lbV x⟫ < 0 ∧
    ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 5, j0lbV x⟫ ∧ 0 < ⟪F.N 6, j0lbV x⟫ ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧
    ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have ha4 := vm_a4_pos F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- f0 (up; tie allowed)
    have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have g4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
      have e := fac_eval F 0 5
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 0
    rw [F.zero 0 0 (by decide), c4, c5] at e5
    have hbr : vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4) ≤ 0 := by linarith
    have eq : vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
        F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4)) := by
      have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
        rw [c4]; linear_combination (-1) * e5
      rw [c4] at *
      linear_combination vmC x * hB'
    have hY : 0 ≤ vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) := by
      rw [eq]; exact mul_nonneg_of_nonpos_of_nonpos g.le hbr
    have hpair := j0lb_vpair F 0
    have h0 : 0 ≤ ⟪F.N 0, j0lbV x⟫ := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos (neg_pos.2 hn) (mul_pos hB hC)]
    rcases h0.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, Or.inl ?_⟩
      rw [F.inner_sub 0 0 4, F.zero 0 0 (by decide)]
      linarith
  · -- f1
    have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
      have e := fac_eval F 1 4
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
      have e := fac_eval F 1 5
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 1
    rw [F.zero 1 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4 := by nlinarith
    have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
        F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4) := by
      rw [F.zero 1 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f2 (up; tie allowed)
    have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB'
    have key : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
        (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
      linear_combination vmC x * vmGa x * hB' + vmB x * hh
    have h0 : 0 ≤ vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) := by
      rw [key]; exact mul_nonneg hP.le hf2
    have hY : 0 ≤ vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4)) :=
      (mul_nonneg_iff_of_pos_left hga).1 h0
    have hpair := j0lb_vpair F 2
    have h2 : 0 ≤ ⟪F.N 2, j0lbV x⟫ := by
      by_contra hn
      push Not at hn
      nlinarith [mul_pos (neg_pos.2 hn) (mul_pos hB hC)]
    rcases h2.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, Or.inl ?_⟩
      rw [F.inner_sub 2 0 4, F.zero 2 0 (by decide)]
      linarith
  · -- f3
    have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 g)]
  · -- f4
    have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos hC (neg_pos.2 g)]
  · -- f5 (up, strict)
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
      have e := fac_eval F 5 5
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 5
    rw [c4, c5] at e5
    apply j0lb_vpos F
    have hbr : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4 < 0 := by linarith
    have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
        F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
        F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4) := by
      rw [F.zero 5 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_pos_of_neg_of_neg g hbr
  · -- f6
    have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    have e5 := w_e5 F hd 6
    have e2 := w_e2 F hc h3 hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    apply j0lb_vpos F
    have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
    have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
      (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
      (by linear_combination e5) (by linear_combination e2)
    have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
    have key : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
        (-F.f 6 (x 4)) * (vmC x * ((s + t - 1) * vmGa x) +
          vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x)) := by
      rw [F.zero 6 3 (by decide)]
      linear_combination vmB x * hn
    have hbr : 0 < vmC x * ((s + t - 1) * vmGa x) + vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) := by
      have h6' := hf6; unfold a131nC6 at h6'; linarith
    have : 0 < (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) := by
      rw [key]; exact mul_pos hP hbr
    exact (mul_pos_iff_of_pos_left hmg).1 this
  · -- f7
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]
  · -- f8
    have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'

theorem j0r4_vlex_A2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F j0lbLV (j0lbFrV x) 0) (lexZ F j0lbLV (j0lbFrV x) 1) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hb1p := lac_b1pos F hc h3 hd
  have hg1 : 0 < a131Ga1 x := by
    have e := vm_expand F hc h3 hd 3 1
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at e
    have g1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have g6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    have hg : a131Ga1 x = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x := rfl
    rw [← hg] at e
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 g6.le)]
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hAB : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have v0 : ⟪x 0 - x 4, j0lbV x⟫ = 0 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h3, hAB]; ring
  have v1 : ⟪x 1 - x 4, j0lbV x⟫ = a131Be1 x + a131Ga1 x := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 1 - x 4, x 3 - x 4⟫ = a131Be1 x * vmB x := by unfold a131Be1; field_simp
    have e2 : ⟪x 1 - x 4, x 6 - x 4⟫ = a131Ga1 x * vmC x := by unfold a131Ga1; field_simp
    rw [e1, e2]; field_simp
  have d01 : ⟪x 1, j0lbV x⟫ - ⟪x 0, j0lbV x⟫ = ⟪x 1 - x 4, j0lbV x⟫ - ⟪x 0 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 1 - x 0 = (x 1 - x 4) - (x 0 - x 4) by abel]
  show LexLt3 (⟪x 0, j0lbV x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 4 - x 3⟫) (⟪x 1, j0lbV x⟫, ⟪x 1, x 0 - x 4⟫, ⟪x 1, x 4 - x 3⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  rw [d01, v1, v0]
  linarith

def j0r4RimA2 : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]

/-- VBCm cell A2 (facet 5 up): f0, f2, f5 up, f1 down, f6 up. -/
theorem j0r4_VBCmA2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (ht1 : 1 < t) (hf2 : 0 ≤ vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) (hbe : 1 ≤ t * vmBe x)
    (hc0 : vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ≤ (oblX6 x 4 - 1) * vmB x)
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x)
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := sub_pos.2 hst
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    j0r4_vfacets_A2 F hRA hd hm0 hf2 hc0 hb1 ha5 hf6
  obtain ⟨-, l53, l36⟩ := j0lb_vlex F hRA hd ht1 hbe
  obtain ⟨-, l05⟩ := j0r4_vlex_A3 F hRA hd ht1 hbe
  have l01 := j0r4_vlex_A2 F hRA hd
  refine lexAny_of_view F j0lbLV (j0lbFrV x) j0r4RimA2 ({0, 2, 5, 6, 7} : Finset (Fin 9))
    ({1, 3, 4, 8} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .pos), (6, 0, .pos), (7, 0, .pos), (8, 0, .zero)]
    ⟨g1, g3, g4, g5, g6, g7, g8⟩ [] trivial [(0, true), (2, true)] ⟨g0, g2⟩
    [[(0, 5)], [(5, 3)], [(3, 6)], [(0, 1)]] ⟨l05, l53, l36, l01⟩ (by decide)

/-- facet 1 is lex-DOWN at the view D23p when b3 <= 1 (level 1: <N1, x2 - x3> = (b3 - 1) (-f1(x2)) <= 0; tie: level 2
<N1, x2 - x0> = f1(x2) < 0). -/
theorem j0r4_D23p_f1_down (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1) :
    LexPos3 (-⟪F.N 1, x 2 - x 3⟫) (-⟪F.N 1, x 2 - x 0⟫) (-⟪F.N 1, x 0 - x 1⟫) := by
  have T := type24OfFac F
  have hrep := T.rep 3
  have h1 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N 1, w⟫) h1
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1] at e
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have f12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have hv : ⟪F.N 1, x 2 - x 3⟫ = (oblX2 x 3 - 1) * (-F.f 1 (x 2)) := by
    rw [F.inner_sub 1 2 3]; nlinarith
  have h20 : ⟪F.N 1, x 2 - x 0⟫ = F.f 1 (x 2) := by
    rw [F.inner_sub 1 2 0, F.zero 1 0 (by decide)]; ring
  rcases hb3.lt_or_eq with h | h
  · left
    rw [hv]; nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 f12)]
  · right
    refine ⟨?_, Or.inl ?_⟩
    · rw [hv, h]; ring
    · rw [h20]; linarith

def j0r4RimD : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]

theorem j0r4_vfacets_C1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x)
    (hf6 : vmC x * (s + t - 1) * vmGa x < -a131nC6 x s t * vmB x) :
    ⟪F.N 0, j0lbV x⟫ < 0 ∧ ⟪F.N 1, j0lbV x⟫ < 0 ∧ ⟪F.N 2, j0lbV x⟫ < 0 ∧ ⟪F.N 3, j0lbV x⟫ < 0 ∧
    ⟪F.N 4, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 5, j0lbV x⟫ ∧ ⟪F.N 6, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧
    ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have ha4 := vm_a4_pos F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- f0
    have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
      have e := fac_eval F 0 5
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 0
    rw [F.zero 0 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4) := by nlinarith
    have eq : vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
        F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4)) := by
      have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
        rw [c4]; linear_combination (-1) * e5
      rw [c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f1
    have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
      have e := fac_eval F 1 4
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
      have e := fac_eval F 1 5
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 1
    rw [F.zero 1 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4 := by nlinarith
    have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
        F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4) := by
      rw [F.zero 1 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f2
    have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    apply j0lb_vneg F
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB'
    have key : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
        (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
      linear_combination vmC x * vmGa x * hB' + vmB x * hh
    have : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) < 0 := by
      rw [key]
      exact mul_neg_of_pos_of_neg hP hf2
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hga.le hn]
  · -- f3
    have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 g)]
  · -- f4
    have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos hC (neg_pos.2 g)]
  · -- f5 (up, strict)
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
      have e := fac_eval F 5 5
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 5
    rw [c4, c5] at e5
    apply j0lb_vpos F
    have hbr : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4 < 0 := by linarith
    have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
        F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
        F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4) := by
      rw [F.zero 5 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_pos_of_neg_of_neg g hbr
  · -- f6
    have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    have e5 := w_e5 F hd 6
    have e2 := w_e2 F hc h3 hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    apply j0lb_vneg F
    have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
    have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
      (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
      (by linear_combination e5) (by linear_combination e2)
    have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
    have key : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
        (-F.f 6 (x 4)) * (vmC x * ((s + t - 1) * vmGa x) +
          vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x)) := by
      rw [F.zero 6 3 (by decide)]
      linear_combination vmB x * hn
    have hbr : vmC x * ((s + t - 1) * vmGa x) + vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) < 0 := by
      have h6' := hf6; unfold a131nC6 at h6'; linarith
    have : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) < 0 := by
      rw [key]; exact mul_neg_of_pos_of_neg hP hbr
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hmg.le hn]
  · -- f7
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]
  · -- f8
    have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'


def j0r4RimC1 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]

theorem j0r4_vlex_C1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hbg : 1 < vmBe x + vmGa x) :
    LexLt3 (lexZ F j0ldL (j0ldFr x) 3) (lexZ F j0ldL (j0ldFr x) 2) ∧
    LexLt3 (lexZ F j0ldL (j0ldFr x) 6) (lexZ F j0ldL (j0ldFr x) 3) := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h3
  have v3 : ⟪x 3 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBB, hBC]; field_simp; ring
  have v6 : ⟪x 6 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hCB, hC']; field_simp; ring
  have v2 : ⟪x 2 - x 4, j0lbV x⟫ = vmBe x + vmGa x := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
    have e2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
    rw [e1, e2]; field_simp
  have d36 : ⟪x 3, j0lbV x⟫ - ⟪x 6, j0lbV x⟫ = 0 := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, v3, v6]; ring
  have a36 : ⟪x 3, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = 0 := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hBA, hCA]; ring
  have b36 : 0 < ⟪x 3, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫ := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hBB, hCB]
    linarith
  have d23 : ⟪x 2, j0lbV x⟫ - ⟪x 3, j0lbV x⟫ = ⟪x 2 - x 4, j0lbV x⟫ - ⟪x 3 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel]
  refine ⟨?_, ?_⟩
  · show LexLt3 (⟪x 3, j0lbV x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫) (⟪x 2, j0lbV x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [d23, v2, v3]
    linarith
  · show LexLt3 (⟪x 6, j0lbV x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 3 - x 4⟫) (⟪x 3, j0lbV x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨d36, Or.inr ⟨a36, b36⟩⟩

/-- VBCp view, t > 1 side: f0 f1 f2 f6 down, f5 up (the regime IV class "f5 up, f6 down"). -/
theorem j0r4_VBCpC1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t) (hbg : 1 < vmBe x + vmGa x)
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) < oblX0 x 4 * vmB x)
    (hf6 : vmC x * (s + t - 1) * vmGa x < -a131nC6 x s t * vmB x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := sub_pos.2 hst
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    j0r4_vfacets_C1 F hRA hd hm0 hf2 hc0 hb1 ha5 hf6
  obtain ⟨l32, l63⟩ := j0r4_vlex_C1 F hRA hd hbg
  refine lexAny_of_view F j0ldL (j0ldFr x) j0r4RimC1 ({5, 7} : Finset (Fin 9))
    ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .pos), (6, 0, .neg),
      (7, 0, .pos), (8, 0, .zero)]
    ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ [] trivial [] trivial [[(3, 2)], [(6, 3)]] ⟨l32, l63⟩ (by decide)


end Minimality.T24.OSpec
