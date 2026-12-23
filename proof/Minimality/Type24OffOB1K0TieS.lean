module

public import Minimality.Type24OffOB1K0AsmDisp
public import Minimality.Type24OffOB1K0RA4063
public import Minimality.Type24OffOB1K0A130P
public import Minimality.Type24OffOB1E26L
public import Minimality.Type24OffOB1K0TC

/-!
# Type24OffOB1K0TieS

K0 tie letters for the K0AsmRest tie strata (RISK-OFFOB1-1201 K0 TIE LETTERS): S2 {t > 1, s > 1, wKap7 = 0} by the 4:063 view with facet 7 zero at level 0 (k0tie_S2); S1a {t = 1, DK = 0, s < 1} by the P23b view at beta2 = 1 (k0tie_S1a); S1b {t = 1, DK = 0, s > 1, A <= wKap7 C} by the Wtie view (k0tie_S1b). Unused dispatcher hypotheses dropped. Open: the stratum s = 1 at t = 1, DK = 0.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! K0 TIE LETTERS (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section).
Strata of `K0AsmRest` disjuncts 4 and 5 (the part with s < 1 or s > 1; s = 1 of disjunct 4 is not covered). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem k0tie_S2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
 (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5)
    (ht1 : 1 < t) (hk0 : wKap7 x = 0) : Gen.LexAny F := by
  have hid := k0asm_k7_id F hkJ hc hRA hdec ht0 hst
  rw [hk0] at hid
  have ha4 := vm_a4_pos F
  have h4' : 1 < oblX0 x 4 := by nlinarith only [h5, hid, ht1]
  obtain ⟨l36, l60, l65⟩ := v4063_lex F hc hRA hdec ht0 hst
  have h7z : ⟪F.N 7, x 0 - x 4⟫ = 0 := by rw [tc_P7 F hc hRA hdec, hk0]; ring
  exact lexAny_of_view F ![.pair 0 4, .pair 6 4, .pair 3 4] ![0, 0, 0]
    v4063Rim ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
    [(5, 0, .pos), (6, 0, .pos), (7, 0, .zero)]
    ⟨v4063_fA5 F h4', v4063_fA6 F hs ht1 hdec, h7z⟩
    [] trivial [] trivial [[(3, 6)], [(6, 0)], [(6, 5)]] ⟨l36, l60, l65⟩ (by decide)



private theorem k0tie_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hα : 0 < vmAl x) (hγ : 0 < vmGa x) (hbe : 1 ≤ vmBe x) : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have e := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  have f74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [F.inner_sub 7 4 0]
  by_contra h
  push Not at h
  nlinarith only [e, mul_nonneg hα.le (show (0:ℝ) ≤ F.f 7 (x 0) - F.f 7 (x 4) by linarith),
    mul_pos (show (0:ℝ) < vmBe x + vmGa x - 1 by linarith) (show (0:ℝ) < -F.f 7 (x 4) by linarith)]

private theorem k0tie_z (F : S0xFac 9 s0x_S24 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0)) (hs1 : s < 1) (hs : 0 < s)
    (hbe : vmBe x = 1) (hα : 0 < vmAl x) :
    ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∧ ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hBne : vmB x ≠ 0 := hB.ne'
  have hAne : vmA x ≠ 0 := hA.ne'
  have hEB : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; rw [div_mul_cancel₀ _ hBne]
  have hEA : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; rw [div_mul_cancel₀ _ hAne]
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hEBu : ⟪x 3 - x 4, x 2 - x 3⟫ = 0 := by
    rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 4) (x 3 - x 4), hEB, hBB, hbe]
    ring
  have hEAu : ⟪x 0 - x 4, x 2 - x 3⟫ = vmAl x * vmA x := by
    rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, inner_sub_right,
      real_inner_comm (x 2 - x 4) (x 0 - x 4), hEA, hRA]
    ring
  have hv : x 5 - x 4 = (x 3 - x 4) + s • (x 0 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hdec
  have h5 : ⟪x 5 - x 4, x 2 - x 3⟫ = s * (vmAl x * vmA x) := by
    rw [hv, inner_add_left, real_inner_smul_left, hEBu, hEAu]; ring
  have d50 : ⟪x 5 - x 0, x 2 - x 3⟫ = ⟪x 5 - x 4, x 2 - x 3⟫ - ⟪x 0 - x 4, x 2 - x 3⟫ := by
    rw [show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, inner_sub_left]
  have d35 : ⟪x 3 - x 5, x 2 - x 3⟫ = ⟪x 3 - x 4, x 2 - x 3⟫ - ⟪x 5 - x 4, x 2 - x 3⟫ := by
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, inner_sub_left]
  have hp : 0 < vmAl x * vmA x := mul_pos hα hA
  constructor
  · have : ⟪x 5 - x 0, x 2 - x 3⟫ < 0 := by
      rw [d50, h5, hEAu]; nlinarith only [hp, hs1]
    rw [inner_sub_left] at this; linarith
  · have : ⟪x 3 - x 5, x 2 - x 3⟫ < 0 := by
      rw [d35, h5, hEBu]; nlinarith only [hp, hs]
    rw [inner_sub_left] at this; linarith

theorem k0tie_S1a (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : t = 1) (hDK0 : k0DK x = 0) (hs1 : s < 1) : Gen.LexAny F := by
  subst ht1
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have ha4 := vm_a4_pos F
  have hk0 : 0 < k0c2 x := hB3
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hbe1 : vmBe x = 1 := by
    have h2 : k0c2 x = oblX0 x 4 := by rw [hc2d, hDK0]; ring
    rw [h2] at r2
    have : oblX0 x 4 * vmBe x = oblX0 x 4 * 1 := by linarith
    exact mul_left_cancel₀ ha4.ne' this
  have hα : 0 < vmAl x := by
    have hkt : 0 < k0c2 x * 1 := by linarith
    by_contra h
    push Not at h
    nlinarith only [r1, mul_nonneg (neg_nonneg.2 h) hkt.le, mul_pos ha4 (show (0:ℝ) < s + 1 - 1 by linarith)]
  have hγ := a130p_gam F hc hRA hdec
  have hb3 : 1 < oblX2 x 3 := by
    obtain ⟨-, hb, -⟩ := e26L_coords F hdec
    have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
    have ha5 := vm_a5_pos F
    have hD : oblX0 x 4 * (oblX2 x 5 - 1) = oblX0 x 5 * oblX2 x 4 := by unfold k0DK at hDK0; linarith
    have key : oblX0 x 4 * (oblX2 x 3 - 1) = oblX2 x 4 * (s * oblX0 x 4 + oblX0 x 5) := by
      rw [hb]; linear_combination hD
    nlinarith only [ha4, key, mul_pos hb4 (add_pos (mul_pos hs ha4) ha5)]
  have hf1 := a130p_f1 F hb3
  have hf4 : ⟪F.N 4, x 2 - x 3⟫ = 0 := by
    have e := w_e2 F hc hRA hdec 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide), hbe1] at e
    rw [F.inner_sub 4 2 3]; linarith
  have hg7 := k0tie_f7 F hc hRA hdec hα hγ hbe1.ge
  have hlf6 := a130p_lf6 F hs le_rfl hdec
  obtain ⟨hz50, hz35⟩ := k0tie_z F hRA hdec hs1 hs hbe1 hα
  exact lexAny_of_view F a130p_p23L (fun _ => 0) a130p_rim4 ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
    ({3, 4, 8} : Finset (Fin 9)) [(1, 0, .pos), (4, 0, .zero), (7, 1, .pos)]
    ⟨hf1, hf4, hg7⟩ [] trivial [(6, true)] hlf6
    [[(6, 0), (6, 3), (5, 0), (5, 3)], [(0, 6), (0, 5), (3, 6), (3, 5)]]
    ⟨Or.inr (Or.inr (Or.inl (a130p_L _ _ _ _ _ _ hz50))), Or.inr (Or.inr (Or.inr (a130p_L _ _ _ _ _ _ hz35)))⟩
    (by decide)



set_option maxHeartbeats 3200000 in
theorem k0tie_S1b (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : t = 1) (hDK0 : k0DK x = 0) (hs1 : 1 < s) (hx : vmA x ≤ wKap7 x * vmC x) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hal0 := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  have hc2 : 0 < k0c2 x := hB3
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hc2e : k0c2 x = oblX0 x 4 := by rw [hc2d, hDK0]; ring
  have hbe1 : vmBe x = 1 := by
    rw [hc2e, ht1] at r2
    have : oblX0 x 4 * vmBe x = oblX0 x 4 * 1 := by linarith
    exact mul_left_cancel₀ ha4.ne' this
  have htb : t * vmBe x = 1 := by rw [ht1, hbe1]; ring
  have h_tb : 1 ≤ t * vmBe x := htb.ge
  have h_al : vmAl x = (s + t - 1) * vmBe x := by
    apply mul_left_cancel₀ (mul_pos hc2 ht0).ne'
    linear_combination r1 - (s + t - 1) * r2
  have hk7 : 0 < wKap7 x := by
    unfold wKap7; rw [hbe1]; exact div_pos (by linarith) hal0
  have hκ : wKap7 x * vmAl x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
  have hk6 : vmA x * (t * vmBe x - 1) < vmC x * vmGa x := by rw [htb]; nlinarith only [mul_pos hC hga]
  have hc6pos : 0 < k0c6 x := by rw [← r3]; exact mul_pos hc2 hga
  have hDKC : vmA x * (-k0DK x) < vmC x * k0c6 x := by rw [hDK0]; nlinarith only [mul_pos hC hc6pos]
  have hc4 := w_c4 F hkJ hDKC
  have hal1 : 1 < vmAl x := by rw [h_al, hbe1]; linarith
  have hbe : 0 < vmBe x := by rw [hbe1]; exact one_pos
  have hf6 : ⟪F.N 6, wV1 x⟫ = 0 := by
    have e5 := w_e5 F hdec 6
    have e2 := w_e2 F hc hRA hdec 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    rw [ht1] at e5
    rw [hbe1] at e2
    have h0 : (s + 1 - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = 0 := by rw [ht1] at hm; linarith
    have h0' : F.f 6 (x 0) - F.f 6 (x 4) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exfalso; linarith
      · exact h
    have h6 : vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = 0 := by rw [h0'] at e2; linarith
    have h6' : F.f 6 (x 6) - F.f 6 (x 4) = 0 := by
      rcases mul_eq_zero.1 h6 with h | h
      · exfalso; linarith
      · exact h
    have hp := w_pair F 6
    rw [h0', h6'] at hp
    have : ⟪F.N 6, wV1 x⟫ * (vmA x * vmC x) = 0 := by rw [hp]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso; exact (mul_pos hA hC).ne' h
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc hRA hdec
  have hal1 : 1 < vmAl x := by
    rw [h_al]; nlinarith only [mul_pos (sub_pos.2 hs1) hbe, h_tb]
  have e0 : ⟪x 0, wV1 x⟫ - ⟪x 4, wV1 x⟫ = -1 := by rw [← inner_sub_left]; exact vA
  have e6 : ⟪x 6, wV1 x⟫ - ⟪x 4, wV1 x⟫ = -1 := by rw [← inner_sub_left]; exact vC
  have e2 : ⟪x 2, wV1 x⟫ - ⟪x 4, wV1 x⟫ = -(vmAl x + vmGa x) := by rw [← inner_sub_left]; exact v2
  have hy5 : t * (⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) = -(s + t - 1) := by rw [← inner_sub_left]; exact v5
  have hq5 : (⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) + 1 < 0 := by
    have h : t * ((⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) + 1) = -(s - 1) := by linear_combination hy5
    by_contra hn
    push Not at hn
    have := mul_nonneg ht0.le hn
    linarith only [this, h, hs1]
  have m0 : 0 < ⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫ := by
    have h1 : 0 < t * ((⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) - (⟪x 2, wV1 x⟫ - ⟪x 4, wV1 x⟫)) := by
      have : t * ((⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) - (⟪x 2, wV1 x⟫ - ⟪x 4, wV1 x⟫)) =
          -(s + t - 1) + t * vmAl x + t * vmGa x := by linear_combination hy5 - t * e2
      rw [this, h_al]
      nlinarith only [mul_nonneg hm.le (sub_nonneg.2 h_tb), mul_pos ht0 hga]
    have h2 := (mul_pos_iff_of_pos_left ht0).1 h1
    linarith
  have hs6A : ⟪x 6, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ = 0 := by
    rw [← inner_sub_left]; exact (vm_orth hc hdec).1
  have hs6B : ⟪x 6, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = 0 := by
    rw [← inner_sub_left]; exact (vm_orth hc hdec).2
  have hs0B : ⟪x 0, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = 0 := by
    rw [← inner_sub_left]; exact hRA
  have a0 : ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ = vmA x := by rw [← inner_sub_left]; rfl
  have l25 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 3 - x 4⟫, ⟪x 5, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l50 : LexLt3 (⟪x 5, wV1 x⟫, ⟪x 5, x 3 - x 4⟫, ⟪x 5, x 0 - x 4⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l60 : LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) :=
    tw_lt3 (by linarith) (by linarith) (by linarith)
  have l04 : LexLt3 (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) (⟪x 4, wV1 x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l64 : LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫) (⟪x 4, wV1 x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l20 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l26 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 6, wV1 x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l24 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 4, wV1 x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫) := tw_lt1 (by linarith)
  rcases hx.lt_or_eq with hlt | heq
  · have hreg' : vmA x * vmAl x < vmC x * (vmBe x + vmGa x - 1) := by
      have h1 := mul_lt_mul_of_pos_right hlt hal0
      have e : vmC x * (vmBe x + vmGa x - 1) = wKap7 x * vmC x * vmAl x := by rw [← hκ]; ring
      linarith
    refine lexAny_of_view F tvL (wFr x) tvRim ({3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 4, 5} : Finset (Fin 9))
      [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .pos), (4, 0, .zero), (4, 1, .neg), (5, 0, .neg),
        (6, 0, .zero), (7, 0, .pos), (8, 0, .pos)]
      ⟨w_f0 F hc4, w_f1 F, w_f2 F hc hRA hdec hga h_al hk6, w_f3 F, w_f4 F, vm_f4b F, w_f5 F h4,
        hf6, w_f7 F hc hRA hdec hal0 hreg', ?_⟩
      [] trivial [] trivial [[(2, 5)], [(5, 0)], [(6, 0)], [(0, 4)], [(6, 4)], [(2, 0)], [(2, 6)], [(2, 4)]]
      ⟨l25, l50, l60, l04, l64, l20, l26, l24⟩ (by decide)
    exact w_f8 F
  · have htie : vmA x = wKap7 x * vmC x := heq
    refine lexAny_of_view F tvL (wFr x) tvRim ({3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 4, 5} : Finset (Fin 9))
      [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .pos), (4, 0, .zero), (4, 1, .neg), (5, 0, .neg),
        (6, 0, .zero), (7, 0, .zero), (7, 1, .pos), (8, 0, .pos)]
      ⟨w_f0 F hc4, w_f1 F, w_f2 F hc hRA hdec hga h_al hk6, w_f3 F, w_f4 F, vm_f4b F, w_f5 F h4,
        hf6, tw_f7z F hc hRA hdec htie hk7, tw_f7p F, ?_⟩
      [] trivial [] trivial [[(2, 5)], [(5, 0)], [(6, 0)], [(0, 4)], [(6, 4)], [(2, 0)], [(2, 6)], [(2, 4)]]
      ⟨l25, l50, l60, l04, l64, l20, l26, l24⟩ (by decide)
    exact w_f8 F

end Minimality.T24.OSpec
