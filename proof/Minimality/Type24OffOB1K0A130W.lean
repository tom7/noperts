module

public import MathlibSubset
public import Minimality.Type24OffOB1K0W

/-!
# Type24OffOB1K0A130W

Right-angle residue letters from Carbon A130 (exact-checked: nopert229 notes/RISK-OFFOB1-1201.md A130 CHECK, 0 failures on 2.15M exact faces): W_neg = lex(-(y_A + y_C), -e_A, -e_B) on t > 1, s > 1 (a130_Wneg; a130_Wneg_nolow_w replaces the lower bound xU by x > kappa_6: without it f2 and f0 can both be positive and no rim over 0,2,3,5,6 exists -- the unweakened nolow is open) and 4:063:+++ on the 6-7- cell t < 1, s > 1 (a130_v4063_neg). (workflow lean-batch: haiku PARTIAL -> sonnet PARTIAL; landed by hand.)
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

/-- Rim (0,5,2,6) of the 4:063 cell. -/
def a130Rim : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

private theorem a130v_f5p (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4) : 0 < ⟪F.N 5, x 0 - x 4⟫ := by
  have e4 := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e5 : ⟪F.N 5, x 0 - x 4⟫ = (oblX0 x 4 - 1) * (-F.f 5 (x 0)) := by
    rw [← F.hN 5 (x 0) (x 4), e4]; ring
  rw [e5]; exact mul_pos (sub_pos.2 h4) (neg_pos.2 h0)

private theorem a130v_f5z (F : S0xFac 9 s0x_S24 x) (h4 : oblX0 x 4 = 1) : ⟪F.N 5, x 0 - x 4⟫ = 0 := by
  have e4 := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4
  have e5 : ⟪F.N 5, x 0 - x 4⟫ = (oblX0 x 4 - 1) * (-F.f 5 (x 0)) := by
    rw [← F.hN 5 (x 0) (x 4), e4]; ring
  rw [e5, h4]; ring

private theorem a130v_f6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht1 : t < 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
  have hv := v4063_vec5 (x := x) hdec
  have e3 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    have h := F.hN 6 (x 3) (x 5)
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide), sub_self] at h
    exact h.symm
  have e1 : ⟪F.N 6, x 0 - x 5⟫ = F.f 6 (x 0) := by
    have h := F.hN 6 (x 0) (x 5)
    rw [F.zero 6 5 (by decide), sub_zero] at h
    exact h.symm
  have e2 : ⟪F.N 6, x 4 - x 0⟫ = -⟪F.N 6, x 0 - x 4⟫ := by
    rw [← inner_neg_right, neg_sub]
  have e5 : ⟪F.N 6, x 3 - x 5⟫ = (1 - t) * ⟪F.N 6, x 0 - x 5⟫ + s * ⟪F.N 6, x 4 - x 0⟫ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e1, e3, e2] at e5
  have h6 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have key : s * ⟪F.N 6, x 0 - x 4⟫ = (t - 1) * (-F.f 6 (x 0)) := by linear_combination e5
  have hp : s * ⟪F.N 6, x 0 - x 4⟫ < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos (sub_neg.2 ht1) (neg_pos.2 h6)
  by_contra hc
  have hG := not_lt.1 hc
  linarith only [mul_nonneg hs.le hG, hp, hs, hG]

private theorem a130v_f7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hal : 0 < vmAl x) (hbe : 1 < vmBe x) (hga : 0 < vmGa x) : ⟪F.N 7, x 0 - x 4⟫ < 0 := by
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  rw [← F.hN 7 (x 0) (x 4)]
  have key : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = -F.f 7 (x 4) * (1 - vmBe x - vmGa x) := by
    linear_combination (-1 : ℝ) * e2
  have hneg : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg (neg_pos.2 f4) (by linarith)
  by_contra hn
  have hn' := not_lt.1 hn
  linarith only [mul_nonneg hal.le hn', hneg, hal, hn']

private theorem a130v_be {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (ht1 : t < 1)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hDK : k0DK x ≤ 0) : 1 < vmBe x := by
  obtain ⟨_, hrel2, _⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2 : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hc2pos : 0 < k0c2 x := by unfold k0c2; exact hB3
  have h1 : k0c2 x * (vmBe x * t) = oblX0 x 4 := by linear_combination hrel2
  have hbt : 1 ≤ vmBe x * t := by
    by_contra hn
    have hn' := not_le.1 hn
    linarith only [mul_lt_mul_of_pos_left hn' hc2pos, hDK, hrel2, hc2, hn', hc2pos]
  by_contra hn
  have hn' := not_lt.1 hn
  linarith only [mul_le_mul_of_nonneg_right hn' ht0.le, ht1, hbt, hn', ht0]

private theorem a130v_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : 1 < s)
    (hga : 0 < vmGa x) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hDK : k0DK x ≤ 0) :
    LexLt3 (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 6)
      (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 0) ∧
    LexLt3 (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 0)
      (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 5) ∧
    LexLt3 (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 5)
      (lexZ F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
  obtain ⟨hrel1, _, _⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2pos : 0 < k0c2 x := by unfold k0c2; exact hB3
  have hc2 : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hAq : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := (vm_ABC_pos F).1
  have hCq : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  have vec1 := v4063_vec1 (x := x) hdec
  have hCA : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_right, hc.1, neg_zero]
  have hCx5 : ⟪x 6 - x 4, x 5 - x 4⟫ = 0 := by
    rw [show x 5 - x 4 = (x 5 - x 0) + (x 0 - x 4) by abel, inner_add_right, hc.2, hCA, add_zero]
  have e : ⟪x 0 - x 4, x 3 - x 4⟫ = (1 - s - t) * ⟪x 0 - x 4, x 0 - x 4⟫ + t * ⟪x 0 - x 4, x 5 - x 4⟫ := by
    rw [vec1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha5 : t * ⟪x 0 - x 4, x 5 - x 4⟫ = (s + t - 1) * ⟪x 0 - x 4, x 0 - x 4⟫ := by
    linear_combination hRA - e
  have hpA : ⟪x 0 - x 4, x 0 - x 4⟫ < ⟪x 0 - x 4, x 5 - x 4⟫ := by
    have h : t * (⟪x 0 - x 4, x 5 - x 4⟫ - ⟪x 0 - x 4, x 0 - x 4⟫) = (s - 1) * ⟪x 0 - x 4, x 0 - x 4⟫ := by
      linear_combination ha5
    have := (mul_pos_iff_of_pos_left ht0).1 (by rw [h]; exact mul_pos (sub_pos.2 hs1) hAq)
    linarith
  have hle0 : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ vmAl x * ⟪x 0 - x 4, x 0 - x 4⟫ := by
    have hAne : vmA x ≠ 0 := hAq.ne'
    have rα : vmAl x * vmA x = ⟪x 2 - x 4, x 0 - x 4⟫ := by unfold vmAl; field_simp
    have hv : s + t - 1 ≤ vmAl x * t := by
      by_contra hn
      have hn' := not_le.1 hn
      have h2 : k0c2 x ≤ oblX0 x 4 := by linarith
      have hs' : 0 ≤ s + t - 1 := by linarith
      have hr1 : k0c2 x * (vmAl x * t) = oblX0 x 4 * (s + t - 1) := by linear_combination hrel1
      linarith only [mul_lt_mul_of_pos_left hn' hc2pos, mul_le_mul_of_nonneg_right h2 hs', hrel1,
        hn', hc2pos, h2, hs']
    have hm : t * ⟪x 0 - x 4, x 5 - x 4⟫ ≤ t * (vmAl x * ⟪x 0 - x 4, x 0 - x 4⟫) := by
      rw [ha5]
      linarith only [mul_le_mul_of_nonneg_right hv hAq.le, hv, hAq]
    exact le_of_mul_le_mul_left hm ht0
  have m6 : ⟪x 6, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ := v4063_eq_of _ _ _ hCA
  have m0 : ⟪x 0, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ + ⟪x 0 - x 4, x 0 - x 4⟫ := by
    have h : ⟪x 0 - x 4, x 0 - x 4⟫ = ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ := by rw [inner_sub_left]
    linarith
  have m5 : ⟪x 5, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ + ⟪x 0 - x 4, x 5 - x 4⟫ := by
    have h : ⟪x 5 - x 4, x 0 - x 4⟫ = ⟪x 5, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ := by rw [inner_sub_left]
    have hcm := real_inner_comm (x 0 - x 4) (x 5 - x 4)
    linarith
  have m2 : ⟪x 2, x 0 - x 4⟫ = ⟪x 4, x 0 - x 4⟫ + vmAl x * ⟪x 0 - x 4, x 0 - x 4⟫ := by
    have hAne : vmA x ≠ 0 := hAq.ne'
    have rα : vmAl x * vmA x = ⟪x 2 - x 4, x 0 - x 4⟫ := by unfold vmAl; field_simp
    have rα' : vmAl x * ⟪x 0 - x 4, x 0 - x 4⟫ = ⟪x 2 - x 4, x 0 - x 4⟫ := rα
    have h : ⟪x 2 - x 4, x 0 - x 4⟫ = ⟪x 2, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ := by rw [inner_sub_left]
    linarith
  have mC5 : ⟪x 5, x 6 - x 4⟫ = ⟪x 4, x 6 - x 4⟫ := v4063_eq_of' _ _ _ hCx5
  have mC2 : ⟪x 2, x 6 - x 4⟫ = ⟪x 4, x 6 - x 4⟫ + vmGa x * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    have hCne : vmC x ≠ 0 := hCq.ne'
    have rγ : vmGa x * vmC x = ⟪x 2 - x 4, x 6 - x 4⟫ := by unfold vmGa; field_simp
    have rγ' : vmGa x * ⟪x 6 - x 4, x 6 - x 4⟫ = ⟪x 2 - x 4, x 6 - x 4⟫ := rγ
    have h : ⟪x 2 - x 4, x 6 - x 4⟫ = ⟪x 2, x 6 - x 4⟫ - ⟪x 4, x 6 - x 4⟫ := by rw [inner_sub_left]
    linarith
  have hGC : 0 < vmGa x * ⟪x 6 - x 4, x 6 - x 4⟫ := mul_pos hga hCq
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 6, x 0 - x 4⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 3 - x 4⟫)
      (⟪x 0, x 0 - x 4⟫, ⟪x 0, x 6 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  · show LexLt3 (⟪x 0, x 0 - x 4⟫, ⟪x 0, x 6 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 5, x 0 - x 4⟫, ⟪x 5, x 6 - x 4⟫, ⟪x 5, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  · show LexLt3 (⟪x 5, x 0 - x 4⟫, ⟪x 5, x 6 - x 4⟫, ⟪x 5, x 3 - x 4⟫)
      (⟪x 2, x 0 - x 4⟫, ⟪x 2, x 6 - x 4⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    rcases hle0.lt_or_eq with hlt | heq
    · left
      linarith
    · right
      refine ⟨by linarith, Or.inl ?_⟩
      linarith

theorem a130_v4063_neg (F : S0xFac 9 s0x_S24 x)    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)    (h4 : 1 ≤ oblX0 x 4) (ht1 : t < 1) (hs1 : 1 < s) : Gen.LexAny F := by
  have hal := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hbe := a130v_be F hkJ hc hRA hdec ht0 ht1 hB3 hDK
  have f7 := a130v_f7 F hc hRA hdec hal hbe hga
  have f6 := a130v_f6 F hs ht1 hdec
  obtain ⟨l60, l05, l52⟩ := a130v_lex F hkJ hc hRA hdec ht0 hs1 hga hB3 hDK
  rcases h4.lt_or_eq with h4' | h4'
  · exact lexAny_of_view F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) a130Rim
      ({0, 1, 2, 5} : Finset (Fin 9)) ({3, 4, 6, 7, 8} : Finset (Fin 9))
      [(5, 0, .pos), (6, 0, .neg), (7, 0, .neg)]
      ⟨a130v_f5p F h4', f6, f7⟩ [] trivial [] trivial [[(6, 0)], [(0, 5)], [(5, 2)]] ⟨l60, l05, l52⟩
      (by decide)
  · exact lexAny_of_view F ![.pair 0 4, .pair 6 4, .pair 3 4] (![0, 0, 0] : Fin 3 → ℝ³) a130Rim
      ({0, 1, 2, 5} : Finset (Fin 9)) ({3, 4, 6, 7, 8} : Finset (Fin 9))
      [(5, 0, .zero), (6, 0, .neg), (7, 0, .neg)]
      ⟨a130v_f5z F h4'.symm, f6, f7⟩ [] trivial [] trivial [[(6, 0)], [(0, 5)], [(5, 2)]] ⟨l60, l05, l52⟩
      (by decide)


/-! ### W_neg -/

def a130wL : Fin 3 → Lev := ![.free, .pair 4 0, .pair 4 3]
def a130wRim4 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def a130wRim5 : ZMod 5 → Fin 7 := ![0, 6, 3, 2, 5]

private theorem a130w_base (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hDK : k0DK x ≤ 0) :
    vmAl x = (s + t - 1) * vmBe x ∧ 1 ≤ t * vmBe x ∧ k0c2 x * (t * vmBe x - 1) = -k0DK x ∧
      k0c2 x * vmGa x = k0c6 x ∧ 0 < k0c2 x := by
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2pos : 0 < k0c2 x := by unfold k0c2; exact hB3
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have h0 : k0c2 x * t * (vmAl x - (s + t - 1) * vmBe x) = 0 := by
    linear_combination r1 - (s + t - 1) * r2
  have hal : vmAl x = (s + t - 1) * vmBe x := by
    have := (mul_eq_zero.1 h0).resolve_left (mul_pos hc2pos ht0).ne'
    linarith
  have hbe : 1 ≤ t * vmBe x := by
    by_contra hn
    have hn' := not_le.1 hn
    have ha4 := vm_a4_pos F
    linarith only [mul_lt_mul_of_pos_left hn' hc2pos, hDK, r2, hc2d, hn', hc2pos]
  exact ⟨hal, hbe, by linear_combination r2 - hc2d, r3, hc2pos⟩

private theorem wn_key {A C m t α β γ P nA nC : ℝ} (hα : α = m * β) (e5 : t * P = P + m * nA)
    (e2 : P = α * nA + β * P + γ * nC) :
    m * γ * (-(C * nA) - A * nC) = P * (m * (t * β - 1) * A - (t - 1) * C * γ) := by
  have h1 : m * nA = (t - 1) * P := by linarith
  have h2 : γ * nC = P * (1 - t * β) := by linear_combination (-1) * e2 - β * h1 - nA * hα
  linear_combination (-C * γ) * h1 + (-A * m) * h2

private theorem a130w_f6q (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hal : vmAl x = (s + t - 1) * vmBe x) :
    ⟪F.N 6, wV1 x⟫ * (vmA x * vmC x * ((s + t - 1) * vmGa x)) =
      (-F.f 6 (x 4)) * ((s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x) := by
  have e5 := w_e5 F hdec 6
  have e2 := w_e2 F hc hRA hdec 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  have k := wn_key (A := vmA x) (C := vmC x) (m := s + t - 1) (t := t) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (P := -F.f 6 (x 4)) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    hal (by linear_combination e5) (by linear_combination e2)
  have p := w_pair F 6
  calc _ = (⟪F.N 6, wV1 x⟫ * (vmA x * vmC x)) * ((s + t - 1) * vmGa x) := by ring
    _ = _ := by rw [p]; linear_combination k

private theorem a130w_f6neg (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hal : vmAl x = (s + t - 1) * vmBe x) (hga : 0 < vmGa x)
    (hQ : (s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x < 0) : ⟪F.N 6, wV1 x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have k := a130w_f6q F hc hRA hdec hal
  have hpos : 0 < vmA x * vmC x * ((s + t - 1) * vmGa x) := mul_pos (mul_pos hA hC) (mul_pos hm hga)
  have : (-F.f 6 (x 4)) * ((s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x) < 0 :=
    mul_neg_of_pos_of_neg (neg_pos.2 f4) hQ
  rw [← k] at this
  by_contra hn
  linarith only [mul_nonneg (not_lt.1 hn) hpos.le, this, hpos]

private theorem a130w_f6pos (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hal : vmAl x = (s + t - 1) * vmBe x) (hga : 0 < vmGa x)
    (hQ : 0 < (s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x) : 0 < ⟪F.N 6, wV1 x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have k := a130w_f6q F hc hRA hdec hal
  have hpos : 0 < vmA x * vmC x * ((s + t - 1) * vmGa x) := mul_pos (mul_pos hA hC) (mul_pos hm hga)
  have : 0 < (-F.f 6 (x 4)) * ((s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x) :=
    mul_pos (neg_pos.2 f4) hQ
  rw [← k] at this
  exact (mul_pos_iff_of_pos_right hpos).1 this

private theorem a130w_f6zero (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hal : vmAl x = (s + t - 1) * vmBe x) (hga : 0 < vmGa x)
    (hQ : (s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x = 0) : ⟪F.N 6, wV1 x⟫ = 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have k := a130w_f6q F hc hRA hdec hal
  rw [hQ, mul_zero] at k
  have hpos : 0 < vmA x * vmC x * ((s + t - 1) * vmGa x) := mul_pos (mul_pos hA hC) (mul_pos hm hga)
  exact (mul_eq_zero.1 k).resolve_right hpos.ne'

private theorem a130w_f6t1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) (ht : t = 1) :
    ⟪F.N 6, x 4 - x 0⟫ = 0 ∧ ⟪F.N 6, x 4 - x 3⟫ < 0 := by
  have e5 := w_e5 F hdec 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide), ht] at e5
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have h : (s + 1 - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = 0 := by linear_combination (-1 : ℝ) * e5
  have hm' : s + 1 - 1 ≠ 0 := by rw [ht] at hm; linarith
  have h0 := (mul_eq_zero.1 h).resolve_left hm'
  constructor
  · rw [F.inner_sub]; linarith
  · rw [F.inner_sub, F.zero 6 3 (by decide)]; linarith

private theorem wn_f7 {A C α β γ P nA : ℝ} (hα0 : 0 < α) (hP : 0 < P)
    (hreg : C * (β + γ - 1) < A * α) (e2 : P = α * nA + β * P + γ * P) : -(C * nA) - A * P < 0 := by
  have hkey : α * (-(C * nA) - A * P) = P * (C * (β + γ - 1) - A * α) := by
    linear_combination C * e2
  have : α * (-(C * nA) - A * P) < 0 := by rw [hkey]; exact mul_neg_of_pos_of_neg hP (by linarith)
  by_contra hn
  nlinarith [mul_nonneg hα0.le (not_lt.1 hn)]

private theorem a130w_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hal : 0 < vmAl x)
    (hreg : vmC x * (vmBe x + vmGa x - 1) < vmA x * vmAl x) : ⟪F.N 7, wV1 x⟫ < 0 := by
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  apply w_neg_of F
  rw [F.zero 7 6 (by decide)]
  have := wn_f7 (A := vmA x) (C := vmC x) (α := vmAl x) (β := vmBe x) (γ := vmGa x)
    (P := -F.f 7 (x 4)) (nA := F.f 7 (x 0) - F.f 7 (x 4)) hal (neg_pos.2 f4) hreg
    (by linear_combination e2)
  linarith

private theorem a130w_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) (hs1 : 1 < s) (hal : vmAl x = (s + t - 1) * vmBe x) (hga : 0 < vmGa x)
    (hbe : 1 ≤ t * vmBe x) :
    LexLt3 (lexZ F a130wL (wFr x) 5) (lexZ F a130wL (wFr x) 0) ∧
    LexLt3 (lexZ F a130wL (wFr x) 0) (lexZ F a130wL (wFr x) 6) ∧
    LexLt3 (lexZ F a130wL (wFr x) 6) (lexZ F a130wL (wFr x) 3) ∧
    LexLt3 (lexZ F a130wL (wFr x) 2) (lexZ F a130wL (wFr x) 5) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc hRA hdec
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hA'' : ⟪x 4 - x 0, x 4 - x 0⟫ = vmA x := by
    rw [← hA', show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_neg]
  have l1 : ⟪x 6, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ = vmA x := by
    rw [← inner_sub_left, show x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) by abel, inner_add_left, hA'',
      show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, hCA]
    ring
  have l0 : ⟪x 6, wV1 x⟫ - ⟪x 0, wV1 x⟫ = 0 := by
    rw [← inner_sub_left, show x 6 - x 0 = (x 6 - x 4) - (x 0 - x 4) by abel, inner_sub_left, vA, vC]; ring
  have d6 : ⟪x 3, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 1 := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, vB, vC]; ring
  have d50 : 0 < ⟪x 0, wV1 x⟫ - ⟪x 5, wV1 x⟫ := by
    rw [← inner_sub_left, show x 0 - x 5 = (x 0 - x 4) - (x 5 - x 4) by abel, inner_sub_left, vA]
    have : t * (-1 - ⟪x 5 - x 4, wV1 x⟫) = s - 1 := by linear_combination (-1 : ℝ) * v5
    have h1 : 0 < t * (-1 - ⟪x 5 - x 4, wV1 x⟫) := by rw [this]; linarith
    exact (mul_pos_iff_of_pos_left ht).1 h1
  have m0 : 0 < ⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫ := by
    rw [← inner_sub_left, show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, inner_sub_left, v2]
    have h1 : 0 < t * (⟪x 5 - x 4, wV1 x⟫ - -(vmAl x + vmGa x)) := by
      have : t * (⟪x 5 - x 4, wV1 x⟫ - -(vmAl x + vmGa x)) =
          -(s + t - 1) + t * vmAl x + t * vmGa x := by linear_combination v5
      rw [this, hal]
      linarith only [mul_nonneg (by linarith : 0 ≤ s + t - 1) (sub_nonneg.2 hbe),
        mul_pos ht hga, ht, hs1, hbe, hga]
    exact (mul_pos_iff_of_pos_left ht).1 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show LexLt3 (⟪x 5, wV1 x⟫, ⟪x 5, x 4 - x 0⟫, ⟪x 5, x 4 - x 3⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    exact d50
  · show LexLt3 (⟪x 0, wV1 x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 4 - x 3⟫) (⟪x 6, wV1 x⟫, ⟪x 6, x 4 - x 0⟫, ⟪x 6, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨l0, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 4 - x 0⟫, ⟪x 6, x 4 - x 3⟫) (⟪x 3, wV1 x⟫, ⟪x 3, x 4 - x 0⟫, ⟪x 3, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  · show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 4 - x 0⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 4 - x 0⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    exact m0

/-- Common facts of W_neg: facet signs and the rim chain. -/
private theorem a130w_facts (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h4 : 1 ≤ oblX0 x 4) (hs1 : 1 < s) (hk7 : 0 < wKap7 x) (hxW : vmC x * wKap7 x < vmA x)
    (hk6 : vmA x * (t * vmBe x - 1) < vmC x * vmGa x) :
    ⟪F.N 0, wV1 x⟫ < 0 ∧ ⟪F.N 1, wV1 x⟫ < 0 ∧ ⟪F.N 2, wV1 x⟫ < 0 ∧ 0 < ⟪F.N 3, wV1 x⟫ ∧
    ⟪F.N 4, wV1 x⟫ = 0 ∧ ⟪F.N 5, wV1 x⟫ < 0 ∧ ⟪F.N 7, wV1 x⟫ < 0 ∧ 0 < ⟪F.N 8, wV1 x⟫ ∧
    LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 4 - x 0⟫ ⟪F.N 4, x 4 - x 3⟫ ∧
    (LexLt3 (lexZ F a130wL (wFr x) 5) (lexZ F a130wL (wFr x) 0) ∧
    LexLt3 (lexZ F a130wL (wFr x) 0) (lexZ F a130wL (wFr x) 6) ∧
    LexLt3 (lexZ F a130wL (wFr x) 6) (lexZ F a130wL (wFr x) 3) ∧
    LexLt3 (lexZ F a130wL (wFr x) 2) (lexZ F a130wL (wFr x) 5)) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hal0 := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  obtain ⟨hal, hbe1, e1, r3, hc2pos⟩ := a130w_base F hkJ hc hRA hdec ht0 hB3 hDK
  have hk' : vmA x * (-k0DK x) < vmC x * k0c6 x := by
    have := mul_lt_mul_of_pos_left hk6 hc2pos
    have e : vmA x * (-k0DK x) = k0c2 x * (vmA x * (t * vmBe x - 1)) := by rw [← e1]; ring
    have e' : vmC x * k0c6 x = k0c2 x * (vmC x * vmGa x) := by rw [← r3]; ring
    rw [e, e']; exact this
  have hreg : vmC x * (vmBe x + vmGa x - 1) < vmA x * vmAl x := by
    have h := mul_lt_mul_of_pos_right hxW hal0
    have e : wKap7 x * vmAl x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
    nlinarith only [h, e, hk7, hxW, hA]
  have f4a : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4 := w_f4 F
  refine ⟨w_f0 F (w_c4 F hkJ hk'), w_f1 F, w_f2 F hc hRA hdec hga hal hk6, w_f3 F, f4, w_f5 F h4,
    a130w_f7 F hc hRA hdec hal0 hreg, w_f8 F, Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩, ?_⟩
  exact a130w_lex F hc hRA hdec ht0 hs1 hal hga hbe1

private theorem a130w_f6L1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * ⟪F.N 6, x 0 - x 4⟫ = (t - 1) * (-F.f 6 (x 0)) := by
  have hv := v4063_vec5 (x := x) hdec
  have e3 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    have h := F.hN 6 (x 3) (x 5)
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide), sub_self] at h
    exact h.symm
  have e1 : ⟪F.N 6, x 0 - x 5⟫ = F.f 6 (x 0) := by
    have h := F.hN 6 (x 0) (x 5)
    rw [F.zero 6 5 (by decide), sub_zero] at h
    exact h.symm
  have e2 : ⟪F.N 6, x 4 - x 0⟫ = -⟪F.N 6, x 0 - x 4⟫ := by
    rw [← inner_neg_right, neg_sub]
  have e5 : ⟪F.N 6, x 3 - x 5⟫ = (1 - t) * ⟪F.N 6, x 0 - x 5⟫ + s * ⟪F.N 6, x 4 - x 0⟫ := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [e1, e3, e2] at e5
  linear_combination e5

/-- **W_neg with only the lower bound `x > kappa_6`** (the `xU` refinement for `t > 1` is not needed). -/
private theorem a130_Wneg_nolow_w (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h4 : 1 ≤ oblX0 x 4) (hs1 : 1 < s) (hk7 : 0 < wKap7 x)
    (hxW : vmC x * wKap7 x < vmA x)
    (hk6 : vmA x * (t * vmBe x - 1) < vmC x * vmGa x) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hga := vm_gamma_pos F hc hRA hdec
  obtain ⟨hal, hbe1, e1, r3, hc2pos⟩ := a130w_base F hkJ hc hRA hdec ht0 hB3 hDK
  obtain ⟨f0, f1, f2, f3, f4, f5, f7, f8, lf4, l50, l06, l63, l25⟩ :=
    a130w_facts F hkJ hc hRA hdec ht0 hDK hB3 h4 hs1 hk7 hxW hk6
  have hu : 0 ≤ (s + t - 1) * (t * vmBe x - 1) * vmA x :=
    mul_nonneg (mul_nonneg hm.le (by linarith)) hA.le
  rcases lt_trichotomy ((s + t - 1) * (t * vmBe x - 1) * vmA x - (t - 1) * vmC x * vmGa x) 0 with hQ | hQ | hQ
  · have f6 := a130w_f6neg F hc hRA hdec hm hal hga hQ
    exact lexAny_of_view F a130wL (wFr x) a130wRim4 ({3, 4, 8} : Finset (Fin 9))
      ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
      [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg),
        (2, 0, .neg), (0, 0, .neg)]
      ⟨f1, f3, f4, f8, f5, f6, f7, f2, f0⟩
      [] trivial [(4, true)] lf4 [[(5, 0)], [(0, 6)], [(6, 3)]] ⟨l50, l06, l63⟩ (by decide)
  · have f6 := a130w_f6zero F hc hRA hdec hm hal hga hQ
    have key := a130w_f6L1 F hdec
    have f0x : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
    have lf6 : LexPos3 (-⟪F.N 6, wV1 x⟫) (-⟪F.N 6, x 4 - x 0⟫) (-⟪F.N 6, x 4 - x 3⟫) := by
      rcases lt_trichotomy t 1 with h | h | h
      · exfalso
        have : 0 < (1 - t) * (vmC x * vmGa x) := mul_pos (by linarith) (mul_pos hC hga)
        linarith only [hu, hQ, this]
      · obtain ⟨g1, g2⟩ := a130w_f6t1 F hdec hm h
        exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
      · have h1 : 0 < s * ⟪F.N 6, x 0 - x 4⟫ := by
          rw [key]; exact mul_pos (by linarith) (neg_pos.2 f0x)
        have h2 : 0 < ⟪F.N 6, x 0 - x 4⟫ := (mul_pos_iff_of_pos_left hs).1 h1
        have h3 : ⟪F.N 6, x 4 - x 0⟫ = -⟪F.N 6, x 0 - x 4⟫ := by
          rw [← inner_neg_right, neg_sub]
        exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    exact lexAny_of_view F a130wL (wFr x) a130wRim4 ({3, 4, 8} : Finset (Fin 9))
      ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
      [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .zero), (7, 0, .neg),
        (2, 0, .neg), (0, 0, .neg)]
      ⟨f1, f3, f4, f8, f5, f6, f7, f2, f0⟩
      [] trivial [(4, true), (6, false)] ⟨lf4, lf6⟩
      [[(5, 0)], [(0, 6)], [(6, 3)]] ⟨l50, l06, l63⟩ (by decide)
  · have f6 := a130w_f6pos F hc hRA hdec hm hal hga hQ
    exact lexAny_of_view F a130wL (wFr x) a130wRim5 ({3, 4, 6, 8} : Finset (Fin 9))
      ({0, 1, 2, 5, 7} : Finset (Fin 9))
      [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg),
        (2, 0, .neg), (0, 0, .neg)]
      ⟨f1, f3, f4, f8, f5, f6, f7, f2, f0⟩
      [] trivial [(4, true)] lf4 [[(2, 5)], [(5, 0)], [(0, 6)], [(6, 3)]] ⟨l25, l50, l06, l63⟩ (by decide)

theorem a130_Wneg (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h4 : 1 ≤ oblX0 x 4) (hs1 : 1 < s) (hk7 : 0 < wKap7 x)
    (hxW : vmC x * wKap7 x < vmA x)
    (ht : (1 < t ∧ (s + t - 1) * wKap6 x t * vmA x < (t - 1) * vmC x) ∨
      (t ≤ 1 ∧ wKap6 x t * vmA x < vmC x)) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hga := vm_gamma_pos F hc hRA hdec
  obtain ⟨hal, hbe1, e1, r3, hc2pos⟩ := a130w_base F hkJ hc hRA hdec ht0 hB3 hDK
  have hκ : wKap6 x t * vmGa x = t * vmBe x - 1 := by unfold wKap6; field_simp
  have hu : 0 ≤ vmA x * (t * vmBe x - 1) := mul_nonneg hA.le (by linarith)
  have hk6 : vmA x * (t * vmBe x - 1) < vmC x * vmGa x := by
    rcases ht with ⟨h1, h⟩ | ⟨h1, h⟩
    · have h' := mul_lt_mul_of_pos_right h hga
      have e : (s + t - 1) * wKap6 x t * vmA x * vmGa x = (s + t - 1) * (t * vmBe x - 1) * vmA x := by
        linear_combination ((s + t - 1) * vmA x) * hκ
      rw [e] at h'
      by_contra hn
      have hn' := not_lt.1 hn
      have h2 : (t - 1) * (vmC x * vmGa x) ≤ (t - 1) * (vmA x * (t * vmBe x - 1)) :=
        mul_le_mul_of_nonneg_left hn' (by linarith)
      linarith only [mul_le_mul_of_nonneg_right (by linarith : t - 1 ≤ s + t - 1) hu, hs1, h',
        h2, hu]
    · have h' := mul_lt_mul_of_pos_right h hga
      have e : wKap6 x t * vmA x * vmGa x = vmA x * (t * vmBe x - 1) := by
        linear_combination (vmA x) * hκ
      rw [e] at h'
      exact h'
  exact a130_Wneg_nolow_w F hkJ hc hRA hdec hs ht0 hDK hB3 h4 hs1 hk7 hxW hk6

end Minimality.T24.OSpec
