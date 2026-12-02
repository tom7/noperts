module

public import Minimality.Type24OffOB1K0Close3
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VS
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1K0TC
public import Minimality.Type24OffOB1K0A130W
public import Minimality.Type24OffOB1K0A130P
public import Minimality.Type24OffOB1
public import Minimality.Type24Regions
public import Minimality.Type24OffOB1K0AsmId

/-!
# Type24OffOB1K0AsmReg

K0OpenRAr regime lemmas R1, R2, R3 (DK < 0), R3 at DK = 0 with s > 1, R5 (kappa_7 > 0): case trees on the thresholds xW / xV / xU / xM with one landed letter per leaf (K0 ASSEMBLY BY REGIME, RISK-OFFOB1-1201). (workflow lean-tiered: haiku 5/5; Haiku proved k0asm_R1, k0asm_R2, k0asm_R3, k0asm_R3_dk0, k0asm_R5).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! K0 ASSEMBLY BY REGIME (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

-- from h_k0asm_R1_1.lean
theorem k0asm_R1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) (ht1 : t < 1) (hs1 : 1 < s) : Gen.LexAny F :=
  a130_v4063_neg F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 ht1 hs1

-- from h_k0asm_R2_1.lean
theorem k0asm_R2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) (hΔ : 0 ≤ Delta24 x) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hnG1 : ¬ (oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x)) : Gen.LexAny F
 := by
  by_cases hx : vmC x * wKap7 x ≤ vmA x
  · have hb3 : 1 < oblX2 x 3 := not_le.mp (fun h => hnG1 ⟨h, hx⟩)
    have hbe := k0asm_be_tlt1 F hkJ hc hRA hdec hs ht0 hst hDK ht1
    have hxV := k0asm_ord_V F hc hRA hdec hbe hx
    exact a130_P23b F hkJ hc hRA hdec hs ht0 hst hDK hB3 ht1.le hbe hxV hb3
  · have hreg : vmA x < wKap7 x * vmC x := by
      rw [mul_comm]; exact not_le.mp hx
    exact lexAny_of_W_g F hkJ hc hRA hdec ht0 hst hDK hΔ h4 hreg (Or.inl ⟨ht1.le, Or.inl ht1⟩)

-- from h_k0asm_R3_1.lean
theorem k0asm_R3_vs (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0) (ht1 : t = 1)
    (hDKs : k0DK x < 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hcase : vmC x * vmGa x < vmA x * vmAl x) : Gen.LexAny F := by
  have hA : 0 < vmA x := (vm_ABC_pos F).1
  have hga : 0 < vmGa x := vm_gamma_pos F hc hRA hdec
  have hreg : vmC x / vmA x < vmAl x / vmGa x := by
    rw [div_lt_div_iff₀ hA hga]
    nlinarith [hcase]
  have h7 : F.f 7 (x 0) < F.f 7 (x 4) := vm_bonus F hkJ hc hRA hdec ht0 ht1.le hDK
  exact lexAny_of_vacstar_g F hkJ hc hRA hdec hs ht0 hDK ht1.ge (Or.inr hDKs) hB1 h7 hreg

theorem k0asm_R3_W (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hΔ : 0 ≤ Delta24 x) (h4 : 1 ≤ oblX0 x 4) (ht1 : t = 1)
    (hDKs : k0DK x < 0)
    (hbe : 1 < vmBe x) (hx : vmA x * vmAl x ≤ vmC x * vmGa x) : Gen.LexAny F :=
  lexAny_of_W_g F hkJ hc hRA hdec ht0 hst hDK hΔ h4 (k0asm_ord_W F hc hRA hdec hbe hx)
    (Or.inl ⟨ht1.le, Or.inr hDKs⟩)

theorem k0asm_R3 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (h4 : 1 ≤ oblX0 x 4) (hΔ : 0 ≤ Delta24 x) (ht1 : t = 1) (hDKs : k0DK x < 0) : Gen.LexAny F := by
  have hbe : 1 < vmBe x := (k0asm_be_t1 F hkJ hc hRA hdec hs ht0 hst hDK ht1).1 hDKs
  by_cases hcase : vmC x * vmGa x < vmA x * vmAl x
  · exact k0asm_R3_vs F hkJ hc hRA hdec hs ht0 hDK ht1 hDKs hB1 hcase
  · have hcase2 := not_lt.mp hcase
    exact k0asm_R3_W F hkJ hc hRA hdec ht0 hst hDK hΔ h4 ht1 hDKs hbe hcase2

-- from h_k0asm_R3_dk0_1.lean
theorem k0asm_R3_dk0_wk6 {t : ℝ} (ht1 : t = 1) (hbe : vmBe x = 1) : wKap6 x t = 0 := by
  unfold wKap6
  rw [ht1, hbe]
  norm_num

theorem k0asm_R3_dk0 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) (ht1 : t = 1) (hDK0 : k0DK x = 0) (hs1 : 1 < s) (hxW : vmC x * wKap7 x < vmA x) : Gen.LexAny F
  := by
  have hbe : vmBe x = 1 := (k0asm_be_t1 F hkJ hc hRA hdec hs ht0 hst hDK ht1).2 hDK0
  have hn7 : F.f 7 (x 0) < F.f 7 (x 4) := vm_bonus F hkJ hc hRA hdec ht0 ht1.le hDK
  have hk7 : 0 < wKap7 x := (k0asm_h7_iff F hc hRA hdec).1 hn7
  have hC : 0 < vmC x := (vm_ABC_pos F).2.2
  have h6 : wKap6 x t = 0 := k0asm_R3_dk0_wk6 ht1 hbe
  exact a130_Wneg F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 hs1 hn7 hk7 hxW
    (Or.inr ⟨ht1.le, by rw [h6, zero_mul]; exact hC⟩)

-- from h_k0asm_R5_1.lean
theorem k0asm_R5_c1 (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 ≤ vmBe x) (hx : vmA x * vmAl x ≤ vmC x * vmGa x) :
    vmA x ≤ wKap7 x * vmC x := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA hdec
  have hw : wKap7 x * vmAl x = vmBe x + vmGa x - 1 := div_mul_cancel₀ _ hal.ne'
  have e : (wKap7 x * vmC x) * vmAl x = vmC x * (vmBe x + vmGa x - 1) := by
    rw [← hw]; ring
  have key : vmA x * vmAl x ≤ (wKap7 x * vmC x) * vmAl x := by
    rw [e]; nlinarith [mul_nonneg hC.le (sub_nonneg.2 hbe)]
  exact le_of_mul_le_mul_right key hal

theorem k0asm_R5_c2_be1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (ht1 : 1 ≤ t)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hbe : vmBe x = 1) (hx : vmA x * vmAl x ≤ vmC x * vmGa x) :
    (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hne : k0c2 x * t ≠ 0 := (mul_pos hB3 ht0).ne'
  have hal' := k0asm_k7_nonneg_alm F hkJ hc hRA hdec ht0 hne
  have hw6 : wKap6 x t * vmGa x = t * vmBe x - 1 := div_mul_cancel₀ _ hga.ne'
  rw [hbe] at hw6 hal'
  have hx' : vmA x * (s + t - 1) ≤ vmC x * vmGa x := by
    have h := hx
    rw [hal', mul_one] at h
    linarith
  have key : ((s + t - 1) * wKap6 x t * vmA x) * vmGa x ≤ ((t - 1) * vmC x) * vmGa x := by
    have e : ((s + t - 1) * wKap6 x t * vmA x) * vmGa x
        = vmA x * (s + t - 1) * (t * 1 - 1) := by
      linear_combination (s + t - 1) * vmA x * hw6
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hx' (by linarith : (0:ℝ) ≤ t - 1)]
  exact le_of_mul_le_mul_right key hga

theorem k0asm_R5_g2 {x : Fin 7 → ℝ³} {s t : ℝ}
    (hnG2 : ¬ (vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x)))
    (c1 : vmA x ≤ wKap7 x * vmC x) (c2 : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x) :
    1 < oblX0 x 4 ∧ vmA x * vmAl x < vmC x * vmGa x * (1 - 1 / oblX0 x 4) := by
  have h4' : 1 < oblX0 x 4 := by
    by_contra h
    push_neg at h
    exact hnG2 ⟨c1, c2, fun h' => absurd h' (not_lt.2 h)⟩
  refine ⟨h4', ?_⟩
  by_contra hl
  push_neg at hl
  exact hnG2 ⟨c1, c2, fun _ => hl⟩

theorem k0asm_R5_fin (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (ht1 : 1 < t) (hDK : k0DK x ≤ 0) (hh7 : F.f 7 (x 0) < F.f 7 (x 4))
    (c1 : vmA x ≤ wKap7 x * vmC x) (c2 : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hnG2 : ¬ (vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x))) :
    Gen.LexAny F := by
  obtain ⟨h4', hl⟩ := k0asm_R5_g2 hnG2 c1 c2
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hreg : vmAl x / vmGa x < vmC x / vmA x * (1 - 1 / oblX0 x 4) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hga hA]
    nlinarith [hl]
  exact lexAny_of_vmAC_g F hkJ hc hRA hdec hs h4' ht1.le hDK (Or.inl ht1) hh7 hreg

theorem k0asm_R5 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) (hΔ : 0 ≤ Delta24 x) (ht1 : 1 < t) (hs1 : 1 < s) (hk7 : 0 < wKap7 x)
    (hnG2 : ¬ (vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x))) : Gen.LexAny F := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hal := vm_alpha_pos F hc hRA hdec
  have hh7 : F.f 7 (x 0) < F.f 7 (x 4) := (k0asm_h7_iff F hc hRA hdec).mpr hk7
  by_cases hX : vmC x * vmGa x < vmA x * vmAl x
  · exact lexAny_of_vacstar_g F hkJ hc hRA hdec hs ht0 hDK ht1.le (Or.inl ht1) hB1 hh7
      (by rw [div_lt_div_iff₀ hA hga]; nlinarith [hX])
  · push_neg at hX
    rcases lt_trichotomy (vmBe x) 1 with hbe | hbe | hbe
    · have hU := k0asm_ord_U F hkJ hc hRA hdec hs ht0 hst hDK ht1 hbe hX
      by_cases hxW : vmC x * wKap7 x < vmA x
      · exact a130_Wneg F hkJ hc hRA hdec hs ht0 hst hDK hB3 h4 hs1 hh7 hk7 hxW (Or.inl ⟨ht1, hU⟩)
      · push_neg at hxW
        exact k0asm_R5_fin F hkJ hc hRA hdec hs ht1 hDK hh7
          (by linarith [mul_comm (wKap7 x) (vmC x)]) hU.le hnG2
    · exact k0asm_R5_fin F hkJ hc hRA hdec hs ht1 hDK hh7
        (k0asm_R5_c1 F hc hRA hdec hbe.ge hX)
        (k0asm_R5_c2_be1 F hkJ hc hRA hdec ht0 ht1.le hB3 hbe hX) hnG2
    · have hW := k0asm_ord_W F hc hRA hdec hbe hX
      by_cases hWc : (t - 1) * vmC x < (s + t - 1) * wKap6 x t * vmA x
      · exact lexAny_of_W_g F hkJ hc hRA hdec ht0 hst hDK hΔ h4 hW (Or.inr hWc)
      · push_neg at hWc
        exact k0asm_R5_fin F hkJ hc hRA hdec hs ht1 hDK hh7 hW.le hWc hnG2

end Minimality.T24.OSpec
