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

/-!
# Type24OffOB1K0AsmId

K0OpenRAr assembly identities (K0 ASSEMBLY BY REGIME, RISK-OFFOB1-1201): beta_2 vs 1 by t, threshold orderings xW / xV / xU, the facet-7 sign as kappa_7, kappa_7 identity. (workflow lean-tiered: haiku 8/8; Haiku proved k0asm_be_t1, k0asm_be_tlt1, k0asm_ord_W, k0asm_ord_V, k0asm_ord_U, k0asm_h7_iff, k0asm_k7_id, k0asm_k7_nonneg).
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

-- from h_k0asm_be_t1_1.lean
theorem k0asm_be_t1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (ht1 : t = 1) : (k0DK x < 0 → 1 < vmBe x) ∧ (k0DK x = 0 → vmBe x = 1) := by
  subst ht1
  have hw : k0c2 x * vmBe x * 1 = oblX0 x 4 := (w_rel F hkJ hc hRA hdec ht0).2.1
  have hpos : 0 < k0c2 x := w_pos_c2 F hkJ hc hRA hdec ht0 (by linarith)
  have ha : oblX0 x 4 = k0c2 x - k0DK x := by unfold k0c2 k0DK; ring
  have key : k0c2 x * (vmBe x - 1) = - k0DK x := by linear_combination hw + ha
  constructor
  · intro hneg
    by_contra hle
    push_neg at hle
    have hnp : k0c2 x * (vmBe x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
    linarith
  · intro h0
    have h1 : k0c2 x * (vmBe x - 1) = 0 := by rw [key, h0]; ring
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · linarith

-- from h_k0asm_be_tlt1_1.lean
theorem k0asm_be_tlt1_id : k0c2 x - k0DK x = oblX0 x 4 := by
  unfold k0c2 k0DK
  ring

theorem k0asm_be_tlt1_ge (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hm : 0 < s + t - 1) (hDK : k0DK x ≤ 0) : 1 ≤ vmBe x * t := by
  obtain ⟨h1, h2, -⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2 := w_pos_c2 F hkJ hc hRA hdec ht0 hm
  have hid := k0asm_be_tlt1_id (x := x)
  have hprod : k0c2 x * (vmBe x * t - 1) = -k0DK x := by
    linear_combination h2 - hid
  have hnn : 0 ≤ k0c2 x * (vmBe x * t - 1) := by
    rw [hprod]; linarith
  nlinarith [hnn, hc2]

theorem k0asm_be_tlt1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (ht1 : t < 1) : 1 < vmBe x := by
  have hge := k0asm_be_tlt1_ge F hkJ hc hRA hdec ht0 (by linarith) hDK
  by_contra hn
  rw [not_lt] at hn
  have h3 : vmBe x * t ≤ 1 * t := mul_le_mul_of_nonneg_right hn ht0.le
  linarith

-- from h_k0asm_ord_W_1.lean
theorem k0asm_ord_W_prod (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmAl x ∧ 0 < vmGa x ∧ 0 < vmC x := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  exact ⟨vm_alpha_pos F hc hRA hdec, vm_gamma_pos F hc hRA hdec, hC⟩

theorem k0asm_ord_W (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hx : vmA x * vmAl x ≤ vmC x * vmGa x) : vmA x < wKap7 x * vmC x := by
  obtain ⟨hal, -, hC⟩ := k0asm_ord_W_prod F hc hRA hdec
  have hk : wKap7 x * vmAl x = vmBe x + vmGa x - 1 := div_mul_cancel₀ _ hal.ne'
  have h1 : vmC x * vmGa x < vmC x * (vmBe x + vmGa x - 1) := by
    nlinarith [mul_pos hC (sub_pos.2 hbe)]
  have h2 : vmA x * vmAl x < (wKap7 x * vmC x) * vmAl x := by
    have e : (wKap7 x * vmC x) * vmAl x = vmC x * (wKap7 x * vmAl x) := by ring
    rw [e, hk]
    linarith
  exact lt_of_mul_lt_mul_right h2 hal.le

-- from h_k0asm_ord_V_1.lean
theorem k0asm_ord_V (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hx : vmC x * wKap7 x ≤ vmA x) : vmC x * vmGa x < vmA x * vmAl x := by
  have hC : 0 < vmC x := (vm_ABC_pos F).2.2
  have hal : 0 < vmAl x := vm_alpha_pos F hc hRA hdec
  have e : wKap7 x * vmAl x = vmBe x + vmGa x - 1 := by
    unfold wKap7; field_simp
  have h1 : vmC x * (vmBe x - 1) * 1 > 0 := by
    have := sub_pos.2 hbe
    positivity
  have h2 : (vmC x * wKap7 x) * vmAl x ≤ vmA x * vmAl x :=
    mul_le_mul_of_nonneg_right hx hal.le
  nlinarith [h1, h2, e]

-- from h_k0asm_ord_U_1.lean
theorem k0asm_ord_U_alg {A C ga be al m t : ℝ} (hA : 0 < A) (hga : 0 < ga)
    (hm : 0 < m) (ht1 : 1 < t) (hbe : be < 1) (hal : al = m * be) (hx : A * al ≤ C * ga) :
    m * ((t * be - 1) / ga) * A < (t - 1) * C := by
  rw [hal] at hx
  have key : m * (t * be - 1) * A < (t - 1) * C * ga := by
    nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ t - 1),
      mul_pos (mul_pos hm hA) (sub_pos.2 hbe)]
  rw [show m * ((t * be - 1) / ga) * A = (m * (t * be - 1) * A) / ga by ring, div_lt_iff₀ hga]
  linarith [key]

theorem k0asm_ord_U (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (ht1 : 1 < t) (hbe : vmBe x < 1) (hx : vmA x * vmAl x ≤ vmC x * vmGa x) :
    (s + t - 1) * wKap6 x t * vmA x < (t - 1) * vmC x
 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  obtain ⟨h1, h2, -⟩ := w_rel F hkJ hc hRA hdec ht0
  have hk2 := w_pos_c2 F hkJ hc hRA hdec ht0 (by linarith)
  have hal : vmAl x = (s + t - 1) * vmBe x := by
    have h3 : k0c2 x * t * (vmAl x - (s + t - 1) * vmBe x) = 0 := by
      linear_combination h1 - (s + t - 1) * h2
    have h4 : k0c2 x * t ≠ 0 := mul_ne_zero hk2.ne' ht0.ne'
    have h5 := (mul_eq_zero.1 h3).resolve_left h4
    linarith
  unfold wKap6
  exact k0asm_ord_U_alg hA hga (by linarith) ht1 hbe hal hx

-- from h_k0asm_h7_iff_1.lean
theorem k0asm_h7_iff_neg4 (F : S0xFac 9 s0x_S24 x) : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)

theorem k0asm_h7_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.f 7 (x 0) < F.f 7 (x 4) ↔ 0 < wKap7 x
 := by
  have e := tc_P7 F hc hRA hdec
  have hn : F.f 7 (x 4) < 0 := k0asm_h7_iff_neg4 F
  rw [F.inner_sub] at e
  constructor
  · intro h
    by_contra hk
    have hk' : wKap7 x ≤ 0 := not_lt.mp hk
    nlinarith [mul_nonneg (neg_nonneg.mpr hk') (neg_nonneg.mpr hn.le)]
  · intro hk
    nlinarith [mul_pos hk (neg_pos.mpr hn)]

-- from h_k0asm_k7_id_1.lean
theorem k0asm_k7_id_alg (m t be ga al a4 a5 c2 c6 : ℝ) (hm : 0 < m) (ht : 0 < t) (hal : 0 < al)
    (hc2 : 0 < c2) (r1 : c2 * al * t = a4 * m) (r2 : c2 * be * t = a4) (r3 : c2 * ga = c6)
    (hc6 : c6 = c2 + a5 - a4) :
    (be + ga - 1) / al * m * a4 = a4 + t * (a5 - a4) := by
  have hct : c2 * t ≠ 0 := (mul_pos hc2 ht).ne'
  have hA : al = m * be := by
    have h0 : c2 * t * (al - m * be) = 0 := by linear_combination r1 - m * r2
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hct
    · linarith
  have hm0 : m ≠ 0 := hm.ne'
  have hbe : be ≠ 0 := by
    intro h
    have h0 : al = 0 := by rw [hA, h, mul_zero]
    linarith
  have ha4 : a4 = c2 * t * be := by linear_combination -r2
  have key : (be + ga - 1) / al * m * a4 = (be + ga - 1) * c2 * t := by
    rw [hA, ha4]
    field_simp
  rw [key]
  linear_combination r2 + t * r3 + t * hc6

theorem k0asm_k7_id (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) :
    wKap7 x * (s + t - 1) * oblX0 x 4 = oblX0 x 4 + t * (oblX0 x 5 - oblX0 x 4) := by
  have hm : 0 < s + t - 1 := by linarith
  have hc2 := w_pos_c2 F hkJ hc hRA hdec ht0 hm
  have hal := vm_alpha_pos F hc hRA hdec
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc6 : k0c6 x = k0c2 x + oblX0 x 5 - oblX0 x 4 := by
    have := k0_R2 x
    have hk := k0_Kaff_zero F hkJ
    linarith
  unfold wKap7
  exact k0asm_k7_id_alg (s + t - 1) t (vmBe x) (vmGa x) (vmAl x) (oblX0 x 4) (oblX0 x 5)
    (k0c2 x) (k0c6 x) hm ht0 hal hc2 r1 r2 r3 hc6

-- from h_k0asm_k7_nonneg_1.lean
theorem k0asm_k7_nonneg_f7diff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.f 7 (x 0) - F.f 7 (x 4) = wKap7 x * F.f 7 (x 4) := by
  have hal := vm_alpha_pos F hc hRA hdec
  have hal0 : vmAl x ≠ 0 := hal.ne'
  have e := vm_expand F hc hRA hdec 7 2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  have hw : vmAl x * wKap7 x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
  have e' : -F.f 7 (x 4) = vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) + (vmBe x + vmGa x) * (-F.f 7 (x 4)) := by
    unfold vmAl vmBe vmGa; linear_combination e
  apply mul_left_cancel₀ hal0
  linear_combination (-1 : ℝ) * e' + (-F.f 7 (x 4)) * hw

theorem k0asm_k7_nonneg_alm (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hne : k0c2 x * t ≠ 0) : vmAl x = (s + t - 1) * vmBe x := by
  obtain ⟨wr1, wr2, -⟩ := w_rel F hkJ hc hRA hdec ht0
  apply mul_left_cancel₀ hne
  linear_combination wr1 - (s + t - 1) * wr2

theorem k0asm_k7_nonneg_key (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hne : k0c2 x * t ≠ 0)
    (hc6 : k0c6 x - k0c2 x = oblX0 x 5 - oblX0 x 4) :
    wKap7 x * ((s + t - 1) * oblX0 x 4) = oblX0 x 4 + t * (oblX0 x 5 - oblX0 x 4) := by
  obtain ⟨-, wr2, wr3⟩ := w_rel F hkJ hc hRA hdec ht0
  have hal := vm_alpha_pos F hc hRA hdec
  have hal0 : vmAl x ≠ 0 := hal.ne'
  have hw : vmAl x * wKap7 x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
  have halm := k0asm_k7_nonneg_alm F hkJ hc hRA hdec ht0 hne
  linear_combination (1 - wKap7 x * (s + t - 1)) * wr2 + (-(wKap7 x * k0c2 x * t)) * halm
    + (k0c2 x * t) * hw + t * wr3 + t * hc6

theorem k0asm_k7_nonneg (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (h5 : 1 ≤ oblX0 x 5) (ht1 : 1 < t) (hcell : ¬ K0Cell64 F t) : 0 ≤ wKap7 x
 := by
  have hm : 0 < s + t - 1 := by linarith
  have ha4 : 0 < oblX0 x 4 := vm_a4_pos F
  have hc2 := w_pos_c2 F hkJ hc hRA hdec ht0 hm
  have hne : k0c2 x * t ≠ 0 := mul_ne_zero hc2.ne' ht0.ne'
  have hKaff := k0_Kaff_zero F hkJ
  have hR2 := k0_R2 x
  have hc6 : k0c6 x - k0c2 x = oblX0 x 5 - oblX0 x 4 := by linarith
  have hf := k0asm_k7_nonneg_f7diff F hc hRA hdec
  rcases le_or_gt (oblX0 x 4) (oblX0 x 5) with h45 | h45
  · have key := k0asm_k7_nonneg_key F hkJ hc hRA hdec ht0 hne hc6
    have hpos : 0 < wKap7 x * ((s + t - 1) * oblX0 x 4) := by
      rw [key]; nlinarith [mul_nonneg ht0.le (sub_nonneg.2 h45)]
    nlinarith [mul_pos hm ha4, hpos]
  · have ha4' : 1 < oblX0 x 4 := by linarith
    by_contra hneg
    push_neg at hneg
    apply hcell
    unfold K0Cell64
    refine ⟨hkJ, hc, hRA, ha4', ht1, ?_⟩
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    have hp := mul_pos_of_neg_of_neg hneg f4
    linarith [hf]

end Minimality.T24.OSpec
