module

public import Minimality.Type24OffOB1K0G1Split
public import Minimality.Type24OffOB1K0TC

/-!
# Type24OffOB1K0G1Tie

K0 G1 metric tie r = 1 and g = 1 cone: tcb_ge1 (TC2 at 1 <= vmAl), k0_tcU_of_cone, k0_kap7_pos, k0_a2_gt1_of_c4, k0g1t_core, k0G1_tie (k0G1_split without hne), k0G1_g1_cone (g = 1, a2 >= 1, off the window).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

theorem tcb_ge1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x) (htie : vmC x / vmB x = vmBe x / vmGa x)
    (h0 : ⟪F.N 0, tcU x⟫ < 0) (h1 : ⟪F.N 1, tcU x⟫ < 0) (h5 : ⟪F.N 5, tcU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, tcU x⟫) (h6 : 0 < ⟪F.N 6, tcU x⟫)
    (ha : 1 ≤ vmAl x) (hGa : 0 < vmGa x) : Gen.LexAny F := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  refine lexAny_of_tcb_le1_g F hc hRA hdec hk7 htie h0 h1 h5 h2 h6 ?_
  exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hGa hk7).le) (div_pos hC hA)

theorem k0_tcU_of_cone (F : S0xFac 9 s0x_S24 x)
    (E0 : 0 < ⟪F.N 0, x 6 - x 4⟫) (W0 : ⟪F.N 0, k0vb_w x⟫ ≤ 0)
    (E1 : 0 < ⟪F.N 1, x 6 - x 4⟫) (W1 : ⟪F.N 1, k0vb_w x⟫ ≤ 0)
    (E5 : 0 < ⟪F.N 5, x 6 - x 4⟫) (W5 : ⟪F.N 5, k0vb_w x⟫ ≤ 0)
    (E2 : ⟪F.N 2, x 6 - x 4⟫ ≤ 0) (W2 : 0 ≤ ⟪F.N 2, k0vb_w x⟫)
    (hn2 : ⟪F.N 2, x 6 - x 4⟫ < 0 ∨ 0 < ⟪F.N 2, k0vb_w x⟫)
    (E6 : ⟪F.N 6, x 6 - x 4⟫ ≤ 0) (W6 : 0 < ⟪F.N 6, k0vb_w x⟫) :
    ⟪F.N 0, tcU x⟫ < 0 ∧ ⟪F.N 1, tcU x⟫ < 0 ∧ ⟪F.N 5, tcU x⟫ < 0 ∧
      0 < ⟪F.N 2, tcU x⟫ ∧ 0 < ⟪F.N 6, tcU x⟫ := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have e : tcU x = (vmC x / 2) • (k0vb_w x - (x 6 - x 4)) := by
    unfold tcU k0vb_w
    module
  have key : ∀ k : Fin 9, ⟪F.N k, tcU x⟫ = vmC x / 2 * (⟪F.N k, k0vb_w x⟫ - ⟪F.N k, x 6 - x 4⟫) := by
    intro k; rw [e, real_inner_smul_right, inner_sub_right]
  have hC2 : 0 < vmC x / 2 := half_pos hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key]; exact mul_neg_of_pos_of_neg hC2 (by linarith)
  · rw [key]; exact mul_neg_of_pos_of_neg hC2 (by linarith)
  · rw [key]; exact mul_neg_of_pos_of_neg hC2 (by linarith)
  · rw [key]; refine mul_pos hC2 ?_
    rcases hn2 with h | h <;> linarith
  · rw [key]; exact mul_pos hC2 (by linarith)

theorem k0g1t_vmAl (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a2 b2 g : ℝ)
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4)) :
    vmAl x = a2 := by
  obtain ⟨hA, -, -⟩ := vm_ABC_pos F
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have e : ⟪x 2 - x 4, x 0 - x 4⟫ = a2 * vmA x := by
    rw [hx2]; simp only [inner_add_left, real_inner_smul_left, h30, h60]; unfold vmA; ring
  unfold vmAl; rw [e]; field_simp

theorem k0_kap7_pos (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hq : 1 < q) (h4 : 1 ≤ oblX0 x 4) (hA : ¬ K0CornA x) : 0 < wKap7 x := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hg := k0_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq h4 hA
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hAl := k0g1t_vmAl F h3 a2 b2 g hx2
  unfold wKap7
  rw [hGa, hBe, hAl]
  exact div_pos (by linarith) pa2

theorem k0_a2_gt1_of_c4 (F : S0xFac 9 s0x_S24 x)
    (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : 1 ≤ a1) (hc4 : 1 < oblX6 x 4) : 1 < a2 := by
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨-, v3, v4, -⟩ := k0ws_obl_vals hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  rw [v4, lt_div_iff₀ hF06] at hc4
  by_contra h; push Not at h
  nlinarith [mul_nonneg pb1.le (sub_nonneg.2 h), mul_nonneg pb2.le (sub_nonneg.2 ha1)]

/-- Core: cone dispatch for every metric (r = 1 by TC2, else VBC5), given 1 ≤ a2 and the f0 condition. -/
theorem k0g1t_core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hS : ¬ (s = 1 ∧ k0DK x = 0))
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hf0c : (a1 < 1 ∧ 1 ≤ a2) ∨ (1 < oblX6 x 4 ∧ oblX6 x 4 < oblX6 x 3))
    (ha2 : 1 ≤ a2) : Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2', hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2', hb2]; module
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hDKe := k0_mu_DK F hmu
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  have hA : ¬ K0CornA x := fun h => hcorner (Or.inl ⟨h3, Or.inl h⟩)
  have hg1' : 1 ≤ g := k0_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 h4 hA
  have hf0 : 0 < ⟪F.N 0, x 6 - x 4⟫ ∧ ⟪F.N 0, k0vb_w x⟫ < 0 :=
    k0vb_f0 F hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hf0c
  have hA4 := k0vb_A4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 h4
  obtain ⟨hE1, hE5⟩ := k0vb_f15e F
  have hW1 := k0vb_f1w F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1'
  have hW5 := k0vb_f5w F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hA4 hg1'
  obtain ⟨hE2, hW2, hS2⟩ := k0vb_f2 F pg hmu1 hs1 hdec hmu
  obtain ⟨hE6, hW6⟩ := k0vb_f6 F pg hmu1 hmu
  have hs2 : s < 1 ∨ 1 < mu := by
    by_cases hs' : s < 1
    · exact Or.inl hs'
    · right
      have hs'' : s = 1 := le_antisymm hs1 (not_lt.1 hs')
      have hne0 : k0DK x ≠ 0 := fun h => hS ⟨hs'', h⟩
      have hlt : k0DK x < 0 := lt_of_le_of_ne hDK hne0
      by_contra h; push Not at h
      nlinarith [mul_nonneg (sub_nonneg.2 h) hB3.le]
  have hW2' := hS2 hs2
  by_cases hr : vmC x / vmB x = vmBe x / vmGa x
  · obtain ⟨t0, t1, t5, t2, t6⟩ := k0_tcU_of_cone F hf0.1 hf0.2.le hE1 hW1.le hE5 hW5.le hE2 hW2
      (Or.inr hW2') hE6 hW6
    have hk7 := k0_kap7_pos F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 h4 hA
    have hAl := k0g1t_vmAl F h3 a2 b2 g hx2
    exact tcb_ge1 F hc hRA hdec hk7 hr t0 t1 t5 t2 t6 (by rw [hAl]; exact ha2) (by rw [hGa]; exact pg)
  · exact lexAny_of_vbc5_cone F hc hRA hdec (by rw [hBe]; exact pb2) (by rw [hGa]; exact pg)
      hf0.1 hf0.2.le hE1 hW1.le hE5 hW5.le hE2 hW2 (Or.inr hW2') hE6 hW6 hr

theorem k0G1_tie (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hg1 : vmGa x ≠ 1) (hS : ¬ (s = 1 ∧ k0DK x = 0)) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hDKe := k0_mu_DK F hmu
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  have hA : ¬ K0CornA x := fun h => hcorner (Or.inl ⟨h3, Or.inl h⟩)
  have hB : ¬ K0CornB x := fun h => hcorner (Or.inl ⟨h3, Or.inr (Or.inl h)⟩)
  have hg1' : 1 ≤ g := k0_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 h4 hA
  have hgne : g ≠ 1 := by rw [← hGa]; exact hg1
  have hg2 : 1 < g := lt_of_le_of_ne hg1' (Ne.symm hgne)
  by_cases hsub : 1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3)
  · right
    exact k0G1_window_sub F h3 hdec hs ht ht1 hs1 h4 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hsub.1 hg2 hsub.2
  · left
    by_cases ha1 : a1 < 1
    · have ha2g := k0_a2_ge1 F h3 a1 b1 c1 a2 b2 g p q mu hx1 hx2 hx5 ha1 hg2 hB hmu1 hp1 ha2
      exact k0g1t_core F hc hRA hdec hs ht ht1 hs1 hkJ h4 hDK hB3 hcorner hS a1 b1 c1 a2 b2 g p q
        hx1 hx2 hx5 (Or.inl ⟨ha1, ha2g⟩) ha2g
    · push Not at ha1
      have hP : ¬ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3) := fun h => hsub ⟨ha1, h⟩
      push Not at hP
      have hc4 := k0_c4_gt1_of_c5 F hdec hkJ ht1 hst hB1 hB3 hP.2
      have ha2g := k0_a2_gt1_of_c4 F hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 ha1 hc4
      exact k0g1t_core F hc hRA hdec hs ht ht1 hs1 hkJ h4 hDK hB3 hcorner hS a1 b1 c1 a2 b2 g p q
        hx1 hx2 hx5 (Or.inr ⟨hc4, hP.1⟩) ha2g.le

theorem k0G1_g1_cone (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hS : ¬ (s = 1 ∧ k0DK x = 0))
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha2 : 1 ≤ a2)
    (hnw : ¬ (1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3))) :
    Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  by_cases ha1 : a1 < 1
  · exact k0g1t_core F hc hRA hdec hs ht ht1 hs1 hkJ h4 hDK hB3 hcorner hS a1 b1 c1 a2 b2 g p q
      hx1 hx2 hx5 (Or.inl ⟨ha1, ha2⟩) ha2
  · push Not at ha1
    have hP : ¬ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3) := fun h => hnw ⟨ha1, h⟩
    push Not at hP
    have hc4 := k0_c4_gt1_of_c5 F hdec hkJ ht1 hst hB1 hB3 hP.2
    exact k0g1t_core F hc hRA hdec hs ht ht1 hs1 hkJ h4 hDK hB3 hcorner hS a1 b1 c1 a2 b2 g p q
      hx1 hx2 hx5 (Or.inr ⟨hc4, hP.1⟩) ha2

end Minimality.T24.K0fc
