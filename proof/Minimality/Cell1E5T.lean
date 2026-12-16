import Minimality.Cell1Wire
import Minimality.E5AV
import Minimality.Type24SplitFamily

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire

namespace Minimality.Cell1E5T

variable {x : Fin 7 → ℝ³}

/-- depth of `x v - x 1` at `capView x (-1) 1 ε`, from frame coordinates. -/
theorem depthU {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) (ε : ℝ) :
    ⟪x v - x 1, capView x (-1) 1 ε⟫ =
      -X * G00 x + Y * G11 x + Z * ε * G22 x + (Y - X) * h01 x - (X * ε - Z) * h02 x
        - (Y * ε + Z) * h12 x := by
  rw [depth_of_coords hu]; ring

theorem inner_cv (y : ℝ³) (ε : ℝ) :
    ⟪y, capView x (-1) 1 ε⟫ = ⟪y, capView x (-1) 1 0⟫ + ε * ⟪y, x 6 - x 1⟫ := by
  simp only [capView, inner_add_right, real_inner_smul_right]; ring

theorem ev_pos_inner (y : ℝ³) (h : 0 < ⟪y, capView x (-1) 1 0⟫) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, capView x (-1) 1 ε⟫ := by
  have hc : Continuous (fun ε : ℝ => ⟪y, capView x (-1) 1 0⟫ + ε * ⟪y, x 6 - x 1⟫) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => ⟪y, capView x (-1) 1 0⟫ + ε * ⟪y, x 6 - x 1⟫) (𝓝 0)
      (𝓝 (⟪y, capView x (-1) 1 0⟫)) := by simpa using hc.tendsto 0
  filter_upwards [nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))] with ε hε
  rw [inner_cv]; exact hε

theorem ev_neg_inner (y : ℝ³) (h : ⟪y, capView x (-1) 1 0⟫ < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪y, capView x (-1) 1 ε⟫ < 0 := by
  have := ev_pos_inner (x := x) (-y) (by rw [inner_neg_left]; linarith)
  filter_upwards [this] with ε hε
  rw [inner_neg_left] at hε; linarith

theorem ev_pos_aff (A B : ℝ) (h : 0 < A) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < A + ε * B := by
  have hc : Continuous (fun ε : ℝ => A + ε * B) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => A + ε * B) (𝓝 0) (𝓝 A) := by simpa using hc.tendsto 0
  exact nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))

theorem fN_cap (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (ε : ℝ) :
    ⟪F.N t, capView x (-1) 1 ε⟫ = (F.f t (x 2) - F.f t (x 0)) + ε * (F.f t (x 6) - F.f t (x 1)) := by
  rw [T24.Belt.inner_cap]; ring

/-- facet `346`: `f8 x0 - f8 x2 > 0` from the 5-rim regime. -/
theorem f8_gap (F : S0xFac 9 s0x_S24 x)
    (hR53 : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) > (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3)) :
    F.f 8 (x 2) - F.f 8 (x 0) < 0 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hs : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  -- facet 046 at x3
  have f43 := F.neg 4 3 (by decide)
  have s4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have ev := T24.M4.fac_eval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
  have rel := T24.WallFoot126.f4_rel F
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set s := F.f 8 (x 1); set f0 := F.f 8 (x 0); set f2 := F.f 8 (x 2)
  have hm : 0 < -s := by linarith
  have E1 : p * (f0 - s) + q * (f2 - s) = (1 - r) * (-s) := by linear_combination -e3
  have E2 : a * (f0 - s) + b * (f2 - s) = (1 - c) * (-s) := by linear_combination -e4
  -- K := Δ - K0 > 0
  have hK : 0 < b * (1 - p - r) + q * (a + c - 1) := by
    have h1 : 0 < 1 - p - r + q * omega4 x := by
      have : F.f 4 (x 1) * (1 - p - r + q * omega4 x) < 0 := by
        have := ev; rw [rel] at *; nlinarith
      by_contra hcon; push Not at hcon; nlinarith
    have := mul_pos hb h1
    nlinarith
  have hΔ : 0 < a * q - b * p := by
    by_contra hcon; push Not at hcon
    have i0 : (a * q - b * p) * (f0 - s) = (-s) * (q * (1 - c) - b * (1 - r)) := by
      linear_combination q * E2 - b * E1
    have : (a * q - b * p) * ((-s) - (f0 - s)) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg hcon; linarith
    nlinarith [mul_pos hm hK]
  have iD : (a * q - b * p) * ((f0 - s) - (f2 - s)) =
      (-s) * ((p + q) * (1 - c) - (a + b) * (1 - r)) := by
    linear_combination q * E2 - b * E1 - (a * E1 - p * E2)
  have hW : 0 < (p + q) * (1 - c) - (a + b) * (1 - r) := by linarith
  by_contra hcon; push Not at hcon
  nlinarith [mul_pos hm hW, mul_nonneg hΔ.le (show 0 ≤ (f2 - s) - (f0 - s) from by linarith)]


theorem obl6 (F : S0xFac 9 s0x_S24 x) : oblX0 x 6 = 0 ∧ oblX6 x 6 = 1 := by
  have hdet := (T24.M4.type24OfFac F).det_ne
  refine ⟨?_, ?_⟩
  · unfold oblX0; rw [show vol3 (x 6 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 by simp only [vol3]; ring, zero_div]
  · simp only [oblX6, det24]; exact div_self hdet

theorem f2rel (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
  have T := T24.M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ev := T24.M4.fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev
  have hw : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  have : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - omega5 x * F.f 2 (x 1)) = 0 := by
    linear_combination -ev - F.f 2 (x 1) * hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc5.ne')

theorem c5_vals : E5AV.c5 0 = 1 ∧ E5AV.c5 1 = 2 ∧ E5AV.c5 2 = 5 ∧ E5AV.c5 3 = 3 ∧ E5AV.c5 4 = 6 ∧
    E5AV.c5 (0 + 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxHeartbeats 1000000 in
theorem e5t_fail (F : S0xFac 9 s0x_S24 x) (h : T24.Hole24 x F) (hr : oblX6 x 3 < 1) (hf : oblX6 x 5 < 1)
    (hR53 : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) > (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3))
    (h0212 : h12 x ≤ h02 x) (h9pa : 0 ≤ omega3 x * (G11 x + h01 x) - (G00 x + h01 x)) :
    G11 x + h01 x + h12 x - h02 x ≤ 0 ∨
      oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨row1, row2⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf0 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hX3 : 0 < oblX0 x 3 := hp
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hG22 : 0 < G22 x := by
    have := pd_Q F 0 0 1 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  obtain ⟨o60, o66⟩ := obl6 F
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have z6 : ∀ ε, ⟪x 6 - x 1, capView x (-1) 1 ε⟫ = ε * G22 x + (h02 x - h12 x) := fun ε => by
    rw [depthU hu6]; ring
  have sub6 : ∀ (v : Fin 7) (ε : ℝ), ⟪x v - x 6, capView x (-1) 1 ε⟫ =
      ⟪x v - x 1, capView x (-1) 1 ε⟫ - ⟪x 6 - x 1, capView x (-1) 1 ε⟫ := fun v ε => by
    rw [← inner_sub_left]; congr 1; abel
  have d2 : ∀ ε, ⟪x 2 - x 6, capView x (-1) 1 ε⟫ =
      (G11 x + h01 x + h12 x - h02 x) + ε * (-G22 x - h12 x) := fun ε => by
    rw [sub6, depthU hu2, z6]; ring
  have d5 : ∀ ε, ⟪x 5 - x 6, capView x (-1) 1 ε⟫ = 
      (oblX2 x 5 * (G11 x + h01 x) - oblX0 x 5 * (G00 x + h01 x) - (1 - oblX6 x 5) * (h02 x - h12 x)) +
        ε * (oblX6 x 5 * G22 x - oblX0 x 5 * h02 x - oblX2 x 5 * h12 x - G22 x) := fun ε => by
    rw [sub6, depthU hu5, z6]; ring
  have d3 : ⟪x 3 - x 6, capView x (-1) 1 0⟫ =
      (1 - oblX6 x 3) * (G11 x + h01 x + h12 x - h02 x) +
        oblX0 x 3 * (omega3 x * (G11 x + h01 x) - (G00 x + h01 x)) := by
    rw [sub6, depthU hu3, z6]
    linear_combination (-(G11 x + h01 x)) * hw
  have d3' : ∀ ε, ⟪x 3 - x 6, capView x (-1) 1 ε⟫ = ⟪x 3 - x 6, capView x (-1) 1 0⟫ +
      ε * ⟪x 3 - x 6, x 6 - x 1⟫ := inner_cv _
  -- facet values
  have fN := fN_cap F
  have hN0 : ∀ ε, 0 < ε → ⟪F.N 0, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  have hN1 : ∀ ε, ⟪F.N 1, capView x (-1) 1 ε⟫ < 0 := fun ε => by
    rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have hN2 : ∀ ε, 0 < ε → ⟪F.N 2, capView x (-1) 1 ε⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 2 2 (by decide), F.zero 2 0 (by decide), f2rel F]
    have := F.neg 2 1 (by decide)
    have := hC.2.2.1
    nlinarith [mul_pos this hε]
  have hN5 : ∀ ε, 0 < ⟪F.N 5, capView x (-1) 1 ε⟫ := fun ε => by
    rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have e3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)])
  have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)])
  have e6 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)])
  have e7 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 7, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)])
  have e8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪F.N 8, capView x (-1) 1 ε⟫ < 0 :=
    ev_neg_inner _ (by rw [fN]; linarith [f8_gap F hR53])
  have g2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 2 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d2]; linarith)
  have g5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 5 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d5]; linarith)
  have g3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 3 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d3]; nlinarith [mul_pos (sub_pos.2 hr) row1, mul_nonneg hp.le h9pa])
  have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 5) + ε * (-oblX0 x 5) :=
    ev_pos_aff _ _ (by linarith)
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - oblX6 x 3) + ε * (-oblX0 x 3) :=
    ev_pos_aff _ _ (by linarith)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 ∧
      ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 ∧ 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪F.N 7, capView x (-1) 1 ε⟫ ∧ ⟪F.N 8, capView x (-1) 1 ε⟫ < 0 ∧
      0 < ⟪x 2 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 5 - x 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 3 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < (1 - oblX6 x 5) + ε * (-oblX0 x 5) ∧
      0 < (1 - oblX6 x 3) + ε * (-oblX0 x 3) := by
    filter_upwards [self_mem_nhdsWithin, e3, e4, e6, e7, e8, g2, g5, g3, h5, h3] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  obtain ⟨ε, hε, n3, n4, n6, n7, n8, y2, y5, y3, k5, k3⟩ := hall.exists
  obtain ⟨c0, c1, c2, c3, c4, c01⟩ := c5_vals
  have hcell : CellAt F ({5, 6, 7} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 8} : Finset (Fin 9))
      (capView x (-1) 1 ε) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hN5 ε
      · exact n6
      · exact n7
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hN0 ε hε
      · exact hN1 ε
      · exact hN2 ε hε
      · exact n3
      · exact n4
      · exact n8
  have hcyc : S0xCycUD s0x_S24 E5AV.c5 ({5, 6, 7} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 8} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ t : Fin 9, t ∈ ({5, 6, 7} : Finset (Fin 9)) ∨ t ∈ ({0, 1, 2, 3, 4, 8} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 5, j ≠ 0 → j ≠ 0 + 1 → j ≠ 4 → j = 2 ∨ j = 3 := by decide
  have key2 : ∀ j : ZMod 5, (j - 0 - 1).val < ((4 : ZMod 5) - 0 - 1).val → j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have key3 : ∀ j : ZMod 5, ((4 : ZMod 5) - 0 - 1).val < (j - 0 - 1).val → j = 0 := by decide
  have hHh : ∀ v : Fin 7, |Split.det3 (x v - x 1) (x 2 - x 1) (capView x (-1) 1 ε)| =
      |det24 x| * |oblX0 x v * ε + oblX6 x v * 1| := fun v => by
    rw [Split.det3_eq_minimality, T24.SF.det3_height F 1 ε v, abs_mul]; rfl
  refine T24.SF.holeLeaf_not_oc_cell F h.1 (k := 5) (by norm_num) E5AV.c5 E5AV.c5_inj hcov hcyc hcell
    (a := 0) (cc := 4) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj4
    have hd : 0 < |det24 x| := abs_pos.2 T.det_ne
    rw [c0, c01, c4]
    rcases key1 j hj0 hj1 hj4 with rfl | rfl
    · rw [c2, hHh 5, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX5 hε]), abs_of_pos (by norm_num)]
      linarith
    · rw [c3, hHh 3, hHh 6, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd
      rw [abs_of_pos (by nlinarith [mul_pos hX3 hε]), abs_of_pos (by norm_num)]
      linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 6, capView x (-1) 1 ε⟫ =
        ⟪x v - x 6, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rcases key2 j hj with rfl | rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
    · rw [c3, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 6, capView x (-1) 1 ε⟫ =
        ⟪x v - x 6, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rw [key3 j hj, c0, hd, sub6, z6]
    have : ⟪x 1 - x 1, capView x (-1) 1 ε⟫ = 0 := by simp
    nlinarith

end Minimality.Cell1E5T
