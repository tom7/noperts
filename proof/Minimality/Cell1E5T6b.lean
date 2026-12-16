import Minimality.Cell1E5T6

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T Minimality.Cell1E5T6

namespace Minimality.Cell1E5T6b

variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 1000000 in
theorem e5t6_fail_c1 (F : S0xFac 9 s0x_S24 x) (h : T24.Hole24 x F) (hr : oblX6 x 3 < 1) (hf : oblX6 x 5 < 1)
    (hc : 1 ≤ oblX6 x 4)
    (hnR : (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) < (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3))
    (h0212 : h12 x ≤ h02 x) :
    oblX2 x 4 * (G11 x + h01 x) - oblX0 x 4 * (G00 x + h01 x) - (1 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 ∨
    (1 - oblX2 x 4) * (G11 x + h01 x) + oblX0 x 4 * (G00 x + h01 x) - oblX6 x 4 * (h02 x - h12 x) ≤ 0 ∨
    (oblX2 x 3 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 3 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 3 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 ∨
    (oblX2 x 5 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 5 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 5 - oblX6 x 4) * (h02 x - h12 x) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨row4, row2, row3, row5⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf0 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hZ4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hX4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hX3 : 0 < oblX0 x 3 := hp
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hG22 : 0 < G22 x := by
    have := pd_Q F 0 0 1 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  obtain ⟨o60, o66⟩ := obl6 F
  have hZ4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hX4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hX3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hZ5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have z6 : ∀ ε, ⟪x 6 - x 1, capView x (-1) 1 ε⟫ = ε * G22 x + (h02 x - h12 x) := fun ε => by
    rw [depthU hu6]; ring
  have subb : ∀ (u v : Fin 7) (ε : ℝ), ⟪x v - x u, capView x (-1) 1 ε⟫ =
      ⟪x v - x 1, capView x (-1) 1 ε⟫ - ⟪x u - x 1, capView x (-1) 1 ε⟫ := fun u v ε => by
    rw [← inner_sub_left]; congr 1; abel
  have d4 : ⟪x 4 - x 6, capView x (-1) 1 0⟫ =
      oblX2 x 4 * (G11 x + h01 x) - oblX0 x 4 * (G00 x + h01 x) - (1 - oblX6 x 4) * (h02 x - h12 x) := by
    rw [subb, depthU hu4, z6]; ring
  have d2 : ⟪x 2 - x 4, capView x (-1) 1 0⟫ =
      (1 - oblX2 x 4) * (G11 x + h01 x) + oblX0 x 4 * (G00 x + h01 x) - oblX6 x 4 * (h02 x - h12 x) := by
    rw [subb, depthU hu2, depthU hu4]; ring
  have d3 : ⟪x 3 - x 4, capView x (-1) 1 0⟫ =
      (oblX2 x 3 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 3 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 3 - oblX6 x 4) * (h02 x - h12 x) := by
    rw [subb, depthU hu3, depthU hu4]; ring
  have d5 : ⟪x 5 - x 4, capView x (-1) 1 0⟫ =
      (oblX2 x 5 - oblX2 x 4) * (G11 x + h01 x) - (oblX0 x 5 - oblX0 x 4) * (G00 x + h01 x)
      + (oblX6 x 5 - oblX6 x 4) * (h02 x - h12 x) := by
    rw [subb, depthU hu5, depthU hu4]; ring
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
  have e8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪F.N 8, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [fN]; linarith [f8_gap' F hnR])
  have g4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 4 - x 6, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d4]; linarith)
  have g2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 2 - x 4, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d2]; linarith)
  have g3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 3 - x 4, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d3]; linarith)
  have g5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪x 5 - x 4, capView x (-1) 1 ε⟫ :=
    ev_pos_inner _ (by rw [d5]; linarith)
  have k5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (oblX6 x 4 - oblX6 x 5) + ε * (oblX0 x 4 - oblX0 x 5) :=
    ev_pos_aff _ _ (by linarith)
  have k3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (oblX6 x 4 - oblX6 x 3) + ε * (oblX0 x 4 - oblX0 x 3) :=
    ev_pos_aff _ _ (by linarith)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ⟪F.N 3, capView x (-1) 1 ε⟫ < 0 ∧
      ⟪F.N 4, capView x (-1) 1 ε⟫ < 0 ∧ 0 < ⟪F.N 6, capView x (-1) 1 ε⟫ ∧
      0 < ⟪F.N 7, capView x (-1) 1 ε⟫ ∧ 0 < ⟪F.N 8, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 4 - x 6, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 2 - x 4, capView x (-1) 1 ε⟫ ∧
      0 < ⟪x 3 - x 4, capView x (-1) 1 ε⟫ ∧ 0 < ⟪x 5 - x 4, capView x (-1) 1 ε⟫ ∧
      0 < (oblX6 x 4 - oblX6 x 5) + ε * (oblX0 x 4 - oblX0 x 5) ∧
      0 < (oblX6 x 4 - oblX6 x 3) + ε * (oblX0 x 4 - oblX0 x 3) := by
    filter_upwards [self_mem_nhdsWithin, e3, e4, e6, e7, e8, g4, g2, g3, g5, k5, k3] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  obtain ⟨ε, hε, n3, n4, n6, n7, n8, y4, y2, y3, y5, k5, k3⟩ := hall.exists
  obtain ⟨c0, c1, c2, c3, c4, c5', c01⟩ := c6_vals
  have hcell : CellAt F ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9))
      (capView x (-1) 1 ε) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hN5 ε
      · exact n6
      · exact n7
      · exact n8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hN0 ε hε
      · exact hN1 ε
      · exact hN2 ε hε
      · exact n3
      · exact n4
  have hcyc : S0xCycUD s0x_S24 c6 ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ t : Fin 9, t ∈ ({5, 6, 7, 8} : Finset (Fin 9)) ∨ t ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 6, j ≠ 0 → j ≠ 0 + 1 → j ≠ 4 → j = 2 ∨ j = 3 ∨ j = 5 := by decide
  have key2 : ∀ j : ZMod 6, (j - 0 - 1).val < ((4 : ZMod 6) - 0 - 1).val → j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have key3 : ∀ j : ZMod 6, ((4 : ZMod 6) - 0 - 1).val < (j - 0 - 1).val → j = 0 ∨ j = 5 := by decide
  have hHh : ∀ v : Fin 7, |Split.det3 (x v - x 1) (x 2 - x 1) (capView x (-1) 1 ε)| =
      |det24 x| * |oblX0 x v * ε + oblX6 x v * 1| := fun v => by
    rw [Split.det3_eq_minimality, T24.SF.det3_height F 1 ε v, abs_mul]; rfl
  have hd0 : 0 < |det24 x| := abs_pos.2 T.det_ne
  refine T24.SF.holeLeaf_not_oc_cell F h.1 (k := 6) (by norm_num) c6 c6_inj hcov hcyc hcell
    (a := 0) (cc := 4) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj4
    rw [c0, c01, c4]
    rcases key1 j hj0 hj1 hj4 with rfl | rfl | rfl
    · rw [c2, hHh 5, hHh 4]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by nlinarith [mul_pos hX5 hε]), abs_of_pos (by nlinarith [mul_pos hX4 hε])]
      linarith
    · rw [c3, hHh 3, hHh 4]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by nlinarith [mul_pos hX3 hε]), abs_of_pos (by nlinarith [mul_pos hX4 hε])]
      linarith
    · rw [c5', hHh 6, hHh 4, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by norm_num), abs_of_pos (by linarith [mul_pos hX4 hε])]
      linarith [mul_pos hX4 hε]
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 4, capView x (-1) 1 ε⟫ =
        ⟪x v - x 4, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rcases key2 j hj with rfl | rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
    · rw [c3, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) 1 ε⟫ - ⟪x 4, capView x (-1) 1 ε⟫ =
        ⟪x v - x 4, capView x (-1) 1 ε⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    have h46 := subb 4 6 ε
    have h41 : ⟪x 1 - x 4, capView x (-1) 1 ε⟫ = - ⟪x 4 - x 1, capView x (-1) 1 ε⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rcases key3 j hj with rfl | rfl
    · rw [c0, hd, h41]
      have h6 := z6 ε
      have h4 := subb 6 4 ε
      have hG22 : 0 < G22 x := by
        have := pd_Q F 0 0 1 (by simp)
        simp only [Cell1Leaves.Q] at this
        linarith
      have hm := mul_pos hε hG22
      linarith
    · rw [c5', hd]
      have := subb 6 4 ε
      have e : ⟪x 6 - x 4, capView x (-1) 1 ε⟫ = -⟪x 4 - x 6, capView x (-1) 1 ε⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      linarith

end Minimality.Cell1E5T6b
