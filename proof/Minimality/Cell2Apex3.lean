import Minimality.Cell1E5T6
import Minimality.Cell1E9EP

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T Minimality.Cell1E5T6

namespace Minimality.Cell2Apex3

variable {x : Fin 7 → ℝ³}

/-- the 5-rim 0-1-2-3-4 -/
def r5 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem r5_inj : Function.Injective r5 := by decide
theorem r5_vals : r5 0 = 0 ∧ r5 1 = 1 ∧ r5 2 = 2 ∧ r5 3 = 3 ∧ r5 4 = 4 ∧ r5 (1 + 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- depth form of a vector with frame coordinates `(u0,u1,u2)` at `capView x 1 B C`. -/
noncomputable def depC (x : Fin 7 → ℝ³) (B C u0 u1 u2 : ℝ) : ℝ :=
  u0 * G00 x + u1 * B * G11 x + u2 * C * G22 x - (u0 * B + u1) * h01 x
    - (u0 * C + u2) * h02 x - (u1 * C + u2 * B) * h12 x

theorem inner_Dp {i j : Fin 7} {u0 u1 u2 : ℝ}
    (hu : x i - x j = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1)) (B C : ℝ) :
    ⟪x i - x j, capView x 1 B C⟫ = depC x B C u0 u1 u2 := by
  rw [depth_of_coords hu]; simp only [depC]; ring

theorem det_h {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) (B C : ℝ) :
    Split.det3 (x v - x 1) (x 2 - x 1) (capView x 1 B C) = det24 x * (X * C - Z) := by
  have h2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp
  have e := Minimality.T24.M4.det3_frame x X Y Z 0 1 0 1 B C
  rw [← hu, ← h2] at e
  unfold capView
  rw [Split.det3_eq_minimality, e]; ring

set_option maxHeartbeats 1000000 in
/-- Cell 2, apex 3: at `w = capView x 1 B C` the 5-rim `0-1-2-3-4` (base `1 -> 2`, apex `3`) is
an open cell with strict height apex; so one of the four depth rows fails. -/
theorem cell2apex3_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (B C : ℝ)
    (hB : 0 < B) (hC : C < 0)
    (f2 : 0 < ⟪F.N 2, capView x 1 B C⟫) (f3 : 0 < ⟪F.N 3, capView x 1 B C⟫)
    (f4 : ⟪F.N 4, capView x 1 B C⟫ < 0) (f6 : 0 < ⟪F.N 6, capView x 1 B C⟫)
    (f7 : ⟪F.N 7, capView x 1 B C⟫ < 0) (f8 : ⟪F.N 8, capView x 1 B C⟫ < 0)
    (h0 : |C| < |oblX0 x 3 * C - oblX6 x 3|)
    (h4 : |oblX0 x 4 * C - oblX6 x 4| < |oblX0 x 3 * C - oblX6 x 3|) :
    depC x B C (0 - oblX0 x 3) (1 - oblX2 x 3) (0 - oblX6 x 3) ≤ 0 ∨
    0 ≤ depC x B C (oblX0 x 4 - oblX0 x 3) (oblX2 x 4 - oblX2 x 3) (oblX6 x 4 - oblX6 x 3) ∨
    0 ≤ depC x B C (1 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) ∨
    0 ≤ depC x B C (0 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r2, r4, r0, r1⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hu0 : x 0 - x 1 = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp
  have hu1 : x 1 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  -- depth rows relative to x3
  have d2 : ⟪x 2 - x 3, capView x 1 B C⟫ = depC x B C (0 - oblX0 x 3) (1 - oblX2 x 3) (0 - oblX6 x 3) :=
    inner_Dp (by
      have : x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) := by abel
      rw [this, hu2, hu3]; module) B C
  have d4 : ⟪x 4 - x 3, capView x 1 B C⟫ =
      depC x B C (oblX0 x 4 - oblX0 x 3) (oblX2 x 4 - oblX2 x 3) (oblX6 x 4 - oblX6 x 3) :=
    inner_Dp (by
      have : x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) := by abel
      rw [this, hu4, hu3]; module) B C
  have d0 : ⟪x 0 - x 3, capView x 1 B C⟫ = depC x B C (1 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) :=
    inner_Dp (by
      have : x 0 - x 3 = (x 0 - x 1) - (x 3 - x 1) := by abel
      rw [this, hu0, hu3]; module) B C
  have d1 : ⟪x 1 - x 3, capView x 1 B C⟫ = depC x B C (0 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) :=
    inner_Dp (by
      have : x 1 - x 3 = (x 1 - x 1) - (x 3 - x 1) := by abel
      rw [this, hu1, hu3]; module) B C
  -- facets
  have fN := fun t : Fin 9 => T24.Belt.inner_cap F t 1 B C
  have hN0 : ⟪F.N 0, capView x 1 B C⟫ > 0 := by
    rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  have hN1 : ⟪F.N 1, capView x 1 B C⟫ < 0 := by
    rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [F.neg 1 2 (by decide)]
  have hN5 : ⟪F.N 5, capView x 1 B C⟫ < 0 := by
    rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have hcell : CellAt F ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9))
      (capView x 1 B C) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hN0
      · exact f2
      · exact f3
      · exact f6
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hN1
      · exact f4
      · exact hN5
      · exact f7
      · exact f8
  have hcyc : S0xCycUD s0x_S24 r5 ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ s : Fin 9, s ∈ ({0, 2, 3, 6} : Finset (Fin 9)) ∨ s ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
    decide
  obtain ⟨c0, c1, c2, c3, c4, c12⟩ := r5_vals
  have key1 : ∀ j : ZMod 5, j ≠ 1 → j ≠ 1 + 1 → j ≠ 3 → j = 0 ∨ j = 4 := by decide
  have key2 : ∀ j : ZMod 5, (j - 1 - 1).val < ((3 : ZMod 5) - 1 - 1).val → j = 2 := by decide
  have key3 : ∀ j : ZMod 5, ((3 : ZMod 5) - 1 - 1).val < (j - 1 - 1).val → j = 4 ∨ j = 0 ∨ j = 1 := by decide
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 5) (by norm_num) r5 r5_inj hcov hcyc hcell
    (a := 1) (cc := 3) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj1 hj2 hj3
    rw [c1, c12, c3, det_h hu3 B C, abs_mul]
    have hd : 0 < |det24 x| := abs_pos.2 T.det_ne
    rcases key1 j hj1 hj2 hj3 with rfl | rfl
    · rw [c0, det_h hu0 B C, abs_mul]
      refine mul_lt_mul_of_pos_left ?_ hd
      simpa using h0
    · rw [c4, det_h hu4 B C, abs_mul]
      exact mul_lt_mul_of_pos_left h4 hd
  · intro j hj
    rw [c3]
    rw [key2 j hj, c2]
    rw [← inner_sub_left, d2]; linarith
  · intro j hj
    rw [c3, ← inner_sub_left]
    rcases key3 j hj with rfl | rfl | rfl
    · rw [c4, d4]; linarith
    · rw [c0, d0]; linarith
    · rw [c1, d1]; linarith

end Minimality.Cell2Apex3
