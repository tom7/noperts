import Minimality.Cell1E5T6

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T Minimality.Cell1E5T6

namespace Minimality.Cell1E5T6c

variable {x : Fin 7 → ℝ³}

/-- Depth failure rows at `u(t) = (-1, L, t)`, in the coefficients of `(g00,g11,g22,h01,h02,h12)`. -/
noncomputable def E46 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  oblX0 x 4 * G00 x - oblX2 x 4 * L * G11 x + (1 - oblX6 x 4) * t * G22 x
    + (oblX0 x 4 * L - oblX2 x 4) * h01 x + ((1 - oblX6 x 4) + oblX0 x 4 * t) * h02 x
    + (oblX2 x 4 * t - (1 - oblX6 x 4) * L) * h12 x

noncomputable def E24 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  -oblX0 x 4 * G00 x - (1 - oblX2 x 4) * L * G11 x + oblX6 x 4 * t * G22 x
    + (-(1 - oblX2 x 4) - oblX0 x 4 * L) * h01 x + (oblX6 x 4 - oblX0 x 4 * t) * h02 x
    + ((1 - oblX2 x 4) * t - oblX6 x 4 * L) * h12 x

noncomputable def E54 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  (oblX0 x 5 - oblX0 x 4) * G00 x - (oblX2 x 5 - oblX2 x 4) * L * G11 x
    + (oblX6 x 4 - oblX6 x 5) * t * G22 x
    + ((oblX0 x 5 - oblX0 x 4) * L - (oblX2 x 5 - oblX2 x 4)) * h01 x
    + ((oblX6 x 4 - oblX6 x 5) + (oblX0 x 5 - oblX0 x 4) * t) * h02 x
    + ((oblX2 x 5 - oblX2 x 4) * t - (oblX6 x 4 - oblX6 x 5) * L) * h12 x

noncomputable def E34 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  (oblX0 x 3 - oblX0 x 4) * G00 x - (oblX2 x 3 - oblX2 x 4) * L * G11 x
    + (oblX6 x 4 - oblX6 x 3) * t * G22 x
    + ((oblX0 x 3 - oblX0 x 4) * L - (oblX2 x 3 - oblX2 x 4)) * h01 x
    + ((oblX6 x 4 - oblX6 x 3) + (oblX0 x 3 - oblX0 x 4) * t) * h02 x
    + ((oblX2 x 3 - oblX2 x 4) * t - (oblX6 x 4 - oblX6 x 3) * L) * h12 x

noncomputable def E41 (x : Fin 7 → ℝ³) (L t : ℝ) : ℝ :=
  oblX0 x 4 * G00 x - oblX2 x 4 * L * G11 x - oblX6 x 4 * t * G22 x
    + (oblX0 x 4 * L - oblX2 x 4) * h01 x + (oblX0 x 4 * t - oblX6 x 4) * h02 x
    + (oblX2 x 4 * t + oblX6 x 4 * L) * h12 x

theorem inner_cv3 (y : ℝ³) (L t ε : ℝ) :
    ⟪y, capView x (-1) L (t + ε)⟫ = ⟪y, capView x (-1) L t⟫ + ε * ⟪y, x 6 - x 1⟫ := by
  simp only [capView, inner_add_right, real_inner_smul_right]; ring

theorem ev_pos3 (y : ℝ³) (L t : ℝ) (h : 0 < ⟪y, capView x (-1) L t⟫) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, capView x (-1) L (t + ε)⟫ := by
  have hc : Continuous (fun ε : ℝ => ⟪y, capView x (-1) L t⟫ + ε * ⟪y, x 6 - x 1⟫) := by fun_prop
  have ht : Tendsto (fun ε : ℝ => ⟪y, capView x (-1) L t⟫ + ε * ⟪y, x 6 - x 1⟫) (𝓝 0)
      (𝓝 (⟪y, capView x (-1) L t⟫)) := by simpa using hc.tendsto 0
  filter_upwards [nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))] with ε hε
  rw [inner_cv3]; exact hε

theorem ev_neg3 (y : ℝ³) (L t : ℝ) (h : ⟪y, capView x (-1) L t⟫ < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪y, capView x (-1) L (t + ε)⟫ < 0 := by
  have := ev_pos3 (x := x) (-y) L t (by rw [inner_neg_left]; linarith)
  filter_upwards [this] with ε hε
  rw [inner_neg_left] at hε; linarith

/-- Heights above the base edge `[1,2]` at `capView x (-1) L γ` do not depend on `L`. -/
theorem det3_heightL (F : S0xFac 9 s0x_S24 x) (L γ : ℝ) (v : Fin 7) :
    det3 (x v - x 1) (x 2 - x 1) (capView x (-1) L γ) =
      det24 x * (oblX0 x v * γ + oblX6 x v * 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  have h2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp
  have e := Minimality.T24.M4.det3_frame x (oblX0 x v) (oblX2 x v) (oblX6 x v) 0 1 0 (-1) L γ
  rw [← h1, ← h2] at e
  unfold capView
  rw [e]; ring

/-- Depth rows: each is an identity (pure algebra in the frame coordinates). -/
theorem rows_eq (F : S0xFac 9 s0x_S24 x) (L t : ℝ) :
    ⟪x 4 - x 6, capView x (-1) L t⟫ = -E46 x L t ∧
    ⟪x 2 - x 4, capView x (-1) L t⟫ = -E24 x L t ∧
    ⟪x 5 - x 4, capView x (-1) L t⟫ = -E54 x L t ∧
    ⟪x 3 - x 4, capView x (-1) L t⟫ = -E34 x L t ∧
    ⟪x 4 - x 1, capView x (-1) L t⟫ = -E41 x L t := by
  have T := T24.M4.type24OfFac F
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have subb : ∀ (u v : Fin 7), ⟪x v - x u, capView x (-1) L t⟫ =
      ⟪x v - x 1, capView x (-1) L t⟫ - ⟪x u - x 1, capView x (-1) L t⟫ := fun u v => by
    rw [← inner_sub_left]; congr 1; abel
  have d2 := depth_of_coords hu2 (-1) L t
  have d3 := depth_of_coords hu3 (-1) L t
  have d4 := depth_of_coords hu4 (-1) L t
  have d5 := depth_of_coords hu5 (-1) L t
  have d6 := depth_of_coords hu6 (-1) L t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [subb 6 4, d4, d6]; simp only [E46]; ring
  · rw [subb 4 2, d2, d4]; simp only [E24]; ring
  · rw [subb 4 5, d5, d4]; simp only [E54]; ring
  · rw [subb 4 3, d3, d4]; simp only [E34]; ring
  · rw [d4]; simp only [E41]; ring

set_option maxHeartbeats 1000000 in
theorem e5t6c_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (t L : ℝ) (ht : 0 < t)
    (hL : L = 1 + omega5 x * t)
    (hc : 1 < oblX6 x 4 + oblX0 x 4 * t)
    (h34 : 0 < (oblX6 x 4 - oblX6 x 3) + (oblX0 x 4 - oblX0 x 3) * t)
    (h54 : 0 < (oblX6 x 4 - oblX6 x 5) + (oblX0 x 4 - oblX0 x 5) * t)
    (f3 : ⟪F.N 3, capView x (-1) L t⟫ < 0) (f4 : ⟪F.N 4, capView x (-1) L t⟫ < 0)
    (f6 : 0 < ⟪F.N 6, capView x (-1) L t⟫) (f8 : 0 < ⟪F.N 8, capView x (-1) L t⟫) :
    0 ≤ E46 x L t ∨ 0 ≤ E24 x L t ∨ 0 ≤ E54 x L t ∨ 0 ≤ E34 x L t ∨ 0 ≤ E41 x L t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r46, r24, r54, r34, r41⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  have hω5 : 0 < omega5 x := hC.2.2.1
  have hLpos : 0 < L := by rw [hL]; nlinarith [mul_pos hω5 ht]
  have hX4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hX3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hX5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hZ5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hZ3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hZ4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  obtain ⟨o60, o66⟩ := obl6 F
  obtain ⟨q46, q24, q54, q34, q41⟩ := rows_eq F L t
  have fN := fun (s : Fin 9) (ε : ℝ) => T24.Belt.inner_cap F s (-1) L (t + ε)
  have hN0 : ∀ ε, 0 < ε → ⟪F.N 0, capView x (-1) L (t + ε)⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    nlinarith [F.neg 0 6 (by decide), mul_pos ht hε]
  have hN1 : ∀ ε, 0 < ε → ⟪F.N 1, capView x (-1) L (t + ε)⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [F.neg 1 2 (by decide), mul_neg_of_pos_of_neg hLpos (F.neg 1 2 (by decide))]
  have hN2 : ∀ ε, 0 < ε → ⟪F.N 2, capView x (-1) L (t + ε)⟫ < 0 := fun ε hε => by
    rw [fN, F.zero 2 2 (by decide), F.zero 2 0 (by decide), f2rel F]
    have h21 := F.neg 2 1 (by decide)
    have := mul_neg_of_pos_of_neg (mul_pos hω5 hε) h21
    rw [hL]; nlinarith
  have hN5 : ∀ ε, 0 < ⟪F.N 5, capView x (-1) L (t + ε)⟫ := fun ε => by
    rw [fN, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have hN7 : ∀ ε, 0 < ε → 0 < ⟪F.N 7, capView x (-1) L (t + ε)⟫ := fun ε hε => by
    rw [fN, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    have h71 := F.neg 7 1 (by decide)
    have h70 := F.neg 7 0 (by decide)
    have := mul_neg_of_pos_of_neg (add_pos (mul_pos hω5 ht) (add_pos ht hε)) h71
    rw [hL]; nlinarith
  have e3 := ev_neg3 (x := x) (F.N 3) L t f3
  have e4 := ev_neg3 (x := x) (F.N 4) L t f4
  have e6 := ev_pos3 (x := x) (F.N 6) L t f6
  have e8 := ev_pos3 (x := x) (F.N 8) L t f8
  have g4 := ev_pos3 (x := x) (x 4 - x 6) L t (by rw [q46]; linarith)
  have g2 := ev_pos3 (x := x) (x 2 - x 4) L t (by rw [q24]; linarith)
  have g3 := ev_pos3 (x := x) (x 3 - x 4) L t (by rw [q34]; linarith)
  have g5 := ev_pos3 (x := x) (x 5 - x 4) L t (by rw [q54]; linarith)
  have g1 := ev_pos3 (x := x) (x 4 - x 1) L t (by rw [q41]; linarith)
  have k5 := ev_pos_aff ((oblX6 x 4 - oblX6 x 5) + (oblX0 x 4 - oblX0 x 5) * t) (oblX0 x 4 - oblX0 x 5) h54
  have k3 := ev_pos_aff ((oblX6 x 4 - oblX6 x 3) + (oblX0 x 4 - oblX0 x 3) * t) (oblX0 x 4 - oblX0 x 3) h34
  have k6 := ev_pos_aff (oblX6 x 4 + oblX0 x 4 * t - 1) (oblX0 x 4) (by linarith)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ⟪F.N 3, capView x (-1) L (t + ε)⟫ < 0 ∧
      ⟪F.N 4, capView x (-1) L (t + ε)⟫ < 0 ∧ 0 < ⟪F.N 6, capView x (-1) L (t + ε)⟫ ∧
      0 < ⟪F.N 8, capView x (-1) L (t + ε)⟫ ∧
      0 < ⟪x 4 - x 6, capView x (-1) L (t + ε)⟫ ∧ 0 < ⟪x 2 - x 4, capView x (-1) L (t + ε)⟫ ∧
      0 < ⟪x 3 - x 4, capView x (-1) L (t + ε)⟫ ∧ 0 < ⟪x 5 - x 4, capView x (-1) L (t + ε)⟫ ∧
      0 < ⟪x 4 - x 1, capView x (-1) L (t + ε)⟫ ∧
      0 < ((oblX6 x 4 - oblX6 x 5) + (oblX0 x 4 - oblX0 x 5) * t) + ε * (oblX0 x 4 - oblX0 x 5) ∧
      0 < ((oblX6 x 4 - oblX6 x 3) + (oblX0 x 4 - oblX0 x 3) * t) + ε * (oblX0 x 4 - oblX0 x 3) ∧
      0 < (oblX6 x 4 + oblX0 x 4 * t - 1) + ε * oblX0 x 4 := by
    filter_upwards [self_mem_nhdsWithin, e3, e4, e6, e8, g4, g2, g3, g5, g1, k5, k3, k6] with
      ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  obtain ⟨ε, hε, n3, n4, n6, n8, y4, y2, y3, y5, y1, k5, k3, k6⟩ := hall.exists
  have hγ : 0 < t + ε := by linarith
  obtain ⟨c0, c1, c2, c3, c4, c5', c01⟩ := c6_vals
  have hcell : CellAt F ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9))
      (capView x (-1) L (t + ε)) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hN5 ε
      · exact n6
      · exact hN7 ε hε
      · exact n8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hN0 ε hε
      · exact hN1 ε hε
      · exact hN2 ε hε
      · exact n3
      · exact n4
  have hcyc : S0xCycUD s0x_S24 c6 ({5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ s : Fin 9, s ∈ ({5, 6, 7, 8} : Finset (Fin 9)) ∨ s ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 6, j ≠ 0 → j ≠ 0 + 1 → j ≠ 4 → j = 2 ∨ j = 3 ∨ j = 5 := by decide
  have key2 : ∀ j : ZMod 6, (j - 0 - 1).val < ((4 : ZMod 6) - 0 - 1).val → j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have key3 : ∀ j : ZMod 6, ((4 : ZMod 6) - 0 - 1).val < (j - 0 - 1).val → j = 0 ∨ j = 5 := by decide
  have hHh : ∀ v : Fin 7, |Split.det3 (x v - x 1) (x 2 - x 1) (capView x (-1) L (t + ε))| =
      |det24 x| * |oblX0 x v * (t + ε) + oblX6 x v * 1| := fun v => by
    rw [Split.det3_eq_minimality, det3_heightL F L (t + ε) v, abs_mul]
  have hd0 : 0 < |det24 x| := abs_pos.2 T.det_ne
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 6) (by norm_num) c6 c6_inj hcov hcyc hcell
    (a := 0) (cc := 4) (by decide) (by decide) ?_ ⟨-1, Or.inr rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj4
    rw [c0, c01, c4]
    rcases key1 j hj0 hj1 hj4 with rfl | rfl | rfl
    · rw [c2, hHh 5, hHh 4]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by nlinarith [mul_pos hX5 hγ]), abs_of_pos (by nlinarith [mul_pos hX4 hγ])]
      nlinarith
    · rw [c3, hHh 3, hHh 4]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by nlinarith [mul_pos hX3 hγ]), abs_of_pos (by nlinarith [mul_pos hX4 hγ])]
      nlinarith
    · rw [c5', hHh 6, hHh 4, o60, o66]
      refine mul_lt_mul_of_pos_left ?_ hd0
      rw [abs_of_pos (by norm_num), abs_of_pos (by nlinarith [mul_pos hX4 hγ])]
      nlinarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) L (t + ε)⟫ - ⟪x 4, capView x (-1) L (t + ε)⟫ =
        ⟪x v - x 4, capView x (-1) L (t + ε)⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    rcases key2 j hj with rfl | rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
    · rw [c3, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, capView x (-1) L (t + ε)⟫ - ⟪x 4, capView x (-1) L (t + ε)⟫ =
        ⟪x v - x 4, capView x (-1) L (t + ε)⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c4]
    have h41 : ⟪x 1 - x 4, capView x (-1) L (t + ε)⟫ = - ⟪x 4 - x 1, capView x (-1) L (t + ε)⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    have e6 : ⟪x 6 - x 4, capView x (-1) L (t + ε)⟫ = -⟪x 4 - x 6, capView x (-1) L (t + ε)⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rcases key3 j hj with rfl | rfl
    · rw [c0, hd, h41]; linarith
    · rw [c5', hd, e6]; linarith

end Minimality.Cell1E5T6c
