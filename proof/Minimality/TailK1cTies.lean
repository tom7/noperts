module

public import Minimality.SeamT1Pos
public import Minimality.TailK1cClose
public import Minimality.Type24TieSigma
public import Minimality.TailK1cClose2

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK1cTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N
  Minimality.TailK1cClose Minimality.TailK1cClose2 Minimality.SeamT1Pos

/-! ### Part 1: generic first-order transfer at `u = x3 - x6`, `d = x1 - x6` -/

theorem det3_view16 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
    det3 (x i - x j) (x k - x l) (x 1 - x 6) =
      Delta x * cr36 (Yf x 1 - Yf x 6) (Yf x i - Yf x j) (Yf x k - Yf x l) := by
  have := Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) i j k l 1 6
  rw [this]
  congr 1

theorem pp36_fo {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : ZMod 5)
    (hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
      (Yf x (cI60 b) - Yf x (cI60 a)))
    (hdj : ∀ j : ZMod 5, j ≠ b →
      cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) < 0 ∨
      (cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) = 0 ∧
      cr36 (Yf x 1 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) *
      cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 b) - Yf x (cI60 a)) < 0)) :
    ParPairFO (fun i => x (cI60 i)) (x 3 - x 6) (x 1 - x 6) a b := by
  intro j hj
  have hD := Delta_ne60 hE
  have hsq : 0 < Delta x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  have e1 := det3_view36 hE (cI60 (a + 1)) (cI60 a) (cI60 j) (cI60 b)
  have e2 := det3_view36 hE (cI60 (a + 1)) (cI60 a) (cI60 b) (cI60 a)
  have e3 := det3_view16 hE (cI60 (a + 1)) (cI60 a) (cI60 j) (cI60 b)
  show det3 (x (cI60 (a + 1)) - x (cI60 a)) (x (cI60 j) - x (cI60 b)) (x 3 - x 6) *
      det3 (x (cI60 (a + 1)) - x (cI60 a)) (x (cI60 b) - x (cI60 a)) (x 3 - x 6) < 0 ∨
    (det3 (x (cI60 (a + 1)) - x (cI60 a)) (x (cI60 j) - x (cI60 b)) (x 3 - x 6) = 0 ∧
      det3 (x (cI60 (a + 1)) - x (cI60 a)) (x (cI60 j) - x (cI60 b)) (x 1 - x 6) *
      det3 (x (cI60 (a + 1)) - x (cI60 a)) (x (cI60 b) - x (cI60 a)) (x 3 - x 6) < 0)
  rw [e1, e2, e3]
  rcases hdj j hj with h | ⟨h0, h2⟩
  · left
    have h1 := mul_neg_of_neg_of_pos h hd0
    have e : Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 j) - Yf x (cI60 b)) *
        (Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 b) - Yf x (cI60 a))) =
        Delta x ^ 2 * (cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 j) - Yf x (cI60 b)) *
          cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 b) - Yf x (cI60 a))) := by ring
    rw [e]; exact mul_neg_of_pos_of_neg hsq h1
  · right
    refine ⟨by rw [h0]; ring, ?_⟩
    have e : Delta x * cr36 (Yf x 1 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 j) - Yf x (cI60 b)) *
        (Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 b) - Yf x (cI60 a))) =
        Delta x ^ 2 * (cr36 (Yf x 1 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 j) - Yf x (cI60 b)) *
          cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
          (Yf x (cI60 b) - Yf x (cI60 a))) := by ring
    rw [e]; exact mul_neg_of_pos_of_neg hsq h2

theorem fo_split {A B C : ℝ} (hA : A ≤ 0) (hB : A = 0 → B * C < 0) :
    A < 0 ∨ (A = 0 ∧ B * C < 0) := by
  rcases hA.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hB h⟩

/-! ### Part 2: strict instances with weakened cell hypotheses -/

theorem pps_I20 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x) :
    ParPairAt (fun i => x (cI60 i)) (x 3 - x 6) 2 0 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  refine pp36_gen hE 2 0 ?_ ?_
  · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 0 - Yf x 2)
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · intro j hj
    rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 1 - Yf x 0) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 2 - Yf x 0) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 3 - Yf x 0) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 3 - Yf x 2) (Yf x 4 - Yf x 0) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith

theorem pps_I04 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hy1 : 0 < Y1c x) :
    ParPairAt (fun i => x (cI60 i)) (x 3 - x 6) 0 4 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g1 := hy1
  simp only [cr36, Pi.sub_apply, Y1c] at g1
  refine pp36_gen hE 0 4 ?_ ?_
  · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 0)
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · intro j hj
    rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 0 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 1 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 2 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 3 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · exact absurd rfl hj

theorem pps_I42 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hy2 : Y2c x < 0) :
    ParPairAt (fun i => x (cI60 i)) (x 3 - x 6) 4 2 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g2 := hy2
  simp only [cr36, Pi.sub_apply, Y2c] at g2
  refine pp36_gen hE 4 2 ?_ ?_
  · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 4)
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · intro j hj
    rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 2) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 2) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · exact absurd rfl hj
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 3 - Yf x 2) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 2) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith

theorem pps_I14 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hy2 : Y2c x < 0) :
    ParPairAt (fun i => x (cI60 i)) (x 3 - x 6) 1 4 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g2 := hy2
  simp only [cr36, Pi.sub_apply, Y2c] at g2
  refine pp36_gen hE 1 4 ?_ ?_
  · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 1)
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · intro j hj
    rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 0 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 1 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 2 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 3 - Yf x 4) < 0
      simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
      linarith
    · exact absurd rfl hj

/-! ### Part 3: first-order instances -/

section fo
variable {x : Fin 7 → ℝ³} {s t : ℝ}

/-- `I(0,3)`: vanishing `j = 4` at `Y1 = 0`; first-order term `b - q < 0`. -/
theorem fo_I03 (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hbq : Yf x 4 1 < Yf x 3 1) (hy1 : Y1c x ≤ 0) :
    ParPairFO (fun i => x (cI60 i)) (x 3 - x 6) (x 1 - x 6) 0 3 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g1 := hy1
  simp only [cr36, Pi.sub_apply, Y1c] at g1
  have hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 3 - Yf x 0) := by
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  refine pp36_fo hE 0 3 hd0 ?_
  intro j hj
  rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 0 - Yf x 3) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 1 - Yf x 3) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 2 - Yf x 3) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · exact absurd rfl hj
  · show cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 3) < 0 ∨ (cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 3) = 0 ∧ cr36 (Yf x 1 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 3) *
      cr36 (Yf x 3 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 3 - Yf x 0) < 0)
    refine fo_split (by simp only [cr36, Pi.sub_apply]; linarith) (fun _ => ?_)
    have e : cr36 (Yf x 1 - Yf x 6) (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 3) =
        Yf x 4 1 - Yf x 3 1 := by
      simp [cr36, H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e]
    exact mul_neg_of_neg_of_pos (by linarith) hd0

/-- `I(3,1)`: vanishing `j = 0` at `Y1 = 0`; first-order term `b - q < 0`. -/
theorem fo_I31 (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hbq : Yf x 4 1 < Yf x 3 1) (hy1 : Y1c x ≤ 0) :
    ParPairFO (fun i => x (cI60 i)) (x 3 - x 6) (x 1 - x 6) 3 1 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g1 := hy1
  simp only [cr36, Pi.sub_apply, Y1c] at g1
  have hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 3) := by
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  refine pp36_fo hE 3 1 hd0 ?_
  intro j hj
  rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
  · show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 1) < 0 ∨ (cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 1) = 0 ∧ cr36 (Yf x 1 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 1) *
      cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 3) < 0)
    refine fo_split (by simp only [cr36, Pi.sub_apply]; linarith) (fun _ => ?_)
    have e : cr36 (Yf x 1 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 1) =
        Yf x 4 1 - Yf x 3 1 := by
      simp [cr36, H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e]
    exact mul_neg_of_neg_of_pos (by linarith) hd0
  · exact absurd rfl hj
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 1) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 3 - Yf x 1) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 1) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith

theorem one_sub_a_pos (H : Facts (Yf x) s t) (hr1 : Yf x 3 2 < 1) (hy2 : Y2c x = 0) :
    0 < 1 - Yf x 4 0 := by
  have h := hy2
  rw [Y2c_eq H] at h
  have h1 : 0 < Yf x 4 2 * Yf x 3 0 := mul_pos H.p42 H.p30
  have h2 : 0 < (1 - Yf x 4 0) * (1 - Yf x 3 2) := by linarith
  exact pos_of_mul_pos_left h2 (sub_pos.2 hr1).le

/-- `I(1,0)`: vanishing `j = 4` at `Y2 = 0`; first-order term `-(1 - a) < 0`. -/
theorem fo_I10 (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hr1 : Yf x 3 2 < 1) (hy2 : 0 ≤ Y2c x) :
    ParPairFO (fun i => x (cI60 i)) (x 3 - x 6) (x 1 - x 6) 1 0 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g2 := hy2
  simp only [cr36, Pi.sub_apply, Y2c] at g2
  have hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 0 - Yf x 1) := by
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  refine pp36_fo hE 1 0 hd0 ?_
  intro j hj
  rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 1 - Yf x 0) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 2 - Yf x 0) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 3 - Yf x 0) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 0) < 0 ∨ (cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 0) = 0 ∧ cr36 (Yf x 1 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 0) *
      cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 0 - Yf x 1) < 0)
    refine fo_split (by simp only [cr36, Pi.sub_apply]; linarith) (fun h0 => ?_)
    have hy : Y2c x = 0 := by
      refine le_antisymm ?_ hy2
      simp only [cr36, Pi.sub_apply, Y2c] at h0 ⊢; linarith
    have ha := one_sub_a_pos H hr1 hy
    have e : cr36 (Yf x 1 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 0) =
        -(1 - Yf x 4 0) := by
      simp [cr36, H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e]
    exact mul_neg_of_neg_of_pos (by linarith) hd0

/-- `I(4,1)`: vanishing `j = 2` at `Y2 = 0`; first-order term `-(1 - a) < 0`. -/
theorem fo_I41 (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x)
    (hr1 : Yf x 3 2 < 1) (hy2 : 0 ≤ Y2c x) :
    ParPairFO (fun i => x (cI60 i)) (x 3 - x 6) (x 1 - x 6) 4 1 := by
  obtain ⟨q01, q12, q23, q34, q40, q02, q13, q24⟩ := P
  have g2 := hy2
  simp only [cr36, Pi.sub_apply, Y2c] at g2
  have hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) := by
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  refine pp36_fo hE 4 1 hd0 ?_
  intro j hj
  rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 1) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · exact absurd rfl hj
  · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 1) < 0 ∨ (cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 1) = 0 ∧ cr36 (Yf x 1 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 1) *
      cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 4) < 0)
    refine fo_split (by simp only [cr36, Pi.sub_apply]; linarith) (fun h0 => ?_)
    have hy : Y2c x = 0 := by
      refine le_antisymm ?_ hy2
      simp only [cr36, Pi.sub_apply, Y2c] at h0 ⊢; linarith
    have ha := one_sub_a_pos H hr1 hy
    have e : cr36 (Yf x 1 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 1) =
        -(1 - Yf x 4 0) := by
      simp [cr36, H.hY0, H.hY1, H.hY2, H.hY6]
    rw [e]
    exact mul_neg_of_neg_of_pos (by linarith) hd0
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 3 - Yf x 1) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith
  · left
    show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 1) < 0
    simp only [cr36, Pi.sub_apply] at q01 q12 q23 q34 q40 q02 q13 q24 ⊢
    linarith

end fo

/-! ### Part 4: the tie-tolerant `close36` and the four cells -/

theorem close36' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (T : Set (EdgeInst 9 7 s0x_S24)) (hT : T.Finite)
    (hTm : ∀ I ∈ T, ∃ a b, I = mkJ a b)
    (hpp : ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) (x 3 - x 6) (x 1 - x 6) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x 3 - x 6⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (Finset.univ.image x) := by
  refine isRupert_edgeOn_closedTie' F hx (u := x 3 - x 6)
    ∅ {7, 8} ?_ ?_ (x 1 - x 6) ?_ T hT ?_ ?_ ?_ hpp hcov
  · intro t ht; simp at ht
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (rw [F.inner_sub, F.zero _ 3 (by decide), F.zero _ 6 (by decide)]; ring)
  · refine ⟨by simp, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)
  · intro I hI
    obtain ⟨a, b, rfl⟩ := hTm I hI
    exact cyc36
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have hU : ∀ t ∈ ({0, 2, 3, 6} : Finset (Fin 9)),
        t ∈ (∅ : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 3 - x 6⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr hc0
      · exact Or.inr hc2
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    exact hU t ht
  · intro I hI t ht
    obtain ⟨a, b, rfl⟩ := hTm I hI
    have hD' : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
        t ∈ ({7, 8} : Finset (Fin 9)) ∨ ⟪F.N t, x 3 - x 6⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
    exact hD' t ht

section cells
variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem cell_pm' (hx : Function.Injective x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x) (hy1 : 0 < Y1c x) (hy2 : Y2c x < 0)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫)
    (f43 : 0 < ⟪x 3 - x 4, x 3 - x 6⟫) : IsRupert (Finset.univ.image x) := by
  refine close36' F hx hc0 hc2 ({mkJ 2 0, mkJ 0 4, mkJ 4 2, mkJ 1 4} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_of_core (x := x) (x 3 - x 6) _ core_pm f04 f12 f43)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact parPairFO_of_parPairAt (pps_I20 hE P) _
    · exact parPairFO_of_parPairAt (pps_I04 hE P hy1) _
    · exact parPairFO_of_parPairAt (pps_I42 hE P hy2) _
    · exact parPairFO_of_parPairAt (pps_I14 hE P hy2) _

theorem cell_pp' (H : Facts (Yf x) s t) (hx : Function.Injective x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x) (hr1 : Yf x 3 2 < 1)
    (hy1 : 0 < Y1c x) (hy2 : 0 ≤ Y2c x)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫)
    (f43 : 0 < ⟪x 3 - x 4, x 3 - x 6⟫) : IsRupert (Finset.univ.image x) := by
  refine close36' F hx hc0 hc2 ({mkJ 2 0, mkJ 1 0, mkJ 4 1, mkJ 0 4} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_of_core (x := x) (x 3 - x 6) _ core_pp f04 f12 f43)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact parPairFO_of_parPairAt (pps_I20 hE P) _
    · exact fo_I10 H hE P hr1 hy2
    · exact fo_I41 H hE P hr1 hy2
    · exact parPairFO_of_parPairAt (pps_I04 hE P hy1) _

theorem cell_mm' (H : Facts (Yf x) s t) (hx : Function.Injective x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x) (hbq : Yf x 4 1 < Yf x 3 1)
    (hy1 : Y1c x ≤ 0) (hy2 : Y2c x < 0)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫)
    (f43 : 0 < ⟪x 3 - x 4, x 3 - x 6⟫) : IsRupert (Finset.univ.image x) := by
  refine close36' F hx hc0 hc2
    ({mkJ 2 0, mkJ 3 1, mkJ 0 3, mkJ 4 2, mkJ 1 4} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_of_core (x := x) (x 3 - x 6) _ core_mm f04 f12 f43)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl
    · exact parPairFO_of_parPairAt (pps_I20 hE P) _
    · exact fo_I31 H hE P hbq hy1
    · exact fo_I03 H hE P hbq hy1
    · exact parPairFO_of_parPairAt (pps_I42 hE P hy2) _
    · exact parPairFO_of_parPairAt (pps_I14 hE P hy2) _

theorem cell_mp' (H : Facts (Yf x) s t) (hx : Function.Injective x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (P : Pent x) (hbq : Yf x 4 1 < Yf x 3 1)
    (hr1 : Yf x 3 2 < 1) (hy1 : Y1c x ≤ 0) (hy2 : 0 ≤ Y2c x)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) (f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫)
    (f43 : 0 < ⟪x 3 - x 4, x 3 - x 6⟫) : IsRupert (Finset.univ.image x) := by
  refine close36' F hx hc0 hc2
    ({mkJ 2 0, mkJ 1 0, mkJ 3 1, mkJ 4 1, mkJ 0 3} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_of_core (x := x) (x 3 - x 6) _ core_mp f04 f12 f43)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl
    · exact parPairFO_of_parPairAt (pps_I20 hE P) _
    · exact fo_I10 H hE P hr1 hy2
    · exact fo_I31 H hE P hbq hy1
    · exact fo_I41 H hE P hr1 hy2
    · exact fo_I03 H hE P hbq hy1

end cells

/-! ### Part 5: the closer without `hY1`, `hY2` -/

/-- **K1c closer with the cell boundaries closed** (`Y1 = 0`, `Y2 = 0` handled by the
first-order tilt `d0 = x1 - x6`). -/
theorem isRupert_tailK1c'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (L : K1cLits' (Yf x) s t)
    (hQ : ¬ Q45HalfPred F) (hf2 : 0 < ⟪F.N 2, x 3 - x 6⟫) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hx := EdgeViewLink.inj_of_fac24 F
  have hr1 := r_lt_one_of_classC hC
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hd4 := facts_d4x H
  have hd0 := facts_d0x H
  have ha6 := facts_a6x H
  have hb2 := facts_b2x H
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hg : gf (Yf x 3) (Yf x 4) < 0 := by
    have h := hgdet
    rw [det_eq_dt, H.hY0, H.hY2, H.hY6] at h
    exact h
  have hkW : 0 < kWf (Yf x 3) (Yf x 4) := by
    rw [kW_eq]; nlinarith [mul_pos H.p32 (neg_pos.2 hb2)]
  have hLamDf : 0 ≤ LamDf (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := L.hLamD
    unfold LamD aD at h
    rw [det_eq_dt, det_eq_dt, H.hY0, H.hY2, H.hY6] at h
    exact h
  obtain ⟨hbq, hlam⟩ := lam_pos (facts_hxx H) hd0 hd4 H.p41 H.p31 H.ht hLamDf
  have hpa := L.hpa
  have hA := L.hA
  have hrc : Yf x 3 2 < Yf x 4 2 := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos H.p42 (sub_pos.2 hpa), mul_nonneg H.p40.le (sub_nonneg.2 hn)]
  have hs1 : s < 1 := K1c_s_lt_one (facts_hxx H) L.hD0 hkW hlam hr1 hd4
  have hl3 := l3_pos hE H C.hx3 hs1 hQ hpa hrc
  have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hPent := pent_of H hr1 C.hq1 hD hlam
  have hl1 : 0 < l1f (Yf x 3) (Yf x 4) := by unfold l1f; nlinarith [hA, hpa]
  have hl23 : 0 < l23f (Yf x 4) := by unfold l23f; linarith [C.hA4]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r3a := Minimality.TailRowsC.row3a_of_not_rupert H L.hLam2 hW hr1 L.h1 L.h2 L.h3 L.h4 E hEp hnotE
  have r3q := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hW hgdet L.hQq E hEp hnotE
  have re1 := Minimality.TailRowsE.e1_of_not_rupert H hpa hbq hrc E hEp hnotE
  rw [hG, ← Gm_eq] at r3a r3q re1
  have hGs := Gm_symm x
  have hR3A : 0 ≤ R3Af (Gm x) (Yf x 3) (Yf x 4) := by
    have h := r3a; rw [H.hY0] at h; exact h
  have hR3Q : 0 ≤ R3Qf (Gm x) (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := r3q; rw [H.hY0] at h; exact h
  have hE1 : 0 ≤ E1f (Gm x) (Yf x 3) (Yf x 4) := by
    have h := re1; rw [H.hY6] at h; exact h
  have hpd : 0 < ((Gm x) *ᵥ (Yf x 4 - e0)) ⬝ᵥ (Yf x 4 - e0) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 1
    simp [e0] at this; linarith [H.p41]
  have hpd34 : 0 < ((Gm x) *ᵥ (Yf x 3 - Yf x 4)) ⬝ᵥ (Yf x 3 - Yf x 4) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 0
    simp at this; linarith
  have hpd46 : 0 < ((Gm x) *ᵥ (Yf x 4 - e6)) ⬝ᵥ (Yf x 4 - e6) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 1
    simp [e6] at this; linarith [H.p41]
  have z04 := tailK1c_z04 (Gm x) hGs (facts_hxx H) H.ht ha6 hd4 hlam hr1 hkW L.hD0 hR3A hR3Q hE1 hpd
  have z43 := z43_pos (Gm x) (Yf x 3) (Yf x 4) hE1 hpd34
  have z64 := z64_pos (Gm x) hGs (Yf x 3) (Yf x 4) hE1 hpd46
  have z04' : 0 < ((Gm x) *ᵥ (Yf x 3 - e6)) ⬝ᵥ (Yf x 4 - e0) := by
    rw [dot_symm (Gm x) hGs]; exact z04
  have z12 := tailK1c_z12 (facts_hxx H) H.ht ha6 ((Gm x) *ᵥ (Yf x 3 - e6)) hl1 hl23 hl3 z04' z43 z64
  have e6' : Yf x 3 - Yf x 6 = Yf x 3 - e6 := by rw [H.hY6]
  have f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rw [inner_u hE, e6', H.hY0]; exact z04'
  have f43 : 0 < ⟪x 3 - x 4, x 3 - x 6⟫ := by
    rw [inner_u hE, e6']; exact z43
  have f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    rw [inner_u hE, e6', H.hY1, H.hY2]
    simpa [dotProduct, Fin.sum_univ_three] using z12
  have hc0 := hC.facing0
  rcases lt_or_ge 0 (Y1c x) with h1 | h1 <;> rcases lt_or_ge (Y2c x) 0 with h2 | h2
  · exact hnot (cell_pm' hx hE hPent h1 h2 hc0 hf2 f04 f12 f43)
  · exact hnot (cell_pp' H hx hE hPent hr1 h1 h2 hc0 hf2 f04 f12 f43)
  · exact hnot (cell_mm' H hx hE hPent hbq h1 h2 hc0 hf2 f04 f12 f43)
  · exact hnot (cell_mp' H hx hE hPent hbq hr1 h1 h2 hc0 hf2 f04 f12 f43)

end Minimality.TailK1cTies
