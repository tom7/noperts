module

public import MathlibSubset
public import Minimality.SeamT1Pos
public import Minimality.TailK1cClose2
public import Minimality.TailK2Wire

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

private theorem det3_view16 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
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

/-! ### Part 2: strict instances with weakened cell hypotheses -/

/-! ### Part 3: first-order instances -/

section fo
variable {x : Fin 7 → ℝ³} {s t : ℝ}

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

end cells

/-! ### Part 5: the closer without `hY1`, `hY2` -/

end Minimality.TailK1cTies
