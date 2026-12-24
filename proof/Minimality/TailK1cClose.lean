module

public import MathlibSubset
public import Minimality.SeamT1Neg
public import Minimality.TailK1Facts
public import Minimality.TailK2Close

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK1cClose

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N

/-! ### Part 1: frame identities at the view `v = x3 - x6` (P3 P4 P5 level) -/

theorem dot_symm (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (u v : Fin 3 → ℝ) :
    (G *ᵥ u) ⬝ᵥ v = (G *ᵥ v) ⬝ᵥ u := by
  rw [mulDot G hGs, mulDot G hGs, bil_comm]

/-! ### Part 2: the rim `0 1 2 3 4` at the view `x3 - x6` -/

noncomputable def cr36 (v e y : Fin 3 → ℝ) : ℝ :=
  e 0 * (y 1 * v 2 - y 2 * v 1) - e 1 * (y 0 * v 2 - y 2 * v 0) + e 2 * (y 0 * v 1 - y 1 * v 0)

theorem det3_view36 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j k l : Fin 7) :
    det3 (x i - x j) (x k - x l) (x 3 - x 6) =
      Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x i - Yf x j) (Yf x k - Yf x l) := by
  have := Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) i j k l 3 6
  rw [this]
  congr 1

theorem zc5_36 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem pp36_gen {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : ZMod 5)
    (hd0 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
      (Yf x (cI60 b) - Yf x (cI60 a)))
    (hdj : ∀ j : ZMod 5, j ≠ b → cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
      (Yf x (cI60 j) - Yf x (cI60 b)) < 0) :
    ParPairAt (fun i => x (cI60 i)) (x 3 - x 6) a b := by
  intro j hj
  rw [det3_view36 hE, det3_view36 hE]
  have hD := Delta_ne60 hE
  have h1 := mul_neg_of_neg_of_pos (hdj j hj) hd0
  have e : Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) *
      (Delta x * cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 b) - Yf x (cI60 a))) =
      Delta x ^ 2 * (cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 j) - Yf x (cI60 b)) *
        cr36 (Yf x 3 - Yf x 6) (Yf x (cI60 (a + 1)) - Yf x (cI60 a))
        (Yf x (cI60 b) - Yf x (cI60 a))) := by ring
  show _ * _ < 0
  rw [e]
  exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))) h1

/-! ### Part 3: instances, closer -/

def mkJ (a b : ZMod 5) : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := cI60
  hc := by decide
  U := {0, 2, 3, 6}
  Dn := {1, 4, 5, 7, 8}
  a := a
  b := b

theorem cyc36 : S0xCycUD s0x_S24 cI60 ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide +kernel

theorem close36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hx : Function.Injective x)
    (hc0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hc2 : 0 < ⟪F.N 2, x 3 - x 6⟫)
    (T : Set (EdgeInst 9 7 s0x_S24)) (hT : T.Finite)
    (hTm : ∀ I ∈ T, ∃ a b, I = mkJ a b)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) (x 3 - x 6) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x 3 - x 6⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsLocallyRupert (Finset.univ.image x) := by
  refine Minimality.FaceTieBridge.isLocallyRupert_edgeOn_closedTie F hx (u := x 3 - x 6)
    ∅ {7, 8} ?_ ?_ ?_ T hT ?_ ?_ ?_ hpp hcov
  · intro t ht; simp at ht
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (rw [F.inner_sub, F.zero _ 3 (by decide), F.zero _ 6 (by decide)]; ring)
  · refine ⟨x 0 - x 3, by simp, ?_⟩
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

private theorem shapeI3 : InstShape (mkJ 4 2) 2 ({0, 1} : Finset (Fin 7)) ({3, 4} : Finset (Fin 7)) := by
  have hv : ((mkJ 4 2).a - (mkJ 4 2).b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf420 (z : Fin 7 → ℝ) (h0 : z 0 < z 2) (h1 : z 1 < z 2) (h2 : z 2 < z 3) (h3 : z 2 < z 4) : DepthSepZ (fun i => z (cI60 i)) (4 : ZMod 5) 2 :=
  depthSepZ_of_shape (mkJ 4 2) shapeI3 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

/-! ### Part 4: x-level assembly -/

theorem inner_u {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 7) :
    ⟪x a - x b, x 3 - x 6⟫ = ((Gm x) *ᵥ (Yf x 3 - Yf x 6)) ⬝ᵥ (Yf x a - Yf x b) := by
  rw [inner_frameGram x 1 0 2 6 hE a b 3 6]
  simp only [pairG, outerM, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.sub_apply]
  ring

/-! ### Satisfiability: exact K1c shape `Q9_1123` (w442/K1c.txt, `LamD >= 0`) -/

noncomputable def YS461 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![4178807/8000000, 17457676749/12500000000, 5102879373/12500000000],
    ![137619/200000, 169537/500000, 580249/500000],
    ![827017/1000000, 27183/50000, 17751/200000], ![0, 0, 1]]

macro "exs" : tactic => `(tactic| ((try simp [YS461, D0f, wf, lamf, d4f, Wf, vAf, dt, e0, e2, e6, LamD, aD,
  Lam2_244, dD, l3f, Matrix.det_fin_three, Matrix.vecHead, Matrix.vecTail]) <;> norm_num))

end Minimality.TailK1cClose
