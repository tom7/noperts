module

public import MathlibSubset
public import Minimality.FaceTieBridge
public import Minimality.ResidueRows
public import Minimality.FaceCircleClosed
public import Minimality.SeamInstances
public import Minimality.SeamRouteFrame
public import Minimality.MidG0SeamS
public import Minimality.K02General
public import Minimality.SeamRouteLits
public import Minimality.SeamRowC05264
public import Minimality.SeamCovers
public import Minimality.Type24A1Tie

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamT1Neg

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly

  Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.T24.A1



set_option hygiene false in
macro "gsimp" : tactic => `(tactic| (
  simp only [Fin.sum_univ_three, cfx, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, gm_comm x 0 1, gm_comm x 0 2,
    gm_comm x 1 2]))

/-! ### The row bundle -/

/-- The five seam rows common to both closers (`h43` is only needed for `s > 1`). -/
structure Rows (x : Fin 7 → ℝ³) : Prop where
  h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫
  ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0
  ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0
  h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫
  h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫

/-! ### Gram facts -/

section gram
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem gram_det3 (a b c : ℝ³) : det3 a b c ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ +
    2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪c, a⟫ - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪c, a⟫ ^ 2 -
    ⟪c, c⟫ * ⟪a, b⟫ ^ 2 := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-! #### `s > 1`, view `u = x3 - x4` -/

end gram

/-! ### Instance `I43` (rim `x2 x5 x3 x6`, edge `x3 -> x6`, hub `x5`) -/

def I43 : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := ![2, 5, 3, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {6, 7}
  Dn := {2, 3, 5, 8}
  a := 2
  b := 1

theorem cyc43 : S0xCycUD s0x_S24 I43.c I43.U I43.Dn := by decide +kernel

private theorem shape43 : InstShape I43 5 {2, 6} {3} := by
  have hv : (I43.a - I43.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

theorem cover43 {x : Fin 7 → ℝ³} (u : ℝ³)
    (f25 : 0 < ⟪x 5 - x 2, u⟫) (f65 : 0 < ⟪x 5 - x 6, u⟫) (f53 : 0 < ⟪x 3 - x 5, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({I43} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw _
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  refine ⟨I43, by simp, depthSepZ_of_shape I43 shape43 (fun v => ⟪x v, w⟫) ?_ ?_⟩
  · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact g _ _ f25
    · exact g 6 5 (by rw [← neg_sub, inner_neg_left] at f65 ⊢; exact f65)
  · intro j hj; simp only [Finset.mem_singleton] at hj; subst hj; exact g _ _ f53

/-- facet 5 / facet 2 facings at `x3 - x4` for `s > 1`. -/
theorem fF2_down {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) :
    ⟪F.N 2, x 3 - x 4⟫ < 0 := by
  have := fC34_of F hx3 hs1
  rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right]; linarith

/-! ### `s < 1`, view `u = x4 - x3`, rim `(x0, x4, x6, x2)` -/

section lt
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

end lt

/-! #### Instances -/

/-! #### ParPair literals -/

/-! #### Covers -/

/-! #### Facings at `x4 - x3` -/

/-! ### Public theorems, both orientations -/

end Minimality.SeamT1Neg
