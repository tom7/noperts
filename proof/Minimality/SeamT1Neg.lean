module

public import MathlibSubset
public import Minimality.SeamUniform

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamT1Neg

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.T24.A1 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform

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

theorem Rows.neg {x : Fin 7 → ℝ³} (R : Rows x) : Rows (fun i => -x i) :=
  ⟨by simp only [i1']; exact R.h5, by simp only [i2']; exact R.ha5,
   by simp only [i2']; exact R.ha56, by simp only [i1']; exact R.h40,
   by simp only [i1']; exact R.h40'⟩

theorem coord_neg {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord (fun i => -x i) B A s t) :
    Coord x B A s t := by
  have h4 : -x 4 - -x 0 = B • (-x 3 - -x 2) - A • (-x 0 - -x 6) := C.h4
  have h3 : -x 3 - -x 0 = s • (-x 4 - -x 0) + t • (-x 5 - -x 0) := C.h3
  exact ⟨by linear_combination (norm := module) -h4, by linear_combination (norm := module) -h3⟩

/-! ### Gram facts -/

section gram
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem gram_det3 (a b c : ℝ³) : det3 a b c ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ +
    2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪c, a⟫ - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪c, a⟫ ^ 2 -
    ⟪c, c⟫ * ⟪a, b⟫ ^ 2 := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

theorem g23_zero (C : Coord x B A s t) (ht : t = 1) (hA0 : 0 < A) (hs : 0 < s)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) : gm x 1 2 = 0 := by
  subst ht
  have g13 := r_h5 C h5
  have a5 := r_ha5 C ha5
  have a56 := r_ha56 C ha56
  rw [g13] at a5
  by_contra hne
  have hp : 0 < gm x 1 2 := lt_of_le_of_ne a56 (Ne.symm hne)
  linarith only [mul_pos (mul_pos hA0 hs) hp, a5, hA0, hs, hp]

/-- `s > 1`: `A G22 = B G12` (from `h43`, `h40'`) and the strict `B G11 - A G12 > 0`. -/
theorem gram_gt (C : Coord x B A s t) (ht : t = 1) (hs1 : 1 < s) (hB : 0 < B)
    (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0) (hDv : 0 < Dv x)
    (h43 : 0 ≤ (1 - s) * (A * gm x 1 1 - B * gm x 0 1) + t * gm x 1 2)
    (h40p : 0 ≤ A * gm x 1 1 - B * gm x 0 1) (h40 : 0 ≤ B * gm x 0 0 - A * gm x 0 1) :
    A * gm x 1 1 = B * gm x 0 1 ∧ 0 < B * gm x 0 0 - A * gm x 0 1 := by
  subst ht
  have hX : A * gm x 1 1 - B * gm x 0 1 ≤ 0 := by
    by_contra h
    push Not at h
    linarith only [mul_pos (sub_pos.2 hs1) h, g23, h43, hs1, h]
  have hAG : A * gm x 1 1 = B * gm x 0 1 := by linarith
  refine ⟨hAG, ?_⟩
  by_contra hneg
  have hm0 : B * gm x 0 0 - A * gm x 0 1 = 0 := le_antisymm (not_lt.1 hneg) h40
  have gd : Dv x ^ 2 = gm x 0 0 * gm x 1 1 * gm x 2 2 + 2 * gm x 0 1 * gm x 1 2 * gm x 0 2 -
      gm x 0 0 * gm x 1 2 ^ 2 - gm x 1 1 * gm x 0 2 ^ 2 - gm x 2 2 * gm x 0 1 ^ 2 := by
    have := gram_det3 (vb x 0) (vb x 1) (vb x 2)
    rw [real_inner_comm (vb x 0) (vb x 2)] at this
    exact this
  have h0 : B * (gm x 0 0 * gm x 1 1 - gm x 0 1 ^ 2) = 0 := by
    linear_combination (gm x 1 1) * hm0 + (gm x 0 1) * (by linarith : A * gm x 1 1 - B * gm x 0 1 = 0)
  have h1 : gm x 0 0 * gm x 1 1 - gm x 0 1 ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_left hB.ne'
  rw [g13, g23] at gd
  have : Dv x ^ 2 = 0 := by rw [gd]; linear_combination (gm x 2 2) * h1
  linarith only [pow_pos hDv 2, this, hDv]

/-! #### `s > 1`, view `u = x3 - x4` -/

theorem k25 (C : Coord x B A s t) (ht : t = 1) (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0)
    (hAG : A * gm x 1 1 = B * gm x 0 1) :
    ⟪x 5 - x 2, x 3 - x 4⟫ = (1 - s * B) * (s - 1) * (B * gm x 0 0 - A * gm x 0 1) := by
  subst ht
  rw [C.ip 5 2 3 4 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  rw [g13, g23]
  linear_combination (-(s * A * (s - 1))) * hAG

theorem k35 (C : Coord x B A s t) (ht : t = 1) (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0)
    (hAG : A * gm x 1 1 = B * gm x 0 1) :
    ⟪x 3 - x 5, x 3 - x 4⟫ = s * B * (s - 1) * (B * gm x 0 0 - A * gm x 0 1) := by
  subst ht
  rw [C.ip 3 5 3 4 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  rw [g13, g23]
  linear_combination (s * A * (s - 1)) * hAG

theorem k56 (C : Coord x B A s t) (ht : t = 1) (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0)
    (hAG : A * gm x 1 1 = B * gm x 0 1) :
    ⟪x 5 - x 6, x 3 - x 4⟫ = gm x 2 2 := by
  subst ht
  rw [C.ip 5 6 3 4 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  rw [g13, g23]
  linear_combination (-(s - 1)) * hAG

theorem lit43_d0 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) = Dv x * (-(s * B)) := by
  subst ht
  rw [det_vb C 6 3 5 3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  congr 1; simp [cfx]; ring

theorem lit43_d2 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4) = Dv x * (A + s * B - 1) := by
  subst ht
  rw [det_vb C 6 3 2 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  congr 1; simp [cfx]; ring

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

theorem fF5_down {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht : 0 < t)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    ⟪F.N 5, x 3 - x 4⟫ < 0 := by
  have := fF34_of F hs1 ht hx3 hS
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
