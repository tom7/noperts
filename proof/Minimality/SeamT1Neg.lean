module

public import Minimality.SeamT1Pos
public import Minimality.SeamRouteFrame
public import Minimality.SeamCovers
public import Minimality.SeamRoute9
public import Minimality.FaceTieBridge
public import Minimality.SeamGeBase
public import Minimality.EdgeViewLink
public import Minimality.SeamAFull

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamT1Neg

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamAFull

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
  nlinarith [mul_pos (mul_pos hA0 hs) hp]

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
    nlinarith [mul_pos (sub_pos.2 hs1) h]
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
  nlinarith [pow_pos hDv 2]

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

theorem shape43 : InstShape I43 5 {2, 6} {3} := by
  have hv : (I43.a - I43.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

theorem pp43 {x : Fin 7 → ℝ³}
    (g0 : det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0)
    (g1 : 0 < det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4)) :
    ParPairAt (fun i => x (I43.c i)) (x 3 - x 4) I43.a I43.b := by
  have n2 : det3 (x 6 - x 3) (x 3 - x 5) (x 3 - x 4) = - det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n3 : det3 (x 6 - x 3) (x 6 - x 5) (x 3 - x 4) = - det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · change det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4) * det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0
    exact mul_neg_of_pos_of_neg g1 g0
  · exact absurd rfl hj
  · change det3 (x 6 - x 3) (x 3 - x 5) (x 3 - x 4) * det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0
    rw [n2]; nlinarith
  · change det3 (x 6 - x 3) (x 6 - x 5) (x 3 - x 4) * det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0
    rw [n3]; nlinarith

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

/-- **`t = 1`, `s > 1`** (view `u = x3 - x4`, one instance), positive orientation. -/
theorem core_gt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : 1 < s) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) (hD : 0 < Delta x)
    (R : Rows x) (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have hs : 0 < s := by linarith
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs ht0 hx3 hg
  have hk := hκ B A C
  have hDv := Dv_pos_free F hs ht0 hx3 hD
  have hom := one_sub_sB_pos F C hD hDv
  have g13 := r_h5 C R.h5
  have g23 := g23_zero C ht hA0 hs R.h5 R.ha5 R.ha56
  obtain ⟨hAG, hm⟩ := gram_gt C ht hs1 hB g13 g23 hDv (r_h43 C h43) (r_h40p C R.h40')
    (r_h40 C R.h40)
  have h05 : x 0 ≠ x 5 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have g33 := sq05 C h05
  have f25 : 0 < ⟪x 5 - x 2, x 3 - x 4⟫ := by
    rw [k25 C ht g13 g23 hAG]; exact mul_pos (mul_pos hom (sub_pos.2 hs1)) hm
  have f53 : 0 < ⟪x 3 - x 5, x 3 - x 4⟫ := by
    rw [k35 C ht g13 g23 hAG]
    exact mul_pos (mul_pos (mul_pos hs hB) (sub_pos.2 hs1)) hm
  have f65 : 0 < ⟪x 5 - x 6, x 3 - x 4⟫ := by rw [k56 C ht g13 g23 hAG]; exact g33
  have d0 : det3 (x 6 - x 3) (x 5 - x 3) (x 3 - x 4) < 0 := by
    rw [lit43_d0 C ht]; nlinarith [mul_pos hDv (mul_pos hs hB)]
  have d2 : 0 < det3 (x 6 - x 3) (x 2 - x 5) (x 3 - x 4) := by
    rw [lit43_d2 C ht]; exact mul_pos hDv (by linarith)
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 8) (p := 4)
    (J := 3) (v₁ := 1) (v₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) {I43} (Set.finite_singleton _) ?_ ?_ ?_ ?_ ?_
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact cyc43
  · intro I hI k hk'
    rw [Set.mem_singleton_iff] at hI; subst hI
    have : k ∈ ({6, 7} : Finset (Fin 9)) := hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> exact face_up_of_mem F (by decide) (by decide)
  · intro I hI k hk' h3 h8
    rw [Set.mem_singleton_iff] at hI; subst hI
    have : k ∈ ({2, 3, 5, 8} : Finset (Fin 9)) := hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact fF2_down F hx3 hs1
    · exact absurd rfl h3
    · exact fF5_down F hx3 hs1 ht0 hS
    · exact absurd rfl h8
  · intro I hI; rw [Set.mem_singleton_iff] at hI; subst hI; exact pp43 d0 d2
  · exact cover43 (x := x) (x 3 - x 4) f25 f65 f53

/-! ### `s < 1`, view `u = x4 - x3`, rim `(x0, x4, x6, x2)` -/

section lt
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem wnorm (C : Coord x B A s t) :
    ⟪x 4 - x 0, x 4 - x 0⟫ = B ^ 2 * gm x 0 0 - 2 * A * B * gm x 0 1 + A ^ 2 * gm x 1 1 := by
  rw [C.ip 4 0 4 0 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  ring

theorem k04 (C : Coord x B A s t) (ht : t = 1) (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0) :
    ⟪x 4 - x 0, x 4 - x 3⟫ =
      (1 - s) * (B ^ 2 * gm x 0 0 - 2 * A * B * gm x 0 1 + A ^ 2 * gm x 1 1) := by
  subst ht
  rw [C.ip 4 0 4 3 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  rw [g13, g23]
  ring

theorem k24 (C : Coord x B A s t) (ht : t = 1) (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0) :
    ⟪x 4 - x 2, x 4 - x 3⟫ = (1 - s) * ((1 - s) * B + 1) * (B * gm x 0 0 - A * gm x 0 1) +
      (1 - s) ^ 2 * A * (A * gm x 1 1 - B * gm x 0 1) + gm x 2 2 := by
  subst ht
  rw [C.ip 4 2 4 3 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  rw [g13, g23]
  ring

theorem k26 (C : Coord x B A s t) (ht : t = 1) (g13 : gm x 0 2 = 0) (g23 : gm x 1 2 = 0) :
    ⟪x 6 - x 2, x 4 - x 3⟫ = (1 - s) * (1 - s * B) * (B * gm x 0 0 - A * gm x 0 1) +
      (1 - s) * (1 - s * A) * (A * gm x 1 1 - B * gm x 0 1) + gm x 2 2 := by
  subst ht
  rw [C.ip 6 2 4 3 (by decide) (by decide) (by decide) (by decide)]
  gsimp
  rw [g13, g23]
  ring

theorem litJa0 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 4) (x 0 - x 4) (x 4 - x 3) = Dv x * B := by
  subst ht
  rw [det_vb C 6 4 0 4 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJa1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 6 - x 4) (x 2 - x 0) (x 4 - x 3) = Dv x * (1 - A - B) := by
  subst ht
  rw [det_vb C 6 4 2 0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJb0 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) = Dv x * (1 - B) := by
  subst ht
  rw [det_vb C 2 6 0 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]

theorem litJb1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 2 - x 6) (x 4 - x 0) (x 4 - x 3) = Dv x * (B - A) := by
  subst ht
  rw [det_vb C 2 6 4 0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJc0 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) = Dv x * A := by
  subst ht
  rw [det_vb C 4 0 2 0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJc1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) = Dv x * (B - A) := by
  subst ht
  rw [det_vb C 4 0 6 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJP0 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 2 - x 6) (x 4 - x 6) (x 4 - x 3) = Dv x * (1 - A) := by
  subst ht
  rw [det_vb C 2 6 4 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJP1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 2 - x 6) (x 0 - x 4) (x 4 - x 3) = Dv x * (A - B) := by
  subst ht
  rw [det_vb C 2 6 0 4 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

theorem litJQ0 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 6 - x 0) (x 4 - x 3) = Dv x * B := by
  subst ht
  rw [det_vb C 4 0 6 0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]

theorem litJQ1 (C : Coord x B A s t) (ht : t = 1) :
    det3 (x 4 - x 0) (x 2 - x 6) (x 4 - x 3) = Dv x * (A - B) := by
  subst ht
  rw [det_vb C 4 0 2 6 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 1; simp [cfx]; ring

end lt

/-! #### Instances -/

def Ja : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := ![0, 4, 6, 2]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 4, 5}
  Dn := {2, 3, 7, 8}
  a := 1
  b := 0

def Jb : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := ![0, 4, 6, 2]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 4, 5}
  Dn := {2, 3, 7, 8}
  a := 2
  b := 0

def Jc : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := ![0, 4, 6, 2]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 4, 5}
  Dn := {2, 3, 7, 8}
  a := 0
  b := 3

def JP : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := ![0, 4, 6, 2]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 4, 5}
  Dn := {2, 3, 7, 8}
  a := 2
  b := 1

def JQ : EdgeInst 9 7 s0x_S24 where
  k := 4
  hk := by norm_num
  c := ![0, 4, 6, 2]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 4, 5}
  Dn := {2, 3, 7, 8}
  a := 0
  b := 2

theorem cycJa : S0xCycUD s0x_S24 Ja.c Ja.U Ja.Dn := by decide +kernel
theorem cycJb : S0xCycUD s0x_S24 Jb.c Jb.U Jb.Dn := by decide +kernel
theorem cycJc : S0xCycUD s0x_S24 Jc.c Jc.U Jc.Dn := by decide +kernel
theorem cycJP : S0xCycUD s0x_S24 JP.c JP.U JP.Dn := by decide +kernel
theorem cycJQ : S0xCycUD s0x_S24 JQ.c JQ.U JQ.Dn := by decide +kernel

theorem shapeJa : InstShape Ja 0 {2, 6} {4} := by
  have hv : (Ja.a - Ja.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s
    all_goals decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

theorem shapeJb : InstShape Jb 0 {2} {4, 6} := by
  have hv : (Jb.a - Jb.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s
    all_goals decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

theorem shapeJc : InstShape Jc 2 {0} {4, 6} := by
  have hv : (Jc.a - Jc.b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s
    all_goals decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

theorem shapeJP : InstShape JP 4 {0, 2} {6} := by
  have hv : (JP.a - JP.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s
    all_goals decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

theorem shapeJQ : InstShape JQ 6 {0, 2} {4} := by
  have hv : (JQ.a - JQ.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s
    all_goals decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 4 := h1
    interval_cases s
    all_goals first | omega | decide

/-! #### ParPair literals -/

theorem detA (P0 P1 Pc u : ℝ³) : det3 (P1 - P0) (P0 - Pc) u = - det3 (P1 - P0) (Pc - P0) u := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem detB (P0 P1 Pc u : ℝ³) : det3 (P1 - P0) (P1 - Pc) u = - det3 (P1 - P0) (Pc - P0) u := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem ppJa {x : Fin 7 → ℝ³} (g0 : 0 < det3 (x 6 - x 4) (x 0 - x 4) (x 4 - x 3))
    (g1 : det3 (x 6 - x 4) (x 2 - x 0) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (Ja.c i)) (x 4 - x 3) Ja.a Ja.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · change det3 (x 6 - x 4) (x 4 - x 0) (x 4 - x 3) * det3 (x 6 - x 4) (x 0 - x 4) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · change det3 (x 6 - x 4) (x 6 - x 0) (x 4 - x 3) * det3 (x 6 - x 4) (x 0 - x 4) (x 4 - x 3) < 0
    rw [detB]; nlinarith
  · change det3 (x 6 - x 4) (x 2 - x 0) (x 4 - x 3) * det3 (x 6 - x 4) (x 0 - x 4) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0

theorem ppJb {x : Fin 7 → ℝ³} (g0 : 0 < det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3))
    (g1 : det3 (x 2 - x 6) (x 4 - x 0) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (Jb.c i)) (x 4 - x 3) Jb.a Jb.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · change det3 (x 2 - x 6) (x 4 - x 0) (x 4 - x 3) * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · change det3 (x 2 - x 6) (x 6 - x 0) (x 4 - x 3) * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · change det3 (x 2 - x 6) (x 2 - x 0) (x 4 - x 3) * det3 (x 2 - x 6) (x 0 - x 6) (x 4 - x 3) < 0
    rw [detB]; nlinarith

theorem ppJc {x : Fin 7 → ℝ³} (g0 : 0 < det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3))
    (g1 : det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (Jc.c i)) (x 4 - x 3) Jc.a Jc.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 0) (x 0 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · change det3 (x 4 - x 0) (x 4 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [detB]; nlinarith
  · change det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · exact absurd rfl hj

theorem ppJP {x : Fin 7 → ℝ³} (g0 : 0 < det3 (x 2 - x 6) (x 4 - x 6) (x 4 - x 3))
    (g1 : det3 (x 2 - x 6) (x 0 - x 4) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (JP.c i)) (x 4 - x 3) JP.a JP.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · change det3 (x 2 - x 6) (x 0 - x 4) (x 4 - x 3) * det3 (x 2 - x 6) (x 4 - x 6) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · exact absurd rfl hj
  · change det3 (x 2 - x 6) (x 6 - x 4) (x 4 - x 3) * det3 (x 2 - x 6) (x 4 - x 6) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · change det3 (x 2 - x 6) (x 2 - x 4) (x 4 - x 3) * det3 (x 2 - x 6) (x 4 - x 6) (x 4 - x 3) < 0
    rw [detB]; nlinarith

theorem ppJQ {x : Fin 7 → ℝ³} (g0 : 0 < det3 (x 4 - x 0) (x 6 - x 0) (x 4 - x 3))
    (g1 : det3 (x 4 - x 0) (x 2 - x 6) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (JQ.c i)) (x 4 - x 3) JQ.a JQ.b := by
  intro j hj
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 0) (x 0 - x 6) (x 4 - x 3) * det3 (x 4 - x 0) (x 6 - x 0) (x 4 - x 3) < 0
    rw [detA]; nlinarith
  · change det3 (x 4 - x 0) (x 4 - x 6) (x 4 - x 3) * det3 (x 4 - x 0) (x 6 - x 0) (x 4 - x 3) < 0
    rw [detB]; nlinarith
  · exact absurd rfl hj
  · change det3 (x 4 - x 0) (x 2 - x 6) (x 4 - x 3) * det3 (x 4 - x 0) (x 6 - x 0) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0


/-! #### Covers -/

theorem cover34_AgtB {x : Fin 7 → ℝ³} (u : ℝ³)
    (f04 : 0 < ⟪x 4 - x 0, u⟫) (f24 : 0 < ⟪x 4 - x 2, u⟫) (f26 : 0 < ⟪x 6 - x 2, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({Ja, Jb, Jc} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n20 : ⟪x 2, w⟫ ≠ ⟪x 0, w⟫ := fun h => hne 0 2 (by decide) (by rw [inner_sub_left, h]; simp)
  have n60 : ⟪x 6, w⟫ ≠ ⟪x 0, w⟫ := fun h => hne 0 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n20 with h | h
  · rcases lt_or_gt_of_ne n60 with h' | h'
    · refine ⟨Ja, by simp, depthSepZ_of_shape Ja shapeJa (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h
        · exact h'
      · intro j hj; simp only [Finset.mem_singleton] at hj; subst hj; exact g _ _ f04
    · refine ⟨Jb, by simp, depthSepZ_of_shape Jb shapeJb (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; exact h
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact g _ _ f04
        · exact h'
  · refine ⟨Jc, by simp, depthSepZ_of_shape Jc shapeJc (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; exact h
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact g _ _ f24
      · exact g _ _ f26

theorem cover34_AltB {x : Fin 7 → ℝ³} (u : ℝ³)
    (f04 : 0 < ⟪x 4 - x 0, u⟫) (f24 : 0 < ⟪x 4 - x 2, u⟫) (f26 : 0 < ⟪x 6 - x 2, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({Ja, JP, JQ} : Set (EdgeInst 9 7 s0x_S24)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n46 : ⟪x 4, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 6 4 (by decide) (by rw [inner_sub_left, h]; simp)
  have n60 : ⟪x 6, w⟫ ≠ ⟪x 0, w⟫ := fun h => hne 0 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n46 with h | h
  · refine ⟨JP, by simp, depthSepZ_of_shape JP shapeJP (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact g _ _ f04
      · exact g _ _ f24
    · intro j hj; simp only [Finset.mem_singleton] at hj; subst hj; exact h
  · rcases lt_or_gt_of_ne n60 with h' | h'
    · refine ⟨Ja, by simp, depthSepZ_of_shape Ja shapeJa (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact lt_trans (g _ _ f26) h'
        · exact h'
      · intro j hj; simp only [Finset.mem_singleton] at hj; subst hj; exact g _ _ f04
    · refine ⟨JQ, by simp, depthSepZ_of_shape JQ shapeJQ (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact h'
        · exact g _ _ f26
      · intro j hj; simp only [Finset.mem_singleton] at hj; subst hj; exact h

/-! #### Facings at `x4 - x3` -/

theorem fF0_up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2) : 0 < ⟪F.N 0, x 4 - x 3⟫ := by
  have hE := frameE_det_ne F
  have h0 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have e : ∀ v, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    rw [Minimality.T24.M4.fac_eval F 0 v, F.zero 0 1 (by decide), F.zero 0 0 (by decide),
      F.zero 0 2 (by decide)]
    ring
  rw [F.inner_sub, e 4, e 3, ← (Minimality.HeadLeafR.eo hE 4).2.2,
    ← (Minimality.HeadLeafR.eo hE 3).2.2]
  nlinarith [mul_pos (sub_pos.2 hcr) (neg_pos.2 h0)]

theorem fF5_up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) : 0 < ⟪F.N 5, x 4 - x 3⟫ := by
  have hE := frameE_det_ne F
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e : ∀ v, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    rw [Minimality.T24.M4.fac_eval F 5 v, F.zero 5 1 (by decide), F.zero 5 2 (by decide),
      F.zero 5 6 (by decide)]
    ring
  rw [F.inner_sub, e 4, e 3, ← (Minimality.HeadLeafR.eo hE 4).1, ← (Minimality.HeadLeafR.eo hE 3).1]
  nlinarith [mul_pos (sub_pos.2 hap) (neg_pos.2 h0)]

theorem fF2_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) :
    ⟪F.N 2, x 4 - x 3⟫ < 0 := by
  rw [(inner34 F hx3 2 (F.zero 2 0 (by decide))).1, F.zero 2 5 (by decide)]
  nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 (F.neg 2 4 (by decide)))]

/-- Bridge for the five `s < 1` instances (all with `U = {0,4,5}`, `Dn = {2,3,7,8}`). -/
theorem bridge_lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0)
    (T : Set (EdgeInst 9 7 s0x_S24)) (hT : T.Finite)
    (hTU : ∀ I ∈ T, I.U = {0, 4, 5}) (hTD : ∀ I ∈ T, I.Dn = {2, 3, 7, 8})
    (hcyc : ∀ I ∈ T, S0xCycUD s0x_S24 I.c I.U I.Dn)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) (x 4 - x 3) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x 4 - x 3⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (Finset.univ.image x) := by
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 8) (p := 3)
    (J := 4) (v₁ := 1) (v₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) T hT hcyc ?_ ?_ hpp hcov
  · intro I hI k hk'
    rw [hTU I hI] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl
    · exact fF0_up F hcr
    · exact face_up_of_mem F (by decide) (by decide)
    · exact fF5_up F hap
  · intro I hI k hk' h3 h8
    rw [hTD I hI] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl | rfl
    · exact fF2_lt F hx3 hs1
    · exact absurd rfl h3
    · exact face_down_of_mem F (by decide) (by decide)
    · exact absurd rfl h8

/-- Common data of the `s < 1` cell. -/
theorem lt_data {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : s < 1) (hs0 : 0 < s)
    (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (hD : 0 < Delta x) (R : Rows x) :
    ∃ B A : ℝ, Coord x B A s t ∧ 0 < B ∧ 0 < A ∧ A < 1 ∧ 0 < Dv x ∧
      0 < ⟪x 4 - x 0, x 4 - x 3⟫ ∧ 0 < ⟪x 4 - x 2, x 4 - x 3⟫ ∧ 0 < ⟪x 6 - x 2, x 4 - x 3⟫ := by
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs0 ht0 hx3 hg
  have hDv := Dv_pos_free F hs0 ht0 hx3 hD
  have hom := one_sub_sB_pos F C hD hDv
  have g13 := r_h5 C R.h5
  have g23 := g23_zero C ht hA0 hs0 R.h5 R.ha5 R.ha56
  have hm := r_h40 C R.h40
  have hX := r_h40p C R.h40'
  have h05 : x 0 ≠ x 5 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have g33 := sq05 C h05
  have h04 : x 4 ≠ x 0 := fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have hw : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 h04)
  have hw' := hw
  rw [wnorm C] at hw'
  refine ⟨B, A, C, hB, hA0, hA1, hDv, ?_, ?_, ?_⟩
  · rw [k04 C ht g13 g23]; exact mul_pos (sub_pos.2 hs1) hw'
  · rw [k24 C ht g13 g23]
    have : 0 ≤ (1 - s) * ((1 - s) * B + 1) * (B * gm x 0 0 - A * gm x 0 1) :=
      mul_nonneg (mul_nonneg (sub_pos.2 hs1).le (by nlinarith [mul_pos (sub_pos.2 hs1) hB])) hm
    have : 0 ≤ (1 - s) ^ 2 * A * (A * gm x 1 1 - B * gm x 0 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hA0.le) hX
    linarith
  · rw [k26 C ht g13 g23]
    have : 0 ≤ (1 - s) * (1 - s * B) * (B * gm x 0 0 - A * gm x 0 1) :=
      mul_nonneg (mul_nonneg (sub_pos.2 hs1).le hom.le) hm
    have : 0 ≤ (1 - s) * (1 - s * A) * (A * gm x 1 1 - B * gm x 0 1) :=
      mul_nonneg (mul_nonneg (sub_pos.2 hs1).le (by nlinarith [mul_pos hs0 hA0])) hX
    linarith

theorem core_lt_AgtB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : s < 1)
    (hs0 : 0 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (R : Rows x)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → B < A)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1, hDv, f04, f24, f26⟩ := lt_data F hs1 hs0 ht hx3 hg hD R
  have hba := hAB B A C
  have hk := hκ B A C
  refine bridge_lt F hx3 hs1 hcr hap {Ja, Jb, Jc} (((Set.finite_singleton _).insert _).insert _)
    ?_ ?_ ?_ ?_ (cover34_AgtB (x 4 - x 3) f04 f24 f26)
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    all_goals rfl
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    all_goals rfl
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cycJa
    · exact cycJb
    · exact cycJc
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · refine ppJa ?_ ?_
      · rw [litJa0 C ht]; exact mul_pos hDv hB
      · rw [litJa1 C ht]
        have : 0 < Dv x * (A + B - 1) :=
          mul_pos hDv (by nlinarith [mul_pos (sub_pos.2 hs1) hB])
        nlinarith
    · refine ppJb ?_ ?_
      · rw [litJb0 C ht]; exact mul_pos hDv (by linarith)
      · rw [litJb1 C ht]; nlinarith [mul_pos hDv (sub_pos.2 hba)]
    · refine ppJc ?_ ?_
      · rw [litJc0 C ht]; exact mul_pos hDv hA0
      · rw [litJc1 C ht]; nlinarith [mul_pos hDv (sub_pos.2 hba)]

theorem core_lt_AltB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : s < 1)
    (hs0 : 0 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (R : Rows x)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → A < B)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1, hDv, f04, f24, f26⟩ := lt_data F hs1 hs0 ht hx3 hg hD R
  have hba := hAB B A C
  have hk := hκ B A C
  refine bridge_lt F hx3 hs1 hcr hap {Ja, JP, JQ} (((Set.finite_singleton _).insert _).insert _)
    ?_ ?_ ?_ ?_ (cover34_AltB (x 4 - x 3) f04 f24 f26)
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    all_goals rfl
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    all_goals rfl
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cycJa
    · exact cycJP
    · exact cycJQ
  · intro I hI; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · refine ppJa ?_ ?_
      · rw [litJa0 C ht]; exact mul_pos hDv hB
      · rw [litJa1 C ht]
        have : 0 < Dv x * (A + B - 1) :=
          mul_pos hDv (by nlinarith [mul_pos (sub_pos.2 hs1) hB])
        nlinarith
    · refine ppJP ?_ ?_
      · rw [litJP0 C ht]; exact mul_pos hDv (sub_pos.2 hA1)
      · rw [litJP1 C ht]; nlinarith [mul_pos hDv (sub_pos.2 hba)]
    · refine ppJQ ?_ ?_
      · rw [litJQ0 C ht]; exact mul_pos hDv hB
      · rw [litJQ1 C ht]; nlinarith [mul_pos hDv (sub_pos.2 hba)]

/-! ### Public theorems, both orientations -/

theorem isRupert_seam_t1_s_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht : t = 1) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have R : Rows x := ⟨h5, ha5, ha56, h40, h40'⟩
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine core_gt (facNeg F) hs1 ht ?_ ?_ ?_ R.neg ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · simp only [x', i1']; exact h43
    · intro B A C; exact hκ B A (coord_neg C)
    · rw [hY]; exact hS
  · exact core_gt F hs1 ht hx3 hg hpos R h43 hκ hS

theorem isRupert_seam_t1_s_lt_one_AgtB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → B < A)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) :
    IsRupert (Finset.univ.image x) := by
  have R : Rows x := ⟨h5, ha5, ha56, h40, h40'⟩
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine core_lt_AgtB (facNeg F) hs1 hs0 ht ?_ ?_ ?_ R.neg ?_ ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · intro B A C; exact hκ B A (coord_neg C)
    · intro B A C; exact hAB B A (coord_neg C)
    · rw [hY]; exact hcr
    · rw [hY]; exact hap
  · exact core_lt_AgtB F hs1 hs0 ht hx3 hg hpos R hκ hAB hcr hap

theorem isRupert_seam_t1_s_lt_one_AltB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → A < B)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hap : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) :
    IsRupert (Finset.univ.image x) := by
  have R : Rows x := ⟨h5, ha5, ha56, h40, h40'⟩
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
      ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine core_lt_AltB (facNeg F) hs1 hs0 ht ?_ ?_ ?_ R.neg ?_ ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · intro B A C; exact hκ B A (coord_neg C)
    · intro B A C; exact hAB B A (coord_neg C)
    · rw [hY]; exact hcr
    · rw [hY]; exact hap
  · exact core_lt_AltB F hs1 hs0 ht hx3 hg hpos R hκ hAB hcr hap

end Minimality.SeamT1Neg
