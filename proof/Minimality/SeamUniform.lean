module

public import Minimality.SeamGeView32
public import Minimality.SeamView32One
public import Minimality.SeamView32Frame
public import Minimality.SeamView32

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamUniform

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
  Minimality.SeamView32One Minimality.SeamGeView32

/-! ### (1) New facts `f20`, `f25` -/

/-- `f20`: `<x2 - x0, x2 - x3> = (1 - sB) G11 + sA G12 - t G13 > 0` under `h5`, `h60`. -/
theorem f20_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ} (C : Coord x B A s t)
    (hs : 0 < s) (hA : 0 < A) (hom : 0 < 1 - s * B)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    0 < ⟪x 2 - x 0, x 2 - x 3⟫ := by
  have g13 := r_h5 C h5
  have g12 := r_h60 C h60
  have e : ⟪x 2 - x 0, x 2 - x 3⟫ = (1 - s * B) * gm x 0 0 + s * A * gm x 0 1 - t * gm x 0 2 := by
    rw [C.ip 2 0 2 3 (by decide) (by decide) (by decide) (by decide)]; gev
  have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.2 (fun h => by
    have := EdgeViewLink.inj_of_fac24 F h
    exact absurd this (by decide))
  have g00 : 0 < gm x 0 0 := real_inner_self_pos.2 (by simpa [vb] using hne)
  rw [e, g13]
  nlinarith [mul_pos hom g00, mul_pos (mul_pos hs hA) g12]

/-- `f25 = f20` under `h5`. -/
theorem f25_of {x : Fin 7 → ℝ³}
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (f20 : 0 < ⟪x 2 - x 0, x 2 - x 3⟫) : 0 < ⟪x 2 - x 5, x 2 - x 3⟫ := by
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right, inner_sub_left]
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right, inner_sub_left] at f20
  linarith

/-! ### (2) `Dv > 0` without K1 -/

/-- `Dv = Delta * (s A6 + (d + e + f - 1))`, so `Dv > 0` from `Delta > 0`, `s > 0`, facts. -/
theorem Dv_pos_free {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hD : 0 < Delta x) : 0 < Dv x := by
  have hE := frameE_det_ne F
  have H := facts_of_fac F hs ht hx3
  obtain ⟨hA6, -⟩ := facts_poly H
  have D := fd_of F hx3
  have e2 := Minimality.SeamRoute2.det3_frame
    (cvf (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t)
    (cvf_dec (frame_decomp209 hE 4) (frame_decomp209 hE 5) hx3) 3 2 0 6 5 0
  have e : Dv x = Delta x * (s * A6 (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1)
      (frameY x 1 0 2 6 4 2) (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2)
      + (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2 - 1)) := by
    have : Dv x = det3 (x 3 - x 2) (x 0 - x 6) (x 5 - x 0) := rfl
    rw [this, e2]; congr 1; simp [cvf, A6]; try ring
  rw [e]
  exact mul_pos hD (by nlinarith [mul_pos hs hA6, D.c6])

/-! ### (3) Instances `I32c`, `I32d` -/

def I32c : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 1
  b := 3

def I32d : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 0
  b := 3

theorem cyc32c : S0xCycUD s0x_S24 I32c.c I32c.U I32c.Dn := by decide +kernel
theorem cyc32d : S0xCycUD s0x_S24 I32d.c I32d.U I32d.Dn := by decide +kernel

theorem shape32c : InstShape I32c 2 {0, 4, 5} {6} := by
  have hv : (I32c.a - I32c.b).val = 3 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s
    all_goals first | omega | decide

theorem shape32d : InstShape I32d 2 {0, 5} {4, 6} := by
  have hv : (I32d.a - I32d.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

/-- ParPair literals for `I32c` (edge `x6 - x4`, corner `x2`). -/
theorem pp32c {x : Fin 7 → ℝ³}
    (g0 : 0 < det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3))
    (g1 : det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) < 0)
    (g2 : det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) < 0) :
    ParPairAt (fun i => x (I32c.c i)) (x 2 - x 3) I32c.a I32c.b := by
  have n1 : det3 (x 6 - x 4) (x 4 - x 2) (x 2 - x 3) = - det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  have n2 : det3 (x 6 - x 4) (x 6 - x 2) (x 2 - x 3) = - det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · change det3 (x 6 - x 4) (x 4 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    rw [n1]; nlinarith
  · change det3 (x 6 - x 4) (x 6 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    rw [n2]; nlinarith
  · exact absurd rfl hj
  · change det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) * det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g2 g0

/-- ParPair literals for `I32d` (edge `x4 - x0`, corner `x2`). -/
theorem pp32d {x : Fin 7 → ℝ³}
    (g0 : 0 < det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3))
    (g1 : det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) < 0)
    (g2 : det3 (x 4 - x 0) (x 5 - x 2) (x 2 - x 3) < 0) :
    ParPairAt (fun i => x (I32d.c i)) (x 2 - x 3) I32d.a I32d.b := by
  have n0 : det3 (x 4 - x 0) (x 0 - x 2) (x 2 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  have n1 : det3 (x 4 - x 0) (x 4 - x 2) (x 2 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; try ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 0) (x 0 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    rw [n0]; nlinarith
  · change det3 (x 4 - x 0) (x 4 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    rw [n1]; nlinarith
  · change det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · exact absurd rfl hj
  · change det3 (x 4 - x 0) (x 5 - x 2) (x 2 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g2 g0

/-! ### (4) frame literals of the new instances -/

section lits
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem lit_g0c (C : Coord x B A s t) (hA1 : A < 1) (ht1 : 1 < t) (hD : 0 < Dv x) :
    0 < det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) := by
  have e : det3 (x 6 - x 4) (x 2 - x 4) (x 2 - x 3) = Dv x * ((1 - A) * t) := by
    rw [det_vb C 6 4 2 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    congr 1; simp [cfx]; ring
  rw [e]; exact mul_pos hD (mul_pos (sub_pos.2 hA1) (by linarith))

theorem lit_g1c (C : Coord x B A s t) (hA1 : A < 1) (ht1 : 1 < t) (hD : 0 < Dv x) :
    det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) < 0 := by
  have e : det3 (x 6 - x 4) (x 0 - x 2) (x 2 - x 3) = -(Dv x * ((1 - A) * t)) := by
    rw [det_vb C 6 4 0 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [cfx]; ring
  rw [e]; exact neg_neg_of_pos (mul_pos hD (mul_pos (sub_pos.2 hA1) (by linarith)))

theorem lit_g2c (C : Coord x B A s t) (hA1 : A < 1) (ht1 : 1 < t) (hD : 0 < Dv x) :
    det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) < 0 := by
  have e : det3 (x 6 - x 4) (x 5 - x 2) (x 2 - x 3) = -(Dv x * ((1 - A) * (t - 1))) := by
    rw [det_vb C 6 4 5 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [cfx]; (try ring); (try simp)
  rw [e]; exact neg_neg_of_pos (mul_pos hD (mul_pos (sub_pos.2 hA1) (by linarith)))

theorem lit_g0d (C : Coord x B A s t) (hA0 : 0 < A) (ht1 : 1 < t) (hD : 0 < Dv x) :
    0 < det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) := by
  have e : det3 (x 4 - x 0) (x 2 - x 0) (x 2 - x 3) = Dv x * (A * t) := by
    rw [det_vb C 4 0 2 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    congr 1; simp [cfx]
  rw [e]; exact mul_pos hD (mul_pos hA0 (by linarith))

theorem lit_g1d (C : Coord x B A s t) (hA0 : 0 < A) (ht1 : 1 < t) (hD : 0 < Dv x) :
    det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) < 0 := by
  have e : det3 (x 4 - x 0) (x 6 - x 2) (x 2 - x 3) = -(Dv x * (A * t)) := by
    rw [det_vb C 4 0 6 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [cfx]
  rw [e]; exact neg_neg_of_pos (mul_pos hD (mul_pos hA0 (by linarith)))

theorem lit_g2d (C : Coord x B A s t) (hA0 : 0 < A) (ht1 : 1 < t) (hD : 0 < Dv x) :
    det3 (x 4 - x 0) (x 5 - x 2) (x 2 - x 3) < 0 := by
  have e : det3 (x 4 - x 0) (x 5 - x 2) (x 2 - x 3) = -(Dv x * (A * (t - 1))) := by
    rw [det_vb C 4 0 5 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [cfx]; ring
  rw [e]; exact neg_neg_of_pos (mul_pos hD (mul_pos hA0 (by linarith)))

end lits

/-! ### (5) The three-instance cover -/

theorem cover32_two {m : ℕ} {S : Fin m → Finset (Fin 7)} {x : Fin 7 → ℝ³} (u : ℝ³)
    (I1 I2 I3 : EdgeInst m 7 S) (s1 : InstShape I1 6 {0, 4, 5} {2})
    (s2 : InstShape I2 2 {0, 4, 5} {6}) (s3 : InstShape I3 2 {0, 5} {4, 6})
    (f06 : 0 < ⟪x 6 - x 0, u⟫) (f46 : 0 < ⟪x 6 - x 4, u⟫) (f56 : 0 < ⟪x 6 - x 5, u⟫)
    (f20 : 0 < ⟪x 2 - x 0, u⟫) (f25 : 0 < ⟪x 2 - x 5, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({I1, I2, I3} : Set (EdgeInst m 7 S)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n26 : ⟪x 2, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 2 6 (by decide) (by rw [inner_sub_left, h]; simp)
  have n24 : ⟪x 2, w⟫ ≠ ⟪x 4, w⟫ := fun h => hne 2 4 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n26 with h | h
  · rcases lt_or_gt_of_ne n24 with h' | h'
    · refine ⟨I3, by simp, depthSepZ_of_shape I3 s3 (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi
        rcases hi with rfl | rfl <;> [exact g _ _ f20; exact g _ _ f25]
      · intro j hj; simp at hj
        rcases hj with rfl | rfl <;> [exact h'; exact h]
    · refine ⟨I2, by simp, depthSepZ_of_shape I2 s2 (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi
        rcases hi with rfl | rfl | rfl <;> [exact g _ _ f20; exact h'; exact g _ _ f25]
      · intro j hj; simp at hj; subst hj; exact h
  · refine ⟨I1, by simp, depthSepZ_of_shape I1 s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi
      rcases hi with rfl | rfl | rfl <;> [exact g _ _ f06; exact g _ _ f46; exact g _ _ f56]
    · intro j hj; simp at hj; subst hj; exact h

/-! ### (6) The closer, frame form -/

/-- **Uniform view-32 closer on the seam**: three instances, no `f62`, no `K1`, no `hQ`. -/
theorem isRupert_seam32_two {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hDv := Dv_pos_free F hs (by linarith) hx3 hD
  have hom := one_sub_sB_pos F C hD hDv
  have f20 := f20_of F C hs hA0 hom h5 h60
  have f25 := f25_of h5 f20
  have f06 := lit_f06 h60
  have f46 := lit_f46 C hB hA1 h60
  have f56 := f56_of_h5_h60 h5 h60
  have fB := lit_fB F C hB
  have fE := lit_fE F C hB
  have g0 := lit_g0 C hA0 hs ht1 hDv
  have g1 := lit_g1 C ht1 hDv
  have g2 := lit_g2 C hA1 ht1 hDv
  have g0c := lit_g0c C hA1 ht1 hDv
  have g1c := lit_g1c C hA1 ht1 hDv
  have g2c := lit_g2c C hA1 ht1 hDv
  have g0d := lit_g0d C hA0 ht1 hDv
  have g1d := lit_g1d C hA0 ht1 hDv
  have g2d := lit_g2d C hA0 ht1 hDv
  obtain ⟨z6, z7, hOne⟩ := tie32_data F
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F (EdgeViewLink.inj_of_fac24 F)
    (u := x 2 - x 3) {4} {6, 7} ?_ ?_ hOne {I32a, I32c, I32d}
    (((Set.finite_singleton _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_singleton] at ht; subst ht; exact fE
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact z6
    · exact z7
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cyc32a
    · exact cyc32c
    · exact cyc32d
  · intro I hI t ht
    have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
        t ∈ ({4} : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 2 - x 3⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr fB
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    have hD' : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
        t ∈ ({6, 7} : Finset (Fin 9)) ∨ ⟪F.N t, x 2 - x 3⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hD' t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact pp32a g0 g1 g2
    · exact pp32c g0c g1c g2c
    · exact pp32d g0d g1d g2d
  · exact cover32_two (x := x) (x 2 - x 3) I32a I32c I32d shape32a shape32c shape32d
      f06 f46 f56 f20 f25

/-! ### (7) x-level, both orientations -/

/-- Positive orientation. -/
theorem isRupert_seam_uniform_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    IsRupert (Finset.univ.image x) :=
  isRupert_seam32_two F hs ht1 hx3 hg hD h60 h5

/-- Negative orientation, by `x ↦ -x`. -/
theorem isRupert_seam_uniform_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : Delta x < 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    IsRupert (Finset.univ.image x) := by
  refine isRupert_neg _ ?_
  let x' : Fin 7 → ℝ³ := fun i => -x i
  have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by
    ext v; simp [x']
  rw [himg]
  have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
  refine isRupert_seam_uniform_pos (facNeg F) hs ht1 ?_ ?_ ?_ ?_ ?_
  · simp only [x']; linear_combination (norm := module) -hx3
  · unfold gdet; rw [hY]; exact hg
  · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
  · simp only [x', i1', i2'] at h5 ⊢; exact h5
  · simp only [x', i1', i2'] at h60 ⊢; exact h60

/-- **Uniform seam closer** (x-level, both orientations): on `gdet x = 0` with `0 < s`, `1 < t`,
`h5`, `h60`, view `x 2 - x 3` closes; no K1, no `hQ`, no `s > 1`, no `c >= r`, no case rows. -/
theorem isRupert_seam_uniform {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    IsRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne (Minimality.SeamGeView32.Delta_ne' F) with hneg | hpos
  · exact isRupert_seam_uniform_neg F hs ht1 hx3 hg hneg h5 h60
  · exact isRupert_seam_uniform_pos F hs ht1 hx3 hg hpos h5 h60

/-! ### Satisfiability of the frame-level literals (exact shape `x7` of `SeamView32Frame`; `x7 1` is a
placeholder, so this is the algebraic part only, not an `S0xFac`) -/

theorem sat398 :
    ⟪x7 5, x7 3 - x7 2⟫ = ⟪x7 0, x7 3 - x7 2⟫ ∧ ⟪x7 6, x7 3 - x7 2⟫ < ⟪x7 0, x7 3 - x7 2⟫ ∧
    0 < ⟪x7 2 - x7 0, x7 2 - x7 3⟫ ∧ 0 < ⟪x7 2 - x7 5, x7 2 - x7 3⟫ ∧
    (0 < det3 (x7 6 - x7 4) (x7 2 - x7 4) (x7 2 - x7 3) ∧
      det3 (x7 6 - x7 4) (x7 0 - x7 2) (x7 2 - x7 3) < 0 ∧
      det3 (x7 6 - x7 4) (x7 5 - x7 2) (x7 2 - x7 3) < 0) ∧
    (0 < det3 (x7 4 - x7 0) (x7 2 - x7 0) (x7 2 - x7 3) ∧
      det3 (x7 4 - x7 0) (x7 6 - x7 2) (x7 2 - x7 3) < 0 ∧
      det3 (x7 4 - x7 0) (x7 5 - x7 2) (x7 2 - x7 3) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · simp only [x7, Minimality.EdgeTieBridge.SeamInst.inner3, det3_expand, PiLp.sub_apply]
    norm_num

end Minimality.SeamUniform
