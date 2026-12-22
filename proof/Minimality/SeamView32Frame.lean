module

public import Minimality.SeamView32
public import Minimality.SeamGeBase
public import Minimality.SeamRoute9
public import Minimality.FaceTieBridge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamView32Frame

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.Seam337 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32

/-- orientation of the seam basis `v1 = x3 - x2`, `v2 = x0 - x6`, `v3 = x5 - x0`. -/
noncomputable def Dv (x : Fin 7 → ℝ³) : ℝ := det3 (x 3 - x 2) (x 0 - x 6) (x 5 - x 0)

theorem det_vb {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) (a b c d e f : Fin 7)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hd : d ≠ 1) (he : e ≠ 1) (hf : f ≠ 1) :
    det3 (x a - x b) (x c - x d) (x e - x f) = Dv x *
      ((cfx B A s t a 0 - cfx B A s t b 0) * ((cfx B A s t c 1 - cfx B A s t d 1) *
          (cfx B A s t e 2 - cfx B A s t f 2) - (cfx B A s t c 2 - cfx B A s t d 2) *
          (cfx B A s t e 1 - cfx B A s t f 1))
      - (cfx B A s t a 1 - cfx B A s t b 1) * ((cfx B A s t c 0 - cfx B A s t d 0) *
          (cfx B A s t e 2 - cfx B A s t f 2) - (cfx B A s t c 2 - cfx B A s t d 2) *
          (cfx B A s t e 0 - cfx B A s t f 0))
      + (cfx B A s t a 2 - cfx B A s t b 2) * ((cfx B A s t c 0 - cfx B A s t d 0) *
          (cfx B A s t e 1 - cfx B A s t f 1) - (cfx B A s t c 1 - cfx B A s t d 1) *
          (cfx B A s t e 0 - cfx B A s t f 0))) := by
  rw [C.diff a b ha hb, C.diff c d hc hd, C.diff e f he hf]
  simp only [Fin.sum_univ_three]
  have := Minimality.SeamRoute2.det3_comb (vb x 0) (vb x 1) (vb x 2)
    (fun i => cfx B A s t a i - cfx B A s t b i) (fun i => cfx B A s t c i - cfx B A s t d i)
    (fun i => cfx B A s t e i - cfx B A s t f i)
  have h' : det3 (vb x 0) (vb x 1) (vb x 2) = Dv x := by
    rfl
  rw [h'] at this
  exact this

section lits
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem lit_g0 (C : Coord x B A s t) (hA : 0 < A) (hs : 0 < s) (ht1 : 1 < t) (hD : 0 < Dv x) :
    0 < det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) := by
  rw [det_vb C 5 2 6 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [cfx]
  have : 0 < s * A := mul_pos hs hA
  have h : 0 < t + s * A - 1 := by linarith
  have := mul_pos hD h
  nlinarith

theorem lit_g1 (C : Coord x B A s t) (ht1 : 1 < t) (hD : 0 < Dv x) :
    det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) < 0 := by
  rw [det_vb C 5 2 0 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [cfx]
  nlinarith [mul_pos hD (sub_pos.2 ht1)]

theorem lit_g2 (C : Coord x B A s t) (hA1 : A < 1) (ht1 : 1 < t) (hD : 0 < Dv x) :
    det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) < 0 := by
  rw [det_vb C 5 2 4 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [cfx]
  nlinarith [mul_pos hD (mul_pos (sub_pos.2 ht1) (sub_pos.2 hA1))]

/-- facet 1 up at `u = x2 - x3` (only `B > 0`). -/
theorem lit_fB (F : S0xFac 9 s0x_S24 x) (C : Coord x B A s t) (hB : 0 < B) :
    0 < ⟪F.N 1, x 2 - x 3⟫ := by
  have e : ⟪F.N 1, x 4 - x 0⟫ = B * ⟪F.N 1, x 3 - x 2⟫ - A * ⟪F.N 1, x 0 - x 6⟫ := by
    rw [C.h4, inner_sub_right, inner_smul_right, inner_smul_right]
  have z : ⟪F.N 1, x 0 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
  have n : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  rw [z, mul_zero, sub_zero] at e
  have : ⟪F.N 1, x 3 - x 2⟫ < 0 := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hB.le h]
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right]; linarith

/-- facet 4 edge-on at `u = x2 - x3` (`B > 0`; this is `g = 0` read on the seam). -/
theorem lit_fE (F : S0xFac 9 s0x_S24 x) (C : Coord x B A s t) (hB : 0 < B) :
    ⟪F.N 4, x 2 - x 3⟫ = 0 := by
  have e : ⟪F.N 4, x 4 - x 0⟫ = B * ⟪F.N 4, x 3 - x 2⟫ - A * ⟪F.N 4, x 0 - x 6⟫ := by
    rw [C.h4, inner_sub_right, inner_smul_right, inner_smul_right]
  have z : ⟪F.N 4, x 0 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring
  have n : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  rw [z, mul_zero, sub_zero, n] at e
  have : ⟪F.N 4, x 3 - x 2⟫ = 0 := by
    rcases mul_eq_zero.1 e.symm with h | h
    · exact absurd h hB.ne'
    · exact h
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right, this]; simp

/-- `F06`: `z0 < z6` at `u = x2 - x3`; this is `h60`. -/
theorem lit_f06 (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    0 < ⟪x 6 - x 0, x 2 - x 3⟫ := by
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right, inner_sub_left]; linarith

/-- `F46`: `z4 < z6` at `u = x2 - x3`; `z6 - z4 = B |x3-x2|^2 + (1 - A) G(v1,v2)`. -/
theorem lit_f46 (C : Coord x B A s t) (hB : 0 < B) (hA1 : A < 1)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    0 < ⟪x 6 - x 4, x 2 - x 3⟫ := by
  have g12 : 0 < gm x 0 1 := r_h60 C h60
  have e : ⟪x 6 - x 4, x 2 - x 3⟫ = B * gm x 0 0 + (1 - A) * gm x 0 1 := by
    rw [C.ip 6 4 2 3 (by decide) (by decide) (by decide) (by decide)]; gev
  have g00 : 0 ≤ gm x 0 0 := real_inner_self_nonneg
  rw [e]
  nlinarith [mul_nonneg hB.le g00, mul_pos (sub_pos.2 hA1) g12]

end lits

/-! ### Satisfiability of the algebraic part -/

noncomputable def x7 : Fin 7 → ℝ³ :=
  ![!₂[0, 0, 0], !₂[3, 3, 3], !₂[-21/16, -5/8, 2 - 0], !₂[-5/16, -5/8, 2], !₂[-1/4, -1/2, 0],
    !₂[0, 0, 1], !₂[-1, -1, 0]]

end Minimality.SeamView32Frame
