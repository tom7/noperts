/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibSubset
public import Minimality.Type24CollarA2
public import Minimality.Type24TailHinge

@[expose] public section

/-!
# Collar i = 2, cell `a3 > 1`: the sign facts of Claim A2 derived (OB1-LEVEL-WALLS sec. 23)

`collar_i2_a3gt1_core`: frame Z, named-fact literals + rows `G, FD, J, K46 >= 0` + `PK >= 0`
(`PK = (a3-1) k(n) = PhiA`) + class row `<x6-x2, x3-x2>_G <= 0` give `False`.  Derives `t > 1`, `a2 > 1`,
`D > 0`, `NG > 0`, `f3 > 0` from the identities I1, I2, I5, I6, I7; closing identity `closeC` (C).  Strictness:
the term `(a3-1)(t-1) Z2 D |x3-x2|^2` of (C) is strictly positive (G PD, `a3 > 1`).
`collar_i2_a3gt1_tree`: the same on `S0xFac 9 s0x_S24 x` (frame `frameY x 0 4 5 6`); the facet signs, `PhiA`
and the class row `rowL1_note x 1 0 2 6 2 0` are converted; the four pivot rows are carried in frame Z.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.T24.CollarA2S

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1 Minimality.T24.CollarI2 Minimality.T24.CollarA2 Fz

theorem I1 (p : Fz) : (p.t - 1) * (p.t * (1 - p.a1 - p.a3) + p.a2 * (p.s - 1)) =
    p.t * p.f1 + (p.t - p.a2) * (p.s + p.t - 1) := by
  simp only [Fz.f1]; ring

theorem I2 (p : Fz) : (p.s + p.t - 1) * (p.a2 - 1) =
    p.t * p.f1 + (p.t - 1) * (p.t * (p.a1 + p.a3) + (1 - p.s) * (p.a2 - 1)) := by
  simp only [Fz.f1]; ring

/-! ### Bridge to the tree -/

section Bridge

theorem sub_emb_g {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) (i j : Fin n) :
    x i - x j = emb (frameE x v p q r) (frameY x v p q r i - frameY x v p q r j) := by
  have hi := frame_eq x v p q r hE i
  have hj := frame_eq x v p q r hE j
  simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub] at hi hj ⊢
  rw [hi, hj]; abel

theorem det3_g {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (a b c d e f : Fin n) :
    det3 (x a - x b) (x c - x d) (x e - x f) = (frameE x v p q r).det *
      (Matrix.of ![frameY x v p q r a - frameY x v p q r b, frameY x v p q r c - frameY x v p q r d,
        frameY x v p q r e - frameY x v p q r f]).det := by
  rw [sub_emb_g x v p q r hE a b, sub_emb_g x v p q r hE c d, sub_emb_g x v p q r hE e f, det3_emb]

theorem inner_g {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (a b c d : Fin n) :
    ⟪x a - x b, x c - x d⟫ = ipG (frameGram x v p q r)
      (frameY x v p q r a - frameY x v p q r b) (frameY x v p q r c - frameY x v p q r d) := by
  rw [sub_emb_g x v p q r hE a b, sub_emb_g x v p q r hE c d]
  simp only [ipG, frameGram_eq, Matrix.mul_apply, Matrix.transpose_apply, emb, PiLp.inner_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem frameY_v {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) : frameY x v p q r v = 0 := by
  ext c; simp [frameY, Matrix.mulVec_zero]

end Bridge

end Minimality.T24.CollarA2S
