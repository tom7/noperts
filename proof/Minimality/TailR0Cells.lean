/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.RimCellClosed
public import Minimality.TailLam2Split
public import Minimality.TailClassALits
public import Minimality.TailK1cTies
public import Minimality.TailR0Wedge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailR0Cells

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner

/-! ### 1. Shared frame & injectivity helpers -/

theorem inj_of_fac24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have hsep : ∀ a b : Fin 7, a ≠ b →
      ∃ t : Fin 9, (a ∈ s0x_S24 t ∧ b ∉ s0x_S24 t) ∨ (b ∈ s0x_S24 t ∧ a ∉ s0x_S24 t) := by
    decide
  obtain ⟨t, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ := hsep i j hne
  · have := F.zero t i ha; have := F.neg t j hb; rw [hij] at *; linarith
  · have := F.zero t j hb; have := F.neg t i ha; rw [hij] at *; linarith

theorem emb_frameE_eq {x : Fin 7 → ℝ³} (v : Fin 3 → ℝ) :
    emb (frameE x 1 0 2 6) v =
      v 0 • (x 0 - x 1) + v 1 • (x 2 - x 1) + v 2 • (x 6 - x 1) := by
  ext i
  simp [emb_apply, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-! ### 2. Instance I2 (`c0264`, `U = {2, 3, 7, 8}`, `Dn = {0, 4, 5}`, `rA = (p, W, 0)`) -/

def cI2 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

noncomputable def rA_Y (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  ![Yf x 3 0, Yf x 3 1 + Yf x 3 2 - 1, 0]

noncomputable def rA (x : Fin 7 → ℝ³) : ℝ³ :=
  emb (frameE x 1 0 2 6) (rA_Y x)

theorem fac_eval_Yf {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE i
  have h := congrArg (fun v => ⟪F.N t, v⟫) hi
  rw [emb_frameE_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub, F.inner_sub] at h
  exact h

/-! ### 3. Instance I1 (`c0536`, `U = {1, 2, 6, 7}`, `Dn = {3, 4, 8}`) -/

def cI1 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

/-! ### 4. Instance I3 (`c02164`, `U = {2, 3, 5, 8}`, `Dn = {0, 1, 4}`) -/

/-! ### 5. Instance I4 (`c01234`, `U = {0, 3, 6}`, `Dn = {1, 4, 5, 7, 8}`) -/

end Minimality.TailR0Cells
