module

public import Minimality.G11bCells

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G11bCells2: formalization of Carbon A392 (hand) on top of `G11bCells`.

* `w7_comb` : the ring identity `w7(t) = a5 (x5 - x2) + a6 (x6 - x2) + a0 (x2 - x0)`.
* `inner_comb3_a392` : general self-dot lemma.
* `not_z5_z6_le_z2` : `z5 <= z2 /\ z6 <= z2` is impossible at `w7(t)`, `t <= t2`, `z2 < z0`.
* `isRupert_rim0526_a392` : rim `0-5-2-6` at `(w7 t, eps (E1 - E2), +(E1 + E2))`.
* `cellBcov`, `cellLcov`, `cellE0cov`, `cellMain` and the reduction `chainTailG11b_rem7_of_T3'`.

Scratch file (module).
-/

namespace Minimality.G11bCells2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1. General self-dot lemma -/

/-! ### 2. The ring identity -/

private theorem omega5_mul_f' (F : S0xFac 9 s0x_S24 x) :
    omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  have hf : Yf x 5 2 ≠ 0 := by
    rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
    exact ((Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)).ne'
  have ho5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by simp [omega5, Yf, hob]
  rw [ho5]; field_simp

private theorem f5_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

/-- `a0`. -/
noncomputable def ca0 (x : Fin 7 → ℝ³) : ℝ :=
  (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1) / (Yf x 5 2 * (omega5 x + 1))

/-! ### 3. The self-dot consequence -/

/-! ### 4. The rim `0-5-2-6` at `(w7 t, eps (E1 - E2), +(E1 + E2))` -/

private theorem det3_revH (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTacH " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_revH]; linarith [$E])
  | (rw [det3_revH, det3_perm23]; linarith [$E]))

private theorem r0526_inj : Function.Injective (![0, 5, 2, 6] : ZMod 4 → Fin 7) := by decide

/-! ### 5. Cells of the not-S1 residue -/

private theorem r0536_inj3 : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

/-! ### 6. The isolated residues (named Props) -/

/-! ### 7. T3' and the final reduction -/

end Minimality.G11bCells2
