module

public import Minimality.G10Core5
public import Minimality.ChainTails9
public import Minimality.G10DUWire
public import Minimality.BoxV012
public import Minimality.ViewP
public import Minimality.Sym24Transport
public import Minimality.ChainTails16
public import Minimality.EdgeOrient24
public import Minimality.ChainTails19

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G12Dichotomy: formalization of Carbon A391 (hand), secs. 1 and 3.

* Sec. A: `pi24` transport of the 236-circle data (`w7`, `zt`, `t4`, `t6`, `tstar`).  `tmax x = max (t2 x) (t8 x)`
  is the mirror of `tstar`: `tstar (x o pi24) = o3 - tmax x`.
* Sec. B: `rupert_of_z05` (the cell core of `G10Core4.cell_core_rupert` with `z0 < z5` as hypothesis) and its mirror
  `case1_rupert` (A391 Case 1, strict `z0 < z4` at `tmax`): `patII7w_false_gen` at `x o pi24`.
* Sec. C: `[ID-D4-O3-BOXL1]` (`d4_o3_pos`) and the affine consequence `d4_neg_of_affine`.
* Sec. D: the G12 dichotomy `g12_branch` from six named remainder Props, and the two G12 pieces from it.

Scratch file (module).
-/

namespace Minimality.G12Dichotomy

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2 Minimality.G10Core3
  Minimality.G10Core4 Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3
  Minimality.ChainTails6 Minimality.ChainTails9 Minimality.ChainTails19 Minimality.G13CornerProof
  Minimality.BoxV012Proof Minimality.G13Assembly2

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### A. `pi24` transport of the 236 circle -/

/-! ### B. Case 1: the mirror self-dot instance -/

/-! ### C. `[ID-D4-O3-BOXL1]` and the affine consequence -/

/-! ### D. The G12 dichotomy and the two G12 pieces -/

/-- The common context of the `BoxL1 /\ BoxR2` branch of `ChainTailG12_12a_rem6` / `_12b_rem4`. -/
def G12Ctx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ) : Prop :=
  CoreRestDomain x F s τ ∧ ¬ Minimality.T24.Z0.FacetCellF (sym24 F) ∧ BoxL1 x F ∧ BoxR2 x F

end Minimality.G12Dichotomy
