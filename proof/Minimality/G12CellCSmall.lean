module

public import MathlibSubset
public import Minimality.G11bCells
public import Minimality.G13Corner6

@[expose] public section

/-!
# G12CellCSmall: shrinking `G12CellC_split` (A405 `[C2-N2-POS]`, `[C2-CS-5RIM]`, `[THEOREM-LAM1-LT1]`)
-/

namespace Minimality.G12CellCSmall

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells
  Minimality.ChainTails13 Minimality.G13Assembly2 Minimality.TailR0Cells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal
open Minimality.RimBridge24


/-! ### Frame decomposition -/

/-! ### Real-number cores -/

/-! ### Gram facts -/

theorem gm10 (x : Fin 7 → ℝ³) : Gm x 1 0 = ⟪x 2 - x 1, x 0 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]

/-! ### (i) `[C2-N2-POS]` -/

/-! ### (ii) `[C2-CS-5RIM]` -/

/-! ### (iii) `[THEOREM-LAM1-LT1]` -/

/-! ### The smaller C2 facts -/

/-! ### The smaller split -/

end Minimality.G12CellCSmall
