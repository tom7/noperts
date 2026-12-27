module

public import Minimality.FootView126
public import Minimality.FootView025
public import Minimality.FootView012b
public import Minimality.Type24ChamberAssembly
public import Minimality.Type24CornerOpen

/-!
# Type 24: the box `L1` of the view `V012`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025

namespace Minimality.ChainAssembly

/-- Closed box `cl(L1)`: `n_4 · V ≤ 0 ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ ⟪F.N 7, V012 x⟫ ≤ 0

end Minimality.ChainAssembly
