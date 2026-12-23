/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.HeadMirrorMid
public import Minimality.TailR0Cells
public import Minimality.GenQuad

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadDiagW

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.ChamberAssembly Minimality.TailR0Cells
  Minimality.T24.ResidueRows Minimality.TailK2Wire Minimality.TailSplit Minimality.TailWire
  Minimality.H24K.SAT Minimality.TailK2Close Minimality.RimCell
  Minimality.T24.TailCerts

/-! ### 1. A306 Lemma 1: Exact shape bounds on `c ≥ 1, e ≥ 1` -/

/-! ### 2. Diagonal frame covector helpers -/

/-! ### 3. A303 Theorem 1: `R(c04625)` and Stieltjes 126-down diagonal closer -/

/-! ### 4. Stieltjes 126-down and `c04625` diagonal closer -/

def c04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem c04625_inj : Function.Injective c04625 := by decide
theorem cyc04625 : S0xCycUD s0x_S24 c04625 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide

/-! ### 5. A306 Metric-free depth chain at `w = (±ε, 1, -1)` and diagonal closers -/

def c0164 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
theorem c0164_inj : Function.Injective c0164 := by decide

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem c0125_inj : Function.Injective c0125 := by decide

def c01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem c01635_inj : Function.Injective c01635 := by decide

def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c01234_inj : Function.Injective c01234 := by decide
theorem cyc01234 : S0xCycUD s0x_S24 c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

end Minimality.HeadDiagW
