/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import MathlibSubset
public import Minimality.TailClassALits
public import Minimality.TailK1aZ16Base
public import Minimality.TailK2Closed

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadDiagW

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.ChamberAssembly
  Minimality.T24.ResidueRows Minimality.TailK2Wire Minimality.TailSplit Minimality.TailWire
  Minimality.H24K.SAT Minimality.TailK2Close Minimality.RimCell
  Minimality.T24.TailCerts

/-! ### 1. A306 Lemma 1: Exact shape bounds on `c ≥ 1, e ≥ 1` -/

/-! ### 2. Diagonal frame covector helpers -/

/-! ### 3. A303 Theorem 1: `R(c04625)` and Stieltjes 126-down diagonal closer -/

/-! ### 4. Stieltjes 126-down and `c04625` diagonal closer -/

/-! ### 5. A306 Metric-free depth chain at `w = (±ε, 1, -1)` and diagonal closers -/

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]

end Minimality.HeadDiagW
