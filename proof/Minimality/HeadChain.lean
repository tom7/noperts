module

public import Minimality.HeadAltitude

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# s610: head closers R78 and R76 (REPORT607 / A295 Lemma A, Lemma B)

`R78`: view `u0 = x3 - x6`, rim `c01234 = (0,1,2,3,4)`, `U = {0,3,6}`, `Dn = {1,4,5,7,8}`, needs `Yf x 3 2 ≤ 1`
(`= b3 (x ∘ pi24) ≤ 1`).  `R76`: view `u0 = x3 - x2`, rim `(0,1,6,3,5)`, `U = {1,3,8}`,
`Dn = {0,2,5,6,7}`, needs `Yf x 3 1 ≤ 1` (`= b3 x ≤ 1`).  No `Facts` / `s`, `t` needed.
-/

namespace Minimality.HeadChain

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.LexCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.TailR0Walls
  Minimality.HeadAltitude

variable {x : Fin 7 → ℝ³}

/-! ### 1. Lemma B: monotone-chain robust unimodality of a 5-cycle -/

/-! ### 2. Incidence sign lemmas -/

theorem ip_neg (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∉ s0x_S24 t)
    (hj : j ∈ s0x_S24 t) : ⟪F.N t, x i - x j⟫ < 0 := by
  rw [F.inner_sub, F.zero t j hj]; linarith [F.neg t i hi]

theorem ip_pos (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {i j : Fin 7} (hi : i ∈ s0x_S24 t)
    (hj : j ∉ s0x_S24 t) : 0 < ⟪F.N t, x i - x j⟫ := by
  rw [F.inner_sub, F.zero t i hi]; linarith [F.neg t j hj]

/-! ### 3. R78 -/

/-! ### 4. R76 (mirror) -/

end Minimality.HeadChain
