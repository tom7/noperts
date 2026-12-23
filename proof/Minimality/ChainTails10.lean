module

public import Minimality.ChainTails5

/-!
# ChainTails10 — Narrowing `ChainTailG11b_rem5` to `ChainTailG11b_rem6` (`HT244`)

1. `LC012BoxL2Fail`: the 3 `LC012Fail` disjuncts compatible with `BoxL2 x F`
   (`0-2-6-3-5`, `0-2-6-3-4`, `0-2-6-4-3-5`), forcing `⟪F.N 4, V012 x⟫ < 0`,
   `0 < ⟪F.N 6, V012 x⟫`, and `⟪F.N 3, V012 x⟫ < 0 ∨ ⟪F.N 8, V012 x⟫ < 0`.
2. `g0a_boxL2_facings`: derives `LC012Tie x F ∨ LC012BoxL2Fail x F` from
   `BoxL2 x F` and `LC012Fail x F ∨ LC012Tie x F`.
3. `LC025Down7Fail`: the 3 `LC025Fail` disjuncts compatible with `⟪F.N 7, V025 x⟫ < 0`
   (`#9: 0-2-6-3-5`, `#11: 0-2-6-3-4`, `#14: 0-2-6-4-3-5`), forcing `0 < ⟪F.N 4, V025 x⟫`,
   `⟪F.N 6, V025 x⟫ < 0`, and `0 < ⟪F.N 3, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫`.
4. `g0c_v025_down7_rims`: derives `LC025Tie x F ∨ LC025Down7Fail x F` from
   `CoreRestDomain x F s t`, `0 < ⟪F.N 1, V025 x⟫`, `0 < ⟪F.N 5, V025 x⟫`, and `⟪F.N 7, V025 x⟫ < 0`.
5. `id_v5_rim6_ineq` / `id_v4_rim6_ineq`: `A328 [ID-V5] / [ID-V4]` negative-sum
   consequences when `0 < ⟪F.N 3, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫`.
6. `ChainTailG11b_rem6`, `chainTailG11b_rem5_of_rem6`, and `coreRest_of_tails10`.
-/

namespace Minimality.ChainTails10

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
open Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5

/-- The 3 `LC012Fail` disjuncts compatible with `BoxL2 x F` (`⟪F.N 4, V012 x⟫ ≤ 0 ∧ 0 < ⟪F.N 7, V012 x⟫`):
`(m12) 0-2-6-3-5`, `(m13) 0-2-6-3-4`, and `(m28) 0-2-6-4-3-5`. -/
@[expose] public def LC012BoxL2Fail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h012 x
  let V := V012 x
  -- (m12) 0-2-6-3-5: (2, 6, 3, 5)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 5 ∧ h 2 < h 5) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 5 < h 3 ∧ h 5 < h 2))) ∨
  -- (m13) 0-2-6-3-4: (2, 6, 3, 4)
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2))) ∨
  -- (m28) 0-2-6-4-3-5: reverse of (2, 5, 3, 4, 6)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
     ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
     ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5))))

/-- The 3 `LC025Fail` disjuncts compatible with `⟪F.N 7, V025 x⟫ < 0`:
`#9 (0-2-6-3-5)`, `#11 (0-2-6-3-4)`, and `#14 (0-2-6-4-3-5)`. -/
@[expose] public def LC025Down7Fail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h025 x
  let V := V025 x
  -- #9: 0-2-6-3-5 (U,U,D,D,U)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025 (h 2) (h 6) (h 3) (h 5)) ∨
  -- #11: 0-2-6-3-4 (D,U,D,D,U)
  (⟪F.N 3, V⟫ < 0 ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    AltQuad025 (h 2) (h 6) (h 3) (h 4)) ∨
  -- #14: 0-2-6-4-3-5 (U,U,D,D,D)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    (AltQuad025 (h 2) (h 6) (h 4) (h 5) ∨ AltQuad025 (h 2) (h 4) (h 3) (h 5) ∨
     AltQuad025 (h 2) (h 6) (h 3) (h 5) ∨ AltQuad025 (h 6) (h 4) (h 3) (h 5) ∨
     AltQuad025 (h 2) (h 6) (h 4) (h 3)))

end Minimality.ChainTails10
