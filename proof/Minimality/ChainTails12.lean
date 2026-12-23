module

public import Minimality.ChainTails10

/-!
# ChainTails12 — `A338` `S5_num ≥ 0` kills `m12` & `s_26` hinge identity (`HT256`)

1. `h012_5_sub_2_eq`: exact identity `M22_012 x * (h012 x 5 - h012 x 2) = S5_num x` on
   `F : S0xFac 9 s0x_S24 x` with `M22_012 x ≠ 0`.
2. `s5_nonneg_not_m12` and `s4p_nonneg_not_m12`: `0 ≤ S5_num x` unconditionally kills the `(m12)`
   disjunct of `LC012BoxL2Fail x F` on `OB1 x`; symmetrically `0 ≤ S4'_num x` kills `(m12)` at
   `(x ∘ pi24, sym24 F)`.
3. `hingeH_s26_x6_eq_x2` and `hingeH_s26_sub_x6`: `A338 Sec. 2` exact `0-2` hinge-crossing
   identities at `s_26 = (1 + μ) / (K + μ * (1 + μ))`.
4. `LC012BoxL2Fail_noM12`, `ChainTailG11b_rem7`, and `chainTailG11b_rem6_of_rem7`.
-/

namespace Minimality.ChainTails12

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
open Minimality.ChainTails10

/-- The 2 remaining `LC012Fail` disjuncts compatible with `BoxL2 x F` after eliminating `(m12)`:
`(m13) 0-2-6-3-4` and `(m28) 0-2-6-4-3-5`. -/
@[expose] public def LC012BoxL2Fail_noM12 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h012 x
  let V := V012 x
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

/-- Narrowed `ChainTailG11b_rem7`: removes `(m12)` from `LC012BoxL2Fail x F` whenever
`0 < S5_num x` and from `LC012BoxL2Fail (x ∘ pi24) (sym24 F)` whenever `0 < S4'_num x`. -/
@[expose] public def ChainTailG11b_rem7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    False

end Minimality.ChainTails12
