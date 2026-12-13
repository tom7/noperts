module

public import Minimality.ChainTails9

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
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
open Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5
open Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails9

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

/-- On `BoxL2 x F`, `LC012Fail x F ∨ LC012Tie x F` narrows to `LC012Tie x F ∨ LC012BoxL2Fail x F`. -/
public theorem g0a_boxL2_facings {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hL2 : BoxL2 x F) (h012 : LC012Fail x F ∨ LC012Tie x F) :
    LC012Tie x F ∨ LC012BoxL2Fail x F := by
  rcases h012 with hFail | hTie
  · rw [lc012Fail_iff x F] at hFail
    rcases hFail with h | h | h | h | h | h | h | h
    · exact False.elim (not_lt.mpr hL2.1 h.2.1)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact False.elim (not_lt.mpr hL2.1 h.2.1)
    · exact False.elim (lt_asymm hL2.2 h.2.2.2.1)
    · exact False.elim (lt_asymm hL2.2 h.2.2.2.1)
    · exact False.elim (not_lt.mpr hL2.1 h.2.1)
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl hTie

/-- Every `LC012BoxL2Fail x F` satisfies `⟪F.N 4, V012 x⟫ < 0`, `0 < ⟪F.N 6, V012 x⟫`,
and `⟪F.N 3, V012 x⟫ < 0 ∨ ⟪F.N 8, V012 x⟫ < 0`. -/
public theorem lc012BoxL2Fail_facings {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : LC012BoxL2Fail x F) :
    ⟪F.N 4, V012 x⟫ < 0 ∧ 0 < ⟪F.N 6, V012 x⟫ ∧
      (⟪F.N 3, V012 x⟫ < 0 ∨ ⟪F.N 8, V012 x⟫ < 0) := by
  rcases h with h12 | h13 | h28
  · exact ⟨h12.2.1, h12.2.2.1, Or.inl h12.1⟩
  · exact ⟨h13.2.1, h13.2.2.1, Or.inr h13.2.2.2.2.1⟩
  · exact ⟨h28.2.1, h28.2.2.1, Or.inl h28.1⟩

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

/-- From `CoreRestDomain`, `0 < ⟪F.N 1, V025 x⟫`, `0 < ⟪F.N 5, V025 x⟫`, and `⟪F.N 7, V025 x⟫ < 0`,
`G0c_lc025_or_fail` forces `LC025Tie x F ∨ LC025Down7Fail x F`. -/
public theorem g0c_v025_down7_rims {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫) (hf7 : ⟪F.N 7, V025 x⟫ < 0) :
    LC025Tie x F ∨ LC025Down7Fail x F := by
  rcases G0c_lc025_or_fail hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      hCR.2.1.1.2.1 hf1 hf5 with hL | hLex | hFail | hTie
  · exact False.elim (hCR.2.2.1 hL)
  · exact False.elim (hCR.2.1.1.2.2.2.1 hLex)
  · rcases hFail with h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h7
    · exact False.elim (lt_asymm hf7 h8.2.2.2.1)
    · exact Or.inr (Or.inl h9)
    · exact False.elim (lt_asymm hf7 h10.2.2.2.1)
    · exact Or.inr (Or.inr (Or.inl h11))
    · exact False.elim (lt_asymm hf7 h12.2.2.2.1)
    · exact False.elim (lt_asymm hf7 h13.2.2.2.1)
    · exact Or.inr (Or.inr (Or.inr h14))
    · exact False.elim (lt_asymm hf7 h15.2.2.2.1)
    · exact False.elim (lt_asymm hf7 h7.2.2.2.1)
  · exact Or.inl hTie

/-- Every `LC025Down7Fail x F` has `0 < ⟪F.N 4, V025 x⟫`, `⟪F.N 6, V025 x⟫ < 0`,
and `0 < ⟪F.N 3, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫`. -/
public theorem lc025Down7Fail_facings {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : LC025Down7Fail x F) :
    0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧
      (0 < ⟪F.N 3, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫) := by
  rcases h with h9 | h11 | h14
  · exact ⟨h9.2.1, h9.2.2.1, Or.inl h9.1⟩
  · exact ⟨h11.2.1, h11.2.2.1, Or.inr h11.2.2.2.2.1⟩
  · exact ⟨h14.2.1, h14.2.2.1, Or.inl h14.1⟩

/-- **`[A328 ID-V5]` rim-6 consequence:** when `0 < ⟪F.N 3, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫`,
the corresponding `ID-V5` right-hand side is strictly negative. -/
public theorem id_v5_rim6_ineq {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hf : Yf x 5 2 ≠ 0) (hpos : 0 < ⟪F.N 3, V025 x⟫ ∨ 0 < ⟪F.N 8, V025 x⟫) :
    ((Yf x 5 0 + Yf x 5 1 - 1) * ⟪F.N 3, V012 x⟫ +
      Yf x 5 2 * (⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫) * delta012 x +
      Yf x 5 2 * (A025 x + B025 x) * ⟪F.N 3, x 6 - x 1⟫ < 0) ∨
    ((Yf x 5 0 + Yf x 5 1 - 1) * ⟪F.N 8, V012 x⟫ +
      Yf x 5 2 * (⟪F.N 8, x 0 - x 1⟫ - ⟪F.N 8, x 2 - x 1⟫) * delta012 x +
      Yf x 5 2 * (A025 x + B025 x) * ⟪F.N 8, x 6 - x 1⟫ < 0) := by
  rcases hpos with h3 | h8
  · exact Or.inl (by rw [← id_v5 (F.N 3) hf]; linarith)
  · exact Or.inr (by rw [← id_v5 (F.N 8) hf]; linarith)

/-- **`[A328 ID-V4]` rim-6 consequence:** `pi24` mirror of `id_v5_rim6_ineq`. -/
public theorem id_v4_rim6_ineq {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hf' : Yf (x ∘ pi24) 5 2 ≠ 0)
    (hpos : 0 < ⟪(sym24 F).N 3, V025 (x ∘ pi24)⟫ ∨ 0 < ⟪(sym24 F).N 8, V025 (x ∘ pi24)⟫) :
    ((Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) * ⟪(sym24 F).N 3, V012 (x ∘ pi24)⟫ +
      Yf (x ∘ pi24) 5 2 * (⟪(sym24 F).N 3, x 0 - x 1⟫ - ⟪(sym24 F).N 3, x 6 - x 1⟫) * delta012 (x ∘ pi24) +
      Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) + B025 (x ∘ pi24)) * ⟪(sym24 F).N 3, x 2 - x 1⟫ < 0) ∨
    ((Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) * ⟪(sym24 F).N 8, V012 (x ∘ pi24)⟫ +
      Yf (x ∘ pi24) 5 2 * (⟪(sym24 F).N 8, x 0 - x 1⟫ - ⟪(sym24 F).N 8, x 6 - x 1⟫) * delta012 (x ∘ pi24) +
      Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) + B025 (x ∘ pi24)) * ⟪(sym24 F).N 8, x 2 - x 1⟫ < 0) := by
  rcases hpos with h3 | h8
  · exact Or.inl (by rw [← id_v4 ((sym24 F).N 3) hf']; linarith)
  · exact Or.inr (by rw [← id_v4 ((sym24 F).N 8) hf']; linarith)

/-- Narrowed `ChainTailG11b_rem5`: replaces `LC012Fail` by `LC012BoxL2Fail` (`m12, m13, m28`)
on `BoxL2` (and `pi24` mirror on `BoxR2`), and exposes `LC025Tie ∨ (0 < n4.V025 ∧ n6.V025 < 0 ∧ LC025Down7Fail)`
(`#9, #11, #14`) on both `V025` and `V025 (x ∘ pi24)` branches. -/
@[expose] public def ChainTailG11b_rem6 : Prop :=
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
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    False

public theorem chainTailG11b_rem5_of_rem6 (h11b : ChainTailG11b_rem6) :
    ChainTailG11b_rem5 := by
  intro x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj
  have h012_n := g0a_boxL2_facings hL2 h012
  have h012'_n := g0a_boxL2_facings hR2 h012'
  rcases hdisj with ⟨hf1, hf5, hf7, hRest⟩ | ⟨hf1', hf5', hf7', hRest'⟩
  · have hRim : LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F) := by
      rcases g0c_v025_down7_rims hCR hf1 hf5 hf7 with hTie | hFail
      · exact Or.inl hTie
      · obtain ⟨hf4, hf6, _⟩ := lc025Down7Fail_facings hFail
        exact Or.inr ⟨hf4, hf6, hFail⟩
    exact h11b x F s t hCR hFC' hL2 hR2 h012_n h012'_n h126 hDown hCb h5pos
      (Or.inl ⟨hf1, hf5, hf7, hRim, hRest⟩)
  · have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hCR.1
    have hRim' : LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F)) := by
      rcases G0c_lc046_or_fail hO' hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
          hFC' hf1' hf5' with hL | hLex | hFail | hTie
      · exact False.elim (hCR.2.2.1 (lcTriAny_sym F hL))
      · exact False.elim (hCR.2.1.1.2.2.2.1 (lexAny_sym F hLex))
      · have hDown7 : LC025Down7Fail (x ∘ pi24) (sym24 F) := by
          rcases hFail with h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h7
          · exact False.elim (lt_asymm hf7' h8.2.2.2.1)
          · exact Or.inl h9
          · exact False.elim (lt_asymm hf7' h10.2.2.2.1)
          · exact Or.inr (Or.inl h11)
          · exact False.elim (lt_asymm hf7' h12.2.2.2.1)
          · exact False.elim (lt_asymm hf7' h13.2.2.2.1)
          · exact Or.inr (Or.inr h14)
          · exact False.elim (lt_asymm hf7' h15.2.2.2.1)
          · exact False.elim (lt_asymm hf7' h7.2.2.2.1)
        obtain ⟨hf4', hf6', _⟩ := lc025Down7Fail_facings hDown7
        exact Or.inr ⟨hf4', hf6', hDown7⟩
      · exact Or.inl hTie
    exact h11b x F s t hCR hFC' hL2 hR2 h012_n h012'_n h126 hDown hCb h5pos
      (Or.inr ⟨hf1', hf5', hf7', hRim', hRest'⟩)

/-- Assembles `CoreRest` from `ChainTailG11b_rem6` and the remaining `HT243` leaf goals. -/
public theorem coreRest_of_tails10
    (hG10DU : ChainTailG10DU_leaf2) (hG11b : ChainTailG11b_rem6)
    (hG12a : ChainTailG12_12a_rem6) (hG12b : ChainTailG12_12b_rem4)
    (hG13 : ChainTailG13_leaf2) :
    CoreRest :=
  coreRest_of_tails9 hG10DU
    (chainTailG11b_rem5_of_rem6 hG11b)
    hG12a hG12b hG13

end Minimality.ChainTails10
