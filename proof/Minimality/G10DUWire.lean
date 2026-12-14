module

public import Minimality.BoxV012
public import Minimality.G13Corner3
public import Minimality.ChainTails6
public import Minimality.G13Assembly2

@[expose] public section

namespace Minimality.G10DUWire

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.T24.Corner Minimality.T24.Z0 Minimality.FootView012 Minimality.FootView126
  Minimality.FootView025 Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails6
  Minimality.G13CornerProof Minimality.BoxV012Proof Minimality.G13Assembly2 Minimality.T24.ChamberAssembly

variable {x : Fin 7 → ℝ³}

/-- `¬ IsRupert` from `CoreRestDomain` (the first disjunct of `CarvedOut`). -/
theorem notRupert_of_coreRest {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CoreRestDomain x F s t) :
    ¬ IsRupert (univ.image x) :=
  fun hr => h.2.2.2.2.2.2.2 (Or.inl hr)

/-- Isolated corner (N7): on `BoxL1a`, `K7` fails, i.e. (with `N7.V012 ≤ 0` from `BoxL1`)
`N7.V012 = 0` and `0 ≤ ⟨N7, -N0⟩`.  The `BoxL1b` analogue (`RN7`, G13Corner3) needs `h4 < 1`; here `h4 ≥ 1`. -/
def G10DUN7Corner : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → ¬ K7 x F → IsRupert (univ.image x)

/-- Isolated corner (h4 = 1): on `BoxL1a` with `K7`, `h012 x 4 = 1`.  Here `a + b > 1` so
`h4one_facts` does not apply (it needs `¬ BoxL1a`); `h4 = 1` forces `mu012 x > 0`. -/
def G10DUH4One : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → K7 x F → h012 x 4 = 1 → IsRupert (univ.image x)

/-- Both isolated corners together. -/
def G10DUCornerL : Prop := G10DUN7Corner ∧ G10DUH4One

theorem k7_of_cornerL (hC : G10DUCornerL) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hb : BoxL1a x F) : K7 x F ∧ h012 x 4 ≠ 1 := by
  have hR := notRupert_of_coreRest hCR
  have hK : K7 x F := by
    by_contra h
    exact hR (hC.1 x F s t hCR hb h)
  exact ⟨hK, fun h => hR (hC.2 x F s t hCR hb hK h)⟩

theorem k7_of_cornerL_mirror (hC : G10DUCornerL) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hb : BoxR1a x F) :
    K7 (x ∘ pi24) (sym24 F) ∧ h012 (x ∘ pi24) 4 ≠ 1 :=
  k7_of_cornerL hC (coreRest_mirror hCR (notRupert_of_coreRest hCR)) hb

/-- The leaf-2 hypotheses with both first disjuncts `H3_num ≤ 0 ∨ H4_num ≤ 0` removed. -/
def G10DUCore : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F) ∧
      0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      (0 < S5_num x ∧ 0 < H3_num x ∧ 0 < H4_num x ∧
        (0 ≤ ⟪F.N 7, V025 x⟫ ∨ (⟪F.N 7, V025 x⟫ < 0 ∧ (0 < ⟪F.N 4, V025 x⟫ ∨ LC025Tie x F))))) ∨
     (⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)) ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      (0 < S4'_num x ∧ 0 < H3_num (x ∘ pi24) ∧ 0 < H4_num (x ∘ pi24) ∧
        (0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∨
         (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
          (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∨ LC025Tie (x ∘ pi24) (sym24 F))))))) → False

theorem chainTailG10DU_leaf2_of_core (hC : G10DUCornerL) (hcore : G10DUCore) :
    ChainTailG10DU_leaf2 := by
  intro x F s t hCR hFC hL hR h126 hdisj
  rcases hdisj with ⟨a1, a2, a3, a4, hSub⟩ | ⟨b1, b2, b3, b4, hSub⟩
  · rcases hSub with hH | hS
    · obtain ⟨hK, hne⟩ := k7_of_cornerL hC hCR hL
      exact leaf2_first_disjunct_false F hCR (notRupert_of_coreRest hCR) hL hK hne hH
    · exact hcore x F s t hCR hFC hL hR h126 (Or.inl ⟨a1, a2, a3, a4, hS⟩)
  · rcases hSub with hH | hS
    · obtain ⟨hK, hne⟩ := k7_of_cornerL_mirror hC hCR hR
      exact leaf2_first_disjunct_false_mirror F hCR (notRupert_of_coreRest hCR) hR hK hne hH
    · exact hcore x F s t hCR hFC hL hR h126 (Or.inr ⟨b1, b2, b3, b4, hS⟩)

end Minimality.G10DUWire
