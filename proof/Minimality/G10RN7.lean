module

public import Minimality.G10Corner
public import Minimality.G12Letter
public import Minimality.G13Corner4
public import Minimality.G13Corner5
public import Minimality.G10Core5
public import Minimality.TriView246
public import Minimality.G10T246

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10RN7: reduction of `G10DURN7Cell` by the `LetterOK` split and the RN7 closers

`G10RN7Rem` (failure of `LetterOK` at `x` and the mirror), `G10RN7Rem2` (further: failure of the sign
conditions of `rn7_closed_W`, `rn7_closed_A` and of the mirror `cell_dgt1_rupert`).
-/

namespace Minimality.G10RN7

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.G13FinalProof Minimality.HeadAltitude Minimality.T24.ResidueRows
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G10DUWire Minimality.G10Core3
  Minimality.G10Core5 Minimality.G13Corner4Proof Minimality.G13Corner5Proof Minimality.G12Letter Minimality.G13Corner7Proof
  Minimality.MirrorSym Minimality.G10Corner Minimality.G10T246

variable {x : Fin 7 → ℝ³}

/-- **`G10RN7Rem`**: the `RN7` cell with `LetterOK` failing at `x` and at the mirror. -/
def G10RN7Rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → RN7 x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

theorem g10DURN7Cell_of_rem (h : G10RN7Rem) : G10DURN7Cell := by
  intro x F s t hCR hL hR hN hr ha
  have hnot := notRupert_of_coreRest hCR
  by_cases h1 : LetterOK x F
  · exact rupert_of_letterOK hCR h1
  by_cases h2 : LetterOK (x ∘ pi24) (sym24 F)
  · exact rupert_of_letterOK_mirror hCR h2
  exact h x F s t hCR hL hR hN hr ha h1 h2

/-- Sign conditions of `rn7_closed_W`. -/
def WCond (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 7, -F.N 0⟫ ∧ ⟪F.N 4, V025v x F⟫ < 0 ∧ 0 < ⟪x 2 - x 6, V025v x F⟫ ∧
    0 < ⟪x 4 - x 0, V025v x F⟫ ∧ ⟪x 4 - x 3, V025v x F⟫ < 0

/-- Sign conditions of `rn7_closed_A`. -/
def ACond (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 7, -F.N 0⟫ ∧ ⟪F.N 4, V025v x F⟫ < 0 ∧ 0 < ⟪F.N 3, V025v x F⟫ ∧
    ⟪x 2 - x 6, V025v x F⟫ < 0 ∧ 0 < ⟪x 4 - x 0, V025v x F⟫ ∧ ⟪x 4 - x 3, V025v x F⟫ < 0

/-- Sign condition of the mirror `cell_dgt1_rupert` (`z0 < z5` at `t*` of the mirror). -/
def MCond (x : Fin 7 → ℝ³) : Prop :=
  Minimality.W7Mid.zt (x ∘ pi24) (Minimality.G10Core2.tstar (x ∘ pi24)) 0 <
    Minimality.W7Mid.zt (x ∘ pi24) (Minimality.G10Core2.tstar (x ∘ pi24)) 5

theorem rupert_of_WCond (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN : RN7 x F) (h : WCond x F) : IsRupert (univ.image x) :=
  rn7_closed_W F hCR hN h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem rupert_of_ACond (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hN : RN7 x F) (h : ACond x F) : IsRupert (univ.image x) :=
  rn7_closed_A F hCR hN h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem rupert_of_MCond (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) (h : MCond x) : IsRupert (univ.image x) := by
  by_contra hnot
  have hCR' := coreRest_mirror hCR hnot
  have hq' : 1 < Yf (x ∘ pi24) 3 1 := by
    rw [(Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1]; exact hr
  have hd' : Yf (x ∘ pi24) 5 0 = Yf x 4 0 := (Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl).1
  have ho : 0 < omega3 (x ∘ pi24) :=
    (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR').1
  have h1 := Minimality.G10Core1.yf5_1_pos' (sym24 F)
  have h2 := Minimality.G10Core1.yf5_2_pos' (sym24 F)
  have hpos : omega3 (x ∘ pi24) * (Yf (x ∘ pi24) 5 0 - 1) ≤
      Yf (x ∘ pi24) 5 1 + Yf (x ∘ pi24) 5 2 := by
    rw [hd']; nlinarith [mul_nonneg ho.le (sub_nonneg.2 ha)]
  exact hnot (isRupert_of_comp_pi24 (cell_dgt1_rupert (sym24 F) hCR' hq' hpos h))

/-- **`G10RN7Rem2`**: the remainder after also removing the three closers (verbatim negations). -/
def G10RN7Rem2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → RN7 x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) →
    ¬ WCond x F → ¬ ACond x F → ¬ MCond x → IsRupert (univ.image x)

theorem g10RN7Rem_of_rem2 (h : G10RN7Rem2) : G10RN7Rem := by
  intro x F s t hCR hL hR hN hr ha h1 h2
  by_cases w : WCond x F
  · exact rupert_of_WCond F hCR hN w
  by_cases a : ACond x F
  · exact rupert_of_ACond F hCR hN a
  by_cases m : MCond x
  · exact rupert_of_MCond F hCR hr ha m
  exact h x F s t hCR hL hR hN hr ha h1 h2 w a m

theorem g10DURN7Cell_of_rem2 (h : G10RN7Rem2) : G10DURN7Cell :=
  g10DURN7Cell_of_rem (g10RN7Rem_of_rem2 h)

/-- **(3) Assembly**: `ChainTailG10DU_leaf2` from the three T246 cells and `G10RN7Rem2`. -/
theorem chainTailG10DU_leaf2_of_rem2 (hR1 : R1CellOpen) (hF7 : F7BCellOpen) (hL : LCellOpen)
    (h : G10RN7Rem2) : ChainTailG10DU_leaf2 :=
  chainTailG10DU_leaf2_of_cell (g10DURN7Cell_of_rem2 h) (g10DUOpenSym_of_cells hR1 hF7 hL)

end Minimality.G10RN7
