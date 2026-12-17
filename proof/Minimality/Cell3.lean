module

public import Minimality.SeamT1Closed
public import Minimality.OpenSeven
public import Minimality.SeamT1Wire
public import Minimality.HeadOpen
public import Minimality.MidG0SeamT1H
public import Minimality.HeadMirrorMid
public import Minimality.FootView012c
public import Minimality.OffBandT2X0Corner
public import Minimality.OffBandT2Res13
public import Minimality.OffBandT2Res12
public import Minimality.OffBandT2Res11
public import Minimality.OffBandT2Res10
public import Minimality.OffBandT2Res9
public import Minimality.OffBandT2Res8
public import Minimality.OffBandT2Res7
public import Minimality.OffBandT2Res6
public import Minimality.OffBandT2Res5
public import Minimality.OffBandT2Res4
public import Minimality.OffBandTies
public import Minimality.OffBandSeamTie
public import Minimality.OffBandWlog
public import Minimality.OffBandShape
public import Minimality.G13TieC
public import Minimality.Type24TailCerts
public import Minimality.TailSplit
public import Minimality.TailLam2Split
public import Minimality.Type24CornerOpen
public import Minimality.G10DUWire
public import Minimality.G10Core5
public import Minimality.G11bN3Close
public import Minimality.OpenFiftyEight

@[expose] public section

set_option autoImplicit false

namespace Minimality.Cell3

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.MidAssembly Minimality.TailSplit Minimality.TailLam2Split
  Minimality.T24.Sym Minimality.T24.Corner Minimality.TailK2Close

/-- The middle seam premise `MidG0SeamR6`, closed. -/
theorem midR6_closed : MidG0SeamR.MidG0SeamR6 := by
  have hCells := OpenSeven.seamCells_of SeamT1Closed.seamT1GeNeg'_proof
  exact HeadOpen.midR6_of_T1'
    (SeamT1Wire.seamT1R6'_of_res hCells.1 hCells.2.1 hCells.2.2.1 hCells.2.2.2)

/-- `OffBandHalf`, closed via the T2 residual chain. -/
theorem offBandHalf_closed : OffBandWlog.OffBandHalf :=
  OffBandTies.offBandHalf_of_etieLow
    (OffBandT2Res4.offBandETieLow_of_residual4
    (OffBandT2Res5.residual4_of_residual5
    (OffBandT2Res6.residual5_of_residual6
    (OffBandT2Res7.residual6_of_residual7
    (OffBandT2Res8.residual7_of_residual8
    (OffBandT2Res9.residual8_of_residual9
    (OffBandT2Res10.residual9_of_residual10
    (OffBandT2Res11.residual10_of_residual11
    (OffBandT2Res12.residual11_of_residual12
    (OffBandT2Res13.residual12_of_residual13
      OffBandT2X0Corner.residual13_holds))))))))))

/-- `TailClassBOffBandOpen`, closed. -/
theorem tailClassBOffBand_closed : OpenSeven.TailClassBOffBandOpen :=
  OffBandWlog.offBand_of_L
    (OffBandWlog.offBandL_of offBandHalf_closed
      (OffBandSeamTie.offBandSeamTie_of SeamT1Closed.seamT1GeNeg'_proof))

/-- Facet 012 sign: `⟪N0, x3 - x6⟫ < 0` when `r > 1`. -/
theorem n0_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hr : 1 < Yf x 3 2) :
    ⟪F.N 0, x 3 - x 6⟫ < 0 := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have h6 : Yf x 6 2 = 1 := by simp [Yf, T24.TailCerts.frameY_6 hE]
  rw [G13TieCProof.inner_N0_diff F 6 3, h6]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) (F.neg 0 6 (by decide))

/-- Piece III: double tail `gdet x < 0`, `gdet (x ∘ pi24) < 0`. -/
theorem piece3 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hT : gdet x < 0) (hT' : gdet (x ∘ pi24) < 0) : IsRupert (univ.image x) := by
  have C := tailCtx_of hCR hT
  by_cases hL : Lam2 x < 0
  · exact lam2_neg_close C hL
  · exact tailClassBOffBand_closed x F s t hCR hT (n0_neg F hr) (not_lt.1 hL)
      (OffBandShape.n2u_pos F hT').le

/-- Piece II: `gdet x < 0 ≤ gdet (x ∘ pi24)`, mirror middle. -/
theorem piece2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hT' : 0 ≤ gdet (x ∘ pi24)) : IsRupert (univ.image x) :=
  HeadMirrorMid.head_mirror_middle SeamT1Closed.seamT1GeNeg'_proof hCR
    (by rw [FootView012c.b3_pi24_eq_yf32 F]; exact hr) hT'

/-- Piece I: `0 ≤ gdet x`, middle. -/
theorem piece1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hq : 1 < Yf x 3 1)
    (hT : 0 ≤ gdet x) : IsRupert (univ.image x) :=
  MidG0SeamT1B.middle_rupert_8 (x := x) (F := F) (s := s) (t := t) ⟨hCR, hq⟩ hT midR6_closed

/-- **Cell 3**: the CoreRest domain with `q = Yf x 3 1 > 1` and `r = Yf x 3 2 > 1` is Rupert. -/
theorem cell3_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hq : 1 < Yf x 3 1) (hr : 1 < Yf x 3 2) :
    IsRupert (univ.image x) := by
  by_cases hT : gdet x < 0
  · by_cases hT' : gdet (x ∘ pi24) < 0
    · exact piece3 hCR hr hT hT'
    · exact piece2 hCR hr (not_lt.1 hT')
  · exact piece1 hCR hq (not_lt.1 hT)

/-- General form: `q > 1` is used only on `0 ≤ gdet x`, `r > 1` only on `gdet x < 0`. -/
theorem cell3_rupert_gen {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (h : (0 ≤ gdet x ∧ 1 < Yf x 3 1) ∨ (gdet x < 0 ∧ 1 < Yf x 3 2)) :
    IsRupert (univ.image x) := by
  rcases h with ⟨hT, hq⟩ | ⟨hT, hr⟩
  · exact piece1 hCR hq hT
  · by_cases hT' : gdet (x ∘ pi24) < 0
    · exact piece3 hCR hr hT hT'
    · exact piece2 hCR hr (not_lt.1 hT')

/-- `CoreRestDomain` forces `q ≤ 1 ∨ r ≤ 1` (by `cell3_rupert` and `G10DUWire.notRupert_of_coreRest`). -/
theorem coreRest_q_le_or_r_le {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : Yf x 3 1 ≤ 1 ∨ Yf x 3 2 ≤ 1 := by
  by_contra h
  push Not at h
  exact G10DUWire.notRupert_of_coreRest hCR (cell3_rupert hCR h.1 h.2)

end Minimality.Cell3

namespace Minimality.Cell3G10

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2 Minimality.G10Core3
  Minimality.G10Core4
  Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3 Minimality.ChainTails6
  Minimality.G13CornerProof Minimality.BoxV012Proof Minimality.G13Assembly2
open Minimality.RimBridge24 Minimality.G10Core5

/-- `G10DUOpenSym` with the extra hypothesis `q ≤ 1 ∨ r ≤ 1` (the `q, r > 1` part is closed by Cell 3). -/
def G10DUOpenSymQR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) → G10DULeafAnte x F →
    (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) →
    (Yf x 3 1 ≤ 1 ∨ Yf x 3 2 ≤ 1) → IsRupert (univ.image x)

theorem g10DUOpenSym_of_QR (h : G10DUOpenSymQR) : G10Core5.G10DUOpenSym := by
  intro x F s t hCR hFC hL hR h126 hd hq hr
  exact h x F s t hCR hFC hL hR h126 hd hq hr (Cell3.coreRest_q_le_or_r_le hCR)

theorem g10DUOpenSym_iff_QR : G10Core5.G10DUOpenSym ↔ G10DUOpenSymQR :=
  ⟨fun h x F s t hCR hFC hL hR h126 hd hq hr _ => h x F s t hCR hFC hL hR h126 hd hq hr,
   g10DUOpenSym_of_QR⟩

end Minimality.Cell3G10

namespace Minimality.Cell3Rem

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.G11bCells Minimality.G11bCells2
  Minimality.T24.Kenobi Minimality.FootView025 Minimality.G10RN7Kill Minimality.TailR0Cells
  Minimality.G10RN7 Minimality.G13Carbon Minimality.G13Generic Minimality.G13Kill
  Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q Minimality.G13Corner8Proof
  Minimality.G13Corner3Proof Minimality.G10Corner Minimality.G10T246 Minimality.G12Letter
  Minimality.G13Corner7Proof Minimality.G11bN3Close

/-- `G10RN7Rem4` (= `OpenFiftyEight.P10Rem2`) with the extra hypothesis `q ≤ 1`: it already has `r > 1`, so
`q > 1` is Cell 3. -/
def G10RN7Rem4Q : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → RN7 x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 →
    Surv4 x F → ¬ LetterOK (x ∘ pi24) (sym24 F) →
    ¬ WCond x F → ¬ ACond x F → ¬ MCond x → Yf x 3 1 ≤ 1 → IsRupert (univ.image x)

theorem p10Rem2_of_Q (h : G10RN7Rem4Q) : OpenFiftyEight.P10Rem2 := by
  intro x F s t hCR hL hR hRN hr h40 hS hLe hW hA hM
  by_cases hq : 1 < Yf x 3 1
  · exact Cell3.cell3_rupert hCR hq hr
  · exact h x F s t hCR hL hR hRN hr h40 hS hLe hW hA hM (not_lt.1 hq)

theorem p10Rem2_iff_Q : OpenFiftyEight.P10Rem2 ↔ G10RN7Rem4Q :=
  ⟨fun h x F s t hCR hL hR hRN hr h40 hS hLe hW hA hM _ => h x F s t hCR hL hR hRN hr h40 hS hLe hW hA hM,
   p10Rem2_of_Q⟩

end Minimality.Cell3Rem
