module

public import Minimality.OffBandT2Res11
public import Minimality.OffBandT2X0Final

@[expose] public section

/-!
# Off-band tie T2: residual 12

`OffBandT2Residual12` is `OffBandT2Residual11` with the `tauB = 0` (X = 0 edge) disjunct reduced by
`OffBandT2X0Final.x0_close_final` (edge-02 view V1, edge-06 view, V5 view; s655-s665) to the single stratum
`Q45HalfPred ∧ branch 1 ∧ N_z < 0`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res12

open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.OSpec Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.OffBandT2Res7 Minimality.OffBandT2Res9 Minimality.OffBandT2Res10 Minimality.OffBandWlog
  Minimality.TailSplit Minimality.OffBandT2Res6 Minimality.OffBandT2Res8 Minimality.OffBandT2Res11

open Minimality.T24.TailCerts Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split
  Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame
  Minimality.TailWire Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire
open Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2G0 Minimality.OffBandT2C1 Minimality.OffBandT2C625
  Minimality.OffBandT2PaLift Minimality.OffBandT2T1 Minimality.OffBandT2Rows Minimality.OffBandT2Assemble

/-- The off-band tie T2, open only on `tauB = 0 ∧ Q45HalfPred ∧ branch 1 ∧ N_z < 0`. -/
def OffBandT2Residual12 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 → T24.Q45HalfPred F →
      (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) →
      Minimality.OffBandT2Res8.NzY (frameY x 1 0 2 6) < 0 →
      ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual11_of_residual12 (h : OffBandT2Residual12) : OffBandT2Residual11 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  obtain ⟨hτ, -⟩ := hQ
  by_cases hc : T24.Q45HalfPred F ∧
      (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∧
        Minimality.OffBandT2Res8.NzY (frameY x 1 0 2 6) < 0
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hτ hc.1 hc.2.1 hc.2.2 hNR
  · exact (Minimality.OffBandT2X0Final.x0_close_final x F s t hdom hT hL hLD hg' hst hσ h02 hpat hτ hc
      hNR).elim

end Minimality.OffBandT2Res12
