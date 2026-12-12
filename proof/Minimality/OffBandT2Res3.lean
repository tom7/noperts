/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OffBandT2Pa

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Res3

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Cert Minimality.OffBandT2Assemble Minimality.OffBandT2Guards Minimality.OffBandT2Wire
  Minimality.OffBandDepths Minimality.OffBandT2Rows

/-- The off-band tie's certificate statement, weakened by `¬ IsRupert`: s608 found exact T2 shapes (Gamma_46 > 0,
large q, r) with an OB1 + PD metric satisfying every row strictly, so `OffBandT2Residual2` is false as stated; those
metrics are Rupert by other closed cells (c0234, c0536). -/
def OffBandT2Residual3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) → ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK (shY (frameY x 1 0 2 6)) lam)



theorem offBandETieLow_of_residual3 (h : OffBandT2Residual3) : OffBandTies.OffBandETieLow := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  by_contra hNR
  have hcell := h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hNR
  rcases t2_all_rows' hdom hT hL hLD hg' hst hσ OffBandT2Pa.p4AtPa with hR | ⟨hAD, hL2, hL5, hL8, hP4⟩
  · exact hNR hR
  set Y := frameY x 1 0 2 6 with hYdef
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hx := t2f_of_facts H hs1 C.hq1 C.hA4 C.hg
  have hE := frameE_det_ne_of_fac F
  obtain ⟨⟨hD1, -, -, hD4⟩, ⟨hA, -, hM4⟩, -⟩ := hAD
  have hsym : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    have := congrFun (congrFun (Gm_symm x) i) j
    simpa using this.symm
  have hoff : ∀ i j : Fin 3, i ≠ j → Gm x i j ≤ 0 := fun i j hij => by
    simpa [Gm] using C.hGo i j hij
  have hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr (Gm x) w w := fun w hw => Gm_pd hE w hw
  have e6 : rayS6 Y = Y 3 - Y 4 := by
    funext k; fin_cases k <;> simp [rayS6] <;> ring
  rw [e6] at hP4
  have hY3 : Y 3 = ![Y 3 0, Y 3 1, Y 3 2] := by funext k; fin_cases k <;> rfl
  have hY4 : Y 4 = ![Y 4 0, Y 4 1, Y 4 2] := by funext k; fin_cases k <;> rfl
  have hY5 : Y 5 = ![Y 5 0, Y 5 1, Y 5 2] := by funext k; fin_cases k <;> rfl
  refine t2_certificate_Y (Y := Y) H.hY0 H.hY2 H.hY6 hY3 hY4 hY5 hx hsym
    (hoff 0 1 (by decide)) (hoff 0 2 (by decide)) (hoff 1 2 (by decide)) hpd hA hD1 hD4 hM4 hL2
    (fun hle => ?_) (fun hgt => ?_) hP4 hcell
  · have hle' : gam46 Y ≤ 0 := by rw [← gam_eq Y]; exact hle
    exact hL5 hle'
  · have hgt' : 0 < gam46 Y := by rw [← gam_eq Y]; exact hgt
    exact hL8 hgt'



end Minimality.OffBandT2Res3
