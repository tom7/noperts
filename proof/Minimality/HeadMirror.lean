module

public import Minimality.OpenSeven
public import Minimality.TailMirror
public import Minimality.TailBandTies

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadMirror

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamAFull
  Minimality.SeamT1Neg Minimality.SeamT1Pos Minimality.SeamT1NegS
  Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt Minimality.MidG0SeamT1
  Minimality.MidG0SeamT1B
  Minimality.SeamT1Wire Minimality.TailWire Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.T24.Sym Minimality.TailMirror Minimality.TailLam2Split Minimality.TailTies Minimality.OpenSeven Minimality.HeadOpen
  Minimality.TailClassALits Minimality.TailClassC2 Minimality.TailLam2Neg

/-- The exits of the tail case split at `TailCtx` level (no `CoreRestDomain`). -/
def OpenTailCtx (y : Fin 7 → ℝ³) (G : S0xFac 9 s0x_S24 y) : Prop :=
  (⟪G.N 0, y 3 - y 6⟫ < 0 ∧ 0 ≤ LamD (Yf y) ∧ 0 ≤ TailLam2Split.Lam2 y ∧
      0 ≤ ⟪G.N 2, y 6 - y 3⟫) ∨
  (⟪G.N 0, y 3 - y 6⟫ < 0 ∧ 0 ≤ LamD (Yf y) ∧ 0 ≤ TailLam2Split.Lam2 y ∧
      ⟪G.N 2, y 6 - y 3⟫ < 0 ∧
      (det3 (y 2 - y 0) (y 4 - y 6) (y 6 - y 3) = 0 ∨
       det3 (y 6 - y 2) (y 0 - y 4) (y 6 - y 3) = 0 ∨
       ¬ (∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
          ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
          (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
          ⟪y i - y j, y 6 - y 3⟫ ≠ 0))) ∨
  (ClassC y G ∧ ¬ Q45HalfPred G ∧ ¬ CellK2 y ∧ 0 ≤ LamD (Yf y) ∧ Yf y 3 0 < Yf y 4 0 ∧
      Yf y 4 2 ≤ Yf y 3 2 ∧ 0 ≤ TailLam2Split.Lam2 y) ∨
  (ClassC y G ∧ Q45HalfPred G ∧ 0 ≤ LamD (Yf y) ∧ 0 ≤ TailLam2Split.Lam2 y) ∨
  (0 < ⟪G.N 0, y 3 - y 6⟫ ∧ Dcls y = 0 ∧ ¬ CellK2 y ∧ 0 ≤ LamD (Yf y) ∧
      Yf y 3 0 < Yf y 4 0 ∧ 0 ≤ TailLam2Split.Lam2 y) ∨
  (0 < ⟪G.N 0, y 3 - y 6⟫ ∧ Dcls y = 0 ∧ 0 ≤ LamD (Yf y) ∧ Yf y 4 0 = Yf y 3 0 ∧
      0 ≤ TailLam2Split.Lam2 y) ∨
  (⟪G.N 0, y 3 - y 6⟫ = 0 ∧ 0 ≤ LamD (Yf y))

theorem tailCtxRupert_of_ctx {y : Fin 7 → ℝ³} {G : S0xFac 9 s0x_S24 y} {s t : ℝ}
    (C : TailCtx y G s t) (hno : ¬ OpenTailCtx y G) : IsRupert (univ.image y) := by
  by_cases hL : 0 ≤ LamD (Yf y)
  · rcases lt_trichotomy ⟪G.N 0, y 3 - y 6⟫ 0 with h | h | h
    · by_cases hL2 : TailLam2Split.Lam2 y < 0
      · exact TailLam2Split.lam2_neg_close C hL2
      have hL2' := not_lt.1 hL2
      by_cases hC : ⟪G.N 2, y 6 - y 3⟫ < 0
      · by_cases h1 : det3 (y 2 - y 0) (y 4 - y 6) (y 6 - y 3) = 0
        · exact (hno (Or.inr (Or.inl ⟨h, hL, hL2', hC, Or.inl h1⟩))).elim
        by_cases h2 : det3 (y 6 - y 2) (y 0 - y 4) (y 6 - y 3) = 0
        · exact (hno (Or.inr (Or.inl ⟨h, hL, hL2', hC, Or.inr (Or.inl h2)⟩))).elim
        by_cases h3 : ∀ i ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)),
            ∀ j ∈ ({0, 2, 4, 3, 6} : Finset (Fin 7)), i ≠ j →
            (¬ (i = 3 ∧ j = 6)) → (¬ (i = 6 ∧ j = 3)) →
            ⟪y i - y j, y 6 - y 3⟫ ≠ 0
        · exact TailBand.isRupert_band_tail C h hC h1 h2 h3
        · exact (hno (Or.inr (Or.inl ⟨h, hL, hL2', hC, Or.inr (Or.inr h3)⟩))).elim
      · exact (hno (Or.inl ⟨h, hL, hL2', not_lt.1 hC⟩)).elim
    · exact (hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hL⟩))))))).elim
    · rcases lt_trichotomy (Dcls y) 0 with hd | hd | hd
      · exact Minimality.TailClassALits.isRupert_tailA' C ⟨h, hd⟩ hL
      · rcases lt_trichotomy (Yf y 4 0) (Yf y 3 0) with hap | hap | hap
        · exact Minimality.TailTies.isRupert_tailA0' C ⟨h, hd.le⟩ hap hL
        · by_cases hL2 : TailLam2Split.Lam2 y < 0
          · exact TailLam2Split.lam2_neg_close C hL2
          · exact (hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨h, hd, hL, hap, not_lt.1 hL2⟩))))))).elim
        · by_cases hK : CellK2 y
          · exact Minimality.TailTies.tailK2_closed0' C ⟨h, hd.ge⟩ hK
          · by_cases hL2 : TailLam2Split.Lam2 y < 0
            · exact TailLam2Split.lam2_neg_close C hL2
            · exact (hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h, hd, hK, hL, hap, not_lt.1 hL2⟩)))))).elim
      · have hcl : ClassC y G := ⟨h, hd⟩
        by_cases hq : Q45HalfPred G
        · by_cases hL2 : TailLam2Split.Lam2 y < 0
          · exact TailLam2Split.lam2_neg_close C hL2
          · exact (hno (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcl, hq, hL, not_lt.1 hL2⟩))))).elim
        · exact Minimality.TailClassC2.classC_rupert' C hcl hq (fun hK hL' hp hc => by
            by_cases hL2 : TailLam2Split.Lam2 y < 0
            · exact TailLam2Split.lam2_neg_close C hL2
            · exact (hno (Or.inr (Or.inr (Or.inl
                ⟨hcl, hq, hK, hL', hp, hc, not_lt.1 hL2⟩)))).elim)
  · exact Minimality.TailLam2Neg.tail_lam_neg_rupert' G C.hs C.ht C.hx3
      (T24.TailCerts.frameE_det_ne_of_fac G) (not_le.1 hL) C.hnf

theorem head_mirror_closed {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hg : gdet (x ∘ pi24) < 0)
    (hno : ¬ OpenTailCtx (x ∘ pi24) (sym24 F)) : IsRupert (univ.image x) :=
  Minimality.TailMirror.rupert_of_mirror_tail hdom hg fun C => tailCtxRupert_of_ctx C hno

def HeadRupertOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Tail x → b3 x ≤ 1 →
      (0 ≤ gdet (x ∘ pi24) ∨ OpenTailCtx (x ∘ pi24) (sym24 F)) → IsRupert (univ.image x)

theorem coreRest_of_headRupert (hR : SeamT1R6') (hT : TailRupert) (hH : HeadRupertOpen) :
    Minimality.T24.ChamberAssembly.CoreRest := by
  intro x F hO hH' hL hF s t hs ht0 hx3 hCarved
  have hdom : CoreRestDomain x F s t := ⟨hO, hH', hL, hF, hs, ht0, hx3, hCarved⟩
  by_cases hTl : Tail x
  · exact hT x F s t hdom hTl
  · by_cases hb : b3 x ≤ 1
    · by_cases hg : gdet (x ∘ pi24) < 0
      · by_cases ho : OpenTailCtx (x ∘ pi24) (sym24 F)
        · exact hH x F s t hdom hTl hb (Or.inr ho)
        · exact head_mirror_closed hdom hg ho
      · exact hH x F s t hdom hTl hb (Or.inl (not_lt.1 hg))
    · exact Minimality.MidG0SeamT1B.middle_rupert_8 (x := x) (F := F) (s := s) (t := t)
        ⟨hdom, lt_of_not_ge hb⟩ (not_lt.1 hTl) (Minimality.HeadOpen.midR6_of_T1' hR)

theorem not_hole24_of_open8 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OpenSeven.SeamT1GeNeg' ∧ OpenSeven.TailClassBBandOpen ∧
      OpenSeven.TailClassBOffBandOpen ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailLam2Split.TailResidueRZeroCoreOpen ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadRupertOpen)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h1, hB, hN', hT, hR, hQ, hR0, hC0, hHd⟩ := hopen
  have hT' : TailRupert := Minimality.TailAssembly.tailRupert_of_open
    (TailLam2Split.tailClassB_of (OpenSeven.tailClassBCore_of hB hN')) (tailFacetTie_of hT)
    (tailDclsZero_of (TailLam2Split.tailResidueRZero_of hR0)
      (TailLam2Split.tailDclsZeroCorner_of hC0))
    (TailLam2Split.tailResidueR_of hR) (TailLam2Split.tailQ45_of hQ)
  obtain ⟨_, _, _, h4⟩ := OpenSeven.seamCells_of h1
  exact main_sorry_of_open24Rupert
    (Minimality.T24.ChamberAssembly.open24Rupert_of_coreRest
      (coreRest_of_headRupert
        (seamT1R6'_of_res (OpenSeven.seamCells_of h1).1 (OpenSeven.seamCells_of h1).2.1
          (OpenSeven.seamCells_of h1).2.2.1 (OpenSeven.seamCells_of h1).2.2.2) hT' hHd))
    hN hH

end Minimality.HeadMirror
