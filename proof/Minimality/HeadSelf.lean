module

public import Minimality.HeadMirrorMid

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadSelf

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
  Minimality.TailClassALits Minimality.TailClassC2 Minimality.TailLam2Neg Minimality.HeadMirror Minimality.T24.ChamberAssembly Minimality.T24.Sym Minimality.HeadMirrorMid


/-- The mirror of a `CoreRestDomain` point is Rupert-closed or again in `CoreRestDomain`
(swapped `s, t`, mirror facet data `G`). -/
theorem mirror_dom {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) :
    IsRupert (univ.image x) ∨ ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24), CoreRestDomain (x ∘ pi24) G t s := by
  obtain ⟨hO, hH, _, _, hs, ht, hx3, _⟩ := hdom
  rcases mirror_or_hole F with hR | ⟨G, hG⟩
  · exact Or.inl (isRupert_of_comp_pi24 hR)
  have hO' : H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0)
      + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simpa [pi24, add_comm] using hx3
  by_cases hL : Minimality.T24.Kenobi.LCTriAny G
  · exact Or.inl (isRupert_of_comp_pi24 (Minimality.T24.Kenobi.isRupert_of_LCTriAny G hL))
  by_cases hF : Gen.FreeAny (x ∘ pi24)
  · exact Or.inl (isRupert_of_comp_pi24 (Gen.freeAny_isRupert hF))
  have hC : CbarIn (x ∘ pi24) := hG.1.1
  have hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO'
  by_cases hCarved : CarvedOut (x ∘ pi24) G t s
  · refine Or.inl (isRupert_of_comp_pi24 ?_)
    rcases hCarved with hRup | hT | hCollar | hMoat
    · exact hRup
    · exact Minimality.T24.TailRegion.tail_region_rupert G hC ht hs hx3'
        hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2 hGo
    · exact Minimality.T24.CollarFinal.collar_cover_final_v G hC ht hs hx3'
        hCollar.1 hCollar.2.1 hCollar.2.2.1 hCollar.2.2.2.1 hGo
        hCollar.2.2.2.2.1 hCollar.2.2.2.2.2.1 hCollar.2.2.2.2.2.2
    · exact Minimality.T24.Moat.moat_rupert G hC ht hs hx3' hMoat.1
        hMoat.2.1 hMoat.2.2.1 hMoat.2.2.2.1 hMoat.2.2.2.2.1 hMoat.2.2.2.2.2.1
        hMoat.2.2.2.2.2.2 hGo
  · exact Or.inr ⟨G, hO', hG, hL, hF, ht, hs, hx3', hCarved⟩

/-- The self-mirror head set: `x` and its mirror both head points (`g' >= 0`, `b3' <= 1`),
with `t <= s` (`pi24` swaps `s, t`). -/
def HeadSelfOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Tail x → b3 x ≤ 1 →
      0 ≤ gdet (x ∘ pi24) → b3 (x ∘ pi24) ≤ 1 → t ≤ s → IsRupert (univ.image x)

theorem headRupert'_of (hS : HeadSelfOpen) (hT : TailRupert) :
    HeadMirrorMid.HeadRupertOpen' := by
  intro x F s t hdom hTl hb _ hm
  rcases mirror_dom hdom with hR | ⟨G, hd⟩
  · exact hR
  by_cases hg : gdet (x ∘ pi24) < 0
  · exact isRupert_of_comp_pi24 (hT _ G t s hd hg)
  have hg' : 0 ≤ gdet (x ∘ pi24) := not_lt.1 hg
  have hb' : b3 (x ∘ pi24) ≤ 1 := by
    by_contra h; exact hm ⟨not_le.1 h, hg'⟩
  have hcc : (x ∘ pi24) ∘ pi24 = x := by
    funext i; simp [Function.comp_apply, pi24_pi24]
  rcases le_total t s with h | h
  · exact hS x F s t hdom hTl hb hg' hb' h
  · refine isRupert_of_comp_pi24 (hS (x ∘ pi24) G t s hd hg hb' ?_ ?_ h)
    · rw [hcc]; exact not_lt.1 hTl
    · rw [hcc]; exact hb

theorem not_hole24_of_open10 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OpenSeven.SeamT1GeNeg' ∧ OpenSeven.TailClassBBandOpen ∧
      OpenSeven.TailClassBOffBandOpen ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailLam2Split.TailResidueRZeroCoreOpen ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelfOpen)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h1, hB, hN', hT, hR, hQ, hR0, hC0, hHd⟩ := hopen
  have hT' : TailRupert := Minimality.TailAssembly.tailRupert_of_open
    (TailLam2Split.tailClassB_of (OpenSeven.tailClassBCore_of hB hN')) (tailFacetTie_of hT)
    (tailDclsZero_of (TailLam2Split.tailResidueRZero_of hR0)
      (TailLam2Split.tailDclsZeroCorner_of hC0))
    (TailLam2Split.tailResidueR_of hR) (TailLam2Split.tailQ45_of hQ)
  exact HeadMirrorMid.not_hole24_of_open9
    ⟨h1, hB, hN', hT, hR, hQ, hR0, hC0, headRupert'_of hHd hT'⟩ hN hH

end Minimality.HeadSelf
