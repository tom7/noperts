module

public import Minimality.HeadSelf

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadSelf2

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
  Minimality.HeadSelf

/-- Restated head set: the two redundant hypotheses `¬ Tail x` and `0 ≤ gdet (x ∘ pi24)` of
`HeadSelf.HeadSelfOpen` are dropped (they follow from `b3 x ≤ 1`, `b3 (x ∘ pi24) ≤ 1`). -/
def HeadSelfOpen2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s → IsRupert (univ.image x)

/-- The restated form implies the original `HeadSelfOpen` (drop the two extra hypotheses). -/
theorem headSelf_of (h : HeadSelfOpen2) : HeadSelf.HeadSelfOpen := by
  intro x F s t hdom _ hb _ hb' ht
  exact h x F s t hdom hb hb' ht

/-- Converse: `HeadSelfOpen` implies `HeadSelfOpen2`, since `b3 x ≤ 1` forces `¬ Tail x`
(`tail_b3_of_g`) and `b3 (x ∘ pi24) ≤ 1` forces `0 ≤ gdet (x ∘ pi24)` (`tail_b3_of_g` on the
mirror, using `mirror_dom`). -/
theorem headSelf2_of (h : HeadSelf.HeadSelfOpen) : HeadSelfOpen2 := by
  intro x F s t hdom hb hb' ht
  have hd0 := hdom
  obtain ⟨_, hH, _, _, hs, ht0, hx3, _⟩ := hd0
  have hTl : ¬ Tail x := fun hT => by
    have hq := Minimality.TailWire.tail_b3_of_g F hH.1.1 hs ht0 hx3 (le_of_lt hT)
    exact absurd hb (not_le.2 hq)
  rcases HeadSelf.mirror_dom hdom with hR | ⟨G, hd⟩
  · exact hR
  have hd1 := hd
  obtain ⟨_, hH', _, _, hs', ht', hx3', _⟩ := hd1
  have hg' : 0 ≤ gdet (x ∘ pi24) := by
    by_contra hneg
    have hlt : gdet (x ∘ pi24) < 0 := not_le.1 hneg
    have hq := Minimality.TailWire.tail_b3_of_g G hH'.1.1 hs' ht' hx3' (le_of_lt hlt)
    exact absurd hb' (not_le.2 hq)
  exact h x F s t hdom hTl hb hg' hb' ht

/-- `not_hole24_of_open10` with `HeadSelfOpen2` in place of `HeadSelfOpen`. -/
theorem not_hole24_of_open11 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OpenSeven.SeamT1GeNeg' ∧ OpenSeven.TailClassBBandOpen ∧
      OpenSeven.TailClassBOffBandOpen ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailLam2Split.TailResidueRZeroCoreOpen ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h1, hB, hN', hT, hR, hQ, hR0, hC0, hHd⟩ := hopen
  exact HeadSelf.not_hole24_of_open10
    ⟨h1, hB, hN', hT, hR, hQ, hR0, hC0, headSelf_of hHd⟩ hN hH

end Minimality.HeadSelf2
