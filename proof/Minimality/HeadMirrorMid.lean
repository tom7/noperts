module
public import Minimality.OpenSeven
public import Minimality.TailMirror
public import Minimality.MidQuad2
public import Minimality.TailSplit
public import Minimality.TailBandTies

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadMirrorMid

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam333 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamT1Neg Minimality.SeamT1Pos
  Minimality.SeamT1NegS Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.SeamT1Wire Minimality.TailWire
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1 Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.T24.Sym Minimality.TailMirror Minimality.TailLam2Split
  Minimality.OpenSeven Minimality.HeadOpen Minimality.TailClassALits
  Minimality.TailLam2Neg Minimality.T24.ChamberAssembly Minimality.T24.Sym

theorem image_comp_pi24 (x : Fin 7 → ℝ³) : univ.image (x ∘ pi24) = univ.image x := by
  ext v
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨pi24.symm i, by simpa using hi⟩⟩

/-- Affine functional of a facet. -/
noncomputable def facAff532 {x : Fin 7 → ℝ³} (G : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ³ →ᵃ[ℝ] ℝ where
  toFun := G.f t
  linear := innerₛₗ ℝ (G.N t)
  map_vadd' p v := by
    have := G.hN t (v + p) p
    simp only [add_sub_cancel_right] at this
    simp only [vadd_eq_add, innerₛₗ_apply_apply]
    linarith

/-- The mirror of a type-24 solid is Rupert or lies in `Hole24` (at some facet data). -/
theorem mirror_or_hole {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    IsRupert (univ.image (x ∘ pi24)) ∨ ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24), Hole24 (x ∘ pi24) G := by
  have hh : ∀ t i, (i ∈ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) = 0) ∧
      (i ∉ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) < 0) :=
    fun t i => ⟨fun hi => (sym24 F).zero t i hi, fun hi => (sym24 F).neg t i hi⟩
  rcases type24_rupert_or_hole (facAff532 (sym24 F) 0) (facAff532 (sym24 F) 1) (facAff532 (sym24 F) 5)
    (facAff532 (sym24 F) 7) (facAff532 (sym24 F) 4) (facAff532 (sym24 F) 2) (facAff532 (sym24 F) 3) (facAff532 (sym24 F) 6)
    (facAff532 (sym24 F) 8) (hh 0) (hh 1) (hh 5) (hh 7) (hh 4) (hh 2) (hh 3) (hh 6) (hh 8) with hR | ⟨_, hH⟩
  · exact Or.inl hR
  · exact Or.inr ⟨_, hH⟩

theorem head_mirror_middle (hSeam : OpenSeven.SeamT1GeNeg') {x : Fin 7 → ℝ³}
    {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : CoreRestDomain x F s t)
    (hb : 1 < b3 (x ∘ pi24)) (hg : 0 ≤ gdet (x ∘ pi24)) : IsRupert (univ.image x) := by
  obtain ⟨hO, hH, _, _, hs, ht, hx3, _⟩ := hdom
  rcases mirror_or_hole F with hR | ⟨G, hG⟩
  · exact isRupert_of_comp_pi24 hR
  refine isRupert_of_comp_pi24 ?_
  have hO' : H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0)
      + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simpa [pi24, add_comm] using hx3
  by_cases hL : Minimality.T24.Kenobi.LCTriAny G
  · exact Minimality.T24.Kenobi.isRupert_of_LCTriAny G hL
  by_cases hF : Gen.FreeAny (x ∘ pi24)
  · exact Gen.freeAny_isRupert hF
  by_cases hRup : IsRupert (univ.image (x ∘ pi24))
  · exact hRup
  · have hdom' : CoreRestDomain (x ∘ pi24) G t s := ⟨hO', hG, hL, hF, ht, hs, hx3', hRup⟩
    have h1 := hSeam
    exact Minimality.MidG0SeamT1B.middle_rupert_8 (x := x ∘ pi24) (F := G) (s := t) (t := s)
      ⟨hdom', hb⟩ hg (Minimality.HeadOpen.midR6_of_T1'
        (seamT1R6'_of_res (OpenSeven.seamCells_of h1).1 (OpenSeven.seamCells_of h1).2.1
          (OpenSeven.seamCells_of h1).2.2.1 (OpenSeven.seamCells_of h1).2.2.2))

end Minimality.HeadMirrorMid
