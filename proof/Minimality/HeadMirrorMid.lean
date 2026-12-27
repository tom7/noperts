module
public import Minimality.TailClassALits
public import Minimality.TailK2Closed
public import MathlibSubset
public import Minimality.SeamT1Neg
public import Minimality.SeamT1Pos
public import Minimality.MidG0SeamT1
public import Minimality.FaceTieBridge
public import Minimality.ResidueRows
public import Minimality.FaceCircleClosed
public import Minimality.SeamInstances
public import Minimality.SeamRouteFrame
public import Minimality.MidG0SeamS
public import Minimality.K02General
public import Minimality.SeamRouteLits
public import Minimality.SeamRowC05264
public import Minimality.SeamCovers
public import Minimality.Type24A1Tie
public import Minimality.MidG0SeamT1B
public import Minimality.Type24CornerOpen
public import Minimality.Type24HoleStatement
public import Minimality.EdgeTiltBD
public import Minimality.EdgeViewLink
import Mathlib.Topology.GDelta.MetrizableSpace
public import Minimality.RimCellClosed
public import Minimality.TailMirror
public import Minimality.TailSplit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadMirrorMid

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly

  Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.T24.A1

    Minimality.SeamT1Neg Minimality.SeamT1Pos Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.TailWire
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1 Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.T24.Sym Minimality.TailMirror
    Minimality.TailClassALits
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

/-- The mirror of a type-24 solid has an inward motion or lies in `Hole24` (at some facet data). -/
private theorem mirror_or_hole {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    HasInwardMotion (univ.image (x ∘ pi24)) ∨ ∃ G : S0xFac 9 s0x_S24 (x ∘ pi24), Hole24 (x ∘ pi24) G := by
  have hh : ∀ t i, (i ∈ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) = 0) ∧
      (i ∉ s0x_S24 t → facAff532 (sym24 F) t ((x ∘ pi24) i) < 0) :=
    fun t i => ⟨fun hi => (sym24 F).zero t i hi, fun hi => (sym24 F).neg t i hi⟩
  rcases type24_rupert_or_hole (facAff532 (sym24 F) 0) (facAff532 (sym24 F) 1) (facAff532 (sym24 F) 5)
    (facAff532 (sym24 F) 7) (facAff532 (sym24 F) 4) (facAff532 (sym24 F) 2) (facAff532 (sym24 F) 3) (facAff532 (sym24 F) 6)
    (facAff532 (sym24 F) 8) (hh 0) (hh 1) (hh 5) (hh 7) (hh 4) (hh 2) (hh 3) (hh 6) (hh 8) with hR | ⟨_, hH⟩
  · exact Or.inl hR
  · exact Or.inr ⟨_, hH⟩

end Minimality.HeadMirrorMid
