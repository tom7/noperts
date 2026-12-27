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

/-- Affine functional of a facet. -/
noncomputable def facAff532 {x : Fin 7 → ℝ³} (G : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ³ →ᵃ[ℝ] ℝ where
  toFun := G.f t
  linear := innerₛₗ ℝ (G.N t)
  map_vadd' p v := by
    have := G.hN t (v + p) p
    simp only [add_sub_cancel_right] at this
    simp only [vadd_eq_add, innerₛₗ_apply_apply]
    linarith

end Minimality.HeadMirrorMid
