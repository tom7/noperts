module

public import Minimality.OffBandT2Res12

@[expose] public section

/-!
# The pinned `X = 0` frame of the off-band tie T2: Gram evaluation and vector forms

Pinned X = 0 frame: `α = x4 - x0`, `β = x5 - x0`, `u = x5 - x2` with `u ⟂ α, β`, `⟪α, x3 - x4⟫ = 0`,
`⟪β, x3 - x5⟫ = 0` (`X0Pins`), `x4 - x6 = lam u`, `A = |α|²`, `R = |u|²`, `S = s + t - 1`.
`OffBandT2X0Corner` closes the whole piece with cube corners at `x4` and `x5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res13

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.ViewGen Minimality.T24.ViewCell
  Minimality.LexCell

/-! ## Gram evaluation on the pinned basis -/

section Abs
variable {α β u : ℝ³}

theorem gramPin3 (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0) (p1 q1 r1 p2 q2 r2 : ℝ) :
    ⟪p1 • α + q1 • β + r1 • u, p2 • α + q2 • β + r2 • u⟫ =
      p1 * p2 * ⟪α, α⟫ + (p1 * q2 + q1 * p2) * ⟪α, β⟫ + q1 * q2 * ⟪β, β⟫ + r1 * r2 * ⟪u, u⟫ := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  have hBA : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hαu, hβu, P1, P2,
    hBA]
  ring

end Abs

/-! ## The two free level-0 vectors -/

variable {x : Fin 7 → ℝ³}

/-! ## View lemmas (cell and rim by `decide`) -/

/-! ## Vector forms on the pinned frame -/

section Vec
variable {s t lam d e f : ℝ}

end Vec

/-! ## V234 on the pinned family -/

/-! ## V356 on the pinned family -/

/-! ## Wiring on the `OffBandT2Residual12` hypotheses -/

section Wire
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.OSpec Minimality.T24.Q45 Minimality.T24.A19 Minimality.T24.M4
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.ViewCell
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

variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

end Wire

end Minimality.OffBandT2Res13
