module

public import Mathlib.GroupTheory.CosetCover
public import Minimality.EdgeView

@[expose] public section

namespace Minimality
open scoped RealInnerProductSpace Topology
open Filter

/-! ### The frame of a horizontal end -/

/-- The slope `τ = ⟪g − v, u₀⟫ / ⟪u₀, u₀⟫` of `g` along the edge direction. -/
noncomputable def hfTau (v g u0 : ℝ³) : ℝ := ⟪g - v, u0⟫ / ⟪u0, u0⟫

/-- The horizontal direction `e = (g − v) − τ u₀` (orthogonal to `u₀`). -/
noncomputable def hfE (v g u0 : ℝ³) : ℝ³ := (g - v) - hfTau v g u0 • u0

/-- Frame data: the edge direction `u₀`, the base `v` and far corner `g` of the face `G`, whose
plane has the affine function `fG` (normal `N`). -/
structure HFrame (v g u0 N : ℝ³) (fG : ℝ³ → ℝ) : Prop where
  hu : 0 < ⟪u0, u0⟫
  hN : ∀ y z, fG y - fG z = ⟪N, y - z⟫
  hv : fG v = 0
  hg : fG g = 0
  hNu : ⟪N, u0⟫ = 0
  hNN : 0 < ⟪N, N⟫
  hee : 0 < ⟪hfE v g u0, hfE v g u0⟫

namespace HFrame
variable {v g u0 N : ℝ³} {fG : ℝ³ → ℝ} (F : HFrame v g u0 N fG)
include F

end HFrame

end Minimality
end
