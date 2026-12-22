module

public import Minimality.TailLam2Split
public import Minimality.Type24Wall3Cover
public import Minimality.Chamber24
public import Minimality.TailR0Cells

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# S680: the `u47` view on the `046` wall of `0536` (L677b)

`u47 x F = (f₇ x₆ - f₇ x₄) • (x₄ - x₀) + (f₇ x₄ - f₇ x₀) • (x₄ - x₆)` lies in the plane of `046` and has
`⟪N 236, u47⟫ = 0`: it is the `236`-edge-on end of the `046` wall `[x₄ - x₀, x₄ - x₆]` of `0536` (a positive
multiple of `ρ₄ = N046 × N236` of w677).  Strict facings and strict depth comparisons are open along the wall, so a
wall view just inside the end carries a strict `RobUni` sign system of the rim `0.6.3.5` unless the rim depths at
`u47` alternate.  `C0536E` (a hole fact) forbids such a system, so on the hole the `u47` depths alternate (or a
tie / a facing letter fails).
-/

namespace Minimality.TailResidueU47

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.Seam337 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamT1Neg Minimality.SeamT1Pos
  Minimality.SeamT1NegS Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.SeamT1Wire Minimality.TailWire
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1 Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.TailTies Minimality.TailFlipFacet
open Filter Minimality.T24.Cell Minimality.TailLam2Split Minimality.TailR0Cells

variable {x : Fin 7 → ℝ³}

/-! ## Generic: a strict system at the end of a wall segment holds just inside -/

/-! ## Generic: a 4-rim with no strict `RobUni` sign system alternates -/

theorem rForm_inner {k : ℕ} (X : ZMod k → ℝ³) (i0 : ZMod k) (L : ℕ) (j : ZMod k) (w : ℝ³) :
    ⟪rForm X i0 L j, w⟫ =
      if (j - i0).val < L then ⟪X (j + 1), w⟫ - ⟪X j, w⟫ else ⟪X j, w⟫ - ⟪X (j + 1), w⟫ := by
  unfold rForm
  split_ifs <;> simp only [inner_sub_left]

theorem zmod4_cases' (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide

theorem s680_z01 : (0 : ZMod 4) + 1 = 1 := by decide
theorem s680_z12 : (1 : ZMod 4) + 1 = 2 := by decide
theorem s680_z23 : (2 : ZMod 4) + 1 = 3 := by decide
theorem s680_z30 : (3 : ZMod 4) + 1 = 0 := by decide

macro "sys4_tac" : tactic =>
  `(tactic| (intro j; rcases zmod4_cases' j with hj | hj | hj | hj <;> subst hj <;> rw [rForm_inner] <;>
    (try simp only [s680_z01, s680_z12, s680_z23, s680_z30]) <;> split_ifs with hh <;>
    first | exact absurd hh (by decide) | linarith))

/-! ## The `u47` view -/

/-- The `u47` view: the point of the `046` wall line where `236` is edge-on (positive multiple of `ρ₄`). -/
noncomputable def u47 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (F.f 7 (x 6) - F.f 7 (x 4)) • (x 4 - x 0) + (F.f 7 (x 4) - F.f 7 (x 0)) • (x 4 - x 6)

/-- Depth of vertex `i` at `u47`. -/
noncomputable def zu (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (i : Fin 7) : ℝ := ⟪x i, u47 x F⟫

/-! ## The hole gives the wall-end facts `f₇ x₀ ≤ f₇ x₄` and the `126` facing -/

/-! ## The `u47` letter on the hole and the narrowed residue Prop -/

end Minimality.TailResidueU47
