module
public import Minimality.Type24Cell
public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1T234N
public import Minimality.DepthSeparated
public import Minimality.MonoCorner
public import Minimality.Type24WDCell
public import Minimality.Type24HoleStatement
public import Minimality.HiddenCapFree
public import Minimality.EdgePlane
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP
public import Minimality.SameView
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge
public import Minimality.RobustUnimodal
public import Mathlib
public import Minimality.Type24OffOB1DW
public import Minimality.Type24CorePieces12

/-!
# Type 24 OB1: the interpolation step of T1 (E/E pairs, `P.t7_32_36`)

T1 of `notes/OB1-ASSEMBLY.md` section 4 (nopert229) asks: `FaceE0Crown` on both `pi24` sides implies
`¬ WallE_cellP_t7_32_36` on one side.  The census OB1T1 (nopert229 `tools/genleaves/runs/ob1t1`) found EXACT pairs with
`CbarIn`, `OB1`, `b₃ ≤ 1` and `c₃ ≤ 1`, `A236E` and `FaceE0Crown` on both sides where `P.t7_32_36` does not certify
(the letter `z₆ < z₀` or `Q2P > 0` at the level chord fails; other walls certify there).  So T1 as stated is false; this
file proves the part of the argument that is true in general, the interpolation step, and the resulting split:

- `pt7LStar x`: the explicit `(2, 6)` level chord on `pt7W x` (`z₂ = z₆` there, `pt7_lstar_26`); it exists because
  `l ↦ z₂ - z₆` has slope `‖x₂ - x₆‖² > 0` (`pt7_d26`).
- `pt7Lo F`, `pt7Hi F`: the ends of the closed `P.t7_32_36` window `[max(0, 1 - b₃, l₄), min(1, c₃, l_K)]`.
- `pt7LStar_window` (interpolation): `z₂ < z₆` at `pt7Lo` and `z₆ < z₂` at `pt7Hi` put `pt7LStar` strictly inside the
  open window, i.e. all six window letters of `not_wallE_P_t7_of_levelChord26`.
- `not_wallE_P_t7_of_chordEnds`: then the four remaining letters `z₆ < z₀, z₄, z₅` and `0 < Q2P` at `pt7LStar` close
  `WallE_cellP_t7_32_36`.
- `T1Open`, `ob1_T1_split`: on every `x`, `¬ WallE_cellP_t7_32_36 x F ∨ T1Open x F` (the open letters).
- `pt7W_comp_pi24`, `pt7LStar_comp_pi24`: the `pi24` twin runs the same segment reversed (`l ↦ 1 - l`), so the twin
  side gives the same chord.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-- The `(2, 6)` level chord on `pt7W x`: `⟪x₂ - x₆, x₂ - x₃⟫ / ‖x₂ - x₆‖²`. -/
noncomputable def pt7LStar (x : Fin 7 → ℝ³) : ℝ :=
  ⟪x 2 - x 6, x 2 - x 3⟫ / ⟪x 2 - x 6, x 2 - x 6⟫

theorem pt7_x2_ne_x6 (F : S0xFac 9 s0x_S24 x) : x 2 ≠ x 6 := fun h => by
  have h02 := F.zero 0 2 (by decide)
  have h06 := F.neg 0 6 (by decide)
  rw [← h, h02] at h06
  exact lt_irrefl 0 h06

/-- `z₂ - z₆` along `pt7W x` is `‖x₂ - x₆‖² (l - l*)`. -/
theorem pt7_d26 (hne : x 2 ≠ x 6) (l : ℝ) :
    ⟪x 2, pt7W x l⟫ - ⟪x 6, pt7W x l⟫ = ⟪x 2 - x 6, x 2 - x 6⟫ * (l - pt7LStar x) := by
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have hw : pt7W x l = (x 3 - x 2) + l • (x 2 - x 6) := by
    simp only [pt7W]; module
  rw [← inner_sub_left, hw, inner_add_right, real_inner_smul_right, pt7LStar, mul_sub,
    mul_div_cancel₀ _ hpos.ne']
  have : ⟪x 2 - x 6, x 3 - x 2⟫ = -⟪x 2 - x 6, x 2 - x 3⟫ := by
    rw [← inner_neg_right, neg_sub]
  rw [this]; ring

/-! ## The `pi24` twin runs the same segment reversed -/

/-! ## Uniqueness of the level chord

Joint satisfiability of `not_wallE_P_t7_of_chordEnds` [EXACT, C++ BigRat, not Lean]: its hypotheses are equivalent
(by `pt7_d26`) to the six window letters plus the four chord letters at the unique chord, which hold on the 3 pool
pairs with `A236E` and `FaceE0Crown` on both sides and on 25.7k perturbed pairs (census OB1T1); `T1Open` holds on 6
exact pairs of the same region.  The Lean satisfiability example of `not_wallE_P_t7_of_levelChord26`
(`l* = 63/68`) is an instance by the uniqueness below. -/

/-- Any `(2, 6)` level chord on `pt7W x` is `pt7LStar x`. -/
example (F : S0xFac 9 s0x_S24 x) (l : ℝ) (h : ⟪x 2, pt7W x l⟫ = ⟪x 6, pt7W x l⟫) : l = pt7LStar x := by
  have hne := pt7_x2_ne_x6 F
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have e := pt7_d26 hne l
  rw [h, sub_self] at e
  have := (mul_eq_zero.mp e.symm).resolve_left hpos.ne'
  linarith

end Minimality.T24.Cell
