module

public import Minimality.Type24OB1UM2
public import Minimality.Type24OB1EE5

/-!
# Type 24 on `OB1`, U side off the `c0164` end shape: the widened Props `OB1UM4Lo` / `OB1UM4Hi`
(nopert229 notes/OB1-ASSEMBLY.md, section UMW)

`OB1UMLo` / `OB1UMHi` (Type24OB1UM) are FALSE [EXACT, 14 samples, 2 for `OB1UMLo` and 3 for `OB1UMHi` refute by
wallall on the x side]: on those points the side is certified only by walls of `OB1CloseWallsX` other than the
three explicit closers `P.t5_21_61`, `B0.t2_20_50`, `A0.t2_20_50` (namely `A2.t0_02_12`, `A2.t2_02_52`,
`P.t7_32_36`, which are all in `OB1CloseWallsX`).  The widened Props `OB1UM4Lo` / `OB1UM4Hi` add these three walls
as further closers; they still imply `OB1UMinusB1` / `OB1UMinusB2`, hence the chain survives.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-- **[OPEN] `a₅ ≤ 1`, widened `OB1UMLo`:** the old closers (`A0` letters, `P.t5_21_61` germ, `B0.t2_20_50` interior
point) or one of `A2.t0_02_12`, `A2.t2_02_52`, `P.t7_32_36` is not `WallE`.  [SAMPLED: 0 counterexamples; the old
`OB1UMLo` is refuted by 2 of the 14 exact fresh points with no explicit view (`a₅ < 1`: `..._x_93_17`,
`..._x_94_294`), both certified on the x side only by walls 429 (and 109, 114).] -/
def OB1UM4Lo : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → oblX0 x 5 ≤ 1 →
      (UmA0c2 x F ∨ P5GermHyp x F ∨ B0t2IntHyp x F) ∨
        ¬ WallE_cellA2_t0_02_12 x F ∨ ¬ WallE_cellA2_t2_02_52 x F ∨ ¬ WallE_cellP_t7_32_36 x F

/-- **[FALSE, EXACT: Carbon A108 point q108_u_no_6walls, nopert229 data/hard/holekit/q108_u.lines; x side certified only
by B0.t0_10_20 and Cp.t4_40_46] `a₅ > 1`, widened `OB1UMHi`:** the old closers (`A0` letters, interior points of `B0.t2_20_50` /
`A0.t2_20_50`) or one of `A2.t0_02_12`, `A2.t2_02_52`, `P.t7_32_36` is not `WallE`.  [SAMPLED: 0 counterexamples;
the old `OB1UMHi` is refuted by 3 of the 12 exact fresh points with `a₅ > 1` (`..._x_91_264`, `..._x_92_292`,
`..._x_93_171`), none of the walls `A0.t2`, `B0.t2` certifying, the x side certified only by 109, 114, 429.] -/
def OB1UM4Hi : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → 1 < oblX0 x 5 →
      (UmA0c2 x F ∨ B0t2IntHyp x F ∨ A0t2IntHyp x F) ∨
        ¬ WallE_cellA2_t0_02_12 x F ∨ ¬ WallE_cellA2_t2_02_52 x F ∨ ¬ WallE_cellP_t7_32_36 x F

theorem umw_closeX_of_A2a (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cellA2_t0_02_12 x F) : OB1CloseWallsX x F :=
  Or.inl (by unfold OB1CloseWalls; tauto)

theorem umw_closeX_of_A2b (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cellA2_t2_02_52 x F) : OB1CloseWallsX x F :=
  Or.inl (by unfold OB1CloseWalls; tauto)

theorem umw_closeX_of_P7 (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cellP_t7_32_36 x F) : OB1CloseWallsX x F :=
  Or.inl (Or.inr (Or.inr (Or.inl h)))

theorem umw_closeX_of_wide (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cellA2_t0_02_12 x F ∨
    ¬ WallE_cellA2_t2_02_52 x F ∨ ¬ WallE_cellP_t7_32_36 x F) : OB1CloseWallsX x F := by
  rcases h with h | h | h
  exacts [umw_closeX_of_A2a F h, umw_closeX_of_A2b F h, umw_closeX_of_P7 F h]

theorem umw_closeX_of_parts (hL : OB1UM4Lo) (hH : OB1UM4Hi) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hO : H24K.SAT.OB1 x) (hA : A236E x F) (hu : OB1URes x F) (hE : ¬ C164EndShape x) :
    OB1CloseWallsX x F := by
  rcases le_or_gt (oblX0 x 5) 1 with ha | ha
  · rcases hL x F hC hO hA hu hE ha with (h | h | h) | h
    · exact um_closeX_of_c2 F hC h
    · exact um_closeX_of_P5 F h
    · exact um_closeX_of_B0 F h
    · exact umw_closeX_of_wide F h
  · rcases hH x F hC hO hA hu hE ha with (h | h | h) | h
    · exact um_closeX_of_c2 F hC h
    · exact um_closeX_of_B0 F h
    · exact um_closeX_of_A0 F (um_not_wallE_A0_of_int F h)
    · exact umw_closeX_of_wide F h

theorem umw_minusB1 (hL : OB1UM4Lo) (hH : OB1UM4Hi) : OB1UMinusB1 := by
  intro x F hC hO hA hu h34
  exact umw_closeX_of_parts hL hH F hC hO hA hu (fun hS => absurd hS.1 (not_lt.mpr h34))

theorem umw_minusB2 (hL : OB1UM4Lo) (hH : OB1UM4Hi) : OB1UMinusB2 := by
  intro x F hC hO hA hu _ ha
  exact umw_closeX_of_parts hL hH F hC hO hA hu (fun hS => absurd hS.2.1 (not_lt.mpr ha))

/-- **The OB1 frontier with the widened U-side Props** (`ee5_frontier_openOB1` with `OB1UM4Lo` / `OB1UM4Hi` in
place of the false `OB1UMLo` / `OB1UMHi`). -/
theorem umw_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UM4Lo) (hH : OB1UM4Hi)
    (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) (hZ : OB1VE0536) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW (umw_minusB1 hL hH) (umw_minusB2 hL hH) (ob1EEOpenEmptyW_of_ee5 hE hS hR) hZ

end Minimality.T24.Cell
