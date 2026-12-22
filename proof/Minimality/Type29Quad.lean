module

public import Minimality.Type29LeavesA16
public import Minimality.GenQuad

@[expose] public section

/-!
# Type 29: 4-rim leaves via `GenQuad` (`GEN29-REVIEW` R3)

Formalizes the five 4-rim leaves from `GEN29-REVIEW.md` §R3 in `Type29LeavesA16` style via
`GenQuad.lexAny_of_clauses`, `GenQuad.clauses_four`, `GenQuad.lexClause_of_frontOf`, and
`GenQuad.lexClause_of_notM`:
1. `lexAny29_F015_023_pmm`: `F015xF023+--` on 4-rim `![0, 1, 4, 2]`, front `1, 2`;
2. `lexAny29_F015_023_pmp`: `F015xF023+-+` on 4-rim `![0, 1, 4, 3]`, front `1, 3`;
3. `lexAny29_F035_234_ppp`: `F035xF234+++` on 4-rim `![1, 4, 3, 5]`, front `1, 3`;
4. `lexAny29_F023_346_pmm`: `F023xF346+--` on 4-rim `![1, 2, 3, 4]`, front `2, 4`;
5. `lexAny29_F124_1456_pmm`: `F124xF1456+--` on 4-rim `![0, 2, 1, 5]`, front `0, 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21

namespace Minimality.NF29

variable {x : Fin 7 → ℝ³}

/-! ### Crossing views and tie-facet vanishing lemmas -/

noncomputable def u015_023 (N : NF29 x) (x : Fin 7 → ℝ³) : ℝ³ :=
  (N.a0 * (1 - N.h2) + N.a2 * N.h0) • (x 0 - x 3) - N.a0 • (x 2 - x 3)

noncomputable def u023_346 (N : NF29 x) (x : Fin 7 → ℝ³) : ℝ³ :=
  N.D234 • (x 0 - x 3) - N.p0346 • (x 2 - x 3)

local macro "quad_fac_zero " N:term:max f:ident b:ident : tactic =>
  `(tactic| (
    rw [($f $N).hN (x 3 + $N.$b x) (x 3), add_sub_cancel_left]
    dsimp only [u015_023, u023_346, D234, p0346, del0, E35]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      ← ($f $N).hN (x 0) (x 3), ← ($f $N).hN (x 2) (x 3)]
    dsimp only [f015, f023, f035, f234, f346, Face16.ofPoly]
    nf29_simp $N
    simp only [det3c, NF29.D]
    ring))

theorem f015_u015_023 (N : NF29 x) :
    N.f015.f (x 3 + N.u015_023 x) - N.f015.f (x 3) = 0 := by
  quad_fac_zero N f015 u015_023

theorem f023_u015_023 (N : NF29 x) :
    N.f023.f (x 3 + N.u015_023 x) - N.f023.f (x 3) = 0 := by
  quad_fac_zero N f023 u015_023

/-! ### 1a. `F015xF023+--` on rim `![0, 1, 4, 2]` -/

private def c_0142 : ZMod 4 → Fin 7 := ![0, 1, 4, 2]
private def U_015_023_pmm : Finset (Fin 9) := {0, 4}
private def Dn_015_023_pmm : Finset (Fin 9) := {1, 2, 3, 5, 6, 7, 8}

private theorem c_0142_inj : Function.Injective c_0142 := by decide
private theorem cyc_015_023_pmm : S0xCycUD s0x_S29 c_0142 U_015_023_pmm Dn_015_023_pmm := by decide

/-! ### 1b. `F015xF023+-+` on rim `![0, 1, 4, 3]` -/

private def c_0143 : ZMod 4 → Fin 7 := ![0, 1, 4, 3]
private def U_015_023_pmp : Finset (Fin 9) := {0, 2, 4, 6}
private def Dn_015_023_pmp : Finset (Fin 9) := {1, 3, 5, 7, 8}

private theorem c_0143_inj : Function.Injective c_0143 := by decide
private theorem cyc_015_023_pmp : S0xCycUD s0x_S29 c_0143 U_015_023_pmp Dn_015_023_pmp := by decide

/-! ### 2. `F035xF234+++` on rim `![1, 4, 3, 5]` -/

private def c_1435 : ZMod 4 → Fin 7 := ![1, 4, 3, 5]
private def U_035_234_ppp : Finset (Fin 9) := {0, 1, 2, 3, 4, 6}
private def Dn_035_234_ppp : Finset (Fin 9) := {5, 7, 8}

private theorem c_1435_inj : Function.Injective c_1435 := by decide
private theorem cyc_035_234_ppp : S0xCycUD s0x_S29 c_1435 U_035_234_ppp Dn_035_234_ppp := by decide

/-! ### 3. `F023xF346+--` on rim `![1, 2, 3, 4]` -/

private def c_1234 : ZMod 4 → Fin 7 := ![1, 2, 3, 4]
private def U_023_346_pmm : Finset (Fin 9) := {4, 6}
private def Dn_023_346_pmm : Finset (Fin 9) := {0, 1, 2, 3, 5, 7, 8}

private theorem c_1234_inj : Function.Injective c_1234 := by decide
private theorem cyc_023_346_pmm : S0xCycUD s0x_S29 c_1234 U_023_346_pmm Dn_023_346_pmm := by decide

/-! ### 4. `F124xF1456+--` on rim `![0, 2, 1, 5]` -/

private def c_0215 : ZMod 4 → Fin 7 := ![0, 2, 1, 5]
private def U_124_1456_pmm : Finset (Fin 9) := {0, 1}
private def Dn_124_1456_pmm : Finset (Fin 9) := {2, 3, 4, 5, 6, 7, 8}

private theorem c_0215_inj : Function.Injective c_0215 := by decide
private theorem cyc_124_1456_pmm : S0xCycUD s0x_S29 c_0215 U_124_1456_pmm Dn_124_1456_pmm := by decide

end Minimality.NF29
