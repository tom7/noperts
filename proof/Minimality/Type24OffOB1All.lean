module

public import Minimality.Type24OffOB1DW9
public import Minimality.Type24OffOB1Edge
public import Minimality.Type24OffOB1IB4
public import Minimality.Type24OffOB1IJ64F
public import Minimality.Type24OffOB1IK0N
public import Minimality.Type24Cell
public import Minimality.Type24OffOB1Res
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
public import Minimality.Type24OffOB1T234N
public import Minimality.Type24OffOB1DW
public import Minimality.M4Type24
public import Minimality.Type24OB1T1
public import Minimality.Type24OB1T3

/-!
# Type 24 off-`OB1` combined open Prop (`Q45ResWAll`, `OpenSpecialAll`) and full chains

Combines the six parallel off-`OB1` narrowing lineages into one residue `Q45ResWAll` and one open Prop
`OpenSpecialAll`, proved equivalent to their common ancestor `OpenSpecialR2U` (`openSpecialAll_iff_R2U`), and
assembles the full `Open24Rupert` chains with both `CellCoverEmpty*` and the `OB1` exhaustion (`OB1HoleCore`,
`OB1ResidueEmpty`, `OB1Close`, `OB1OpenEmpty`).

## Remaining conjunct letters in `Q45ResWAll F`

* `Q45ResWR2Z F` (`Minimality/Type24OffOB1DW9.lean`): double-wall piece empty (`a₄ = 1 → a₅ = 1 → False`) on top of
  `Q45ResWR2Y` (double-wall `DwRA45` / `F` / `G` / `M` closures).
* `Q45ResWR33 F` (`Minimality/Type24OffOB1Edge.lean`): `E26` lineage (`E26M28Res`: `A > 0 ∧ B ≤ 0` and edge-`26` tie
  closures) on top of `Q45ResWR27`.
* `Q45ResWR34 F` (`Minimality/Type24OffOB1Edge.lean`): `Bs1` lineage (`Bs1Res4`: `D < 0 ∨ τ = 0` on `s = 1` / `t = 1`
  sides of `Bs1Res3`) on top of `Q45ResWR14`.
* `Q45ResWR24 F` (`Minimality/Type24OffOB1IB4.lean`): `B2C` lineage (`¬ T234BrL` and `B2CJRes`, main and mirror) on
  top of `Q45ResWR21`.
* `Q45ResWR38 F` (`Minimality/Type24OffOB1IJ64F.lean`): `J64` lineage (`J64RightF`: double wall of the right-angle
  ties narrowed, main and mirror) on top of `Q45ResWR31`.
* `Q45ResWR42 F` (`Minimality/Type24OffOB1IK0N.lean`): `K0` lineage (`K0N0Res`: `V2` view on the `K0` tie with
  `zK₄ ≤ 0`) on top of `Q45ResWR41`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-! ## Combined residue `Q45ResWAll` and inclusion from `Q45ResWR2U` -/

/-- Conjunction of the six parallel off-`OB1` head residues (`R2Z`, `R33`, `R34`, `R24`, `R38`, `R42`). -/
def Q45ResWAll (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2Z F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧ Q45ResWR38 F ∧ Q45ResWR42 F

/-- Extract the common ancestor `Q45ResWR2U` from `Q45ResWAll` (via the `R2Z` spine). -/
theorem q45ResWR2U_of_all {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll F) : Q45ResWR2U F :=
  h.1.1.1.1.1.1

/-- [PROVED] Under the frame signs, `¬ OB1 x`, and `HoleFull x F`, every `Q45ResWR2U` point lies in all six
head residues (`Q45ResWAll`). -/
theorem q45ResWAll_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll F := by
  have hC : CbarIn x := hF.1.1
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  have hE : ¬ Gen.EdgePlaneAny x := hF.1.2.2.2.2.2.2
  have hR2V : Q45ResWR2V F :=
    ⟨hr, dwRA45_of_resQU hO b1 b2 b3 b4 ⟨hr.1.1, hr.2⟩ hF⟩
  have hR2W : Q45ResWR2W F :=
    ⟨hR2V, dwRA45F_of_resQV b1 b2 ⟨⟨hR2V.1.1.1, hR2V.1.2⟩, hR2V.2⟩ hF⟩
  have hR2X : Q45ResWR2X F :=
    ⟨hR2W, dwRA45G_of_resQW b1 b2 ⟨⟨⟨hR2W.1.1.1.1, hR2W.1.1.2⟩, hR2W.1.2⟩, hR2W.2⟩ hF⟩
  have hR2Y : Q45ResWR2Y F :=
    ⟨hR2X, dwRA45M_of_resQX ⟨⟨⟨⟨hR2X.1.1.1.1.1, hR2X.1.1.1.2⟩, hR2X.1.1.2⟩, hR2X.1.2⟩, hR2X.2⟩ hF⟩
  have hR2Z : Q45ResWR2Z F :=
    ⟨hR2Y, fun hw4 hw5 => dw_piece_empty hO
      ⟨⟨⟨⟨⟨hR2Y.1.1.1.1.1.1, hR2Y.1.1.1.1.2⟩, hR2Y.1.1.1.2⟩, hR2Y.1.1.2⟩, hR2Y.1.2⟩, hR2Y.2⟩ hF hw4 hw5⟩
  have hR3 : Q45ResWR3 F := q45ResWR3_of_R2U h4 h5 b3 b4 hr
  have hR4 : Q45ResWR4 F := q45ResWR4_of_R3 hR3
  have hR33 : Q45ResWR33 F := by
    have h7 := q45ResWR7_of_R4 h4 h5 b3 b4 hR4
    have h10 := q45ResWR10_of_R7 b1 b2 b3 b4 h7 hL
    have h12 := q45ResWR12_of_R10 h4 h5 b1 b2 h10 hL
    have h16 := q45ResWR16_of_R12 h12 hL
    have h20 := q45ResWR20_of_R16 h16 hL
    have h23 := q45ResWR23_of_R20 h20 hL
    have h27 := q45ResWR27_of_R23 h23 hL
    exact q45ResWR33_of_R27 h4 h5 h27 hL
  have hR6 : Q45ResWR6 F := q45ResWR6_of_R3 h4 h5 b3 b4 hL hR3
  have hR14 : Q45ResWR14 F := q45ResWR14_of_R6 hL hR6
  have hR34 : Q45ResWR34 F := q45ResWR34_of_R14 hL hR14
  have hR24 : Q45ResWR24 F := by
    have h15 := q45ResWR15_of_R4 hR4
    have h17 := q45ResWR17_of_R15 h15
    have h21 := q45ResWR21_of_R17 h4 h5 hL h17
    exact q45ResWR24_of_R21 h4 h5 hL h21
  have hR38 : Q45ResWR38 F := by
    have h5' := q45ResWR5_of_R3 hR3 hF
    have h8 := q45ResWR8_of_R5 h5' hF
    have h13 := q45ResWR13_of_R8 h8 hF
    have h18 := q45ResWR18_of_R13 h13 hF
    have h25 := q45ResWR25_of_R18 h18 hF h4 h5 b1 b2 b3 b4
    have h29 := q45ResWR29_of_R25 h25 hF h4 h5
    have h31 := q45ResWR31_of_R29 h29 hF h4 h5
    exact q45ResWR38_of_R31 h31 hF
  have hR42 : Q45ResWR42 F := by
    have h9 : Q45ResWR9 F := ⟨hR6, k0PeakRes_of F hL⟩
    have h11 := q45ResWR11_of_R9 h4 b3 hL h9
    have h19 := q45ResWR19_of_R11 h4 b3 hL h11
    have h22 := q45ResWR22_of_R19 hO h4 hL h19
    have h26 := q45ResWR26_of_R22 hO h4 h5 hL h22
    have h28 := q45ResWR28_of_R26 hC h26
    have h30 := q45ResWR30_of_R28 hC h4 b3 hL h28
    have h32 := q45ResWR32_of_R30 hO hC h4 hL h30
    have h35 := q45ResWR35_of_R32 h4 b3 hL h32
    have h36 := q45ResWR36_of_R35 hO hC h4 b3 hL h35
    have h37 := q45ResWR37_of_R36 h4 hL h36
    have h39 := q45ResWR39_of_R37 h4 b3 hL h37
    have h40 := q45ResWR40_of_R39 h4 b3 hL h39
    have h41 := q45ResWR41_of_R40 h4 b3 hL hE h40
    exact q45ResWR42_of_R41 h4 b3 hL h41
  exact ⟨hR2Z, hR33, hR34, hR24, hR38, hR42⟩

/-! ## Combined off-`OB1` open Prop `OpenSpecialAll` -/

/-- [OPEN] **The combined off-`OB1` Prop**: `OpenSpecialR2U` with `Q45ResWAll` in place of `Q45ResWR2U`
(equivalent to `OpenSpecialR2U`: `openSpecialAll_iff_R2U`). -/
def OpenSpecialAll : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll ↔ OpenSpecialR2U` (`q45ResWAll_of_R2U` and `q45ResWR2U_of_all`). -/
theorem openSpecialAll_iff_R2U : OpenSpecialAll ↔ OpenSpecialR2U :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR2U_of_all hr) hF⟩

/-- [PROVED] `OpenSpecialAll → OpenSpecialQU`. -/
theorem openSpecialQU_of_All (h : OpenSpecialAll) : OpenSpecialQU :=
  openSpecialQU_of_R2U (openSpecialAll_iff_R2U.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All (h1 : OpenOB1) (h2 : OpenSpecialAll) : Open24Rupert :=
  open24Rupert_of_split_QU h1 (openSpecialQU_of_All h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll`. -/
theorem open24Rupert_of_cellCoverEmpty28_All (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R2U hN (OSpec.openSpecialAll_iff_R2U.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialAll`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_All (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialAll) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R2U hN (OSpec.openSpecialAll_iff_R2U.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialAll`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_All (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialAll) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R2U hN (OSpec.openSpecialAll_iff_R2U.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll) : Open24Rupert :=
  OSpec.open24Rupert_of_split_All (openOB1_of_ob1HoleCore h1) h2

/-- [PROVED] `OB1ResidueEmpty` + `OSpec.OpenSpecialAll` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1ResidueEmpty_All (h1 : OB1ResidueEmpty) (h2 : OSpec.OpenSpecialAll) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All (ob1HoleCore_iff_residueEmpty.2 h1) h2

/-- [PROVED] `OB1Close` + `OSpec.OpenSpecialAll` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1Close_All (h1 : OB1Close) (h2 : OSpec.OpenSpecialAll) : Open24Rupert :=
  OSpec.open24Rupert_of_split_All (openOB1_of_ob1Close h1) h2

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll) : Open24Rupert :=
  OSpec.open24Rupert_of_split_All (openOB1_of_openEmpty h1) h2

end Minimality.T24.Cell
