module

public import Minimality.CapKOB1
public import Minimality.Cell3
public import Minimality.G11bCells2
public import Minimality.G11bN3Close
public import Minimality.G11bN3Tie
public import Minimality.G13Final
public import Minimality.G13NoAlt
public import Minimality.G13Tie
public import Minimality.G13TieC
public import Minimality.MidAssembly
public import Minimality.MidG0
public import Minimality.MidG0Seam
public import Minimality.MidG0SeamR
public import Minimality.MidG0SeamT1
public import Minimality.MidG0SeamT1B
public import Minimality.MidG0SeamT1H
public import Minimality.MidTwoView
public import Minimality.OffBandDepths
public import Minimality.OffBandSeamTie
public import Minimality.OffBandShape
public import Minimality.OffBandT2Free
public import Minimality.OffBandT2Pa
public import Minimality.OffBandT2Res10
public import Minimality.OffBandT2Res11
public import Minimality.OffBandT2Res12
public import Minimality.OffBandT2Res13
public import Minimality.OffBandT2Res4
public import Minimality.OffBandT2Res5
public import Minimality.OffBandT2Res6
public import Minimality.OffBandT2Res7
public import Minimality.OffBandT2Res8
public import Minimality.OffBandT2Res9
public import Minimality.OffBandT2X0Corner
public import Minimality.OffBandTies
public import Minimality.OffBandWlog
public import Minimality.OpenSeven
public import Minimality.SeamT1Closed
public import Minimality.SeamT1Strata
public import Minimality.SeamT1Wire
public import Minimality.TailAssembly
public import Minimality.TailBandC3
public import Minimality.TailBandTie
public import Minimality.TailBandTies
public import Minimality.TailBandTriple
public import Minimality.TailLam2Split
public import Minimality.Type24CorePieces33
public import Minimality.Type24EPFacet
public import Minimality.Type24EPQuad
public import Minimality.Type24EPQuadPar
public import Minimality.Type24OB1U
public import Minimality.Type24OB1U2
public import Minimality.Type24OB1U3
public import Minimality.Type24OB1UWire
public import Minimality.Type24OB1UWire2
public import Minimality.Type24OB1UWire3

@[expose] public section

/-! Registry of named Props that are closed in the tree (generated 12-17 by w727/closedprops: TABLE.txt,
INTERESTING.txt). `cl_k` states each closed / closed-by-chain parameter-free Prop as a theorem so that people and
search can see it. -/

namespace Minimality.ClosedProps

theorem cl_0 : CapKOB1.CapK := CapKOB1.capK
theorem cl_1 : Minimality.G11bCells2.G11bResN3neg := Minimality.G11bN3Close.g11bResN3neg
theorem cl_2 : Minimality.G11bCells2.G11bResN3zero := Minimality.G11bN3Tie.g11bResN3zero
theorem cl_3 : Minimality.G11bN3Close.G11bResN3zeroTie := Minimality.G11bN3Tie.g11bResN3zeroTie
theorem cl_4 : Minimality.G13NoAlt.G13WeakNoAltSliver := Minimality.G13FinalProof.g13WeakNoAltSliver_proof
theorem cl_5 : Minimality.G13NoAlt.G13WeakNoAltSliver' := Minimality.G13FinalProof.g13WeakNoAltSliver'_proof
theorem cl_6 : Minimality.G13Tie.G13TieC := Minimality.G13TieCProof.g13TieC_proof
theorem cl_7 : Minimality.G13Tie.G13TieC' := Minimality.G13TieCProof.g13TieC'_proof
theorem cl_8 : Minimality.MidAssembly.MidT056ObtuseOpen := Minimality.MidAssembly.midT056ObtuseOpen
theorem cl_9 : Minimality.MidAssembly.MidTieOpen := Minimality.MidTwoView.midTieOpen_s173
theorem cl_10 : Minimality.MidAssembly.MidS12ZeroOpen := Minimality.MidTwoView.midS12ZeroOpen_s173
theorem cl_11 : Minimality.MidG0Seam.MidG0SeamT056 := Minimality.MidG0Seam.midG0SeamT056
theorem cl_12 : Minimality.MidG0SeamR.MidG0SeamR6 := Minimality.Cell3.midR6_closed
theorem cl_13 : Minimality.MidG0SeamT1B.MidG0SeamRT1H := Minimality.MidG0SeamT1B.midG0SeamRT1H_proof
theorem cl_14 : Minimality.OffBandDepths.OffBandStrict4 := Minimality.OffBandDepths.offBandStrict4_proof
theorem cl_15 : Minimality.OffBandDepths.OffBandTie26 := Minimality.OffBandTies.offBandTie26_proof
theorem cl_16 : Minimality.OffBandT2Free.P4AtPa := Minimality.OffBandT2Pa.p4AtPa
theorem cl_17 : Minimality.OffBandT2Res13.OffBandT2Residual13 := Minimality.OffBandT2X0Corner.residual13_holds
theorem cl_18 : Minimality.OffBandWlog.OffBandHalf := Minimality.Cell3.offBandHalf_closed
theorem cl_19 : Minimality.OpenSeven.TailClassBOffBandOpen := Minimality.Cell3.tailClassBOffBand_closed
theorem cl_20 : Minimality.OpenSeven.SeamT1GeNeg' := Minimality.SeamT1Closed.seamT1GeNeg'_proof
theorem cl_21 : Minimality.SeamT1Wire.SeamT1SOne := Minimality.SeamT1Strata.seamT1SOne_proof
theorem cl_22 : Minimality.SeamT1Wire.SeamT1AeqB := Minimality.SeamT1Strata.seamT1AeqB_proof
theorem cl_23 : Minimality.TailBandC3.TailBandTripleC3TieOpen := Minimality.TailBandTie.tailBandTripleC3Tie_proof
theorem cl_24 : Minimality.T24.EPF.QuadFacetEP := Minimality.T24.EPQP.quadFacetEP_all
theorem cl_25 : Minimality.T24.EPQ.QuadFacetEPPar := Minimality.T24.EPQP.quadFacetEPPar
theorem cl_26 : Minimality.T24.Cell.OB1UB43 := Minimality.T24.Cell.ob1UB43_holds
theorem cl_27 : Minimality.T24.Cell.OB1UCross := Minimality.T24.Cell.crw_ob1UCross
theorem cl_28 : Minimality.T24.Cell.OB1UTieWR := Minimality.T24.Cell.hs_ob1UTieWR
theorem cl_29 : Minimality.T24.Cell.OB1UF4Crown := Minimality.T24.Cell.f4w_ob1UF4Crown
theorem cl_30 : Minimality.MidG0SeamT1.MidG0SeamRT1 := Minimality.MidG0SeamT1B.midG0SeamRT1_of_H cl_13
theorem cl_31 : Minimality.OffBandShape.OffBandStrict := Minimality.OffBandDepths.offBandStrict_of_tie26 cl_15
theorem cl_32 : Minimality.OffBandT2Res12.OffBandT2Residual12 := Minimality.OffBandT2Res13.residual12_of_residual13 cl_17
theorem cl_33 : Minimality.OffBandWlog.OffBandSeamTie := Minimality.OffBandSeamTie.offBandSeamTie_of cl_20
theorem cl_34 : Minimality.TailBandTriple.TailBandTripleOpen := Minimality.TailBandC3.tailBandTriple_of cl_23
theorem cl_35 : Minimality.T24.Cell.OB1UTieWW := Minimality.T24.Cell.ob1u3_tieWW_of_R cl_28
theorem cl_36 : Minimality.MidG0SeamR.MidG0SeamRG0 := Minimality.MidG0SeamT1.midG0SeamRG0_of cl_30
theorem cl_37 : Minimality.OffBandT2Res11.OffBandT2Residual11 := Minimality.OffBandT2Res12.residual11_of_residual12 cl_32
theorem cl_38 : Minimality.OffBandWlog.OffBandL := Minimality.OffBandWlog.offBandL_of cl_18 cl_33
theorem cl_39 : Minimality.TailBandTies.TailBandDepthTieOpen := Minimality.TailBandTriple.tailBandDepthTie_of cl_34
theorem cl_40 : Minimality.MidG0Seam.MidG0SeamR := Minimality.MidG0SeamR.midG0SeamR_of cl_12 cl_36
theorem cl_41 : Minimality.OffBandT2Res10.OffBandT2Residual10 := Minimality.OffBandT2Res11.residual10_of_residual11 cl_37
theorem cl_42 : Minimality.OpenSeven.TailClassBBandOpen := Minimality.TailBandTies.tailClassBBand_of' cl_39
theorem cl_43 : Minimality.MidG0.MidG0Seam := Minimality.MidG0Seam.midG0Seam_of cl_40 cl_11
theorem cl_44 : Minimality.OffBandT2Res9.OffBandT2Residual9 := Minimality.OffBandT2Res10.residual9_of_residual10 cl_41
theorem cl_45 : Minimality.TailLam2Split.TailClassBCoreOpen := Minimality.OpenSeven.tailClassBCore_of cl_42 cl_19
theorem cl_46 : Minimality.MidAssembly.MidG0Open := Minimality.MidG0.midG0Open_of_seam cl_43
theorem cl_47 : Minimality.OffBandT2Res8.OffBandT2Residual8 := Minimality.OffBandT2Res9.residual8_of_residual9 cl_44
theorem cl_48 : Minimality.TailAssembly.TailClassBOpen := Minimality.TailLam2Split.tailClassB_of cl_45
theorem cl_49 : Minimality.OffBandT2Res7.OffBandT2Residual7 := Minimality.OffBandT2Res8.residual7_of_residual8 cl_47
theorem cl_50 : Minimality.OffBandT2Res6.OffBandT2Residual6 := Minimality.OffBandT2Res7.residual6_of_residual7 cl_49
theorem cl_51 : Minimality.OffBandT2Res5.OffBandT2Residual5 := Minimality.OffBandT2Res6.residual5_of_residual6 cl_50
theorem cl_52 : Minimality.OffBandT2Res4.OffBandT2Residual4 := Minimality.OffBandT2Res5.residual4_of_residual5 cl_51
theorem cl_53 : Minimality.OffBandTies.OffBandETieLow := Minimality.OffBandT2Res4.offBandETieLow_of_residual4 cl_52
theorem cl_54 : Minimality.OffBandShape.OffBandETie := Minimality.OffBandTies.offBandETie_of_low cl_53


end Minimality.ClosedProps
