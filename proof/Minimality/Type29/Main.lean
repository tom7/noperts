module

public import Minimality.Type29.StageGOpen
public import Minimality.Type29.StageGTies
public import Minimality.Type29.SlabTlt
public import Minimality.Type29.SlideRegion
public import Minimality.Type29.PRows
public import Minimality.Type29.Edge36
public import Minimality.Type29.Planes
public import Minimality.Type29.Chamber
public import Minimality.Type29.ChamberMH
public import Minimality.Type29.ChamberHA
public import Minimality.Type29.TieS1
public import Minimality.Type29.ChamberGA
public import Minimality.Type29.Transport
public import Minimality.Type29.ChamberB
public import Minimality.Type29.ChamberJ
public import Minimality.Type29.TieS1b
public import Minimality.Type29.FarRegion
public import Minimality.Type29.PlanarRegion
public import Minimality.Type29.WallOrd
public import Minimality.Type29.TieS1c
public import Minimality.Type29.WallM
public import Minimality.Type29.WallH4
public import Minimality.Type29.WallCK
public import Minimality.Type29.WallE01
public import Minimality.Type29.OrdStrict
public import Minimality.Type29.Tie356
public import Minimality.Type29.Consolidate
public import Minimality.Type29.WallH4U
public import Minimality.Type29.WallM1K
public import Minimality.Type29.WallA185
public import Minimality.Type29.WallQ59
public import Minimality.Type29.Row18
public import Minimality.Type29.PerpV
public import Minimality.Type29.BranchK1
public import Minimality.Type29.CoreRows
public import Minimality.Type29.WallAK
public import Minimality.Type29.WallQ72
public import Minimality.Type29.WallTau
public import Minimality.Type29.Final

/-!
# Type 29: the flat assembly

`type29_remaining_false'` closes the outstanding type-29 case: it derives the hypotheses of
`Final.stageG_false` one after another, each by a standalone wall lemma from earlier ones.
-/

@[expose] public section

noncomputable section

open Finset
open Minimality.H29

namespace Minimality.H29

/-- **Type 29, flat assembly of the stage-G walls**: the outstanding case in its canonical corner
labeling is contradictory.  One `have` per hypothesis of `Final.stageG_false`. -/
theorem type29_remaining_false' {x : Fin 7 → ℝ³} {N : NF29 x}
    (hN : IsNopert (univ.image x)) (h : CapSandwichHole29 N)
    (_hArc : ForwardArcResidual29 N) (_hWall : WallAdjacentResidual29 N) : False := by
  have hD := h.1.1.stageGDomain
  have hC := not_stageGCells_of_genResid N hN hD h.1.1.genResid
  have hT := edgeTieResid N hN hD
  have ht := SlabT.t_lt_one N hN hD
  have ha := SlabT.a2_add_h2_le_one_of hT ht
  have hR := SlidePerp.not_regionSlidePerp_of hN hD ht
  have hW5 := PRows.not_regionW5N_of hN hD
  have hE36 := Edge36.edge36N_of N hN hD.ha2 hD.hb0 hD.hOB ht
  have hP1 := Planes.p1456N_of hN hD ht ha
  have hP2 := Planes.p356N_of hN hD ht ha
  have hWs := Chamber.walls_of N hN hD hC ht ha
  have hWM := ChamberMH.wallMH_of N hN hD hC ht ha hP1
  have hWA := ChamberHA.wallHA_of N hN hD ht ha hP1 hWM
  have hWS := TieS1.wallS1_of N hN hD ha
  have hWG := ChamberGA.wallGA_of N hN hD hC ht ha hP1 hE36 hWA
  have hTr := Transport.not_regionTrN_of hN hD
  have hWB := ChamberB.wallB_of N hN hD ht hWM hWA hWG
  have hWJ := ChamberJ.wallJ_of N hN hD ht ha hWM hWA
  have hWT := TieS1b.wallS1b_of N hN hD hWS
  have hFR := FarRegion.regionFar_false N hN hD.hOB hD.ha2 hD.hb0
  have hPl := PlanarRegion.regionPlanar_false N hN hD.hOB hD.ha2 hD.hb0
  have hOr := WallOrd.wallOrd_of N hN hD ht hC hW5 hWM hWA
  have hQ1 := TieS1c.wallQ1_of N hN hD hWS hWT
  have hWMm := WallM.wallM_of N hN hD ht hTr hWM hWA hOr
  have hWH4 := WallH4.wallH4_of N hN hD hP2 hWA hWB
  have hWC := WallCK.wallCKN_of hN hD ht ha hC hP1
  have hWE01 := WallE01.wallE01_of N hN hD hWA hWC
  have hWOS := OrdStrict.wallOrdS_of N hN hD hOr hWM hWA
  have hWH4S := Tie356.wallH4S_of N hN hD ht hWA hWH4
  have hWU := Consolidate.wallUS_of N hN hD hP2 hWA hWH4S
  have hCF := Consolidate.wallFarS_of N hN hD ht hFR hWM hWA hWOS hWMm hWH4S hWU
  have hCK2 := Consolidate.wallK2S_of N hN hD ht hWA hWOS hWMm hWH4S hWU hCF hWC
  have hCSZ := Consolidate.wallSZS_of N hN hD ht hPl hWM hWA hWOS hWMm hWH4S hWU hWC hCK2
  have hH4U := WallH4U.wallH4U_of N hN hD ht hP2 hWA hWH4S
  have hUU := WallH4U.wallUU_of N hN hD hP2 hWA hH4U
  have hM1K := WallM1K.wallM1K_of N hN hD ht hWM hWA hWOS hWC hH4U hUU hWG
  have hGN := WallA185.wallGN_of N hN hD ht hWM hWA hWG hWOS hWC hH4U hUU
  have hHKC := WallA185.wallHKC_of N hN hD ht
  have h14 := WallA185.wall14N_of N hN hD ht hWM hWA hWG hWOS hWC hH4U hUU
  have hMB := WallQ59.wallMB_of hN hD hWB hH4U hUU
  have hPV := PerpV.wallPerpV_of N hN hD ht hWM hWA hWG hWOS hWC hH4U hUU hMB hCK2
  have hBK1 := BranchK1.wallBranchK1_of N hN hD ht hWM hWA hWG hWOS hWC hH4U hUU hMB hCK2 hCSZ
  have hCR := CoreRows.coreRows_of N hN hD ht hWM hWA hWG hWOS hWC hH4U hUU hMB hCK2
  have hAK := WallAK.wallAK_of N hN hD ht hWA hWOS hGN hCR hPV hBK1
  have hA28 := WallQ72.wallA28_root N hN hD ht hWM hWA hWOS hGN hCR hWMm hH4U hUU hCF hCK2 hCSZ hWE01 hAK
  have hTau := WallTau.wallTau_of N hN hD ht hWM hWA hWOS hGN hUU hCK2
  exact Final.stageG_false hN hD hC hT.h0 ht hP2 hWs hWM hWA hWG hWJ hQ1 hWMm hWC hWE01 hWOS hCF hCK2 hCSZ
    hH4U hUU hM1K hGN hHKC h14 hPV hBK1 hCR hAK hA28 hTau

end Minimality.H29
