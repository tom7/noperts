module

public import Minimality.Type29.Final
public import Minimality.Type29.EdgeStrata
public import Minimality.Type29.SlabAH
public import Minimality.Type29.SlabTlt
public import Minimality.Type29.WallOrd

/-!
# Type 29: the flat assembly

`type29_domain_false` closes class K1a on the obtuse corner `OB6` off `Z`, and `type29_K1_OB6_false` all of class K1
there (K1b by the mirror labelling).  The only inputs are the five facts of `StageGDomain`.  The first derives the hypotheses of
`Final.stageG_false` one after another, each by a standalone wall lemma from earlier ones.
-/

@[expose] public section

noncomputable section

open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29
open scoped RealInnerProductSpace

namespace Minimality.H29

/-- **Type 29, flat assembly of the stage-G walls**: class K1a on `OB6` off `Z` contains no nopert.  One `have` per hypothesis of `Final.stageG_false`. -/
private theorem type29_domain_false {x : Fin 7 → ℝ³} {N : NF29 x} (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) :
    False := by
  have hR : H29GenResid N.facets := by_contra fun h => hN.2 (h29g_rule_hasInwardMotion N.facets h)
  have hC := not_cellIII_of_genResid N hD.hOB hR
  have ht := SlabT.t_lt_one N hN hD
  have ha := (Minimality.SlabAH.slab N hN hD).1
  have hW5 := PRows.not_regionW5N_of hN hD
  have hE36 := Edge36.edge36N_of N hN hD.ha2 hD.hb0 hD.hOB ht
  have hP1 := Planes.p1456N_of hN hD ht ha
  have hP2 := Planes.p356N_of hN hD ht ha
  have hWs := Chamber.walls_of N hN hD (not_cellV_of_genResid N hD hR) ht ha
  have hWM := ChamberMH.wallMH_of N hN hD hC ht ha hP1
  have hWA := ChamberHA.wallHA_of N hN hD ht ha hP1 hWM
  have hWG := ChamberGA.wallGA_of N hN hD hC ht ha hP1 hE36 hWA
  have hWJ := ChamberJ.wallJ_of N hN hD ht hWM hWA
  have hOr := WallOrd.wallOrd_of N hN hD ht hC hW5 hWM hWA
  have hQ1 := TieS1.wallQ1_of N hN hD
  have hWC := WallCK.wallCKN_of hN hD ht ha hC hP1
  have hWE01 := WallE01.wallE01_of N hN hD hWA hWC
  have hWOS := OrdStrict.wallOrdS_of N hN hD hOr hWM hWA
  have hH4U := WallH4U.wallH4U_of N hN hD ht hP2 hWA
  have hUU := WallH4U.wallUU_of N hN hD hP2 hWA hH4U
  exact Final.stageG_false hN hD (Minimality.EdgeStrata.h0_le_one N hN hD) ht hWs hWM hWA hWG hWJ hQ1 hWC hWE01 hWOS hH4U hUU

private theorem sigma_V {x : Fin 7 → ℝ³} (N : NF29 x) : N.sigma.V = -N.V := by
  unfold NF29.V
  change N.h2 * (1 - N.b0 - N.a0) - N.h0 * (1 - N.b2 - N.a2) = _
  ring

/-- **Type 29, class K1 on the obtuse corner, off `Z`**: no nopert.  The mirror labelling reduces K1b to K1a. -/
theorem type29_K1_OB6_false {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x))
    (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) : False := by
  rcases hK1 with ⟨ha, hb, hv⟩ | ⟨ha, hb, hv⟩
  · exact type29_domain_false (N := N) hN ⟨ha, hb, hv, hOB, hZ⟩
  · refine type29_domain_false (N := N.sigma) ((image_sigma29 x).symm ▸ hN)
      ⟨hb, ha, by rw [sigma_V]; exact neg_neg_of_pos hv,
        ⟨hOB.2.1, hOB.1, (real_inner_comm _ _).le.trans hOB.2.2⟩, ?_⟩
    rintro ⟨h35, h34, h54⟩
    exact hZ ⟨h34, h35, (real_inner_comm _ _).trans h54⟩

end Minimality.H29
