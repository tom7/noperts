module

public import Minimality.Type24Hole
public import Minimality.PlateRule
public import Minimality.Type24Regions
public import Minimality.Type24ROffTie
public import Minimality.Type24A1Closed
public import Minimality.Type24A2Band
public import Minimality.Type24Wlog
public import Minimality.Type24BSharp
public import Minimality.Type24BUstar2
public import Minimality.Type24W63Radon
public import Minimality.Type24C3One
public import Minimality.M4Sym24
public import Minimality.Type24Z0
public import Minimality.Type24SAT.K24.Par2546
public import Minimality.Type24E23

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0

namespace Minimality.T24

/-!
# Type 24: the reduction to `Hole24`

`type24_rupert_or_hole`: a type-24 solid is Rupert or lies in `Hole24`, from
1. `Z0.rupert_or_resid24_noFacetCell` (SAT, no facet cell),
2. `Minimality.isRupert_type24_outside_Cbar''` (closes `¬ CbarIn`, Lemma CV),
3. the generic leaves (face chord, lex cell, split cell, Edge-Plane),
4. `Q45.q45_half_cell` (closes `Q45-Half` off `Q45Special'`).
-/

/-- **`HoleLeaf`**: the generic part of the hole.  Inside `C̄`; no facet cell (one facet front, all its edge
neighbours back); no face-chord view on any facet; no lexicographic closed cell (`k ≥ 4`); no split cell
(`k ≥ 3`); no Edge-Plane view (`Gen.EdgePlaneAny`, a first-order free view by the Edge-Plane Lemma).  Stated for an
arbitrary facet witness `F` (no `fs`). -/
def HoleLeaf (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CbarIn x ∧ ¬ FacetCellF F ∧ ¬ Gen.AnyFaceChord F ∧ ¬ Gen.LexAny F ∧ ¬ Gen.SplitAny F ∧ ¬ Gen.EdgePlaneAny x

/-- **The type-24 hole**: the generic leaf negations `HoleLeaf`, the SAT residual `Resid24`, and, on `Q45HalfPred`,
the special locus `Q45Special'`. -/
def Hole24 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  HoleLeaf x F ∧ Resid24 x ∧ (Q45HalfPred F → Q45.Q45Special' F)

/-- Main type-24 reduction: every type-24 solid is Rupert or lies in `Hole24` (for some facet witness
`mkFac24 fs hh`). -/
theorem type24_rupert_or_hole {x : Fin 7 → ℝ³}
    (fA fB fC fD fE fF fG fH fI : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 2} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 2} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({0, 1, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({0, 1, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hC : ∀ i, (i ∈ ({1, 2, 6} : Finset (Fin 7)) → fC (x i) = 0) ∧
      (i ∉ ({1, 2, 6} : Finset (Fin 7)) → fC (x i) < 0))
    (hD : ∀ i, (i ∈ ({2, 3, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({2, 3, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 4, 6} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 4, 6} : Finset (Fin 7)) → fE (x i) < 0))
    (hF : ∀ i, (i ∈ ({0, 2, 5} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({0, 2, 5} : Finset (Fin 7)) → fF (x i) < 0))
    (hG : ∀ i, (i ∈ ({0, 3, 4, 5} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({0, 3, 4, 5} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) < 0))
    (hI : ∀ i, (i ∈ ({3, 4, 6} : Finset (Fin 7)) → fI (x i) = 0) ∧
      (i ∉ ({3, 4, 6} : Finset (Fin 7)) → fI (x i) < 0)) :
    IsRupert (univ.image x) ∨
      ∃ hh : ∀ t i, (i ∈ s0x_S24 t → ![fA, fB, fF, fG, fE, fC, fH, fD, fI] t (x i) = 0) ∧
        (i ∉ s0x_S24 t → ![fA, fB, fF, fG, fE, fC, fH, fD, fI] t (x i) < 0),
        Hole24 x (mkFac24 ![fA, fB, fF, fG, fE, fC, fH, fD, fI] hh) := by
  have hh : ∀ t i, (i ∈ s0x_S24 t → ![fA, fB, fF, fG, fE, fC, fH, fD, fI] t (x i) = 0) ∧
      (i ∉ s0x_S24 t → ![fA, fB, fF, fG, fE, fC, fH, fD, fI] t (x i) < 0) := by
    intro t i
    fin_cases t
    exacts [hA i, hB i, hF i, hG i, hE i, hC i, hH i, hD i, hI i]
  by_cases hEP : Gen.EdgePlaneAny x
  · exact Or.inl (Gen.edgePlaneAny_isRupert hEP)
  rcases rupert_or_resid24_noFacetCell fA fB fC fD fE fF fG fH fI hA hB hC hD hE hF hG hH hI with
    hRup | ⟨hres, hz⟩
  · exact Or.inl hRup
  by_cases hCbar : CbarIn x
  swap
  · exact Or.inl (Minimality.isRupert_type24_outside_Cbar''
      (Minimality.Type24.ofAffine x fA fB fC fD fE fF hA hB hC hD hE hF) hCbar)
  set F := mkFac24 ![fA, fB, fF, fG, fE, fC, fH, fD, fI] hh with hFdef
  by_cases hAfc : RCell.AnyFaceChord F
  · exact Or.inl (RCell.anyFaceChord_isRupert F hAfc)
  by_cases hLex : RCell.LexAny F
  · exact Or.inl (RCell.lexAny_isRupert F hLex)
  by_cases hSp : RCell.SplitAny24 F
  · exact Or.inl (RCell.splitAny24_isRupert F hSp)
  have hfc : ¬ FacetCellF F := fun h => hz ((facetCellF_iff_facetCell24 _ hh).1 h)
  by_cases hHalf : Q45HalfPred F
  · rcases Q45.q45_half_cell F hHalf with hRup | hS
    · exact Or.inl hRup
    · exact Or.inr ⟨hh, ⟨hCbar, hfc, hAfc, hLex, hSp, hEP⟩, hres, fun _ => hS⟩
  · exact Or.inr ⟨hh, ⟨hCbar, hfc, hAfc, hLex, hSp, hEP⟩, hres, fun h => absurd h hHalf⟩

end Minimality.T24
