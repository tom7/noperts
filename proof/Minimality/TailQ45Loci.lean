/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailLam2Split
public import Minimality.Q45
public import Minimality.Type24HoleReduce
public import Minimality.Type24CornerOpen
public import Minimality.TailSplit
public import Minimality.TailK2Wire
public import Minimality.TailK2Close
public import Minimality.Type24SAT.Facets24

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailQ45Loci

open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Corner
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailK2Close
  Minimality.TailLam2Split Minimality.T24.Q45

/-! ### 1. Extracting `Q45Special'` from `CoreRestDomain` + `Q45HalfPred` -/

/-- On `CoreRestDomain` inside `Q45HalfPred`, `Hole24.Region24` forces `Q45.Q45Special' F`. -/
theorem q45Special_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hq : Q45HalfPred F) : Q45Special' F := by
  rcases hdom.2.1.2.2.2 with ⟨_, hsp⟩ | ⟨hnq, _⟩
  · exact hsp
  · exact absurd hq hnq

/-! ### 2. Named locus `Prop`s for every special-position locus of `Q45Special'` -/

abbrev LocusOpen (P : (x : Fin 7 → ℝ³) → S0xFac 9 s0x_S24 x → Prop) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F →
      0 ≤ LamD (Yf x) → 0 ≤ Lam2 x → P x F → IsRupert (univ.image x)

/-- S3 locus (shared across all 6 `Q45Special'` branches): `F.f 3 (x 2) = F.f 3 (x 6)`. -/
def TailQ45Locus_S3Open : Prop := LocusOpen (fun _ F => Q45S3Locus F)

/-- Tie loci (6 loci). -/
def TailQ45Locus_TieB1Open : Prop := LocusOpen (fun x _ => ¬ HlexB1 x ∧ Q45TieLocusB1 x)
def TailQ45Locus_TieB2Open : Prop := LocusOpen (fun x _ => ¬ HlexB2 x ∧ Q45TieLocusB2 x)
def TailQ45Locus_TieC1Open : Prop := LocusOpen (fun x _ => ¬ HlexC1 x ∧ Q45TieLocusC1 x)
def TailQ45Locus_TieC2Open : Prop := LocusOpen (fun x _ => ¬ HlexC2 x ∧ Q45TieLocusC2 x)
def TailQ45Locus_TieBs1Open : Prop := LocusOpen (fun x _ => Q45TieLocusBs1 x)
def TailQ45Locus_TieCt1Open : Prop := LocusOpen (fun x _ => Q45TieLocusCt1 x)

/-- S4 chord-offset loci (7 loci). -/
def TailQ45Locus_S4B1Open : Prop := LocusOpen (fun x F => ¬ HlexB1 x ∧ Q45S4LocusB1 F)
def TailQ45Locus_S4B2Open : Prop := LocusOpen (fun x F => ¬ HlexB2 x ∧ Q45S4LocusB2 F)
def TailQ45Locus_S4C1Open : Prop := LocusOpen (fun x F => ¬ HlexC1 x ∧ Q45S4LocusC1 F)
def TailQ45Locus_S4C2Open : Prop := LocusOpen (fun x F => ¬ HlexC2 x ∧ Q45S4LocusC2 F)
def TailQ45Locus_S4Bs1Open : Prop := LocusOpen (fun _ F => Q45S4LocusBs1 F)
def TailQ45Locus_S4Ct1Open : Prop := LocusOpen (fun _ F => Q45S4LocusCt1 F)
def TailQ45Locus_S4J0Open : Prop := LocusOpen (fun _ F => Q45S4LocusJ0 F)

/-- S2 quad-projection depth-collision loci (9 loci). -/
def TailQ45Locus_S2B1Open : Prop := LocusOpen (fun x _ => ¬ HlexB1 x ∧ Q45S2LocusB1 x)
def TailQ45Locus_S2B2Open : Prop := LocusOpen (fun x _ => ¬ HlexB2 x ∧ Q45S2LocusB2 x)
def TailQ45Locus_S2C1Open : Prop := LocusOpen (fun x _ => ¬ HlexC1 x ∧ Q45S2LocusC1 x)
def TailQ45Locus_S2C2Open : Prop := LocusOpen (fun x _ => ¬ HlexC2 x ∧ Q45S2LocusC2 x)
def TailQ45Locus_S2Bs1Open : Prop := LocusOpen (fun x _ => Q45S2LocusBs1 x)
def TailQ45Locus_S2Ct1Open : Prop := LocusOpen (fun x _ => Q45S2LocusCt1 x)
def TailQ45Locus_S2J0e5Open : Prop := LocusOpen (fun x _ => Q45S2LocusJ0_e5 x)
def TailQ45Locus_S2J0e34Open : Prop := LocusOpen (fun x _ => Q45S2LocusJ0_e34 x)
def TailQ45Locus_S2J0e35Open : Prop := LocusOpen (fun x _ => Q45S2LocusJ0_e35 x)

/-! ### 3. Assembling `TailLam2Split.TailQ45CoreOpen` from the 23 named loci -/

theorem tailQ45Core_of_loci
    (hS3 : TailQ45Locus_S3Open)
    (hTB1 : TailQ45Locus_TieB1Open) (hTB2 : TailQ45Locus_TieB2Open)
    (hTC1 : TailQ45Locus_TieC1Open) (hTC2 : TailQ45Locus_TieC2Open)
    (hTBs1 : TailQ45Locus_TieBs1Open) (hTCt1 : TailQ45Locus_TieCt1Open)
    (hS4B1 : TailQ45Locus_S4B1Open) (hS4B2 : TailQ45Locus_S4B2Open)
    (hS4C1 : TailQ45Locus_S4C1Open) (hS4C2 : TailQ45Locus_S4C2Open)
    (hS4Bs1 : TailQ45Locus_S4Bs1Open) (hS4Ct1 : TailQ45Locus_S4Ct1Open)
    (hS4J0 : TailQ45Locus_S4J0Open)
    (hS2B1 : TailQ45Locus_S2B1Open) (hS2B2 : TailQ45Locus_S2B2Open)
    (hS2C1 : TailQ45Locus_S2C1Open) (hS2C2 : TailQ45Locus_S2C2Open)
    (hS2Bs1 : TailQ45Locus_S2Bs1Open) (hS2Ct1 : TailQ45Locus_S2Ct1Open)
    (hS2J0e5 : TailQ45Locus_S2J0e5Open) (hS2J0e34 : TailQ45Locus_S2J0e34Open)
    (hS2J0e35 : TailQ45Locus_S2J0e35Open) :
    Minimality.TailLam2Split.TailQ45CoreOpen := by
  intro x F s t hdom hT hcl hq hL hL2
  have hsp := q45Special_of_core hdom hq
  rcases hsp with ⟨hnh, h⟩ | ⟨hnh, h⟩ | ⟨hnh, h⟩ | ⟨hnh, h⟩ | h | h
  · rcases h with h | h | h | h
    · exact hTB1 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS3 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4B1 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS2B1 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
  · rcases h with h | h | h | h
    · exact hTB2 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS3 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4B2 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS2B2 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
  · rcases h with h | h | h | h
    · exact hTC1 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS3 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4C1 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS2C1 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
  · rcases h with h | h | h | h
    · exact hTC2 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS3 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4C2 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
    · exact hS2C2 x F s t hdom hT hcl hq hL hL2 ⟨hnh, h⟩
  · rcases h with h | h | h | h | h | h | h
    · exact hTBs1 x F s t hdom hT hcl hq hL hL2 h
    · exact hTCt1 x F s t hdom hT hcl hq hL hL2 h
    · exact hS3 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4Bs1 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4Ct1 x F s t hdom hT hcl hq hL hL2 h
    · exact hS2Bs1 x F s t hdom hT hcl hq hL hL2 h
    · exact hS2Ct1 x F s t hdom hT hcl hq hL hL2 h
  · rcases h with h | h | h | h | h
    · exact hS3 x F s t hdom hT hcl hq hL hL2 h
    · exact hS4J0 x F s t hdom hT hcl hq hL hL2 h
    · exact hS2J0e5 x F s t hdom hT hcl hq hL hL2 h
    · exact hS2J0e34 x F s t hdom hT hcl hq hL hL2 h
    · exact hS2J0e35 x F s t hdom hT hcl hq hL hL2 h

end Minimality.TailQ45Loci
