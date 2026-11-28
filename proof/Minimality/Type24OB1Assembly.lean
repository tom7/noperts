module
public import Minimality.Type24FaceV3
public import Minimality.Type24FaceE0
public import Minimality.Type24CorePieces18

/-!
# Type 24 on `OB1`: the assembly of the exhaustion (notes/OB1-ASSEMBLY.md)

Glue only; no new geometry.  The hole on `OB1` gives, on BOTH sides `(x, F)` and the `π_24` twin, the letter
condition `A236E` and every wall `WallE` (`AllWallE2S`).  The three face covers (`faceE0_cover`, `faceU_cover_W`,
`faceV3_cover`) are exhaustive by the case split `b₃ ≤ 1` / `b₃ > 1` and `φ₃(u) > 0` / `≤ 0`, so each side lies in one
of the three named residues (`OB1Residue`).

* `OB1HoleCore` (**[OPEN]**): the weakest open form on `OB1`; it combines `¬ A236E` conclusions (CoreCoverA type) and
  `¬ WallE` conclusions of any of the 1023 walls (CoreWallE4 / AllWallE2S type).  `openOB1_of_ob1HoleCore`;
  implied by `CellCoverEmptyAll2T`, `CoreCover4`, `CoreCoverA`.
* `OB1ResidueEmpty` (**[OPEN]**): the same with both residues as extra hypotheses; `ob1HoleCore_iff_residueEmpty`.
* `OB1Close` (**[OPEN]**, the remaining mathematics): a point in the residue on both sides has a certifying wall of
  the closer list `OB1CloseWalls` (the walls of the proved closing lemmas, Type24CorePieces5-18) on one side.
  `ob1ResidueEmpty_of_close`, `openOB1_of_ob1Close`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## The weakest hole form on `OB1` -/

/-- **[OPEN] `OB1HoleCore`**: on `CbarIn`, `OB1`, the letter condition `A236E` on both sides and all 1023 walls
empty (`AllWallE2S`) are contradictory. -/
def OB1HoleCore : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → AllWallE2S x F → False

theorem openOB1_of_ob1HoleCore (h : OB1HoleCore) : OpenOB1 := fun x F hO hF =>
  have hL := holeLeaf_of_holeFull hF
  h x F hL.1 hO (holeLeaf_a236E hL hO) (holeLeaf_a236E_twin hL hO) (holeLeaf_allWallE2S hL)

theorem ob1HoleCore_of_cellCoverEmptyAll2T (h : CellCoverEmptyAll2T) : OB1HoleCore :=
  fun x F hC hO _ _ hS => h x F hC hO hS

theorem ob1HoleCore_of_coreCover4 (h : CoreCover4) : OB1HoleCore :=
  ob1HoleCore_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover4 h)

theorem ob1HoleCore_of_coreCoverA (h : CoreCoverA) : OB1HoleCore :=
  fun x F hC hO hA hA' hS => h x F hC hO hA hA' (coreWallE'_of_allWallE2S hS)

/-! ## The residue on one side -/

/-- **The exhaustion residue of one side:** the branch `b₃ ≤ 1` with `FaceE0Crown`, or `b₃ > 1`, `φ₃(u) > 0` with
`FaceUCrownE0W`, or `b₃ > 1`, `φ₃(u) ≤ 0` with `FaceV3Crown`. -/
def OB1Residue (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (oblX2 x 3 ≤ 1 ∧ FaceE0Crown x F) ∨
  (1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧ FaceUCrownE0W x F) ∨
  (1 < oblX2 x 3 ∧ ⟪F.N 3, a2u x⟫ ≤ 0 ∧ FaceV3Crown x F)

/-- One side: `A236E`, `AllWallE` and the 20 core walls force the residue (generic in `(x, F)`). -/
theorem ob1Residue_of_allWallE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hA : A236E x F)
    (hW : AllWallE x F) (hW1 : CoreWallE1 x F) : OB1Residue x F := by
  rcases le_or_gt (oblX2 x 3) 1 with hb | hb
  · exact Or.inl ⟨hb, faceE0Crown_of_coreWallE1 F hC hb hA hW1⟩
  rcases lt_or_ge 0 ⟪F.N 3, a2u x⟫ with hN | hN
  · exact Or.inr (Or.inl ⟨hb, hN, faceUCrownE0W_of_allWallE F hb hN hA hW⟩)
  · exact Or.inr (Or.inr ⟨hb, hN, faceV3Crown_of_allWallE F hb hN hW⟩)

/-- Both sides: under `AllWallE2S` and `A236E` on both sides, both sides are in the residue. -/
theorem ob1Residue_pair (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hA : A236E x F)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hS : AllWallE2S x F) :
    OB1Residue x F ∧ OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) :=
  ⟨ob1Residue_of_allWallE F hC hA ((allWallE2S_iff x F).1 hS).1.1 (coreWallE_of_allWallE2S hS).1,
   ob1Residue_of_allWallE (Sym.sym24 F) ((Sym.cbarIn_comp_pi24 x).2 hC) hA'
     ((allWallE2S_iff x F).1 hS).2.1 (coreWallE_of_allWallE2S hS).2⟩

/-- **[OPEN] `OB1ResidueEmpty`**: `OB1HoleCore` with both residues as extra hypotheses. -/
def OB1ResidueEmpty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → AllWallE2S x F → OB1Residue x F →
    OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) → False

theorem ob1HoleCore_iff_residueEmpty : OB1HoleCore ↔ OB1ResidueEmpty := by
  constructor
  · intro h x F hC hO hA hA' hS _ _
    exact h x F hC hO hA hA' hS
  · intro h x F hC hO hA hA' hS
    obtain ⟨r, r'⟩ := ob1Residue_pair F hC hA hA' hS
    exact h x F hC hO hA hA' hS r r'

/-! ## The closer walls -/

/-- **The closer walls of one side:** the walls whose `¬ WallE` the proved closing lemmas of
Type24CorePieces5-18 conclude (c0164 not-Crown06 t8 / t3; P.t7 apex / Rim5OK / level chord / ends / crown26;
P.t5 window / half / level chord / germs; 046125.t3 apex interior; A0.t2 / B0.t2 interior; B0.t3 R5 / apex;
A2.t0 R2b / interior; A2.t2, A0.t0, D.t6 interior; 0536.t4 non-crown; Cp.t4 R4; 01634.t0 R2b; C.t1 window;
Cp.t7 R4a / R4b / w4 / non-crown / level chord), and as a catch-all any of the 33 core walls (`¬ CoreWallE1_4`: the
P1 / P2 / P3 / P1-Z pieces). -/
def OB1CloseWalls (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ WallE_cell0164_t8_43_63 x F ∨ ¬ WallE_cell0164_t3_03_43 x F ∨ ¬ WallE_cellP_t7_32_36 x F ∨
  ¬ WallE_cellP_t5_21_61 x F ∨ ¬ WallE_cell046125_t3_30_50 x F ∨ ¬ WallE_cell046125_t3_40_50 x F ∨
  ¬ WallE_cellA0_t2_20_50 x F ∨ ¬ WallE_cellB0_t2_20_50 x F ∨ ¬ WallE_cellB0_t3_30_50 x F ∨
  ¬ WallE_cellB0_t3_30_40 x F ∨ ¬ WallE_cellA2_t0_02_12 x F ∨ ¬ WallE_cellA2_t2_02_52 x F ∨
  ¬ WallE_cellA0_t0_10_20 x F ∨ ¬ WallE_cellD_t6_25_35 x F ∨ ¬ WallE_cell0536_t4_40_46 x F ∨
  ¬ WallE_cellCp_t4_40_46 x F ∨ ¬ WallE_cell01634_t0_02_12 x F ∨ ¬ WallE_cellC_t1_01_61 x F ∨
  ¬ WallE_cellCp_t7_32_36 x F ∨ ¬ CoreWallE1_4 x F

/-- The closer walls are all among the 594 walls of `AllWallE2` and the 33-wall core (generic in `(x, F)`). -/
theorem not_ob1CloseWalls (F : S0xFac 9 s0x_S24 x) (hW : AllWallE2 x F) (hK : CoreWallE1_4 x F) :
    ¬ OB1CloseWalls x F := by
  have hK0 := hK
  obtain ⟨⟨⟨⟨⟨_, _, _, _, w0164t3, wA0t2, wB0t2, wA0t0, _, wA2t2, _, _, _, w0164t8, _, _, wPt5, wCpt7, w0536t4,
    wCt1⟩, w01634, wA2t0⟩, wB0t3a, wB0t3b, wCpt4⟩, _⟩, _⟩ := hK
  have wPt7 : WallE_cellP_t7_32_36 x F := wallE_Pt7_of_allWallE hW.1
  have h1 : AllWallE x F := hW.1
  have w30 : WallE_cell046125_t3_30_50 x F := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w40 : WallE_cell046125_t3_40_50 x F := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wD6 : WallE_cellD_t6_25_35 x F := hW.1.2.2.2.2.2.2.2.2.2.1
  intro h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [h w0164t8, h w0164t3, h wPt7, h wPt5, h w30, h w40, h wA0t2, h wB0t2, h wB0t3a, h wB0t3b, h wA2t0,
    h wA2t2, h wA0t0, h wD6, h w0536t4, h wCpt4, h w01634, h wCt1, h wCpt7, h hK0]

/-- **[OPEN] `OB1Close`** (the remaining mathematics of the exhaustion): on `CbarIn`, `OB1`, with `A236E` and the
residue on both sides, some closer wall certifies on one side. -/
def OB1Close : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1Residue x F → OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1CloseWalls x F ∨ OB1CloseWalls (x ∘ Sym.pi24) (Sym.sym24 F)

theorem ob1ResidueEmpty_of_close (h : OB1Close) : OB1ResidueEmpty := by
  intro x F hC hO hA hA' hS r r'
  have h12 := (allWallE2S_iff x F).1 hS
  have hK := coreWallE4_of_allWallE2S hS
  rcases h x F hC hO hA hA' r r' with hc | hc
  · exact not_ob1CloseWalls F h12.1 hK.1 hc
  · exact not_ob1CloseWalls (Sym.sym24 F) h12.2 hK.2 hc

theorem openOB1_of_ob1Close (h : OB1Close) : OpenOB1 :=
  openOB1_of_ob1HoleCore (ob1HoleCore_iff_residueEmpty.2 (ob1ResidueEmpty_of_close h))

end Minimality.T24.Cell
