module

public import Minimality.Type24OffOB1IK0B

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the edge-12 view on the K0 ∩ S3 tie (job IMPK0C)

nopert229 notes/RESMAP-OFFOB1.md section IMPK0C.

IMPK0B (`Type24OffOB1IK0B`) left on `kJ = 0 ∩ S3` the `0 / 1` tie `⟪x 0 - x 1, x 2 - x 6⟫ = 0` (with
`L7 ≤ 0` and `0` between `6` and `2` along `d`).  There every sampled closing view looks along the edge `1 2`.
**`E12View`** = `(x 2 - x 1, x 2 - x 3, x 0 - x 5)`: all nine facet letters are affine.  `012`, `126` contain `1, 2`
(edge-on at level 1) and are up at level 2 by membership (`2` on them, `3` off); `016` down, `025`, `235`, `236` up
by membership; `0345` down (`⟪N3, x 2 - x 1⟫ ≤ 0` from `S3` and `a4 ≥ 1`, edge-on exactly when `a4 = 1`, then
down at level 2), `046` down (`a4 + c4 > 1`), `346` selects the rim: up gives `0 1 6 4 3 5`, down or edge-on (then
down at level 2) gives `0 1 6 3 5`.  The rim letters (heights `ψ v = ⟪x v, x 2 - x 1⟫`): `1` below `0` or `6`
(on the tie this is `¬ OB1`), `0` below `5`, and `6` below `3` (rim `0 1 6 3 5`) or `6` below `4` below `3`
(rim `0 1 6 4 3 5`).  These three or four letters are NOT derived (sampled: they fail on 34 + 18 tie points of the K0
piece, all closed by older cuts); they are the leftover `K0S3TieRes`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0C
open Minimality.LexCell Minimality.T24.ViewGen

/-- The `E12View` levels `(x 2 - x 1, x 2 - x 3, x 0 - x 5)`. -/
def levE12 : Fin 3 → Lev := ![.pair 2 1, .pair 2 3, .pair 0 5]

/-- The rim of `E12View` when `346` is up. -/
def rimE12A : ZMod 6 → Fin 7 := ![0, 1, 6, 4, 3, 5]
def UE12A : Finset (Fin 9) := {0, 2, 5, 6, 7, 8}
def DnE12A : Finset (Fin 9) := {1, 3, 4}

/-- `0345` lex-down in `E12View` (from `S3` and `a4 ≥ 1`; no `kJ`, no metric letter). -/
theorem e12_f3 (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) :
    FacLex F levE12 (fun _ => 0) 3 false := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hf : ∀ a b : Fin 7, ⟪x a - x b, F.N 3⟫ = F.f 3 (x a) - F.f 3 (x b) := fun a b => by
    rw [real_inner_comm, F.inner_sub]
  have r := rep_inner F 4 (F.N 3)
  simp only [hf] at r
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have n1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have n2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have z3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  rw [z0, z4, ← hS3] at r
  have hle : F.f 3 (x 2) - F.f 3 (x 1) ≤ 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (by linarith : (0 : ℝ) < oblX2 x 4 + oblX6 x 4) hc,
      mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4 - 1) (by linarith : (0 : ℝ) ≤ -F.f 3 (x 1))]
  show LexPos3 (-⟪F.N 3, x 2 - x 1⟫) (-⟪F.N 3, x 2 - x 3⟫) (-⟪F.N 3, x 0 - x 5⟫)
  rw [F.inner_sub, F.inner_sub, z3]
  rcases hle.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩

/-- `046` down along `x 2 - x 1` (`a4 ≥ 1`, `b4, c4 > 0`). -/
theorem e12_f4 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) : ⟪F.N 4, x 2 - x 1⟫ < 0 := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hf : ∀ a b : Fin 7, ⟪x a - x b, F.N 4⟫ = F.f 4 (x a) - F.f 4 (x b) := fun a b => by
    rw [real_inner_comm, F.inner_sub]
  have r := rep_inner F 4 (F.N 4)
  simp only [hf] at r
  have z0 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have z4 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have z6 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  have n1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  rw [z0, z4, z6] at r
  rw [F.inner_sub]
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hb4.le hc, mul_pos (by linarith : (0 : ℝ) < oblX0 x 4 + oblX6 x 4 - 1)
    (by linarith : (0 : ℝ) < -F.f 4 (x 1))]

/-- `346` lex-down in `E12View` when it is not up along `x 2 - x 1`. -/
theorem e12_f8dn (F : S0xFac 9 s0x_S24 x) (h8 : ⟪F.N 8, x 2 - x 1⟫ ≤ 0) :
    FacLex F levE12 (fun _ => 0) 8 false := by
  have n2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have z3 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  show LexPos3 (-⟪F.N 8, x 2 - x 1⟫) (-⟪F.N 8, x 2 - x 3⟫) (-⟪F.N 8, x 0 - x 5⟫)
  rw [F.inner_sub 8 2 3, z3]
  rcases h8.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩

theorem e12B_ok : viewOK levE12 rimEB UEB DnEB [(4, 0, .neg)]
    [[(6, 3, 0, .neg)], [(0, 5, 0, .neg)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] [(3, false), (8, false)] [] = true := by
  decide

theorem e12A_ok : viewOK levE12 rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)]
    [[(6, 4, 0, .neg)], [(4, 3, 0, .neg)], [(0, 5, 0, .neg)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] [(3, false)] [] =
      true := by
  decide

/-- Negative control: rim `0 1 6 3 5` without the letter `6` below `3` fails. -/
example : viewOK levE12 rimEB UEB DnEB [(4, 0, .neg)]
    [[(0, 5, 0, .neg)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] [(3, false), (8, false)] [] = false := by
  decide

/-- Negative control: rim `0 1 6 4 3 5` without the letter `4` below `3` fails. -/
example : viewOK levE12 rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)]
    [[(6, 4, 0, .neg)], [(0, 5, 0, .neg)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] [(3, false)] [] = false := by
  decide

/-- **`E12View`: the view along the edge `1 2`** (`(x 2 - x 1, x 2 - x 3, x 0 - x 5)`; `S3`, `a4 ≥ 1`; no `kJ`, no
tie).  With heights `ψ v = ⟪x v, x 2 - x 1⟫`: `1` below `0` or `6`, `0` below `5`, and either `346` not up along
`x 2 - x 1` and `6` below `3`, or `346` up and `6` below `4` below `3`. -/
theorem lexAny_of_e12 (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (h1 : ⟪x 1, x 2 - x 1⟫ < ⟪x 0, x 2 - x 1⟫ ∨ ⟪x 1, x 2 - x 1⟫ < ⟪x 6, x 2 - x 1⟫)
    (h05 : ⟪x 0, x 2 - x 1⟫ < ⟪x 5, x 2 - x 1⟫)
    (hR : (⟪F.N 8, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 6, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫) ∨
      (0 < ⟪F.N 8, x 2 - x 1⟫ ∧ ⟪x 6, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫ ∧ ⟪x 4, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫)) :
    Gen.LexAny F := by
  have f3 := e12_f3 F hS3 h4
  have f4 := e12_f4 F h4
  rcases hR with ⟨h8, h63⟩ | ⟨h8, h64, h43⟩
  · exact lexAny_of_view F levE12 (fun _ => 0) rimEB UEB DnEB [(4, 0, .neg)] f4
      [[(6, 3, 0, .neg)], [(0, 5, 0, .neg)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] ⟨h63, h05, h1⟩
      [(3, false), (8, false)] ⟨f3, e12_f8dn F h8⟩ [] trivial e12B_ok
  · exact lexAny_of_view F levE12 (fun _ => 0) rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] ⟨f4, h8⟩
      [[(6, 4, 0, .neg)], [(4, 3, 0, .neg)], [(0, 5, 0, .neg)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]]
      ⟨h64, h43, h05, h1⟩ [(3, false)] f3 [] trivial e12A_ok

/-- On the `0 / 1` tie along `x 2 - x 6`, `¬ OB1` puts `1` below `0` or `6` along `x 2 - x 1`. -/
theorem e12_one_low (hO : ¬ H24K.SAT.OB1 x) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) :
    ⟪x 1, x 2 - x 1⟫ < ⟪x 0, x 2 - x 1⟫ ∨ ⟪x 1, x 2 - x 1⟫ < ⟪x 6, x 2 - x 1⟫ := by
  have e : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 6⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [h01, sub_zero] at e
  have a0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
  have a6 : ⟪x 6, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_left, real_inner_comm]
  by_contra hc; push Not at hc
  exact hO ⟨by linarith [hc.1], by rw [e]; linarith [hc.1], by linarith [hc.2]⟩

/-- **`K0S3E12`: the K0 ∩ S3 tie closes by `E12View`** given the rim letters `0` below `5` and `6` below `3` (rim
`0 1 6 3 5`) / `6` below `4` below `3` (rim `0 1 6 4 3 5`); the letter `1` below `0` or `6` is `¬ OB1`. -/
theorem lexAny_of_k0s3_e12 (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (h4 : 1 ≤ oblX0 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (h05 : ⟪x 0, x 2 - x 1⟫ < ⟪x 5, x 2 - x 1⟫)
    (hR : (⟪F.N 8, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 6, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫) ∨
      (0 < ⟪F.N 8, x 2 - x 1⟫ ∧ ⟪x 6, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫ ∧ ⟪x 4, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫)) :
    Gen.LexAny F :=
  lexAny_of_e12 F hS3 h4 (e12_one_low hO h01) h05 hR

/-! ### The residue -/

/-- What a residue point satisfies on `S3` with the `0 / 1` tie along `x 2 - x 6` after `K0S3E12`: an `E12View`
rim letter fails. -/
def K0S3TieRes (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    ⟪x 5, x 2 - x 1⟫ ≤ ⟪x 0, x 2 - x 1⟫ ∨
      (⟪F.N 8, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 3, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫) ∨
      (0 < ⟪F.N 8, x 2 - x 1⟫ ∧ (⟪x 4, x 2 - x 1⟫ ≤ ⟪x 6, x 2 - x 1⟫ ∨ ⟪x 3, x 2 - x 1⟫ ≤ ⟪x 4, x 2 - x 1⟫))

/-- **Off the lex cells an `E12View` letter fails on the tie** (`lexAny_of_k0s3_e12`). -/
theorem k0S3TieRes_of (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (h4 : 1 ≤ oblX0 x 4)
    (hL : ¬ Gen.LexAny F) : K0S3TieRes F := by
  intro hS3 h01
  by_contra hc
  simp only [not_or, not_and, not_le] at hc
  obtain ⟨h05, hB, hA⟩ := hc
  apply hL
  rcases le_or_gt ⟪F.N 8, x 2 - x 1⟫ 0 with h8 | h8
  · exact lexAny_of_k0s3_e12 F hO hS3 h4 h01 h05 (Or.inl ⟨h8, hB h8⟩)
  · obtain ⟨a, b⟩ := hA h8
    exact lexAny_of_k0s3_e12 F hO hS3 h4 h01 h05 (Or.inr ⟨h8, a, b⟩)

/-- `Q45ResWR19` with the `E12View` letters failing on the tie. -/
def Q45ResWR22 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR19 F ∧ K0S3TieRes F

/-- **`Q45ResWR19 ⊆ Q45ResWR22`** off the lex cells, off `OB1`, under the corner. -/
theorem q45ResWR22_of_R19 {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x) (h4 : 1 ≤ oblX0 x 4)
    (hL : ¬ Gen.LexAny F) (h : Q45ResWR19 F) : Q45ResWR22 F :=
  ⟨h, k0S3TieRes_of F hO h4 hL⟩

/-- [OPEN] **The special piece after IMPK0C, Rupert form**: `OpenSpecialR19` with `Q45ResWR22` in place of
`Q45ResWR19` (equivalent to it: `openSpecialR22_iff_R19`). -/
def OpenSpecialR22 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR22 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR22 ↔ OpenSpecialR19` (`q45ResWR22_of_R19` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR22_iff_R19 : OpenSpecialR22 ↔ OpenSpecialR19 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR22_of_R19 hO h4 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR22 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R22 (h : OpenSpecialR22) : OpenSpecialQU :=
  openSpecialQU_of_R19 (openSpecialR22_iff_R19.1 h)

/-- [PROVED] Generic + special (after IMPK0C) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R22 (h1 : OpenOB1) (h2 : OpenSpecialR22) : Open24Rupert :=
  open24Rupert_of_split_R19 h1 (openSpecialR22_iff_R19.1 h2)

end IK0C

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR22` (IMPK0C). -/
theorem open24Rupert_of_cellCoverEmpty28_R22 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR22) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R19 hN (OSpec.openSpecialR22_iff_R19.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR22`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R22 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR22) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R19 hN (OSpec.openSpecialR22_iff_R19.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR22`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R22 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR22) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R19 hN (OSpec.openSpecialR22_iff_R19.1 hS)

end Minimality.T24.Cell
