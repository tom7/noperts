module

public import Minimality.Type24OffOB1K0B

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the peak views (job OSPEC34)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2v.

OSPEC30 left the letter `K0DiagRes` (both diagonal views fail: on `kJ = 0` the quad `2 5 4 6` has its lowest and
highest points along `x 0 - x 3` at `2` and `6`).  Two views close it up to one metric letter each:

* **The 6-peak view** `(x 6 - x 3, x 6 - x 5, N0)` (`lexAny_of_peak6`): looking along the edge `3 6`, every facet
  at `6` is up and `0345`, `235` are down by membership (`236`, `346` contain the edge and are up at level 2), so
  the silhouette is the link of `6` (`0 1 2 3 4`, or `0 2 3 4` when `012` is up too).  Letters (`Peak6`): `025`
  down, `4` below `0` and `3` below `2` along the edge, `1` not below both `0` and `2`, and `3, 4` not tied at
  level 1.  No `kJ = 0`, no frame sign is used: the view is a lex cell wherever its letters hold.
* **The 2-peak view** `(x 2 - x 3, x 2 - x 4, N1)` (`lexAny_of_peak2`): the mirror `(2 6)(4 5)`, written out.
* **Mechanism of the main letter** (`peak6_a2_of`): `⟪x 0 - x 4, x 6 - x 3⟫ = ⟪x 0 - x 4, x 6 - x 4⟫ -
  ⟪x 0 - x 4, x 3 - x 4⟫`, so on the obtuse corner (angle `0 4 3` not acute) the letter `4 < 0` follows from the
  angle `0 4 6` of the face `046` being acute.  Both main letters fail only where the angles `0 4 6` and `0 5 2`
  (faces `046`, `025`) are both not acute as well (`peak6_of_corner`, `peak2_of_corner`).

Residue: `Q45ResWR9` (= `Q45ResWR6` and `K0PeakRes`: both peak views' letters fail), **`OpenSpecialR9`**
(equivalent to `OpenSpecialR6`, `openSpecialR9_iff_R6`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section K0C
open Minimality.LexCell

/-! ### Helpers -/

/-- Level-1 strict comparison along `u` gives the lex comparison. -/
theorem pk_lt (a b : Fin 7) (u d n : ℝ³) (h : 0 < ⟪x b - x a, u⟫) :
    LexLt3 (⟪x a, u⟫, ⟪x a, d⟫, ⟪x a, n⟫) (⟪x b, u⟫, ⟪x b, d⟫, ⟪x b, n⟫) :=
  Or.inl (by show 0 < ⟪x b, u⟫ - ⟪x a, u⟫; rw [← inner_sub_left]; exact h)

/-- A facet whose own normal is the third level is lex up or lex down. -/
theorem facLex_tri (n u v : ℝ³) (hn : n ≠ 0) :
    LexPos3 ⟪n, u⟫ ⟪n, v⟫ ⟪n, n⟫ ∨ LexPos3 (-⟪n, u⟫) (-⟪n, v⟫) (-⟪n, n⟫) := by
  have hp := real_inner_self_pos.2 hn
  rcases lt_trichotomy ⟪n, u⟫ 0 with h | h | h
  · exact Or.inr (Or.inl (by linarith))
  · rcases lt_trichotomy ⟪n, v⟫ 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨by rw [h, neg_zero], Or.inl (by linarith)⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h', hp⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl h'⟩)
  · exact Or.inl (Or.inl h)

/-- Two points not tied at level 1 are lex comparable. -/
theorem pk_cmp (a b : Fin 7) (u d n : ℝ³) (h : ⟪x b - x a, u⟫ ≠ 0) :
    LexLt3 (⟪x a, u⟫, ⟪x a, d⟫, ⟪x a, n⟫) (⟪x b, u⟫, ⟪x b, d⟫, ⟪x b, n⟫) ∨
      LexLt3 (⟪x b, u⟫, ⟪x b, d⟫, ⟪x b, n⟫) (⟪x a, u⟫, ⟪x a, d⟫, ⟪x a, n⟫) := by
  rcases h.lt_or_gt with h | h
  · right
    exact pk_lt b a u d n (by rw [show x a - x b = -(x b - x a) by abel, inner_neg_left]; linarith)
  · exact Or.inl (pk_lt a b u d n h)

/-! ### The 6-peak view `(x 6 - x 3, x 6 - x 5, N0)` -/

/-- Rim `0 1 2 3 4` (the link of `6`; facets `016 046 126 236 346` up, `012 025 0345 235` down). -/
def rimP6 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UP6 : Finset (Fin 9) := {1, 4, 5, 7, 8}
def DnP6 : Finset (Fin 9) := {0, 2, 3, 6}
/-- Rim `0 2 3 4` (`012` up as well). -/
def rimP6u : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def UP6u : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
def DnP6u : Finset (Fin 9) := {2, 3, 6}

/-- The letters of the 6-peak view: `025` down, `4 < 0` and `3 < 2` along `x 6 - x 3`, `1` not below both `0`
and `2`, `3` and `4` not tied. -/
def Peak6 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 2, x 6 - x 3⟫ < 0 ∧ 0 < ⟪x 0 - x 4, x 6 - x 3⟫ ∧ 0 < ⟪x 2 - x 3, x 6 - x 3⟫ ∧
    (0 < ⟪x 1 - x 0, x 6 - x 3⟫ ∨ 0 < ⟪x 1 - x 2, x 6 - x 3⟫) ∧ ⟪x 4 - x 3, x 6 - x 3⟫ ≠ 0

/-- **The 6-peak view** is a lex cell under its letters. -/
theorem lexAny_of_peak6 (F : S0xFac 9 s0x_S24 x) (h : Peak6 F) : Gen.LexAny F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have l40 := pk_lt 4 0 (x 6 - x 3) (x 6 - x 5) (F.N 0) h2
  have l32 := pk_lt 3 2 (x 6 - x 3) (x 6 - x 5) (F.N 0) h3
  have l34 := pk_cmp 3 4 (x 6 - x 3) (x 6 - x 5) (F.N 0) h5
  rcases facLex_tri (F.N 0) (x 6 - x 3) (x 6 - x 5) (ViewGen.N_ne_zero F 0) with hu | hd
  · exact ViewGen.lexAny_of_view F ![.pair 6 3, .pair 6 5, .nrm 0 true] ![0, 0, 0] rimP6u UP6u DnP6u
      [(2, 0, .neg)] h1 [] trivial [(0, true)] hu [[(4, 0)], [(3, 2)], [(3, 4), (4, 3)]] ⟨l40, l32, l34⟩
      (by decide)
  · have l1 := h4.imp (pk_lt 0 1 (x 6 - x 3) (x 6 - x 5) (F.N 0)) (pk_lt 2 1 (x 6 - x 3) (x 6 - x 5) (F.N 0))
    exact ViewGen.lexAny_of_view F ![.pair 6 3, .pair 6 5, .nrm 0 true] ![0, 0, 0] rimP6 UP6 DnP6
      [(2, 0, .neg)] h1 [] trivial [(0, false)] hd [[(4, 0)], [(3, 2)], [(0, 1), (2, 1)], [(3, 4), (4, 3)]]
      ⟨l40, l32, l1, l34⟩ (by decide)

/-! ### The 2-peak view `(x 2 - x 3, x 2 - x 4, N1)` (the mirror `(2 6)(4 5)`) -/

/-- Rim `0 1 6 3 5` (the link of `2`; facets `012 025 126 235 236` up, `016 0345 046 346` down). -/
def rimP2 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def UP2 : Finset (Fin 9) := {0, 2, 5, 6, 7}
def DnP2 : Finset (Fin 9) := {1, 3, 4, 8}
/-- Rim `0 6 3 5` (`016` up as well). -/
def rimP2u : ZMod 4 → Fin 7 := ![0, 6, 3, 5]
def UP2u : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
def DnP2u : Finset (Fin 9) := {3, 4, 8}

/-- The letters of the 2-peak view (mirror of `Peak6`). -/
def Peak2 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, x 2 - x 3⟫ < 0 ∧ 0 < ⟪x 0 - x 5, x 2 - x 3⟫ ∧ 0 < ⟪x 6 - x 3, x 2 - x 3⟫ ∧
    (0 < ⟪x 1 - x 0, x 2 - x 3⟫ ∨ 0 < ⟪x 1 - x 6, x 2 - x 3⟫) ∧ ⟪x 5 - x 3, x 2 - x 3⟫ ≠ 0

/-- **The 2-peak view** is a lex cell under its letters. -/
theorem lexAny_of_peak2 (F : S0xFac 9 s0x_S24 x) (h : Peak2 F) : Gen.LexAny F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have l50 := pk_lt 5 0 (x 2 - x 3) (x 2 - x 4) (F.N 1) h2
  have l36 := pk_lt 3 6 (x 2 - x 3) (x 2 - x 4) (F.N 1) h3
  have l35 := pk_cmp 3 5 (x 2 - x 3) (x 2 - x 4) (F.N 1) h5
  rcases facLex_tri (F.N 1) (x 2 - x 3) (x 2 - x 4) (ViewGen.N_ne_zero F 1) with hu | hd
  · exact ViewGen.lexAny_of_view F ![.pair 2 3, .pair 2 4, .nrm 1 true] ![0, 0, 0] rimP2u UP2u DnP2u
      [(4, 0, .neg)] h1 [] trivial [(1, true)] hu [[(5, 0)], [(3, 6)], [(3, 5), (5, 3)]] ⟨l50, l36, l35⟩
      (by decide)
  · have l1 := h4.imp (pk_lt 0 1 (x 2 - x 3) (x 2 - x 4) (F.N 1)) (pk_lt 6 1 (x 2 - x 3) (x 2 - x 4) (F.N 1))
    exact ViewGen.lexAny_of_view F ![.pair 2 3, .pair 2 4, .nrm 1 true] ![0, 0, 0] rimP2 UP2 DnP2
      [(4, 0, .neg)] h1 [] trivial [(1, false)] hd [[(5, 0)], [(3, 6)], [(0, 1), (6, 1)], [(3, 5), (5, 3)]]
      ⟨l50, l36, l1, l35⟩ (by decide)

/-! ### The main letters from the angles at `4` and `5` -/

/-- On the obtuse corner the letter `4 < 0` along `x 6 - x 3` follows from the angle `0 4 6` being acute. -/
theorem peak6_a2_of (h43 : ⟪x 0 - x 4, x 3 - x 4⟫ ≤ 0) (h46 : 0 < ⟪x 0 - x 4, x 6 - x 4⟫) :
    0 < ⟪x 0 - x 4, x 6 - x 3⟫ := by
  rw [show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, inner_sub_right]; linarith

/-- Mirror: the letter `5 < 0` along `x 2 - x 3` from the angle `0 5 2` being acute. -/
theorem peak2_b2_of (h53 : ⟪x 0 - x 5, x 3 - x 5⟫ ≤ 0) (h52 : 0 < ⟪x 0 - x 5, x 2 - x 5⟫) :
    0 < ⟪x 0 - x 5, x 2 - x 3⟫ := by
  rw [show x 2 - x 3 = (x 2 - x 5) - (x 3 - x 5) by abel, inner_sub_right]; linarith

/-- The 6-peak letters on the obtuse corner, with the angle `0 4 6` in place of the main letter. -/
theorem peak6_of_corner (F : S0xFac 9 s0x_S24 x) (h43 : ⟪x 0 - x 4, x 3 - x 4⟫ ≤ 0)
    (h1 : ⟪F.N 2, x 6 - x 3⟫ < 0) (h46 : 0 < ⟪x 0 - x 4, x 6 - x 4⟫) (h3 : 0 < ⟪x 2 - x 3, x 6 - x 3⟫)
    (h4 : 0 < ⟪x 1 - x 0, x 6 - x 3⟫ ∨ 0 < ⟪x 1 - x 2, x 6 - x 3⟫) (h5 : ⟪x 4 - x 3, x 6 - x 3⟫ ≠ 0) : Peak6 F :=
  ⟨h1, peak6_a2_of h43 h46, h3, h4, h5⟩

/-- The 2-peak letters on the obtuse corner, with the angle `0 5 2` in place of the main letter. -/
theorem peak2_of_corner (F : S0xFac 9 s0x_S24 x) (h53 : ⟪x 0 - x 5, x 3 - x 5⟫ ≤ 0)
    (h1 : ⟪F.N 4, x 2 - x 3⟫ < 0) (h52 : 0 < ⟪x 0 - x 5, x 2 - x 5⟫) (h3 : 0 < ⟪x 6 - x 3, x 2 - x 3⟫)
    (h4 : 0 < ⟪x 1 - x 0, x 2 - x 3⟫ ∨ 0 < ⟪x 1 - x 6, x 2 - x 3⟫) (h5 : ⟪x 5 - x 3, x 2 - x 3⟫ ≠ 0) : Peak2 F :=
  ⟨h1, peak2_b2_of h53 h52, h3, h4, h5⟩

/-! ### The residue -/

/-- Off the lex cells both peak views' letters fail. -/
def K0PeakRes (F : S0xFac 9 s0x_S24 x) : Prop := ¬ Peak6 F ∧ ¬ Peak2 F

theorem k0PeakRes_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : K0PeakRes F :=
  ⟨fun h => hL (lexAny_of_peak6 F h), fun h => hL (lexAny_of_peak2 F h)⟩

/-- `Q45ResWR6` with the peak-view letters failing. -/
def Q45ResWR9 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR6 F ∧ K0PeakRes F

/-- [OPEN] **The special piece after OSPEC34, Rupert form**: `OpenSpecialR6` with `Q45ResWR9` in place of
`Q45ResWR6` (equivalent to it: `openSpecialR9_iff_R6`). -/
def OpenSpecialR9 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR9 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR9 ↔ OpenSpecialR6` (`k0PeakRes_of` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR9_iff_R6 : OpenSpecialR9 ↔ OpenSpecialR6 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 ⟨hr, k0PeakRes_of F hF.1.2.2.2.1⟩ hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR9 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R9 (h : OpenSpecialR9) : OpenSpecialQU :=
  openSpecialQU_of_R6 (openSpecialR9_iff_R6.1 h)

/-- [PROVED] Generic + special (after OSPEC34) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R9 (h1 : OpenOB1) (h2 : OpenSpecialR9) : Open24Rupert :=
  open24Rupert_of_split_R6 h1 (openSpecialR9_iff_R6.1 h2)

end K0C

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR9` (OSPEC34). -/
theorem open24Rupert_of_cellCoverEmpty28_R9 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR9) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R6 hN (OSpec.openSpecialR9_iff_R6.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR9`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R9 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR9) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R6 hN (OSpec.openSpecialR9_iff_R6.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR9`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R9 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR9) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R6 hN (OSpec.openSpecialR9_iff_R6.1 hS)

end Minimality.T24.Cell
