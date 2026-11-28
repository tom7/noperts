module

public import Minimality.Type24OffOB1IE26

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `E26M` piece with `τ > 0` by the `D15` view and the mirror `D02` view (job IMPE26B)

nopert229 notes/RESMAP-OFFOB1.md section IMPE26B.  On `s = 1`, `TBs1`, `E26MFail` with `τ = ⟪x 0 - x 1, x 2 - x 6⟫ > 0`
the diagonal view `D15` (`(x 1 - x 5, -N3, x 0 - x 4)`) sees the pair `2 / 6` at level 1 with the sign of `τ`:
`⟪x 2 - x 6, x 1 - x 5⟫ = -τ - ⟪x 2 - x 6, x 5 - x 0⟫ = -τ` (`ie26b_lt26`, the `TBs1` tie kills the `e5` part).  The other
letters of the view (`046` up, the signs of `236` / `346`, the rim orders `0 / 2`, `0 / 4`, `3 / 4`, ...) are NOT
consequences of the piece: the sample has points with `4 < 3`, `0 < 4`, `2 < 0` along `x 1 - x 5`, and `046` up is not
affinely forced (notes).  They are named letters here:

* `IE26BD15 F`: `046` up and, by the signs of `236` / `346`, the rim `0 2 6 4` (both down; given `2 < 6` exactly
  `0 < 2 ∨ 0 < 4 ∨ 6 < 4`), `0 2 6 3 4` (down / up; chain `3 < 4 < 0 < 2 < 6`) or `0 2 3 4` (both up; the two
  diagonal clauses of a 4-cycle), all at level 1 along `x 1 - x 5`.
* `IE26BD02m F`: the mirror edge view `(x 0 - x 6, x 2 - x 0, x 5 - x 4)`: `235` up and the rim `0 1 2 3 4` by the
  chain `2 < 1 < 0 < 4`, `2 < 3 < 4` at level 1 along `x 0 - x 6` (`IE26BD02c`), or `D02ViewOK (Sym.sym24 F)`.

`lexAny_of_e26M12_pos`: on `TBs1` with `τ > 0`, `IE26BD15 F ∨ IE26BD02m F` gives a lex cell (generic `lexAny_of_view`).
Residue `E26M16Fail F = E26M12Fail x ∧ (τ > 0 → ¬ IE26BD15 F ∧ ¬ IE26BD02m F)`, `Q45ResWR16 = Q45ResWR12 ∧ E26M16Res`,
**`OpenSpecialR16`** (equivalent to `OpenSpecialR12`), chains `..._R16`.

The residue is NOT empty on the sample: a fresh emet adversary has 5 exact points (`D = 0`, `⟪e4, e5⟫ < 0`, `t > 1`;
`236`, `346` down, `D15` order `3 < 4 < 2 < 0 < 6`, `235` down in the mirror `D02` view) closed by no cut of the
chain (nopert229 data/hard/holekit/impe26b_fail.lines).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IE26B
open Minimality.LexCell

/-- `v` below `w` at level 1 of the `D15` view (along `x 1 - x 5`). -/
def D15Lt (x : Fin 7 → ℝ³) (v w : Fin 7) : Prop := ⟪x v, x 1 - x 5⟫ < ⟪x w, x 1 - x 5⟫

/-- `v` below `w` at level 1 of the mirror `D02` view (along `x 0 - x 6`). -/
def D06Lt (x : Fin 7 → ℝ³) (v w : Fin 7) : Prop := ⟪x v, x 0 - x 6⟫ < ⟪x w, x 0 - x 6⟫

/-- **`2` below `6` in the `D15` view iff `τ > 0`** on `TBs1` (named lemma "IE26B26"):
`⟪x 2 - x 6, x 1 - x 5⟫ = -⟪x 0 - x 1, x 2 - x 6⟫ - ⟪x 2 - x 6, x 5 - x 0⟫` and the last term is the tie. -/
theorem ie26b_lt26 (hT : Q45TieLocusBs1 x) (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) : D15Lt x 2 6 := by
  unfold D15Lt
  unfold Q45TieLocusBs1 at hT
  have e : ⟪x 2, x 1 - x 5⟫ - ⟪x 6, x 1 - x 5⟫ =
      -⟪x 0 - x 1, x 2 - x 6⟫ - (⟪x 2, x 5 - x 0⟫ - ⟪x 6, x 5 - x 0⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 6)]
    ring
  linarith

/-- **The `D15` letters** (level 1 along `x 1 - x 5`, facets lex): `046` up and one of the three facet patterns of
`236` / `346` with its rim clause (`2 < 6` is `ie26b_lt26`). -/
def IE26BD15 (F : S0xFac 9 s0x_S24 x) : Prop :=
  D15Up F 4 ∧
    ((D15Dn F 7 ∧ D15Dn F 8 ∧ (D15Lt x 0 2 ∨ D15Lt x 0 4 ∨ D15Lt x 6 4)) ∨
      (D15Dn F 7 ∧ D15Up F 8 ∧ D15Lt x 0 2 ∧ D15Lt x 3 4 ∧ D15Lt x 4 0) ∨
      (D15Up F 7 ∧ D15Up F 8 ∧ (D15Lt x 0 2 ∨ D15Lt x 0 4 ∨ D15Lt x 3 2 ∨ D15Lt x 3 4) ∧
        (D15Lt x 2 0 ∨ D15Lt x 2 3 ∨ D15Lt x 4 0 ∨ D15Lt x 4 3)))

/-- **The mirror `D02` letters** (level 1 along `x 0 - x 6`, `235` lex): `235` up, chain `2 < 1 < 0 < 4`,
`2 < 3 < 4` on the rim `0 1 2 3 4` (the form seen on the 27 old points). -/
def IE26BD02c (F : S0xFac 9 s0x_S24 x) : Prop :=
  LexPos3 ⟪F.N 6, x 0 - x 6⟫ ⟪F.N 6, x 2 - x 0⟫ ⟪F.N 6, x 5 - x 4⟫ ∧
    D06Lt x 2 1 ∧ D06Lt x 1 0 ∧ D06Lt x 0 4 ∧ D06Lt x 2 3 ∧ D06Lt x 3 4

/-- The mirror `D02` alternative: the chain letters or the full view condition `D02ViewOK (Sym.sym24 F)`. -/
def IE26BD02m (F : S0xFac 9 s0x_S24 x) : Prop := IE26BD02c F ∨ D02ViewOK (Sym.sym24 F)

/-- Rim `0 1 2 3 4` of the mirror edge view in `x` labels (`012 025 0345 235` up, `016 046 126 236 346` down). -/
def rimEM : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UEM : Finset (Fin 9) := {0, 2, 3, 6}
def DnEM : Finset (Fin 9) := {1, 4, 5, 7, 8}

/-- **The `D15` view from its letters** (named lemma "IE26BD"): `lexAny_of_view` on the rims `0 2 6 4`,
`0 2 6 3 4`, `0 2 3 4`. -/
theorem lexAny_of_ie26bD15 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x)
    (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) (h : IE26BD15 F) : Gen.LexAny F := by
  have l26 := ie26b_lt26 hT htau
  obtain ⟨h4, ⟨h7, h8, hc⟩ | ⟨h7, h8, c02, c34, c40⟩ | ⟨h7, h8, c1, c2⟩⟩ := h
  · exact ViewGen.lexAny_of_view F ![.pair 1 5, .nrm 3 false, .pair 0 4] ![0, 0, 0] rimDA UDA DnDA []
      trivial [[(2, 6, 0, .neg)], [(0, 2, 0, .neg), (0, 4, 0, .neg), (6, 4, 0, .neg)]] ⟨l26, hc⟩
      [(4, true), (7, false), (8, false)] ⟨h4, h7, h8⟩ [] trivial (by decide)
  · exact ViewGen.lexAny_of_view F ![.pair 1 5, .nrm 3 false, .pair 0 4] ![0, 0, 0] rimDC UDC DnDC []
      trivial [[(2, 6, 0, .neg)], [(0, 2, 0, .neg)], [(3, 4, 0, .neg)], [(4, 0, 0, .neg)]] ⟨l26, c02, c34, c40⟩
      [(4, true), (7, false), (8, true)] ⟨h4, h7, h8⟩ [] trivial (by decide)
  · -- lex rim clauses (the checker sees the contradictory choices `0 < 2`, `2 < 0` through the closure)
    have f : ∀ {v w : Fin 7}, D15Lt x v w → LexLt3 (ViewGen.lexZ F ![.pair 1 5, .nrm 3 false, .pair 0 4]
        ![0, 0, 0] v) (ViewGen.lexZ F ![.pair 1 5, .nrm 3 false, .pair 0 4] ![0, 0, 0] w) :=
      fun h => Or.inl (sub_pos.2 h)
    exact ViewGen.lexAny_of_view F ![.pair 1 5, .nrm 3 false, .pair 0 4] ![0, 0, 0] rimDB UDB DnDB []
      trivial [] trivial [(4, true), (7, true), (8, true)] ⟨h4, h7, h8⟩
      [[(0, 2), (0, 4), (3, 2), (3, 4)], [(2, 0), (2, 3), (4, 0), (4, 3)]]
      ⟨c1.imp f (Or.imp f (Or.imp f f)), c2.imp f (Or.imp f (Or.imp f f))⟩ (by decide)

/-- **The mirror `D02` view from its letters** (named lemma "IE26BE"): the view `(x 0 - x 6, x 2 - x 0, x 5 - x 4)`,
rim `0 1 2 3 4`; `016`, `046` are edge-on at level 1 and down at level 2 (membership). -/
theorem lexAny_of_ie26bD02c (F : S0xFac 9 s0x_S24 x) (h : IE26BD02c F) : Gen.LexAny F := by
  obtain ⟨h6, c21, c10, c04, c23, c34⟩ := h
  exact ViewGen.lexAny_of_view F ![.pair 0 6, .pair 2 0, .pair 5 4] ![0, 0, 0] rimEM UEM DnEM []
    trivial [[(2, 1, 0, .neg)], [(1, 0, 0, .neg)], [(0, 4, 0, .neg)], [(2, 3, 0, .neg)], [(3, 4, 0, .neg)]]
    ⟨c21, c10, c04, c23, c34⟩ [(6, true)] h6 [] trivial (by decide)

/-- The mirror `D02` alternative is a lex cell. -/
theorem lexAny_of_ie26bD02m (F : S0xFac 9 s0x_S24 x) (h : IE26BD02m F) : Gen.LexAny F :=
  h.elim (lexAny_of_ie26bD02c F) (lexAny_of_d02View_sym F)

/-- **The `τ > 0` half of `E26M` with its view letters is a lex cell** (named lemma "IE26B"): `D15` (needs `TBs1`,
`τ > 0` for `2 < 6`) or the mirror `D02` view. -/
theorem lexAny_of_e26M12_pos (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x)
    (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) (h : IE26BD15 F ∨ IE26BD02m F) : Gen.LexAny F :=
  h.elim (lexAny_of_ie26bD15 F hT htau) (lexAny_of_ie26bD02m F)

/-! ### The residue: `τ > 0` with both letter sets failing, `⟪e4, e5⟫ = 0`, `K D > 0` -/

/-- `E26M12Fail` off `lexAny_of_e26M12_pos`. -/
def E26M16Fail (F : S0xFac 9 s0x_S24 x) : Prop :=
  E26M12Fail x ∧ (0 < ⟪x 0 - x 1, x 2 - x 6⟫ → ¬ IE26BD15 F ∧ ¬ IE26BD02m F)

/-- **Off every lex cell an `E26M12Fail` point on `TBs1` is in `E26M16Fail`.** -/
theorem e26M16Fail_of (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) (hF : E26M12Fail x)
    (hL : ¬ Gen.LexAny F) : E26M16Fail F :=
  ⟨hF, fun htau => ⟨fun h => hL (lexAny_of_e26M12_pos F hT htau (Or.inl h)),
    fun h => hL (lexAny_of_e26M12_pos F hT htau (Or.inr h))⟩⟩

/-- The `s = 1` side of the narrowed residue. -/
def E26M16Res1 (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26M16Fail F

/-- Both sides: `s = 1` and its mirror `t = 1` (`Sym.sym24 F`). -/
def E26M16Res (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  E26M16Res1 F s ∧ E26M16Res1 (Sym.sym24 F) t

/-- **`E26M12Res` off every lex cell is in `E26M16Res`.** -/
theorem e26M16Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : E26M12Res x s t) (hL : ¬ Gen.LexAny F) :
    E26M16Res F s t :=
  ⟨fun hs hT hB => e26M16Fail_of F hT (h.1 hs hT hB) hL,
    fun ht hT hB => e26M16Fail_of (Sym.sym24 F) hT (h.2 ht hT hB) (fun hc => hL (Sym.lexAny_sym F hc))⟩

/-- `Q45ResWR12` with the lettered `τ > 0` part of `E26M` removed (`E26M16Res` at its decomposition). -/
def Q45ResWR16 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR12 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26M16Res F s t

/-- **`Q45ResWR12` off every lex cell is in `Q45ResWR16`.** -/
theorem q45ResWR16_of_R12 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWR12 F) (hL : ¬ Gen.LexAny F) : Q45ResWR16 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hE⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, e26M16Res_of F hE hL⟩

/-- [OPEN] **The special piece with the lettered `τ > 0` part of `E26M` closed (IMPE26B), Rupert form**:
`OpenSpecialR12` with `Q45ResWR16` in place of `Q45ResWR12` (equivalent: `openSpecialR16_iff_R12`). -/
def OpenSpecialR16 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR16 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR16 ↔ OpenSpecialR12` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR16_iff_R12 : OpenSpecialR16 ↔ OpenSpecialR12 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR16_of_R12 hr hL) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (IMPE26B) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R16 (h1 : OpenOB1) (h2 : OpenSpecialR16) : Open24Rupert :=
  open24Rupert_of_split_R12 h1 (openSpecialR16_iff_R12.1 h2)

end IE26B

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR16` (IMPE26B). -/
theorem open24Rupert_of_cellCoverEmpty28_R16 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR16) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R12 hN (OSpec.openSpecialR16_iff_R12.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR16`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R16 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR16) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R12 hN (OSpec.openSpecialR16_iff_R12.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR16`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R16 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR16) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R12 hN (OSpec.openSpecialR16_iff_R12.1 hS)

end Minimality.T24.Cell
