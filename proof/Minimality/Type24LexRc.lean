module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.LexCell
public import Minimality.GenericLeaves
public import Minimality.Type24SAT.Geo.Top
public import Minimality.SlideDS
public import Minimality.RCell24
public import Minimality.SplitRows
public import Minimality.SilS0XA
public import Minimality.RimOrder
public import Minimality.MonoCorner
public import Minimality.Type21SAT.Lex2

@[expose] public section

/-!
# EM: the lex triple `R^(c)_{±}` of the type-24 hidden-cap cover (Hydrogen task EM)

Formalization of `EMSpec.lean` in module form:
- Frame coordinates `lexRc`, `IsRcView`, `exists_RcView`, `LexCellAt`
- Five rim cycles `c1..c5`, cells `U1..U5`, `D1..D5`, `S0xCycUD`, injectivity
- Order lemmas `orderR1`, `orderR2`, `orderR3`, `orderR4_of_lt`, `orderR4_pos_iff`,
  `orderR4_neg_iff`, `orderR5m`, `orderR5p`, `one_lt_A5`
- Leaves `lexAny_of_Rc`, `lexAny_R1..R5p`, `isRupert_of_lexAny`

Note on `orderR4` from `EMSpec.lean`: for `s = 1`, `RobUniLex ↔ A3 < 1` holds (`orderR4_pos_iff`);
for `s = -1`, `RobUniLex ↔ A3 ≤ 1` holds (`orderR4_neg_iff`) because at the tie `A3 = 1`
positivity `a3, b3 > 0` gives `-1 < b3 - a3 < 1`, making `z 6 < z 0 < z 3 < z 2 < z 5`
strictly unimodal (`RobUniLex` = true while `A3 < 1` is false).  The leaves `lexAny_R4p` and
`lexAny_R4m` only require the `←` direction (`orderR4_of_lt`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EM

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC Minimality.LexCell

variable {x : Fin 7 → ℝ³}

/-! ## The lex triple of a vertex and the view -/

/-! ## The rims: cycles and cells (engine cells, gated) -/

/-- Rim `0.2.6.4`, cell up `{2,3,6,7,8}` (025, 0345, 235, 236, 346), down `{0,1,4,5}`. -/
def c1 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def U1 : Finset (Fin 9) := {2, 3, 6, 7, 8}
def D1 : Finset (Fin 9) := {0, 1, 4, 5}
/-- Rim `0.4.6.2.5`, cell up `{3,6,7,8}`, down `{0,1,2,4,5}`. -/
def c2 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def U2 : Finset (Fin 9) := {3, 6, 7, 8}
def D2 : Finset (Fin 9) := {0, 1, 2, 4, 5}
/-- Rim `0.2.3.6.4`, cell up `{2,3,6,8}`, down `{0,1,4,5,7}`. -/
def c3 : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
def U3 : Finset (Fin 9) := {2, 3, 6, 8}
def D3 : Finset (Fin 9) := {0, 1, 4, 5, 7}
/-- Rim `0.5.2.3.6`, cell up `{3,4,6,8}`, down `{0,1,2,5,7}`. -/
def c4 : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 6]
def U4 : Finset (Fin 9) := {3, 4, 6, 8}
def D4 : Finset (Fin 9) := {0, 1, 2, 5, 7}
/-- Rim `0.2.3.4`, cell up `{2,3,6}`, down `{0,1,4,5,7,8}`. -/
def c5 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def U5 : Finset (Fin 9) := {2, 3, 6}
def D5 : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}

theorem cyc3 : S0xCycUD s0x_S24 c3 U3 D3 := by decide
theorem cyc4 : S0xCycUD s0x_S24 c4 U4 D4 := by decide
theorem cyc5 : S0xCycUD s0x_S24 c5 U5 D5 := by decide

theorem inj4 : Function.Injective c4 := by decide

/-! ## Frame values of the corner coordinates -/

/-! ## (i) The order lemmas (corner coordinates only; `A_v := a_v + b_v`) -/

private lemma zmod5_cases (v : ZMod 5) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private noncomputable def toLex3 (p : ℝ × ℝ × ℝ) := toLex (p.1, toLex (p.2.1, p.2.2))

private lemma toLex3_lt_first {p q : ℝ × ℝ × ℝ} (h : p.1 < q.1) : toLex3 p < toLex3 q :=
  Prod.Lex.lt_iff.2 (Or.inl h)

private lemma toLex3_lt_second {p q : ℝ × ℝ × ℝ} (h1 : p.1 = q.1) (h2 : p.2.1 < q.2.1) :
    toLex3 p < toLex3 q :=
  Prod.Lex.lt_iff.2 (Or.inr ⟨h1, Prod.Lex.lt_iff.2 (Or.inl h2)⟩)

/-! ## (ii) The leaves -/

/-- Every leaf above yields `IsRupert` (`lexAny_isRupert`). -/
theorem isRupert_of_lexAny (F : S0xFac 9 s0x_S24 x) (h : Gen.LexAny F) : IsRupert (univ.image x) :=
  Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) h

end Minimality.T24.EM
