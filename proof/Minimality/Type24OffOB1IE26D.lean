module

public import Minimality.Type24OffOB1IE26C

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `D56` view with its other rim orders on the `τ > 0` half of `E26M` (job IMPE26D)

nopert229 notes/RESMAP-OFFOB1.md section IMPE26D.  The split "`IE26BD15 F ∨ IE26CD56 F`" on the `τ > 0` stratum
(`s = 1`, `TBs1`, `D = 0`, `⟪e4, e5⟫ < 0`) is FALSE: a broad block-coordinate adversary (affine shapes drawn directly
in the frame `e4, e5, d = x 2 - x 6`, metric block diagonal) has exact sides where both letter sets fail, and 480 of
them are closed by no cut of the chain (nopert229 data/hard/holekit/impe26d_fail.lines).  All 480 have the `D15`
facet pattern `236` down, `346` up, and all are closed by the view along `x 5 - x 6` with a rim order that
`IE26CD56` does not name:

* `012` down (`⟪N0, x 5 - x 6⟫ < 0`): the up facets are `025 0345 235` (membership), the rim is the 4-cycle `0 2 3 4`
  (vertex `1` leaves the rim), unimodal iff neither diagonal `{0, 3}`, `{2, 4}` lies wholly above the other
  (`IE26DD56n`, two lex rim clauses as in the `uu` case of `IE26BD15`).
* `012` up with the monotone arc `0 < 1 < 2 < 3` along `x 5 - x 6` (`IE26DD56u`; on a 5-cycle a strictly monotone
  path through four vertices leaves one peak, `3` or `4`, wherever `4` lies; `IE26CD56` needs `1 < 0` instead).

`lexAny_of_ie26dD56`: either letter set gives a lex cell (generic `lexAny_of_view`, no piece hypothesis).
Residue `E26M23Fail F = E26M20Fail F ∧ (τ > 0 → ¬ IE26DD56 F)`, `Q45ResWR23 = Q45ResWR20 ∧ E26M23Res`,
**`OpenSpecialR23`** (equivalent to `OpenSpecialR20`), chains `..._R23`.  The letters are named, not derived.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IE26D
open Minimality.LexCell

/-- **The `D56` letters with `012` down** (level 1 along `x 5 - x 6`): rim `0 2 3 4`, neither diagonal wholly above
the other. -/
def IE26DD56n (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 5 - x 6⟫ < 0 ∧ (D56Lt x 0 2 ∨ D56Lt x 0 4 ∨ D56Lt x 3 2 ∨ D56Lt x 3 4) ∧
    (D56Lt x 2 0 ∨ D56Lt x 2 3 ∨ D56Lt x 4 0 ∨ D56Lt x 4 3)

/-- **The `D56` letters with `012` up and the monotone arc `0 < 1 < 2 < 3`** (level 1 along `x 5 - x 6`, rim
`0 1 2 3 4`). -/
def IE26DD56u (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, x 5 - x 6⟫ ∧ D56Lt x 0 1 ∧ D56Lt x 1 2 ∧ D56Lt x 2 3

/-- The two new letter sets of the `D56` view. -/
def IE26DD56 (F : S0xFac 9 s0x_S24 x) : Prop := IE26DD56n F ∨ IE26DD56u F

/-- **The `D56` view with `012` down** (named lemma "IE26Dn"): the view `(x 5 - x 6, x 3 - x 4, -N3)`, generic at
level 1, rim `0 2 3 4`, `025 0345 235` up and the other six facets down (all but `012` by membership). -/
theorem lexAny_of_ie26dD56n (F : S0xFac 9 s0x_S24 x) (h : IE26DD56n F) : Gen.LexAny F := by
  obtain ⟨h0, c1, c2⟩ := h
  have f : ∀ {v w : Fin 7}, D56Lt x v w → LexLt3 (ViewGen.lexZ F ![.pair 5 6, .pair 3 4, .nrm 3 false]
      ![0, 0, 0] v) (ViewGen.lexZ F ![.pair 5 6, .pair 3 4, .nrm 3 false] ![0, 0, 0] w) :=
    fun h => Or.inl (sub_pos.2 h)
  exact ViewGen.lexAny_of_view F ![.pair 5 6, .pair 3 4, .nrm 3 false] ![0, 0, 0] rimDB DnDB UDB
    [(0, 0, .neg)] h0 [] trivial [] trivial
    [[(0, 2), (0, 4), (3, 2), (3, 4)], [(2, 0), (2, 3), (4, 0), (4, 3)]]
    ⟨c1.imp f (Or.imp f (Or.imp f f)), c2.imp f (Or.imp f (Or.imp f f))⟩ (by decide)

/-- **The `D56` view with `012` up and the arc `0 < 1 < 2 < 3`** (named lemma "IE26Du"): rim `0 1 2 3 4`
(`UEM` / `DnEM`), the certificate of a monotone 4-vertex path on a 5-cycle. -/
theorem lexAny_of_ie26dD56u (F : S0xFac 9 s0x_S24 x) (h : IE26DD56u F) : Gen.LexAny F := by
  obtain ⟨h0, c01, c12, c23⟩ := h
  exact ViewGen.lexAny_of_view F ![.pair 5 6, .pair 3 4, .nrm 3 false] ![0, 0, 0] rimEM UEM DnEM
    [(0, 0, .pos)] h0
    [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(2, 3, 0, .neg)]] ⟨c01, c12, c23⟩ [] trivial [] trivial (by decide)

/-- **The new `D56` letters give a lex cell** (named lemma "IE26D"). -/
private theorem lexAny_of_ie26dD56 (F : S0xFac 9 s0x_S24 x) (h : IE26DD56 F) : Gen.LexAny F :=
  h.elim (lexAny_of_ie26dD56n F) (lexAny_of_ie26dD56u F)

/-- Negative control: with `012` down, one diagonal clause alone does not certify the rim `0 2 3 4`. -/
example : ViewGen.viewOK ![.pair 5 6, .pair 3 4, .nrm 3 false] rimDB DnDB UDB [(0, 0, .neg)] [] []
    [[(0, 2), (0, 4), (3, 2), (3, 4)]] = false := by decide

/-- Negative control: with `012` up, dropping `1 < 2` leaves two possible peaks (`1` and `3` or `4`). -/
example : ViewGen.viewOK ![.pair 5 6, .pair 3 4, .nrm 3 false] rimEM UEM DnEM [(0, 0, .pos)]
    [[(0, 1, 0, .neg)], [(2, 3, 0, .neg)]] [] [] = false := by decide

/-! ### The residue: `τ > 0` with the `D15`, mirror `D02` and all `D56` letter sets failing -/

/-- `E26M20Fail` off `lexAny_of_ie26dD56`. -/
def E26M23Fail (F : S0xFac 9 s0x_S24 x) : Prop :=
  E26M20Fail F ∧ (0 < ⟪x 0 - x 1, x 2 - x 6⟫ → ¬ IE26DD56 F)

/-- **Off every lex cell an `E26M20Fail` point is in `E26M23Fail`.** -/
private theorem e26M23Fail_of (F : S0xFac 9 s0x_S24 x) (hF : E26M20Fail F) (hL : ¬ Gen.LexAny F) : E26M23Fail F :=
  ⟨hF, fun _ h => hL (lexAny_of_ie26dD56 F h)⟩

/-- The `s = 1` side of the narrowed residue. -/
def E26M23Res1 (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26M23Fail F

/-- Both sides: `s = 1` and its mirror `t = 1` (`Sym.sym24 F`). -/
def E26M23Res (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  E26M23Res1 F s ∧ E26M23Res1 (Sym.sym24 F) t

/-- **`E26M20Res` off every lex cell is in `E26M23Res`.** -/
private theorem e26M23Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : E26M20Res F s t) (hL : ¬ Gen.LexAny F) :
    E26M23Res F s t :=
  ⟨fun hs hT hB => e26M23Fail_of F (h.1 hs hT hB) hL,
    fun ht hT hB => e26M23Fail_of (Sym.sym24 F) (h.2 ht hT hB) (fun hc => hL (Sym.lexAny_sym F hc))⟩

/-- `Q45ResWR20` with the newly lettered part of `E26M` removed (`E26M23Res` at its decomposition). -/
def Q45ResWR23 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR20 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26M23Res F s t

/-- **`Q45ResWR20` off every lex cell is in `Q45ResWR23`.** -/
theorem q45ResWR23_of_R20 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWR20 F) (hL : ¬ Gen.LexAny F) : Q45ResWR23 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hE⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, e26M23Res_of F hE hL⟩

end IE26D

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

end Minimality.T24.Cell
