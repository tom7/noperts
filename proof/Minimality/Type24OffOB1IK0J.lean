module

public import Minimality.Type24OffOB1IK0I

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: four-cycle edge views on the K0 tie residue (job K0EDGE5)

nopert229 notes/RESMAP-OFFOB1.md section K0EDGE5.

After K0EDGE4 the K0 tie residue is `K0I0Res`: class `R1b` / `R2` / a tie with a second valley along `x 2 - x 1`.
Five edge views, mostly with a 4-cycle rim, take most of it (sampled):
* `J36 = (x 3 - x 6, x 6 - x 5, x 6 - x 4)`, rim `0 2 6 4` (`012` down, `025` up along `x 3 - x 6`);
* `J25 = (x 2 - x 5, x 5 - x 6, x 5 - x 3)`, rim `0 5 3 6` (`016` up, `046`, `346` down along `x 2 - x 5`) or
  rim `0 4 3 5` (`016`, `046`, `346` up);
* `J23 = (x 2 - x 3, x 3 - x 6, x 1 - x 0)`, rim `0 5 3 6` (`016` up, `046` down along `x 2 - x 3`, `236` up along
  `x 1 - x 0`);
  with `016` down instead: rim `0 1 6 3 5`, letters `3 < 5`, `3 < 6`, `5 < 0`, and `1` not a valley (`J23B`);
* `J50 = (x 5 - x 0, x 5 - x 6, x 5 - x 3)`, rim `0 2 6 4` (`346` up along `x 5 - x 0`; `126` down and `236` up are
  derived from the parallelism `x 5 - x 4 ∥ x 2 - x 6`, with `a4 > 1` and `e40_f7`).
Every other facet sign is membership (`Lev.facSgn`).  The rim letter of a 4-cycle `a b c d` is `Q4`: neither
opposite pair is strictly below the other pair at level 1 (two clauses of four lex atoms; `quadsOK` on the 4-cycle).
The letters are the case split (`K0JGood`); they are NOT derived from the class signs.  What is left is `K0J0Res`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0J
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### The views -/

def levJ36 : Fin 3 → Lev := ![.pair 3 6, .pair 6 5, .pair 6 4]
def levJ25 : Fin 3 → Lev := ![.pair 2 5, .pair 5 6, .pair 5 3]
def levJ23 : Fin 3 → Lev := ![.pair 2 3, .pair 3 6, .pair 1 0]
def levJ50 : Fin 3 → Lev := ![.pair 5 0, .pair 5 6, .pair 5 3]

def rimJ0264 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def rimJ0536 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
def rimJ0435 : ZMod 4 → Fin 7 := ![0, 4, 3, 5]
def rimJ01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-- The robust-unimodality letter of the 4-cycle `a b c d` along `w`: neither opposite pair is strictly below
the other (level 1, strict). -/
def Q4 (x : Fin 7 → ℝ³) (w : ℝ³) (a b c d : Fin 7) : Prop :=
  (⟪x b, w⟫ < ⟪x a, w⟫ ∨ ⟪x d, w⟫ < ⟪x a, w⟫ ∨ ⟪x b, w⟫ < ⟪x c, w⟫ ∨ ⟪x d, w⟫ < ⟪x c, w⟫) ∧
    (⟪x a, w⟫ < ⟪x b, w⟫ ∨ ⟪x c, w⟫ < ⟪x b, w⟫ ∨ ⟪x a, w⟫ < ⟪x d, w⟫ ∨ ⟪x c, w⟫ < ⟪x d, w⟫)

/-! ### The rim certificates -/

theorem j36_ok : viewOK levJ36 rimJ0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} [(0, 0, .neg), (2, 0, .pos)] [] []
    [[(2, 0), (4, 0), (2, 6), (4, 6)], [(0, 2), (6, 2), (0, 4), (6, 4)]] = true := by
  decide

theorem j25a_ok : viewOK levJ25 rimJ0536 {0, 1, 2, 5, 6, 7} {3, 4, 8} [(1, 0, .pos), (4, 0, .neg), (8, 0, .neg)]
    [] [] [[(5, 0), (6, 0), (5, 3), (6, 3)], [(0, 5), (3, 5), (0, 6), (3, 6)]] = true := by
  decide

theorem j25b_ok : viewOK levJ25 rimJ0435 {0, 1, 2, 4, 5, 6, 7, 8} {3} [(1, 0, .pos), (4, 0, .pos), (8, 0, .pos)]
    [] [] [[(4, 0), (5, 0), (4, 3), (5, 3)], [(0, 4), (3, 4), (0, 5), (3, 5)]] = true := by
  decide

theorem j23_ok : viewOK levJ23 rimJ0536 {0, 1, 2, 5, 6, 7} {3, 4, 8} [(1, 0, .pos), (4, 0, .neg), (7, 2, .pos)]
    [] [] [[(5, 0), (6, 0), (5, 3), (6, 3)], [(0, 5), (3, 5), (0, 6), (3, 6)]] = true := by
  decide

theorem j50_ok : viewOK levJ50 rimJ0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} [(5, 0, .neg), (7, 0, .pos), (8, 0, .pos)]
    [] [] [[(2, 0), (4, 0), (2, 6), (4, 6)], [(0, 2), (6, 2), (0, 4), (6, 4)]] = true := by
  decide

/-- Rim `0 1 6 3 5` of `J23` (`016` down): `3` at the bottom, `5 < 0`, `1` not a valley. -/
theorem j23b_ok : viewOK levJ23 rimJ01635 {0, 2, 5, 6, 7} {1, 3, 4, 8} [(1, 0, .neg), (4, 0, .neg), (7, 2, .pos)]
    [] [] [[(3, 5)], [(3, 6)], [(5, 0)], [(0, 1), (6, 1)]] = true := by
  decide

/-- Negative control: rim `0 1 6 3 5` of `J23` without "`5` below `0`" fails. -/
example : viewOK levJ23 rimJ01635 {0, 2, 5, 6, 7} {1, 3, 4, 8} [(1, 0, .neg), (4, 0, .neg), (7, 2, .pos)]
    [] [] [[(3, 5)], [(3, 6)], [(0, 1), (6, 1)]] = false := by
  decide

/-- Negative control: rim `0 2 6 4` of `J36` with only one of the two `Q4` clauses fails. -/
example : viewOK levJ36 rimJ0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} [(0, 0, .neg), (2, 0, .pos)] [] []
    [[(2, 0), (4, 0), (2, 6), (4, 6)]] = false := by
  decide

/-- Negative control: `J50` without the `346` fact fails. -/
example : viewOK levJ50 rimJ0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} [(5, 0, .neg), (7, 0, .pos)]
    [] [] [[(2, 0), (4, 0), (2, 6), (4, 6)], [(0, 2), (6, 2), (0, 4), (6, 4)]] = false := by
  decide

/-! ### The letters -/

/-- The letters of the five views, six rims (facet signs at the level that is not membership, and `Q4` of the rim). -/
def K0JGood (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 0, x 3 - x 6⟫ < 0 ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧ Q4 x (x 3 - x 6) 0 2 6 4) ∨
  (0 < ⟪F.N 1, x 2 - x 5⟫ ∧ ⟪F.N 4, x 2 - x 5⟫ < 0 ∧ ⟪F.N 8, x 2 - x 5⟫ < 0 ∧ Q4 x (x 2 - x 5) 0 5 3 6) ∨
  (0 < ⟪F.N 1, x 2 - x 5⟫ ∧ 0 < ⟪F.N 4, x 2 - x 5⟫ ∧ 0 < ⟪F.N 8, x 2 - x 5⟫ ∧ Q4 x (x 2 - x 5) 0 4 3 5) ∨
  (0 < ⟪F.N 1, x 2 - x 3⟫ ∧ ⟪F.N 4, x 2 - x 3⟫ < 0 ∧ 0 < ⟪F.N 7, x 1 - x 0⟫ ∧ Q4 x (x 2 - x 3) 0 5 3 6) ∨
  (⟪F.N 1, x 2 - x 3⟫ < 0 ∧ ⟪F.N 4, x 2 - x 3⟫ < 0 ∧ 0 < ⟪F.N 7, x 1 - x 0⟫ ∧ ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∧
    ⟪x 3, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫ ∧ ⟪x 5, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∧
    (⟪x 0, x 2 - x 3⟫ < ⟪x 1, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 1, x 2 - x 3⟫)) ∨
  (1 < oblX0 x 4 ∧ 0 < ⟪F.N 8, x 5 - x 0⟫ ∧ Q4 x (x 5 - x 0) 0 2 6 4)

/-- A facet through `2` and `6` has the same height difference along `x 5 - x 0` as along `x 4 - x 0`
(`x 5 - x 4 ∥ x 2 - x 6`, `e40_par`). -/
theorem k0j_f26 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {t : Fin 9} (h2 : 2 ∈ s0x_S24 t)
    (h6 : 6 ∈ s0x_S24 t) : ⟪F.N t, x 5 - x 0⟫ = ⟪F.N t, x 4 - x 0⟫ := by
  have hp := e40_par F hkJ hS3 h4 (F.N t)
  have e1 : ⟪F.N t, x 5 - x 0⟫ - ⟪F.N t, x 4 - x 0⟫ = ⟪x 5, F.N t⟫ - ⟪x 4, F.N t⟫ := by
    simp only [inner_sub_right, real_inner_comm]; ring
  have e2 : ⟪x 2, F.N t⟫ - ⟪x 6, F.N t⟫ = ⟪F.N t, x 2 - x 6⟫ := by
    simp only [inner_sub_right, real_inner_comm]
  rw [F.inner_sub, F.zero t 2 h2, F.zero t 6 h6, sub_self] at e2
  rw [e2, mul_zero] at hp
  linarith

/-- The `Q4` letter as the lex clauses of the view. -/
theorem k0j_q4 (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) {a b c d : Fin 7}
    (h : Q4 x ((L 0).vec F 0) a b c d) :
    LexRimFacts F L (fun _ => 0) [[(b, a), (d, a), (b, c), (d, c)], [(a, b), (c, b), (a, d), (c, d)]] :=
  ⟨h.1.imp lexLt3_of_lt (Or.imp lexLt3_of_lt (Or.imp lexLt3_of_lt lexLt3_of_lt)),
    h.2.imp lexLt3_of_lt (Or.imp lexLt3_of_lt (Or.imp lexLt3_of_lt lexLt3_of_lt))⟩

/-- **The four-cycle edge views** on `kJ = 0 ∩ S3` (`a4 ≥ 1`, `s + t > 1`, the decomposition of `x 3 - x 0`):
wherever `K0JGood` holds there is a lex cell.  No tie, no sign of `g`, no class letter, no `CbarIn`. -/
theorem lexAny_of_k0j (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hG : K0JGood F) : Gen.LexAny F := by
  rcases hG with ⟨a, b, q⟩ | ⟨a, b, c, q⟩ | ⟨a, b, c, q⟩ | ⟨a, b, c, q⟩ | ⟨a, b, c, d1, d2, d3, d4⟩ | ⟨hA, a, q⟩
  · exact lexAny_of_view F levJ36 (fun _ => 0) rimJ0264 {2, 3, 6, 7, 8} {0, 1, 4, 5} [(0, 0, .neg), (2, 0, .pos)]
      ⟨a, b⟩ [] trivial [] trivial _ (k0j_q4 F levJ36 q) j36_ok
  · exact lexAny_of_view F levJ25 (fun _ => 0) rimJ0536 {0, 1, 2, 5, 6, 7} {3, 4, 8}
      [(1, 0, .pos), (4, 0, .neg), (8, 0, .neg)] ⟨a, b, c⟩ [] trivial [] trivial _ (k0j_q4 F levJ25 q) j25a_ok
  · exact lexAny_of_view F levJ25 (fun _ => 0) rimJ0435 {0, 1, 2, 4, 5, 6, 7, 8} {3}
      [(1, 0, .pos), (4, 0, .pos), (8, 0, .pos)] ⟨a, b, c⟩ [] trivial [] trivial _ (k0j_q4 F levJ25 q) j25b_ok
  · exact lexAny_of_view F levJ23 (fun _ => 0) rimJ0536 {0, 1, 2, 5, 6, 7} {3, 4, 8}
      [(1, 0, .pos), (4, 0, .neg), (7, 2, .pos)] ⟨a, b, c⟩ [] trivial [] trivial _ (k0j_q4 F levJ23 q) j23_ok
  · exact lexAny_of_view F levJ23 (fun _ => 0) rimJ01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
      [(1, 0, .neg), (4, 0, .neg), (7, 2, .pos)] ⟨a, b, c⟩ [] trivial [] trivial
      [[(3, 5)], [(3, 6)], [(5, 0)], [(0, 1), (6, 1)]] ⟨lexLt3_of_lt d1, lexLt3_of_lt d2, lexLt3_of_lt d3, d4.imp lexLt3_of_lt lexLt3_of_lt⟩ j23b_ok
  · have f5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := by
      rw [k0j_f26 F hkJ hS3 h4 (by decide) (by decide)]; exact e40_f5neg F hA
    have f7 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
      rw [k0j_f26 F hkJ hS3 h4 (by decide) (by decide)]; exact e40_f7 F hkJ hS3 h4 hst hdec
    exact lexAny_of_view F levJ50 (fun _ => 0) rimJ0264 {2, 3, 6, 7, 8} {0, 1, 4, 5}
      [(5, 0, .neg), (7, 0, .pos), (8, 0, .pos)] ⟨f5, f7, a⟩ [] trivial [] trivial _ (k0j_q4 F levJ50 q) j50_ok

/-! ### The residue and the chain -/

/-- What a point of the K0 tie off the lex cells satisfies after K0EDGE5: no `K0JGood` (no tie used). -/
def K0J0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ¬ K0JGood F

/-- **Off the lex cells `kJ = 0 ∩ S3` has no `K0JGood`** (`lexAny_of_k0j`). -/
theorem k0J0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : K0J0Res F :=
  fun hkJ hS3 hG => hL (lexAny_of_k0j F hkJ hS3 h4 hst hdec hG)

/-- `Q45ResWR36` with the K0EDGE5 leftover. -/
def Q45ResWR37 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR36 F ∧ K0J0Res F

/-- **`Q45ResWR36 ⊆ Q45ResWR37`** off the lex cells, in the corner `a4 ≥ 1` (the decomposition comes from
`Q45ResWR19`). -/
theorem q45ResWR37_of_R36 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (hL : ¬ Gen.LexAny F)
    (h : Q45ResWR36 F) : Q45ResWR37 F := by
  obtain ⟨s, t, -, -, hst, hd, -⟩ := h.1.1.1.1.1.1.1.2
  exact ⟨h, k0J0Res_of F h4 hst hd hL⟩

/-- [OPEN] **The special piece after K0EDGE5, Rupert form**: `OpenSpecialR36` with `Q45ResWR37` in place of
`Q45ResWR36` (equivalent to it: `openSpecialR37_iff_R36`). -/
def OpenSpecialR37 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR37 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR37 ↔ OpenSpecialR36` (`q45ResWR37_of_R36` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR37_iff_R36 : OpenSpecialR37 ↔ OpenSpecialR36 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR37_of_R36 h4 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR37 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R37 (h : OpenSpecialR37) : OpenSpecialQU :=
  openSpecialQU_of_R36 (openSpecialR37_iff_R36.1 h)

/-- [PROVED] Generic + special (after K0EDGE5) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R37 (h1 : OpenOB1) (h2 : OpenSpecialR37) : Open24Rupert :=
  open24Rupert_of_split_R36 h1 (openSpecialR37_iff_R36.1 h2)

end IK0J

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR37` (K0EDGE5). -/
theorem open24Rupert_of_cellCoverEmpty28_R37 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR37) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R36 hN (OSpec.openSpecialR37_iff_R36.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR37`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R37 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR37) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R36 hN (OSpec.openSpecialR37_iff_R36.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR37`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R37 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR37) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R36 hN (OSpec.openSpecialR37_iff_R36.1 hS)

end Minimality.T24.Cell
