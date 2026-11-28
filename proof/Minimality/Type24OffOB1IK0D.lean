module

public import Minimality.Type24OffOB1IK0C

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the edge-16 view on the K0 ∩ S3 tie (job IMPK0D)

nopert229 notes/RESMAP-OFFOB1.md section IMPK0D.

IMPK0C (`Type24OffOB1IK0C`) left on `S3` with the `0 / 1` tie `⟪x 0 - x 1, x 2 - x 6⟫ = 0` the failure of an
`E12View` rim letter (`K0S3TieRes`).  Sampled, every such point has `0` below `1` along the edge `1 2` (on the tie the
same as along the edge `1 6`), so `1` is not the lowest rim vertex and the view along the OTHER edge at `1` takes over.
**`E61View`** = `(x 6 - x 1, x 1 - x 3, x 0 - x 5)`.  Facets: `012` down, `046`, `236`, `346` up (membership:
`6` on them, `1` off); `016`, `126` contain `1, 6` (edge-on at level 1) and are up at level 2 (`1` on them, `3` off);
`025` down (`a5 ≥ 1`, `b5 > 0`); `0345` down (`S3` and `a4 ≥ 1`, edge-on exactly when `a4 = 1`, then down at
level 2); `235` selects the rim: down (or edge-on, then down at level 2) gives `0 1 2 3 4`, up gives `0 1 2 5 3 4`.
Rim letters (heights `h v = ⟪x v, x 6 - x 1⟫`): `0` below `1` and `4`, `1` below `2`, and either `3` above `2`
or `4` (rim `0 1 2 3 4`) or `2` below `5` below `3` (rim `0 1 2 5 3 4`).  `1` below `2` is DERIVED (`e61_one_two`:
on the tie, with `0` below `1`, it is `¬ OB1`); the others are the leftover `K0V61Res`.  No `kJ`, no metric facet
letter.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0D
open Minimality.LexCell Minimality.T24.ViewGen

/-- The `E61View` levels `(x 6 - x 1, x 1 - x 3, x 0 - x 5)`. -/
def levE61 : Fin 3 → Lev := ![.pair 6 1, .pair 1 3, .pair 0 5]

/-- The rim of `E61View` when `235` is down: `0 1 2 3 4`. -/
def rimE61B : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UE61B : Finset (Fin 9) := {1, 4, 5, 7, 8}
def DnE61B : Finset (Fin 9) := {0, 2, 3, 6}

/-- The rim of `E61View` when `235` is up: `0 1 2 5 3 4`. -/
def rimE61A : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]
def UE61A : Finset (Fin 9) := {1, 4, 5, 6, 7, 8}
def DnE61A : Finset (Fin 9) := {0, 2, 3}

/-- `S3` and `a4 ≥ 1` put `2` (hence `6`) weakly above `1` on `0345` (the inequality of `e12_f3`). -/
theorem s3_f3_le (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) :
    F.f 3 (x 2) - F.f 3 (x 1) ≤ 0 := by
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
  rw [z0, z4, ← hS3] at r
  by_contra hc; push Not at hc
  nlinarith [mul_pos (by linarith : (0 : ℝ) < oblX2 x 4 + oblX6 x 4) hc,
    mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4 - 1) (by linarith : (0 : ℝ) ≤ -F.f 3 (x 1))]

/-- `0345` lex-down in `E61View` (`S3`, `a4 ≥ 1`). -/
theorem e61_f3 (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) :
    FacLex F levE61 (fun _ => 0) 3 false := by
  have hle := s3_f3_le F hS3 h4
  have z3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have n1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  show LexPos3 (-⟪F.N 3, x 6 - x 1⟫) (-⟪F.N 3, x 1 - x 3⟫) (-⟪F.N 3, x 0 - x 5⟫)
  rw [F.inner_sub, F.inner_sub, z3, ← hS3]
  rcases hle.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩

/-- `025` down along `x 6 - x 1` (`a5 ≥ 1`, `b5, c5 > 0`). -/
theorem e61_f2 (F : S0xFac 9 s0x_S24 x) (h5 : 1 ≤ oblX0 x 5) : ⟪F.N 2, x 6 - x 1⟫ < 0 := by
  have T := M4.type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hf : ∀ a b : Fin 7, ⟪x a - x b, F.N 2⟫ = F.f 2 (x a) - F.f 2 (x b) := fun a b => by
    rw [real_inner_comm, F.inner_sub]
  have r := rep_inner F 5 (F.N 2)
  simp only [hf] at r
  have z0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have z2 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have z5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have n1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  rw [z0, z2, z5] at r
  rw [F.inner_sub]
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hc5.le hc, mul_pos (by linarith : (0 : ℝ) < oblX0 x 5 + oblX2 x 5 - 1)
    (by linarith : (0 : ℝ) < -F.f 2 (x 1))]

/-- `235` lex-down in `E61View` when it is not up along `x 6 - x 1`. -/
theorem e61_f6dn (F : S0xFac 9 s0x_S24 x) (h6 : ⟪F.N 6, x 6 - x 1⟫ ≤ 0) :
    FacLex F levE61 (fun _ => 0) 6 false := by
  have n1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have z3 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  show LexPos3 (-⟪F.N 6, x 6 - x 1⟫) (-⟪F.N 6, x 1 - x 3⟫) (-⟪F.N 6, x 0 - x 5⟫)
  rw [F.inner_sub 6 1 3, z3]
  rcases h6.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩

theorem e61B_ok : viewOK levE61 rimE61B UE61B DnE61B [(2, 0, .neg)]
    [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)], [(2, 3, 0, .neg), (4, 3, 0, .neg)]]
    [(3, false), (6, false)] [] = true := by
  decide

theorem e61A_ok : viewOK levE61 rimE61A UE61A DnE61A [(2, 0, .neg), (6, 0, .pos)]
    [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)], [(2, 5, 0, .neg)], [(5, 3, 0, .neg)]] [(3, false)] [] =
      true := by
  decide

/-- Negative control: rim `0 1 2 3 4` without the letter "`3` above `2` or `4`" fails. -/
example : viewOK levE61 rimE61B UE61B DnE61B [(2, 0, .neg)]
    [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)]] [(3, false), (6, false)] [] = false := by
  decide

/-- Negative control: rim `0 1 2 5 3 4` without the letter `2` below `5` fails. -/
example : viewOK levE61 rimE61A UE61A DnE61A [(2, 0, .neg), (6, 0, .pos)]
    [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)], [(5, 3, 0, .neg)]] [(3, false)] [] = false := by
  decide

/-- Negative control: rim `0 1 2 5 3 4` without the letter `5` below `3` fails. -/
example : viewOK levE61 rimE61A UE61A DnE61A [(2, 0, .neg), (6, 0, .pos)]
    [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)], [(2, 5, 0, .neg)]] [(3, false)] [] = false := by
  decide

/-- **`E61View`: the view along the edge `1 6`** (`(x 6 - x 1, x 1 - x 3, x 0 - x 5)`; `S3`, `a4 ≥ 1`,
`a5 ≥ 1`; no `kJ`, no tie).  With heights `h v = ⟪x v, x 6 - x 1⟫`: `0` below `1` and `4`, `1` below `2`, and either
`235` not up along `x 6 - x 1` and `3` above `2` or `4`, or `235` up and `2` below `5` below `3`. -/
theorem lexAny_of_e61 (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (h01 : ⟪x 0, x 6 - x 1⟫ < ⟪x 1, x 6 - x 1⟫)
    (h12 : ⟪x 1, x 6 - x 1⟫ < ⟪x 2, x 6 - x 1⟫) (h04 : ⟪x 0, x 6 - x 1⟫ < ⟪x 4, x 6 - x 1⟫)
    (hR : (⟪F.N 6, x 6 - x 1⟫ ≤ 0 ∧ (⟪x 2, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫ ∨ ⟪x 4, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫)) ∨
      (0 < ⟪F.N 6, x 6 - x 1⟫ ∧ ⟪x 2, x 6 - x 1⟫ < ⟪x 5, x 6 - x 1⟫ ∧ ⟪x 5, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫)) :
    Gen.LexAny F := by
  have f3 := e61_f3 F hS3 h4
  have f2 := e61_f2 F h5
  rcases hR with ⟨h6, h3⟩ | ⟨h6, h25, h53⟩
  · exact lexAny_of_view F levE61 (fun _ => 0) rimE61B UE61B DnE61B [(2, 0, .neg)] f2
      [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)], [(2, 3, 0, .neg), (4, 3, 0, .neg)]]
      ⟨h01, h12, h04, h3⟩ [(3, false), (6, false)] ⟨f3, e61_f6dn F h6⟩ [] trivial e61B_ok
  · exact lexAny_of_view F levE61 (fun _ => 0) rimE61A UE61A DnE61A [(2, 0, .neg), (6, 0, .pos)] ⟨f2, h6⟩
      [[(0, 1, 0, .neg)], [(1, 2, 0, .neg)], [(0, 4, 0, .neg)], [(2, 5, 0, .neg)], [(5, 3, 0, .neg)]]
      ⟨h01, h12, h04, h25, h53⟩ [(3, false)] f3 [] trivial e61A_ok

/-- On the `0 / 1` tie along `x 2 - x 6`, with `0` below `1` along `x 6 - x 1`, `¬ OB1` puts `1` below `2` along
`x 6 - x 1` (the same tie identity as `e12_one_low`). -/
theorem e61_one_two (hO : ¬ H24K.SAT.OB1 x) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hlo : ⟪x 0, x 6 - x 1⟫ < ⟪x 1, x 6 - x 1⟫) : ⟪x 1, x 6 - x 1⟫ < ⟪x 2, x 6 - x 1⟫ := by
  have e : ⟪x 0 - x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ + ⟪x 0 - x 1, x 2 - x 6⟫ := by
    rw [← inner_add_right]; congr 1; abel
  rw [h01, add_zero] at e
  have a0 : ⟪x 0, x 6 - x 1⟫ - ⟪x 1, x 6 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := (inner_sub_left _ _ _).symm
  have a2 : ⟪x 2, x 6 - x 1⟫ - ⟪x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := (inner_sub_left _ _ _).symm
  have b0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
  have b6 : ⟪x 6, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_left, real_inner_comm]
  rcases e12_one_low hO h01 with h | h <;> linarith

/-- **`K0S3E61`: the K0 ∩ S3 tie closes by `E61View`** given `0` below `1` and `4` and the rim letter ("`3` above
`2` or `4`" for rim `0 1 2 3 4`, "`2` below `5` below `3`" for rim `0 1 2 5 3 4`); `1` below `2` is `¬ OB1`. -/
theorem lexAny_of_k0s3_e61 (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hlo : ⟪x 0, x 6 - x 1⟫ < ⟪x 1, x 6 - x 1⟫) (h04 : ⟪x 0, x 6 - x 1⟫ < ⟪x 4, x 6 - x 1⟫)
    (hR : (⟪F.N 6, x 6 - x 1⟫ ≤ 0 ∧ (⟪x 2, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫ ∨ ⟪x 4, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫)) ∨
      (0 < ⟪F.N 6, x 6 - x 1⟫ ∧ ⟪x 2, x 6 - x 1⟫ < ⟪x 5, x 6 - x 1⟫ ∧ ⟪x 5, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫)) :
    Gen.LexAny F :=
  lexAny_of_e61 F hS3 h4 h5 hlo (e61_one_two hO h01 hlo) h04 hR

/-! ### The residue -/

/-- What a residue point satisfies on `S3` with the `0 / 1` tie along `x 2 - x 6` after `K0S3E61`: an `E61View`
letter fails (`1` not above `0`, `4` not above `0`, or the rim letter). -/
def K0V61Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    ⟪x 1, x 6 - x 1⟫ ≤ ⟪x 0, x 6 - x 1⟫ ∨ ⟪x 4, x 6 - x 1⟫ ≤ ⟪x 0, x 6 - x 1⟫ ∨
      (⟪F.N 6, x 6 - x 1⟫ ≤ 0 ∧ ⟪x 3, x 6 - x 1⟫ ≤ ⟪x 2, x 6 - x 1⟫ ∧ ⟪x 3, x 6 - x 1⟫ ≤ ⟪x 4, x 6 - x 1⟫) ∨
      (0 < ⟪F.N 6, x 6 - x 1⟫ ∧ (⟪x 5, x 6 - x 1⟫ ≤ ⟪x 2, x 6 - x 1⟫ ∨ ⟪x 3, x 6 - x 1⟫ ≤ ⟪x 5, x 6 - x 1⟫))

/-- **Off the lex cells an `E61View` letter fails on the tie** (`lexAny_of_k0s3_e61`). -/
theorem k0V61Res_of (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hL : ¬ Gen.LexAny F) : K0V61Res F := by
  intro hS3 h01
  by_contra hc
  simp only [not_or, not_and, not_le] at hc
  obtain ⟨hlo, h04, hB, hA⟩ := hc
  apply hL
  rcases le_or_gt ⟪F.N 6, x 6 - x 1⟫ 0 with h6 | h6
  · have h3 : ⟪x 2, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫ ∨ ⟪x 4, x 6 - x 1⟫ < ⟪x 3, x 6 - x 1⟫ := by
      rcases le_or_gt ⟪x 3, x 6 - x 1⟫ ⟪x 2, x 6 - x 1⟫ with h | h
      · exact Or.inr (hB h6 h)
      · exact Or.inl h
    exact lexAny_of_k0s3_e61 F hO hS3 h4 h5 h01 hlo h04 (Or.inl ⟨h6, h3⟩)
  · obtain ⟨a, b⟩ := hA h6
    exact lexAny_of_k0s3_e61 F hO hS3 h4 h5 h01 hlo h04 (Or.inr ⟨h6, a, b⟩)

/-- `Q45ResWR22` with the `E61View` letters failing on the tie. -/
def Q45ResWR26 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR22 F ∧ K0V61Res F

/-- **`Q45ResWR22 ⊆ Q45ResWR26`** off the lex cells, off `OB1`, under the corner. -/
theorem q45ResWR26_of_R22 {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hL : ¬ Gen.LexAny F) (h : Q45ResWR22 F) : Q45ResWR26 F :=
  ⟨h, k0V61Res_of F hO h4 h5 hL⟩

/-- [OPEN] **The special piece after IMPK0D, Rupert form**: `OpenSpecialR22` with `Q45ResWR26` in place of
`Q45ResWR22` (equivalent to it: `openSpecialR26_iff_R22`). -/
def OpenSpecialR26 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR26 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR26 ↔ OpenSpecialR22` (`q45ResWR26_of_R22` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR26_iff_R22 : OpenSpecialR26 ↔ OpenSpecialR22 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR26_of_R22 hO h4 h5 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR26 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R26 (h : OpenSpecialR26) : OpenSpecialQU :=
  openSpecialQU_of_R22 (openSpecialR26_iff_R22.1 h)

/-- [PROVED] Generic + special (after IMPK0D) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R26 (h1 : OpenOB1) (h2 : OpenSpecialR26) : Open24Rupert :=
  open24Rupert_of_split_R22 h1 (openSpecialR26_iff_R22.1 h2)

end IK0D

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR26` (IMPK0D). -/
theorem open24Rupert_of_cellCoverEmpty28_R26 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR26) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R22 hN (OSpec.openSpecialR26_iff_R22.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR26`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R26 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR26) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R22 hN (OSpec.openSpecialR26_iff_R22.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR26`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R26 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR26) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R22 hN (OSpec.openSpecialR26_iff_R22.1 hS)

end Minimality.T24.Cell
