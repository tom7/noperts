module

public import Minimality.Type24OffOB1K0B
public import Minimality.Type24OffOB1B2C

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `B = 0` edge of `Bs1Res2` by the flipped mirror Bs view (job IMPB0)

nopert229 notes/RESMAP-OFFOB1.md, section IMPB0.  On `s = 1` (`x 3 - x 4 = t e5`, `e5 = x 5 - x 0`) with `126` up
(`a5 > 1` or the double wall) the view `(x 0 - x 5, x 0 - x 4, -N3)` -- the mirror Bs view of OSPEC10 with its
second level reversed -- has every facet sign derived: `012 016 046` up and `235` down at level 1 through `0` / `5`,
`236` down at level 1 (`t (f7(x 5) - f7(x 0)) = -f7(x 4)`), `126` up (level 1 for `a5 > 1`, level 3 on the double
wall), `346` edge-on at level 1 (`s = 1`) and down at level 2, `025` edge-on at level 1 and UP at level 2 (the
reversal), `0345` down at level 3.  Its rim is `0 4 6 2 5` (`3` hidden), so `RobUniLex` of the rim is the only
condition (`lexAny_of_bs1Flip_R`); with `TBs1` (`2`, `6` at one level-1 depth) it follows from two signs:
`6` below `4` and below `5` along `-e5`, i.e. `⟪x 6 - x 4, e5⟫ > 0`, `⟪x 6 - x 5, e5⟫ > 0` (`lexAny_of_bs1Flip`).

On the edge `B = ⟪x 3 - x 6, e5⟫ = 0` of `Bs1Res2` (left by `E26LRes1` / `E26MRes1`, which need `B > 0`) both signs
hold: `⟪x 6 - x 4, e5⟫ = t |e5|²`, and `ib0_h65`: the face `236` is orthogonal to `e5` (`x 2 - x 6`, `x 3 - x 6`
are both `⊥ e5` and `⊥ N7`), so `e5` and `N7` are proportional (`gram_decomp`), and `f7(x 4) < 0`, `f7(x 5) < 0`
give `⟪x 3 - x 5, e5⟫ > 0`.  Residue: `Bs1Res3` (`B > 0` and one of the two signs failing; mirror on `t = 1`),
`Q45ResWR14` (= `Q45ResWR6` and `Bs1Res3`), **`OpenSpecialR14`** (equivalent to `OpenSpecialR6`), chains `_R14`.

Second part (the B2 branch letters `B2CLet` of OSPEC28): on `T234Br` (`s > 1`) the facet `012` is never edge-on at
level 2 of the T234 view (`b2c_n0E`: `f0(x 4) - f0(x 3) = (1 - s) f0(x 4) - t f0(x 5) > 0`), so the clauses "`012`
edge-on at all three levels" (cone special position and `X6 < 0`) are empty; the cone clause `X6 = 0 = h5 - h4` forces
`kJ = 0` (`b2c_kJ`: `x 3 - x 4` is orthogonal to `x 5 - x 6`, `x 2 - x 6`, `x 4 - x 6`, so they are dependent); the
clause `t234C = 0` with `126` not down needs a point off the double wall (`b2c_dn5_dw`).  Residue `B2CLet2`,
`Q45ResWR15` (= `Q45ResWR4` and `B2CRes2` for `F` and `Sym.sym24 F`), **`OpenSpecialR15`** (equivalent to
`OpenSpecialR4`), chains `_R15`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IB0
open Minimality.LexCell Minimality.T24.ViewGen

/-- Rim `0 4 6 2 5` (facets `012 016 025 046 126` up, `0345 235 236 346` down). -/
def rimFl : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def UFl : Finset (Fin 9) := {0, 1, 2, 4, 5}
def DnFl : Finset (Fin 9) := {3, 6, 7, 8}

/-- The levels of the flipped mirror Bs view `(x 0 - x 5, x 0 - x 4, -N3)`. -/
def levFl : Fin 3 → Lev := ![.pair 0 5, .pair 0 4, .nrm 3 false]

/-- `236` is down at level 1 on `s = 1`: `t (f7(x 5) - f7(x 0)) = -f7(x 4) > 0`. -/
theorem ib0_n7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪F.N 7, x 0 - x 5⟫ < 0 := by
  have h3 := congrArg (fun v => ⟪F.N 7, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 7 3 0, F.inner_sub 7 4 0, F.inner_sub 7 5 0, F.zero 7 3 (by decide), hs] at h3
  rw [F.inner_sub 7 0 5]
  have h4 := F.neg 7 4 (by decide)
  by_contra hc; push Not at hc
  nlinarith

/-- `346` is edge-on at level 1 on `s = 1`: `t (f8(x 5) - f8(x 0)) = f8(x 3) - f8(x 4) = 0`. -/
theorem ib0_n8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪F.N 8, x 0 - x 5⟫ = 0 := by
  have h3 := congrArg (fun v => ⟪F.N 8, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.inner_sub 8 5 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide),
    hs] at h3
  rw [F.inner_sub 8 0 5]
  have : t * (F.f 8 (x 5) - F.f 8 (x 0)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h ht0.ne'
  · linarith

/-- `126` is lex-up in the flipped view: level 1 for `a5 > 1`, level 3 on the double wall (`bs_n53_neg`). -/
theorem ib0_n5 (F : S0xFac 9 s0x_S24 x) (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) :
    LexPos3 ⟪F.N 5, x 0 - x 5⟫ ⟪F.N 5, x 0 - x 4⟫ ⟪F.N 5, -F.N 3⟫ := by
  have h0 := F.neg 5 0 (by decide)
  rcases ha with h5 | ⟨h5, h4⟩
  · left
    rw [F.inner_sub 5 0 5, bs_f5_obl F 5]; nlinarith
  · right
    refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [F.inner_sub 5 0 5, bs_f5_obl F 5, h5]; ring
    · rw [F.inner_sub 5 0 4, bs_f5_obl F 4, h4]; ring
    · rw [inner_neg_right]; linarith [bs_n53_neg F h4 h5]

/-- **The flipped mirror Bs view, rim supplied** (`Bs1Flip`): on `s = 1` with `126` up the view
`(x 0 - x 5, x 0 - x 4, -N3)` is a lex cell as soon as its rim `0 4 6 2 5` is `RobUniLex`. -/
theorem lexAny_of_bs1Flip_R (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1))
    (hR : RobUniLex fun i => lexZ F levFl 0 (rimFl i)) : Gen.LexAny F :=
  lexAny_of_view_R F levFl 0 rimFl UFl DnFl [(7, 0, .neg), (8, 0, .zero)]
    ⟨ib0_n7 F hs ht0 hdec, ib0_n8 F hs ht0 hdec⟩ [(5, true)] (ib0_n5 F ha) (by decide) hR

/-- **The flipped mirror Bs view from two signs** (`Bs1Flip`): on `s = 1`, `TBs1`, `126` up, with `6` below `4`
and below `5` along `-e5` (`⟪x 6 - x 4, e5⟫ > 0`, `⟪x 6 - x 5, e5⟫ > 0`) the view `(x 0 - x 5, x 0 - x 4, -N3)`
is a lex cell (rim `0 4 6 2 5`: the pair `6, 2` lies below `0, 4, 5` at level 1). -/
theorem lexAny_of_bs1Flip (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1))
    (h64 : 0 < ⟪x 6 - x 4, x 5 - x 0⟫) (h65 : 0 < ⟪x 6 - x 5, x 5 - x 0⟫) : Gen.LexAny F := by
  unfold Q45TieLocusBs1 at hT
  have hE5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (bs1_e5_ne F)
  have lv : ∀ v w : Fin 7, ⟪x v, x 0 - x 5⟫ - ⟪x w, x 0 - x 5⟫ = -⟪x v - x w, x 5 - x 0⟫ := by
    intro v w
    rw [← inner_sub_left, show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
  have k64 := lv 6 4
  have k65 := lv 6 5
  have k60 := lv 6 0
  have k50 := lv 5 0
  have k26 := lv 2 6
  rw [inner_sub_left (x 2), hT, sub_self] at k26
  rw [inner_sub_left (x 5)] at k50
  have h60 : 0 < ⟪x 6 - x 0, x 5 - x 0⟫ := by
    rw [show x 6 - x 0 = (x 6 - x 5) + (x 5 - x 0) by abel, inner_add_left]; linarith
  exact lexAny_of_view F levFl 0 rimFl UFl DnFl [(7, 0, .neg), (8, 0, .zero)]
    ⟨ib0_n7 F hs ht0 hdec, ib0_n8 F hs ht0 hdec⟩
    [[(6, 4, 0, .neg)], [(6, 5, 0, .neg)], [(6, 0, 0, .neg)], [(2, 4, 0, .neg)], [(2, 5, 0, .neg)],
      [(2, 0, 0, .neg)]]
    ⟨by show ⟪x 6, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫; linarith,
      by show ⟪x 6, x 0 - x 5⟫ < ⟪x 5, x 0 - x 5⟫; linarith,
      by show ⟪x 6, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫; linarith,
      by show ⟪x 2, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫; linarith,
      by show ⟪x 2, x 0 - x 5⟫ < ⟪x 5, x 0 - x 5⟫; linarith,
      by show ⟪x 2, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫; linarith⟩
    [(5, true)] (ib0_n5 F ha) [] trivial (by decide)

/-- Negative control: without the clause "6 below 5" (`h65`) the rim of the flipped view is not certified. -/
example : viewOK levFl rimFl UFl DnFl [(7, 0, .neg), (8, 0, .zero)]
    [[(6, 4, 0, .neg)], [(6, 0, 0, .neg)], [(2, 4, 0, .neg)], [(2, 0, 0, .neg)]] [(5, true)] [] = false := by
  decide

/-- Negative control: with the second level NOT reversed (`x 4 - x 0`, the mirror Bs view) `025` is down and the
facet check of the rim `0 4 6 2 5` fails. -/
example : viewOK ![.pair 0 5, .pair 4 0, .nrm 3 false] rimFl UFl DnFl [(7, 0, .neg), (8, 0, .zero)]
    [[(6, 4, 0, .neg)], [(6, 5, 0, .neg)], [(6, 0, 0, .neg)], [(2, 4, 0, .neg)], [(2, 5, 0, .neg)],
      [(2, 0, 0, .neg)]] [(5, true)] [] = false := by
  decide

/-- **On `B = 0` the face `236` is orthogonal to `e5`, so `3` lies above `5` along `e5`**: on `s = 1`, `TBs1`
and `⟪x 3 - x 6, e5⟫ = 0`, `⟪x 6 - x 5, e5⟫ > 0`.  (`u = x 2 - x 6`, `v = x 3 - x 6` are `⊥ e5` and `⊥ N7`, so
`gram_decomp` gives `G ⟪e5, w⟫ = det(u, v, w) K5`, `G ⟪N7, w⟫ = det(u, v, w) K7`; at `w = x 4 - x 3 = -t e5` and
`w = x 5 - x 3` this is `-t |e5|² f7(x 5) = ⟪e5, x 5 - x 3⟫ f7(x 4)`.) -/
theorem ib0_h65 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hB : ⟪x 3 - x 6, x 5 - x 0⟫ = 0) : 0 < ⟪x 6 - x 5, x 5 - x 0⟫ := by
  unfold Q45TieLocusBs1 at hT
  set e := x 5 - x 0 with he
  set u := x 2 - x 6
  set v := x 3 - x 6
  have hE5 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (bs1_e5_ne F)
  have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm, inner_sub_left, hT, sub_self]
  have hev : ⟪e, v⟫ = 0 := by rw [real_inner_comm]; exact hB
  have h7u : ⟪F.N 7, u⟫ = 0 := by
    rw [F.inner_sub 7 2 6, F.zero 7 2 (by decide), F.zero 7 6 (by decide), sub_self]
  have h7v : ⟪F.N 7, v⟫ = 0 := by
    rw [F.inner_sub 7 3 6, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_self]
  have h5u : ⟪F.N 5, u⟫ = 0 := by
    rw [F.inner_sub 5 2 6, F.zero 5 2 (by decide), F.zero 5 6 (by decide), sub_self]
  have h5v : ⟪F.N 5, v⟫ ≠ 0 := by
    rw [F.inner_sub 5 3 6, F.zero 5 6 (by decide), sub_zero]; exact (F.neg 5 3 (by decide)).ne
  have hG := Q45.gram_pos u v (F.N 5) (sub_ne_zero_of_ne F (by decide)) h5u h5v
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have g1 := Q45.gram_decomp u v (x 4 - x 3) e
  have g2 := Q45.gram_decomp u v (x 4 - x 3) (F.N 7)
  have g3 := Q45.gram_decomp u v (x 5 - x 3) e
  have g4 := Q45.gram_decomp u v (x 5 - x 3) (F.N 7)
  rw [heu, hev] at g1 g3
  rw [h7u, h7v] at g2 g4
  have h43 : x 4 - x 3 = -(t • e) := by
    rw [show x 4 - x 3 = -((x 3 - x 0) - (x 4 - x 0)) by abel, hdec, hs, one_smul]; abel_nf
  have q1 : ⟪e, x 4 - x 3⟫ = -(t * ⟪e, e⟫) := by rw [h43, inner_neg_right, real_inner_smul_right]
  have f4 : ⟪F.N 7, x 4 - x 3⟫ < 0 := by
    rw [F.inner_sub 7 4 3, F.zero 7 3 (by decide), sub_zero]; exact F.neg 7 4 (by decide)
  have f5 : ⟪F.N 7, x 5 - x 3⟫ < 0 := by
    rw [F.inner_sub 7 5 3, F.zero 7 3 (by decide), sub_zero]; exact F.neg 7 5 (by decide)
  rw [q1] at g1
  have key : G * G * (-(t * ⟪e, e⟫) * ⟪F.N 7, x 5 - x 3⟫ - ⟪e, x 5 - x 3⟫ * ⟪F.N 7, x 4 - x 3⟫) = 0 := by
    linear_combination (G * ⟪F.N 7, x 5 - x 3⟫) * g1 +
      (det3 u v (x 4 - x 3) * det3 u v e) * g4 - (G * ⟪F.N 7, x 4 - x 3⟫) * g3 -
      (det3 u v (x 5 - x 3) * det3 u v e) * g2
  have hGG : G * G ≠ 0 := mul_ne_zero hG.ne' hG.ne'
  have k2 : -(t * ⟪e, e⟫) * ⟪F.N 7, x 5 - x 3⟫ = ⟪e, x 5 - x 3⟫ * ⟪F.N 7, x 4 - x 3⟫ := by
    have := (mul_eq_zero.1 key).resolve_left hGG; linarith
  have hq : ⟪e, x 5 - x 3⟫ < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos ht0 hE5, mul_nonneg hc (neg_nonneg.2 f4.le)]
  have : ⟪x 6 - x 5, e⟫ = -⟪x 3 - x 6, e⟫ - ⟪e, x 5 - x 3⟫ := by
    rw [real_inner_comm (x 5 - x 3) e, show x 6 - x 5 = -(x 3 - x 6) - (x 5 - x 3) by abel, inner_sub_left,
      inner_neg_left]
  rw [this, hB]; linarith

/-- **The `B = 0` edge is closed** (`Bs1Flip` with `ib0_h65`): on `s = 1`, `TBs1`, `126` up and
`⟪x 3 - x 6, e5⟫ = 0` the flipped mirror Bs view is a lex cell. -/
theorem lexAny_of_b0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s = 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) (hB : ⟪x 3 - x 6, x 5 - x 0⟫ = 0) :
    Gen.LexAny F := by
  refine lexAny_of_bs1Flip F hs ht0 hdec hT ha ?_ (ib0_h65 F hs ht0 hdec hT hB)
  have hE5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (bs1_e5_ne F)
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec, hs, one_smul]; abel
  rw [show x 6 - x 4 = -(x 3 - x 6) + (x 3 - x 4) by abel, inner_add_left, inner_neg_left, hB, h34,
    real_inner_smul_left]
  nlinarith [mul_pos ht0 hE5]

/-! ### The residue -/

/-- What a residue point satisfies on `s = 1` / `TBs1` with `126` up after `Bs1Flip`: `B = ⟪x 3 - x 6, e5⟫ > 0`
and `6` not below both `4` and `5` along `-e5`; the mirror on `t = 1` / `TCt1` (`x ∘ pi24`, `s, t` swapped). -/
def Bs1Res3 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (s = 1 → Q45TieLocusBs1 x → (1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) →
    0 < ⟪x 3 - x 6, x 5 - x 0⟫ ∧ (⟪x 6 - x 4, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 6 - x 5, x 5 - x 0⟫ ≤ 0)) ∧
  (t = 1 → Q45TieLocusCt1 x → (1 < oblX0 x 4 ∨ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)) →
    0 < ⟪x 3 - x 2, x 4 - x 0⟫ ∧ (⟪x 2 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 2 - x 4, x 4 - x 0⟫ ≤ 0))

/-- The `s = 1` side for any solid of the family (used for `F` and `Sym.sym24 F`). -/
theorem bs1Res3_side (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) (hs : s = 1)
    (hT : Q45TieLocusBs1 x) (ha : 1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) :
    0 < ⟪x 3 - x 6, x 5 - x 0⟫ ∧ (⟪x 6 - x 4, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 6 - x 5, x 5 - x 0⟫ ≤ 0) := by
  refine ⟨?_, ?_⟩
  · have hB0 := (bs1Res2_of F hs0 ht0 hdec hL).1 hs hT ha
    rcases hB0.lt_or_eq with h | h
    · exact h
    · exact absurd (lexAny_of_b0 F hs ht0 hdec hT ha h.symm) hL
  · by_contra hc
    push Not at hc
    exact hL (lexAny_of_bs1Flip F hs ht0 hdec hT ha hc.1 hc.2)

/-- **Off the lex cells `Bs1Res3` holds** (`bs1Res3_side` for `F` and for `Sym.sym24 F`). -/
theorem bs1Res3_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : Bs1Res3 x s t := by
  refine ⟨bs1Res3_side F hs0 ht0 hdec hL, fun ht hT ha => ?_⟩
  have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec]; abel
  have hL' : ¬ Gen.LexAny (Sym.sym24 F) := fun h => hL (Sym.lexAny_sym F h)
  have hT' : Q45TieLocusBs1 (x ∘ Sym.pi24) := by
    unfold Q45TieLocusBs1
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_5, Sym.pi24_6]
    exact hT.symm
  have ha' : 1 < oblX0 (x ∘ Sym.pi24) 5 ∨ (oblX0 (x ∘ Sym.pi24) 5 = 1 ∧ oblX0 (x ∘ Sym.pi24) 4 = 1) := by
    rw [Sym.oblX0_comp_pi24, Sym.oblX0_comp_pi24, Sym.pi24_4, Sym.pi24_5]; exact ha
  have h := bs1Res3_side (Sym.sym24 F) ht0 hs0 hdec' hL' ht hT' ha'
  simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6] at h
  exact h

/-- `Q45ResWR6` with the letters `Bs1Res3` at its decomposition. -/
def Q45ResWR14 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR6 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    Bs1Res3 x s t

/-- **`Q45ResWR6 ⊆ Q45ResWR14`** off the lex cells. -/
theorem q45ResWR14_of_R6 {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : Q45ResWR6 F) : Q45ResWR14 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.2
  exact ⟨h, s, t, hs, ht, hst, hd, bs1Res3_of F hs ht hd hL⟩

/-- [OPEN] **The special piece after IMPB0, Rupert form**: `OpenSpecialR6` with `Q45ResWR14` in place of
`Q45ResWR6` (equivalent to it: `openSpecialR14_iff_R6`). -/
def OpenSpecialR14 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR14 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR14 ↔ OpenSpecialR6` (`q45ResWR14_of_R6` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR14_iff_R6 : OpenSpecialR14 ↔ OpenSpecialR6 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR14_of_R6 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (after IMPB0) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R14 (h1 : OpenOB1) (h2 : OpenSpecialR14) : Open24Rupert :=
  open24Rupert_of_split_R6 h1 (openSpecialR14_iff_R6.1 h2)

/-! ### The B2 branch letters (`B2CLet`, OSPEC28) narrowed -/

/-- **`012` is up at level 2 of the T234 view on `T234Br`**: `⟪N0, x 4 - x 3⟫ = (1 - s) f0(x 4) - t f0(x 5) > 0`. -/
theorem b2c_n0E (F : S0xFac 9 s0x_S24 x) (hB : T234Br F) : 0 < ⟪F.N 0, x 4 - x 3⟫ := by
  obtain ⟨s, t, hs, ht, hd, -, -, -⟩ := hB
  have h3 := congrArg (fun v => ⟪F.N 0, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 0 3 0, F.inner_sub 0 4 0, F.inner_sub 0 5 0, F.zero 0 0 (by decide)] at h3
  rw [F.inner_sub 0 4 3]
  have h4 := F.neg 0 4 (by decide)
  have h5 := F.neg 0 5 (by decide)
  nlinarith [mul_pos (sub_pos.2 hs) (neg_pos.2 h4), mul_pos ht (neg_pos.2 h5)]

/-- So `012` is up or down in every T234 view `(b, x 4 - x 3, x 5 - x 6)` on `T234Br` (never edge-on at all
levels). -/
theorem b2c_n0_lex (F : S0xFac 9 s0x_S24 x) (hB : T234Br F) (b : ℝ³) : T234Up F b 0 ∨ T234Dn F b 0 := by
  unfold T234Up T234Dn LexPos3
  rcases lt_trichotomy ⟪F.N 0, b⟫ 0 with h | h | h
  · right; left; linarith
  · left; right; exact ⟨h, Or.inl (b2c_n0E F hB)⟩
  · left; left; exact h

/-- **The cone corner `h4 = h5` of the branch forces `kJ = 0`**: on `T234BrJ` with `⟪x 4, x 3 - x 4⟫ = ⟪x 5, x 3 -
x 4⟫` the vector `E = x 4 - x 3` is orthogonal to `x 2 - x 6`, `x 5 - x 6`, `x 4 - x 6` (`gram_decomp`). -/
theorem b2c_kJ (F : S0xFac 9 s0x_S24 x) (hB : T234BrJ F) (h45 : ⟪x 4, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 := by
  obtain ⟨t52, t62⟩ := b2c_ties F hB
  obtain ⟨-, h56, -⟩ := hB
  have hEu : ⟪x 4 - x 3, x 2 - x 6⟫ = 0 := by
    rw [real_inner_comm, show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, t62, neg_zero]
  have hEv : ⟪x 4 - x 3, x 5 - x 6⟫ = 0 := by
    rw [real_inner_comm, show x 5 - x 6 = (x 5 - x 2) - (x 6 - x 2) by abel, inner_sub_left, t52, t62, sub_zero]
  have hEw : ⟪x 4 - x 3, x 4 - x 6⟫ = 0 := by
    have e1 : ⟪x 4 - x 6, x 3 - x 4⟫ = 0 := by rw [inner_sub_left, h45, h56, sub_self]
    rw [real_inner_comm, show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_right, e1, neg_zero]
  set E := x 4 - x 3
  set u := x 2 - x 6
  set v := x 5 - x 6
  set w := x 4 - x 6
  have h5u : ⟪F.N 5, u⟫ = 0 := by
    rw [F.inner_sub 5 2 6, F.zero 5 2 (by decide), F.zero 5 6 (by decide), sub_self]
  have h5v : ⟪F.N 5, v⟫ ≠ 0 := by
    rw [F.inner_sub 5 5 6, F.zero 5 6 (by decide), sub_zero]; exact (F.neg 5 5 (by decide)).ne
  have hG := Q45.gram_pos u v (F.N 5) (sub_ne_zero_of_ne F (by decide)) h5u h5v
  have hEE := b2c_ee_pos F
  have g1 := Q45.gram_decomp u v E E
  have g2 := Q45.gram_decomp u v w E
  rw [hEu, hEv] at g1 g2
  rw [hEw] at g2
  have hd : det3 u v E ≠ 0 := by
    intro h0; rw [h0] at g1; nlinarith [mul_pos hG hEE]
  have hw : det3 u v w = 0 := by
    have : det3 u v w * det3 u v E = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hd
  have e := det3_expand u v w
  rw [det3_expand]
  rw [hw] at e
  linear_combination e

/-- **On the double wall `126` is down at `t234C = 0`** (`t234_prod5` with `t234_z6`: edge-on at level 1; `a3 = a4`
makes it edge-on at level 2; level 3 is `-f5(x 5) > 0`). -/
theorem b2c_dn5_dw (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1)
    (hC : t234C x = 0) : T234Dn F (t234b x) 5 := by
  obtain ⟨β, -, hβ⟩ := t234_prod5 F hB
  have hz := t234_z6 F hB.1.1
  rw [hC, zero_mul] at hβ
  have h5b : ⟪F.N 5, t234b x⟫ = 0 := (mul_eq_zero.1 hβ).resolve_right hz.ne
  obtain ⟨s, t, -, -, hd, -⟩ := hB.1.1
  have h3 := obl3_a F hd
  rw [hw4, hw5] at h3
  have hw3 : oblX0 x 3 = 1 := by rw [h3]; ring
  right
  refine ⟨by rw [h5b, neg_zero], Or.inr ⟨?_, ?_⟩⟩
  · rw [F.inner_sub 5 4 3, bs_f5_obl F 4, bs_f5_obl F 3, hw4, hw3]; ring
  · rw [F.inner_sub 5 5 6, F.zero 5 6 (by decide), bs_f5_obl F 5, hw5]
    have := F.neg 5 0 (by decide); linarith

/-- What is left of `B2CLet` (OSPEC28): the cone corner `X6 = 0 = h5 - h4` with `046` not down, now on `kJ = 0`;
`t234C = 0` with `126` not down, off the double wall; the corner `t234C < 0`, `Qd ≤ 0`, acute angle `0 4 3`,
`⟪e4, e5⟫ < 0` (unchanged).  The two "`012` edge-on" clauses are gone. -/
def B2CLet2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 ≤ t234X6 x ∧ 0 ≤ t234C x ∧
    ((t234X6 x = 0 ∧ ⟪x 4, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ ∧ ¬ T234Dn F (t234b x) 4 ∧
        det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) ∨
      (t234C x = 0 ∧ ¬ T234Dn F (t234b x) 5 ∧ ¬ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)))) ∨
  (t234C x < 0 ∧ b2cQd x ≤ 0 ∧ 0 < ⟪x 0 - x 4, x 3 - x 4⟫ ∧ ⟪x 4 - x 0, x 5 - x 0⟫ < 0)

/-- **`B2CLet ⊆ B2CLet2` on the branch** (`b2c_n0_lex`, `b2c_kJ`, `b2c_dn5_dw`). -/
theorem b2cLet2_of (F : S0xFac 9 s0x_S24 x) (hB : T234BrL F) (h : B2CLet F) : B2CLet2 F := by
  rcases h with ⟨hX, hC, ha | hb | hc⟩ | hii | ⟨-, hu, hd⟩
  · exact Or.inl ⟨hX, hC, Or.inl ⟨ha.1, ha.2.1, ha.2.2, b2c_kJ F hB.1 ha.2.1⟩⟩
  · exact absurd (b2c_n0_lex F hB.1.1 (t234b x)) (by tauto)
  · exact Or.inl ⟨hX, hC, Or.inr ⟨hc.1, hc.2, fun hw => hc.2 (b2c_dn5_dw F hB hw.1 hw.2 hc.1)⟩⟩
  · exact Or.inr hii
  · exact absurd (b2c_n0_lex F hB.1.1 (t234b x)) (by tauto)

/-- The branch letters after IMPB0: on `T234BrL` the point is in `B2CLet2`. -/
def B2CRes2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := T234BrL F → B2CLet2 F

/-- `Q45ResWR4` with the narrowed branch letters `B2CRes2` (main and mirror). -/
def Q45ResWR15 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR4 F ∧ B2CRes2 F ∧ B2CRes2 (Sym.sym24 F)

/-- **`Q45ResWR4 ⊆ Q45ResWR15`** (no extra hypothesis). -/
theorem q45ResWR15_of_R4 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWR4 F) : Q45ResWR15 F :=
  ⟨h, fun hB => b2cLet2_of F hB (h.2.1 hB), fun hB => b2cLet2_of (Sym.sym24 F) hB (h.2.2 hB)⟩

/-- [OPEN] **The special piece after IMPB0 on the B2 lineage, Rupert form**: `OpenSpecialR4` with `Q45ResWR15` in
place of `Q45ResWR4` (equivalent to it: `openSpecialR15_iff_R4`). -/
def OpenSpecialR15 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR15 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR15 ↔ OpenSpecialR4`. -/
theorem openSpecialR15_iff_R4 : OpenSpecialR15 ↔ OpenSpecialR4 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR15_of_R4 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (B2 lineage after IMPB0) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R15 (h1 : OpenOB1) (h2 : OpenSpecialR15) : Open24Rupert :=
  open24Rupert_of_split_R4 h1 (openSpecialR15_iff_R4.1 h2)

end IB0

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR14` (IMPB0). -/
theorem open24Rupert_of_cellCoverEmpty28_R14 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR14) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R6 hN (OSpec.openSpecialR14_iff_R6.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR14`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R14 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR14) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R6 hN (OSpec.openSpecialR14_iff_R6.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR14`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R14 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR14) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R6 hN (OSpec.openSpecialR14_iff_R6.1 hS)

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR15` (IMPB0). -/
theorem open24Rupert_of_cellCoverEmpty28_R15 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR15) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R4 hN (OSpec.openSpecialR15_iff_R4.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR15`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R15 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR15) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R4 hN (OSpec.openSpecialR15_iff_R4.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR15`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R15 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR15) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R4 hN (OSpec.openSpecialR15_iff_R4.1 hS)

end Minimality.T24.Cell
