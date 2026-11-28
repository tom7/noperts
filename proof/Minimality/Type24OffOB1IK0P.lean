module

public import Minimality.Type24OffOB1IK0O

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the V1 pair on the `a4 = 1` face of the K0 tie (job K0V2C)

nopert229 notes/RESMAP-OFFOB1.md section K0V2C.

On `T = kJ = 0 ∩ S3` with `a4 = 1` (frame at `1`: `x 3, x 4, x 5` on the plane `a = 1`) the views
`V1 = (x 1 - x 6, x 5 - x 3, x 0 - x 1)` (rim `0 1 2 5 3 4`) and `V1' = (x 1 - x 6, x 5 - x 3, x 1 - x 0)`
(rim `0 1 6 2 5`) have all facet letters derived: membership, two identities of the plane `a = 1`
(`0345` level at level 1 by `S3`, `126` level at level 2) and three affine signs (`025` up and `235` down along
`x 1 - x 6`, `016` down along `x 5 - x 3`), which use `a5 ≥ 1` and the frame bracket `a3 b5 > a5 b3` only
(`k0p_ff`).  The rim unimodality of the two views (`K0V1Rim`) is metric and stays a hypothesis (SAMPLED).
`k0_tie_empty_of_rim`: the K0 tie piece is empty given `K0V2Rim2` (IK0O) and `K0V1Rim`.  Residue `K0P0Res`, chain
`OpenSpecialR45`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0P
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### The two views -/

/-- `V1 = (x 1 - x 6, x 5 - x 3, x 0 - x 1)`. -/
def levP1 : Fin 3 → Lev := ![.pair 1 6, .pair 5 3, .pair 0 1]
/-- `V1' = (x 1 - x 6, x 5 - x 3, x 1 - x 0)`. -/
def levP1' : Fin 3 → Lev := ![.pair 1 6, .pair 5 3, .pair 1 0]
/-- Rim of `V1`. -/
def rimP1 : ZMod 6 → Fin 7 := ![0, 1, 2, 5, 3, 4]
/-- Rim of `V1'`. -/
def rimP1' : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]
/-- The non-membership facet signs of both views (levels 1 and 2 are shared). -/
def ffP1 : List FacFact := [(2, 0, .pos), (6, 0, .neg), (3, 0, .zero), (5, 1, .zero), (1, 1, .neg)]

/-- `V1`: up `012 025 0345`. -/
theorem k0p_cell1 : cellOK levP1 rimP1 {0, 2, 3} {1, 4, 5, 6, 7, 8} ffP1 [] = true := by decide

/-- `V1'`: up `012 025 126`. -/
theorem k0p_cell1' : cellOK levP1' rimP1' {0, 2, 5} {1, 3, 4, 6, 7, 8} ffP1 [] = true := by decide

/-- Negative control: `V1` without the `235` sign fails. -/
example : cellOK levP1 rimP1 {0, 2, 3} {1, 4, 5, 6, 7, 8}
    [(2, 0, .pos), (3, 0, .zero), (5, 1, .zero), (1, 1, .neg)] [] = false := by decide

/-- Negative control: `V1'` without the `126` level-2 identity fails. -/
example : cellOK levP1' rimP1' {0, 2, 5} {1, 3, 4, 6, 7, 8}
    [(2, 0, .pos), (6, 0, .neg), (3, 0, .zero), (1, 1, .neg)] [] = false := by decide

/-! ### The facet signs -/

/-- **The five facet signs** of `V1` / `V1'` on `T` with `a4 = 1` and the bracket `a3 b5 > a5 b3`. -/
theorem k0p_sgn (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ}
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪F.N 2, x 1 - x 6⟫ ∧ ⟪F.N 6, x 1 - x 6⟫ < 0 ∧ ⟪F.N 3, x 1 - x 6⟫ = 0 ∧
      ⟪F.N 5, x 5 - x 3⟫ = 0 ∧ ⟪F.N 1, x 5 - x 3⟫ < 0 := by
  have T := M4.type24OfFac F
  obtain ⟨hA5, hc5e, hl, ha3, hb3, hc3⟩ := k0o_frame F hkJ hS3 hA.ge hbr hdec
  rw [hA] at hA5 ha3
  have ha3' : oblX0 x 3 = 1 := by rw [ha3]; ring
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := by linarith
  rw [ha3', hA5] at hb2
  have hb53 : 0 < oblX2 x 5 - oblX2 x 3 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `025`: `c5 (f1 - f6) = -f1 (a5 + b5 - 1)`
    have ev5 := M4.fac_eval F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide), hA5] at ev5
    have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have key : oblX6 x 5 * ⟪F.N 2, x 1 - x 6⟫ = -F.f 2 (x 1) * oblX2 x 5 := by
      rw [F.inner_sub]; linear_combination ev5
    have : 0 < oblX6 x 5 * ⟪F.N 2, x 1 - x 6⟫ := by rw [key]; nlinarith
    exact pos_of_mul_pos_right this hc5.le
  · -- `235`: `(c3 - c5) (f6 - f1) = (b3 - b5) f1`, `c3 - c5 = (σ - 1) c4 + (1 - t) λ > 0`
    have ev3 := M4.fac_eval F 6 3
    have ev5 := M4.fac_eval F 6 5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide), ha3'] at ev3
    rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide), hA5] at ev5
    have h1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
    have ht1 : 0 < 1 - t := by
      rw [hb3] at hb53; nlinarith
    have hc35 : 0 < oblX6 x 3 - oblX6 x 5 := by
      rw [hc3, hc5e]; nlinarith [mul_pos (by linarith : (0 : ℝ) < s + t - 1) hc4, mul_pos ht1 hl]
    have key : (oblX6 x 3 - oblX6 x 5) * (F.f 6 (x 6) - F.f 6 (x 1)) =
        (oblX2 x 3 - oblX2 x 5) * F.f 6 (x 1) := by linear_combination ev5 - ev3
    have hp : 0 < (oblX6 x 3 - oblX6 x 5) * (F.f 6 (x 6) - F.f 6 (x 1)) := by
      rw [key]; exact mul_pos_of_neg_of_neg (by linarith) h1
    rw [F.inner_sub]; linarith [pos_of_mul_pos_right hp hc35.le]
  · -- `0345` on `a = 1`: `(b4 + c4) (f6 - f1) = 0` (with `S3`)
    have ev4 := M4.fac_eval F 3 4
    rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), hA, hS3] at ev4
    have key : (oblX2 x 4 + oblX6 x 4) * (F.f 3 (x 6) - F.f 3 (x 1)) = 0 := by linear_combination -ev4
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · rw [F.inner_sub]; linarith
  · -- `126 = {a = 0}`: `f5 (v) = a_v f5 (x 0)`
    have ev3 := M4.fac_eval F 5 3
    have ev5 := M4.fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev3 ev5
    rw [F.inner_sub, ev3, ev5, ha3', hA5]; ring
  · -- `016 = {b = 0}`: `f1 (v) = b_v f1 (x 2)`
    have ev3 := M4.fac_eval F 1 3
    have ev5 := M4.fac_eval F 1 5
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev3 ev5
    have h2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    rw [F.inner_sub, ev3, ev5]
    nlinarith [mul_pos hb53 (neg_pos.2 h2)]

/-- The facet facts of `V1` (as `FacFacts`). -/
theorem k0p_ff (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ}
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (fr : Fin 3 → ℝ³) :
    FacFacts F levP1 fr ffP1 ∧ FacFacts F levP1' fr ffP1 := by
  obtain ⟨h2, h6, h3, h5, h1⟩ := k0p_sgn F hkJ hS3 hA hbr hb2 hst hdec
  exact ⟨⟨h2, h6, h3, h5, h1⟩, ⟨h2, h6, h3, h5, h1⟩⟩

/-- The rim facts of the V1 pair (metric; SAMPLED, not derived): the `V1` rim or the `V1'` rim is lex-unimodal. -/
def K0V1Rim (F : S0xFac 9 s0x_S24 x) : Prop :=
  RobUniLex (fun i => lexZ F levP1 ![0, 0, 0] (rimP1 i)) ∨ RobUniLex (fun i => lexZ F levP1' ![0, 0, 0] (rimP1' i))

/-- **The V1 pair has a lex cell** on `T` with `a4 = 1` and the bracket `a3 b5 > a5 b3`, given `K0V1Rim`. -/
theorem lexAny_of_k0V1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hA : oblX0 x 4 = 1)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ}
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hR : K0V1Rim F) :
    Gen.LexAny F := by
  obtain ⟨f1, f1'⟩ := k0p_ff F hkJ hS3 hA hbr hb2 hst hdec ![0, 0, 0]
  rcases hR with h | h
  · exact lexAny_of_view_R F levP1 ![0, 0, 0] rimP1 {0, 2, 3} {1, 4, 5, 6, 7, 8} ffP1 f1 [] trivial k0p_cell1 h
  · exact lexAny_of_view_R F levP1' ![0, 0, 0] rimP1' {0, 2, 5} {1, 3, 4, 6, 7, 8} ffP1 f1' [] trivial k0p_cell1' h

/-! ### The residue and the K0 tie -/

/-- What is left of the K0 tie after K0V2C: `zK 5 ≤ 0`, a K0I tie, and `a4 = 1` with `zK 4 > 0` and `K0V1Rim`
failing, or `zK 4 ≤ 0` with `K0V2Rim2` failing. -/
def K0P0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ K0ITie F ∧ ((oblX0 x 4 = 1 ∧ 0 < zK x 4 ∧ ¬ K0V1Rim F) ∨ (zK x 4 ≤ 0 ∧ ¬ K0V2Rim2 F))

/-- **Off the lex cells `K0O0Res` gives `K0P0Res`** (`lexAny_of_k0V1`). -/
theorem k0P0Res_of (F : S0xFac 9 s0x_S24 x) (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ}
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : K0O0Res F)
    (hL : ¬ Gen.LexAny F) : K0P0Res F := by
  intro hkJ hS3 h01
  obtain ⟨hz5, hT, hor⟩ := hO hkJ hS3 h01
  refine ⟨hz5, hT, hor.imp (fun h => ⟨h.1, h.2, fun hR => hL ?_⟩) id⟩
  exact lexAny_of_k0V1 F hkJ hS3 h.1 hbr hb2 hst hdec hR

/-- **The K0 tie piece is empty given the two rim facts**: `K0P0Res` with `K0V2Rim2` and `K0V1Rim` excludes the
tie stratum. -/
theorem k0_tie_empty_of_rim (F : S0xFac 9 s0x_S24 x) (hP : K0P0Res F) (h2 : K0V2Rim2 F) (h1 : K0V1Rim F) :
    ¬ (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ F.f 3 (x 2) = F.f 3 (x 6) ∧
      ⟪x 0 - x 1, x 2 - x 6⟫ = 0) := by
  rintro ⟨hkJ, hS3, h01⟩
  rcases (hP hkJ hS3 h01).2.2 with h | h
  · exact h.2.2 h1
  · exact h.2 h2

/-- `Q45ResWR44` with the K0V2C leftover. -/
def Q45ResWR45 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR44 F ∧ K0P0Res F

/-- **`Q45ResWR44 ⊆ Q45ResWR45`** off the lex cells, with the bracket `a3 b5 > a5 b3`. -/
theorem q45ResWR45_of_R44 {F : S0xFac 9 s0x_S24 x} (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (hL : ¬ Gen.LexAny F) (h : Q45ResWR44 F) :
    Q45ResWR45 F := by
  obtain ⟨s, t, -, -, hst, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0P0Res_of F hbr hb2 hst hd h.2 hL⟩

/-- [OPEN] **The special piece after K0V2C, Rupert form**: `OpenSpecialR44` with `Q45ResWR45` in place of
`Q45ResWR44` (equivalent to it: `openSpecialR45_iff_R44`). -/
def OpenSpecialR45 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR45 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR45 ↔ OpenSpecialR44` (`q45ResWR45_of_R44` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR45_iff_R44 : OpenSpecialR45 ↔ OpenSpecialR44 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR45_of_R44 b3 b2 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR45 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R45 (h : OpenSpecialR45) : OpenSpecialQU :=
  openSpecialQU_of_R44 (openSpecialR45_iff_R44.1 h)

/-- [PROVED] Generic + special (after K0V2C) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R45 (h1 : OpenOB1) (h2 : OpenSpecialR45) : Open24Rupert :=
  open24Rupert_of_split_R44 h1 (openSpecialR45_iff_R44.1 h2)

end IK0P

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR45` (K0V2C). -/
theorem open24Rupert_of_cellCoverEmpty28_R45 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR45) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R44 hN (OSpec.openSpecialR45_iff_R44.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR45`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R45 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR45) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R44 hN (OSpec.openSpecialR45_iff_R44.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR45`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R45 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR45) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R44 hN (OSpec.openSpecialR45_iff_R44.1 hS)

end Minimality.T24.Cell
