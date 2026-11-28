module

public import Minimality.Type24OffOB1IK0M

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the view `V2 = (x 1 - x 4, x 0 - x 5, x 1 - x 0)` on the K0 tie with `zK 4 ≤ 0` (job K0V2)

nopert229 notes/RESMAP-OFFOB1.md section K0V2.

On the K0 tie (`kJ = 0`, S3, `⟪x 0 - x 1, x 2 - x 6⟫ = 0`) with `zK 4 ≤ 0` (`zK v = ⟪x v - x 0, x 6 - x 2⟫`; then
`zK 5 < 0` by `zK 5 = zK 4 - δ |d|²`) the view `V2` has a lex cell on every sampled point (49263 of 49263, the
K0ITie letters are not needed, nor `a4 > 1`).  Level 1 `x 1 - x 4` decides every facet except `025`, `235`, `236` by
membership; `025` is up (a fact, `K0V2Hyp`), `235` / `236` give three cells:
* A: `235`, `236` up, rim `6 0 5 3`;
* B: `235` up, `236` down, rim `6 0 5 3 2`;
* C: `235`, `236` down, rim `6 0 5 2`.
(`235` down with `236` up is never sampled; it is excluded in `K0V2Hyp`.)  The rim needs `2 < 6` (C, B; derived
here from `zK 4 ≤ 0` and the tie: `⟪x 6 - x 2, x 1 - x 4⟫ = -zK 4`, level 2 `-zK 5 > 0`)
and the unimodality of the rest of the rim (`K0NA`, `K0NB`, `K0N5`: exactly the RobUniLex conditions given `2 < 6`).
These facts are the hypothesis `K0V2Hyp` (SAMPLED, not derived); `lexAny_of_k0V2` is the view lemma.  The residue after K0V2 is `K0N0Res`:
`a4 = 1` with `zK 4 > 0` (V1 territory, not formalized) or `zK 4 ≤ 0` with `K0V2Hyp` failing.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0N
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### The view and its three cells -/

def levN : Fin 3 → Lev := ![.pair 1 4, .pair 0 5, .pair 1 0]
def rimNA : ZMod 4 → Fin 7 := ![6, 0, 5, 3]
def rimNB : ZMod 5 → Fin 7 := ![6, 0, 5, 3, 2]
def rimNC : ZMod 4 → Fin 7 := ![6, 0, 5, 2]

/-- A: `235`, `236` up. -/
theorem nA_ok : viewOK levN rimNA {0, 1, 2, 5, 6, 7} {3, 4, 8} [(2, 0, .pos)] [] [(6, true), (7, true)]
    [[(6, 0), (6, 3), (5, 0), (5, 3)], [(0, 6), (0, 5), (3, 6), (3, 5)]] = true := by
  decide

/-- B: `235` up, `236` down. -/
theorem nB_ok : viewOK levN rimNB {0, 1, 2, 5, 6} {3, 4, 7, 8} [(2, 0, .pos)] [] [(6, true), (7, false)]
    [[(2, 6)], [(5, 0), (5, 3), (6, 0)], [(6, 0), (3, 5), (3, 2)], [(0, 6), (0, 5), (3, 5), (3, 2)]] = true := by
  decide

/-- C: `235`, `236` down. -/
theorem nC_ok : viewOK levN rimNC {0, 1, 2, 5} {3, 4, 6, 7, 8} [(2, 0, .pos)] [] [(6, false), (7, false)]
    [[(2, 6)], [(5, 0), (5, 2), (6, 0)]] = true := by
  decide

/-- Negative control: C without the clause on `5` fails. -/
example : viewOK levN rimNC {0, 1, 2, 5} {3, 4, 6, 7, 8} [(2, 0, .pos)] [] [(6, false), (7, false)]
    [[(2, 6)]] = false := by
  decide

/-- Negative control: A with one diagonal clause only fails. -/
example : viewOK levN rimNA {0, 1, 2, 5, 6, 7} {3, 4, 8} [(2, 0, .pos)] [] [(6, true), (7, true)]
    [[(6, 0), (6, 3), (5, 0), (5, 3)]] = false := by
  decide

/-- Negative control: B without the double-peak clause on `0`, `3` fails. -/
example : viewOK levN rimNB {0, 1, 2, 5, 6} {3, 4, 7, 8} [(2, 0, .pos)] [] [(6, true), (7, false)]
    [[(2, 6)], [(5, 0), (5, 3), (6, 0)], [(6, 0), (3, 5), (3, 2)]] = false := by
  decide

/-- The lex depth triple of `x v` in `V2`. -/
noncomputable def zN (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : ℝ × ℝ × ℝ := lexZ F levN ![0, 0, 0] v

/-- The rim clause on `5`: `5 < 0`, `5 < v` or `6 < 0` (lex in `V2`). -/
def K0N5 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : Prop :=
  LexLt3 (zN F 5) (zN F 0) ∨ LexLt3 (zN F 5) (zN F v) ∨ LexLt3 (zN F 6) (zN F 0)

/-- Rim A `6 0 5 3` unimodal: the diagonals `{6, 5}`, `{0, 3}` interleave. -/
def K0NA (F : S0xFac 9 s0x_S24 x) : Prop :=
  (LexLt3 (zN F 6) (zN F 0) ∨ LexLt3 (zN F 6) (zN F 3) ∨ LexLt3 (zN F 5) (zN F 0) ∨ LexLt3 (zN F 5) (zN F 3)) ∧
    (LexLt3 (zN F 0) (zN F 6) ∨ LexLt3 (zN F 0) (zN F 5) ∨ LexLt3 (zN F 3) (zN F 6) ∨ LexLt3 (zN F 3) (zN F 5))

/-- Rim B `6 0 5 3 2` unimodal given `2 < 6`: no two of `6`, `0`, `5`, `3` are local maxima. -/
def K0NB (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0N5 F 3 ∧ (LexLt3 (zN F 6) (zN F 0) ∨ LexLt3 (zN F 3) (zN F 5) ∨ LexLt3 (zN F 3) (zN F 2)) ∧
    (LexLt3 (zN F 0) (zN F 6) ∨ LexLt3 (zN F 0) (zN F 5) ∨ LexLt3 (zN F 3) (zN F 5) ∨ LexLt3 (zN F 3) (zN F 2))

/-- **The V2 facts** (SAMPLED, not derived): `025` up along `x 1 - x 4`; not `235` down with `236` up; the rim of the
cell unimodal (`K0NA`, `K0NB`, `K0N5 F 2`; given `2 < 6`, `k0n_r26`, these are exactly the RobUniLex conditions). -/
def K0V2Hyp (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 2, x 1 - x 4⟫ ∧ ¬ (FacLex F levN ![0, 0, 0] 6 false ∧ FacLex F levN ![0, 0, 0] 7 true) ∧
    (FacLex F levN ![0, 0, 0] 7 true → K0NA F) ∧
    (FacLex F levN ![0, 0, 0] 6 true → FacLex F levN ![0, 0, 0] 7 false → K0NB F) ∧
    (FacLex F levN ![0, 0, 0] 6 false → K0N5 F 2)

/-- Cell A as a view lemma. -/
theorem k0nv_A (F : S0xFac 9 s0x_S24 x) (f2 : 0 < ⟪F.N 2, x 1 - x 4⟫) (l6 : FacLex F levN ![0, 0, 0] 6 true)
    (l7 : FacLex F levN ![0, 0, 0] 7 true) (hA : K0NA F) : Gen.LexAny F :=
  lexAny_of_view F levN ![0, 0, 0] rimNA {0, 1, 2, 5, 6, 7} {3, 4, 8} [(2, 0, .pos)] f2 [] trivial
    [(6, true), (7, true)] ⟨l6, l7⟩ [[(6, 0), (6, 3), (5, 0), (5, 3)], [(0, 6), (0, 5), (3, 6), (3, 5)]] hA nA_ok

/-- Cell B as a view lemma. -/
theorem k0nv_B (F : S0xFac 9 s0x_S24 x) (f2 : 0 < ⟪F.N 2, x 1 - x 4⟫) (l6 : FacLex F levN ![0, 0, 0] 6 true)
    (l7 : FacLex F levN ![0, 0, 0] 7 false) (r26 : LexLt3 (zN F 2) (zN F 6)) (hB : K0NB F) : Gen.LexAny F :=
  lexAny_of_view F levN ![0, 0, 0] rimNB {0, 1, 2, 5, 6} {3, 4, 7, 8} [(2, 0, .pos)] f2 [] trivial
    [(6, true), (7, false)] ⟨l6, l7⟩
    [[(2, 6)], [(5, 0), (5, 3), (6, 0)], [(6, 0), (3, 5), (3, 2)], [(0, 6), (0, 5), (3, 5), (3, 2)]]
    ⟨r26, hB⟩ nB_ok

/-- Cell C as a view lemma. -/
theorem k0nv_C (F : S0xFac 9 s0x_S24 x) (f2 : 0 < ⟪F.N 2, x 1 - x 4⟫) (l6 : FacLex F levN ![0, 0, 0] 6 false)
    (l7 : FacLex F levN ![0, 0, 0] 7 false) (r26 : LexLt3 (zN F 2) (zN F 6)) (r5 : K0N5 F 2) : Gen.LexAny F :=
  lexAny_of_view F levN ![0, 0, 0] rimNC {0, 1, 2, 5} {3, 4, 6, 7, 8} [(2, 0, .pos)] f2 [] trivial
    [(6, false), (7, false)] ⟨l6, l7⟩ [[(2, 6)], [(5, 0), (5, 2), (6, 0)]] ⟨r26, r5⟩ nC_ok

/-! ### Derived facts -/

/-- Lex trichotomy of a triple. -/
theorem k0n_tri (a b c : ℝ) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) ∨ (a = 0 ∧ b = 0 ∧ c = 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inl (Or.inl (by linarith)))
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inl (Or.inr ⟨by rw [ha, neg_zero], Or.inl (by linarith)⟩))
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · exact Or.inr (Or.inl (Or.inr ⟨by rw [ha, neg_zero], Or.inr ⟨by rw [hb, neg_zero], by linarith⟩⟩))
      · exact Or.inr (Or.inr ⟨ha, hb, hc⟩)
      · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩)
    · exact Or.inl (Or.inr ⟨ha, Or.inl hb⟩)
  · exact Or.inl (Or.inl ha)

/-- `235` is lex-up or lex-down in `V2` (level 2 `x 0 - x 5` is strictly down). -/
theorem k0n_l6 (F : S0xFac 9 s0x_S24 x) :
    FacLex F levN ![0, 0, 0] 6 true ∨ FacLex F levN ![0, 0, 0] 6 false := by
  have h2 : ⟪F.N 6, x 0 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  rcases k0n_tri ⟪F.N 6, x 1 - x 4⟫ ⟪F.N 6, x 0 - x 5⟫ ⟪F.N 6, x 1 - x 0⟫ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h.2.1 h2.ne

/-- `236` is lex-up or lex-down in `V2` (the three levels and `x 3 - x 0 ∈ span (e4, e5)`). -/
theorem k0n_l7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    FacLex F levN ![0, 0, 0] 7 true ∨ FacLex F levN ![0, 0, 0] 7 false := by
  rcases k0n_tri ⟪F.N 7, x 1 - x 4⟫ ⟪F.N 7, x 0 - x 5⟫ ⟪F.N 7, x 1 - x 0⟫ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨h1, h2, h3⟩ := h
    have e := congrArg (fun v => ⟪F.N 7, v⟫) hdec
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e h1 h2 h3
    rw [F.zero 7 3 (by decide)] at e
    have h4' : F.f 7 (x 4) - F.f 7 (x 0) = 0 := by linarith
    have h5' : F.f 7 (x 5) - F.f 7 (x 0) = 0 := by linarith
    rw [h4', h5', mul_zero, mul_zero, add_zero] at e
    linarith [F.neg 7 0 (by decide)]

/-- **`2 < 6` in `V2`** for `zK 4 ≤ 0` on the tie: level 1 is `-zK 4`, level 2 `-zK 5 = δ |d|² - zK 4 > 0`. -/
theorem k0n_r26 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hz4 : zK x 4 ≤ 0) : LexLt3 (zN F 2) (zN F 6) := by
  have hz := k0k_z45 F hkJ hS3 h4
  have hδ := e40_mu F hkJ hS3 h4 hbr
  have hD := k0k_D F
  have e1 : ⟪x 6, x 1 - x 4⟫ - ⟪x 2, x 1 - x 4⟫ = -zK x 4 := by
    have c1 := real_inner_comm (x 1) (x 6)
    have c2 := real_inner_comm (x 4) (x 6)
    have c3 := real_inner_comm (x 1) (x 2)
    have c4 := real_inner_comm (x 4) (x 2)
    simp only [zK, inner_sub_left, inner_sub_right] at h01 ⊢
    linarith
  have e2 : ⟪x 6, x 0 - x 5⟫ - ⟪x 2, x 0 - x 5⟫ = -zK x 5 := by
    have c1 := real_inner_comm (x 0) (x 6)
    have c2 := real_inner_comm (x 5) (x 6)
    have c3 := real_inner_comm (x 0) (x 2)
    have c4 := real_inner_comm (x 5) (x 2)
    simp only [zK, inner_sub_left, inner_sub_right]
    linarith
  show LexPos3 (⟪x 6, x 1 - x 4⟫ - ⟪x 2, x 1 - x 4⟫) (⟪x 6, x 0 - x 5⟫ - ⟪x 2, x 0 - x 5⟫) _
  rw [e1, e2]
  rcases hz4.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · refine Or.inr ⟨by rw [h, neg_zero], Or.inl ?_⟩
    rw [hz, h]; nlinarith [mul_pos hδ hD]

/-- **`lexAny_of_k0V2`**: on the K0 tie with `zK 4 ≤ 0` the V2 facts give a lex cell. -/
theorem lexAny_of_k0V2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hz4 : zK x 4 ≤ 0) (hH : K0V2Hyp F) :
    Gen.LexAny F := by
  obtain ⟨f2, hx, hA, hB, hC⟩ := hH
  have r26 := k0n_r26 F hkJ hS3 h4 hbr h01 hz4
  rcases k0n_l6 F with l6 | l6 <;> rcases k0n_l7 F hdec with l7 | l7
  · exact k0nv_A F f2 l6 l7 (hA l7)
  · exact k0nv_B F f2 l6 l7 r26 (hB l6 l7)
  · exact absurd ⟨l6, l7⟩ hx
  · exact k0nv_C F f2 l6 l7 r26 (hC l6)

/-! ### The residue -/

/-- What is left of the K0 tie after K0V2: `zK 5 ≤ 0`, a K0I tie, and `a4 = 1` with `zK 4 > 0` or `zK 4 ≤ 0` with
the V2 facts failing. -/
def K0N0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    zK x 5 ≤ 0 ∧ K0ITie F ∧ ((oblX0 x 4 = 1 ∧ 0 < zK x 4) ∨ (zK x 4 ≤ 0 ∧ ¬ K0V2Hyp F))

/-- **Off the lex cells `K0M0Res` gives `K0N0Res`** (`lexAny_of_k0V2`). -/
theorem k0N0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hM : K0M0Res F) (hL : ¬ Gen.LexAny F) :
    K0N0Res F := by
  intro hkJ hS3 h01
  obtain ⟨hz5, hT, hor⟩ := hM hkJ hS3 h01
  have key : zK x 4 ≤ 0 → zK x 4 ≤ 0 ∧ ¬ K0V2Hyp F := fun hz4 =>
    ⟨hz4, fun hH => hL (lexAny_of_k0V2 F hkJ hS3 h4 hbr h01 hdec hz4 hH)⟩
  refine ⟨hz5, hT, ?_⟩
  rcases le_or_gt (zK x 4) 0 with hz4 | hz4
  · exact Or.inr (key hz4)
  · rcases hor with hA | hz
    · exact Or.inl ⟨hA, hz4⟩
    · exact absurd hz (not_le.mpr hz4)

/-- `Q45ResWR41` with the K0V2 leftover. -/
def Q45ResWR42 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR41 F ∧ K0N0Res F

/-- **`Q45ResWR41 ⊆ Q45ResWR42`** off the lex cells. -/
theorem q45ResWR42_of_R41 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR41 F) :
    Q45ResWR42 F := by
  obtain ⟨s, t, -, -, -, hd, -⟩ := h.1.1.1.1.1.1.1.1.1.1.1.2
  exact ⟨h, k0N0Res_of F h4 hbr hd h.2 hL⟩

/-- [OPEN] **The special piece after K0V2, Rupert form**: `OpenSpecialR41` with `Q45ResWR42` in place of
`Q45ResWR41` (equivalent to it: `openSpecialR42_iff_R41`). -/
def OpenSpecialR42 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR42 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR42 ↔ OpenSpecialR41` (`q45ResWR42_of_R41` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR42_iff_R41 : OpenSpecialR42 ↔ OpenSpecialR41 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR42_of_R41 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR42 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R42 (h : OpenSpecialR42) : OpenSpecialQU :=
  openSpecialQU_of_R41 (openSpecialR42_iff_R41.1 h)

/-- [PROVED] Generic + special (after K0V2) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R42 (h1 : OpenOB1) (h2 : OpenSpecialR42) : Open24Rupert :=
  open24Rupert_of_split_R41 h1 (openSpecialR42_iff_R41.1 h2)

end IK0N

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR42` (K0V2). -/
theorem open24Rupert_of_cellCoverEmpty28_R42 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR42) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R41 hN (OSpec.openSpecialR42_iff_R41.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR42`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R42 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR42) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R41 hN (OSpec.openSpecialR42_iff_R41.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR42`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R42 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR42) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R41 hN (OSpec.openSpecialR42_iff_R41.1 hS)

end Minimality.T24.Cell
