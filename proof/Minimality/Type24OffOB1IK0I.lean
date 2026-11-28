module

public import Minimality.Type24OffOB1IK0H

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the edge-40 residue classes on `kJ = 0 ∩ S3` (job K0EDGE4)

nopert229 notes/RESMAP-OFFOB1.md section K0EDGE4.

Heights `ψ v = ⟪x v, x 4 - x 0⟫` (`ps40`).  On `kJ = 0 ∩ S3` with `a4 > 1`, a point with no `E40Good` (IK0H) is
in one of two strict classes, or on a level-1 tie (`k0I_split`):
* `K0R1b`: `235` up along `x 4 - x 0`, `0 < 5`, the trapezoid `4 6 2 5` with top `6` and bottom `2`
  (`2 < 5 < 4 < 6`), `3` above `4` (and `5`).
* `K0R2`: `235` down, `3` above `2` and `4`, `6` above `2` and `4` (so `5 < 4 < 3`).
* `K0ITie`: `a4 = 1`, `235` edge-on along `x 4 - x 0`, or one of seven level-1 ties.
The proof is the valley analysis of the four rims of IK0H with two identities: the parallelism
`ψ5 - ψ4 = μ (ψ2 - ψ6)`, `μ > 0` (`e40_par`, `e40_mu`) and the decomposition of `x 3 - x 0`, written as
`ψ3 - ψ4 = (s + t - 1)(ψ4 - ψ0) + t (ψ5 - ψ4)` and `ψ3 - ψ5 = (s + t - 1)(ψ5 - ψ0) + s (ψ4 - ψ5)`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0I

/-! ### The classes -/

/-- Class `R1b`: `235` up, `0 < 5`, trapezoid `2 < 5 < 4 < 6`, `4 < 3`. -/
def K0R1b (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 6, x 4 - x 0⟫ ∧ ps40 x 0 < ps40 x 5 ∧ ps40 x 2 < ps40 x 5 ∧ ps40 x 5 < ps40 x 4 ∧
    ps40 x 4 < ps40 x 6 ∧ ps40 x 4 < ps40 x 3

/-- Class `R2`: `235` down, `2, 4 < 3` and `2, 4 < 6`. -/
def K0R2 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 6, x 4 - x 0⟫ < 0 ∧ ps40 x 4 < ps40 x 3 ∧ ps40 x 2 < ps40 x 3 ∧ ps40 x 2 < ps40 x 6 ∧
    ps40 x 4 < ps40 x 6

/-- The ties left by the split: `a4 = 1`, `235` edge-on along `x 4 - x 0`, or a level-1 tie. -/
def K0ITie (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX0 x 4 = 1 ∨ ⟪F.N 6, x 4 - x 0⟫ = 0 ∨ ps40 x 3 = ps40 x 4 ∨ ps40 x 3 = ps40 x 5 ∨ ps40 x 3 = ps40 x 2 ∨
    ps40 x 5 = ps40 x 0 ∨ ps40 x 2 = ps40 x 6 ∨ ps40 x 2 = ps40 x 5 ∨ ps40 x 4 = ps40 x 6

/-! ### The two identities -/

/-- Sign transfer along `a - b = μ (c - d)`, `μ > 0`, weak and strict. -/
theorem k0i_sgn {a b c d μ : ℝ} (hμ : 0 < μ) (hp : a - b = μ * (c - d)) :
    (d ≤ c → b ≤ a) ∧ (c < d → a < b) ∧ (d < c → b < a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg hμ.le (by linarith : (0 : ℝ) ≤ c - d)]
  · nlinarith [mul_pos hμ (by linarith : (0 : ℝ) < d - c)]
  · nlinarith [mul_pos hμ (by linarith : (0 : ℝ) < c - d)]

/-- The decomposition `ψ3 - ψ0 = s (ψ4 - ψ0) + t (ψ5 - ψ0)` (`s, t > 0`, `s + t > 1`, `ψ0 < ψ4`) puts `3` above
`4` when `4 ≤ 5`, and above `5` when `0 ≤ 5 < 4`. -/
theorem k0i_three {p0 p3 p4 p5 s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h04 : p0 < p4)
    (h3 : p3 - p0 = s * (p4 - p0) + t * (p5 - p0)) :
    (p4 ≤ p5 → p4 < p3) ∧ (p0 ≤ p5 → p5 < p4 → p5 < p3) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < s + t - 1) (by linarith : (0 : ℝ) < p4 - p0),
      mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ p5 - p4)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (by linarith : (0 : ℝ) ≤ p5 - p0),
      mul_pos hs (by linarith : (0 : ℝ) < p4 - p5)]

/-- The decomposition of `x 3 - x 0` along `x 4 - x 0`. -/
theorem k0i_dec {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ps40 x 3 - ps40 x 0 = s * (ps40 x 4 - ps40 x 0) + t * (ps40 x 5 - ps40 x 0) := by
  have hd := congrArg (fun v => ⟪v, x 4 - x 0⟫) hdec
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hd
  simpa only [ps40] using hd

/-! ### The split -/

/-- **`K0I`: no edge-40 view means class `R1b`, class `R2` or a tie** (on `kJ = 0 ∩ S3`, `a4 ≥ 1`, the frame
bracket, the decomposition with `s, t > 0`, `s + t > 1`).  No metric letter, no tie `G01 = G02`, no sign of `g`. -/
theorem k0I_split (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hN : ¬ E40Good F) :
    K0R1b F ∨ K0R2 F ∨ K0ITie F := by
  have hp := e40_par F hkJ hS3 h4 (x 4 - x 0)
  obtain ⟨c1, c2, c3⟩ := k0i_sgn (e40_mu F hkJ hS3 h4 hbr) hp
  have h04 := e40_04 F
  obtain ⟨k1, k2⟩ := k0i_three hs ht hst h04 (k0i_dec hdec)
  by_cases hT : K0ITie F
  · exact Or.inr (Or.inr hT)
  simp only [K0ITie, not_or] at hT
  obtain ⟨nA, nf, n34, n35, n32, n50, n26, n25, n46⟩ := hT
  have hA : 1 < oblX0 x 4 := lt_of_le_of_ne h4 (Ne.symm nA)
  simp only [ps40] at *
  rcases lt_or_gt_of_ne nf with hf | hf
  · -- `235` down: rim `2 3 4 6`
    right; left
    have hDD : ¬ E40DD x := fun h => hN (Or.inr (Or.inr ⟨hf, hA, h⟩))
    simp only [E40DD, ps40, not_or, not_and, not_lt] at hDD
    obtain ⟨dA, dB, dC⟩ := hDD
    have q34 : ⟪x 4, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
      rcases lt_or_gt_of_ne n34 with h | h
      · obtain ⟨-, h62, -⟩ := dB h
        exact absurd (k1 (c1 h62)) (by linarith)
      · exact h
    have q23 : ⟪x 2, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
      rcases lt_or_gt_of_ne n32 with h | h
      · obtain ⟨-, h34, -⟩ := dC h
        exact absurd h34 (by linarith)
      · exact h
    obtain ⟨h26, h46⟩ := dA q23 q34
    exact ⟨hf, q34, q23, lt_of_le_of_ne h26 n26, lt_of_le_of_ne h46 n46⟩
  · -- `235` up: rims `0 4 6 2 5`, `2 5 3 4 6`, `0 5 2 6`
    left
    have hU : ¬ E40U x := fun h => hN (Or.inl ⟨hf.le, Or.inl h⟩)
    have hD : ¬ E40D x := fun h => hN (Or.inl ⟨hf.le, Or.inr ⟨hA, h⟩⟩)
    have hV : ¬ E40V x := fun h => hN (Or.inr (Or.inl ⟨hf, h⟩))
    simp only [E40U, E40D, E40V, ps40, not_or, not_and, not_lt] at hU hD hV
    obtain ⟨u1, u2, u3⟩ := hU
    obtain ⟨d1, d2, d3⟩ := hD
    have q05 : ⟪x 0, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := lt_of_le_of_ne u1 (Ne.symm n50)
    rcases lt_or_gt_of_ne n26 with h26 | h62
    · have h54 := c2 h26
      have q25 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := lt_of_le_of_ne (u3 h26) n25
      have h53 := k2 u1 h54
      have q43 : ⟪x 4, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := lt_of_le_of_ne (d2 h53) (Ne.symm n34)
      have q46 : ⟪x 4, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ :=
        lt_of_le_of_ne ((d3 q43 h53).2 h26) n46
      exact ⟨hf, q05, q25, h54, q46, q43⟩
    · exact absurd (hV q05).1 (not_le.mpr h62)


/-! ### `E2EView` with `0` at the bottom (`g ≤ 0`) -/

section E2EN
open Minimality.LexCell Minimality.T24.ViewGen

/-- Rim `0 1 6 3 5` (`346` down) with `0 < 1 < 6` (lex) along `E2EView`: robustly unimodal when `3` is not a
valley. -/
theorem e2eNB_ok : viewOK levE2E rimEB UEB DnEB [(4, 0, .neg)] [] [(3, false), (8, false)]
    [[(0, 1)], [(1, 6)], [(6, 3), (5, 3)]] = true := by
  decide

/-- Rim `0 1 6 4 3 5` (`346` up) with `0 < 1 < 6`: robustly unimodal when neither `4` nor `3` is a valley. -/
theorem e2eNA_ok : viewOK levE2E rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] [] [(3, false)]
    [[(0, 1)], [(1, 6)], [(6, 4), (3, 4)], [(4, 3), (5, 3)]] = true := by
  decide

/-- Negative control: rim `0 1 6 3 5` with `0 < 1 < 6` but no letter on `3` fails. -/
example : viewOK levE2E rimEB UEB DnEB [(4, 0, .neg)] [] [(3, false), (8, false)] [[(0, 1)], [(1, 6)]] = false := by
  decide

/-- Negative control: rim `0 1 6 4 3 5` without "`4` not a valley" fails. -/
example : viewOK levE2E rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] [] [(3, false)]
    [[(0, 1)], [(1, 6)], [(4, 3), (5, 3)]] = false := by
  decide

/-- The rim letters of `E2EView` with `0` at the bottom: the rim of the sign of `346` along `x 2 - x 1` has no
second valley (`3`, or `3` and `4`). -/
def E2ENRim (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 8, x 2 - x 1⟫ ≤ 0 ∧ (⟪x 6, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫ ∨ ⟪x 5, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫)) ∨
    (0 < ⟪F.N 8, x 2 - x 1⟫ ∧ (⟪x 6, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫ ∨ ⟪x 3, x 2 - x 1⟫ < ⟪x 4, x 2 - x 1⟫) ∧
      (⟪x 4, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫ ∨ ⟪x 5, x 2 - x 1⟫ < ⟪x 3, x 2 - x 1⟫))

/-- **`E2EView` with `0` at the bottom** (`S3`, `a4 ≥ 1`): `0` lex-below `1`, `1 < 6` along `x 2 - x 1` and
`E2ENRim` give a lex cell. -/
theorem lexAny_of_e2eN (F : S0xFac 9 s0x_S24 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (h01 : LexLt3 (lexZ F levE2E (fun _ => 0) 0) (lexZ F levE2E (fun _ => 0) 1))
    (h16 : ⟪x 1, x 2 - x 1⟫ < ⟪x 6, x 2 - x 1⟫) (hR : E2ENRim F) : Gen.LexAny F := by
  have f3 := e2e_f3 F hS3 h4
  have f4 := e12_f4 F h4
  rcases hR with ⟨h8, h3⟩ | ⟨h8, h4v, h3⟩
  · exact lexAny_of_view F levE2E (fun _ => 0) rimEB UEB DnEB [(4, 0, .neg)] f4 [] trivial
      [(3, false), (8, false)] ⟨f3, e2e_f8dn F h8⟩ [[(0, 1)], [(1, 6)], [(6, 3), (5, 3)]]
      ⟨h01, lexLt3_of_lt h16, h3.imp lexLt3_of_lt lexLt3_of_lt⟩ e2eNB_ok
  · exact lexAny_of_view F levE2E (fun _ => 0) rimE12A UE12A DnE12A [(4, 0, .neg), (8, 0, .pos)] ⟨f4, h8⟩
      [] trivial [(3, false)] f3 [[(0, 1)], [(1, 6)], [(6, 4), (3, 4)], [(4, 3), (5, 3)]]
      ⟨h01, lexLt3_of_lt h16, h4v.imp lexLt3_of_lt lexLt3_of_lt, h3.imp lexLt3_of_lt lexLt3_of_lt⟩
      e2eNA_ok

/-- On the K0 tie with `g ≤ 0` (`CbarIn`, off `OB1`) the two low letters hold: `0` lex-below `1` in `E2EView`
(level 1 `g < 0`; at `g = 0` level 2 is the tie and level 3 is `k0g_l7_neg`), and `1 < 6` (`e12_one_low`). -/
theorem e2eN_low (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x)
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hg : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) :
    LexLt3 (lexZ F levE2E (fun _ => 0) 0) (lexZ F levE2E (fun _ => 0) 1) ∧
      ⟪x 1, x 2 - x 1⟫ < ⟪x 6, x 2 - x 1⟫ := by
  have a0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
  have a6 : ⟪x 0, x 2 - x 6⟫ - ⟪x 1, x 2 - x 6⟫ = ⟪x 0 - x 1, x 2 - x 6⟫ := (inner_sub_left _ _ _).symm
  have a3 : ⟪x 0, x 2 - x 3⟫ - ⟪x 1, x 2 - x 3⟫ = ⟪x 0 - x 1, x 2 - x 3⟫ := (inner_sub_left _ _ _).symm
  refine ⟨?_, ?_⟩
  · show LexPos3 (⟪x 1, x 2 - x 1⟫ - ⟪x 0, x 2 - x 1⟫) (⟪x 1, x 2 - x 6⟫ - ⟪x 0, x 2 - x 6⟫)
      (⟪x 1, x 2 - x 3⟫ - ⟪x 0, x 2 - x 3⟫)
    rcases hg.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · have l7 := k0g_l7_neg F hC h01 h.ge
      exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rcases e12_one_low hO h01 with h | h
    · linarith
    · exact h

end E2EN

/-! ### The residue and the chain -/

/-- What a point of the K0 tie off the lex cells satisfies after K0EDGE4: class `R1b`, class `R2` or a tie
(`k0I_split`), and `3` (rim `0 1 6 3 5`) or `3` / `4` (rim `0 1 6 4 3 5`) is a second valley along `x 2 - x 1`. -/
def K0I0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    (K0R1b F ∨ K0R2 F ∨ K0ITie F) ∧ ¬ E2ENRim F

/-- **Off the lex cells the K0 tie is in `R1b`, `R2` or a tie, with a second valley along `x 2 - x 1`**
(`k0I_split` with `K0H0Res`; `lexAny_of_e2eN` with `e2eN_low`, `g ≤ 0` from `K0G0Res`). -/
theorem k0I0Res_of (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hG0 : K0G0Res F) (hH : K0H0Res F)
    (hL : ¬ Gen.LexAny F) : K0I0Res F := by
  intro hkJ hS3 h01
  have hg : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := by
    rcases hG0 hkJ hS3 h01 with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨k0I_split F hkJ hS3 h4 hs ht hst hdec hbr (hH hkJ hS3), fun hR => ?_⟩
  obtain ⟨l1, l2⟩ := e2eN_low F hO hC h01 hg
  exact hL (lexAny_of_e2eN F hS3 h4 l1 l2 hR)

/-- `Q45ResWR35` with the K0EDGE4 leftover. -/
def Q45ResWR36 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR35 F ∧ K0I0Res F

/-- **`Q45ResWR35 ⊆ Q45ResWR36`** off the lex cells, off `OB1`, under `CbarIn`, the corner and the frame bracket
(the decomposition comes from `Q45ResWR19`). -/
theorem q45ResWR36_of_R35 {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR35 F) :
    Q45ResWR36 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.1.1.1.1.1.2
  exact ⟨h, k0I0Res_of F hO hC h4 hs ht hst hd hbr h.1.2 h.2 hL⟩

/-- [OPEN] **The special piece after K0EDGE4, Rupert form**: `OpenSpecialR35` with `Q45ResWR36` in place of
`Q45ResWR35` (equivalent to it: `openSpecialR36_iff_R35`). -/
def OpenSpecialR36 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR36 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR36 ↔ OpenSpecialR35` (`q45ResWR36_of_R35` with `CbarIn` and `¬ LexAny` from
`HoleFull`). -/
theorem openSpecialR36_iff_R35 : OpenSpecialR36 ↔ OpenSpecialR35 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR36_of_R35 hO hF.1.1 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR36 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R36 (h : OpenSpecialR36) : OpenSpecialQU :=
  openSpecialQU_of_R35 (openSpecialR36_iff_R35.1 h)

/-- [PROVED] Generic + special (after K0EDGE4) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R36 (h1 : OpenOB1) (h2 : OpenSpecialR36) : Open24Rupert :=
  open24Rupert_of_split_R35 h1 (openSpecialR36_iff_R35.1 h2)

end IK0I

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR36` (K0EDGE4). -/
theorem open24Rupert_of_cellCoverEmpty28_R36 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR36) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R35 hN (OSpec.openSpecialR36_iff_R35.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR36`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R36 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR36) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R35 hN (OSpec.openSpecialR36_iff_R35.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR36`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R36 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR36) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R35 hN (OSpec.openSpecialR36_iff_R35.1 hS)

end Minimality.T24.Cell
