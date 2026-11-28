module

public import Minimality.Type24OffOB1IK0F

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the edge-10 view closes the `g > 0` half of the K0 tie (job K0EDGE2)

nopert229 notes/RESMAP-OFFOB1.md section K0EDGE2.

**`E10View`** = `(x 1 - x 0, x 3 - x 0, x 2 - x 3)`: level 1 along the polytope edge `1 0`.  On `kJ = 0 ∩ S3` with the
`0 / 1` tie `⟪x 0 - x 1, x 2 - x 6⟫ = 0` the heights are `y v = ⟪x v - x 1, x 0 - x 1⟫ = a G00 + (b + c) g`
(`e10_y`), so `y2 = y6 = g` and `y4 = y5`.  With `g > 0`: `1` is the top, `3` the bottom; `236` is up (`CbarIn`),
`235` / `346` are down or lex-up, and when one of them is not down its facet sign forces `b5 + c5 > 1` /
`b4 + c4 > 1` (`e10_s5` / `e10_s4`), which is exactly the rim letter `5 < 2` / `4 < 6`.  No `m ≤ p` is used, so this
subsumes `lexAny_of_k0e2B` (IK0F) and the rim-A letters of `K0E2Res` are no longer needed.  What is left on the tie
is `K0G0Res`: `g < 0`, or `g = 0` with `m > 0` and `6 ≤ 0 ≤ 2` along `d` (`k0g_l7_neg`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0G
open Minimality.LexCell Minimality.T24.ViewGen

/-- The `E10View` levels `(x 1 - x 0, x 3 - x 0, x 2 - x 3)`. -/
def levE10 : Fin 3 → Lev := ![.pair 1 0, .pair 3 0, .pair 2 3]

def rimG1 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def UG1 : Finset (Fin 9) := {5, 6, 7, 8}
def DnG1 : Finset (Fin 9) := {0, 1, 2, 3, 4}
def rimG2 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def UG2 : Finset (Fin 9) := {5, 6, 7}
def DnG2 : Finset (Fin 9) := {0, 1, 2, 3, 4, 8}
def rimG3 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
def UG3 : Finset (Fin 9) := {5, 7, 8}
def DnG3 : Finset (Fin 9) := {0, 1, 2, 3, 4, 6}
def rimG4 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
def UG4 : Finset (Fin 9) := {5, 7}
def DnG4 : Finset (Fin 9) := {0, 1, 2, 3, 4, 6, 8}

theorem e10G1_ok : viewOK levE10 rimG1 UG1 DnG1 [(7, 0, .pos)]
    [[(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(3, 4, 0, .neg)], [(4, 6, 0, .neg)],
      [(6, 1, 0, .neg)]] [(6, true), (8, true)] [] = true := by
  decide

theorem e10G2_ok : viewOK levE10 rimG2 UG2 DnG2 [(7, 0, .pos), (8, 0, .neg)]
    [[(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(6, 1, 0, .neg)]]
    [(6, true)] [] = true := by
  decide

theorem e10G3_ok : viewOK levE10 rimG3 UG3 DnG3 [(7, 0, .pos), (6, 0, .neg)]
    [[(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(3, 4, 0, .neg)], [(4, 6, 0, .neg)], [(6, 1, 0, .neg)]]
    [(8, true)] [] = true := by
  decide

theorem e10G4_ok : viewOK levE10 rimG4 UG4 DnG4 [(7, 0, .pos), (6, 0, .neg), (8, 0, .neg)]
    [[(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(6, 1, 0, .neg)]] [] [] = true := by
  decide

/-- Negative control: rim `1 2 5 3 4 6` without "`5` below `2`" fails. -/
example : viewOK levE10 rimG1 UG1 DnG1 [(7, 0, .pos)]
    [[(2, 1, 0, .neg)], [(3, 5, 0, .neg)], [(3, 4, 0, .neg)], [(4, 6, 0, .neg)], [(6, 1, 0, .neg)]]
    [(6, true), (8, true)] [] = false := by
  decide

/-- Negative control: rim `1 2 3 6` without "`3` below `2`" fails. -/
example : viewOK levE10 rimG4 UG4 DnG4 [(7, 0, .pos), (6, 0, .neg), (8, 0, .neg)]
    [[(2, 1, 0, .neg)], [(6, 1, 0, .neg)]] [] [] = false := by
  decide

/-- Height differences along `x 1 - x 0` (the frame at `1`). -/
theorem e10_sub (a b : Fin 7) : ⟪x a, x 1 - x 0⟫ - ⟪x b, x 1 - x 0⟫ =
    ⟪x b - x 1, x 0 - x 1⟫ - ⟪x a - x 1, x 0 - x 1⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring

/-- `⟪x v - x 1, x 0 - x 1⟫ = a G00 + (b + c) g` on the tie `⟪x 0 - x 1, x 2 - x 6⟫ = 0`. -/
theorem e10_y (F : S0xFac 9 s0x_S24 x) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (v : Fin 7) :
    ⟪x v - x 1, x 0 - x 1⟫ = oblX0 x v * ⟪x 0 - x 1, x 0 - x 1⟫ +
      (oblX2 x v + oblX6 x v) * ⟪x 0 - x 1, x 2 - x 1⟫ := by
  have r := rep_inner F v (x 0 - x 1)
  have c2 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  have c6 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [real_inner_comm]
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_right] at h01
    linarith
  rw [r, c2, c6]; ring

theorem e10_y2 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _

theorem e10_y6 (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := by
  rw [real_inner_comm]
  have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_right] at h01
  linarith

theorem e10_y1 : ⟪x 1 - x 1, x 0 - x 1⟫ = 0 := by rw [sub_self, inner_zero_left]

/-- `236` is up along `x 1 - x 0` (`CbarIn`: `b3 + c3 > 1`). -/
theorem e10_f7 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 0 < ⟪F.N 7, x 1 - x 0⟫ := by
  have T := M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hbc := cbar_b3c3 F hC
  have e := M4.fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
  have h1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have hm : oblX0 x 3 * (F.f 7 (x 0) - F.f 7 (x 1)) < 0 := by
    nlinarith [mul_neg_of_neg_of_pos h1 (by linarith : (0 : ℝ) < oblX2 x 3 + oblX6 x 3 - 1)]
  have := neg_of_mul_neg_right hm ha3.le
  rw [F.inner_sub]; linarith

/-- `346` not down along `x 1 - x 0` forces `b4 + c4 > 1`. -/
theorem e10_s4 (F : S0xFac 9 s0x_S24 x) (h8 : 0 ≤ ⟪F.N 8, x 1 - x 0⟫) : 1 < oblX2 x 4 + oblX6 x 4 := by
  have T := M4.type24OfFac F
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have e := M4.fac_eval F 8 4
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
  have h1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have h2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  rw [F.inner_sub] at h8
  nlinarith [mul_nonneg ha4.le h8, mul_pos hb4 (by linarith : (0 : ℝ) < -F.f 8 (x 2))]

/-- `235` not down along `x 1 - x 0` forces `b5 + c5 > 1`. -/
theorem e10_s5 (F : S0xFac 9 s0x_S24 x) (h6 : 0 ≤ ⟪F.N 6, x 1 - x 0⟫) : 1 < oblX2 x 5 + oblX6 x 5 := by
  have T := M4.type24OfFac F
  have ha5 : 0 < oblX0 x 5 := T.X0_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have e := M4.fac_eval F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e
  have h1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have h6' : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  rw [F.inner_sub] at h6
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg ha5.le h6, mul_pos hc5 (by linarith : (0 : ℝ) < -F.f 6 (x 6)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (oblX2 x 5 + oblX6 x 5)) (by linarith : (0 : ℝ) ≤ -F.f 6 (x 1))]

/-- `235` not down along `x 1 - x 0` is lex-up in `E10View` (level 2: `3` on, `0` off). -/
theorem e10_f6up (F : S0xFac 9 s0x_S24 x) (h6 : 0 ≤ ⟪F.N 6, x 1 - x 0⟫) :
    FacLex F levE10 (fun _ => 0) 6 true := by
  have z3 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  have n0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  show LexPos3 ⟪F.N 6, x 1 - x 0⟫ ⟪F.N 6, x 3 - x 0⟫ ⟪F.N 6, x 2 - x 3⟫
  rw [F.inner_sub 6 3 0, z3]
  rcases h6.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl (by linarith)⟩

/-- `346` not down along `x 1 - x 0` is lex-up in `E10View`. -/
theorem e10_f8up (F : S0xFac 9 s0x_S24 x) (h8 : 0 ≤ ⟪F.N 8, x 1 - x 0⟫) :
    FacLex F levE10 (fun _ => 0) 8 true := by
  have z3 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have n0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  show LexPos3 ⟪F.N 8, x 1 - x 0⟫ ⟪F.N 8, x 3 - x 0⟫ ⟪F.N 8, x 2 - x 3⟫
  rw [F.inner_sub 8 3 0, z3]
  rcases h8.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl (by linarith)⟩

/-- **`E10View`: the edge-10 view closes the `g > 0` half of the K0 tie** (`kJ = 0`, `S3`, `a4 ≥ 1`, the tie
`⟪x 0 - x 1, x 2 - x 6⟫ = 0`, `g = ⟪x 0 - x 1, x 2 - x 1⟫ > 0`, `CbarIn`, a decomposition with `s + t > 1`).
Heights `y v = ⟪x v - x 1, x 0 - x 1⟫ = a G00 + (b + c) g`: `1` is the top, `3` the bottom; the rim letters are
`g > 0`, `y3 > g` (`b3 + c3 > 1`), `y4 = y5 < y3` (`s + t > 1`) and `y5 > g` / `y4 > g` when `235` / `346` is not
down (`e10_s5` / `e10_s4`). -/
theorem lexAny_of_e10 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    {s t : ℝ} (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hg : 0 < ⟪x 0 - x 1, x 2 - x 1⟫) : Gen.LexAny F := by
  have T := M4.type24OfFac F
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hk := kJ_obl F hkJ
  have hA0 : 0 < oblX0 x 4 := by linarith
  have hσ : oblX2 x 5 + oblX6 x 5 = oblX2 x 4 + oblX6 x 4 := by
    rw [← hA] at hk
    have := mul_left_cancel₀ hA0.ne' hk
    linarith
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hbc := cbar_b3c3 F hC
  have hG : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  set G00 := ⟪x 0 - x 1, x 0 - x 1⟫ with hG00
  set g := ⟪x 0 - x 1, x 2 - x 1⟫ with hgdef
  have y3 := e10_y F h01 3
  have y4 := e10_y F h01 4
  have y5 := e10_y F h01 5
  have y2 : ⟪x 2 - x 1, x 0 - x 1⟫ = g := e10_y2
  have y6 : ⟪x 6 - x 1, x 0 - x 1⟫ = g := e10_y6 h01
  have y1 : ⟪x 1 - x 1, x 0 - x 1⟫ = 0 := e10_y1
  -- y3 - y0 = (s + t) (y5 - y0), with y0 = G00
  have y0 : ⟪x 0 - x 1, x 0 - x 1⟫ = G00 := rfl
  have e3 : ⟪x 3 - x 1, x 0 - x 1⟫ - G00 = s * (⟪x 4 - x 1, x 0 - x 1⟫ - G00) +
      t * (⟪x 5 - x 1, x 0 - x 1⟫ - G00) := by
    have := congrArg (fun v => ⟪v, x 0 - x 1⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    simp only [inner_sub_left, hG00, inner_sub_right] at *
    linarith
  have e45 : ⟪x 4 - x 1, x 0 - x 1⟫ = ⟪x 5 - x 1, x 0 - x 1⟫ := by rw [y4, y5, hσ, hA]
  have h50 : G00 < ⟪x 5 - x 1, x 0 - x 1⟫ := by
    rw [y5, ← hA, hσ]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4 - 1) hG.le, mul_pos (by linarith :
      (0 : ℝ) < oblX2 x 4 + oblX6 x 4) hg]
  rw [e45] at e3
  have r21 : ⟪x 2, x 1 - x 0⟫ < ⟪x 1, x 1 - x 0⟫ := by
    have d : ⟪x 2, x 1 - x 0⟫ - ⟪x 1, x 1 - x 0⟫ = -g := by linear_combination (e10_sub 2 1) + y1 - y2
    linarith
  have r61 : ⟪x 6, x 1 - x 0⟫ < ⟪x 1, x 1 - x 0⟫ := by
    have d : ⟪x 6, x 1 - x 0⟫ - ⟪x 1, x 1 - x 0⟫ = -g := by linear_combination (e10_sub 6 1) + y1 - y6
    linarith
  have p5 := mul_pos (by linarith : (0 : ℝ) < s + t - 1) (by linarith : (0 : ℝ) < ⟪x 5 - x 1, x 0 - x 1⟫ - G00)
  have r35 : ⟪x 3, x 1 - x 0⟫ < ⟪x 5, x 1 - x 0⟫ := by
    have d : ⟪x 3, x 1 - x 0⟫ - ⟪x 5, x 1 - x 0⟫ = -((s + t - 1) * (⟪x 5 - x 1, x 0 - x 1⟫ - G00)) := by
      linear_combination (e10_sub 3 5) - e3
    linarith
  have r34 : ⟪x 3, x 1 - x 0⟫ < ⟪x 4, x 1 - x 0⟫ := by
    have d : ⟪x 3, x 1 - x 0⟫ - ⟪x 4, x 1 - x 0⟫ = -((s + t - 1) * (⟪x 5 - x 1, x 0 - x 1⟫ - G00)) := by
      linear_combination (e10_sub 3 4) - e3 + e45
    linarith
  have p3 := mul_pos ha3 hG
  have p3' := mul_pos (by linarith : (0 : ℝ) < oblX2 x 3 + oblX6 x 3 - 1) hg
  have r32 : ⟪x 3, x 1 - x 0⟫ < ⟪x 2, x 1 - x 0⟫ := by
    have d : ⟪x 3, x 1 - x 0⟫ - ⟪x 2, x 1 - x 0⟫ =
        -(oblX0 x 3 * G00 + (oblX2 x 3 + oblX6 x 3 - 1) * g) := by
      linear_combination (e10_sub 3 2) + y2 - y3
    linarith
  have f7 := e10_f7 F hC
  rcases lt_or_ge ⟪F.N 6, x 1 - x 0⟫ 0 with h6 | h6 <;> rcases lt_or_ge ⟪F.N 8, x 1 - x 0⟫ 0 with h8 | h8
  · exact lexAny_of_view F levE10 (fun _ => 0) rimG4 UG4 DnG4 [(7, 0, .pos), (6, 0, .neg), (8, 0, .neg)]
      ⟨f7, h6, h8⟩ [[(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(6, 1, 0, .neg)]]
      ⟨r21, r32, r61⟩ [] trivial [] trivial e10G4_ok
  · have r46 : ⟪x 4, x 1 - x 0⟫ < ⟪x 6, x 1 - x 0⟫ := by
      have d : ⟪x 4, x 1 - x 0⟫ - ⟪x 6, x 1 - x 0⟫ =
          -(oblX0 x 4 * G00 + (oblX2 x 4 + oblX6 x 4 - 1) * g) := by
        linear_combination (e10_sub 4 6) + y6 - y4
      have q1 := mul_pos hA0 hG
      have q2 := mul_pos (by linarith [e10_s4 F h8] : (0 : ℝ) < oblX2 x 4 + oblX6 x 4 - 1) hg
      linarith
    exact lexAny_of_view F levE10 (fun _ => 0) rimG3 UG3 DnG3 [(7, 0, .pos), (6, 0, .neg)] ⟨f7, h6⟩
      [[(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(3, 4, 0, .neg)], [(4, 6, 0, .neg)], [(6, 1, 0, .neg)]]
      ⟨r21, r32, r34, r46, r61⟩ [(8, true)] (e10_f8up F h8) [] trivial e10G3_ok
  · have r52 : ⟪x 5, x 1 - x 0⟫ < ⟪x 2, x 1 - x 0⟫ := by
      have d : ⟪x 5, x 1 - x 0⟫ - ⟪x 2, x 1 - x 0⟫ =
          -(oblX0 x 5 * G00 + (oblX2 x 5 + oblX6 x 5 - 1) * g) := by
        linear_combination (e10_sub 5 2) + y2 - y5
      have q1 := mul_pos (by linarith : (0 : ℝ) < oblX0 x 5) hG
      have q2 := mul_pos (by linarith [e10_s5 F h6] : (0 : ℝ) < oblX2 x 5 + oblX6 x 5 - 1) hg
      linarith
    exact lexAny_of_view F levE10 (fun _ => 0) rimG2 UG2 DnG2 [(7, 0, .pos), (8, 0, .neg)] ⟨f7, h8⟩
      [[(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(6, 1, 0, .neg)]]
      ⟨r21, r52, r35, r61⟩ [(6, true)] (e10_f6up F h6) [] trivial e10G2_ok
  · have r52 : ⟪x 5, x 1 - x 0⟫ < ⟪x 2, x 1 - x 0⟫ := by
      have d : ⟪x 5, x 1 - x 0⟫ - ⟪x 2, x 1 - x 0⟫ =
          -(oblX0 x 5 * G00 + (oblX2 x 5 + oblX6 x 5 - 1) * g) := by
        linear_combination (e10_sub 5 2) + y2 - y5
      have q1 := mul_pos (by linarith : (0 : ℝ) < oblX0 x 5) hG
      have q2 := mul_pos (by linarith [e10_s5 F h6] : (0 : ℝ) < oblX2 x 5 + oblX6 x 5 - 1) hg
      linarith
    have r46 : ⟪x 4, x 1 - x 0⟫ < ⟪x 6, x 1 - x 0⟫ := by
      have d : ⟪x 4, x 1 - x 0⟫ - ⟪x 6, x 1 - x 0⟫ =
          -(oblX0 x 4 * G00 + (oblX2 x 4 + oblX6 x 4 - 1) * g) := by
        linear_combination (e10_sub 4 6) + y6 - y4
      have q1 := mul_pos hA0 hG
      have q2 := mul_pos (by linarith [e10_s4 F h8] : (0 : ℝ) < oblX2 x 4 + oblX6 x 4 - 1) hg
      linarith
    exact lexAny_of_view F levE10 (fun _ => 0) rimG1 UG1 DnG1 [(7, 0, .pos)] f7
      [[(2, 1, 0, .neg)], [(5, 2, 0, .neg)], [(3, 5, 0, .neg)], [(3, 4, 0, .neg)], [(4, 6, 0, .neg)],
        [(6, 1, 0, .neg)]] ⟨r21, r52, r35, r34, r46, r61⟩ [(6, true), (8, true)]
      ⟨e10_f6up F h6, e10_f8up F h8⟩ [] trivial e10G1_ok

/-! ### The residue -/

/-- `L7 = ⟪x 0 - x 1, x 2 - x 3⟫ = -a3 G00 - (b3 + c3 - 1) g < 0` on the tie when `g ≥ 0` (`CbarIn`). -/
theorem k0g_l7_neg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ = 0)
    (hg : 0 ≤ ⟪x 0 - x 1, x 2 - x 1⟫) : ⟪x 0 - x 1, x 2 - x 3⟫ < 0 := by
  have T := M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hbc := cbar_b3c3 F hC
  have hG : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  have y3 := e10_y F h01 3
  have e : ⟪x 0 - x 1, x 2 - x 3⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 3 - x 1, x 0 - x 1⟫ := by
    rw [real_inner_comm (x 0 - x 1) (x 3 - x 1), ← inner_sub_right]; congr 1; abel
  rw [e, y3]
  nlinarith [mul_pos ha3 hG, mul_nonneg (by linarith : (0 : ℝ) ≤ oblX2 x 3 + oblX6 x 3 - 1) hg]

/-- What a residue point satisfies on `kJ = 0 ∩ S3` with the `0 / 1` tie after `E10View`: `g < 0`, or `g = 0`
with `m > 0` and `6 ≤ 0 ≤ 2` along `d = x 2 - x 6` (i.e. `m ≤ q`, `m ≤ p`). -/
def K0G0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ⟪x 0 - x 1, x 2 - x 6⟫ = 0 →
    ⟪x 0 - x 1, x 2 - x 1⟫ < 0 ∨
      (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ 0 < ⟪x 6 - x 1, x 2 - x 1⟫ ∧ ⟪x 6, x 2 - x 6⟫ ≤ ⟪x 0, x 2 - x 6⟫ ∧
        ⟪x 0, x 2 - x 6⟫ ≤ ⟪x 2, x 2 - x 6⟫)

/-- **Off the lex cells the K0 tie has `g ≤ 0`** (`lexAny_of_e10`; at `g = 0`, `k0g_l7_neg` with `K0S3Res` and
not `OB1`). -/
theorem k0G0Res_of (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    {s t : ℝ} (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hK : K0S3Res F t)
    (hL : ¬ Gen.LexAny F) : K0G0Res F := by
  intro hkJ hS3 h01
  rcases lt_trichotomy ⟪x 0 - x 1, x 2 - x 1⟫ 0 with hg | hg | hg
  · exact Or.inl hg
  · right
    have hm : 0 < ⟪x 6 - x 1, x 2 - x 1⟫ := by
      have r0 : ⟪x 0, x 2 - x 1⟫ - ⟪x 1, x 2 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := (inner_sub_left _ _ _).symm
      have r6 := e12_dpsi6 (x := x)
      rcases e12_one_low hO h01 with h | h <;> linarith
    obtain ⟨-, hc, -⟩ := hK hkJ hS3
    have hl := k0g_l7_neg F hC h01 hg.ge
    rcases hc with h | ⟨-, h6, h2⟩
    · exact absurd h hl.ne
    · exact ⟨hg, hm, h6, h2⟩
  · exact absurd (lexAny_of_e10 F hC hkJ hS3 h4 hst hdec h01 hg) hL

/-- `Q45ResWR30` with the `E10View` leftover on the K0 tie. -/
def Q45ResWR32 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR30 F ∧ K0G0Res F

/-- **`Q45ResWR30 ⊆ Q45ResWR32`** off the lex cells, off `OB1`, under `CbarIn` and the corner (the decomposition
and `K0S3Res` come from `Q45ResWR19`). -/
theorem q45ResWR32_of_R30 {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    (hL : ¬ Gen.LexAny F) (h : Q45ResWR30 F) : Q45ResWR32 F := by
  obtain ⟨s, t, -, -, hst, hd, hK⟩ := h.1.1.1.1.2
  exact ⟨h, k0G0Res_of F hO hC h4 hst hd hK hL⟩

/-- [OPEN] **The special piece after K0EDGE2, Rupert form**: `OpenSpecialR30` with `Q45ResWR32` in place of
`Q45ResWR30` (equivalent to it: `openSpecialR32_iff_R30`). -/
def OpenSpecialR32 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR32 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR32 ↔ OpenSpecialR30` (`q45ResWR32_of_R30` with `CbarIn` and `¬ LexAny` from
`HoleFull`). -/
theorem openSpecialR32_iff_R30 : OpenSpecialR32 ↔ OpenSpecialR30 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR32_of_R30 hO hF.1.1 h4 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR32 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R32 (h : OpenSpecialR32) : OpenSpecialQU :=
  openSpecialQU_of_R30 (openSpecialR32_iff_R30.1 h)

/-- [PROVED] Generic + special (after K0EDGE2) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R32 (h1 : OpenOB1) (h2 : OpenSpecialR32) : Open24Rupert :=
  open24Rupert_of_split_R30 h1 (openSpecialR32_iff_R30.1 h2)

end IK0G

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR32` (K0EDGE2). -/
theorem open24Rupert_of_cellCoverEmpty28_R32 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR32) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R30 hN (OSpec.openSpecialR32_iff_R30.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR32`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R32 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR32) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R30 hN (OSpec.openSpecialR32_iff_R30.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR32`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R32 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR32) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R30 hN (OSpec.openSpecialR32_iff_R30.1 hS)

end Minimality.T24.Cell
