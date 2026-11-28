module

public import Minimality.Type24OffOB1IK0G

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the edge-40 views on `kJ = 0 ∩ S3` (job K0EDGE3)

nopert229 notes/RESMAP-OFFOB1.md section K0EDGE3.

Level 1 along the polytope edge `0 4`, heights `ψ v = ⟪x v, x 4 - x 0⟫` (`ps40`).  On `kJ = 0 ∩ S3` (`a4 = a5`,
`b4 + c4 = b5 + c5`) the edge `4 5` is parallel to `2 6`: `ψ5 - ψ4 = (b5 - b4) (ψ2 - ψ6)` (`e40_par`, `b5 > b4`
from the frame bracket).  Facet signs along `x 4 - x 0`: `012`, `016`, `025` down and `346` up (membership), `126`
down iff `a4 > 1` (`e40_f5`), `236` up (`e40_f7`: `f(x4) = f(x5)` on `236` and `3 ∈ 236`), `235` either way; `0345`
and `046` are edge-on, `046` down / up at level 2 along `±(x 2 - x 6)`, `0345` edge-on at level 2 (`S3`), decided at
level 3 by membership.  Three views:
* `E40U = (x 4 - x 0, x 2 - x 6, x 0 - x 1)` (`0345` up), rim `0 4 6 2 5` (`235` not down), letters `E40U`.
* `E40D = (x 4 - x 0, x 2 - x 6, x 1 - x 0)` (`0345` down, `a4 > 1`), rim `2 5 3 4 6` (`235` not down, letters
  `E40D`) or `2 3 4 6` (`235` down, letters `E40DD`).
* `E40V = (x 4 - x 0, x 6 - x 2, x 0 - x 1)` (`0345`, `046` up), rim `0 5 2 6` (`235` up), letters `E40V`.
The letters are the level-1 cases in which the rim is robustly unimodal; they select the view (`E40Good`).  The tie
`⟪x 0 - x 1, x 2 - x 6⟫ = 0` and the sign of `g` are not used.  What is left on the K0 tie is `K0H0Res`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0H
open Minimality.LexCell Minimality.T24.ViewGen

/-- Height along the edge `0 4`. -/
noncomputable def ps40 (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ := ⟪x v, x 4 - x 0⟫

def levE40U : Fin 3 → Lev := ![.pair 4 0, .pair 2 6, .pair 0 1]
def levE40D : Fin 3 → Lev := ![.pair 4 0, .pair 2 6, .pair 1 0]
def levE40V : Fin 3 → Lev := ![.pair 4 0, .pair 6 2, .pair 0 1]

def rimH1 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def UH1 : Finset (Fin 9) := {3, 6, 7, 8}
def DnH1 : Finset (Fin 9) := {0, 1, 2, 4, 5}
def rimH2 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def UH2 : Finset (Fin 9) := {6, 7, 8}
def DnH2 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
def rimH3 : ZMod 4 → Fin 7 := ![2, 3, 4, 6]
def UH3 : Finset (Fin 9) := {7, 8}
def DnH3 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
def rimH4 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def UH4 : Finset (Fin 9) := {3, 4, 6, 7, 8}
def DnH4 : Finset (Fin 9) := {0, 1, 2, 5}

/-! ### The rim certificates -/

theorem e40U1_ok : viewOK levE40U rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)]
    [[(5, 0, 0, .neg)], [(2, 6, 0, .neg)]] [(5, false), (6, true)] [] = true := by
  decide

theorem e40U2_ok : viewOK levE40U rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)]
    [[(4, 6, 0, .neg)], [(6, 2, 0, .neg)]] [(5, false), (6, true)] [] = true := by
  decide

theorem e40U2t_ok : viewOK levE40U rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)]
    [[(4, 6, 0, .neg)], [(6, 2, 0, .zero)]] [(5, false), (6, true)] [] = true := by
  decide

theorem e40U3_ok : viewOK levE40U rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)]
    [[(5, 2, 0, .neg)], [(2, 6, 0, .neg)]] [(5, false), (6, true)] [] = true := by
  decide

theorem e40D1_ok : viewOK levE40D rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
    [[(4, 3, 0, .neg)], [(3, 5, 0, .neg)], [(6, 2, 0, .neg)]] [(6, true)] [] = true := by
  decide

theorem e40D2_ok : viewOK levE40D rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
    [[(5, 3, 0, .neg)], [(3, 4, 0, .neg)], [(2, 6, 0, .neg)]] [(6, true)] [] = true := by
  decide

theorem e40D3_ok : viewOK levE40D rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
    [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(6, 2, 0, .neg)], [(2, 5, 0, .neg)]] [(6, true)] [] = true := by
  decide

theorem e40D3t_ok : viewOK levE40D rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
    [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(6, 2, 0, .zero)], [(2, 5, 0, .neg)], [(6, 4, 0, .neg)]]
    [(6, true)] [] = true := by
  decide

theorem e40D4_ok : viewOK levE40D rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
    [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(2, 6, 0, .neg)], [(6, 4, 0, .neg)]] [(6, true)] [] = true := by
  decide

theorem e40DD1_ok : viewOK levE40D rimH3 UH3 DnH3 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg), (6, 0, .neg)]
    [[(2, 3, 0, .neg)], [(4, 3, 0, .neg)], [(6, 2, 0, .neg), (6, 4, 0, .neg)]] [] [] = true := by
  decide

theorem e40DD2_ok : viewOK levE40D rimH3 UH3 DnH3 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg), (6, 0, .neg)]
    [[(3, 4, 0, .neg)], [(2, 3, 0, .neg), (2, 6, 0, .neg), (4, 6, 0, .neg)]] [] [] = true := by
  decide

theorem e40DD3_ok : viewOK levE40D rimH3 UH3 DnH3 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg), (6, 0, .neg)]
    [[(3, 2, 0, .neg)], [(2, 6, 0, .neg), (4, 3, 0, .neg), (4, 6, 0, .neg)]] [] [] = true := by
  decide

theorem e40V_ok : viewOK levE40V rimH4 UH4 DnH4 [(7, 0, .pos), (3, 1, .zero), (6, 0, .pos)]
    [[(0, 5, 0, .neg)], [(6, 2, 0, .neg), (5, 2, 0, .neg), (6, 0, 0, .neg)]] [(5, false)] [] = true := by
  decide

/-- Negative control: rim `2 5 3 4 6` with `3` on top and `6 ≤ 2` but without "`2` below `5`" fails. -/
example : viewOK levE40D rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
    [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(6, 2, 0, .neg)]] [(6, true)] [] = false := by
  decide

/-- Negative control: rim `0 4 6 2 5` with `0 < 5` and `6 < 2` but without "`4` below `6`" fails. -/
example : viewOK levE40U rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)]
    [[(0, 5, 0, .neg)], [(6, 2, 0, .neg)]] [(5, false), (6, true)] [] = false := by
  decide

/-! ### Heights and facet signs along `x 4 - x 0` -/

/-- `b4 + c4 = b5 + c5` on `kJ = 0 ∩ S3` (with `a4 = a5`, `k0_a45_of_s3`). -/
theorem e40_sig (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) :
    oblX2 x 5 + oblX6 x 5 = oblX2 x 4 + oblX6 x 4 := by
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hk := kJ_obl F hkJ
  have hA0 : 0 < oblX0 x 4 := by linarith
  rw [← hA] at hk
  have := mul_left_cancel₀ hA0.ne' hk
  linarith

/-- **The edge `4 5` is parallel to `2 6`**: `⟪x 5 - x 4, w⟫ = (b5 - b4) ⟪x 2 - x 6, w⟫` on `kJ = 0 ∩ S3`. -/
theorem e40_par (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) (w : ℝ³) :
    ⟪x 5, w⟫ - ⟪x 4, w⟫ = (oblX2 x 5 - oblX2 x 4) * (⟪x 2, w⟫ - ⟪x 6, w⟫) := by
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hσ := e40_sig F hkJ hS3 h4
  have r5 := rep_inner F 5 w
  have r4 := rep_inner F 4 w
  simp only [inner_sub_left] at r5 r4
  linear_combination r5 - r4 - (⟪x 0, w⟫ - ⟪x 1, w⟫) * hA + (⟪x 6, w⟫ - ⟪x 1, w⟫) * hσ

/-- `b5 > b4` from the frame bracket `a4 b5 - a5 b4 > 0` (`a4 = a5 ≥ 1`). -/
theorem e40_mu (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) : 0 < oblX2 x 5 - oblX2 x 4 := by
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  rw [← hA] at hbr
  by_contra h; push Not at h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ oblX0 x 4) (by linarith : (0 : ℝ) ≤ oblX2 x 4 - oblX2 x 5)]

/-- Sign transfer along a positive multiple. -/
theorem e40_cpl {a b c d μ : ℝ} (hμ : 0 < μ) (hp : a - b = μ * (c - d)) :
    (b < a → d < c) ∧ (a < b → c < d) ∧ (c = d → a = b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra h'; push Not at h'; nlinarith [mul_nonneg hμ.le (by linarith : (0 : ℝ) ≤ d - c)]
  · by_contra h'; push Not at h'; nlinarith [mul_nonneg hμ.le (by linarith : (0 : ℝ) ≤ c - d)]
  · rw [h, sub_self, mul_zero] at hp; linarith

/-- `0` is below `4` along `x 4 - x 0`. -/
theorem e40_04 (F : S0xFac 9 s0x_S24 x) : ⟪x 0, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by
  have T := M4.type24OfFac F
  have h : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr fun h => absurd (T.inj h) (by decide))
  rw [inner_sub_left] at h
  linarith

/-- **`236` is up along `x 4 - x 0`**: `f(x 4) = f(x 5)` on `236` (`e40_par`'s chart identity) and `3 ∈ 236` give
`f(x 4) - f(x 0) = - f(x 0) / (s + t) > 0`. -/
theorem e40_f7 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hσ := e40_sig F hkJ hS3 h4
  have e4 := M4.fac_eval F 7 4
  have e5 := M4.fac_eval F 7 5
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4 e5
  have h45 : F.f 7 (x 5) = F.f 7 (x 4) := by
    linear_combination e5 - e4 - (F.f 7 (x 0) - F.f 7 (x 1)) * hA - F.f 7 (x 1) * hσ
  have hd := congrArg (fun v => ⟪F.N 7, v⟫) hdec
  simp only [inner_add_right, inner_smul_right] at hd
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 7 3 (by decide), h45] at hd
  have n0 := F.neg 7 0 (by decide)
  rw [F.inner_sub]
  by_contra h; push Not at h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t) (by linarith : (0 : ℝ) ≤ F.f 7 (x 0) - F.f 7 (x 4))]

/-- `126` along `x 4 - x 0`: `(a4 - 1) f(x 0)`. -/
theorem e40_f5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
  have e := M4.fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  rw [F.inner_sub, e]; ring

/-- `126` is down along `x 4 - x 0` when `a4 > 1`. -/
theorem e40_f5neg (F : S0xFac 9 s0x_S24 x) (hA : 1 < oblX0 x 4) : ⟪F.N 5, x 4 - x 0⟫ < 0 := by
  rw [e40_f5 F]
  exact mul_neg_of_pos_of_neg (by linarith) (F.neg 5 0 (by decide))

/-- `126` is lex-down along `(x 4 - x 0, x a - x b, x 0 - x 1)` for `a, b ∈ 126` when `a4 ≥ 1`. -/
theorem e40_f5lex (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) {a b : Fin 7} (ha : a ∈ s0x_S24 5)
    (hb : b ∈ s0x_S24 5) : LexPos3 (-⟪F.N 5, x 4 - x 0⟫) (-⟪F.N 5, x a - x b⟫) (-⟪F.N 5, x 0 - x 1⟫) := by
  have n0 := F.neg 5 0 (by decide)
  rw [F.inner_sub 5 a b, F.inner_sub 5 0 1, F.zero 5 a ha, F.zero 5 b hb, F.zero 5 1 (by decide)]
  rcases h4.lt_or_eq with h | h
  · exact Or.inl (by linarith [e40_f5neg F h])
  · refine Or.inr ⟨?_, Or.inr ⟨by ring, by linarith⟩⟩
    rw [e40_f5 F, ← h]; ring

/-- `235` not down along `x 4 - x 0` is lex-up along `(x 4 - x 0, x 2 - x 6, *)`. -/
theorem e40_f6up (F : S0xFac 9 s0x_S24 x) (h6 : 0 ≤ ⟪F.N 6, x 4 - x 0⟫) (c : ℝ) :
    LexPos3 ⟪F.N 6, x 4 - x 0⟫ ⟪F.N 6, x 2 - x 6⟫ c := by
  rw [F.inner_sub 6 2 6, F.zero 6 2 (by decide)]
  have n6 := F.neg 6 6 (by decide)
  rcases h6.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl (by linarith)⟩

/-! ### The letters and the view lemma -/

/-- `E40U` letters (rim `0 4 6 2 5`): `5 < 0`, or `6 ≤ 2 < ` with `4 < 6`, or `2 < 6` with `5 < 2`. -/
def E40U (x : Fin 7 → ℝ³) : Prop :=
  ps40 x 5 < ps40 x 0 ∨ (ps40 x 6 ≤ ps40 x 2 ∧ ps40 x 4 < ps40 x 6) ∨ (ps40 x 2 < ps40 x 6 ∧ ps40 x 5 < ps40 x 2)

/-- `E40D` letters (rim `2 5 3 4 6`): `3` strictly between `4` and `5`, or `3` above both and the trapezoid
`4 6 2 5` has its top at `4` or `5`. -/
def E40D (x : Fin 7 → ℝ³) : Prop :=
  (ps40 x 4 < ps40 x 3 ∧ ps40 x 3 < ps40 x 5) ∨ (ps40 x 5 < ps40 x 3 ∧ ps40 x 3 < ps40 x 4) ∨
    (ps40 x 4 < ps40 x 3 ∧ ps40 x 5 < ps40 x 3 ∧
      ((ps40 x 6 ≤ ps40 x 2 ∧ ps40 x 2 < ps40 x 5) ∨ (ps40 x 2 < ps40 x 6 ∧ ps40 x 6 < ps40 x 4)))

/-- `E40D` letters on rim `2 3 4 6` (`235` down): the 4-cycle is robustly unimodal. -/
def E40DD (x : Fin 7 → ℝ³) : Prop :=
  (ps40 x 2 < ps40 x 3 ∧ ps40 x 4 < ps40 x 3 ∧ (ps40 x 6 < ps40 x 2 ∨ ps40 x 6 < ps40 x 4)) ∨
    (ps40 x 3 < ps40 x 4 ∧ (ps40 x 2 < ps40 x 3 ∨ ps40 x 2 < ps40 x 6 ∨ ps40 x 4 < ps40 x 6)) ∨
    (ps40 x 3 < ps40 x 2 ∧ (ps40 x 2 < ps40 x 6 ∨ ps40 x 4 < ps40 x 3 ∨ ps40 x 4 < ps40 x 6))

/-- `E40V` letters (rim `0 5 2 6`): `0 < 5` and (`6 < 2` or `5 < 2` or `6 < 0`). -/
def E40V (x : Fin 7 → ℝ³) : Prop :=
  ps40 x 0 < ps40 x 5 ∧ (ps40 x 6 < ps40 x 2 ∨ ps40 x 5 < ps40 x 2 ∨ ps40 x 6 < ps40 x 0)

/-- Some edge-40 view applies: the facet sign of `235` along `x 4 - x 0` with the letters of that view. -/
def E40Good (F : S0xFac 9 s0x_S24 x) : Prop :=
  (0 ≤ ⟪F.N 6, x 4 - x 0⟫ ∧ (E40U x ∨ (1 < oblX0 x 4 ∧ E40D x))) ∨ (0 < ⟪F.N 6, x 4 - x 0⟫ ∧ E40V x) ∨
    (⟪F.N 6, x 4 - x 0⟫ < 0 ∧ 1 < oblX0 x 4 ∧ E40DD x)

/-- **The edge-40 views** on `kJ = 0 ∩ S3` (`a4 ≥ 1`, `s + t > 1`, the decomposition of `x 3 - x 0`, the frame
bracket `a4 b5 - a5 b4 > 0`): wherever `E40Good` holds there is a lex cell.  No tie, no sign of `g`, no `CbarIn`. -/
theorem lexAny_of_e40 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hG : E40Good F) : Gen.LexAny F := by
  have hp := e40_par F hkJ hS3 h4 (x 4 - x 0)
  have c := e40_cpl (e40_mu F hkJ hS3 h4 hbr) hp
  have h04 := e40_04 F
  have f7 := e40_f7 F hkJ hS3 h4 hst hdec
  have z3 : ⟪F.N 3, x 2 - x 6⟫ = 0 := by rw [F.inner_sub, hS3, sub_self]
  have z3' : ⟪F.N 3, x 6 - x 2⟫ = 0 := by rw [F.inner_sub, hS3, sub_self]
  simp only [E40Good, E40U, E40D, E40DD, E40V, ps40] at hG
  rcases hG with ⟨h6, hU | ⟨hA1, hD⟩⟩ | ⟨h6, hV⟩ | ⟨h6, hA1, hDD⟩
  · have l5 : FacLex F levE40U (fun _ => 0) 5 false := e40_f5lex F h4 (by decide) (by decide)
    have l6 : FacLex F levE40U (fun _ => 0) 6 true := e40_f6up F h6 _
    rcases hU with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lexAny_of_view F levE40U (fun _ => 0) rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)] ⟨f7, z3⟩
        [[(5, 0, 0, .neg)], [(2, 6, 0, .neg)]] ⟨h, c.2.1 (by linarith)⟩ [(5, false), (6, true)] ⟨l5, l6⟩
        [] trivial e40U1_ok
    · rcases h1.lt_or_eq with h1 | h1
      · exact lexAny_of_view F levE40U (fun _ => 0) rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)] ⟨f7, z3⟩
          [[(4, 6, 0, .neg)], [(6, 2, 0, .neg)]] ⟨h2, h1⟩ [(5, false), (6, true)] ⟨l5, l6⟩ [] trivial e40U2_ok
      · exact lexAny_of_view F levE40U (fun _ => 0) rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)] ⟨f7, z3⟩
          [[(4, 6, 0, .neg)], [(6, 2, 0, .zero)]] ⟨h2, h1⟩ [(5, false), (6, true)] ⟨l5, l6⟩ [] trivial
          e40U2t_ok
    · exact lexAny_of_view F levE40U (fun _ => 0) rimH1 UH1 DnH1 [(7, 0, .pos), (3, 1, .zero)] ⟨f7, z3⟩
        [[(5, 2, 0, .neg)], [(2, 6, 0, .neg)]] ⟨h2, h1⟩ [(5, false), (6, true)] ⟨l5, l6⟩ [] trivial e40U3_ok
  · have f5 := e40_f5neg F hA1
    have l6 : FacLex F levE40D (fun _ => 0) 6 true := e40_f6up F h6 _
    rcases hD with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, ⟨d, e⟩ | ⟨d, e⟩⟩
    · exact lexAny_of_view F levE40D (fun _ => 0) rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
        ⟨f7, z3, f5⟩ [[(4, 3, 0, .neg)], [(3, 5, 0, .neg)], [(6, 2, 0, .neg)]] ⟨a, b, c.1 (by linarith)⟩
        [(6, true)] l6 [] trivial e40D1_ok
    · exact lexAny_of_view F levE40D (fun _ => 0) rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
        ⟨f7, z3, f5⟩ [[(5, 3, 0, .neg)], [(3, 4, 0, .neg)], [(2, 6, 0, .neg)]] ⟨a, b, c.2.1 (by linarith)⟩
        [(6, true)] l6 [] trivial e40D2_ok
    · rcases d.lt_or_eq with d | d
      · exact lexAny_of_view F levE40D (fun _ => 0) rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
          ⟨f7, z3, f5⟩ [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(6, 2, 0, .neg)], [(2, 5, 0, .neg)]]
          ⟨a, b, d, e⟩ [(6, true)] l6 [] trivial e40D3_ok
      · have e45 := c.2.2 d.symm
        have h64 : ⟪x 6, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by linarith
        exact lexAny_of_view F levE40D (fun _ => 0) rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
          ⟨f7, z3, f5⟩ [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(6, 2, 0, .zero)], [(2, 5, 0, .neg)],
            [(6, 4, 0, .neg)]] ⟨a, b, d, e, h64⟩ [(6, true)] l6 [] trivial e40D3t_ok
    · exact lexAny_of_view F levE40D (fun _ => 0) rimH2 UH2 DnH2 [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg)]
        ⟨f7, z3, f5⟩ [[(4, 3, 0, .neg)], [(5, 3, 0, .neg)], [(2, 6, 0, .neg)], [(6, 4, 0, .neg)]]
        ⟨a, b, d, e⟩ [(6, true)] l6 [] trivial e40D4_ok
  · have l5 : FacLex F levE40V (fun _ => 0) 5 false := e40_f5lex F h4 (by decide) (by decide)
    exact lexAny_of_view F levE40V (fun _ => 0) rimH4 UH4 DnH4 [(7, 0, .pos), (3, 1, .zero), (6, 0, .pos)]
      ⟨f7, z3', h6⟩ [[(0, 5, 0, .neg)], [(6, 2, 0, .neg), (5, 2, 0, .neg), (6, 0, 0, .neg)]] hV
      [(5, false)] l5 [] trivial e40V_ok
  · have f5 := e40_f5neg F hA1
    rcases hDD with ⟨a, b, d⟩ | ⟨a, d⟩ | ⟨a, d⟩
    · exact lexAny_of_view F levE40D (fun _ => 0) rimH3 UH3 DnH3
        [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg), (6, 0, .neg)] ⟨f7, z3, f5, h6⟩
        [[(2, 3, 0, .neg)], [(4, 3, 0, .neg)], [(6, 2, 0, .neg), (6, 4, 0, .neg)]] ⟨a, b, d⟩ [] trivial [] trivial
        e40DD1_ok
    · exact lexAny_of_view F levE40D (fun _ => 0) rimH3 UH3 DnH3
        [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg), (6, 0, .neg)] ⟨f7, z3, f5, h6⟩
        [[(3, 4, 0, .neg)], [(2, 3, 0, .neg), (2, 6, 0, .neg), (4, 6, 0, .neg)]] ⟨a, d⟩ [] trivial [] trivial
        e40DD2_ok
    · exact lexAny_of_view F levE40D (fun _ => 0) rimH3 UH3 DnH3
        [(7, 0, .pos), (3, 1, .zero), (5, 0, .neg), (6, 0, .neg)] ⟨f7, z3, f5, h6⟩
        [[(3, 2, 0, .neg)], [(2, 6, 0, .neg), (4, 3, 0, .neg), (4, 6, 0, .neg)]] ⟨a, d⟩ [] trivial [] trivial
        e40DD3_ok

/-! ### The residue -/

/-- What a point of `kJ = 0 ∩ S3` off the lex cells satisfies after the edge-40 views: no `E40Good`. -/
def K0H0Res (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) → ¬ E40Good F

/-- **Off the lex cells, `kJ = 0 ∩ S3` has no `E40Good`** (`lexAny_of_e40`). -/
theorem k0H0Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) : K0H0Res F :=
  fun hkJ hS3 hG => hL (lexAny_of_e40 F hkJ hS3 h4 hst hdec hbr hG)

/-- `Q45ResWR32` with the edge-40 leftover. -/
def Q45ResWR35 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWR32 F ∧ K0H0Res F

/-- **`Q45ResWR32 ⊆ Q45ResWR35`** off the lex cells, under the corner and the frame bracket (the decomposition
comes from `Q45ResWR19`). -/
theorem q45ResWR35_of_R32 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hbr : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR32 F) :
    Q45ResWR35 F := by
  obtain ⟨s, t, -, -, hst, hd, -⟩ := h.1.1.1.1.1.2
  exact ⟨h, k0H0Res_of F h4 hst hd hbr hL⟩

/-- [OPEN] **The special piece after K0EDGE3, Rupert form**: `OpenSpecialR32` with `Q45ResWR35` in place of
`Q45ResWR32` (equivalent to it: `openSpecialR35_iff_R32`). -/
def OpenSpecialR35 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR35 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR35 ↔ OpenSpecialR32` (`q45ResWR35_of_R32` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR35_iff_R32 : OpenSpecialR35 ↔ OpenSpecialR32 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR35_of_R32 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR35 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R35 (h : OpenSpecialR35) : OpenSpecialQU :=
  openSpecialQU_of_R32 (openSpecialR35_iff_R32.1 h)

/-- [PROVED] Generic + special (after K0EDGE3) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R35 (h1 : OpenOB1) (h2 : OpenSpecialR35) : Open24Rupert :=
  open24Rupert_of_split_R32 h1 (openSpecialR35_iff_R32.1 h2)

end IK0H

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR35` (K0EDGE3). -/
theorem open24Rupert_of_cellCoverEmpty28_R35 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR35) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R32 hN (OSpec.openSpecialR35_iff_R32.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR35`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R35 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR35) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R32 hN (OSpec.openSpecialR35_iff_R32.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR35`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R35 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR35) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R32 hN (OSpec.openSpecialR35_iff_R32.1 hS)

end Minimality.T24.Cell
