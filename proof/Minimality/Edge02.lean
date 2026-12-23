module

public import Minimality.AxisGen
public import Minimality.U36
public import Minimality.Cell2Up025
public import Minimality.Cell2Asm
public import Minimality.A585
public import Minimality.B17Bridge
public import Minimality.B17Asm
public import Minimality.WallU36

@[expose] public section

/-!
# edge02: closers at the edge-0-2 view `E = x2 - x0` (Carbon A629) and the `e23` gate on `B17Facts` (A628)

Rims (all with tilt `x6 - x0` (= "+C") or `x0 - x6` (= "-C"), both metric-free on the `025`, `012`, `346` facets):
* rim 1 `1-2-5-3-6`, rim 3 `1-2-5-3-4-6`: view `(E, x6 - x0, 0)`;
* rim 2 `0-1-6-3-5`, rim 4 `0-1-6-4-3-5`: view `(E, x0 - x6, 0)`;
* `f5_rim25346`: view `(x5 - x0, E, x6 - x0)`, rim `2-5-3-4-6`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.ChainAssembly Minimality.T24.Corner Minimality.B17 Minimality.CoverOB1 Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA

namespace Minimality.Edge02

variable {x : Fin 7 → ℝ³}

set_option hygiene false in
macro "memU" : tactic => `(tactic| (intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption))
set_option hygiene false in
macro "prsT" : tactic => `(tactic| (intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption))

/-! ## rims -/

/-! ## general-form closers (facet lex signs and strict lex depth pairs as hypotheses) -/

section core
variable (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)

end core

/-! ## facet signs at the views -/

section signs
variable (F : S0xFac 9 s0x_S24 x)

/-! ## edge-02 rims as functions of strict real depth rows at `E` -/

/-! ## the F5 view `(x5 - x0, E, x6 - x0)`, rim `2-5-3-4-6` -/

end signs

/-! ## leaf-f depth facts at `E` (tie `z0 = z2` at `b'`, `r > 1`, `z6 ≤ z2`) -/

section depth

/-- `n8 . E ≥ 0` forces `c = X6(4) > 1` -/
theorem e02_c_gt_one (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (h8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : 1 < oblX6 x 4 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hD := A585.aqbp_pos F
  have hs : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [C2Up025.ne_eq'] at h8
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set s := F.f 8 (x 1); set f0 := F.f 8 (x 0); set f2 := F.f 8 (x 2)
  have E1 : p * (f0 - s) + q * (f2 - s) = (1 - r) * (-s) := by linear_combination -e3
  have E2 : a * (f0 - s) + b * (f2 - s) = (1 - c) * (-s) := by linear_combination -e4
  have key : (a * q - b * p) * (f2 - f0) = (-s) * ((p + q) * (c - 1) - (a + b) * (r - 1)) := by
    linear_combination (a + b) * E1 - (p + q) * E2
  by_contra hc; push Not at hc
  have h1 : (p + q) * (c - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : 0 < (a + b) * (r - 1) := mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ (a * q - b * p) * (f2 - f0) := mul_nonneg hD.le (by linarith)
  nlinarith only [mul_pos (neg_pos.2 hs) h2, key, h3, hs, h2, h1]

end depth

/-! ## leaf f (`C2ResTie`): the four rims from `OB1`, `Cell2TieRes`, `r > 1` and shape rows -/

section leaf
variable (F : S0xFac 9 s0x_S24 x)
include F

end leaf

/-! ## (4) `B17Facts ∧ b2 < b3 ∧ 0 < (x3 - x5).(x3 - x2)` closes by `U36.e23_lexAny` -/

section open38
variable (F : S0xFac 9 s0x_S24 x)
include F

/-- `z6(x3 - x2) > 0` (z relative to `x1`) from the mirror row (19) `g + j <= w (Y + j)`, `PD`, `q <= 1`
(A628 Lemma 1; `WallU36.z6u_pos` with the `HoleRows` row replaced by the mirror row). -/
theorem z6u_pos_of_row (hO : OB1 x) (hq : oblX2 x 3 ≤ 1)
    (hrow : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ≤
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫)) :
    0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 3
  have e : ⟪x 6 - x 1, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 6 - x 1, x 0 - x 1⟫ +
      (oblX2 x 3 - 1) * ⟪x 6 - x 1, x 2 - x 1⟫ + oblX6 x 3 * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have ca : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have cb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have hY : 0 < Gm x 2 2 := by
    have := LC126Red.gm_quad F 0 0 1 (by simp)
    simpa using this
  have hg : 0 < Gm x 0 0 := by
    have := LC126Red.gm_quad F 1 0 0 (by simp)
    simpa using this
  have hcs : 0 < Gm x 2 2 * (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) := by
    have := LC126Red.gm_quad F (Gm x 2 2) 0 (-Gm x 0 2) (by
      intro h; exact hY.ne' h.1)
    linarith only [this]
  have hcs' : Gm x 0 2 ^ 2 < Gm x 0 0 * Gm x 2 2 := by
    have := (pos_iff_pos_of_mul_pos hcs).1 hY
    linarith
  rw [g00, g22, g02] at hcs'
  rw [g00] at hg
  rw [g22] at hY
  rw [e, ca, cb]
  have := WallU36.z6u_core (g := ⟪x 0 - x 1, x 0 - x 1⟫) (Y := ⟪x 6 - x 1, x 6 - x 1⟫)
    (j := -⟪x 0 - x 1, x 6 - x 1⟫) (k := -⟪x 2 - x 1, x 6 - x 1⟫) (p := oblX0 x 3) (q := oblX2 x 3)
    (r := oblX6 x 3) (w := omega3 x)
    hY (by linarith only [hO.2.1, hcs', hrow]) (by linarith only [hO.2.2, hcs', hrow]) hp hq hw (by linarith only [hcs', hrow]) (by linarith only [hcs', hrow])
  linarith only [this]

/-- **A628 Lemma 2** (identity): `b3 - b2 = p N.(A + w C) + (1 - q)(b6 - b2)` with `N = x5 - x0`, `A = x0 - x1`,
`C = x6 - x1`, `b_k = N.(x_k - x0)`. -/
theorem b3_sub_b2_eq :
    ⟪x 5 - x 0, x 3 - x 2⟫ = oblX0 x 3 * ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ +
      (1 - oblX2 x 3) * ⟪x 5 - x 0, x 6 - x 2⟫ := by
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (by decide)
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 3
  have hr : oblX6 x 3 = oblX0 x 3 * omega3 x + 1 - oblX2 x 3 := by linarith
  have v : x 3 - x 2 = oblX0 x 3 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) + (1 - oblX2 x 3) • (x 6 - x 2) := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hrep, hr]; module
  rw [v, inner_add_right, real_inner_smul_right, real_inner_smul_right]

end open38

end Minimality.Edge02
