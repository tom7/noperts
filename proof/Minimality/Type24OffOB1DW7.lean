module

public import Minimality.Type24OffOB1DW6

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: view B on the flat part `DwRA45F` (job OSPEC36)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2x (numerics: tools/genleaves/runs/ospec36).  `dw7_ra45` (OSPEC32)
leaves `DwRA45F`: the corner `DwRA45` (both vertical edges `46`, `52`, right top angles at `4`, `5`, `τ = 0`) with
both `236` letters of view A failing.

- **View B `(vB, N0, x 0 - x 2)`**, `vB = |x 0 - x 2|² (x 1 - x 2) - ⟪x 1 - x 2, x 0 - x 2⟫ (x 0 - x 2)`: in the facet
  `012`, perpendicular to the edge `0 2` (genleaves cell `F0 ∩ T02`), rim `0 2 3 4`, up `012` (level 2) `016 046 126
  236 346`.  Every facet sign comes from one identity (`dw8_master`): with `S = b4 + c4` (oblique coordinates of
  `x 4`), `S (x 2 - x 1) = (1 - c4) e4 + c4 e5` (`e4 = x 4 - x 0`, `e5 = x 5 - x 0`), so `S ⟪N t, vB⟫` is a
  combination of the facet values at `0 4 5 6` (`dw8_snB`).  `046`: `S ⟪N4, vB⟫ = -f4(x 5) (c4 |w|² + (c4 - 1)
  ⟪e4, e5⟫)` (`w = x 4 - x 6`; `c4 > 1` is `dw7_c4`).  `235`: `|e5|² S ⟪N6, vB⟫ = -|w|² (S G) (-f6(x 0))` with the cone
  and the right angle at `5`.  Two real letters: **`DwB7`** (`236` up) and **`DwB8`** (`346` up); `DwB8` also gives
  the rim fact `0 < 4` (`|e4|² ⟪N8, vB⟫ = -f8(x 0) ⟪e4, vB⟫`, cone and right angle at `4`).  Mirror
  `dw8_viewB_sym` (`F1 ∩ T06`, rim `0 5 3 6`, letters `DwB7s`, `DwB6s`).
- Left (`dw8_ra45F`): `DwRA45G` = `DwRA45F` without view B and without its mirror.  Sampled: exactly the points with
  no lex view at all (SplitAny closes those with `a ≠ b`, Edge-Plane the mirror-symmetric `a = b`).

Residue: `Q45ResWQX` / **`OpenSpecialQX`** (`openSpecialQX_iff_QW`), `Q45ResWR2X` / **`OpenSpecialR2X`**
(`openSpecialR2X_iff_R2W`); chains `..._QX`, `..._R2X`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section DwB

open Minimality.LexCell Minimality.T24.ViewGen

/-- The level-1 vector of view B: in the facet `012`, perpendicular to `x 0 - x 2`. -/
noncomputable def dwVB (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 0 - x 2, x 0 - x 2⟫ • (x 1 - x 2) - ⟪x 1 - x 2, x 0 - x 2⟫ • (x 0 - x 2)

/-- The `236` letter of view B. -/
def DwB7 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪x 0 - x 2, x 0 - x 2⟫ * (F.f 7 (x 1) - F.f 7 (x 2)) - ⟪x 1 - x 2, x 0 - x 2⟫ * (F.f 7 (x 0) - F.f 7 (x 2))

/-- The `346` letter of view B (equivalent to the rim fact `0 < 4`, `dw8_r04`). -/
def DwB8 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪x 0 - x 2, x 0 - x 2⟫ * (F.f 8 (x 1) - F.f 8 (x 2)) - ⟪x 1 - x 2, x 0 - x 2⟫ * (F.f 8 (x 0) - F.f 8 (x 2))

/-- The `236` letter of the mirror view B'. -/
def DwB7s (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪x 0 - x 6, x 0 - x 6⟫ * (F.f 7 (x 1) - F.f 7 (x 6)) - ⟪x 1 - x 6, x 0 - x 6⟫ * (F.f 7 (x 0) - F.f 7 (x 6))

/-- The `235` letter of the mirror view B' (the image of `DwB8`). -/
def DwB6s (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪x 0 - x 6, x 0 - x 6⟫ * (F.f 6 (x 1) - F.f 6 (x 6)) - ⟪x 1 - x 6, x 0 - x 6⟫ * (F.f 6 (x 0) - F.f 6 (x 6))

theorem dw8_nB (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, dwVB x⟫ = ⟪x 0 - x 2, x 0 - x 2⟫ * (F.f t (x 1) - F.f t (x 2)) -
      ⟪x 1 - x 2, x 0 - x 2⟫ * (F.f t (x 0) - F.f t (x 2)) := by
  rw [dwVB, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub t 1 2, F.inner_sub t 0 2]

theorem dw8_rB (y : ℝ³) :
    ⟪y, dwVB x⟫ = ⟪x 0 - x 2, x 0 - x 2⟫ * ⟪y, x 1 - x 2⟫ - ⟪x 1 - x 2, x 0 - x 2⟫ * ⟪y, x 0 - x 2⟫ := by
  rw [dwVB, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

/-- With `x 5 - x 2 = x 4 - x 6`: `x 6 - x 2 = e4 - e5`. -/
theorem dw8_g62 (hE : x 5 - x 2 = x 4 - x 6) : x 6 - x 2 = (x 4 - x 0) - (x 5 - x 0) := by
  calc x 6 - x 2 = (x 4 - x 0) - (x 5 - x 0) + ((x 5 - x 2) - (x 4 - x 6)) := by abel
    _ = (x 4 - x 0) - (x 5 - x 0) := by rw [hE, sub_self, add_zero]

/-- **The master identity of view B**: `S (x 2 - x 1) = (1 - c4) e4 + c4 e5` against any `y`, `S = b4 + c4`
(from `x 4 - x 0 = b4 g2 + c4 g6` and `g6 = g2 + e4 - e5`). -/
theorem dw8_master (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hE : x 5 - x 2 = x 4 - x 6) (y : ℝ³) :
    (oblX2 x 4 + oblX6 x 4) * ⟪y, x 2 - x 1⟫ =
      (1 - oblX6 x 4) * ⟪y, x 4 - x 0⟫ + oblX6 x 4 * ⟪y, x 5 - x 0⟫ := by
  have e := congrArg (fun v => ⟪y, v⟫) (dw3_e F hw4)
  simp only [inner_add_right, real_inner_smul_right] at e
  have g : ⟪y, x 6 - x 1⟫ = ⟪y, x 2 - x 1⟫ + ⟪y, x 4 - x 0⟫ - ⟪y, x 5 - x 0⟫ := by
    have hv : x 6 - x 1 = (x 2 - x 1) + ((x 4 - x 0) - (x 5 - x 0)) := by rw [← dw8_g62 hE]; abel
    rw [hv, inner_add_right, inner_sub_right y (x 4 - x 0) (x 5 - x 0)]; ring
  rw [g] at e
  linear_combination (-1 : ℝ) * e

/-- The Gram facts of view B on the double wall with `x 5 - x 2 = x 4 - x 6`: `E = |w|² + |e5|²` and
`S G = (1 - c4) ⟪e4, e5⟫ + c4 |e5|²`. -/
theorem dw8_EG (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) (h46 : DwV46 x)
    (hE : x 5 - x 2 = x 4 - x 6) :
    ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 4 - x 6, x 4 - x 6⟫ + ⟪x 5 - x 0, x 5 - x 0⟫ ∧
    (oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ =
      (1 - oblX6 x 4) * ⟪x 4 - x 0, x 5 - x 0⟫ + oblX6 x 4 * ⟪x 5 - x 0, x 5 - x 0⟫ := by
  have o4 := dw6_level F hw4 h46
  have o5 := dw6_level F hw5 h46
  have h02 : x 0 - x 2 = (x 4 - x 6) - (x 5 - x 0) := by
    rw [← hE]; abel
  have key : ∀ a b : ℝ³, ⟪b, a⟫ = 0 → ⟪a - b, a - b⟫ = ⟪a, a⟫ + ⟪b, b⟫ := by
    intro a b h
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a, h]; ring
  have l4 : ⟪x 0 - x 2, x 4 - x 0⟫ = -⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [h02, inner_sub_left (x 4 - x 6) (x 5 - x 0) (x 4 - x 0), real_inner_comm (x 4 - x 0) (x 4 - x 6), o4,
      real_inner_comm (x 5 - x 0) (x 4 - x 0)]; ring
  have l5 : ⟪x 0 - x 2, x 5 - x 0⟫ = -⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [h02, inner_sub_left (x 4 - x 6) (x 5 - x 0) (x 5 - x 0), real_inner_comm (x 5 - x 0) (x 4 - x 6), o5]; ring
  refine ⟨by rw [h02]; exact key _ _ o5, ?_⟩
  have m := dw8_master F hw4 hE (x 0 - x 2)
  rw [l4, l5] at m
  rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left, real_inner_comm]
  linarith

/-- `S ⟪N t, vB⟫` through the facet values at `0 4 5 6`. -/
theorem dw8_snB (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hE : x 5 - x 2 = x 4 - x 6) (t : Fin 9) :
    (oblX2 x 4 + oblX6 x 4) * ⟪F.N t, dwVB x⟫ =
      -⟪x 0 - x 2, x 0 - x 2⟫ * ((1 - oblX6 x 4) * (F.f t (x 4) - F.f t (x 0)) +
        oblX6 x 4 * (F.f t (x 5) - F.f t (x 0))) -
      (oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ *
        ((F.f t (x 4) - F.f t (x 6)) - (F.f t (x 5) - F.f t (x 0))) := by
  have m := dw8_master F hw4 hE (F.N t)
  rw [F.inner_sub t 2 1, F.inner_sub t 4 0, F.inner_sub t 5 0] at m
  have h02 : F.f t (x 0) - F.f t (x 2) = (F.f t (x 4) - F.f t (x 6)) - (F.f t (x 5) - F.f t (x 0)) := by
    rw [← F.inner_sub t 0 2, ← F.inner_sub t 4 6, ← F.inner_sub t 5 0, ← inner_sub_right]
    congr 1; rw [← hE]; abel
  rw [dw8_nB, h02]
  linear_combination (-⟪x 0 - x 2, x 0 - x 2⟫) * m

set_option maxHeartbeats 1000000 in
/-- **View B `(vB, N0, x 0 - x 2)` is a lex cell** on `DwRA45` (both vertical edges, right top angles at `4` and
`5`, `τ = 0`) when the facets `236` and `346` are up (`DwB7`, `DwB8`): rim `0 2 3 4`, up `012 016 046 126 236 346`. -/
theorem dw8_viewB (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x) (h52 : DwV52 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫)
    (hR5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) (hR4 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hB7 : DwB7 F) (hB8 : DwB8 F) :
    Gen.LexAny F := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hE := dw6_rect F hw4 hw5 h46 h52
  have o4 := dw6_level F hw4 h46
  have hc4 := dw7_c4 F hw4 h46 hτ ha6 ha2
  obtain ⟨hEq, hSG⟩ := dw8_EG F hw4 hw5 h46 hE
  have hS0 : 0 < (oblX2 x 4 + oblX6 x 4) := by linarith
  have hQ4 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (dw3_e4_ne F)
  have hne5 : x 5 - x 0 ≠ 0 := by
    intro h
    have e := F.inner_sub 4 5 0
    rw [h, inner_zero_right, F.zero 4 0 (by decide)] at e
    linarith [F.neg 4 5 (by decide)]
  have hQ5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 hne5
  have hne : x 4 - x 6 ≠ 0 := by
    intro h
    have e := F.inner_sub 3 4 6
    rw [h, inner_zero_right, F.zero 3 4 (by decide)] at e
    linarith [F.neg 3 6 (by decide)]
  have hH0 : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 hne
  -- the cone with the right angles: `t P = (1 - s) Q4`, `s P = (1 - t) Q5`
  have hP4 : t * ⟪x 4 - x 0, x 5 - x 0⟫ = (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    have h := hR4
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hd, show x 0 - x 4 = -(x 4 - x 0) by abel] at h
    rw [inner_neg_left, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
    linarith
  have hP5 : s * ⟪x 4 - x 0, x 5 - x 0⟫ = (1 - t) * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have h := hR5
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hd, show x 0 - x 5 = -(x 5 - x 0) by abel] at h
    rw [inner_neg_left, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (x 4 - x 0) (x 5 - x 0)] at h
    linarith
  have hP0 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (sub_pos.2 hs1) hQ4, mul_nonneg ht.le (neg_nonneg.2 hc)]
  have hPQ : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (by linarith : (0:ℝ) < s + t - 1) hQ5, mul_le_mul_of_nonneg_left hc hs.le]
  have hSG0 : 0 < (oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ := by
    rw [hSG]; nlinarith [mul_pos (by linarith : (0:ℝ) < oblX6 x 4) (sub_pos.2 hPQ)]
  have hG0 : 0 < ⟪x 1 - x 2, x 0 - x 2⟫ := pos_of_mul_pos_right hSG0 hS0.le
  have hE0 : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by rw [hEq]; linarith
  -- facet signs at level 1
  have n0 : ⟪F.N 0, dwVB x⟫ = 0 := by
    rw [dw8_nB, F.zero 0 1 (by decide), F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have n1 : 0 < ⟪F.N 1, dwVB x⟫ := by
    rw [dw8_nB, F.zero 1 1 (by decide), F.zero 1 0 (by decide)]
    have f2 := F.neg 1 2 (by decide)
    have k : 0 < (oblX2 x 4 + oblX6 x 4) * (⟪x 0 - x 2, x 0 - x 2⟫ - ⟪x 1 - x 2, x 0 - x 2⟫) := by
      rw [mul_sub, hSG, hEq]
      nlinarith [mul_pos hS0 hH0, mul_pos hb4 hQ5, mul_pos (sub_pos.2 hc4) hP0]
    have k' : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ - ⟪x 1 - x 2, x 0 - x 2⟫ := pos_of_mul_pos_right k hS0.le
    nlinarith [mul_pos k' (neg_pos.2 f2)]
  have n2 : ⟪F.N 2, dwVB x⟫ < 0 := by
    rw [dw8_nB, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    nlinarith [mul_pos hE0 (neg_pos.2 (F.neg 2 1 (by decide)))]
  have n3 : ⟪F.N 3, dwVB x⟫ < 0 := by
    have k := dw8_snB F hw4 hE 3
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at k
    have f6 := F.neg 3 6 (by decide)
    have k2 : (oblX2 x 4 + oblX6 x 4) * ⟪F.N 3, dwVB x⟫ = (oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ * F.f 3 (x 6) := by rw [k]; ring
    have k3 : (oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ * F.f 3 (x 6) < 0 := mul_neg_of_pos_of_neg hSG0 f6
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hS0.le hc]
  have n4 : 0 < ⟪F.N 4, dwVB x⟫ := by
    have k := dw8_snB F hw4 hE 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at k
    have f5 := F.neg 4 5 (by decide)
    have k2 : (oblX2 x 4 + oblX6 x 4) * ⟪F.N 4, dwVB x⟫ = -F.f 4 (x 5) * (oblX6 x 4 * ⟪x 4 - x 6, x 4 - x 6⟫ + (oblX6 x 4 - 1) * ⟪x 4 - x 0, x 5 - x 0⟫) := by
      rw [k]; linear_combination F.f 4 (x 5) * hSG - oblX6 x 4 * F.f 4 (x 5) * hEq
    have k3 : 0 < -F.f 4 (x 5) * (oblX6 x 4 * ⟪x 4 - x 6, x 4 - x 6⟫ + (oblX6 x 4 - 1) * ⟪x 4 - x 0, x 5 - x 0⟫) :=
      mul_pos (neg_pos.2 f5) (by nlinarith [mul_pos (by linarith : (0:ℝ) < oblX6 x 4) hH0, mul_pos (sub_pos.2 hc4) hP0])
    rw [← k2] at k3
    exact pos_of_mul_pos_right k3 hS0.le
  have n5 : 0 < ⟪F.N 5, dwVB x⟫ := by
    rw [dw8_nB, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
    nlinarith [mul_pos hG0 (neg_pos.2 (F.neg 5 0 (by decide)))]
  have n6 : ⟪F.N 6, dwVB x⟫ < 0 := by
    have k := dw8_snB F hw4 hE 6
    have z : F.f 6 (x 4) = F.f 6 (x 6) := by
      have e := F.inner_sub 6 4 6
      rw [← hE, F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e; linarith
    rw [F.zero 6 5 (by decide), z] at k
    have a := dw_aff F hd 6
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide), z] at a
    have f0 := F.neg 6 0 (by decide)
    -- `Q5 D = P φ`, `D = f6(x 6) - f6(x 0)`, `φ = -f6(x 0)`
    have hD : ⟪x 5 - x 0, x 5 - x 0⟫ * (F.f 6 (x 6) - F.f 6 (x 0)) = ⟪x 4 - x 0, x 5 - x 0⟫ * (-F.f 6 (x 0)) := by
      have : s * (⟪x 5 - x 0, x 5 - x 0⟫ * (F.f 6 (x 6) - F.f 6 (x 0)) - ⟪x 4 - x 0, x 5 - x 0⟫ * (-F.f 6 (x 0))) = 0 := by
        linear_combination (-⟪x 5 - x 0, x 5 - x 0⟫) * a + F.f 6 (x 0) * hP5
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have k2 : ⟪x 5 - x 0, x 5 - x 0⟫ * ((oblX2 x 4 + oblX6 x 4) * ⟪F.N 6, dwVB x⟫) = -⟪x 4 - x 6, x 4 - x 6⟫ * ((oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫) * (-F.f 6 (x 0)) := by
      rw [k]
      linear_combination (-⟪x 5 - x 0, x 5 - x 0⟫ * (1 - oblX6 x 4) * (F.f 6 (x 6) - F.f 6 (x 0)) - ⟪x 5 - x 0, x 5 - x 0⟫ * oblX6 x 4 * (-F.f 6 (x 0))) * hEq +
        (⟪x 4 - x 6, x 4 - x 6⟫ + ⟪x 5 - x 0, x 5 - x 0⟫) * (-F.f 6 (x 0)) * hSG - (⟪x 4 - x 6, x 4 - x 6⟫ + ⟪x 5 - x 0, x 5 - x 0⟫) * (1 - oblX6 x 4) * hD
    have k3 : -⟪x 4 - x 6, x 4 - x 6⟫ * ((oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫) * (-F.f 6 (x 0)) < 0 := by
      have := mul_pos (mul_pos hH0 hSG0) (neg_pos.2 f0); linarith
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hQ5.le (mul_nonneg hS0.le hc)]
  -- rim: `0` and `2` tied at level 1; `0 < 4` from `DwB8`
  have r02 : ⟪x 0, dwVB x⟫ = ⟪x 2, dwVB x⟫ := by
    have h := dw8_rB (x := x) (x 0 - x 2)
    rw [real_inner_comm (x 0 - x 2) (x 1 - x 2), inner_sub_left] at h
    linarith
  have n8 : 0 < ⟪F.N 8, dwVB x⟫ := by rw [dw8_nB]; exact hB8
  have r04 : ⟪x 0, dwVB x⟫ < ⟪x 4, dwVB x⟫ := by
    have k := dw8_snB F hw4 hE 8
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at k
    have a := dw_aff F hd 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at a
    have f0 := F.neg 8 0 (by decide)
    have hD : ⟪x 4 - x 0, x 4 - x 0⟫ * (F.f 8 (x 5) - F.f 8 (x 0)) = ⟪x 4 - x 0, x 5 - x 0⟫ * (-F.f 8 (x 0)) := by
      have : t * (⟪x 4 - x 0, x 4 - x 0⟫ * (F.f 8 (x 5) - F.f 8 (x 0)) - ⟪x 4 - x 0, x 5 - x 0⟫ * (-F.f 8 (x 0))) = 0 := by
        linear_combination (-⟪x 4 - x 0, x 4 - x 0⟫) * a + F.f 8 (x 0) * hP4
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have r := dw8_rB (x := x) (x 4 - x 0)
    have m := dw8_master F hw4 hE (x 4 - x 0)
    have e1 : ⟪x 4 - x 0, x 1 - x 2⟫ = -⟪x 4 - x 0, x 2 - x 1⟫ := by
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right]
    have e2 : ⟪x 4 - x 0, x 0 - x 2⟫ = -⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [show x 0 - x 2 = (x 4 - x 6) - (x 5 - x 0) by rw [← hE]; abel, inner_sub_right, o4]; ring
    rw [e1, e2] at r
    have kS : (oblX2 x 4 + oblX6 x 4) * ⟪x 4 - x 0, dwVB x⟫ = -⟪x 0 - x 2, x 0 - x 2⟫ * ((1 - oblX6 x 4) * ⟪x 4 - x 0, x 4 - x 0⟫ + oblX6 x 4 * ⟪x 4 - x 0, x 5 - x 0⟫) + (oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ * ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [r]; linear_combination (-⟪x 0 - x 2, x 0 - x 2⟫) * m
    have k2 : ⟪x 4 - x 0, x 4 - x 0⟫ * ((oblX2 x 4 + oblX6 x 4) * ⟪F.N 8, dwVB x⟫) = (-F.f 8 (x 0)) * ((oblX2 x 4 + oblX6 x 4) * ⟪x 4 - x 0, dwVB x⟫) := by
      rw [k, kS]; linear_combination ((oblX2 x 4 + oblX6 x 4) * ⟪x 1 - x 2, x 0 - x 2⟫ - ⟪x 0 - x 2, x 0 - x 2⟫ * oblX6 x 4) * hD
    have l : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ((oblX2 x 4 + oblX6 x 4) * ⟪F.N 8, dwVB x⟫) := mul_pos hQ4 (mul_pos hS0 n8)
    rw [k2] at l
    have l2 : 0 < (oblX2 x 4 + oblX6 x 4) * ⟪x 4 - x 0, dwVB x⟫ := pos_of_mul_pos_right l (neg_pos.2 f0).le
    have l3 := pos_of_mul_pos_right l2 hS0.le
    rw [inner_sub_left] at l3; linarith
  have n7 : 0 < ⟪F.N 7, dwVB x⟫ := by rw [dw8_nB]; exact hB7
  exact lexAny_of_view F ![.free, .nrm 0 true, .pair 0 2] ![dwVB x, 0, 0] (k := 4) (![0, 2, 3, 4] : ZMod 4 → Fin 7)
    {0, 1, 4, 5, 7, 8} {2, 3, 6}
    [(0, 0, .zero), (1, 0, .pos), (2, 0, .neg), (3, 0, .neg), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg),
      (7, 0, .pos), (8, 0, .pos)]
    ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩
    [[(0, 2, 0, .zero)], [(0, 4, 0, .neg)]] ⟨r02, r04⟩
    [] trivial [] trivial (by decide)

/-- **Mirror of view B: `(vB', N1, x 0 - x 6)`**, `vB' = |x 0 - x 6|² (x 1 - x 6) - ⟪x 1 - x 6, x 0 - x 6⟫ (x 0 - x 6)`
(`dw8_viewB` for `π24 x`; genleaves cell `F1 ∩ T06`, rim `0 5 3 6`), letters `DwB7s` (`236` up), `DwB6s` (`235` up). -/
theorem dw8_viewB_sym (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h46 : DwV46 x) (h52 : DwV52 x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (ha2 : 0 < ⟪x 1 - x 2, x 6 - x 2⟫)
    (hR5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) (hR4 : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hB7 : DwB7s F) (hB6 : DwB6s F) :
    Gen.LexAny F := by
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  have hB7' : DwB7 (Sym.sym24 F) := by
    unfold DwB7
    simp only [Sym.sym24_f_apply]
    simp only [Function.comp_apply, Sym.sig24_7, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2]
    exact hB7
  have hB8' : DwB8 (Sym.sym24 F) := by
    unfold DwB8
    simp only [Sym.sym24_f_apply]
    simp only [Function.comp_apply, Sym.sig24_8, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2]
    exact hB6
  refine Sym.lexAny_sym F (dw8_viewB (Sym.sym24 F) (by rw [o4, hw5]) (by rw [o5, hw4]) (s := t) (t := s) ht hs ht1
    (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hB7' hB8')
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd]; abel
  · simp only [DwV46, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_4, Sym.pi24_6]
    exact ⟨h52.2, h52.1⟩
  · simp only [DwV52, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_5, Sym.pi24_6]
    exact ⟨h46.2, h46.1⟩
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, hτ, neg_zero]
  · simpa only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6] using ha2
  · simpa only [Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6] using ha6
  · simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5] using hR4
  · simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5] using hR5

/-! ### The split of `DwRA45F` and the residue -/

/-- What view B and its mirror leave of the flat part: `DwRA45F` with neither letter pair. -/
def DwRA45G (F : S0xFac 9 s0x_S24 x) : Prop := DwRA45F F ∧ ¬ (DwB7 F ∧ DwB8 F) ∧ ¬ (DwB7s F ∧ DwB6s F)

/-- **`DwRA45F` splits**: view B, its mirror, or `DwRA45G`. -/
theorem dw8_ra45F (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hS : DwSpec x)
    (hτ : ⟪x 0 - x 1, x 2 - x 6⟫ = 0) (hR : DwRA45F F) : Gen.LexAny F ∨ DwRA45G F := by
  have ht1 := dw_t_lt_one F hs hd hw4 hw5 b2
  have hs1 := dw_s_lt_one F ht hd hw4 hw5 b1
  obtain ⟨a6, a2⟩ := dw4_angles F hw4 hw5 hS
  obtain ⟨h46, h52, hR5, hR4⟩ := hR.1
  by_cases hB : DwB7 F ∧ DwB8 F
  · exact Or.inl (dw8_viewB F hw4 hw5 hs ht hs1 hst hd h46 h52 hτ a6 a2 hR5 hR4 hB.1 hB.2)
  by_cases hB' : DwB7s F ∧ DwB6s F
  · exact Or.inl (dw8_viewB_sym F hw4 hw5 hs ht ht1 hst hd h46 h52 hτ a6 a2 hR5 hR4 hB'.1 hB'.2)
  exact Or.inr ⟨hR, hB, hB'⟩

/-- `Q45ResWQW` with its double-wall piece inside `DwRA45G`. -/
def Q45ResWQX (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWQW F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45G F)

/-- [OPEN] **The special piece with the double wall reduced to `DwRA45G`, Rupert form**: `OpenSpecialQW` with
`Q45ResWQX` in place of `Q45ResWQW` (equivalent: `openSpecialQX_iff_QW`). -/
def OpenSpecialQX : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWQX F → HoleFull x F → IsRupert (univ.image x)

/-- The double-wall piece of `Q45ResWQW` on the hole lies in `DwRA45G` (`dw8_ra45F`). -/
theorem dwRA45G_of_resQW {F : S0xFac 9 s0x_S24 x}
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (hr : Q45ResWQW F) (hF : HoleFull x F)
    (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) : DwRA45G F := by
  obtain ⟨⟨⟨⟨⟨hP, hQ⟩, hT⟩, -⟩, -⟩, hRF⟩ := hr
  obtain ⟨hS, -⟩ := hQ hw4 hw5
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := hP
  rcases dw8_ra45F F hw4 hw5 b1 b2 hs ht hst hd hS (hT hw4 hw5) (hRF hw4 hw5) with hL | h
  · exact (hF.1.2.2.2.1 hL).elim
  · exact h

/-- **On the hole, `Q45ResWQW ⊆ Q45ResWQX`**. -/
theorem q45ResWQX_of_QW {F : S0xFac 9 s0x_S24 x}
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) (hr : Q45ResWQW F) (hF : HoleFull x F) :
    Q45ResWQX F :=
  ⟨hr, dwRA45G_of_resQW b1 b2 hr hF⟩

/-- [PROVED] `OpenSpecialQX ↔ OpenSpecialQW` (`q45ResWQX_of_QW`). -/
theorem openSpecialQX_iff_QW : OpenSpecialQX ↔ OpenSpecialQW :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWQX_of_QW b1 b2 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialQX ↔ OpenSpecialQV`. -/
theorem openSpecialQX_iff_QV : OpenSpecialQX ↔ OpenSpecialQV :=
  openSpecialQX_iff_QW.trans openSpecialQW_iff_QV

/-- [PROVED] Generic + special (double wall reduced to `DwRA45G`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_QX (h1 : OpenOB1) (h2 : OpenSpecialQX) : Open24Rupert :=
  open24Rupert_of_split_QW h1 (openSpecialQX_iff_QW.1 h2)

/-- `Q45ResWR2W` with the double-wall piece inside `DwRA45G`. -/
def Q45ResWR2X (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2W F ∧ (oblX0 x 4 = 1 → oblX0 x 5 = 1 → DwRA45G F)

/-- [OPEN] **The off-`OB1` Prop after OSPEC24, 25, 26, 32 and 36**: `OpenSpecialR2W` with `Q45ResWR2X` in place of
`Q45ResWR2W` (equivalent: `openSpecialR2X_iff_R2W`). -/
def OpenSpecialR2X : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR2X F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR2X ↔ OpenSpecialR2W` (`dwRA45G_of_resQW` on the `Q45ResWQW` part). -/
theorem openSpecialR2X_iff_R2W : OpenSpecialR2X ↔ OpenSpecialR2W :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4
        ⟨hr, dwRA45G_of_resQW b1 b2 ⟨⟨⟨hr.1.1.1.1, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩ hF⟩ hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR2X → OpenSpecialQX`. -/
theorem openSpecialQX_of_R2X (h : OpenSpecialR2X) : OpenSpecialQX :=
  openSpecialQX_iff_QW.2 (openSpecialQW_of_R2W (openSpecialR2X_iff_R2W.1 h))

end DwB

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] `CellCoverEmpty L` and `OSpec.OpenSpecialQX` give `Stmt.Open24Rupert` (OSPEC36). -/
theorem open24Rupert_of_cellCoverEmpty_QX {L : List Cell24} (hN : CellCoverEmpty L) (hS : OSpec.OpenSpecialQX) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QW hN (OSpec.openSpecialQX_iff_QW.1 hS)

/-- [PROVED] Headline chain with `cells28` after OSPEC36. -/
theorem open24Rupert_of_cellCoverEmpty28_QX (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialQX) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty_QX hN hS

/-- [PROVED] The `E` cell chain with `OSpec.OpenSpecialQX`. -/
theorem open24Rupert_of_cellCoverEmptyE28_QX (hN : CellCoverEmptyE cells28) (hS : OSpec.OpenSpecialQX) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE28_QW hN (OSpec.openSpecialQX_iff_QW.1 hS)

/-- [PROVED] The `EP` cell chain with `OSpec.OpenSpecialQX`. -/
theorem open24Rupert_of_cellCoverEmptyEP28_QX (hN : CellCoverEmptyEP cells28) (hS : OSpec.OpenSpecialQX) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyEP28_QW hN (OSpec.openSpecialQX_iff_QW.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialQX`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_QX (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialQX) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_QW hN (OSpec.openSpecialQX_iff_QW.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialQX`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_QX (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialQX) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_QW hN (OSpec.openSpecialQX_iff_QW.1 hS)

/-- [PROVED] Headline chain with the combined off-`OB1` Prop (OSPEC24 + 25 + 26 + 32 + 36). -/
theorem open24Rupert_of_cellCoverEmpty28_R2X (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR2X) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R2W hN (OSpec.openSpecialR2X_iff_R2W.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR2X`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R2X (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR2X) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R2W hN (OSpec.openSpecialR2X_iff_R2W.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR2X`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R2X (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR2X) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R2W hN (OSpec.openSpecialR2X_iff_R2W.1 hS)

end Minimality.T24.Cell
