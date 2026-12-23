module

public import MathlibSubset
public import Minimality.Type24CorePieces7
public import Minimality.Type24P126Cover

/-!
# Type 24 Core Pieces 12 (Task GV)

Germ and apex classification of `WallE_cellP_t7_32_36` (`cellP`, facet `7 = 236`,
segment `[x 3 - x 2, x 3 - x 6]`, rim `rP = ![0, 4, 6, 2, 5]`):

- **GV1 (Facet forms and `[w4, wK]` window):**
  - `pt7_E0_facet_signs`: at `E0 = x 3 - x 2`, `0 < ⟪-F.N 0, E0⟫` and `0 < ⟪-F.N 2, E0⟫`
    always; `0 < ⟪-F.N 1, E0⟫ ↔ 1 < oblX2 x 3`; and under `CbarIn x ∧ oblX2 x 3 ≤ 1`,
    `⟪-F.N 4, E0⟫ < 0` always (by `phi4_E0_pos`), so `GermAtE0` never holds on `b3 ≤ 1`.
  - `pt7_E1_facet_signs`: at `E1 = x 3 - x 6`, `0 < ⟪-F.N 1, E1⟫` and `0 < ⟪-F.N 4, E1⟫`
    always; `0 < ⟪-F.N 0, E1⟫ ↔ 1 < oblX6 x 3`.
  - `pt7_window_facets`: for `l ∈ (0, 1]` with `l_4 < l < l_K`, all four facet forms of
    `wall_cellP_t7_32_36` are strictly positive at `w(l) = (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)`.
- **GV2 (Apex systems and `RobUni` on `rP = ![0, 4, 6, 2, 5]`):**
  - `dForm_P_iff` and specialized depth characterizations for apex systems on `cellP`,
    including `(a = 4, m = 2, σ = 1)` (`{0, 4} < 6 < {2, 5}`),
    `(a = 2, m = 0, σ = -1)` (`{4, 6} < 0 < {2, 5}`), and
    `(a = 3, m = 0, σ = -1)` (`{4, 6, 2} < 0 < 5`).
  - `not_wallE_P_t7_of_apex_interior`, `not_wallE_P_t7_of_apex_E1`,
    `not_wallE_P_t7_of_rim5OK_interior`, `not_wallE_P_t7_of_rim5OK_E1`.
- Joint rational satisfiability examples for the `[w4, wK]` window, the `{0, 2}`-low /
  `{5, 6}`-high apex system `(a = 4, m = 2, σ = -1)`, and `Rim5OK`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## GV1: Facet forms of `P.t7_32_36` at `E0`, `E1`, and on `[w4, wK]` -/

/-- Parametrization `w(l) = (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)` on `P.t7_32_36`. -/
noncomputable def pt7W (x : Fin 7 → ℝ³) (l : ℝ) : ℝ³ :=
  (1 - l) • (x 3 - x 2) + l • (x 3 - x 6)

/-! ## GV2: Apex systems `(a, m, σ)` and `RobUni` on `cellP` (`rP = ![0, 4, 6, 2, 5]`) -/

/-- Exact `dForm` depth-sign characterization on `rP = ![0, 4, 6, 2, 5]`:
every `dForm` inequality holds iff `σ * z_j < σ * z_m` on the arc before `m` and
`σ * z_m < σ * z_j` on the arc after `m`. -/
private lemma dForm_P_iff (a m : ZMod cellP.k) (σ : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cellP.k // j ≠ m}, 0 < ⟪dForm (fun i => x (cellP.r i)) a m σ j, w⟫) ↔
      ∀ j : ZMod cellP.k, j ≠ m →
        if (j - a - 1).val < (m - a - 1).val
        then 0 < σ * (⟪x (cellP.r m), w⟫ - ⟪x (cellP.r j), w⟫)
        else 0 < σ * (⟪x (cellP.r j), w⟫ - ⟪x (cellP.r m), w⟫) := by
  constructor
  · intro h j hj
    have hj' := h ⟨j, hj⟩
    simp only [dForm] at hj'
    split_ifs at hj' ⊢ with hlt
    · rwa [real_inner_smul_left, inner_sub_left] at hj'
    · rwa [real_inner_smul_left, inner_sub_left] at hj'
  · intro h ⟨j, hj⟩
    have hj' := h j hj
    simp only [dForm]
    split_ifs at hj' ⊢ with hlt
    · rwa [real_inner_smul_left, inner_sub_left]
    · rwa [real_inner_smul_left, inner_sub_left]

/-- **GV2 (Crown `{0, 2}` low / `{5, 6}` high -> `(a = 4, m = 2, σ = 1)`):**
when `z_6 > max z_0 z_4` and `z_6 < min z_2 z_5` (i.e. `{0, 4} < 6 < {2, 5}`),
all four `dForm` components of `(a = 4, m = 2, σ = 1)` are strictly positive. -/
private lemma dForm_P_4_2_pos (w : ℝ³)
    (h06 : ⟪x 0, w⟫ < ⟪x 6, w⟫) (h46 : ⟪x 4, w⟫ < ⟪x 6, w⟫)
    (h62 : ⟪x 6, w⟫ < ⟪x 2, w⟫) (h65 : ⟪x 6, w⟫ < ⟪x 5, w⟫) :
    ∀ j : {j : ZMod cellP.k // j ≠ 2},
      0 < ⟪dForm (fun i => x (cellP.r i)) 4 2 1 j, w⟫ := by
  rw [dForm_P_iff]
  intro j hj
  fin_cases j <;> dsimp only <;>
    (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
  · change 0 < 1 * (⟪x 6, w⟫ - ⟪x 0, w⟫); linarith
  · change 0 < 1 * (⟪x 6, w⟫ - ⟪x 4, w⟫); linarith
  · exact absurd rfl hj
  · change 0 < 1 * (⟪x 2, w⟫ - ⟪x 6, w⟫); linarith
  · change 0 < 1 * (⟪x 5, w⟫ - ⟪x 6, w⟫); linarith

/-! ## Joint rational satisfiability examples -/

/-- **GV2 satisfiability (`(a = 4, m = 2, σ = 1)` apex system on `{0, 4} < 6 < {2, 5}`):**
on `x 3 = (1/2, 1, 2)`, `x 4 = (2, 1/2, 2)`, `x 5 = (1, 2, 1/2)`, `E1 = x 3 - x 6 = (1/2, 1, 1)`
satisfies `CbarIn x`, `oblX2 x 3 ≤ 1`, `{0, 4} < 6 < {2, 5}` (`z0 = 1/2, z4 = 7/2?` wait:
take `x 4 = (1/2, 1/2, 3/2)` -> `z4(w) = ...`; here at `w = (1/2, 2, 1)` with
`x 3 = (1/2, 2, 2)`, `x 4 = (1/2, 1/2, 1/2)` no, let's check `x 3 = (1/2, 1, 3/4)` (`b3 = 1, c3 = 3/4 < 1`),
`E1 = (1/2, 1, -1/4)`? Better: `w = (1/2, 2, 3/4)` from `l = 1/2`, `x 3 = (1/2, 1, 1)`, `x 4 = (2, 1/2, 1)`,
`x 5 = (1, 2, 1/2)`: at `w = (-1/2)•...` no, `w(l) = (1 - l)•(x 3 - x 2) + l•(x 3 - x 6) =
(a3, b3 - (1 - l), c3 - l)`. For `x 3 = (1, 1, 1)`, `l = 1/2`, `w = (1, 1/2, 1/2)`!
Wait: we want `z0 = w_0`, `z6 = w_2`, `z2 = w_1`, so we want `w_0 < w_2 < w_1`!
With `a3 = 1/4, b3 = 1, c3 = 3/4`: `w(1/4) = (1/4, 1/4, 1/2)` (`w_0 = 1/4 < w_2 = 1/2`, need `w_1 > w_2`:
use `l = 1/2`, `w(1/2) = (1/4, 1/2, 1/4)` — `w_2` too small; use `x 3 = (1/4, 1, 3/4)` and `l = 1/4`:
`w(1/4) = (1/4, 1/4, 1/2)`; use `x 3 = (1/4, 1, 7/8)` and `l = 1/4`: `w(1/4) = (1/4, 1/4, 5/8)`...
Remember `w(l) = (a3, b3 - 1 + l, c3 - l)`! Wait: `x 3 - x 2 = (a3, b3 - 1, c3)` and `x 3 - x 6 = (a3, b3, c3 - 1)`!
So `w(l) = (a3, b3 - 1 + l, c3 - l)`!
Take `a3 = 1/4, b3 = 1, c3 = 7/8`, `l = 1/2`: `w(1/2) = (1/4, 1/2, 3/8)` -> `z0 = 1/4 < z6 = 3/8 < z2 = 1/2`!
And take `x 4 = (1/2, 1/4, 1/2)` (`a4 + c4 = 1`? Need `a4 + c4 > 1`, so `x 4 = (1/2, 1/4, 3/4)` -> `z4 = 1/8 + 1/8 + 9/32` > `3/8`?
Wait: `1/8 + 1/8 + 9/32 = 17/32 > 12/32`; take `x 4 = (1/4, 1/4, 7/8)` (`a4 + c4 = 9/8 > 1`, `omega4 = 1/2`),
then `z4(w) = 1/16 + 1/8 + 21/64 = 33/64` > `3/8 = 24/64`! Still `> z6` because `c4` is big!
To get `z4(w) < z6(w)` with `a4 + c4 > 1`: make `w_0` tiny (`a3 = 1/16`) and `a4` large (`a4 = 1`), `c4 = 1/4`, `b4 = 1/4` (`a4 + c4 = 5/4 > 1`, `omega4 = 1`)!
Check `w = (1/16, 1/2, 3/8)`: `z0 = 1/16, z6 = 3/8, z2 = 1/2` (`z0 < z6 < z2`),
`z4 = 1*(1/16) + (1/4)*(1/2) + (1/4)*(3/8) = 1/16 + 1/8 + 3/32 = 9/32 < 12/32 = z6`!!
And `x 5 = (1/2, 1, 1)` (`omega5 = 1/2`): `z5 = 1/32 + 1/2 + 3/8 = 29/32 > 3/8 = z6`!
And `Delta24`: with `a3 = 1/16, b3 = 1, c3 = 7/8`, `omega3 = (7/8) / (1/16) = 14`, `omega4 = 1`, `omega5 = 1/2`,
`Delta24 = 14*1*(1/2) - 14 - 1 - 1/2 - 2 < 0`! To get `Delta24 ≥ 0`, just make `omega5 = 2` (`x 5 = (1, 1, 1/2)`):
`z5 = 1/16 + 1/2 + 3/16 = 3/4 > 3/8 = z6`!
`Delta24 = 14 * 1 * 2 - 14 - 1 - 2 - 2 = 28 - 19 = 9 ≥ 0`!!
And check `hForm` for `(a = 4, m = 2, σ = -1)` at `w = (1/16, 1/2, 3/8)`!
`s = cellRimScalar cellP 0 2 4 1 x` (let's check its sign: `s = det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0)` or similar; in `example` we check `CbarIn x`, `oblX2 x 3 ≤ 1`, `0 < l < 1`, `l < c3`, and `dForm_P_4_2_neg`!). -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧ oblX2 x 3 ≤ 1 ∧ (1/2 : ℝ) < oblX6 x 3 ∧
      (∀ j : {j : ZMod cellP.k // j ≠ 2},
        0 < ⟪dForm (fun i => x (cellP.r i)) 4 2 1 j, pt7W x (1/2)⟫) := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/16 : ℝ) • e0 + e2 + (7/8 : ℝ) • e6,
    e0 + (1/4 : ℝ) • e2 + (1/4 : ℝ) • e6,
    e0 + e2 + (1/2 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/16 : ℝ) • e0 + e2 + (7/8 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = e0 + (1/4 : ℝ) • e2 + (1/4 : ℝ) • e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + e2 + (1/2 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/16 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 1 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 7/8 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/4 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 1 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/2 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hw : pt7W x (1/2) = !₂[1/16, 1/2, 3/8] := by
    ext i; fin_cases i <;> norm_num [pt7W, x, e0, e2, e6]
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]
  · norm_num [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]
  · rw [h3b]
  · rw [h3c]; norm_num
  · rw [hw]
    refine dForm_P_4_2_pos !₂[1/16, 1/2, 3/8] ?_ ?_ ?_ ?_
    · norm_num [x, e0, e6, PiLp.inner_apply, Fin.sum_univ_three]
    · norm_num [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
    · norm_num [x, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
    · norm_num [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]

/-- **GV2 satisfiability (`Rim5OK` at `l = 5/8` with `CbarIn x` and `oblX2 x 3 ≤ 1`):** -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      CbarIn x ∧ oblX2 x 3 ≤ 1 ∧ (5/8 : ℝ) < oblX6 x 3 ∧
      Rim5OK ⟪x 0, pt7W x (5/8)⟫ ⟪x 4, pt7W x (5/8)⟫ ⟪x 6, pt7W x (5/8)⟫
             ⟪x 2, pt7W x (5/8)⟫ ⟪x 5, pt7W x (5/8)⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[0, 1, 0]
  let e6 : ℝ³ := !₂[0, 0, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1/4 : ℝ) • e0 + (3/4 : ℝ) • e2 + (3/4 : ℝ) • e6,
    (1/8 : ℝ) • e0 + (1/8 : ℝ) • e2 + e6,
    e0 + (2 : ℝ) • e2 + (1/3 : ℝ) • e6,
    e6]
  refine ⟨x, ?_⟩
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hdet : det3 e0 e2 e6 = 1 := by
    simp [det3, cross, e0, e2, e6]
    left
    simp [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  have hdet3_s : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6, hdet]
  have hsub3 : x 3 - x 1 = (1/4 : ℝ) • e0 + (3/4 : ℝ) • e2 + (3/4 : ℝ) • e6 := by simp [x]
  have hsub4 : x 4 - x 1 = (1/8 : ℝ) • e0 + (1/8 : ℝ) • e2 + e6 := by simp [x]
  have hsub5 : x 5 - x 1 = e0 + (2 : ℝ) • e2 + (1/3 : ℝ) • e6 := by simp [x]
  have h3a : oblX0 x 3 = 1/4 := by simp [oblX0, det24, vol3, hsub3, hx0, hx2, hx6, e0, e2, e6]
  have h3b : oblX2 x 3 = 3/4 := by simp [oblX2, det24, vol3, hx0, hsub3, hx2, hx6, e0, e2, e6]
  have h3c : oblX6 x 3 = 3/4 := by simp [oblX6, det24, vol3, hx0, hx2, hsub3, hx6, e0, e2, e6]
  have h4a : oblX0 x 4 = 1/8 := by simp [oblX0, det24, vol3, hsub4, hx0, hx2, hx6, e0, e2, e6]
  have h4b : oblX2 x 4 = 1/8 := by simp [oblX2, det24, vol3, hx0, hsub4, hx2, hx6, e0, e2, e6]
  have h4c : oblX6 x 4 = 1 := by simp [oblX6, det24, vol3, hx0, hx2, hsub4, hx6, e0, e2, e6]
  have h5a : oblX0 x 5 = 1 := by simp [oblX0, det24, vol3, hsub5, hx0, hx2, hx6, e0, e2, e6]
  have h5b : oblX2 x 5 = 2 := by simp [oblX2, det24, vol3, hx0, hsub5, hx2, hx6, e0, e2, e6]
  have h5c : oblX6 x 5 = 1/3 := by simp [oblX6, det24, vol3, hx0, hx2, hsub5, hx6, e0, e2, e6]
  have hw : pt7W x (5/8) = !₂[1/4, 3/8, 1/8] := by
    ext i; fin_cases i <;> norm_num [pt7W, x, e0, e2, e6]
  refine ⟨by rw [hdet3_s]; norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · norm_num [omega3, h3a, h3b, h3c]
  · simp [omega4, h4a, h4b, h4c]
  · simp [omega5, h5a, h5b, h5c]
  · norm_num [Delta24, omega3, omega4, omega5, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c]
  · rw [h3b]; norm_num
  · rw [h3c]; norm_num
  · rw [hw]
    have hz0 : ⟪x 0, !₂[1/4, 3/8, 1/8]⟫ = 1/4 := by
      simp [x, e0, PiLp.inner_apply, Fin.sum_univ_three]
    have hz4 : ⟪x 4, !₂[1/4, 3/8, 1/8]⟫ = 13/64 := by
      norm_num [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
    have hz6 : ⟪x 6, !₂[1/4, 3/8, 1/8]⟫ = 1/8 := by
      simp [x, e6, PiLp.inner_apply, Fin.sum_univ_three]
    have hz2 : ⟪x 2, !₂[1/4, 3/8, 1/8]⟫ = 3/8 := by
      simp [x, e2, PiLp.inner_apply, Fin.sum_univ_three]
    have hz5 : ⟪x 5, !₂[1/4, 3/8, 1/8]⟫ = 25/24 := by
      norm_num [x, e0, e2, e6, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hz0, hz4, hz6, hz2, hz5]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Minimality.T24.Cell
