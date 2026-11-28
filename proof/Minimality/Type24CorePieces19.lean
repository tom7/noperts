module

public import Minimality.Type24CorePieces18

/-!
# Type 24 Core Pieces 19 (Task HC)

Where the `P.t7_32_36` `(2, 6)` level chord `l_star` fails `h60` (`z_6 < z_0`) or `hQ` (`0 < Q2P`),
`WallE_cellB0_t2_20_50` takes over at an interior point `w = (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)`
(`0 < l < 1`, near `l ≈ 0.83..0.92`) via the apex system `(a = 0, m = 4, σ = -1)`
(base edge `1 -> 2`, apex `4`, sign `-1`):

- **HC1 (Mechanism and takeover lemmas):**
  - `cellB0_rimSign`: `cellRimScalar cellB0 0 5 5 0 x = -det24 x`.
  - `hForm_B0_0_4_at_seg`: at `w = (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)`, the three `hForm`
    letters (`j ∈ {2, 3, 5}`, vertices `5, 3, 6`) equal
    `((oblX6 x 4 - oblX6 x 5) + l * (oblX0 x 4 * oblX6 x 5 - oblX0 x 5 * oblX6 x 4)) * (det24 x)^2`,
    `((oblX6 x 4 - oblX6 x 3) + l * ((oblX6 x 3 - oblX6 x 4) * oblX0 x 5 - (oblX0 x 3 - oblX0 x 4) * oblX6 x 5)) * (det24 x)^2`,
    and `((oblX6 x 4 - 1) + l * ((1 - oblX6 x 4) * oblX0 x 5 + oblX0 x 4 * oblX6 x 5)) * (det24 x)^2`.
  - `dForm_B0_0_4_neg`: `dForm` for `(a = 0, m = 4, σ = -1)` at `w` holds iff
    `{1, 6} < 4 < {2, 3, 5}` at `w`.
  - `not_wallE_B0_t2_of_apex_m4` (and `not_coreWallE1_of_B0_t2_apex_m4`): for `0 < l < 1` with
    `0 < ⟪F.N 5, w⟫`, `0 < ⟪F.N 7, w⟫`, `0 < ⟪F.N 8, w⟫`, positive `hForm` coefficients, and
    `{1, 6} < 4 < {2, 3, 5}` at `w`, `WallE_cellB0_t2_20_50 x F` (and `CoreWallE1 x F`) fails.
  - `not_wallE_B0_t2_of_pt7_fail`: explicit takeover lemma when `h60` or `hQ` fails at `pt7W x l_star`.
- **HC2 (Exact verification on all 6 `ob1t1_open.lines` points + joint rational example):**
  - Explicit rational witness where `CbarIn x`, `H24K.SAT.OB1 x`, `oblX2 x 3 ≤ 1`,
    `oblX6 x 3 ≤ 1`, `h60` fails at `l_star = 37/50`, and all hypotheses of
    `not_wallE_B0_t2_of_pt7_fail` hold jointly at `l = 9/10`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## HC1: `B0.t2_20_50` apex `(a = 0, m = 4, σ = -1)` on `(E0, E1)` -/

theorem cellB0_rimSign :
    cellRimScalar cellB0 0 5 5 0 x = -det24 x := by
  have h0' : cellB0.r 0 = 1 := rfl
  have h1' : cellB0.r (0 + 1) = 2 := rfl
  have h5' : cellB0.r 5 = 6 := rfl
  have hU : (5 : Fin 9) ∈ cellB0.U := by decide
  simp only [cellRimScalar, hU, ↓reduceIte, h0', h1', h5']
  have hsplit : Split.det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) =
      Minimality.det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) := by
    simp [Split.det3, Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hfr := Minimality.T24.M4.det3_frame x 0 1 0 0 0 1 1 0 0
  simp only [zero_smul, one_smul, zero_add, add_zero] at hfr
  rw [hsplit, hfr]
  ring

theorem hForm_B0_0_4_at_seg (F : S0xFac 9 s0x_S24 x) (l : ℝ) :
    let w := (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)
    ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) 0 4
        ⟨2, by decide, by decide, by decide⟩, w⟫ =
      ((oblX6 x 4 - oblX6 x 5) + l * (oblX0 x 4 * oblX6 x 5 - oblX0 x 5 * oblX6 x 4)) *
        (det24 x) ^ 2 ∧
    ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) 0 4
        ⟨3, by decide, by decide, by decide⟩, w⟫ =
      ((oblX6 x 4 - oblX6 x 3) +
        l * ((oblX6 x 3 - oblX6 x 4) * oblX0 x 5 - (oblX0 x 3 - oblX0 x 4) * oblX6 x 5)) *
        (det24 x) ^ 2 ∧
    ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) 0 4
        ⟨5, by decide, by decide, by decide⟩, w⟫ =
      ((oblX6 x 4 - 1) + l * ((1 - oblX6 x 4) * oblX0 x 5 + oblX0 x 4 * oblX6 x 5)) *
        (det24 x) ^ 2 := by
  intro w
  have T := type24OfFac F
  have hs : cellRimScalar cellB0 0 5 5 0 x = -det24 x := cellB0_rimSign
  have hw : w = (l * oblX0 x 5 - 1) • (x 0 - x 1) +
      (1 - l + l * oblX2 x 5) • (x 2 - x 1) + (l * oblX6 x 5) • (x 6 - x 1) := by
    have r5 := T.rep 5
    have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    have h50 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    have h51 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) := by rw [r5]; abel
    dsimp [w]
    rw [h20, h50, h51]
    module
  have h21 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) +
      (0 : ℝ) • (x 6 - x 1) := by module
  have h54 : x 5 - x 4 =
      (oblX0 x 5 - oblX0 x 4) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 4) • (x 2 - x 1) +
        (oblX6 x 5 - oblX6 x 4) • (x 6 - x 1) := by
    have r5 := T.rep 5; have r4 := T.rep 4
    rw [show x 5 - x 4 = (x 5 - x 1) - (x 4 - x 1) by abel,
      show x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
        oblX6 x 5 • (x 6 - x 1) by rw [r5]; abel,
      show x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) by rw [r4]; abel]
    module
  have h34 : x 3 - x 4 =
      (oblX0 x 3 - oblX0 x 4) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 4) • (x 2 - x 1) +
        (oblX6 x 3 - oblX6 x 4) • (x 6 - x 1) := by
    have r3 := T.rep 3; have r4 := T.rep 4
    rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel,
      show x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
        oblX6 x 3 • (x 6 - x 1) by rw [r3]; abel,
      show x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) by rw [r4]; abel]
    module
  have h64 : x 6 - x 4 =
      (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) +
        (1 - oblX6 x 4) • (x 6 - x 1) := by
    have r4 := T.rep 4
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel,
      show x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) by rw [r4]; abel]
    module
  have hr0 : cellB0.r 0 = 1 := rfl
  have hr1 : cellB0.r (0 + 1) = 2 := rfl
  have hr2 : cellB0.r 2 = 5 := rfl
  have hr3 : cellB0.r 3 = 3 := rfl
  have hr4 : cellB0.r 4 = 4 := rfl
  have hr5 : cellB0.r 5 = 6 := rfl
  have hsplit : ∀ a b c : ℝ³, Split.det3 a b c = Minimality.det3 a b c := fun a b c => by
    simp [Split.det3, Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hs, hr0, hr1, hr2, hr4]
    rw [hsplit, h54, hw]
    nth_rw 2 [h21]
    rw [Minimality.T24.M4.det3_frame]
    ring
  · simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hs, hr0, hr1, hr3, hr4]
    rw [hsplit, h34, hw]
    nth_rw 2 [h21]
    rw [Minimality.T24.M4.det3_frame]
    ring
  · simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hs, hr0, hr1, hr5, hr4]
    rw [hsplit, h64, hw]
    nth_rw 2 [h21]
    rw [Minimality.T24.M4.det3_frame]
    ring

/-- **HC1 (`dForm` for `(a = 0, m = 4, σ = -1)` on `cellB0`):**
`0 < ⟪dForm ..., w⟫` for all `j ≠ 4` iff `{1, 6} < 4 < {2, 3, 5}` at `w`. -/
lemma dForm_B0_0_4_neg (w : ℝ³) :
    (∀ j : {j : ZMod cellB0.k // j ≠ 4},
        0 < ⟪dForm (fun i => x (cellB0.r i)) 0 4 (-1) j, w⟫) ↔
      ⟪x 1, w⟫ < ⟪x 4, w⟫ ∧ ⟪x 6, w⟫ < ⟪x 4, w⟫ ∧ ⟪x 4, w⟫ < ⟪x 2, w⟫ ∧
      ⟪x 4, w⟫ < ⟪x 3, w⟫ ∧ ⟪x 4, w⟫ < ⟪x 5, w⟫ := by
  rw [dForm_B0_iff]
  constructor
  · intro h
    have hj0 : ¬ (((0 : ZMod cellB0.k) - 0 - 1).val < ((4 : ZMod cellB0.k) - 0 - 1).val) := by decide
    have hj1 : (((1 : ZMod cellB0.k) - 0 - 1).val < ((4 : ZMod cellB0.k) - 0 - 1).val) := by decide
    have hj2 : (((2 : ZMod cellB0.k) - 0 - 1).val < ((4 : ZMod cellB0.k) - 0 - 1).val) := by decide
    have hj3 : (((3 : ZMod cellB0.k) - 0 - 1).val < ((4 : ZMod cellB0.k) - 0 - 1).val) := by decide
    have hj5 : ¬ (((5 : ZMod cellB0.k) - 0 - 1).val < ((4 : ZMod cellB0.k) - 0 - 1).val) := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 := h 0 (by decide)
      rw [if_neg hj0] at h0; change 0 < -1 * (⟪x 1, w⟫ - ⟪x 4, w⟫) at h0; linarith
    · have h5 := h 5 (by decide)
      rw [if_neg hj5] at h5; change 0 < -1 * (⟪x 6, w⟫ - ⟪x 4, w⟫) at h5; linarith
    · have h1 := h 1 (by decide)
      rw [if_pos hj1] at h1; change 0 < -1 * (⟪x 4, w⟫ - ⟪x 2, w⟫) at h1; linarith
    · have h3 := h 3 (by decide)
      rw [if_pos hj3] at h3; change 0 < -1 * (⟪x 4, w⟫ - ⟪x 3, w⟫) at h3; linarith
    · have h2 := h 2 (by decide)
      rw [if_pos hj2] at h2; change 0 < -1 * (⟪x 4, w⟫ - ⟪x 5, w⟫) at h2; linarith
  · rintro ⟨h14, h64, h42, h43, h45⟩ j hj
    fin_cases j <;> simp only [cellB0] <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < (-1) * (⟪x 1, w⟫ - ⟪x 4, w⟫); linarith
    · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 2, w⟫); linarith
    · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 5, w⟫); linarith
    · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 3, w⟫); linarith
    · exact absurd rfl hj
    · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 4, w⟫); linarith

/-- **HC1 (`B0.t2_20_50` on `(E0, E1)` via apex `(0, 4, -1)`):**
at `w = (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)` with `0 < l < 1`, positive facet forms `F.N 5, F.N 7, F.N 8`,
positive `hForm` coefficients, and `{1, 6} < 4 < {2, 3, 5}` at `w` close `WallE_cellB0_t2_20_50 x F`. -/
theorem not_wallE_B0_t2_of_apex_m4 (F : S0xFac 9 s0x_S24 x) (l : ℝ)
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (hc5 : 0 < (oblX6 x 4 - oblX6 x 5) + l * (oblX0 x 4 * oblX6 x 5 - oblX0 x 5 * oblX6 x 4))
    (hc3 : 0 < (oblX6 x 4 - oblX6 x 3) +
      l * ((oblX6 x 3 - oblX6 x 4) * oblX0 x 5 - (oblX0 x 3 - oblX0 x 4) * oblX6 x 5))
    (hc6 : 0 < (oblX6 x 4 - 1) + l * ((1 - oblX6 x 4) * oblX0 x 5 + oblX0 x 4 * oblX6 x 5))
    (h14 : ⟪x 1, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h64 : ⟪x 6, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h42 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 2, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h43 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 3, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h45 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 5, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ WallE_cellB0_t2_20_50 x F := by
  intro hW
  have T := type24OfFac F
  have hdet2 : 0 < (det24 x) ^ 2 := sq_pos_of_ne_zero T.det_ne
  have hseg := hW.2 0 4 (-1) (by decide) (by decide) (Or.inr rfl)
  apply hseg
  rw [segLet_iff]
  refine ⟨l, hl0, hl1, ?_⟩
  have he0 : (wall_cellB0_t2_20_50 F).E0 = x 2 - x 0 := rfl
  have he1 : (wall_cellB0_t2_20_50 F).E1 = x 5 - x 0 := rfl
  rw [he0, he1]
  have ⟨hh2, hh3, hh5⟩ := hForm_B0_0_4_at_seg F l
  have hd := (dForm_B0_0_4_neg ((1 - l) • (x 2 - x 0) + l • (x 5 - x 0))).mpr
    ⟨h14, h64, h42, h43, h45⟩
  rintro (i | (j | j))
  · fin_cases i
    · exact h5
    · exact h7
    · exact h8
  · obtain ⟨j, hj0, hj1, hj4⟩ := j
    fin_cases j
    · exact absurd rfl hj0
    · exact absurd rfl hj1
    · change 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) 0 4
        ⟨2, by decide, by decide, by decide⟩, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫
      rw [hh2]; exact mul_pos hc5 hdet2
    · change 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) 0 4
        ⟨3, by decide, by decide, by decide⟩, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫
      rw [hh3]; exact mul_pos hc3 hdet2
    · exact absurd rfl hj4
    · change 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) 0 4
        ⟨5, by decide, by decide, by decide⟩, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫
      rw [hh5]; exact mul_pos hc6 hdet2
  · exact hd j

theorem not_coreWallE1_of_B0_t2_apex_m4 (F : S0xFac 9 s0x_S24 x) (l : ℝ)
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (hc5 : 0 < (oblX6 x 4 - oblX6 x 5) + l * (oblX0 x 4 * oblX6 x 5 - oblX0 x 5 * oblX6 x 4))
    (hc3 : 0 < (oblX6 x 4 - oblX6 x 3) +
      l * ((oblX6 x 3 - oblX6 x 4) * oblX0 x 5 - (oblX0 x 3 - oblX0 x 4) * oblX6 x 5))
    (hc6 : 0 < (oblX6 x 4 - 1) + l * ((1 - oblX6 x 4) * oblX0 x 5 + oblX0 x 4 * oblX6 x 5))
    (h14 : ⟪x 1, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h64 : ⟪x 6, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h42 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 2, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h43 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 3, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h45 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 5, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ CoreWallE1 x F :=
  fun hC => not_wallE_B0_t2_of_apex_m4 F l hl0 hl1 h5 h7 h8 hc5 hc3 hc6 h14 h64 h42 h43 h45
    hC.2.2.2.2.2.2.1

/-- **HC1 takeover lemma (`P.t7` level-chord `h60`/`hQ` failure -> `B0.t2_20_50`):**
if `h60` (`z_6 < z_0`) or `hQ` (`0 < Q2P`) fails at `pt7W x l_star`, and the `B0.t2_20_50`
apex `(0, 4, -1)` conditions hold at `l ∈ (0, 1)`, then `WallE_cellB0_t2_20_50 x F` fails. -/
theorem not_wallE_B0_t2_of_pt7_fail (F : S0xFac 9 s0x_S24 x) (l_star l : ℝ)
    (_hfail : ¬ (⟪x 6, pt7W x l_star⟫ < ⟪x 0, pt7W x l_star⟫ ∧ 0 < Q2P x (pt7W x l_star)))
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (hc5 : 0 < (oblX6 x 4 - oblX6 x 5) + l * (oblX0 x 4 * oblX6 x 5 - oblX0 x 5 * oblX6 x 4))
    (hc3 : 0 < (oblX6 x 4 - oblX6 x 3) +
      l * ((oblX6 x 3 - oblX6 x 4) * oblX0 x 5 - (oblX0 x 3 - oblX0 x 4) * oblX6 x 5))
    (hc6 : 0 < (oblX6 x 4 - 1) + l * ((1 - oblX6 x 4) * oblX0 x 5 + oblX0 x 4 * oblX6 x 5))
    (h14 : ⟪x 1, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h64 : ⟪x 6, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h42 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 2, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h43 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 3, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫)
    (h45 : ⟪x 4, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫ <
      ⟪x 5, (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ WallE_cellB0_t2_20_50 x F :=
  not_wallE_B0_t2_of_apex_m4 F l hl0 hl1 h5 h7 h8 hc5 hc3 hc6 h14 h64 h42 h43 h45

/-! ## HC2: Joint rational satisfiability example for `not_wallE_B0_t2_of_pt7_fail` -/

/-- **HC2 joint rational satisfiability:**
all geometric hypotheses (`CbarIn x`, `H24K.SAT.OB1 x`, `oblX2 x 3 ≤ 1`, `oblX6 x 3 ≤ 1`),
`h60` failure at the `(2, 6)` level chord `l_star = 37/50` (`⟪x 0, pt7W x (37/50)⟫ < ⟪x 6, pt7W x (37/50)⟫`),
and all `B0.t2_20_50` apex `(0, 4, -1)` hypotheses of `not_wallE_B0_t2_of_pt7_fail`
hold jointly at `l = 9/10`. -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ oblX2 x 3 ≤ 1 ∧ oblX6 x 3 ≤ 1 ∧
      ⟪x 2, pt7W x (37/50)⟫ = ⟪x 6, pt7W x (37/50)⟫ ∧
      ⟪x 0, pt7W x (37/50)⟫ < ⟪x 6, pt7W x (37/50)⟫ ∧
      0 < ⟪F.N 5, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F.N 7, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < ⟪F.N 8, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      0 < (oblX6 x 4 - oblX6 x 5) +
        (9/10 : ℝ) * (oblX0 x 4 * oblX6 x 5 - oblX0 x 5 * oblX6 x 4) ∧
      0 < (oblX6 x 4 - oblX6 x 3) +
        (9/10 : ℝ) * ((oblX6 x 3 - oblX6 x 4) * oblX0 x 5 - (oblX0 x 3 - oblX0 x 4) * oblX6 x 5) ∧
      0 < (oblX6 x 4 - 1) + (9/10 : ℝ) * ((1 - oblX6 x 4) * oblX0 x 5 + oblX0 x 4 * oblX6 x 5) ∧
      ⟪x 1, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ <
        ⟪x 4, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      ⟪x 6, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ <
        ⟪x 4, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      ⟪x 4, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ <
        ⟪x 2, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      ⟪x 4, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ <
        ⟪x 3, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ ∧
      ⟪x 4, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ <
        ⟪x 5, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ := by
  let x : Fin 7 → ℝ³ := ![
    !₂[1/4, 0, 0],
    !₂[0, 0, 0],
    !₂[0, 1/2, 0],
    !₂[1/4, 9/20, 9/10],
    !₂[1/4, 1/20, 1],
    !₂[1/4, 1/2, 1/10],
    !₂[0, 0, 1]
  ]
  -- Dual basis: `s0 = (4, 0, 0)`, `s2 = (0, 2, 0)`, `s6 = (0, 0, 1)`.
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -1],
    !₂[0, -2, 0],
    !₂[4, 2, -10],
    !₂[4, 0, 0],
    !₂[4, -20, 1],
    !₂[-4, 0, 0],
    !₂[-1/20, 2, 1/8],
    !₂[-16/5, 2, 1],
    !₂[-1/20, 1/4, 1]
  ]
  let c : Fin 9 → ℝ := ![0, 0, -1, -1, -1, 0, -1, -1, -1]
  let f : Fin 9 → ℝ³ → ℝ := fun t p => ⟪N t, p⟫ + c t
  have hN : ∀ t p q, f t p - f t q = ⟪N t, p - q⟫ := fun t p q => by
    simp only [f, inner_sub_right]; ring
  have hzero : ∀ t v, v ∈ s0x_S24 t → f t (x v) = 0 := by
    intro t v hv
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [f, N, x, c, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hneg : ∀ t v, v ∉ s0x_S24 t → f t (x v) < 0 := by
    intro t v hv
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [f, N, x, c, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hdet : det24 x = 1/8 := by
    simp [det24, vol3, det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have ha3 : oblX0 x 3 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hb3 : oblX2 x 3 = 9/10 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc3 : oblX6 x 3 = 9/10 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have ha4 : oblX0 x 4 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hb4 : oblX2 x 4 = 1/10 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc4 : oblX6 x 4 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have ha5 : oblX0 x 5 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hb5 : oblX2 x 5 = 1 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hc5 : oblX6 x 5 = 1/10 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hw3 : omega3 x = 4/5 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 x = 10 := by simp [omega4, ha4, hb4, hc4]
  have hw5 : omega5 x = 10 := by simp [omega5, ha5, hb5, hc5]
  have hC : CbarIn x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [x, PiLp.inner_apply, Fin.sum_univ_three]
  let F : S0xFac 9 s0x_S24 x :=
    { N := N, f := f, hN := hN, zero := hzero, neg := hneg }
  have hF5 : 0 < ⟪F.N 5, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ := by
    change 0 < ⟪N 5, _⟫; simp [N, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hF7 : 0 < ⟪F.N 7, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ := by
    change 0 < ⟪N 7, _⟫; simp [N, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hF8 : 0 < ⟪F.N 8, (1 - (9/10 : ℝ)) • (x 2 - x 0) + (9/10 : ℝ) • (x 5 - x 0)⟫ := by
    change 0 < ⟪N 8, _⟫; simp [N, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  refine ⟨x, F, hC, hOB1, by rw [hb3]; norm_num, by rw [hc3]; norm_num,
    ?_, ?_, hF5, hF7, hF8,
    by rw [ha4, hc4, ha5, hc5]; norm_num,
    by rw [ha3, hc3, ha4, hc4, ha5, hc5]; norm_num,
    by rw [ha4, hc4, ha5, hc5]; norm_num,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [pt7W, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

end Minimality.T24.Cell
