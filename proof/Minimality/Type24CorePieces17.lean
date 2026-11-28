module

public import Minimality.Type24CorePieces16

/-!
# Type 24 Core Pieces 17 (Task HA)

Closes the remaining OB1 residue clusters:

- **HA1 (`cell046125.t3` apex `(a = 3, m = 5, σ = -1)` at `G_bc = 0`):**
  - `cell046125_rimSign`: `cellRimScalar cell046125 0 2 4 1 x = (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * det24 x`.
  - `dForm_046125_iff` and `dForm_046125_3_5_neg`: on `r046125 = ![0, 4, 6, 1, 2, 5]`,
    `dForm` for `(a = 3, m = 5, σ = -1)` holds iff `{0, 4, 6, 1} < 5 < 2`.
  - `hForm_046125_3_5_iff`: exact determinant characterization of `hForm` for `j ∈ {0, 1, 2}`
    (vertices `0, 4, 6`).
  - `not_wallE_046125_t3_30_50_of_apex_interior` and `not_wallE_046125_t3_40_50_of_apex_interior`,
    plus `AllWallE2S` projections `wallE_046125_t3_30_50_of_allWallE2S` and
    `wallE_046125_t3_40_50_of_allWallE2S`.
- **HA2 (Interior `A0.t2_20_50` and `B0.t2_20_50`):**
  - `t2W x l := (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)`.
  - `t2_20_50_fac57_pos`: under `0 < omega3 x` and `oblX0 x 5 ≤ 1`, `0 < ⟪F.N 5, t2W x l⟫`
    and `0 < ⟪F.N 7, t2W x l⟫` on all of `(0, 1)`.
  - `not_wallE_A0_t2_of_interior` / `not_wallE_B0_t2_of_interior` (both `rForm` and `ApexCert`)
    and `CoreWallE1` corollaries `not_coreWallE1_of_A0_t2_interior` /
    `not_coreWallE1_of_B0_t2_interior`.
- **HA3 (`B0.t3` apex germ):**
  - `dForm_B0_iff`: exact `dForm` depth characterization on `cellB0`.
  - `not_wallE_B0_t3_30_50_of_apex_E0`, `not_wallE_B0_t3_30_40_of_apex_E0`, and
    `not_coreWallE''_of_B0_t3_30_50_apex_E0` (the interior apex versions are in `Type24CorePieces18`).
- **HA4 (`R2b` for `A2.t0_02_12` without `G_bc = 0`):**
  - `not_wallE_A2_t0_of_R2b_neg_Gbc`: when `⟪x 2 - x 1, x 6 - x 1⟫ < 0` (`G_bc < 0`),
    `0 < omega4 x`, `t0_nB x ≤ 0`, `0 < t0_s8 x`, `G_ab < 0`, and `z_3(x 1 - x 2) < 0` close
    `WallE_cellA2_t0_02_12 x F` without `G_bc = 0`, `hac`, `hz50`, or `hne53` (via `i0 = 1, L = 2`
    if `z_5 < 0`, or `i0 = 2, L = 1` if `0 ≤ z_5`).
  - `not_wallE_A2_t0_of_R2b_le`: unified `G_bc ≤ 0` version combining `G_bc = 0` and `G_bc < 0`,
    plus `CoreWallE'` corollary `not_coreWallE'_of_R2b_A2_le`.
- Joint rational satisfiability examples for HA1, HA2, HA3, HA4.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-! ## HA1: `cell046125.t3` apex `(a = 3, m = 5, σ = -1)` and `AllWallE2S` projections -/

theorem cell046125_rimSign (F : S0xFac 9 s0x_S24 x) :
    cellRimScalar cell046125 0 2 4 1 x = -oblX2 x 4 * det24 x := by
  have T := type24OfFac F
  have hrep4 := T.rep 4
  have h4 : x 4 - x 0 =
      (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel,
      show x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) +
        oblX6 x 4 • (x 6 - x 1) by rw [hrep4]; abel]
    module
  have h6 : x 6 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) +
      (1 : ℝ) • (x 6 - x 1) := by
    module
  have h1 : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) +
      (0 : ℝ) • (x 6 - x 1) := by
    module
  have h4' : cell046125.r (0 + 1) = 4 := rfl
  have h6' : cell046125.r 2 = 6 := rfl
  have h0' : cell046125.r 0 = 0 := rfl
  have hU : (4 : Fin 9) ∉ cell046125.U := by decide
  simp only [cellRimScalar, hU, ↓reduceIte, h4', h6', h0']
  have hsplit : Split.det3 (x 4 - x 0) (x 6 - x 0) (x 1 - x 0) =
      Minimality.det3 (x 4 - x 0) (x 6 - x 0) (x 1 - x 0) := by
    simp [Split.det3, Minimality.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hfr := Minimality.T24.M4.det3_frame x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) (-1) 0 1 (-1) 0 0
  rw [← h4, ← h6, ← h1] at hfr
  rw [hsplit, hfr]
  ring

lemma dForm_046125_iff (a m : ZMod cell046125.k) (σ : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cell046125.k // j ≠ m},
        0 < ⟪dForm (fun i => x (cell046125.r i)) a m σ j, w⟫) ↔
      ∀ j : ZMod cell046125.k, j ≠ m →
        if (j - a - 1).val < (m - a - 1).val
        then 0 < σ * (⟪x (cell046125.r m), w⟫ - ⟪x (cell046125.r j), w⟫)
        else 0 < σ * (⟪x (cell046125.r j), w⟫ - ⟪x (cell046125.r m), w⟫) := by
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

/-- **HA1 (`dForm` for `(a = 3, m = 5, σ = -1)` on `cell046125`):**
`0 < ⟪dForm ..., w⟫` for all `j ≠ 5` iff `{0, 4, 6, 1} < 5 < 2` at `w`. -/
lemma dForm_046125_3_5_neg (w : ℝ³) :
    (∀ j : {j : ZMod cell046125.k // j ≠ 5},
        0 < ⟪dForm (fun i => x (cell046125.r i)) 3 5 (-1) j, w⟫) ↔
      ⟪x 0, w⟫ < ⟪x 5, w⟫ ∧ ⟪x 4, w⟫ < ⟪x 5, w⟫ ∧ ⟪x 6, w⟫ < ⟪x 5, w⟫ ∧
      ⟪x 1, w⟫ < ⟪x 5, w⟫ ∧ ⟪x 5, w⟫ < ⟪x 2, w⟫ := by
  rw [dForm_046125_iff]
  constructor
  · intro h
    have hj0 : ¬ (((0 : ZMod cell046125.k) - 3 - 1).val < ((5 : ZMod cell046125.k) - 3 - 1).val) := by decide
    have hj1 : ¬ (((1 : ZMod cell046125.k) - 3 - 1).val < ((5 : ZMod cell046125.k) - 3 - 1).val) := by decide
    have hj2 : ¬ (((2 : ZMod cell046125.k) - 3 - 1).val < ((5 : ZMod cell046125.k) - 3 - 1).val) := by decide
    have hj3 : ¬ (((3 : ZMod cell046125.k) - 3 - 1).val < ((5 : ZMod cell046125.k) - 3 - 1).val) := by decide
    have hj4 : (((4 : ZMod cell046125.k) - 3 - 1).val < ((5 : ZMod cell046125.k) - 3 - 1).val) := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 := h 0 (by decide)
      rw [if_neg hj0] at h0; change 0 < -1 * (⟪x 0, w⟫ - ⟪x 5, w⟫) at h0; linarith
    · have h1 := h 1 (by decide)
      rw [if_neg hj1] at h1; change 0 < -1 * (⟪x 4, w⟫ - ⟪x 5, w⟫) at h1; linarith
    · have h2 := h 2 (by decide)
      rw [if_neg hj2] at h2; change 0 < -1 * (⟪x 6, w⟫ - ⟪x 5, w⟫) at h2; linarith
    · have h3 := h 3 (by decide)
      rw [if_neg hj3] at h3; change 0 < -1 * (⟪x 1, w⟫ - ⟪x 5, w⟫) at h3; linarith
    · have h4 := h 4 (by decide)
      rw [if_pos hj4] at h4; change 0 < -1 * (⟪x 5, w⟫ - ⟪x 2, w⟫) at h4; linarith
  · rintro ⟨h05, h45, h65, h15, h52⟩ j hj
    fin_cases j <;> simp only [cell046125, r046125] <;>
      (split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < (-1) * (⟪x 0, w⟫ - ⟪x 5, w⟫); linarith
    · change 0 < (-1) * (⟪x 4, w⟫ - ⟪x 5, w⟫); linarith
    · change 0 < (-1) * (⟪x 6, w⟫ - ⟪x 5, w⟫); linarith
    · change 0 < (-1) * (⟪x 1, w⟫ - ⟪x 5, w⟫); linarith
    · change 0 < (-1) * (⟪x 5, w⟫ - ⟪x 2, w⟫); linarith
    · exact absurd rfl hj

/-- **HA1 (`hForm` for `(a = 3, m = 5)` on `cell046125`):**
`0 < ⟪hForm ..., s 3 5 j, w⟫` for all `j ≠ 3, 4, 5` iff
`0 < s * Split.det3 (x v - x 5) (x 2 - x 1) w` for `v ∈ {0, 4, 6}`. -/
lemma hForm_046125_3_5_iff (s : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cell046125.k // j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5},
        0 < ⟪hForm (fun i => x (cell046125.r i)) s 3 5 j, w⟫) ↔
      0 < s * Split.det3 (x 0 - x 5) (x 2 - x 1) w ∧
      0 < s * Split.det3 (x 4 - x 5) (x 2 - x 1) w ∧
      0 < s * Split.det3 (x 6 - x 5) (x 2 - x 1) w := by
  have hr4 : cell046125.r (3 + 1) = 2 := rfl
  have hr3 : cell046125.r 3 = 1 := rfl
  have hr5 : cell046125.r 5 = 5 := rfl
  have hr0 : cell046125.r 0 = 0 := rfl
  have hr1 : cell046125.r 1 = 4 := rfl
  have hr2 : cell046125.r 2 = 6 := rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h ⟨0, by decide, by decide, by decide⟩
      simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr4, hr3, hr5, hr0] at h0
      exact h0
    · have h1 := h ⟨1, by decide, by decide, by decide⟩
      simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr4, hr3, hr5, hr1] at h1
      exact h1
    · have h2 := h ⟨2, by decide, by decide, by decide⟩
      simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr4, hr3, hr5, hr2] at h2
      exact h2
  · rintro ⟨h0, h4, h6⟩ ⟨j, hj3, hj4, hj5⟩
    fin_cases j
    · simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr4, hr3, hr5, hr0]; exact h0
    · simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr4, hr3, hr5, hr1]; exact h4
    · simp only [hForm, real_inner_smul_left, ← Split.det3_eq_inner, hr4, hr3, hr5, hr2]; exact h6
    · exact absurd rfl hj3
    · exact absurd rfl hj4
    · exact absurd rfl hj5

/-- **HA1 (`cell046125.t3_30_50` interior apex `(3, 5, -1)`):**
at any interior point `w = (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)` (`0 < l < 1`) where
the three facet forms (`F.N 5, F.N 7, F.N 8`) are `> 0`, `{0, 4, 6, 1} < 5 < 2`, and the
three `hForm` determinants `(v ∈ {0, 4, 6})` are `> 0`, `WallE_cell046125_t3_30_50 x F` fails. -/
theorem not_wallE_046125_t3_30_50_of_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (hh0 : 0 < cellRimScalar cell046125 0 2 4 1 x *
      Split.det3 (x 0 - x 5) (x 2 - x 1) ((1 - l) • (x 3 - x 0) + l • (x 5 - x 0)))
    (hh4 : 0 < cellRimScalar cell046125 0 2 4 1 x *
      Split.det3 (x 4 - x 5) (x 2 - x 1) ((1 - l) • (x 3 - x 0) + l • (x 5 - x 0)))
    (hh6 : 0 < cellRimScalar cell046125 0 2 4 1 x *
      Split.det3 (x 6 - x 5) (x 2 - x 1) ((1 - l) • (x 3 - x 0) + l • (x 5 - x 0)))
    (h05 : ⟪x 0, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h45 : ⟪x 4, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h65 : ⟪x 6, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h15 : ⟪x 1, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫)
    (h52 : ⟪x 5, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 2, (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ WallE_cell046125_t3_30_50 x F := by
  set W := wall_cell046125_t3_30_50 F
  set w0 := (1 - l) • (x 3 - x 0) + l • (x 5 - x 0)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h5
    · exact h7
    · exact h8
  have hh := (hForm_046125_3_5_iff (cellRimScalar cell046125 0 2 4 1 x) w0).mpr ⟨hh0, hh4, hh6⟩
  have hd := (dForm_046125_3_5_neg w0).mpr ⟨h05, h45, h65, h15, h52⟩
  have hgerm : GermAtE0
      (Sum.elim W.fac (Sum.elim
        (hForm (fun i => x (cell046125.r i)) (cellRimScalar cell046125 0 2 4 1 x) 3 5)
        (dForm (fun i => x (cell046125.r i)) 3 5 (-1)))) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfac i), ?_⟩
    rw [germAtE0_elim_iff]
    exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
  have : NeZero cell046125.k := inferInstanceAs (NeZero 6)
  exact fun hW => hW.2 3 5 (-1) (by decide) (by decide) (Or.inr rfl)
    (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **HA1 (`cell046125.t3_40_50` interior apex `(3, 5, -1)`):** -/
theorem not_wallE_046125_t3_40_50_of_apex_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h6 : 0 < ⟪F.N 6, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h7 : 0 < ⟪F.N 7, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (hh0 : 0 < cellRimScalar cell046125 0 2 4 1 x *
      Split.det3 (x 0 - x 5) (x 2 - x 1) ((1 - l) • (x 4 - x 0) + l • (x 5 - x 0)))
    (hh4 : 0 < cellRimScalar cell046125 0 2 4 1 x *
      Split.det3 (x 4 - x 5) (x 2 - x 1) ((1 - l) • (x 4 - x 0) + l • (x 5 - x 0)))
    (hh6 : 0 < cellRimScalar cell046125 0 2 4 1 x *
      Split.det3 (x 6 - x 5) (x 2 - x 1) ((1 - l) • (x 4 - x 0) + l • (x 5 - x 0)))
    (h05 : ⟪x 0, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h45 : ⟪x 4, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h65 : ⟪x 6, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h15 : ⟪x 1, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫)
    (h52 : ⟪x 5, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫ <
           ⟪x 2, (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)⟫) :
    ¬ WallE_cell046125_t3_40_50 x F := by
  set W := wall_cell046125_t3_40_50 F
  set w0 := (1 - l) • (x 4 - x 0) + l • (x 5 - x 0)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  have hh := (hForm_046125_3_5_iff (cellRimScalar cell046125 0 2 4 1 x) w0).mpr ⟨hh0, hh4, hh6⟩
  have hd := (dForm_046125_3_5_neg w0).mpr ⟨h05, h45, h65, h15, h52⟩
  have hgerm : GermAtE0
      (Sum.elim W.fac (Sum.elim
        (hForm (fun i => x (cell046125.r i)) (cellRimScalar cell046125 0 2 4 1 x) 3 5)
        (dForm (fun i => x (cell046125.r i)) 3 5 (-1)))) w0 W.E1 := by
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfac i), ?_⟩
    rw [germAtE0_elim_iff]
    exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
  have : NeZero cell046125.k := inferInstanceAs (NeZero 6)
  exact fun hW => hW.2 3 5 (-1) (by decide) (by decide) (Or.inr rfl)
    (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **HA1 (`AllWallE2S` projection):** `AllWallE2S x F` projects to `WallE_cell046125_t3_30_50 x F`
and `WallE_cell046125_t3_40_50 x F` (without extending `CoreWallE4`). -/
theorem wallE_046125_t3_30_50_of_allWallE2S {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : WallE_cell046125_t3_30_50 x F := by
  have h1 : AllWallE x F := ((allWallE2S_iff x F).1 h).1.1
  exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem wallE_046125_t3_40_50_of_allWallE2S {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : WallE_cell046125_t3_40_50 x F := by
  have h1 : AllWallE x F := ((allWallE2S_iff x F).1 h).1.1
  exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## HA2: Interior versions of `A0.t2_20_50` and `B0.t2_20_50` -/

/-- Parametrization `w(l) = (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)` on `t2_20_50`. -/
noncomputable def t2W (x : Fin 7 → ℝ³) (l : ℝ) : ℝ³ :=
  (1 - l) • (x 2 - x 0) + l • (x 5 - x 0)

/-- Under `0 < omega3 x` and `oblX0 x 5 ≤ 1`, facets `5` and `7` are strictly positive on all of
the open segment `t2W x l` (`0 < l < 1`). -/
theorem t2_20_50_fac57_pos (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x)
    (ha5 : oblX0 x 5 ≤ 1) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    0 < ⟪F.N 5, t2W x l⟫ ∧ 0 < ⟪F.N 7, t2W x l⟫ := by
  have T := type24OfFac F
  have h50 : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
    rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 5 0 (by decide))
  have h70 : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [← F.hN 7 (x 2) (x 0), F.zero 7 2 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 7 0 (by decide))
  have h51 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫ := by
    have e5 := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
    rw [← F.hN 5 (x 5) (x 0), e5]
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    nlinarith
  have h71 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have e5 := fac_eval F 7 5
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
    have h701 : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
      linarith [f7_x0_eq F]
    have hmul : ⟪F.N 7, x 5 - x 0⟫ =
        (omega3 x * (1 - oblX0 x 5) + oblX2 x 5 + oblX6 x 5) * (-F.f 7 (x 1)) := by
      rw [← F.hN 7 (x 5) (x 0)]
      linear_combination e5 + (oblX0 x 5 - 1) * h701
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    rw [hmul]
    exact mul_pos (by nlinarith) (neg_pos.mpr hf1)
  refine ⟨?_, ?_⟩ <;> rw [t2W, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hl1) h50) (mul_nonneg hl0.le h51)
  · exact add_pos (mul_pos (sub_pos.mpr hl1) h70) (mul_pos hl0 h71)

/-- **HA2 (`A0.t2_20_50` interior `rForm` / `ApexCert`):**
at an interior point `t2W x l` (`0 < l < 1`) where `0 < ⟪F.N 5, t2W x l⟫`, `0 < ⟪F.N 7, t2W x l⟫`,
and `0 < ⟪-F.N 8, t2W x l⟫`, either an `rForm` order or an apex system on `cellA0` closes
`WallE_cellA0_t2_20_50 x F`. -/
theorem not_wallE_A0_t2_of_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, t2W x l⟫) (h7 : 0 < ⟪F.N 7, t2W x l⟫) (h8 : 0 < ⟪-F.N 8, t2W x l⟫)
    (hcert : (∃ (i0 : ZMod cellA0.k) (L : ℕ),
        ∀ j : ZMod cellA0.k,
          0 < ⟪rForm (fun i => x (cellA0.r i)) i0 L j, t2W x l⟫) ∨
      (∃ (a m : ZMod cellA0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m j, t2W x l⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellA0.r i)) a m σ j, t2W x l⟫))) :
    ¬ WallE_cellA0_t2_20_50 x F := by
  set W := wall_cellA0_t2_20_50 F
  set w0 := t2W x l
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h5
    · exact h7
    · exact h8
  have : NeZero cellA0.k := inferInstanceAs (NeZero 5)
  rcases hcert with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellA0.r i)) i0 L)) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
    exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)
  · have hgerm : GermAtE0
        (Sum.elim W.fac (Sum.elim
          (hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m)
          (dForm (fun i => x (cellA0.r i)) a m σ))) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      refine ⟨fun i => Or.inl (hfac i), ?_⟩
      rw [germAtE0_elim_iff]
      exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
    exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **HA2 (`B0.t2_20_50` interior `rForm` / `ApexCert`):** -/
theorem not_wallE_B0_t2_of_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, t2W x l⟫) (h7 : 0 < ⟪F.N 7, t2W x l⟫) (h8 : 0 < ⟪F.N 8, t2W x l⟫)
    (hcert : (∃ (i0 : ZMod cellB0.k) (L : ℕ),
        ∀ j : ZMod cellB0.k,
          0 < ⟪rForm (fun i => x (cellB0.r i)) i0 L j, t2W x l⟫) ∨
      (∃ (a m : ZMod cellB0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j, t2W x l⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, t2W x l⟫))) :
    ¬ WallE_cellB0_t2_20_50 x F := by
  set W := wall_cellB0_t2_20_50 F
  set w0 := t2W x l
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h5
    · exact h7
    · exact h8
  have : NeZero cellB0.k := inferInstanceAs (NeZero 6)
  rcases hcert with ⟨i0, L, hr⟩ | ⟨a, m, σ, hma, hma1, hσ, hh, hd⟩
  · have hgerm : GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellB0.r i)) i0 L)) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      exact ⟨fun i => Or.inl (hfac i), fun j => Or.inl (hr j)⟩
    exact fun hW => hW.1 i0 L (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)
  · have hgerm : GermAtE0
        (Sum.elim W.fac (Sum.elim
          (hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m)
          (dForm (fun i => x (cellB0.r i)) a m σ))) w0 W.E1 := by
      rw [germAtE0_elim_iff]
      refine ⟨fun i => Or.inl (hfac i), ?_⟩
      rw [germAtE0_elim_iff]
      exact ⟨fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩
    exact fun hW => hW.2 a m σ hma hma1 hσ (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1 hgerm)

/-- **HA2 (`CoreWallE1` corollaries):** -/
theorem not_coreWallE1_of_A0_t2_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, t2W x l⟫) (h7 : 0 < ⟪F.N 7, t2W x l⟫) (h8 : 0 < ⟪-F.N 8, t2W x l⟫)
    (hcert : (∃ (i0 : ZMod cellA0.k) (L : ℕ),
        ∀ j : ZMod cellA0.k,
          0 < ⟪rForm (fun i => x (cellA0.r i)) i0 L j, t2W x l⟫) ∨
      (∃ (a m : ZMod cellA0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellA0.r i)) (cellRimScalar cellA0 0 4 5 0 x) a m j, t2W x l⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellA0.r i)) a m σ j, t2W x l⟫))) :
    ¬ CoreWallE1 x F :=
  fun hC => not_wallE_A0_t2_of_interior F hl0 hl1 h5 h7 h8 hcert hC.2.2.2.2.2.1

theorem not_coreWallE1_of_B0_t2_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h5 : 0 < ⟪F.N 5, t2W x l⟫) (h7 : 0 < ⟪F.N 7, t2W x l⟫) (h8 : 0 < ⟪F.N 8, t2W x l⟫)
    (hcert : (∃ (i0 : ZMod cellB0.k) (L : ℕ),
        ∀ j : ZMod cellB0.k,
          0 < ⟪rForm (fun i => x (cellB0.r i)) i0 L j, t2W x l⟫) ∨
      (∃ (a m : ZMod cellB0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j, t2W x l⟫) ∧
        (∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, t2W x l⟫))) :
    ¬ CoreWallE1 x F :=
  fun hC => not_wallE_B0_t2_of_interior F hl0 hl1 h5 h7 h8 hcert hC.2.2.2.2.2.2.1

/-! ## HA3: `B0.t3` apex germ -/

lemma dForm_B0_iff (a m : ZMod cellB0.k) (σ : ℝ) (w : ℝ³) :
    (∀ j : {j : ZMod cellB0.k // j ≠ m},
        0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, w⟫) ↔
      ∀ j : ZMod cellB0.k, j ≠ m →
        if (j - a - 1).val < (m - a - 1).val
        then 0 < σ * (⟪x (cellB0.r m), w⟫ - ⟪x (cellB0.r j), w⟫)
        else 0 < σ * (⟪x (cellB0.r j), w⟫ - ⟪x (cellB0.r m), w⟫) := by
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

private lemma b0_t3_E0_fac57_pos (F : S0xFac 9 s0x_S24 x)
    (ha3 : oblX0 x 3 < 1) :
    0 < ⟪F.N 5, x 3 - x 0⟫ ∧ 0 < ⟪F.N 7, x 3 - x 0⟫ := by
  have h5 : 0 < ⟪F.N 5, x 3 - x 0⟫ := by
    have e3 := fac_eval F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3
    rw [← F.hN 5 (x 3) (x 0), e3]
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    nlinarith
  have h7 : 0 < ⟪F.N 7, x 3 - x 0⟫ := by
    have hf0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
    rw [← F.hN 7 (x 3) (x 0), F.zero 7 3 (by decide)]
    linarith
  exact ⟨h5, h7⟩

/-- **HA3 (`B0.t3_30_50` at `E0 = x 3 - x 0` via apex system):** -/
theorem not_wallE_B0_t3_30_50_of_apex_E0 (F : S0xFac 9 s0x_S24 x)
    (ha3 : oblX0 x 3 < 1) (h8 : 0 < ⟪F.N 8, x 3 - x 0⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      x 3 - x 0⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, x 3 - x 0⟫) :
    ¬ WallE_cellB0_t3_30_50 x F := by
  have ⟨h5, h7⟩ := b0_t3_E0_fac57_pos F ha3
  have hfac : GermAtE0 (wall_cellB0_t3_30_50 F).fac (wall_cellB0_t3_30_50 F).E0
      (wall_cellB0_t3_30_50 F).E1 := by
    intro i; fin_cases i
    · exact Or.inl h5
    · exact Or.inl h7
    · exact Or.inl h8
  exact not_wallE_of_germ_E0 F cellB0 (wall_cellB0_t3_30_50 F) _ hfac
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

/-- **HA3 (`B0.t3_30_40` at `E0 = x 3 - x 0` via apex system):** -/
theorem not_wallE_B0_t3_30_40_of_apex_E0 (F : S0xFac 9 s0x_S24 x)
    (ha3 : oblX0 x 3 < 1) (h6 : 0 < ⟪F.N 6, x 3 - x 0⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      x 3 - x 0⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, x 3 - x 0⟫) :
    ¬ WallE_cellB0_t3_30_40 x F := by
  have ⟨h5, h7⟩ := b0_t3_E0_fac57_pos F ha3
  have hfac : GermAtE0 (wall_cellB0_t3_30_40 F).fac (wall_cellB0_t3_30_40 F).E0
      (wall_cellB0_t3_30_40 F).E1 := by
    intro i; fin_cases i
    · exact Or.inl h5
    · exact Or.inl h6
    · exact Or.inl h7
  exact not_wallE_of_germ_E0 F cellB0 (wall_cellB0_t3_30_40 F) _ hfac
    (Or.inr ⟨a, m, σ, hma, hma1, hσ, fun j => Or.inl (hh j), fun j => Or.inl (hd j)⟩)

theorem not_coreWallE''_of_B0_t3_30_50_apex_E0 (F : S0xFac 9 s0x_S24 x)
    (ha3 : oblX0 x 3 < 1) (h8 : 0 < ⟪F.N 8, x 3 - x 0⟫)
    {a m : ZMod cellB0.k} (hma : m ≠ a) (hma1 : m ≠ a + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hh : ∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j,
      x 3 - x 0⟫)
    (hd : ∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, x 3 - x 0⟫) :
    ¬ CoreWallE'' x F :=
  fun hCW => not_wallE_B0_t3_30_50_of_apex_E0 F ha3 h8 hma hma1 hσ hh hd hCW.1.2.1

/-! ## HA4: `R2b` for `A2.t0_02_12` without `G_bc = 0` -/

/-- **HA4 (`A2.t0_02_12` interior `rForm` without `G_bc = 0`):**
at any interior point `w0 = (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)` (`0 < l < 1`) where
`0 < ⟪F.N 3, w0⟫`, `0 < ⟪F.N 4, w0⟫`, `0 < ⟪F.N 8, w0⟫`, `z_3(w0) < z_6(w0) < z_1(w0) < z_0(w0)`,
`z_5(w0) < z_0(w0)`, and `z_5(w0) ≠ z_3(w0)`, `WallE_cellA2_t0_02_12 x F` fails (via `i0 = 1, L = 4`
or `i0 = 2, L = 3`, without requiring `G_bc = 0`). -/
theorem not_wallE_A2_t0_of_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h3 : 0 < ⟪F.N 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h4 : 0 < ⟪F.N 4, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h36 : ⟪x 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 6, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h61 : ⟪x 6, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 1, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h10 : ⟪x 1, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 0, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h50 : ⟪x 5, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 0, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (hne53 : ⟪x 5, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ ≠
             ⟪x 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫) :
    ¬ WallE_cellA2_t0_02_12 x F := by
  set W := wall_cellA2_t0_02_12 F
  set w0 := (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)
  have hfac : ∀ i, 0 < ⟪W.fac i, w0⟫ := by
    intro i; fin_cases i
    · exact h3
    · exact h4
    · exact h8
  have : NeZero cellA2.k := inferInstanceAs (NeZero 5)
  have hgerm_14 : ∀ w0 : ℝ³,
      ⟪x 5, w0⟫ < ⟪x 3, w0⟫ → ⟪x 3, w0⟫ < ⟪x 6, w0⟫ → ⟪x 6, w0⟫ < ⟪x 1, w0⟫ →
      ⟪x 1, w0⟫ < ⟪x 0, w0⟫ → ⟪x 5, w0⟫ < ⟪x 0, w0⟫ →
      (∀ i, 0 < ⟪W.fac i, w0⟫) →
      GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellA2.r i)) 1 4)) w0 W.E1 := by
    intro w0 h53 h36 h61 h10 h50 hfw
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfw i), fun j => Or.inl ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < ⟪x 0 - x 5, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 3 - x 5, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 6 - x 3, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 1 - x 6, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 0 - x 1, w0⟫; rw [inner_sub_left]; linarith
  have hgerm_23 : ∀ w0 : ℝ³,
      ⟪x 3, w0⟫ < ⟪x 5, w0⟫ → ⟪x 3, w0⟫ < ⟪x 6, w0⟫ → ⟪x 6, w0⟫ < ⟪x 1, w0⟫ →
      ⟪x 1, w0⟫ < ⟪x 0, w0⟫ → ⟪x 5, w0⟫ < ⟪x 0, w0⟫ →
      (∀ i, 0 < ⟪W.fac i, w0⟫) →
      GermAtE0 (Sum.elim W.fac (rForm (fun i => x (cellA2.r i)) 2 3)) w0 W.E1 := by
    intro w0 h35 h36 h61 h10 h50 hfw
    rw [germAtE0_elim_iff]
    refine ⟨fun i => Or.inl (hfw i), fun j => Or.inl ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · change 0 < ⟪x 0 - x 5, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 5 - x 3, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 6 - x 3, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 1 - x 6, w0⟫; rw [inner_sub_left]; linarith
    · change 0 < ⟪x 0 - x 1, w0⟫; rw [inner_sub_left]; linarith
  rcases lt_or_gt_of_ne hne53 with h53 | h35
  · exact fun hW => hW.1 1 4 (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1
      (hgerm_14 w0 h53 (by linarith) h61 h10 h50 hfac))
  · exact fun hW => hW.1 2 3 (segLet_of_interior_rise _ W.E0 W.E1 hl0 hl1
      (hgerm_23 w0 h35 (by linarith) h61 h10 h50 hfac))

theorem not_coreWallE'_of_A2_t0_interior (F : S0xFac 9 s0x_S24 x) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1)
    (h3 : 0 < ⟪F.N 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h4 : 0 < ⟪F.N 4, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h8 : 0 < ⟪F.N 8, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h36 : ⟪x 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 6, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h61 : ⟪x 6, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 1, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h10 : ⟪x 1, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 0, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (h50 : ⟪x 5, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ <
           ⟪x 0, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫)
    (hne53 : ⟪x 5, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫ ≠
             ⟪x 3, (1 - l) • (x 0 - x 2) + l • (x 1 - x 2)⟫) :
    ¬ CoreWallE' x F :=
  fun hC => not_wallE_A2_t0_of_interior F hl0 hl1 h3 h4 h8 h36 h61 h10 h50 hne53 hC.1.2.2

/-! ## Joint rational satisfiability examples -/

/-- **HA4 joint rational satisfiability (`not_wallE_A2_t0_of_interior` with `G_bc < 0`):** -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ ⟪x 2 - x 1, x 6 - x 1⟫ < 0 ∧
      0 < ⟪F.N 3, (3/4 : ℝ) • (x 0 - x 2) + (1/4 : ℝ) • (x 1 - x 2)⟫ ∧
      0 < ⟪F.N 4, (3/4 : ℝ) • (x 0 - x 2) + (1/4 : ℝ) • (x 1 - x 2)⟫ ∧
      0 < ⟪F.N 8, (3/4 : ℝ) • (x 0 - x 2) + (1/4 : ℝ) • (x 1 - x 2)⟫ := by
  let x : Fin 7 → ℝ³ := ![
    !₂[1, 0, 0],
    !₂[0, 0, 0],
    !₂[-1/2, 1, 0],
    !₂[-1, 2, 1],
    !₂[3/4, 1/4, 1/2],
    !₂[-1/4, 5/4, 1/2],
    !₂[0, -1/2, 1]
  ]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -1],
    !₂[0, -1, -1/2],
    !₂[1, 3/2, -5/4],
    !₂[2, 2, 0],
    !₂[1, -1/2, 3/4],
    !₂[-1, -1/2, -1/4],
    !₂[2, 4, -3],
    !₂[-10, -4, -1],
    !₂[10, 4, 21]
  ]
  let c : Fin 9 → ℝ := ![0, 0, -1, -2, -1, 0, -3, -1, -19]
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
  have hdet : det24 x = 1 := by
    simp [det24, vol3, det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha3 : oblX0 x 3 = 1/4 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb3 : oblX2 x 3 = 5/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc3 : oblX6 x 3 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha4 : oblX0 x 4 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb4 : oblX2 x 4 = 1/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc4 : oblX6 x 4 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha5 : oblX0 x 5 = 1/2 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb5 : oblX2 x 5 = 3/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc5 : oblX6 x 5 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hw3 : omega3 x = 10 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 x = 1 := by simp [omega4, ha4, hb4, hc4]
  have hw5 : omega5 x = 2 := by simp [omega5, ha5, hb5, hc5]; norm_num
  have hC : CbarIn x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  have hbc : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 := by
    simp [x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hfac : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N →
      0 < ⟪F'.N 3, (3/4 : ℝ) • (x 0 - x 2) + (1/4 : ℝ) • (x 1 - x 2)⟫ ∧
      0 < ⟪F'.N 4, (3/4 : ℝ) • (x 0 - x 2) + (1/4 : ℝ) • (x 1 - x 2)⟫ ∧
      0 < ⟪F'.N 8, (3/4 : ℝ) • (x 0 - x 2) + (1/4 : ℝ) • (x 1 - x 2)⟫ := by
    intro F' hFN; rw [hFN]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [N, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  let F : S0xFac 9 s0x_S24 x :=
    { N := N, f := f, hN := hN, zero := hzero, neg := hneg }
  obtain ⟨hf3, hf4, hf8⟩ := hfac F rfl
  exact ⟨x, F, hC, hOB1, hbc, hf3, hf4, hf8⟩

/-- **HA3 joint rational satisfiability (`not_wallE_B0_t3_30_50_of_apex_E0`):** -/
example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 0 < omega3 x ∧ oblX0 x 3 < 1 ∧
      0 < ⟪F.N 8, x 3 - x 0⟫ := by
  let x : Fin 7 → ℝ³ := ![
    !₂[1, 0, 0],
    !₂[0, 0, 0],
    !₂[0, 1, 0],
    !₂[1/4, 5/2, 1],
    !₂[1, 1/2, 1/2],
    !₂[1/2, 3/2, 1/2],
    !₂[0, 0, 1]
  ]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -1],
    !₂[0, -1, 0],
    !₂[1, 1, -2],
    !₂[2, 1, -1],
    !₂[1, -1, 1],
    !₂[-1, 0, 0],
    !₂[2, 3, -5],
    !₂[-10, 1, 1],
    !₂[10, -1, 19]
  ]
  let c : Fin 9 → ℝ := ![0, 0, -1, -2, -1, 0, -3, -1, -19]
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
  have hdet : det24 x = 1 := by
    simp [det24, vol3, det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha3 : oblX0 x 3 = 1/4 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb3 : oblX2 x 3 = 5/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc3 : oblX6 x 3 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha4 : oblX0 x 4 = 1 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have hb4 : oblX2 x 4 = 1/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc4 : oblX6 x 4 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have ha5 : oblX0 x 5 = 1/2 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb5 : oblX2 x 5 = 3/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc5 : oblX6 x 5 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hw3 : omega3 x = 10 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 x = 1 := by simp [omega4, ha4, hb4, hc4]
  have hw5 : omega5 x = 2 := by simp [omega5, ha5, hb5, hc5]; norm_num
  have hC : CbarIn x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [x, PiLp.inner_apply, Fin.sum_univ_three]
  have hf8 : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N → 0 < ⟪F'.N 8, x 3 - x 0⟫ := by
    intro F' hFN; rw [hFN]
    simp [N, x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  let F : S0xFac 9 s0x_S24 x :=
    { N := N, f := f, hN := hN, zero := hzero, neg := hneg }
  exact ⟨x, F, hC, hOB1, hC.1, by rw [ha3]; norm_num, hf8 F rfl⟩

end Minimality.T24.Cell
