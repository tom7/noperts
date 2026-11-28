module

public import Minimality.Type24CorePieces4

/-!
# Type24CorePieces5: `P1-Z` tie completion and `R2b` (`cell01634` / `cellA2.t0`) (Task GO)

* **GO1 (`P1-Z` ties `z_5 = z_0` and `z_5 = z_3` at `E1 = x 6 - x 2`):**
  - `not_wallE_A2t7_of_P1Z_tie50`: when `z_5(E1) = z_0(E1)` on `P1-Z`, `e1_frontDiag_depth`
    automatically forces `z_0(E1) < z_3(E1)` (hence `z_5(E1) ≠ z_3(E1)`). Provided the
    tie is broken at `E0 = x 3 - x 2` (`⟪x 5 - x 0, E0⟫ ≠ 0`), `Germ-E1` on
    `wall_cellA2_t7_32_62` closes all subcases (`R1` / `R2` when `5 > 0` at `E0`,
    `R4` / `R6` when `0 > 5` at `E0`, with `z_3 = z_6` also broken at `E0`).
  - `not_wallE_A2t7_of_P1Z_tie53`: when `z_5(E1) = z_3(E1)` and `z_5(E1) ≠ z_0(E1)` on
    `P1-Z`, if `z_0(E1) < z_3(E1)` then `e1_frontDiag_depth` forces `z_6(E1) < z_3(E1)`.
    Provided `⟪x 5 - x 3, E0⟫ ≠ 0`, `Germ-E1` on `wall_cellA2_t7_32_62` closes all
    subcases (`R3` / `R2` when `z_0 < z_5`, `R5` / `R4` when `z_5 < z_0`).
  - `not_wallE_A2t7_of_P1Z_complete` and `not_coreWallE_of_P1Z_complete` combine
    `not_wallE_A2t7_of_P1Z_all` with the two tie lemmas under `P1-Z` plus Carbon's
    `GermLt` conditions `d_0(E1) ≠ 0 ∨ d_0(E0) ≠ 0` and `d_1(E1) ≠ 0 ∨ d_1(E0) ≠ 0`.
    An explicit rational `example` shows that `d_0(E1) = 0 ∧ d_0(E0) = 0` is satisfiable
    on `P1-Z`, so `GermLt` on `{d_0, d_1}` is genuinely required for `rForm` on `A2.t7_32_62`.

* **GO2 (`R2b-01634` and `R2b-A2` at `r_2 = x 1 - x 2`, and `CoreWallE'`):**
  - `CoreWallE1'`, `CoreWallE'`, `coreWallE'_of_allWallE2S`, `CoreCover'`,
    `cellCoverEmptyAll2T_of_coreCover'`, `openOB1_of_coreCover'` extend `CoreWallE` by
    `WallE_cell01634_t0_02_12` and `WallE_cellA2_t0_02_12`.
  - `not_wallE_01634_t0_of_R2b` (`0 < omega4 x`, `0 < t0_nB x`, `0 < t0_s8 x`,
    `G_ab < 0`, `G_bc = 0`, `G_ac < 0`, `z_3(r_2) < 0`, `z_4(r_2) < z_0(r_2)`,
    `z_3(r_2) ≠ z_4(r_2)`): certifies `¬ WallE_cell01634_t0_02_12 x F` (and `¬ CoreWallE' x F`)
    via `Germ-E1` at `r_2 = x 1 - x 2` (`i0 = 3, L = 2` or `i0 = 4, L = 1`).
  - `not_wallE_A2_t0_of_R2b` (`0 < omega4 x`, `t0_nB x ≤ 0`, `0 < t0_s8 x`,
    `G_ab < 0`, `G_bc = 0`, `G_ac < 0`, `z_3(r_2) < 0`, `z_5(r_2) < z_0(r_2)`,
    `z_5(r_2) ≠ z_3(r_2)`): certifies `¬ WallE_cellA2_t0_02_12 x F` (and `¬ CoreWallE' x F`)
    via `Germ-E1` at `r_2 = x 1 - x 2` (`i0 = 2, L = 3` or `i0 = 1, L = 3`).
  - Explicit rational `example`s verify satisfiability for `p_b4_inP4`, `p_b4_onDW`,
    and `p_b4_inP5a`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Shared `P1-Z` helpers for `wall_cellA2_t7_32_62` -/

private lemma x3_sub_x6_ne' (F : S0xFac 9 s0x_S24 x) : x 3 - x 6 ≠ 0 := by
  intro h
  have T := type24OfFac F
  have h3 := T.rep 3
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e := congrArg (fun w => det3 (w - x 1) (x 2 - x 1) (x 6 - x 1)) (sub_eq_zero.mp h)
  have e3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by rw [h3]; abel
  rw [e3] at e
  have hdet3 : det3 (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1)) (x 2 - x 1) (x 6 - x 1) =
      oblX0 x 3 * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet6 : det3 (x 6 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
    simp only [det3_expand]; ring
  rw [hdet3, hdet6] at e
  have hne := (mul_eq_zero.mp e).resolve_right (det3_e026_ne F)
  linarith

private lemma germ_fac_A2t7_E1' (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x) :
    GermAtE1 (wall_cellA2_t7_32_62 F).fac (wall_cellA2_t7_32_62 F).E0
      (wall_cellA2_t7_32_62 F).E1 := by
  have T := type24OfFac F
  set E1 := x 6 - x 2
  have h1 : 0 < ⟪F.N 1, E1⟫ := by
    rw [← F.hN 1 (x 6) (x 2), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have h3 : 0 < ⟪F.N 3, E1⟫ := by
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hmul : t0_Delta_bc x * ⟪F.N 3, E1⟫ = (t0_nC x - t0_nB x) * (-F.f 3 (x 1)) := by
      rw [← F.hN 3 (x 6) (x 2)]
      unfold t0_Delta_bc t0_nB t0_nC
      linear_combination (oblX6 x 4 + oblX2 x 4) * e5 - (oblX6 x 5 + oblX2 x 5) * e4
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hpos : 0 < t0_Delta_bc x * ⟪F.N 3, E1⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hDbc.le
  have h4 : 0 < ⟪F.N 4, E1⟫ := by
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have heq4 := T.eq4
    have hmul : oblX2 x 4 * ⟪F.N 4, E1⟫ = (oblX2 x 4 * (1 + omega4 x)) * (-F.f 4 (x 1)) := by
      rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
      linear_combination e4 - F.f 4 (x 1) * heq4
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have h1w : 0 < 1 + omega4 x := by linarith
    have hpos : 0 < oblX2 x 4 * ⟪F.N 4, E1⟫ := by
      rw [hmul]; exact mul_pos (mul_pos hb4 h1w) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos hb4.le
  intro i; fin_cases i
  · exact Or.inl h1
  · exact Or.inl h3
  · exact Or.inl h4

private lemma z0_neg_E1 (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫) :
    ⟪x 0 - x 1, x 6 - x 2⟫ < 0 := by
  rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]; linarith

private lemma z6_pos_E1 (F : S0xFac 9 s0x_S24 x) (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) :
    0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
  rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq]
  have hne : x 6 - x 1 ≠ 0 := by
    intro h
    have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
      rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
    exact det3_e026_ne F hdet
  have hsq : 0 < ‖x 6 - x 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1)]

/-! ## GO1: Breaking `z_5 = z_0` and `z_5 = z_3` on `P1-Z` -/

/-- **GO1 (`z_5 = z_0` tie on `P1-Z`):** when `z_5(E1) = z_0(E1)` on `P1-Z`, `e1_frontDiag_depth`
forces `z_0(E1) < z_3(E1)`. If `⟪x 5 - x 0, E0⟫ ≠ 0` (`E0 = x 3 - x 2`), `Germ-E1` on
`wall_cellA2_t7_32_62` closes all subcases (`R1` / `R2` or `R4` / `R6`, with `z_3 = z_6`
broken at `E0`). -/
theorem not_wallE_A2t7_of_P1Z_tie50 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (heq50 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫)
    (h50_E0 : ⟪x 5 - x 1, x 3 - x 2⟫ ≠ ⟪x 0 - x 1, x 3 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E0 := x 3 - x 2
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_E1 F hbc
  have h03 : ⟪x 0 - x 1, E1⟫ < ⟪x 3 - x 1, E1⟫ := by
    have hfd := e1_frontDiag_depth F hnBC.le
    have h06 : ⟪x 0 - x 1, E1⟫ < ⟪x 6 - x 1, E1⟫ := hz0.trans hz6
    have hmin : min ⟪x 5 - x 1, E1⟫ ⟪x 6 - x 1, E1⟫ = ⟪x 0 - x 1, E1⟫ := by
      rw [heq50]; exact min_eq_left h06.le
    rw [hmin] at hfd
    by_contra hle
    have : max ⟪x 0 - x 1, E1⟫ ⟪x 3 - x 1, E1⟫ = ⟪x 0 - x 1, E1⟫ :=
      max_eq_left (not_lt.mp hle)
    linarith
  have h50_E1 : ⟪x 5 - x 0, E1⟫ = 0 := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
  have h05_E1 : ⟪x 0 - x 5, E1⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, h50_E1, neg_zero]
  have hfac := germ_fac_A2t7_E1' F hω4 hnBC
  have h36_disj : 0 < ⟪x 6 - x 3, E1⟫ ∨ (⟪x 3 - x 6, E1⟫ = 0 ∧ 0 < ⟪x 3 - x 6, E0⟫) ∨
      0 < ⟪x 3 - x 6, E1⟫ := by
    rcases lt_trichotomy ⟪x 3 - x 1, E1⟫ ⟪x 6 - x 1, E1⟫ with h36 | h36 | h63
    · left; rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · right; left
      have he1 : ⟪x 3 - x 6, E1⟫ = 0 := by
        rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
      have he0 : 0 < ⟪x 3 - x 6, E0⟫ := by
        have hid : ⟪x 3 - x 6, E0⟫ - ⟪x 3 - x 6, E1⟫ = ⟪x 3 - x 6, x 3 - x 6⟫ := by
          rw [← inner_sub_right]; congr 1; dsimp only [E0, E1]; abel
        have hsq : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (x3_sub_x6_ne' F))
        linarith
      exact ⟨he1, he0⟩
    · right; right
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
  rcases lt_or_gt_of_ne h50_E0 with h50_neg | h50_pos
  · -- 0 > 5 at E0
    have h05_E0 : 0 < ⟪x 0 - x 5, E0⟫ := by
      rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    rcases h36_disj with h36 | ⟨h36_1, h36_0⟩ | h63
    · -- R4 (i0 = 1, L = 2)
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨1, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · right; exact ⟨h05_E1, h05_E0⟩
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · -- R6 (i0 = 1, L = 1) with j = 2 tie broken at E0
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨1, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · right; exact ⟨h05_E1, h05_E0⟩
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h36_1, h36_0⟩
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · -- R6 (i0 = 1, L = 1)
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨1, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · right; exact ⟨h05_E1, h05_E0⟩
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 3 - x 6, E1⟫; exact h63
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
  · -- 5 > 0 at E0
    have h50_E0' : 0 < ⟪x 5 - x 0, E0⟫ := by
      rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
    rcases h36_disj with h36 | ⟨h36_1, h36_0⟩ | h63
    · -- R1 (i0 = 0, L = 3)
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨0, 3, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · right; exact ⟨h50_E1, h50_E0'⟩
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · -- R2 (i0 = 0, L = 2) with j = 2 tie broken at E0
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨0, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · right; exact ⟨h50_E1, h50_E0'⟩
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h36_1, h36_0⟩
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · -- R2 (i0 = 0, L = 2)
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨0, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · right; exact ⟨h50_E1, h50_E0'⟩
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 3 - x 6, E1⟫; exact h63
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **GO1 (`z_5 = z_3` tie on `P1-Z`):** when `z_5(E1) = z_3(E1)` and `z_5(E1) ≠ z_0(E1)` on
`P1-Z`, if `z_0(E1) < z_5(E1)` then `e1_frontDiag_depth` forces `z_6(E1) < z_3(E1)`. Provided
`⟪x 5 - x 3, E0⟫ ≠ 0` (`E0 = x 3 - x 2`), `Germ-E1` on `wall_cellA2_t7_32_62` closes all
subcases (`R2` / `R3` or `R4` / `R5`). -/
theorem not_wallE_A2t7_of_P1Z_tie53 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hne50 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫)
    (heq53 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫)
    (h53_E0 : ⟪x 5 - x 1, x 3 - x 2⟫ ≠ ⟪x 3 - x 1, x 3 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  set E0 := x 3 - x 2
  set E1 := x 6 - x 2
  have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := z0_neg_E1 hacab
  have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := z6_pos_E1 F hbc
  have h53_E1 : ⟪x 5 - x 3, E1⟫ = 0 := by
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
  have h35_E1 : ⟪x 3 - x 5, E1⟫ = 0 := by
    rw [show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_left, h53_E1, neg_zero]
  have hfac := germ_fac_A2t7_E1' F hω4 hnBC
  rcases lt_or_gt_of_ne hne50 with h50 | h05
  · -- z_3 = z_5 < z_0 < 0 < z_6
    have h36 : 0 < ⟪x 6 - x 3, E1⟫ := by
      rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    rcases lt_or_gt_of_ne h53_E0 with h53_neg | h53_pos
    · -- R4 (i0 = 1, L = 2): 3 > 5 at E0
      have h35_E0 : 0 < ⟪x 3 - x 5, E0⟫ := by
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨1, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, E1⟫
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h35_E1, h35_E0⟩
      · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · -- R5 (i0 = 2, L = 1): 5 > 3 at E0
      have h53_E0' : 0 < ⟪x 5 - x 3, E0⟫ := by
        rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨2, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, E1⟫
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h53_E1, h53_E0'⟩
      · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
  · -- z_0 < z_3 = z_5; E1-FrontDiag forces z_6 < z_3
    have h63 : ⟪x 6 - x 1, E1⟫ < ⟪x 3 - x 1, E1⟫ := by
      have hfd := e1_frontDiag_depth F hnBC.le
      have hmax : max ⟪x 0 - x 1, E1⟫ ⟪x 3 - x 1, E1⟫ = ⟪x 3 - x 1, E1⟫ :=
        max_eq_right (by linarith)
      rw [hmax] at hfd
      by_contra hle
      have hmin : min ⟪x 5 - x 1, E1⟫ ⟪x 6 - x 1, E1⟫ = ⟪x 3 - x 1, E1⟫ := by
        rw [heq53]; exact min_eq_left (not_lt.mp hle)
      linarith
    have h36 : 0 < ⟪x 3 - x 6, E1⟫ := by
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    rcases lt_or_gt_of_ne h53_E0 with h53_neg | h53_pos
    · -- R2 (i0 = 0, L = 2): 3 > 5 at E0
      have h35_E0 : 0 < ⟪x 3 - x 5, E0⟫ := by
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨0, 2, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 5 - x 0, E1⟫
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h35_E1, h35_E0⟩
      · left; change 0 < ⟪x 3 - x 6, E1⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · -- R3 (i0 = 0, L = 1): 5 > 3 at E0
      have h53_E0' : 0 < ⟪x 5 - x 3, E0⟫ := by
        rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨0, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 5 - x 0, E1⟫
        rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h53_E1, h53_E0'⟩
      · left; change 0 < ⟪x 3 - x 6, E1⟫; exact h36
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith

/-- **GO1 (`not_wallE_A2t7_of_P1Z_complete`):** Complete `P1-Z` theorem on
`wall_cellA2_t7_32_62` under the `P1-Z` facet hypotheses plus Carbon's `GermLt`
conditions on `d_0 = z_5 - z_0` and `d_1 = z_3 - z_5`. -/
theorem not_wallE_A2t7_of_P1Z_complete (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (h50 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫ ∨
           ⟪x 5 - x 1, x 3 - x 2⟫ ≠ ⟪x 0 - x 1, x 3 - x 2⟫)
    (h53 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨
           ⟪x 5 - x 1, x 3 - x 2⟫ ≠ ⟪x 3 - x 1, x 3 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  by_cases heq50 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 0 - x 1, x 6 - x 2⟫
  · exact not_wallE_A2t7_of_P1Z_tie50 F hω4 hnBC hacab hbc heq50
      (h50.resolve_left (not_not.mpr heq50))
  · by_cases heq53 : ⟪x 5 - x 1, x 6 - x 2⟫ = ⟪x 3 - x 1, x 6 - x 2⟫
    · exact not_wallE_A2t7_of_P1Z_tie53 F hω4 hnBC hacab hbc heq50 heq53
        (h53.resolve_left (not_not.mpr heq53))
    · exact not_wallE_A2t7_of_P1Z_all F hω4 hnBC hacab hbc heq50 heq53

/-- **GO1 (`not_coreWallE_of_P1Z_complete`):** Complete `P1-Z` corollary on `CoreWallE`. -/
theorem not_coreWallE_of_P1Z_complete (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (h50 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫ ∨
           ⟪x 5 - x 1, x 3 - x 2⟫ ≠ ⟪x 0 - x 1, x 3 - x 2⟫)
    (h53 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫ ∨
           ⟪x 5 - x 1, x 3 - x 2⟫ ≠ ⟪x 3 - x 1, x 3 - x 2⟫) :
    ¬ CoreWallE x F :=
  fun hC => not_wallE_A2t7_of_P1Z_complete F hω4 hnBC hacab hbc h50 h53 hC.1.1

/-! ## GO2: `CoreWallE'` and Carbon's `R2b` (`cell01634.t0_02_12` and `cellA2.t0_02_12`) -/

/-- Extended 22-wall core on `(x, F)`: `CoreWallE1` plus `WallE_cell01634_t0_02_12` and
`WallE_cellA2_t0_02_12`. -/
def CoreWallE1' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1 x F ∧ WallE_cell01634_t0_02_12 x F ∧ WallE_cellA2_t0_02_12 x F

/-- Extended 44-item core on `(x, F)` and its `π_24` twin. -/
def CoreWallE' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  CoreWallE1' x F ∧ CoreWallE1' (x ∘ Sym.pi24) (Sym.sym24 F)

private lemma wallE_A2t0_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cellA2_t0_02_12 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma wallE_01634t0_of_allWallE {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE x F) : WallE_cell01634_t0_02_12 x F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Projection from the 1,023-wall `AllWallE2S` to `CoreWallE'`. -/
theorem coreWallE'_of_allWallE2S {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h : AllWallE2S x F) : CoreWallE' x F :=
  let h12 := (allWallE2S_iff x F).1 h
  let hc := coreWallE_of_allWallE2S h
  ⟨⟨hc.1, wallE_01634t0_of_allWallE h12.1.1, wallE_A2t0_of_allWallE h12.1.1⟩,
   ⟨hc.2, wallE_01634t0_of_allWallE h12.2.1, wallE_A2t0_of_allWallE h12.2.1⟩⟩

/-- Extended `[OPEN]` core cover using `CoreWallE'`. -/
def CoreCover' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → ¬ CoreWallE' x F

/-- `CoreCover'` implies `CellCoverEmptyAll2T`. -/
theorem cellCoverEmptyAll2T_of_coreCover' (h : CoreCover') : CellCoverEmptyAll2T :=
  fun x F hC hO hS => h x F hC hO (coreWallE'_of_allWallE2S hS)

/-- `CoreCover'` closes `OpenOB1`. -/
theorem openOB1_of_coreCover' (h : CoreCover') : OpenOB1 :=
  openOB1_of_cellCoverEmptyAll2T (cellCoverEmptyAll2T_of_coreCover' h)

private lemma germ_fac_01634_t0_at_E1 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnB : 0 < t0_nB x) (hs8 : 0 < t0_s8 x) :
    GermAtE1 (wall_cell01634_t0_02_12 F).fac (wall_cell01634_t0_02_12 F).E0
      (wall_cell01634_t0_02_12 F).E1 := by
  have T := type24OfFac F
  have h3 : 0 < ⟪-F.N 3, x 1 - x 2⟫ := by
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hmul : t0_Delta_bc x * ⟪-F.N 3, x 1 - x 2⟫ = t0_nB x * (-F.f 3 (x 1)) := by
      rw [inner_neg_left, ← F.hN 3 (x 1) (x 2)]
      unfold t0_Delta_bc t0_nB
      linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hpos : 0 < t0_Delta_bc x * ⟪-F.N 3, x 1 - x 2⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hDbc.le
  have h4 : 0 < ⟪F.N 4, x 1 - x 2⟫ := by
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have heq4 := T.eq4
    have hmul : oblX2 x 4 * ⟪F.N 4, x 1 - x 2⟫ = (oblX2 x 4 * omega4 x) * (-F.f 4 (x 1)) := by
      rw [← F.hN 4 (x 1) (x 2)]
      linear_combination e4 - F.f 4 (x 1) * heq4
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have hpos : 0 < oblX2 x 4 * ⟪F.N 4, x 1 - x 2⟫ := by
      rw [hmul]; exact mul_pos (mul_pos hb4 hω4) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos hb4.le
  have h8 : 0 < ⟪F.N 8, x 1 - x 2⟫ := by
    have hd8 : 0 < t0_d8 x := t0_d8_pos F
    have e3 := fac_eval F 8 3
    have e4 := fac_eval F 8 4
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
    have hmul : t0_d8 x * ⟪F.N 8, x 1 - x 2⟫ = t0_s8 x * (-F.f 8 (x 1)) := by
      rw [← F.hN 8 (x 1) (x 2)]
      unfold t0_d8 t0_s8
      linear_combination oblX0 x 4 * e3 - oblX0 x 3 * e4
    have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
    have hpos : 0 < t0_d8 x * ⟪F.N 8, x 1 - x 2⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hd8.le
  intro i; fin_cases i
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h8

/-- **GO2 (`R2b-01634`):** At `r_2 = x 1 - x 2`, under `0 < omega4 x`, `0 < t0_nB x`,
`0 < t0_s8 x`, `G_ab < 0`, `G_bc = 0`, `G_ac < 0`, `z_3(r_2) < 0`, `z_4(r_2) < z_0(r_2)`, and
`z_3(r_2) ≠ z_4(r_2)`, `WallE_cell01634_t0_02_12 x F` fails via `Germ-E1`. -/
theorem not_wallE_01634_t0_of_R2b (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnB : 0 < t0_nB x) (hs8 : 0 < t0_s8 x)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hac : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hz3 : ⟪x 3 - x 1, x 1 - x 2⟫ < 0)
    (hz40 : ⟪x 4 - x 1, x 1 - x 2⟫ < ⟪x 0 - x 1, x 1 - x 2⟫)
    (hne34 : ⟪x 3 - x 1, x 1 - x 2⟫ ≠ ⟪x 4 - x 1, x 1 - x 2⟫) :
    ¬ WallE_cell01634_t0_02_12 x F := by
  set E0 := x 0 - x 2
  set E1 := x 1 - x 2
  have hfac := germ_fac_01634_t0_at_E1 F hω4 hnB hs8
  have h01_E1 : 0 < ⟪x 0 - x 1, E1⟫ := by
    dsimp only [E1]; rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right]; linarith
  have h16_E1 : ⟪x 1 - x 6, E1⟫ = 0 := by
    dsimp only [E1]; rw [show x 1 - x 6 = -(x 6 - x 1) by abel,
      show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm]; exact hbc
  have h16_E0 : 0 < ⟪x 1 - x 6, E0⟫ := by
    dsimp only [E0]; rw [show x 1 - x 6 = -(x 6 - x 1) by abel,
      show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, inner_neg_left, inner_sub_right]
    linarith [real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  have h63_E1 : 0 < ⟪x 6 - x 3, E1⟫ := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]
    have h6_E1 : ⟪x 6 - x 1, E1⟫ = 0 := by
      dsimp only [E1]; rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right,
        real_inner_comm]; linarith
    linarith
  rcases lt_or_gt_of_ne hne34 with h34 | h43
  · -- i0 = 3, L = 2: 3 < 4 < 0 and 0 > 1 > 6 > 3
    refine not_wallE_of_germ_E1 F cell01634 (wall_cell01634_t0_02_12 F) _ hfac
      (Or.inl ⟨3, 2, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 0 - x 1, E1⟫; exact h01_E1
    · right; exact ⟨h16_E1, h16_E0⟩
    · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h63_E1
    · left; change 0 < ⟪x 4 - x 3, E1⟫
      rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 0 - x 4, E1⟫
      rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
  · -- i0 = 4, L = 1: 4 < 0 and 0 > 1 > 6 > 3 > 4
    refine not_wallE_of_germ_E1 F cell01634 (wall_cell01634_t0_02_12 F) _ hfac
      (Or.inl ⟨4, 1, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 0 - x 1, E1⟫; exact h01_E1
    · right; exact ⟨h16_E1, h16_E0⟩
    · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h63_E1
    · left; change 0 < ⟪x 3 - x 4, E1⟫
      rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 0 - x 4, E1⟫
      rw [show x 0 - x 4 = (x 0 - x 1) - (x 4 - x 1) by abel, inner_sub_left]; linarith

/-- **GO2 (`R2b-01634` on `CoreWallE'`):** corollary ruling out `CoreWallE'`. -/
theorem not_coreWallE'_of_R2b_01634 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnB : 0 < t0_nB x) (hs8 : 0 < t0_s8 x)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hac : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hz3 : ⟪x 3 - x 1, x 1 - x 2⟫ < 0)
    (hz40 : ⟪x 4 - x 1, x 1 - x 2⟫ < ⟪x 0 - x 1, x 1 - x 2⟫)
    (hne34 : ⟪x 3 - x 1, x 1 - x 2⟫ ≠ ⟪x 4 - x 1, x 1 - x 2⟫) :
    ¬ CoreWallE' x F :=
  fun hC => not_wallE_01634_t0_of_R2b F hω4 hnB hs8 hab hbc hac hz3 hz40 hne34 hC.1.2.1

private lemma germ_fac_A2_t0_at_E1 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnB : t0_nB x ≤ 0) (hs8 : 0 < t0_s8 x) :
    GermAtE1 (wall_cellA2_t0_02_12 F).fac (wall_cellA2_t0_02_12 F).E0
      (wall_cellA2_t0_02_12 F).E1 := by
  have T := type24OfFac F
  have h3 : 0 < ⟪F.N 3, x 1 - x 2⟫ ∨
      (⟪F.N 3, x 1 - x 2⟫ = 0 ∧ 0 < ⟪F.N 3, x 0 - x 2⟫) := by
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hmul : t0_Delta_bc x * ⟪F.N 3, x 1 - x 2⟫ = (-t0_nB x) * (-F.f 3 (x 1)) := by
      rw [← F.hN 3 (x 1) (x 2)]
      unfold t0_Delta_bc t0_nB
      linear_combination oblX6 x 4 * e5 - oblX6 x 5 * e4
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    rcases lt_or_eq_of_le hnB with hlt | heq
    · left
      have hpos : 0 < t0_Delta_bc x * ⟪F.N 3, x 1 - x 2⟫ := by rw [hmul]; nlinarith
      exact pos_of_mul_pos_right hpos hDbc.le
    · right
      have h0 : ⟪F.N 3, x 1 - x 2⟫ = 0 := by
        have hm : t0_Delta_bc x * ⟪F.N 3, x 1 - x 2⟫ = 0 := by rw [hmul, heq]; ring
        exact (mul_eq_zero.mp hm).resolve_left hDbc.ne'
      have he0 : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
        rw [← F.hN 3 (x 0) (x 2), F.zero 3 0 (by decide)]
        linarith [F.neg 3 2 (by decide)]
      exact ⟨h0, he0⟩
  have h4 : 0 < ⟪F.N 4, x 1 - x 2⟫ := by
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have heq4 := T.eq4
    have hmul : oblX2 x 4 * ⟪F.N 4, x 1 - x 2⟫ = (oblX2 x 4 * omega4 x) * (-F.f 4 (x 1)) := by
      rw [← F.hN 4 (x 1) (x 2)]
      linear_combination e4 - F.f 4 (x 1) * heq4
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have hpos : 0 < oblX2 x 4 * ⟪F.N 4, x 1 - x 2⟫ := by
      rw [hmul]; exact mul_pos (mul_pos hb4 hω4) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos hb4.le
  have h8 : 0 < ⟪F.N 8, x 1 - x 2⟫ := by
    have hd8 : 0 < t0_d8 x := t0_d8_pos F
    have e3 := fac_eval F 8 3
    have e4 := fac_eval F 8 4
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
    rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
    have hmul : t0_d8 x * ⟪F.N 8, x 1 - x 2⟫ = t0_s8 x * (-F.f 8 (x 1)) := by
      rw [← F.hN 8 (x 1) (x 2)]
      unfold t0_d8 t0_s8
      linear_combination oblX0 x 4 * e3 - oblX0 x 3 * e4
    have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
    have hpos : 0 < t0_d8 x * ⟪F.N 8, x 1 - x 2⟫ := by rw [hmul]; nlinarith
    exact pos_of_mul_pos_right hpos hd8.le
  intro i; fin_cases i
  · exact h3
  · exact Or.inl h4
  · exact Or.inl h8

/-- **GO2 (`R2b-A2`):** At `r_2 = x 1 - x 2`, under `0 < omega4 x`, `t0_nB x ≤ 0` (including
`t0_nB x = 0`), `0 < t0_s8 x`, `G_ab < 0`, `G_bc = 0`, `G_ac < 0`, `z_3(r_2) < 0`,
`z_5(r_2) < z_0(r_2)`, and `z_5(r_2) ≠ z_3(r_2)`, `WallE_cellA2_t0_02_12 x F` fails via `Germ-E1`. -/
theorem not_wallE_A2_t0_of_R2b (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnB : t0_nB x ≤ 0) (hs8 : 0 < t0_s8 x)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hac : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hz3 : ⟪x 3 - x 1, x 1 - x 2⟫ < 0)
    (hz50 : ⟪x 5 - x 1, x 1 - x 2⟫ < ⟪x 0 - x 1, x 1 - x 2⟫)
    (hne53 : ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) :
    ¬ WallE_cellA2_t0_02_12 x F := by
  set E0 := x 0 - x 2
  set E1 := x 1 - x 2
  have hfac := germ_fac_A2_t0_at_E1 F hω4 hnB hs8
  have h01_E1 : 0 < ⟪x 0 - x 1, E1⟫ := by
    dsimp only [E1]; rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right]; linarith
  have h16_E1 : ⟪x 1 - x 6, E1⟫ = 0 := by
    dsimp only [E1]; rw [show x 1 - x 6 = -(x 6 - x 1) by abel,
      show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm]; exact hbc
  have h16_E0 : 0 < ⟪x 1 - x 6, E0⟫ := by
    dsimp only [E0]; rw [show x 1 - x 6 = -(x 6 - x 1) by abel,
      show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, inner_neg_left, inner_sub_right]
    linarith [real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  have h63_E1 : 0 < ⟪x 6 - x 3, E1⟫ := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, inner_sub_left]
    have h6_E1 : ⟪x 6 - x 1, E1⟫ = 0 := by
      dsimp only [E1]; rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_right,
        real_inner_comm]; linarith
    linarith
  rcases lt_or_gt_of_ne hne53 with h53 | h35
  · -- i0 = 1, L = 4: 5 < 3 < 6 < 1 < 0 and 5 < 0
    refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t0_02_12 F) _ hfac
      (Or.inl ⟨1, 4, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 0 - x 5, E1⟫
      rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 3 - x 5, E1⟫
      rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h63_E1
    · right; exact ⟨h16_E1, h16_E0⟩
    · left; change 0 < ⟪x 0 - x 1, E1⟫; exact h01_E1
  · -- i0 = 2, L = 3: 3 < 6 < 1 < 0 and 3 < 5 < 0
    refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t0_02_12 F) _ hfac
      (Or.inl ⟨2, 3, fun j => ?_⟩)
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
    · left; change 0 < ⟪x 0 - x 5, E1⟫
      rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 5 - x 3, E1⟫
      rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
    · left; change 0 < ⟪x 6 - x 3, E1⟫; exact h63_E1
    · right; exact ⟨h16_E1, h16_E0⟩
    · left; change 0 < ⟪x 0 - x 1, E1⟫; exact h01_E1

/-- **GO2 (`R2b-A2` on `CoreWallE'`):** corollary ruling out `CoreWallE'`. -/
theorem not_coreWallE'_of_R2b_A2 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnB : t0_nB x ≤ 0) (hs8 : 0 < t0_s8 x)
    (hab : ⟪x 0 - x 1, x 2 - x 1⟫ < 0)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ = 0)
    (hac : ⟪x 0 - x 1, x 6 - x 1⟫ < 0)
    (hz3 : ⟪x 3 - x 1, x 1 - x 2⟫ < 0)
    (hz50 : ⟪x 5 - x 1, x 1 - x 2⟫ < ⟪x 0 - x 1, x 1 - x 2⟫)
    (hne53 : ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫) :
    ¬ CoreWallE' x F :=
  fun hC => not_wallE_A2_t0_of_R2b F hω4 hnB hs8 hab hbc hac hz3 hz50 hne53 hC.1.2.2

/-! ## Explicit rational satisfiability examples -/

/-- Satisfiability of `R2b-01634` (`p_b4_inP4` parameters with `G_bc = 0`, `G_ab < 0`, `G_ac < 0`):
`0 < t0_nB x`, `0 < t0_s8 x`, `z_3(r_2) < 0`, `z_4(r_2) < z_0(r_2)`, `z_3(r_2) ≠ z_4(r_2)`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      0 < t0_nB x ∧ 0 < t0_s8 x ∧
      ⟪x 0 - x 1, x 2 - x 1⟫ < 0 ∧
      ⟪x 2 - x 1, x 6 - x 1⟫ = 0 ∧
      ⟪x 0 - x 1, x 6 - x 1⟫ < 0 ∧
      ⟪x 3 - x 1, x 1 - x 2⟫ < 0 ∧
      ⟪x 4 - x 1, x 1 - x 2⟫ < ⟪x 0 - x 1, x 1 - x 2⟫ ∧
      ⟪x 3 - x 1, x 1 - x 2⟫ ≠ ⟪x 4 - x 1, x 1 - x 2⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[-1/10, 1, 0]
  let e6 : ℝ³ := !₂[-1/10, -1/100, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (9/10 : ℝ) • e0 + (7/5 : ℝ) • e2 + (7/5 : ℝ) • e6,
    (19/20 : ℝ) • e0 + (1/5 : ℝ) • e2 + (6/5 : ℝ) • e6,
    (19/20 : ℝ) • e0 + (6/5 : ℝ) • e2 + (1/5 : ℝ) • e6, e6]
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hx3 : x 3 - x 1 = (9/10 : ℝ) • e0 + (7/5 : ℝ) • e2 + (7/5 : ℝ) • e6 := by simp [x]
  have hx4 : x 4 - x 1 = (19/20 : ℝ) • e0 + (1/5 : ℝ) • e2 + (6/5 : ℝ) • e6 := by simp [x]
  have hx5 : x 5 - x 1 = (19/20 : ℝ) • e0 + (6/5 : ℝ) • e2 + (1/5 : ℝ) • e6 := by simp [x]
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6]; simp [det3_expand, e0, e2, e6]
  have hlin : ∀ v : Fin 7, ∀ a b c : ℝ, x v - x 1 = a • e0 + b • e2 + c • e6 →
      oblX0 x v = a ∧ oblX2 x v = b ∧ oblX6 x v = c := by
    intro v a b c hu
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [oblX0, oblX2, oblX6, det24, vol3, hx0, hx2, hx6, hu, e0, e2, e6,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num; try ring
  have h3 := hlin 3 (9/10) (7/5) (7/5) hx3
  have h4 := hlin 4 (19/20) (1/5) (6/5) hx4
  have h5 := hlin 5 (19/20) (6/5) (1/5) hx5
  refine ⟨x, by rw [hdet]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t0_nB; rw [h4.1, h4.2.2, h5.1, h5.2.2]; norm_num
  · unfold t0_s8; rw [h3.1, h3.2.2, h4.1, h4.2.2]; norm_num
  · rw [hx0, hx2]; simp [Fin.sum_univ_three, e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx2, hx6]; simp [Fin.sum_univ_three, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx0, hx6]; simp [Fin.sum_univ_three, e0, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx3, show x 1 - x 2 = -e2 by simp [x]]
    simp [Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx4, hx0, show x 1 - x 2 = -e2 by simp [x]]
    simp [Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx3, hx4, show x 1 - x 2 = -e2 by simp [x]]
    simp [Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num

/-- Satisfiability of `R2b-A2` at `t0_nB x = 0` (`p_b4_onDW` parameters with `a_3 = a_4 = a_5 = 1`):
`t0_nB x ≤ 0`, `0 < t0_s8 x`, `G_ab < 0`, `G_bc = 0`, `G_ac < 0`, `z_3(r_2) < 0`,
`z_5(r_2) < z_0(r_2)`, `z_5(r_2) ≠ z_3(r_2)`. -/
example :
    ∃ x : Fin 7 → ℝ³,
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 ∧
      t0_nB x ≤ 0 ∧ 0 < t0_s8 x ∧
      ⟪x 0 - x 1, x 2 - x 1⟫ < 0 ∧
      ⟪x 2 - x 1, x 6 - x 1⟫ = 0 ∧
      ⟪x 0 - x 1, x 6 - x 1⟫ < 0 ∧
      ⟪x 3 - x 1, x 1 - x 2⟫ < 0 ∧
      ⟪x 5 - x 1, x 1 - x 2⟫ < ⟪x 0 - x 1, x 1 - x 2⟫ ∧
      ⟪x 5 - x 1, x 1 - x 2⟫ ≠ ⟪x 3 - x 1, x 1 - x 2⟫ := by
  let e0 : ℝ³ := !₂[1, 0, 0]
  let e2 : ℝ³ := !₂[-1/10, 1, 0]
  let e6 : ℝ³ := !₂[-1/10, -1/100, 1]
  let x : Fin 7 → ℝ³ := ![e0, 0, e2,
    (1 : ℝ) • e0 + (7/5 : ℝ) • e2 + (7/5 : ℝ) • e6,
    (1 : ℝ) • e0 + (1/5 : ℝ) • e2 + (6/5 : ℝ) • e6,
    (1 : ℝ) • e0 + (6/5 : ℝ) • e2 + (1/5 : ℝ) • e6, e6]
  have hx0 : x 0 - x 1 = e0 := by simp [x]
  have hx2 : x 2 - x 1 = e2 := by simp [x]
  have hx6 : x 6 - x 1 = e6 := by simp [x]
  have hx3 : x 3 - x 1 = (1 : ℝ) • e0 + (7/5 : ℝ) • e2 + (7/5 : ℝ) • e6 := by simp [x]
  have hx4 : x 4 - x 1 = (1 : ℝ) • e0 + (1/5 : ℝ) • e2 + (6/5 : ℝ) • e6 := by simp [x]
  have hx5 : x 5 - x 1 = (1 : ℝ) • e0 + (6/5 : ℝ) • e2 + (1/5 : ℝ) • e6 := by simp [x]
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 1 := by
    rw [hx0, hx2, hx6]; simp [det3_expand, e0, e2, e6]
  have hlin : ∀ v : Fin 7, ∀ a b c : ℝ, x v - x 1 = a • e0 + b • e2 + c • e6 →
      oblX0 x v = a ∧ oblX2 x v = b ∧ oblX6 x v = c := by
    intro v a b c hu
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [oblX0, oblX2, oblX6, det24, vol3, hx0, hx2, hx6, hu, e0, e2, e6,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num; try ring
  have h3 := hlin 3 1 (7/5) (7/5) hx3
  have h4 := hlin 4 1 (1/5) (6/5) hx4
  have h5 := hlin 5 1 (6/5) (1/5) hx5
  refine ⟨x, by rw [hdet]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t0_nB; rw [h4.1, h4.2.2, h5.1, h5.2.2]; norm_num
  · unfold t0_s8; rw [h3.1, h3.2.2, h4.1, h4.2.2]; norm_num
  · rw [hx0, hx2]; simp [Fin.sum_univ_three, e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx2, hx6]; simp [Fin.sum_univ_three, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx0, hx6]; simp [Fin.sum_univ_three, e0, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx3, show x 1 - x 2 = -e2 by simp [x]]
    simp [Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx5, hx0, show x 1 - x 2 = -e2 by simp [x]]
    simp [Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num
  · rw [hx5, hx3, show x 1 - x 2 = -e2 by simp [x]]
    simp [Fin.sum_univ_three, e0, e2, e6, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; norm_num

end Minimality.T24.Cell
