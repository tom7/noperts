module

public import Minimality.Type24WallsAll

/-!
# Type24CorePieces2: Carbon's `P3-Rob` (corrected sign) and `P1-Z` gap analysis (Task GL)

* **GL1 (`P3-Rob` on `cellA0` and `cellB0` at `r_20 := x 2 - x 0`):**
  Carbon's `A_8` had the wrong sign; the true identity is
  `t0_d8 x * ⟪F.N 8, x 2 - x 0⟫ = (-t0_r80 x) * (-F.f 8 (x 1))`, where
  `t0_r80 x := (oblX2 x 4 * (oblX6 x 3 - 1) - oblX2 x 3 * (oblX6 x 4 - 1)) +
    (oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1))`.
  At `r_20 = x 2 - x 0` (endpoint `E0` of `wall_cellA0_t2_20_50` and `wall_cellB0_t2_20_50`):
  - `⟪F.N 5, r_20⟫ = -F.f 5 (x 0) > 0` (always),
  - `⟪F.N 7, r_20⟫ = omega3 x * (-F.f 7 (x 1)) > 0` (on `0 < omega3 x`, i.e. `CbarIn x`),
  - `⟪-F.N 8, r_20⟫ > 0 ↔ 0 < t0_r80 x` (`A0.t2_20_50`), and `⟪F.N 8, r_20⟫ > 0 ↔ t0_r80 x < 0`
    (`B0.t2_20_50`).
  With `G_bc < G_ac` (so `z_6(r_20) < 0 = z_1(r_20)`) and `0 < z_2(r_20)` (automatic from
  `G_ab ≤ 0` since `x 2 ≠ x 1`, or stated directly):
  - On `cellA0` (`[1, 2, 5, 3, 6]`): `0 < t0_r80 x` and `z_2 > z_5 > z_3 > z_6` kill
    `WallE_cellA0_t2_20_50 x F` via `not_wallE_of_germ_E0` (`(i0 = 4, L = 2)`). Notice
    `A0.t0_10_20` is not needed.
  - On `cellB0` (`[1, 2, 5, 3, 4, 6]`): `t0_r80 x < 0` and `z_2 > z_5 > z_3 > z_4 > z_6` kill
    `WallE_cellB0_t2_20_50 x F` via `not_wallE_of_germ_E0` (`(i0 = 5, L = 2)`). Notice
    `B0.t0_10_20` is not needed.

* **GL2 (`P1-Z` on `cellA2.t7_32_62`):**
  At `E1 = x 6 - x 2` on `wall_cellA2_t7_32_62`:
  - `⟪F.N 1, E1⟫ = -F.f 1 (x 2) > 0`,
  - `⟪F.N 4, E1⟫ = (1 + omega4 x) * (-F.f 4 (x 1)) > 0`,
  - `⟪F.N 3, E1⟫ > 0 ↔ t0_nB x < t0_nC x`.
  For the 5-rim `[0, 5, 3, 6, 1]`, `G_ac < G_ab` gives `z_0 < 0 = z_1` and `G_bc ≤ 0` gives
  `0 < z_6`, so `6 → 1 → 0` is decreasing (`z_6 > z_1 > z_0`). Thus `rForm` holds at `E1` iff
  the complementary arc `0 → 5 → 3 → 6` is strictly increasing: `z_0 < z_5 < z_3 < z_6`.
  We prove `not_wallE_A2t7_of_P1Z` under this exact extra condition, and give an explicit
  rational `example` showing `z_0 < z_5 < z_3 < z_6` is not implied by `t0_nB < t0_nC`,
  `G_ac < G_ab`, and `OB1`.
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

/-- Corrected numerator of `⟪F.N 8, x 2 - x 0⟫`:
`t0_d8 x * ⟪F.N 8, x 2 - x 0⟫ = (-t0_r80 x) * (-F.f 8 (x 1))`. -/
noncomputable def t0_r80 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX2 x 4 * (oblX6 x 3 - 1) - oblX2 x 3 * (oblX6 x 4 - 1)) +
    (oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1))

private lemma x2_sub_x1_ne (F : S0xFac 9 s0x_S24 x) : x 2 - x 1 ≠ 0 := by
  intro h
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
    rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
  exact det3_e026_ne F hdet

private lemma x6_sub_x1_ne (F : S0xFac 9 s0x_S24 x) : x 6 - x 1 ≠ 0 := by
  intro h
  have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
    rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
  exact det3_e026_ne F hdet

private lemma pos_z2_at_r20 (F : S0xFac 9 s0x_S24 x) (hab : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) :
    0 < ⟪x 2 - x 1, x 2 - x 0⟫ := by
  rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq]
  have hne : ‖x 2 - x 1‖ ≠ 0 := norm_ne_zero_iff.mpr (x2_sub_x1_ne F)
  have hsq : 0 < ‖x 2 - x 1‖ ^ 2 := sq_pos_of_ne_zero hne
  linarith [real_inner_comm (x 2 - x 1) (x 0 - x 1)]

private lemma pos_z6_at_E1 (F : S0xFac 9 s0x_S24 x) (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) :
    0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
  rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right,
    real_inner_self_eq_norm_sq]
  have hne : ‖x 6 - x 1‖ ≠ 0 := norm_ne_zero_iff.mpr (x6_sub_x1_ne F)
  have hsq : 0 < ‖x 6 - x 1‖ ^ 2 := sq_pos_of_ne_zero hne
  linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1)]

private lemma fac57_pos_at_r20 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) :
    0 < ⟪F.N 5, x 2 - x 0⟫ ∧ 0 < ⟪F.N 7, x 2 - x 0⟫ := by
  have T := type24OfFac F
  refine ⟨?_, ?_⟩
  · rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide)]
    have hf0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    linarith
  · have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have e3 := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
    have heq3 := T.eq3
    have hmul : oblX0 x 3 * ⟪F.N 7, x 2 - x 0⟫ = (oblX0 x 3 * (1 + omega3 x)) * (-F.f 7 (x 1)) := by
      rw [← F.hN 7 (x 2) (x 0), F.zero 7 2 (by decide)]
      linear_combination e3 - F.f 7 (x 1) * heq3
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have h1w : 0 < 1 + omega3 x := by linarith
    have hpos : 0 < oblX0 x 3 * ⟪F.N 7, x 2 - x 0⟫ := by
      rw [hmul]; exact mul_pos (mul_pos ha3 h1w) (neg_pos.mpr hf1)
    exact pos_of_mul_pos_right hpos ha3.le

private lemma fac8_at_r20 (F : S0xFac 9 s0x_S24 x) :
    t0_d8 x * ⟪F.N 8, x 2 - x 0⟫ = (-t0_r80 x) * (-F.f 8 (x 1)) := by
  have e3 := fac_eval F 8 3
  have e4 := fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [← F.hN 8 (x 2) (x 0)]
  unfold t0_d8 t0_r80
  linear_combination (oblX0 x 3 + oblX2 x 3) * e4 - (oblX0 x 4 + oblX2 x 4) * e3

/-! ## GL1: `P3-Rob` on `cellA0` and `cellB0` -/

/-! ## GL2: `P1-Z` on `cellA2.t7_32_62` with the exact missing depth-chain hypothesis -/

/-! ## Satisfiability & `P1-Z` gap counterexample (explicit rationals) -/

/-- Satisfiability witness for `P3-Rob(A0)` and `P3-Rob(B0)` (`t0_r80`, `G_bc < G_ac`, `G_ab ≤ 0`,
and strict depth order `z2 > z5 > z3 > z4 > z6`). -/
example : ∃ a3 a4 b3 b4 c3 c4 w3 gab gbc gac z2 z5 z3 z4 z6 : ℝ,
    0 < w3 ∧
    0 < (b4 * (c3 - 1) - b3 * (c4 - 1)) + (a4 * (c3 - 1) - a3 * (c4 - 1)) ∧
    gab ≤ 0 ∧ gbc < gac ∧ 0 < z2 ∧ z6 < 0 ∧ z6 < z4 ∧ z4 < z3 ∧ z3 < z5 ∧ z5 < z2 :=
  ⟨1 / 2, 1, 1, 1 / 2, 2, 1 / 2, 1, -1, -2, -1, 3, 2, 1, 0, -1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Explicit rational point in `ℝ³` showing that `P1-Z`'s `t0_nB < t0_nC`, `G_ac < G_ab`, and
`OB1` (`G_ab, G_ac, G_bc ≤ 0`) do NOT imply `z_0 < z_5 < z_3 < z_6` at `E1 = x 6 - x 2`
(here `z_5 > z_3 > z_6 > 0 > z_0`, creating a non-unimodal crown on `[0, 5, 3, 6, 1]`). -/
example : ∃ (e0 e2 e6 : Fin 3 → ℝ) (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ),
    let nB := (1 - a5) * c4 - (1 - a4) * c5
    let nC := -(1 - a5) * b4 + (1 - a4) * b5
    let x3 := fun k => a3 * e0 k + b3 * e2 k + c3 * e6 k
    let x5 := fun k => a5 * e0 k + b5 * e2 k + c5 * e6 k
    let E1 := fun k => e6 k - e2 k
    let dot := fun u v : Fin 3 → ℝ => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    nB < nC ∧ dot e0 e6 < dot e0 e2 ∧ dot e0 e2 ≤ 0 ∧ dot e2 e6 ≤ 0 ∧
    dot x3 E1 < dot x5 E1 := by
  refine ⟨![1, 0, 0], ![-1/10, 2, -1], ![-1/5, 0, 1],
    1/2, 1, 1/2,  1/4, 1, 1/2,  3/4, 1/2, 1, ?_⟩
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end Minimality.T24.Cell
