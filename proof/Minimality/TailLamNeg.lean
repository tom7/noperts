import Minimality.EdgeOnFace
import Minimality.CornerEQCert
import Minimality.TailWire
import Minimality.MidQuad2
import Minimality.TailTieEO
import Minimality.TailTieEOFrame

/-!
# Type 24 Tail `Lam < 0`, Cell A: Edge-On Face Instance & One-Certificate Closure (HT157)

Formalizes `fable160_REPORT179.md` §1,3 (Goal 1: L2) and `fable160_REPORT180.md` §1,5 (Goal 2: L3):
* **Goal 1 (`eo_of_tail_lam_neg`, `eo_of_fac_tail_lam_neg`)**:
  Under `Facts Y s t`, `1 < t` (from `Tr046 > 0`), `g < 0`, `Lam < 0`, and `¬ IsRupert`,
  splitting on the 4 cases `(L1 ≥ 0 ∨ L1 < 0) × (TI > 0 ∨ TI ≤ 0)` using rays
  `{rho2, rR} × {rI, rII}` on `y1 = ![Y 0, Y 5, Y 3, Y 6]` and `y2 = ![Y 0, Y 4, Y 3, Y 6]`
  with `RimCell.isRupert_or_pair_eq_zero` (`σ = Y 0 - Y 6`) yields
  `EO4 : ⟪x 4 - x 0, x 0 - x 6⟫ = 0` and `EO5 : ⟪x 5 - x 0, x 0 - x 6⟫ = 0`.
* **Goal 2 (`tail_cellA_false_of_eo`)**:
  For cell A (`-g > 0`, `d0 > 0`, `-b2 > 0`), the three gap hypotheses
  `⟪x 2 - x 6, x 5 - x 3⟫ > 0`, `⟪x 4 - x 6, x 5 - x 3⟫ > 0`, `⟪x 3 - x 5, x 3 - x 2⟫ > 0`
  together with `EO4` and `EO5` yield `False` via the exact five-term identity of `REPORT180`.
-/

set_option autoImplicit false

namespace Minimality.TailLamNeg

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Frame
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.SAT

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma det3_eq_dot_cross3 (a b c : Fin 3 → ℝ) :
    (Matrix.of ![a, b, c]).det = (cross3 a b) ⬝ᵥ c := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, dotProduct, Fin.sum_univ_three, cross3]
  ring

private def y1Fun (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]
private def y2Fun (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 4, Y 3, Y 6]

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
private lemma fin7_cases (w : Fin 7) :
    w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by revert w; decide

private lemma hy1_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y1Fun Y) := by
  have hy00 : Y 0 0 = 1 := by rw [H.hY0]; simp
  have hy01 : Y 0 1 = 0 := by rw [H.hY0]; simp
  have hy60 : Y 6 0 = 0 := by rw [H.hY6]; simp
  have hy61 : Y 6 1 = 0 := by rw [H.hY6]; simp
  intro i j hij
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
    dsimp [y1Fun] at hij <;> (try simp at hij ⊢)
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p51])
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p31])
  · exact absurd (congrFun hij 0) (by linarith [hy00, hy60])
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p51])
  · have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det = 0 := by
      rw [hij]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    linarith [H.f6]
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p51])
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p31])
  · have h : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det = 0 := by
      rw [hij]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    linarith [H.f6]
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p31])
  · exact absurd (congrFun hij 0) (by linarith [hy00, hy60])
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p51])
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p31])

private lemma hy2_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y2Fun Y) := by
  have hy00 : Y 0 0 = 1 := by rw [H.hY0]; simp
  have hy01 : Y 0 1 = 0 := by rw [H.hY0]; simp
  have hy60 : Y 6 0 = 0 := by rw [H.hY6]; simp
  have hy61 : Y 6 1 = 0 := by rw [H.hY6]; simp
  intro i j hij
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
    dsimp [y2Fun] at hij <;> (try simp at hij ⊢)
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p41])
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p31])
  · exact absurd (congrFun hij 0) (by linarith [hy00, hy60])
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p41])
  · have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det = 0 := by
      rw [hij]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    linarith [H.b3]
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p41])
  · exact absurd (congrFun hij 1) (by linarith [hy01, H.p31])
  · have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det = 0 := by
      rw [hij]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    linarith [H.b3]
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p31])
  · exact absurd (congrFun hij 0) (by linarith [hy00, hy60])
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p41])
  · exact absurd (congrFun hij 1) (by linarith [hy61, H.p31])

private lemma conv_y1_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 0 - Y 6 ∈ closure (convSet (y1Fun Y)) := by
  let y1 := y1Fun Y
  let σ : Fin 3 → ℝ := Y 0 - Y 6
  let d : Fin 3 → ℝ := Y 4 - Y 0
  have hmem : ∀ ε : ℝ, 0 < ε → ε < s / (|t - 1| + 1) → σ + ε • d ∈ convSet y1 := by
    intro ε hε hε_ub i
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide]
      dsimp [y1, y1Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, (Y 0 - Y 6) + ε • (Y 4 - Y 0)]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        rw [H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      rw [heq]; exact mul_pos H.hs H.a6
    · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide]
      dsimp [y1, y1Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, (Y 0 - Y 6) + ε • (Y 4 - Y 0)]).det =
          (s + (t - 1) * ε) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        rw [h35, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      have hpos : 0 < s + (t - 1) * ε := by
        have hbd : -(t - 1) * ε < s := by
          have h1 : -(t - 1) * ε ≤ |t - 1| * ε :=
            mul_le_mul_of_nonneg_right (neg_le_abs (t - 1)) hε.le
          have h2 : |t - 1| * ε < (|t - 1| + 1) * ε := by nlinarith
          have h3 : (|t - 1| + 1) * ε < s := by
            have hp : 0 < |t - 1| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
            calc (|t - 1| + 1) * ε < (|t - 1| + 1) * (s / (|t - 1| + 1)) :=
                  mul_lt_mul_of_pos_left hε_ub hp
              _ = s := mul_div_cancel₀ s hp.ne'
          linarith
        linarith
      rw [heq]; exact mul_pos hpos H.a6
    · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide]
      dsimp [y1, y1Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, (Y 0 - Y 6) + ε • (Y 4 - Y 0)]).det =
          (ε * t) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
        rw [h63, h03, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.neg_apply, smul_eq_mul]; ring
      rw [heq]; exact mul_pos (mul_pos hε H.ht) H.a6
    · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide]
      dsimp [y1, y1Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, (Y 0 - Y 6) + ε • (Y 4 - Y 0)]).det =
          ε * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      rw [heq]; exact mul_pos hε H.a6
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let ε : ℝ := min (δ / (2 * (‖d‖ + 1))) (s / (2 * (|t - 1| + 1)))
  have hε : 0 < ε := lt_min
    (div_pos hδ (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (norm_nonneg d) one_pos)))
    (div_pos H.hs (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)))
  have hε_ub : ε < s / (|t - 1| + 1) := by
    calc ε ≤ s / (2 * (|t - 1| + 1)) := min_le_right _ _
      _ < s / (|t - 1| + 1) := by
          have hp : 0 < |t - 1| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
          have : s / (2 * (|t - 1| + 1)) = (s / (|t - 1| + 1)) / 2 := by field_simp
          rw [this]; exact half_lt_self (div_pos H.hs hp)
  have hε_δ : ε ≤ δ / (2 * (‖d‖ + 1)) := min_le_left _ _
  refine ⟨σ + ε • d, hmem ε hε hε_ub, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
  calc ε * ‖d‖ ≤ (δ / (2 * (‖d‖ + 1))) * ‖d‖ := mul_le_mul_of_nonneg_right hε_δ (norm_nonneg d)
    _ = (δ / 2) * (‖d‖ / (‖d‖ + 1)) := by field_simp
    _ < (δ / 2) * 1 := by
        apply mul_lt_mul_of_pos_left _ (half_pos hδ)
        rw [div_lt_one (add_pos_of_nonneg_of_pos (norm_nonneg d) one_pos)]
        linarith
    _ < δ := by linarith

private lemma conv_y2_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    -(Y 0 - Y 6) ∈ closure (convSet (y2Fun Y)) := by
  let y2 := y2Fun Y
  let σ : Fin 3 → ℝ := Y 6 - Y 0
  let d : Fin 3 → ℝ := Y 0 - Y 5
  have hmem : ∀ ε : ℝ, 0 < ε → ε < t / (|s - 1| + 1) → σ + ε • d ∈ convSet y2 := by
    intro ε hε hε_ub i
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rw [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide]
      dsimp [y2, y2Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, (Y 6 - Y 0) + ε • (Y 0 - Y 5)]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        rw [H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      rw [heq]; exact mul_pos H.ht H.a6
    · rw [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide]
      dsimp [y2, y2Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, (Y 6 - Y 0) + ε • (Y 0 - Y 5)]).det =
          (t + (s - 1) * ε) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        have h34 : Y 3 - Y 4 = (Y 3 - Y 0) - (Y 4 - Y 0) := by abel
        rw [h34, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      have hpos : 0 < t + (s - 1) * ε := by
        have hbd : -(s - 1) * ε < t := by
          have h1 : -(s - 1) * ε ≤ |s - 1| * ε :=
            mul_le_mul_of_nonneg_right (neg_le_abs (s - 1)) hε.le
          have h2 : |s - 1| * ε < (|s - 1| + 1) * ε := by nlinarith
          have h3 : (|s - 1| + 1) * ε < t := by
            have hp : 0 < |s - 1| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
            calc (|s - 1| + 1) * ε < (|s - 1| + 1) * (t / (|s - 1| + 1)) :=
                  mul_lt_mul_of_pos_left hε_ub hp
              _ = t := mul_div_cancel₀ t hp.ne'
          linarith
        linarith
      rw [heq]; exact mul_pos hpos H.a6
    · rw [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide]
      dsimp [y2, y2Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, (Y 6 - Y 0) + ε • (Y 0 - Y 5)]).det =
          (ε * s) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
        rw [h63, h03, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.neg_apply, smul_eq_mul]; ring
      rw [heq]; exact mul_pos (mul_pos hε H.hs) H.a6
    · rw [show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide]
      dsimp [y2, y2Fun, σ, d, omega]
      have heq : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, (Y 6 - Y 0) + ε • (Y 0 - Y 5)]).det =
          ε * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      rw [heq]; exact mul_pos hε H.a6
  have hcl : σ ∈ closure (convSet y2) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let ε : ℝ := min (δ / (2 * (‖d‖ + 1))) (t / (2 * (|s - 1| + 1)))
    have hε : 0 < ε := lt_min
      (div_pos hδ (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (norm_nonneg d) one_pos)))
      (div_pos H.ht (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)))
    have hε_ub : ε < t / (|s - 1| + 1) := by
      calc ε ≤ t / (2 * (|s - 1| + 1)) := min_le_right _ _
        _ < t / (|s - 1| + 1) := by
            have hp : 0 < |s - 1| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
            have : t / (2 * (|s - 1| + 1)) = (t / (|s - 1| + 1)) / 2 := by field_simp
            rw [this]; exact half_lt_self (div_pos H.ht hp)
    have hε_δ : ε ≤ δ / (2 * (‖d‖ + 1)) := min_le_left _ _
    refine ⟨σ + ε • d, hmem ε hε hε_ub, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖d‖ ≤ (δ / (2 * (‖d‖ + 1))) * ‖d‖ := mul_le_mul_of_nonneg_right hε_δ (norm_nonneg d)
      _ = (δ / 2) * (‖d‖ / (‖d‖ + 1)) := by field_simp
      _ < (δ / 2) * 1 := by
          apply mul_lt_mul_of_pos_left _ (half_pos hδ)
          rw [div_lt_one (add_pos_of_nonneg_of_pos (norm_nonneg d) one_pos)]
          linarith
      _ < δ := by linarith
  simpa [σ, show -(Y 0 - Y 6) = Y 6 - Y 0 by abel] using hcl

/-- Plane-vector parametrization of the 20 `cellSet` determinants on `y1` and `y2`. -/
private structure PlaneCellNonneg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (q : Fin 3 → ℝ) : Prop where
  hqn : q ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0
  hal : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det
  hmbe : 0 ≤ (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det
  hc1y2 : 0 ≤ t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det
  h601 : 0 ≤ (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, q]).det
  h602 : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, q]).det
  h361 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, q]).det
  h362 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, q]).det
  h364 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, q]).det
  h365 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, q]).det

private structure PlaneCellPos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (q : Fin 3 → ℝ) : Prop where
  hqn : q ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0
  hal : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det
  hmbe : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det
  hc1y2 : 0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det
  h601 : 0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, q]).det
  h602 : 0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, q]).det
  h361 : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, q]).det
  h362 : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, q]).det
  h364 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, q]).det
  h365 : 0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, q]).det

private lemma plane_decomp {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q : Fin 3 → ℝ} (hqn : q ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0)
    (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 5 - Y 0, w, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
      (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w]).det ∧
    (Matrix.of ![Y 4 - Y 0, w, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w]).det := by
  have h0 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det = 0 := by
    rw [det3_eq_dot_cross3, dotProduct_comm]; exact hqn
  constructor
  · have : (Matrix.of ![Y 5 - Y 0, w, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w]).det =
        -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det * (Matrix.of ![Y 5 - Y 0, w, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [h0, neg_zero, zero_mul] at this
    linarith
  · have : (Matrix.of ![Y 4 - Y 0, w, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w]).det =
        -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det * (Matrix.of ![Y 4 - Y 0, w, Y 6 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [h0, neg_zero, zero_mul] at this
    linarith

private lemma det_edge53 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q : Fin 3 → ℝ} (hqn : q ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 5, w - Y 5, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
      ((t - 1) * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
        s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det) *
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w - Y 0]).det := by
  have h5 : (Matrix.of ![Y 3 - Y 5, w - Y 5, q]).det =
      s * (Matrix.of ![Y 4 - Y 0, w - Y 0, q]).det +
      (t - 1) * (Matrix.of ![Y 5 - Y 0, w - Y 0, q]).det -
      s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det := by
    have h35 : Y 3 - Y 5 = s • (Y 4 - Y 0) + (t - 1) • (Y 5 - Y 0) := by
      have : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
      rw [this, H.hx3]; module
    have hw5 : w - Y 5 = (w - Y 0) - (Y 5 - Y 0) := by abel
    rw [h35, hw5]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  have h0 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = 0 := by
    have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [this, det3_eq_dot_cross3, dotProduct_comm, hqn, neg_zero]
  rw [h5, h0, mul_zero, sub_zero]
  obtain ⟨h1, h2⟩ := plane_decomp H hqn (w - Y 0)
  linear_combination (t - 1) * h1 + s * h2

private lemma det_edge43 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q : Fin 3 → ℝ} (hqn : q ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 4, w - Y 4, q]).det * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
      (t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
        (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det) *
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w - Y 0]).det := by
  have h4 : (Matrix.of ![Y 3 - Y 4, w - Y 4, q]).det =
      (s - 1) * (Matrix.of ![Y 4 - Y 0, w - Y 0, q]).det +
      t * (Matrix.of ![Y 5 - Y 0, w - Y 0, q]).det -
      t * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
    have h34 : Y 3 - Y 4 = (s - 1) • (Y 4 - Y 0) + t • (Y 5 - Y 0) := by
      have : Y 3 - Y 4 = (Y 3 - Y 0) - (Y 4 - Y 0) := by abel
      rw [this, H.hx3]; module
    have hw4 : w - Y 4 = (w - Y 0) - (Y 4 - Y 0) := by abel
    rw [h34, hw4]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  have h0 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det = 0 := by
    rw [det3_eq_dot_cross3, dotProduct_comm]; exact hqn
  rw [h4, h0, mul_zero, sub_zero]
  obtain ⟨h1, h2⟩ := plane_decomp H hqn (w - Y 0)
  linear_combination t * h1 + (s - 1) * h2

private lemma cell_det_y1_nonneg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht_gt : 1 < t) {q : Fin 3 → ℝ} (hq : PlaneCellNonneg H q)
    (i : ZMod 4) (w : Fin 7) (hwi : Y w ≠ y1Fun Y i)
    (hwi1 : Y w ≠ y1Fun Y (i + 1)) :
    0 ≤ (Matrix.of ![y1Fun Y (i + 1) - y1Fun Y i, Y w - y1Fun Y i, q]).det := by
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide] at hwi1 ⊢
    dsimp [y1Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hwi
    · have := (plane_decomp H hq.hqn (Y 1 - Y 0)).1
      nlinarith [hq.hal, H.a1, H.a6]
    · have := (plane_decomp H hq.hqn (Y 2 - Y 0)).1
      nlinarith [hq.hal, H.a2, H.a6]
    · have h0 : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, q]).det = 0 := by
        rw [H.hx3]
        have h' : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det = 0 := by
          rw [det3_eq_dot_cross3, dotProduct_comm]; exact hq.hqn
        have heq : (Matrix.of ![Y 5 - Y 0, s • (Y 4 - Y 0) + t • (Y 5 - Y 0), q]).det =
            s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul]; ring
        rw [heq, h', mul_zero]
      rw [h0]
    · have h0 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det = 0 := by
        rw [det3_eq_dot_cross3, dotProduct_comm]; exact hq.hqn
      rw [h0]
    · exact absurd rfl hwi1
    · have := (plane_decomp H hq.hqn (Y 6 - Y 0)).1
      nlinarith [hq.hal, H.a6]
  · rw [show (1 : ZMod 4) + 1 = 2 by decide] at hwi1 ⊢
    dsimp [y1Fun] at hwi hwi1 ⊢
    have hcoeff : 0 ≤ (t - 1) * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
        s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det :=
      add_nonneg (mul_nonneg (by linarith) hq.hal) (mul_nonneg H.hs.le hq.hmbe)
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, q]).det =
          -s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        rw [h35, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = 0 := by
        have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det =
            -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, det3_eq_dot_cross3, dotProduct_comm, hq.hqn, neg_zero]
      rw [heq, h0, mul_zero]
    · have := det_edge53 H hq.hqn (Y 1)
      nlinarith [hcoeff, H.a1, H.a6]
    · have := det_edge53 H hq.hqn (Y 2)
      nlinarith [hcoeff, H.a2, H.a6]
    · exact absurd rfl hwi1
    · have heq : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, q]).det =
          -(s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det := by
        have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
        have h45 : Y 4 - Y 5 = (Y 4 - Y 0) - (Y 5 - Y 0) := by abel
        rw [h35, h45, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = 0 := by
        have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det =
            -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, det3_eq_dot_cross3, dotProduct_comm, hq.hqn, neg_zero]
      rw [heq, h0, mul_zero]
    · exact absurd rfl hwi
    · have := det_edge53 H hq.hqn (Y 6)
      nlinarith [hcoeff, H.a6]
  · rw [show (2 : ZMod 4) + 1 = 3 by decide] at hwi1 ⊢
    dsimp [y1Fun, y2Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, q]).det =
          t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
          s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
        rw [h63, h03, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.neg_apply, smul_eq_mul]; ring
      rw [heq]
      exact add_nonneg (mul_nonneg H.ht.le hq.hal) (mul_nonneg H.hs.le hq.hmbe)
    · exact hq.h361
    · exact hq.h362
    · exact absurd rfl hwi
    · exact hq.h364
    · exact hq.h365
    · exact absurd rfl hwi1
  · rw [show (3 : ZMod 4) + 1 = 0 by decide] at hwi1 ⊢
    dsimp [y1Fun, y2Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hwi1
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, q]).det =
          (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.h601
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, q]).det =
          (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.h602
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, q]).det =
          t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
          s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det := by
        have h36 : Y 3 - Y 6 = (Y 3 - Y 0) - (Y 6 - Y 0) := by abel
        rw [h36, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      rw [heq]
      exact add_nonneg (mul_nonneg H.ht.le hq.hal) (mul_nonneg H.hs.le hq.hmbe)
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, q]).det =
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.hmbe
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, q]).det =
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.hal
    · exact absurd rfl hwi

private lemma cell_det_y2_nonneg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q : Fin 3 → ℝ} (hq : PlaneCellNonneg H q)
    (i : ZMod 4) (w : Fin 7) (hwi : Y w ≠ y2Fun Y i)
    (hwi1 : Y w ≠ y2Fun Y (i + 1)) :
    0 ≤ (Matrix.of ![y2Fun Y (i + 1) - y2Fun Y i, Y w - y2Fun Y i, q]).det := by
  rcases zmod4_cases i with rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 4) + 1 = 1 by decide] at hwi1 ⊢
    dsimp [y2Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hwi
    · have := (plane_decomp H hq.hqn (Y 1 - Y 0)).2
      nlinarith [hq.hmbe, H.a1, H.a6]
    · have := (plane_decomp H hq.hqn (Y 2 - Y 0)).2
      nlinarith [hq.hmbe, H.a2, H.a6]
    · have h0 : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, q]).det = 0 := by
        rw [H.hx3]
        have h' : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = 0 := by
          have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det =
              -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; ring
          rw [this, det3_eq_dot_cross3, dotProduct_comm, hq.hqn, neg_zero]
        have heq : (Matrix.of ![Y 4 - Y 0, s • (Y 4 - Y 0) + t • (Y 5 - Y 0), q]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul]; ring
        rw [heq, h', mul_zero]
      rw [h0]
    · exact absurd rfl hwi1
    · have h0 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = 0 := by
        have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det =
            -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, det3_eq_dot_cross3, dotProduct_comm, hq.hqn, neg_zero]
      rw [h0]
    · have := (plane_decomp H hq.hqn (Y 6 - Y 0)).2
      nlinarith [hq.hmbe, H.a6]
  · rw [show (1 : ZMod 4) + 1 = 2 by decide] at hwi1 ⊢
    dsimp [y2Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, q]).det =
          -t * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
        have h34 : Y 3 - Y 4 = (Y 3 - Y 0) - (Y 4 - Y 0) := by abel
        rw [h34, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      have h0 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det = 0 := by
        rw [det3_eq_dot_cross3, dotProduct_comm]; exact hq.hqn
      rw [heq, h0, mul_zero]
    · have := det_edge43 H hq.hqn (Y 1)
      nlinarith [hq.hc1y2, H.a1, H.a6]
    · have := det_edge43 H hq.hqn (Y 2)
      nlinarith [hq.hc1y2, H.a2, H.a6]
    · exact absurd rfl hwi1
    · exact absurd rfl hwi
    · have heq : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, q]).det =
          (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det := by
        have h34 : Y 3 - Y 4 = (Y 3 - Y 0) - (Y 4 - Y 0) := by abel
        have h54 : Y 5 - Y 4 = (Y 5 - Y 0) - (Y 4 - Y 0) := by abel
        rw [h34, h54, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      have h0 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det = 0 := by
        have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, q]).det =
            -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, q]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, det3_eq_dot_cross3, dotProduct_comm, hq.hqn, neg_zero]
      rw [heq, h0, mul_zero]
    · have := det_edge43 H hq.hqn (Y 6)
      nlinarith [hq.hc1y2, H.a6]
  · rw [show (2 : ZMod 4) + 1 = 3 by decide] at hwi1 ⊢
    dsimp [y1Fun, y2Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, q]).det =
          t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
          s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det := by
        have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
        have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
        rw [h63, h03, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.neg_apply, smul_eq_mul]; ring
      rw [heq]
      exact add_nonneg (mul_nonneg H.ht.le hq.hal) (mul_nonneg H.hs.le hq.hmbe)
    · exact hq.h361
    · exact hq.h362
    · exact absurd rfl hwi
    · exact hq.h364
    · exact hq.h365
    · exact absurd rfl hwi1
  · rw [show (3 : ZMod 4) + 1 = 0 by decide] at hwi1 ⊢
    dsimp [y1Fun, y2Fun] at hwi hwi1 ⊢
    rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hwi1
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, q]).det =
          (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.h601
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, q]).det =
          (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.h602
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, q]).det =
          t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det +
          s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det := by
        have h36 : Y 3 - Y 6 = (Y 3 - Y 0) - (Y 6 - Y 0) := by abel
        rw [h36, H.hx3]
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
      rw [heq]
      exact add_nonneg (mul_nonneg H.ht.le hq.hal) (mul_nonneg H.hs.le hq.hmbe)
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, q]).det =
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.hmbe
    · have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, q]).det =
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      rw [heq]; exact hq.hal
    · exact absurd rfl hwi

private lemma pos_add_smul_of_pos {a b : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : ε * |b| < a) (hε0 : 0 < ε) : 0 < a + ε * b := by
  have h1 : -|b| ≤ b := neg_abs_le b
  have h2 : -(ε * |b|) ≤ ε * b := by nlinarith
  linarith

private lemma cell_y1_nonempty_of_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht_gt : 1 < t) {q₀ : Fin 3 → ℝ} (hq : PlaneCellPos H q₀) :
    ∃ p ∈ cellSet (Finset.univ.image Y) (y1Fun Y), True := by
  let y1 := y1Fun Y
  let nf := cross3 (Y 5 - Y 0) (Y 4 - Y 0)
  have hnf_pos : 0 < nf ⬝ᵥ nf := by
    have hne : nf ≠ 0 := by
      intro h0
      have hdet : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det = 0 := by
        have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
            -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, Y 6 - Y 0]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, det3_eq_dot_cross3]
        change -(nf ⬝ᵥ (Y 6 - Y 0)) = 0
        rw [h0, zero_dotProduct, neg_zero]
      exact H.a6.ne' hdet
    have hnn : 0 ≤ nf ⬝ᵥ nf := Finset.sum_nonneg (fun k _ => mul_self_nonneg (nf k))
    exact lt_of_le_of_ne hnn (Ne.symm fun h => hne ((dotProduct_self_eq_zero.mp h)))
  let detFn : ZMod 4 × Fin 7 → (Fin 3 → ℝ) → ℝ := fun p q =>
    (Matrix.of ![y1 (p.1 + 1) - y1 p.1, Y p.2 - y1 p.1, q]).det
  let S : Finset (ZMod 4 × Fin 7) := Finset.univ.filter (fun p => 0 < detFn p q₀)
  have hS_ne : S.Nonempty := by
    refine ⟨(0, 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp [detFn]
    rw [show (0 : ZMod 4) + 1 = 1 by decide]
    dsimp [y1, y1Fun]
    have := (plane_decomp H hq.hqn (Y 6 - Y 0)).1
    nlinarith [hq.hal, H.a6]
  let ε : ℝ := (S.inf' hS_ne fun p => detFn p q₀ / (|detFn p nf| + 1)) / 2
  have hε : 0 < ε := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact div_pos (Finset.mem_filter.mp hp).2 (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
  refine ⟨q₀ + ε • nf, ?_, trivial⟩
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hlin : detFn (i, w) (q₀ + ε • nf) = detFn (i, w) q₀ + ε * detFn (i, w) nf := by
    dsimp [detFn]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  change 0 < detFn (i, w) (q₀ + ε • nf)
  rw [hlin]
  have hle_ε : ε ≤ detFn (i, w) q₀ / (|detFn (i, w) nf| + 1) / 2 →
      0 < detFn (i, w) q₀ → 0 < detFn (i, w) q₀ + ε * detFn (i, w) nf := by
    intro hle hpos
    apply pos_add_smul_of_pos hpos _ hε
    have hden : 0 < |detFn (i, w) nf| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
    have h1 : ε * (|detFn (i, w) nf| + 1) ≤ detFn (i, w) q₀ / 2 := by
      calc ε * (|detFn (i, w) nf| + 1)
          ≤ (detFn (i, w) q₀ / (|detFn (i, w) nf| + 1) / 2) * (|detFn (i, w) nf| + 1) :=
            mul_le_mul_of_nonneg_right hle hden.le
        _ = detFn (i, w) q₀ / 2 := by field_simp [hden.ne']
    nlinarith [hε]
  by_cases hpos : 0 < detFn (i, w) q₀
  · apply hle_ε _ hpos
    dsimp [ε]
    gcongr
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, w), hpos⟩)
  · have hq0_zero : detFn (i, w) q₀ = 0 := by
      have hnn := cell_det_y1_nonneg H ht_gt ⟨hq.hqn, hq.hal.le, hq.hmbe.le, hq.hc1y2.le,
        hq.h601.le, hq.h602.le, hq.h361.le, hq.h362.le, hq.h364.le, hq.h365.le⟩ i w hvi hvi1
      linarith
    rw [hq0_zero, zero_add]
    refine mul_pos hε ?_
    dsimp [detFn] at hpos hq0_zero ⊢
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rw [show (0 : ZMod 4) + 1 = 1 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y1, y1Fun] at hvi hvi1 hpos hq0_zero ⊢
      · exact absurd rfl hvi
      · exfalso; have := (plane_decomp H hq.hqn (Y 1 - Y 0)).1
        have hpos1 : 0 < detFn (0, 1) q₀ := by
          dsimp [detFn, y1]; nlinarith [hq.hal, H.a1, H.a6]
        exact hpos hpos1
      · exfalso; have := (plane_decomp H hq.hqn (Y 2 - Y 0)).1
        have hpos2 : 0 < detFn (0, 2) q₀ := by
          dsimp [detFn, y1]; nlinarith [hq.hal, H.a2, H.a6]
        exact hpos hpos2
      · have heq : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, nf]).det = s * (nf ⬝ᵥ nf) := by
          rw [H.hx3]
          have h1 : (Matrix.of ![Y 5 - Y 0, s • (Y 4 - Y 0) + t • (Y 5 - Y 0), nf]).det =
              s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              smul_eq_mul]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact mul_pos H.hs hnf_pos
      · have heq : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det = nf ⬝ᵥ nf := det3_eq_dot_cross3 _ _ _
        rw [heq]; exact hnf_pos
      · exact absurd rfl hvi1
      · exfalso; have := (plane_decomp H hq.hqn (Y 6 - Y 0)).1
        have hpos6 : 0 < detFn (0, 6) q₀ := by
          dsimp [detFn, y1]; nlinarith [hq.hal, H.a6]
        exact hpos hpos6
    · rw [show (1 : ZMod 4) + 1 = 2 by decide] at hvi1 hpos hq0_zero ⊢
      have hcoeff : 0 < (t - 1) * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det +
          s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det :=
        add_pos (mul_pos (by linarith) hq.hal) (mul_pos H.hs hq.hmbe)
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y1, y1Fun] at hvi hvi1 hpos hq0_zero ⊢
      · have heq : (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, nf]).det = s * (nf ⬝ᵥ nf) := by
          have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
          have h05 : Y 0 - Y 5 = -(Y 5 - Y 0) := by abel
          rw [h35, h05, H.hx3]
          have h1 : (Matrix.of ![s • (Y 4 - Y 0) + t • (Y 5 - Y 0) - (Y 5 - Y 0), -(Y 5 - Y 0), nf]).det =
              s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              Pi.neg_apply, smul_eq_mul]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact mul_pos H.hs hnf_pos
      · exfalso; have := det_edge53 H hq.hqn (Y 1)
        have hpos1 : 0 < detFn (1, 1) q₀ := by
          dsimp [detFn, y1]; nlinarith [hcoeff, H.a1, H.a6]
        exact hpos hpos1
      · exfalso; have := det_edge53 H hq.hqn (Y 2)
        have hpos2 : 0 < detFn (1, 2) q₀ := by
          dsimp [detFn, y1]; nlinarith [hcoeff, H.a2, H.a6]
        exact hpos hpos2
      · exact absurd rfl hvi1
      · have heq : (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, nf]).det = (s + t - 1) * (nf ⬝ᵥ nf) := by
          have h35 : Y 3 - Y 5 = (Y 3 - Y 0) - (Y 5 - Y 0) := by abel
          have h45 : Y 4 - Y 5 = (Y 4 - Y 0) - (Y 5 - Y 0) := by abel
          rw [h35, h45, H.hx3]
          have h1 : (Matrix.of ![s • (Y 4 - Y 0) + t • (Y 5 - Y 0) - (Y 5 - Y 0),
                (Y 4 - Y 0) - (Y 5 - Y 0), nf]).det =
              (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              smul_eq_mul]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact mul_pos (by linarith [H.hst]) hnf_pos
      · exact absurd rfl hvi
      · exfalso; have := det_edge53 H hq.hqn (Y 6)
        have hpos6 : 0 < detFn (1, 6) q₀ := by
          dsimp [detFn, y1]; nlinarith [hcoeff, H.a6]
        exact hpos hpos6
    · rw [show (2 : ZMod 4) + 1 = 3 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y1, y1Fun] at hvi hvi1 hpos hq0_zero ⊢
      · exfalso
        have hpos0 : 0 < detFn (2, 0) q₀ := by
          dsimp [detFn]
          rw [show (2 : ZMod 4) + 1 = 3 by decide]
          dsimp [y1, y1Fun]
          have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, q₀]).det =
              t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det +
              s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det := by
            have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
            have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
            rw [h63, h03, H.hx3]
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              Pi.neg_apply, smul_eq_mul]; ring
          rw [heq]; exact add_pos (mul_pos H.ht hq.hal) (mul_pos H.hs hq.hmbe)
        exact hpos hpos0
      · exact absurd hq.h361 (not_lt.mpr (by linarith))
      · exact absurd hq.h362 (not_lt.mpr (by linarith))
      · exact absurd rfl hvi
      · exact absurd hq.h364 (not_lt.mpr (by linarith))
      · exact absurd hq.h365 (not_lt.mpr (by linarith))
      · exact absurd rfl hvi1
    · rw [show (3 : ZMod 4) + 1 = 0 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y1, y1Fun] at hvi hvi1 hpos hq0_zero ⊢
      · exact absurd rfl hvi1
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, q₀]).det =
            (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.h601
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, q₀]).det =
            (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.h602
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, q₀]).det =
            t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det +
            s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det := by
          have h36 : Y 3 - Y 6 = (Y 3 - Y 0) - (Y 6 - Y 0) := by abel
          rw [h36, H.hx3]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul]; ring
        rw [heq]; exact add_pos (mul_pos H.ht hq.hal) (mul_pos H.hs hq.hmbe)
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, q₀]).det =
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.hmbe
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, q₀]).det =
            (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.hal
      · exact absurd rfl hvi

private lemma cell_y2_nonempty_of_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {q₀ : Fin 3 → ℝ} (hq : PlaneCellPos H q₀) :
    ∃ p ∈ cellSet (Finset.univ.image Y) (y2Fun Y), True := by
  let y2 := y2Fun Y
  let nf := cross3 (Y 5 - Y 0) (Y 4 - Y 0)
  have hnf_pos : 0 < nf ⬝ᵥ nf := by
    have hne : nf ≠ 0 := by
      intro h0
      have hdet : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det = 0 := by
        have : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
            -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, Y 6 - Y 0]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, det3_eq_dot_cross3]
        change -(nf ⬝ᵥ (Y 6 - Y 0)) = 0
        rw [h0, zero_dotProduct, neg_zero]
      exact H.a6.ne' hdet
    have hnn : 0 ≤ nf ⬝ᵥ nf := Finset.sum_nonneg (fun k _ => mul_self_nonneg (nf k))
    exact lt_of_le_of_ne hnn (Ne.symm fun h => hne (dotProduct_self_eq_zero.mp h))
  let detFn : ZMod 4 × Fin 7 → (Fin 3 → ℝ) → ℝ := fun p q =>
    (Matrix.of ![y2 (p.1 + 1) - y2 p.1, Y p.2 - y2 p.1, q]).det
  let S : Finset (ZMod 4 × Fin 7) := Finset.univ.filter (fun p => 0 < detFn p q₀)
  have hS_ne : S.Nonempty := by
    refine ⟨(0, 6), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp [detFn]
    rw [show (0 : ZMod 4) + 1 = 1 by decide]
    dsimp [y2, y2Fun]
    have := (plane_decomp H hq.hqn (Y 6 - Y 0)).2
    nlinarith [hq.hmbe, H.a6]
  let ε : ℝ := (S.inf' hS_ne fun p => detFn p q₀ / (|detFn p (-nf)| + 1)) / 2
  have hε : 0 < ε := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact div_pos (Finset.mem_filter.mp hp).2 (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
  refine ⟨q₀ + ε • (-nf), ?_, trivial⟩
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hlin : detFn (i, w) (q₀ + ε • (-nf)) = detFn (i, w) q₀ + ε * detFn (i, w) (-nf) := by
    dsimp [detFn]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  change 0 < detFn (i, w) (q₀ + ε • (-nf))
  rw [hlin]
  by_cases hpos : 0 < detFn (i, w) q₀
  · have hle : ε ≤ detFn (i, w) q₀ / (|detFn (i, w) (-nf)| + 1) / 2 := by
      dsimp [ε]; gcongr
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, w), hpos⟩)
    apply pos_add_smul_of_pos hpos _ hε
    have hden : 0 < |detFn (i, w) (-nf)| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
    have h1 : ε * (|detFn (i, w) (-nf)| + 1) ≤ detFn (i, w) q₀ / 2 := by
      calc ε * (|detFn (i, w) (-nf)| + 1)
          ≤ (detFn (i, w) q₀ / (|detFn (i, w) (-nf)| + 1) / 2) * (|detFn (i, w) (-nf)| + 1) :=
            mul_le_mul_of_nonneg_right hle hden.le
        _ = detFn (i, w) q₀ / 2 := by field_simp [hden.ne']
    nlinarith [hε]
  · have hq0_zero : detFn (i, w) q₀ = 0 := by
      have hnn := cell_det_y2_nonneg H ⟨hq.hqn, hq.hal.le, hq.hmbe.le, hq.hc1y2.le,
        hq.h601.le, hq.h602.le, hq.h361.le, hq.h362.le, hq.h364.le, hq.h365.le⟩ i w hvi hvi1
      linarith
    rw [hq0_zero, zero_add]
    refine mul_pos hε ?_
    dsimp [detFn] at hpos hq0_zero ⊢
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · rw [show (0 : ZMod 4) + 1 = 1 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y2, y2Fun] at hvi hvi1 hpos hq0_zero ⊢
      · exact absurd rfl hvi
      · exfalso; have := (plane_decomp H hq.hqn (Y 1 - Y 0)).2
        have hpos1 : 0 < detFn (0, 1) q₀ := by
          dsimp [detFn, y2]; nlinarith [hq.hmbe, H.a1, H.a6]
        exact hpos hpos1
      · exfalso; have := (plane_decomp H hq.hqn (Y 2 - Y 0)).2
        have hpos2 : 0 < detFn (0, 2) q₀ := by
          dsimp [detFn, y2]; nlinarith [hq.hmbe, H.a2, H.a6]
        exact hpos hpos2
      · have heq : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, -nf]).det = t * (nf ⬝ᵥ nf) := by
          rw [H.hx3]
          have h1 : (Matrix.of ![Y 4 - Y 0, s • (Y 4 - Y 0) + t • (Y 5 - Y 0), -nf]).det =
              t * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              Pi.neg_apply, smul_eq_mul]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact mul_pos H.ht hnf_pos
      · exact absurd rfl hvi1
      · have heq : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -nf]).det = nf ⬝ᵥ nf := by
          have h1 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, -nf]).det =
              (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact hnf_pos
      · exfalso; have := (plane_decomp H hq.hqn (Y 6 - Y 0)).2
        have hpos6 : 0 < detFn (0, 6) q₀ := by
          dsimp [detFn, y2]; nlinarith [hq.hmbe, H.a6]
        exact hpos hpos6
    · rw [show (1 : ZMod 4) + 1 = 2 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y2, y2Fun] at hvi hvi1 hpos hq0_zero ⊢
      · have heq : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, -nf]).det = t * (nf ⬝ᵥ nf) := by
          have h34 : Y 3 - Y 4 = (Y 3 - Y 0) - (Y 4 - Y 0) := by abel
          have h04 : Y 0 - Y 4 = -(Y 4 - Y 0) := by abel
          rw [h34, h04, H.hx3]
          have h1 : (Matrix.of ![s • (Y 4 - Y 0) + t • (Y 5 - Y 0) - (Y 4 - Y 0), -(Y 4 - Y 0), -nf]).det =
              t * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              Pi.neg_apply, smul_eq_mul]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact mul_pos H.ht hnf_pos
      · exfalso; have := det_edge43 H hq.hqn (Y 1)
        have hpos1 : 0 < detFn (1, 1) q₀ := by
          dsimp [detFn, y2]; nlinarith [hq.hc1y2, H.a1, H.a6]
        exact hpos hpos1
      · exfalso; have := det_edge43 H hq.hqn (Y 2)
        have hpos2 : 0 < detFn (1, 2) q₀ := by
          dsimp [detFn, y2]; nlinarith [hq.hc1y2, H.a2, H.a6]
        exact hpos hpos2
      · exact absurd rfl hvi1
      · exact absurd rfl hvi
      · have heq : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, -nf]).det = (s + t - 1) * (nf ⬝ᵥ nf) := by
          have h34 : Y 3 - Y 4 = (Y 3 - Y 0) - (Y 4 - Y 0) := by abel
          have h54 : Y 5 - Y 4 = (Y 5 - Y 0) - (Y 4 - Y 0) := by abel
          rw [h34, h54, H.hx3]
          have h1 : (Matrix.of ![s • (Y 4 - Y 0) + t • (Y 5 - Y 0) - (Y 4 - Y 0),
                (Y 5 - Y 0) - (Y 4 - Y 0), -nf]).det =
              (s + t - 1) * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, nf]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              Pi.neg_apply, smul_eq_mul]; ring
          rw [h1, det3_eq_dot_cross3]
        rw [heq]; exact mul_pos (by linarith [H.hst]) hnf_pos
      · exfalso; have := det_edge43 H hq.hqn (Y 6)
        have hpos6 : 0 < detFn (1, 6) q₀ := by
          dsimp [detFn, y2]; nlinarith [hq.hc1y2, H.a6]
        exact hpos hpos6
    · rw [show (2 : ZMod 4) + 1 = 3 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y2, y2Fun] at hvi hvi1 hpos hq0_zero ⊢
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, q₀]).det =
            t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det +
            s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det := by
          have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
          have h03 : Y 0 - Y 3 = -(Y 3 - Y 0) := by abel
          rw [h63, h03, H.hx3]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
            Pi.neg_apply, smul_eq_mul]; ring
        rw [heq]; exact add_pos (mul_pos H.ht hq.hal) (mul_pos H.hs hq.hmbe)
      · exact absurd hq.h361 (not_lt.mpr (by linarith))
      · exact absurd hq.h362 (not_lt.mpr (by linarith))
      · exact absurd rfl hvi
      · exact absurd hq.h364 (not_lt.mpr (by linarith))
      · exact absurd hq.h365 (not_lt.mpr (by linarith))
      · exact absurd rfl hvi1
    · rw [show (3 : ZMod 4) + 1 = 0 by decide] at hvi1 hpos hq0_zero ⊢
      rcases fin7_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp [detFn, y2, y2Fun] at hvi hvi1 hpos hq0_zero ⊢
      · exact absurd rfl hvi1
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, q₀]).det =
            (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.h601
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, q₀]).det =
            (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.h602
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, q₀]).det =
            t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det +
            s * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det := by
          have h36 : Y 3 - Y 6 = (Y 3 - Y 0) - (Y 6 - Y 0) := by abel
          rw [h36, H.hx3]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul]; ring
        rw [heq]; exact add_pos (mul_pos H.ht hq.hal) (mul_pos H.hs hq.hmbe)
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, q₀]).det =
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.hmbe
      · exfalso; apply hpos
        have heq : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, q₀]).det =
            (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, q₀]).det := by
          simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [heq]; exact hq.hal
      · exact absurd rfl hvi

private lemma plane_span_repr {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {ρ : Fin 3 → ℝ} (hρ : ρ ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0) :
    ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) • ρ =
      (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ]).det • (Y 4 - Y 0) -
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ]).det • (Y 5 - Y 0) := by
  have h0 : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ρ]).det = 0 := by
    rw [det3_eq_dot_cross3, dotProduct_comm]; exact hρ
  ext k
  rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · have h1 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * ρ 0 -
        ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ]).det * (Y 4 0 - Y 0 0) -
         (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ]).det * (Y 5 0 - Y 0 0)) =
        -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ρ]).det * (Y 6 0 - Y 0 0) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h0, neg_zero, zero_mul] at h1; linarith
  · have h1 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * ρ 1 -
        ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ]).det * (Y 4 1 - Y 0 1) -
         (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ]).det * (Y 5 1 - Y 0 1)) =
        -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ρ]).det * (Y 6 1 - Y 0 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h0, neg_zero, zero_mul] at h1; linarith
  · have h1 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * ρ 2 -
        ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ]).det * (Y 4 2 - Y 0 2) -
         (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ]).det * (Y 5 2 - Y 0 2)) =
        -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ρ]).det * (Y 6 2 - Y 0 2) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
    rw [h0, neg_zero, zero_mul] at h1; linarith

private lemma eo_of_two_rays {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht_gt : 1 < t) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E)))
    {ρ₁ ρ₂ : Fin 3 → ℝ}
    (h1 : PlaneCellNonneg H ρ₁) (h2 : PlaneCellNonneg H ρ₂)
    (h12 : PlaneCellPos H (ρ₁ + ρ₂))
    (hlin : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁]).det *
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₂]).det -
      (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₂]).det *
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁]).det ≠ 0) :
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 4 - Y 0) = 0 ∧
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 5 - Y 0) = 0 := by
  let y1 := y1Fun Y
  let y2 := y2Fun Y
  let Yset : Finset (Fin 3 → ℝ) := Finset.univ.image Y
  obtain ⟨q₁, hq₁, _⟩ := cell_y1_nonempty_of_pos H ht_gt h12
  obtain ⟨q₂, hq₂, _⟩ := cell_y2_nonempty_of_pos H h12
  have hy1Y : ∀ i, y1 i ∈ Yset := fun i => by
    fin_cases i <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hy2Y : ∀ i, y2 i ∈ Yset := fun i => by
    fin_cases i <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hcl1 : ∀ ρ, PlaneCellNonneg H ρ → ρ ∈ closure (cellSet Yset y1) := by
    intro ρ hρ
    refine Minimality.CornerEQ.mem_closure_cellSet hq₁ fun i v hv hvi hvi1 => ?_
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    exact cell_det_y1_nonneg H ht_gt hρ i w hvi hvi1
  have hcl2 : ∀ ρ, PlaneCellNonneg H ρ → ρ ∈ closure (cellSet Yset y2) := by
    intro ρ hρ
    refine Minimality.CornerEQ.mem_closure_cellSet hq₂ fun i v hv hvi hvi1 => ?_
    rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
    exact cell_det_y2_nonneg H hρ i w hvi hvi1
  have hσ1 := conv_y1_closure H
  have hσ2 := conv_y2_closure H
  have hp1 : ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ρ₁ = 0 :=
    isRupert_or_pair_eq_zero (by norm_num) (by norm_num) E hE y1 (hy1_inj H) y2 (hy2_inj H)
      Yset hy1Y hy2Y (hcl1 ρ₁ h1) (hcl2 ρ₁ h1) hσ1 hσ2 hnot
  have hp2 : ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ ρ₂ = 0 :=
    isRupert_or_pair_eq_zero (by norm_num) (by norm_num) E hE y1 (hy1_inj H) y2 (hy2_inj H)
      Yset hy1Y hy2Y (hcl1 ρ₂ h2) (hcl2 ρ₂ h2) hσ1 hσ2 hnot
  let w := (Eᵀ * E) *ᵥ (Y 0 - Y 6)
  have hr1 := plane_span_repr H h1.hqn
  have hr2 := plane_span_repr H h2.hqn
  have hw1 : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁]).det * (w ⬝ᵥ (Y 4 - Y 0)) -
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁]).det * (w ⬝ᵥ (Y 5 - Y 0)) = 0 := by
    have := congrArg (dotProduct w) hr1
    change w ⬝ᵥ ρ₁ = 0 at hp1
    rw [dotProduct_smul, hp1, smul_zero, dotProduct_sub, dotProduct_smul, dotProduct_smul] at this
    simp only [smul_eq_mul] at this
    linarith only [this]
  have hw2 : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₂]).det * (w ⬝ᵥ (Y 4 - Y 0)) -
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₂]).det * (w ⬝ᵥ (Y 5 - Y 0)) = 0 := by
    have := congrArg (dotProduct w) hr2
    change w ⬝ᵥ ρ₂ = 0 at hp2
    rw [dotProduct_smul, hp2, smul_zero, dotProduct_sub, dotProduct_smul, dotProduct_smul] at this
    simp only [smul_eq_mul] at this
    linarith only [this]
  have hu0 : w ⬝ᵥ (Y 4 - Y 0) = 0 := by
    have hmul : ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁]).det *
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₂]).det -
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₂]).det *
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁]).det) * (w ⬝ᵥ (Y 4 - Y 0)) = 0 := by
      linear_combination (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₂]).det * hw1 -
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁]).det * hw2
    exact (mul_eq_zero.mp hmul).resolve_left hlin
  have hv0 : w ⬝ᵥ (Y 5 - Y 0) = 0 := by
    have hmul : ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁]).det *
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₂]).det -
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₂]).det *
          (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁]).det) * (w ⬝ᵥ (Y 5 - Y 0)) = 0 := by
      linear_combination (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₂]).det * hw1 -
        (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁]).det * hw2
    exact (mul_eq_zero.mp hmul).resolve_left hlin
  exact ⟨hu0, hv0⟩

/-! ### The four shared-facet rays (`rho2`, `rI`, `rII`, `rR`) -/

private noncomputable def ray_rho2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let nf := cross3 (Y 5 - Y 0) (Y 4 - Y 0)
  ![-nf 2, 0, nf 0]

private noncomputable def ray_rI (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := Y 4 - Y 0

private noncomputable def ray_rII (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 (Y 6 - Y 3) (Y 2 - Y 3)) (cross3 (Y 5 - Y 0) (Y 4 - Y 0))

private noncomputable def ray_rR (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 (Y 5 - Y 0) (Y 4 - Y 0)) (cross3 (Y 6 - Y 3) (Y 4 - Y 3))

private lemma ray_rho2_props {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht_gt : 1 < t) (hq1 : 1 < Y 3 1)
    (hLam : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det < 0)
    (hL1 : 0 ≤ Y 3 1 - Y 4 1) :
    PlaneCellNonneg H (ray_rho2 Y) ∧
    0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det ∧
    0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rho2 Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rho2 Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rho2 Y]).det := by
  have hqn : ray_rho2 Y ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0 := by
    simp only [ray_rho2, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hal : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det =
      Y 5 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    simp only [ray_rho2, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
  have hmbe : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det =
      Y 4 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    simp only [ray_rho2, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
  have hal_pos : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det := by
    rw [hal]; exact mul_pos H.p51 H.a6
  have hmbe_pos : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det := by
    rw [hmbe]; exact mul_pos H.p41 H.a6
  have hq : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  have hc1y2 : t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det =
      (Y 3 1 - Y 4 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    rw [hal, hmbe, hq]; ring
  have hc1y2_nn : 0 ≤ t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det := by
    rw [hc1y2]; exact mul_nonneg hL1 H.a6.le
  have h601 : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det = 0 := by
    simp only [ray_rho2, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  have h602 : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    simp only [ray_rho2, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
  have h602_pos : 0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det := by
    rw [h602]; exact H.a6
  have h362 : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rho2 Y]).det =
      -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    simp only [ray_rho2, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
  have h362_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rho2 Y]).det := by
    rw [h362]; exact neg_pos.mpr hLam
  have h361_id : (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rho2 Y]).det =
      Y 3 1 * (Y 3 0 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
        (-(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det)) := by
    simp only [ray_rho2, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY6]; ring
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  have h361_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rho2 Y]).det := by
    have hprod : 0 < (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rho2 Y]).det := by
      rw [h361_id]
      exact mul_pos H.p31 (add_pos (mul_pos H.p30 H.a1) (neg_pos.mpr hLam))
    exact pos_of_mul_pos_right hprod hW.le
  have h364 : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rho2 Y]).det =
      (Y 3 1 - Y 4 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rho2]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY6]; ring
  have h364_nn : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rho2 Y]).det := by
    rw [h364]; exact mul_nonneg hL1 H.a6.le
  have h365 : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rho2 Y]).det =
      (s * Y 4 1 + (t - 1) * Y 5 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    have heq : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rho2 Y]).det =
        (Y 3 1 - Y 5 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      dsimp [ray_rho2]
      rw [h3]
      simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0, H.hY6]
      ring
    rw [heq, hq]; ring
  have h365_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rho2 Y]).det := by
    rw [h365]
    exact mul_pos (add_pos (mul_pos H.hs H.p41) (mul_pos (by linarith) H.p51)) H.a6
  exact ⟨⟨hqn, hal_pos.le, hmbe_pos.le, hc1y2_nn, h601.ge, h602_pos.le,
      h361_pos.le, h362_pos.le, h364_nn, h365_pos.le⟩,
    hal_pos, hmbe_pos, h602_pos, h361_pos, h362_pos, h365_pos⟩

private lemma ray_rI_props {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht_gt : 1 < t) (hq1 : 1 < Y 3 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hTI : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det) :
    PlaneCellNonneg H (ray_rI Y) ∧
    0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det ∧
    0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det +
        (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det ∧
    0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rI Y]).det ∧
    0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rI Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rI Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rI Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rI Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rI Y]).det := by
  have hqn : ray_rI Y ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0 := by
    simp only [ray_rI, cross3, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hal : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    simp only [ray_rI, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hal_pos : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det := by
    rw [hal]; exact H.a6
  have hmbe : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det = 0 := by
    simp only [ray_rI, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have hc1y2_pos : 0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det := by
    rw [hmbe, mul_zero, add_zero]; exact mul_pos H.ht hal_pos
  have h601 : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rI Y]).det =
      -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by
    simp only [ray_rI, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have h601_pos : 0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rI Y]).det := by
    rw [h601]; exact neg_pos.mpr H.b1
  have h602 : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rI Y]).det =
      -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
    simp only [ray_rI, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
  have h602_pos : 0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rI Y]).det := by
    rw [h602]; exact neg_pos.mpr H.b2
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  let Z1 := Y 4 2 * Y 3 1 - Y 4 1 * (Y 3 2 - 1)
  have hZ1_id : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Z1 =
      Y 4 1 * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det) *
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det +
      (Y 4 1 + Y 4 2) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [Z1]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
  have hZ1_pos : 0 < Z1 := by
    have hprod : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * Z1 := by
      rw [hZ1_id]
      exact add_pos (add_pos (mul_pos H.p41 H.a2) (mul_pos (neg_pos.mpr hg) H.a1))
        (mul_pos (add_pos H.p41 H.p42) H.a6)
    exact pos_of_mul_pos_right hprod H.a6.le
  have h361_id : (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rI Y]).det =
      Y 3 1 * (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det + Y 3 0 * Z1 := by
    dsimp [Z1, ray_rI]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
  have h361_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rI Y]).det := by
    have hprod : 0 < (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rI Y]).det := by
      rw [h361_id]; exact add_pos (mul_pos H.p31 hTI) (mul_pos H.p30 hZ1_pos)
    exact pos_of_mul_pos_right hprod hW.le
  have h364 : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rI Y]).det =
      t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
    have h43 : Y 4 - Y 3 = (Y 4 - Y 0) - (Y 3 - Y 0) := by abel
    rw [h63, h43, H.hx3]
    dsimp [ray_rI]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  have h364_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rI Y]).det := by
    rw [h364]; exact mul_pos H.ht H.a6
  have h365 : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rI Y]).det =
      (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h63 : Y 6 - Y 3 = (Y 6 - Y 0) - (Y 3 - Y 0) := by abel
    have h53 : Y 5 - Y 3 = (Y 5 - Y 0) - (Y 3 - Y 0) := by abel
    rw [h63, h53, H.hx3]
    dsimp [ray_rI]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  have h365_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rI Y]).det := by
    rw [h365]; exact mul_pos (by linarith) H.a6
  exact ⟨⟨hqn, hal_pos.le, hmbe.ge, hc1y2_pos.le, h601_pos.le, h602_pos.le,
      h361_pos.le, hTI.le, h364_pos.le, h365_pos.le⟩,
    hal_pos, hc1y2_pos, h601_pos, h602_pos, h361_pos, hTI, h364_pos, h365_pos⟩

private lemma ray_rII_props {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq1 : 1 < Y 3 1)
    (hLam : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det < 0)
    (hTI : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det ≤ 0) :
    PlaneCellNonneg H (ray_rII Y) ∧
    0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det ∧
    0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det +
        (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det ∧
    0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rII Y]).det ∧
    0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rII Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rII Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rII Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rII Y]).det := by
  have hqn : ray_rII Y ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0 := by
    simp only [ray_rII, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hd05_id : Y 4 1 * ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) =
      Y 5 1 * (-(Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det) +
      (-(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
  have hd05_pos : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
    have hprod : 0 < Y 4 1 * ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) := by
      rw [hd05_id]
      exact add_pos_of_nonneg_of_pos (mul_nonneg H.p51.le (neg_nonneg.mpr hTI)) (neg_pos.mpr hLam)
    exact pos_of_mul_pos_right hprod H.p41.le
  have hal : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        ((Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det -
          (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det) := by
    simp only [ray_rII, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
  have hal_pos : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det := by
    rw [hal]; exact mul_pos H.a6 hd05_pos
  have hmbe : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (-(Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det) := by
    simp only [ray_rII, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
  have hmbe_nn : 0 ≤ (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det := by
    rw [hmbe]; exact mul_nonneg H.a6.le (neg_nonneg.mpr hTI)
  have hc1y2 : t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    rw [hal, hmbe, h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have hc1y2_pos : 0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det := by
    rw [hc1y2]; exact mul_pos H.a6 H.d4
  have h601 : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rII Y]).det =
      -(Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    simp only [ray_rII, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring
  have h601_pos : 0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rII Y]).det := by
    rw [h601]; exact neg_pos.mpr hLam
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  let Bprime : ℝ := (Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)
  have hBprime_id : Y 3 1 * Bprime = (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det -
      (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [Bprime]; rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY6]; ring
  have hBprime_pos : 0 < Bprime := by
    have hprod : 0 < Y 3 1 * Bprime := by
      rw [hBprime_id]; exact sub_pos.mpr (lt_trans hLam H.a6)
    exact pos_of_mul_pos_right hprod H.p31.le
  have h602_id : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rII Y]).det =
      (Y 3 0 + Y 3 1 + Y 3 2 - 1) * Bprime := by
    dsimp [ray_rII, Bprime]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]; ring
  have h602_pos : 0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rII Y]).det := by
    rw [h602_id]; exact mul_pos (by linarith [H.p30, H.p32, hq1]) hBprime_pos
  have h361 : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rII Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rII]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]; ring
  have h361_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rII Y]).det := by
    rw [h361]; exact mul_pos H.a6 H.d1
  have h362 : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rII Y]).det = 0 := by
    simp only [ray_rII, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have h364 : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rII Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rII]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have h364_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rII Y]).det := by
    rw [h364]; exact mul_pos H.a6 H.d4
  have h365 : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rII Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rII]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have h365_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rII Y]).det := by
    rw [h365]; exact mul_pos H.a6 H.d5
  exact ⟨⟨hqn, hal_pos.le, hmbe_nn, hc1y2_pos.le, h601_pos.le, h602_pos.le,
      h361_pos.le, h362.ge, h364_pos.le, h365_pos.le⟩,
    hal_pos, hc1y2_pos, h601_pos, h602_pos, h361_pos, h364_pos, h365_pos⟩

private lemma ray_rR_props {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hL1 : Y 3 1 - Y 4 1 < 0) :
    PlaneCellNonneg H (ray_rR Y) ∧
    0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det ∧
    0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rR Y]).det ∧
    0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rR Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rR Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rR Y]).det ∧
    0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rR Y]).det := by
  have hqn : ray_rR Y ⬝ᵥ cross3 (Y 5 - Y 0) (Y 4 - Y 0) = 0 := by
    simp only [ray_rR, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have h1ms_id : Y 4 1 * (1 - s) = t * Y 5 1 - (Y 3 1 - Y 4 1) := by
    have hq : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
      have := congrFun H.hx3 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    linarith
  have h1ms_pos : 0 < 1 - s := by
    have hprod : 0 < Y 4 1 * (1 - s) := by
      rw [h1ms_id]; exact sub_pos.mpr (lt_trans hL1 (mul_pos H.ht H.p51))
    exact pos_of_mul_pos_right hprod H.p41.le
  have hmbe : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) := by
    simp only [ray_rR, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
  have hmbe_pos : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
    rw [hmbe]; exact mul_pos H.a6 (neg_pos.mpr H.b3)
  have hal_id : t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det =
      (1 - s) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rR]
    rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY6]; ring
  have hal_pos : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
    have hprod : 0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
      rw [hal_id]; exact mul_pos h1ms_pos hmbe_pos
    exact pos_of_mul_pos_right hprod H.ht.le
  have hc1y2 : t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det +
      (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det = 0 := by
    linarith
  have h601 : (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rR Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det * (-(Y 3 1 - Y 4 1)) := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rR]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY1, H.hY6]; ring
  have h601_pos : 0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
    rw [h601]; exact mul_pos H.a6 (neg_pos.mpr hL1)
  have hR7_id : Y 5 1 * ((Y 4 0 + Y 4 1 + Y 4 2) - (Y 3 0 + Y 3 1 + Y 3 2)) =
      (1 - s) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
      (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * (-(Y 3 1 - Y 4 1)) := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have hR7_pos : 0 < (Y 4 0 + Y 4 1 + Y 4 2) - (Y 3 0 + Y 3 1 + Y 3 2) := by
    have hprod : 0 < Y 5 1 * ((Y 4 0 + Y 4 1 + Y 4 2) - (Y 3 0 + Y 3 1 + Y 3 2)) := by
      rw [hR7_id]
      exact add_pos (mul_pos h1ms_pos H.a6) (mul_pos (neg_pos.mpr H.c6) (neg_pos.mpr hL1))
    exact pos_of_mul_pos_right hprod H.p51.le
  have h602 : (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rR Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        ((Y 4 0 + Y 4 1 + Y 4 2) - (Y 3 0 + Y 3 1 + Y 3 2)) := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rR]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have h602_pos : 0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
    rw [h602]; exact mul_pos H.a6 hR7_pos
  have h361 : (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rR Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rR]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY1, H.hY6]; ring
  have h361_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ray_rR Y]).det := by
    rw [h361]; exact mul_pos H.a6 H.e1
  have h362 : (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rR Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rR]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
  have h362_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ray_rR Y]).det := by
    rw [h362]; exact mul_pos H.a6 H.e2
  have h364 : (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ray_rR Y]).det = 0 := by
    simp only [ray_rR, cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have h365 : (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rR Y]).det =
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
        (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [ray_rR]; rw [h3]
    simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY6]; ring
  have h365_pos : 0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ray_rR Y]).det := by
    rw [h365]; exact mul_pos H.a6 H.e5
  exact ⟨⟨hqn, hal_pos.le, hmbe_pos.le, hc1y2.ge, h601_pos.le, h602_pos.le,
      h361_pos.le, h362_pos.le, h364.ge, h365_pos.le⟩,
    hal_pos, hmbe_pos, h601_pos, h602_pos, h361_pos, h362_pos, h365_pos⟩

private lemma plane_pos_add {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    {ρ₁ ρ₂ : Fin 3 → ℝ} (h1 : PlaneCellNonneg H ρ₁) (h2 : PlaneCellNonneg H ρ₂)
    (hal : 0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁ + ρ₂]).det)
    (hmbe : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁ + ρ₂]).det)
    (hc1y2 : 0 < t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ρ₁ + ρ₂]).det +
        (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ρ₁ + ρ₂]).det)
    (h601 : 0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, ρ₁ + ρ₂]).det)
    (h602 : 0 < (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, ρ₁ + ρ₂]).det)
    (h361 : 0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, ρ₁ + ρ₂]).det)
    (h362 : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, ρ₁ + ρ₂]).det)
    (h364 : 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, ρ₁ + ρ₂]).det)
    (h365 : 0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, ρ₁ + ρ₂]).det) :
    PlaneCellPos H (ρ₁ + ρ₂) :=
  ⟨by rw [add_dotProduct, h1.hqn, h2.hqn, add_zero],
    hal, hmbe, hc1y2, h601, h602, h361, h362, h364, h365⟩

private lemma det3_add_right (a b p q : Fin 3 → ℝ) :
    (Matrix.of ![a, b, p + q]).det = (Matrix.of ![a, b, p]).det + (Matrix.of ![a, b, q]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]; ring

/-- **HT157 Goal 1 (`eo_of_tail_lam_neg`)**: `Y/E`-level edge-on orthogonality for `Lam < 0`. -/
theorem eo_of_tail_lam_neg {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht_gt : 1 < t) (hq1 : 1 < Y 3 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hLam : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det < 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 4 - Y 0) = 0 ∧
    ((Eᵀ * E) *ᵥ (Y 0 - Y 6)) ⬝ᵥ (Y 5 - Y 0) = 0 := by
  by_cases hL1 : 0 ≤ Y 3 1 - Y 4 1
  · obtain ⟨h1, hal1, hmbe1, h602_1, h361_1, h362_1, h365_1⟩ := ray_rho2_props H ht_gt hq1 hLam hL1
    by_cases hTI : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det
    · obtain ⟨h2, hal2, hc1y2_2, h601_2, h602_2, h361_2, h362_2, h364_2, h365_2⟩ :=
        ray_rI_props H ht_gt hq1 hg hTI
      have h12 : PlaneCellPos H (ray_rho2 Y + ray_rI Y) := by
        refine plane_pos_add H h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [det3_add_right]
        · linarith
        · linarith [h2.hmbe]
        · have := h1.hc1y2; linarith
        · linarith [h1.h601]
        · linarith
        · linarith
        · linarith
        · linarith [h1.h364]
        · linarith
      have hlin : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det -
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det ≠ 0 := by
        have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det = 0 := by
          simp only [ray_rI, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [h0, mul_zero, zero_sub, neg_ne_zero]
        exact (mul_pos hal2 hmbe1).ne'
      exact eo_of_two_rays H ht_gt E hE hnot h1 h2 h12 hlin
    · push Not at hTI
      obtain ⟨h2, hal2, hc1y2_2, h601_2, h602_2, h361_2, h364_2, h365_2⟩ :=
        ray_rII_props H hq1 hLam hTI
      have h12 : PlaneCellPos H (ray_rho2 Y + ray_rII Y) := by
        refine plane_pos_add H h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [det3_add_right]
        · linarith
        · linarith [h2.hmbe]
        · have := h1.hc1y2; linarith
        · linarith [h1.h601]
        · linarith
        · linarith
        · linarith [h2.h362]
        · linarith [h1.h364]
        · linarith
      have hlin : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det -
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det ≠ 0 := by
        have hid : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det -
            (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rho2 Y]).det =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 *
              (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
          simp only [ray_rho2, ray_rII, cross3, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
            H.hY0, H.hY2, H.hY6]; ring
        rw [hid]
        exact (mul_neg_of_pos_of_neg (sq_pos_of_pos H.a6) hLam).ne
      exact eo_of_two_rays H ht_gt E hE hnot h1 h2 h12 hlin
  · push Not at hL1
    obtain ⟨h1, hal1, hmbe1, h601_1, h602_1, h361_1, h362_1, h365_1⟩ := ray_rR_props H hL1
    by_cases hTI : 0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 0]).det
    · obtain ⟨h2, hal2, hc1y2_2, h601_2, h602_2, h361_2, h362_2, h364_2, h365_2⟩ :=
        ray_rI_props H ht_gt hq1 hg hTI
      have h12 : PlaneCellPos H (ray_rR Y + ray_rI Y) := by
        refine plane_pos_add H h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [det3_add_right]
        · linarith
        · linarith [h2.hmbe]
        · have := h1.hc1y2; linarith
        · linarith
        · linarith
        · linarith
        · linarith
        · linarith [h1.h364]
        · linarith
      have hlin : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det -
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rI Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det ≠ 0 := by
        have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rI Y]).det = 0 := by
          simp only [ray_rI, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
        rw [h0, mul_zero, zero_sub, neg_ne_zero]
        exact (mul_pos hal2 hmbe1).ne'
      exact eo_of_two_rays H ht_gt E hE hnot h1 h2 h12 hlin
    · push Not at hTI
      obtain ⟨h2, hal2, hc1y2_2, h601_2, h602_2, h361_2, h364_2, h365_2⟩ :=
        ray_rII_props H hq1 hLam hTI
      have h12 : PlaneCellPos H (ray_rR Y + ray_rII Y) := by
        refine plane_pos_add H h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [det3_add_right]
        · linarith
        · linarith [h2.hmbe]
        · have := h1.hc1y2; linarith
        · linarith
        · linarith
        · linarith
        · linarith [h2.h362]
        · linarith [h1.h364]
        · linarith
      have hlin : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det -
          (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det ≠ 0 := by
        intro hzero
        have hmul : t * ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det -
            (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det) = 0 := by
          rw [hzero, mul_zero]
        have hid : t * ((Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det -
            (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det) =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 *
              (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det *
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
          have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
          have h_rR : t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rR Y]).det =
              (1 - s) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det := by
            dsimp [ray_rR]; rw [h3]
            simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              smul_eq_mul, H.hY0, H.hY6]; ring
          have h_rR_mbe : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
                (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det) := by
            dsimp [ray_rR]
            simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]; ring
          have h_rII : t * (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, ray_rII Y]).det +
              (s - 1) * (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det =
              (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
                (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
            dsimp [ray_rII]; rw [h3]
            simp only [cross3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
              smul_eq_mul, H.hY0, H.hY2, H.hY6]; ring
          linear_combination
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rII Y]).det * h_rR -
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, ray_rR Y]).det * h_rII -
            ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det *
              (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det) * h_rR_mbe
        rw [hid] at hmul
        have hne : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ^ 2 *
            (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det *
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos H.a6) H.b3) H.d4
        linarith
      exact eo_of_two_rays H ht_gt E hE hnot h1 h2 h12 hlin

/-- Cell A literal `Tr046 > 0` implies `1 < t`. -/
theorem gt_one_of_tr046 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (htr046 : 0 < (Matrix.of ![Y 5 - Y 3, Y 4 - Y 0, Y 6 - Y 0]).det) : 1 < t := by
  have heq : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 0, Y 6 - Y 0]).det =
      (t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    have h53 : Y 5 - Y 3 = (Y 5 - Y 0) - (Y 3 - Y 0) := by abel
    rw [h53, H.hx3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]; ring
  rw [heq] at htr046
  linarith [pos_of_mul_pos_left htr046 H.a6.le]

private lemma hT_of_eo {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hEO4 : ⟪x 4 - x 0, x 0 - x 6⟫ = 0)
    (hEO5 : ⟪x 5 - x 0, x 0 - x 6⟫ = 0) :
    ⟪x 0 - x 6, x 5 - x 3⟫ = 0 := by
  have h53 : x 5 - x 3 = (1 - t) • (x 5 - x 0) - s • (x 4 - x 0) := by
    have : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
    rw [this, hx3]; module
  rw [real_inner_comm] at hEO5 hEO4
  rw [h53, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    hEO5, hEO4, mul_zero, mul_zero, sub_zero]

private lemma x_sub_of_Y {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i j : Fin 7) :
    x i - x j = emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i - frameY x 1 0 2 6 j) := by
  rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
  have : x 1 + emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) -
      (x 1 + emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 j)) =
      emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) -
      emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 j) := by abel
  rw [this]; ext k; simp [emb, Matrix.mulVec_sub]

private lemma x_cross4_of_Y {x : Fin 7 → ℝ³} {Y : Fin 7 → Fin 3 → ℝ}
    (hE : (frameE x 1 0 2 6).det ≠ 0) (hY_eq : Y = frameY x 1 0 2 6)
    (A B C D : Fin 7) {wa wc wb wd κ : ℝ} (hw : wa + wc = wb + wd)
    (hY : wa • Y A + wc • Y C = wb • Y B + wd • Y D + κ • (Y 0 - Y 6)) :
    wa • x A + wc • x C = wb • x B + wd • x D + κ • (x 0 - x 6) := by
  subst hY_eq
  let E := frameE x 1 0 2 6
  have hsub : ∀ i j : Fin 7, x i - x j = emb E (frameY x 1 0 2 6 i - frameY x 1 0 2 6 j) :=
    fun i j => x_sub_of_Y hE i j
  have hrel : wa • (x A - x 1) + wc • (x C - x 1) =
      wb • (x B - x 1) + wd • (x D - x 1) + κ • (x 0 - x 6) := by
    rw [hsub A 1, hsub C 1, hsub B 1, hsub D 1, hsub 0 6]
    have hY1 : frameY x 1 0 2 6 1 = 0 := by dsimp [frameY]; simp
    have hY' : wa • (frameY x 1 0 2 6 A - frameY x 1 0 2 6 1) +
        wc • (frameY x 1 0 2 6 C - frameY x 1 0 2 6 1) =
        wb • (frameY x 1 0 2 6 B - frameY x 1 0 2 6 1) +
        wd • (frameY x 1 0 2 6 D - frameY x 1 0 2 6 1) +
        κ • (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 6) := by
      simpa [hY1] using hY
    apply PiLp.ext; intro k
    have hm := congrFun (congrArg (Matrix.mulVec E) hY') k
    simpa [emb, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hm
  have h1 : (wa + wc) • x 1 = (wb + wd) • x 1 := by rw [hw]
  calc wa • x A + wc • x C
      = (wa • (x A - x 1) + wc • (x C - x 1)) + (wa + wc) • x 1 := by module
    _ = (wb • (x B - x 1) + wd • (x D - x 1) + κ • (x 0 - x 6)) + (wb + wd) • x 1 := by rw [hrel, h1]
    _ = wb • x B + wd • x D + κ • (x 0 - x 6) := by module

private lemma x_span3_of_Y {x : Fin 7 → ℝ³} {Y : Fin 7 → Fin 3 → ℝ}
    (hE : (frameE x 1 0 2 6).det ≠ 0) (hY_eq : Y = frameY x 1 0 2 6)
    (A B C : Fin 7) {α β κ : ℝ}
    (hY : Y 5 - Y 3 = α • (Y B - Y A) + β • (Y C - Y A) + κ • (Y 0 - Y 6)) :
    x 5 - x 3 = α • (x B - x A) + β • (x C - x A) + κ • (x 0 - x 6) := by
  subst hY_eq
  let E := frameE x 1 0 2 6
  rw [x_sub_of_Y hE 5 3, x_sub_of_Y hE B A, x_sub_of_Y hE C A, x_sub_of_Y hE 0 6]
  apply PiLp.ext; intro k
  have hm := congrFun (congrArg (Matrix.mulVec E) hY) k
  simpa [emb, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hm

private lemma o3_swap23 (h P Q R : Fin 3 → ℝ) :
    Minimality.TailTieEO.o3 h P R Q = -Minimality.TailTieEO.o3 h P Q R := by
  simp [Minimality.TailTieEO.o3, Matrix.det_fin_three]; ring

private lemma o3_swap12 (h P Q R : Fin 3 → ℝ) :
    Minimality.TailTieEO.o3 h Q P R = -Minimality.TailTieEO.o3 h P Q R := by
  simp [Minimality.TailTieEO.o3, Matrix.det_fin_three]; ring

private lemma o3_cyc (h P Q R : Fin 3 → ℝ) :
    Minimality.TailTieEO.o3 h Q R P = Minimality.TailTieEO.o3 h P Q R := by
  simp [Minimality.TailTieEO.o3, Matrix.det_fin_three]; ring

/-- **HT157 Goal 2 (Cell A, `tail_cellA_of_eo`)**:
From `Facts` (`S0xFac` + `hs, ht, hx3`), cell A facet signs at `x 5 - x 3`, and `EO4, EO5`,
concludes `IsRupert (Finset.univ.image x)`. -/
theorem tail_cellA_of_eo {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : 0 < ⟪F.N 5, x 5 - x 3⟫) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hEO4 : ⟪x 4 - x 0, x 0 - x 6⟫ = 0)
    (hEO5 : ⟪x 5 - x 0, x 0 - x 6⟫ = 0) :
    IsRupert (Finset.univ.image x) := by
  let Y := frameY x 1 0 2 6
  have H : Facts Y s t := facts_of_fac F hs ht hx3
  have hEdet := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hT := hT_of_eo hx3 hEO4 hEO5
  let h := Y 0 - Y 6
  obtain ⟨_, _, _, ho023, ho024, ho034, _, _, _, ho234⟩ := Minimality.TailTieEO.o_pent_pos H
  have hX : ∃ w2 w4 w6 w3 κ : ℝ, 0 < w2 ∧ 0 < w4 ∧ 0 < w6 ∧ 0 < w3 ∧ w2 + w4 = w6 + w3 ∧
      w2 • x 2 + w4 • x 4 = w6 • x 6 + w3 • x 3 + κ • (x 0 - x 6) := by
    have hc := Minimality.TailTieEO.cross4 h (Y 2) (Y 6) (Y 4) (Y 3)
    have h61 := (Minimality.TailTieEO.o3_six Y (Y 4) (Y 3)).2.2
    have h62 := (Minimality.TailTieEO.o3_six Y (Y 2) (Y 3)).2.1
    have h63 := (Minimality.TailTieEO.o3_six Y (Y 2) (Y 4)).2.1
    have h1 : Minimality.TailTieEO.o3 h (Y 6) (Y 4) (Y 3) = -Minimality.TailTieEO.o3 h (Y 0) (Y 3) (Y 4) := by
      rw [h61, o3_swap23]
    have h2 : Minimality.TailTieEO.o3 h (Y 2) (Y 6) (Y 3) = -Minimality.TailTieEO.o3 h (Y 0) (Y 2) (Y 3) := by
      rw [h62, o3_swap12]
    have h3 : Minimality.TailTieEO.o3 h (Y 2) (Y 4) (Y 3) = -Minimality.TailTieEO.o3 h (Y 2) (Y 3) (Y 4) :=
      o3_swap23 h (Y 2) (Y 3) (Y 4)
    have h4 : Minimality.TailTieEO.o3 h (Y 2) (Y 6) (Y 4) = -Minimality.TailTieEO.o3 h (Y 0) (Y 2) (Y 4) := by
      rw [h63, o3_swap12]
    rw [h1, h2, h3, h4] at hc
    have hY : Minimality.TailTieEO.o3 h (Y 0) (Y 3) (Y 4) • Y 2 +
        Minimality.TailTieEO.o3 h (Y 0) (Y 2) (Y 3) • Y 4 =
        Minimality.TailTieEO.o3 h (Y 2) (Y 3) (Y 4) • Y 6 +
        Minimality.TailTieEO.o3 h (Y 0) (Y 2) (Y 4) • Y 3 +
        (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, Y 3 - Y 2]).det • h := by
      have hc' := congrArg Neg.neg hc
      simp only [neg_add, neg_smul, neg_neg] at hc'
      exact hc'
    have hsum := Minimality.TailTieEO.cross4_sum h (Y 2) (Y 6) (Y 4) (Y 3)
    rw [h1, h2, h3, h4] at hsum
    exact ⟨_, _, _, _, _, ho034, ho023, ho234, ho024, by linarith,
      x_cross4_of_Y hEdet rfl 2 6 4 3 (by linarith) hY⟩
  have hS : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 4 - x 3) + β • (x 6 - x 3) + κ • (x 0 - x 6) := by
    have hne : Minimality.TailTieEO.o3 h (Y 3) (Y 4) (Y 6) ≠ 0 := by
      rw [(Minimality.TailTieEO.o3_six Y (Y 3) (Y 4)).1, o3_cyc]
      exact ho034.ne'
    obtain ⟨α, β, κ, hY⟩ := Minimality.TailTieEO.span3 h (Y 3) (Y 4) (Y 6) (Y 5 - Y 3) hne
    exact ⟨α, β, κ, x_span3_of_Y hEdet rfl 3 4 6 hY⟩
  exact Minimality.TailTieEO.isRupert_tailA_tie F hA hB hC hE hF hH hI hT hX hS

set_option maxHeartbeats 400000 in
/-- **HT157 Goal 2 (Cell C, `tail_cellC_of_eo`)**:
From `Facts` (`S0xFac` + `hs, ht, hx3`), cell C facet signs at `x 5 - x 3`, and `EO4, EO5`,
concludes `IsRupert (Finset.univ.image x)`. -/
theorem tail_cellC_of_eo {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : ⟪F.N 5, x 5 - x 3⟫ < 0) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hEO4 : ⟪x 4 - x 0, x 0 - x 6⟫ = 0)
    (hEO5 : ⟪x 5 - x 0, x 0 - x 6⟫ = 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have hEdet := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hT := hT_of_eo hx3 hEO4 hEO5
  let h := Y 0 - Y 6
  obtain ⟨ho012, ho013, ho014, ho023, ho024, ho034, ho123, ho124, ho134, ho234⟩ :=
    Minimality.TailTieEO.o_pent_pos H
  have hX0 : ∃ w1 w2 w3 w4 κ : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ w1 + w3 = w2 + w4 ∧
      w1 • x 1 + w3 • x 3 = w2 • x 2 + w4 • x 4 + κ • (x 0 - x 6) := by
    have hc := Minimality.TailTieEO.cross4 h (Y 1) (Y 2) (Y 3) (Y 4)
    have hsum := Minimality.TailTieEO.cross4_sum h (Y 1) (Y 2) (Y 3) (Y 4)
    exact ⟨_, _, _, _, _, ho234, ho134, ho124, ho123, hsum, x_cross4_of_Y hEdet hY_eq 1 2 3 4 hsum hc⟩
  have hX1 : ∃ w1 w2 w3 w6 κ : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ 0 < w6 ∧ w1 + w3 = w2 + w6 ∧
      w1 • x 1 + w3 • x 3 = w2 • x 2 + w6 • x 6 + κ • (x 0 - x 6) := by
    have hc := Minimality.TailTieEO.cross4 h (Y 1) (Y 2) (Y 3) (Y 6)
    have hsum := Minimality.TailTieEO.cross4_sum h (Y 1) (Y 2) (Y 3) (Y 6)
    dsimp [h] at hc hsum
    rw [(Minimality.TailTieEO.o3_six Y (Y 2) (Y 3)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 2) (Y 3),
      (Minimality.TailTieEO.o3_six Y (Y 1) (Y 2)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 1) (Y 2),
      (Minimality.TailTieEO.o3_six Y (Y 1) (Y 3)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 1) (Y 3)] at hc hsum
    exact ⟨_, _, _, _, _, ho023, ho013, ho012, ho123, hsum, x_cross4_of_Y hEdet hY_eq 1 2 3 6 hsum hc⟩
  have hX2 : ∃ w1 w2 w4 w6 κ : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w4 ∧ 0 < w6 ∧ w1 + w4 = w2 + w6 ∧
      w1 • x 1 + w4 • x 4 = w2 • x 2 + w6 • x 6 + κ • (x 0 - x 6) := by
    have hc := Minimality.TailTieEO.cross4 h (Y 1) (Y 2) (Y 4) (Y 6)
    have hsum := Minimality.TailTieEO.cross4_sum h (Y 1) (Y 2) (Y 4) (Y 6)
    dsimp [h] at hc hsum
    rw [(Minimality.TailTieEO.o3_six Y (Y 2) (Y 4)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 2) (Y 4),
      (Minimality.TailTieEO.o3_six Y (Y 1) (Y 2)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 1) (Y 2),
      (Minimality.TailTieEO.o3_six Y (Y 1) (Y 4)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 1) (Y 4)] at hc hsum
    exact ⟨_, _, _, _, _, ho024, ho014, ho012, ho124, hsum, x_cross4_of_Y hEdet hY_eq 1 2 4 6 hsum hc⟩
  have hX3 : ∃ w1 w3 w4 w6 κ : ℝ, 0 < w1 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w6 ∧ w1 + w4 = w3 + w6 ∧
      w1 • x 1 + w4 • x 4 = w3 • x 3 + w6 • x 6 + κ • (x 0 - x 6) := by
    have hc := Minimality.TailTieEO.cross4 h (Y 1) (Y 3) (Y 4) (Y 6)
    have hsum := Minimality.TailTieEO.cross4_sum h (Y 1) (Y 3) (Y 4) (Y 6)
    dsimp [h] at hc hsum
    rw [(Minimality.TailTieEO.o3_six Y (Y 3) (Y 4)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 3) (Y 4),
      (Minimality.TailTieEO.o3_six Y (Y 1) (Y 3)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 1) (Y 3),
      (Minimality.TailTieEO.o3_six Y (Y 1) (Y 4)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 1) (Y 4)] at hc hsum
    exact ⟨_, _, _, _, _, ho034, ho014, ho013, ho134, hsum, x_cross4_of_Y hEdet hY_eq 1 3 4 6 hsum hc⟩
  have hX4 : ∃ w2 w3 w4 w6 κ : ℝ, 0 < w2 ∧ 0 < w3 ∧ 0 < w4 ∧ 0 < w6 ∧ w2 + w4 = w3 + w6 ∧
      w2 • x 2 + w4 • x 4 = w3 • x 3 + w6 • x 6 + κ • (x 0 - x 6) := by
    have hc := Minimality.TailTieEO.cross4 h (Y 2) (Y 3) (Y 4) (Y 6)
    have hsum := Minimality.TailTieEO.cross4_sum h (Y 2) (Y 3) (Y 4) (Y 6)
    dsimp [h] at hc hsum
    rw [(Minimality.TailTieEO.o3_six Y (Y 3) (Y 4)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 3) (Y 4),
      (Minimality.TailTieEO.o3_six Y (Y 2) (Y 3)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 2) (Y 3),
      (Minimality.TailTieEO.o3_six Y (Y 2) (Y 4)).1,
      o3_cyc (Y 0 - Y 6) (Y 0) (Y 2) (Y 4)] at hc hsum
    exact ⟨_, _, _, _, _, ho034, ho024, ho023, ho234, hsum, x_cross4_of_Y hEdet hY_eq 2 3 4 6 hsum hc⟩
  have hS1 : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 2 - x 1) + β • (x 3 - x 1) + κ • (x 0 - x 6) := by
    obtain ⟨α, β, κ, hY⟩ := Minimality.TailTieEO.span3 h (Y 1) (Y 2) (Y 3) (Y 5 - Y 3) ho123.ne'
    exact ⟨α, β, κ, x_span3_of_Y hEdet hY_eq 1 2 3 hY⟩
  have hS2 : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 2 - x 1) + β • (x 6 - x 1) + κ • (x 0 - x 6) := by
    have hne : Minimality.TailTieEO.o3 h (Y 1) (Y 2) (Y 6) ≠ 0 := by
      rw [(Minimality.TailTieEO.o3_six Y (Y 1) (Y 2)).1, o3_cyc]; exact ho012.ne'
    obtain ⟨α, β, κ, hY⟩ := Minimality.TailTieEO.span3 h (Y 1) (Y 2) (Y 6) (Y 5 - Y 3) hne
    exact ⟨α, β, κ, x_span3_of_Y hEdet hY_eq 1 2 6 hY⟩
  have hS3 : ∃ α β κ : ℝ, x 5 - x 3 = α • (x 4 - x 3) + β • (x 6 - x 3) + κ • (x 0 - x 6) := by
    have hne : Minimality.TailTieEO.o3 h (Y 3) (Y 4) (Y 6) ≠ 0 := by
      rw [(Minimality.TailTieEO.o3_six Y (Y 3) (Y 4)).1, o3_cyc]; exact ho034.ne'
    obtain ⟨α, β, κ, hY⟩ := Minimality.TailTieEO.span3 h (Y 3) (Y 4) (Y 6) (Y 5 - Y 3) hne
    exact ⟨α, β, κ, x_span3_of_Y hEdet hY_eq 3 4 6 hY⟩
  exact Minimality.TailTieEO.isRupert_tailC_tie F hA hB hC hE hF hH hI hT
    hX0 hX1 hX2 hX3 hX4 hS1 hS2 hS3

set_option maxHeartbeats 400000 in
private lemma eo_x_of_Y {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htr046 : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det)
    (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (hLam : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        ![frameY x 1 0 2 6 3 0, 0, frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1]]).det < 0)
    (hEpos : 0 < (frameE x 1 0 2 6).det)
    (hnot : ¬ IsRupert (Finset.univ.image x)) :
    ⟪x 4 - x 0, x 0 - x 6⟫ = 0 ∧ ⟪x 5 - x 0, x 0 - x 6⟫ = 0 := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  obtain ⟨E, hE_eq⟩ : ∃ E, E = frameE x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have htr046' : 0 < (Matrix.of ![Y 5 - Y 3, Y 4 - Y 0, Y 6 - Y 0]).det := hY_eq ▸ htr046
  have hq1' : 1 < Y 3 1 := hY_eq ▸ hq1
  have hg' : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0 := hY_eq ▸ hg
  have hLam' : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det < 0 :=
    hY_eq ▸ hLam
  have hEpos' : 0 < E.det := hE_eq ▸ hEpos
  have ht_gt := gt_one_of_tr046 H htr046'
  have hnotY : ¬ IsRupert ((Finset.univ.image Y).image (emb E)) := by
    intro hR
    apply hnot
    apply isRupert_of_isRupert_image_add (-x 1)
    have hpt : ∀ w : Fin 7, -x 1 + x w = emb E (Y w) := fun w => by
      rw [hY_eq, hE_eq]
      have := frame_eq x 1 0 2 6 hEpos.ne' w
      rw [this]; abel
    have himg : (Finset.univ.image x).image (fun p => -x 1 + p) =
        (Finset.univ.image Y).image (emb E) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨w, rfl⟩, rfl⟩
        exact ⟨Y w, ⟨w, rfl⟩, (hpt w).symm⟩
      · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
        exact ⟨x w, ⟨w, rfl⟩, hpt w⟩
    rw [himg]
    exact hR
  obtain ⟨h4, h5⟩ := eo_of_tail_lam_neg H ht_gt hq1' hg' hLam' E hEpos' hnotY
  have hinner : ∀ u v : Fin 3 → ℝ, ((Eᵀ * E) *ᵥ u) ⬝ᵥ v = ⟪emb E u, emb E v⟫ := by
    intro u v
    simp only [emb, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have h4' : ⟪x 4 - x 0, x 0 - x 6⟫ = 0 := by
    rw [real_inner_comm, x_sub_of_Y hEpos.ne' 0 6, x_sub_of_Y hEpos.ne' 4 0, ← hY_eq, ← hE_eq, ← hinner]
    exact h4
  have h5' : ⟪x 5 - x 0, x 0 - x 6⟫ = 0 := by
    rw [real_inner_comm, x_sub_of_Y hEpos.ne' 0 6, x_sub_of_Y hEpos.ne' 5 0, ← hY_eq, ← hE_eq, ← hinner]
    exact h5
  exact ⟨h4', h5'⟩

/-- **HT157 End-to-End (Cell A, `Lam < 0`)**:
`Facts` + `Tr046 > 0` + `1 < Y 3 1` + `g < 0` + `Lam < 0` + cell A facet signs at `x 5 - x 3` +
`0 < (frameE x 1 0 2 6).det` + `¬ IsRupert (univ.image x)` => `False`. -/
theorem tail_cellA_lam_neg_false {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htr046 : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det)
    (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (hLam : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        ![frameY x 1 0 2 6 3 0, 0, frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1]]).det < 0)
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : 0 < ⟪F.N 5, x 5 - x 3⟫) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hEpos : 0 < (frameE x 1 0 2 6).det)
    (hnot : ¬ IsRupert (Finset.univ.image x)) : False := by
  obtain ⟨h4, h5⟩ := eo_x_of_Y F hs ht hx3 htr046 hq1 hg hLam hEpos hnot
  exact hnot (tail_cellA_of_eo F hs ht hx3 hA hB hC hE hF hH hI h4 h5)

/-- **HT157 End-to-End (Cell C, `Lam < 0`)**:
`Facts` + `Tr046 > 0` + `1 < Y 3 1` + `g < 0` + `Lam < 0` + cell C facet signs at `x 5 - x 3` +
`0 < (frameE x 1 0 2 6).det` + `¬ IsRupert (univ.image x)` => `False`. -/
theorem tail_cellC_lam_neg_false {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htr046 : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0]).det)
    (hq1 : 1 < frameY x 1 0 2 6 3 1)
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (hLam : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
        ![frameY x 1 0 2 6 3 0, 0, frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1]]).det < 0)
    (hA : 0 < ⟪F.N 0, x 5 - x 3⟫) (hB : 0 < ⟪F.N 1, x 5 - x 3⟫)
    (hC : 0 < ⟪F.N 2, x 5 - x 3⟫) (hE : 0 < ⟪F.N 4, x 5 - x 3⟫)
    (hF : ⟪F.N 5, x 5 - x 3⟫ < 0) (hH : ⟪F.N 7, x 5 - x 3⟫ < 0)
    (hI : ⟪F.N 8, x 5 - x 3⟫ < 0)
    (hEpos : 0 < (frameE x 1 0 2 6).det)
    (hnot : ¬ IsRupert (Finset.univ.image x)) : False := by
  obtain ⟨h4, h5⟩ := eo_x_of_Y F hs ht hx3 htr046 hq1 hg hLam hEpos hnot
  exact hnot (tail_cellC_of_eo F hs ht hx3 hA hB hC hE hF hH hI h4 h5)

end Minimality.TailLamNeg

