module

public import Minimality.Type24CorePieces3

/-!
# Type24CorePieces4: Carbon's `Theorem E1-FrontDiag` kills `CrownC1` on `P1-Z` (Task GN)

Formalizes Carbon A92's `Theorem E1-FrontDiag` and closes the `P1-Z` residue `CrownC1`:

* **GN1 (`Theorem E1-FrontDiag`):**
  With `Δ_bc := t0_Delta_bc x`, `B_3 := t0_nB x / Δ_bc`, `C_3 := t0_nC x / Δ_bc`,
  `p_0 := (b_3 + c_3 - 1) a_5 - (b_5 + c_5 - 1) a_3`, `p_3 := (1 - B_3) b_5 + (1 - C_3) c_5`,
  `q_5 := (1 - B_3) b_3 + (1 - C_3) c_3`, `q_6 := (C_3 - B_3) (b_5 c_3 - b_3 c_5)`,
  `r_mu := (1 - C_3) (b_5 c_3 - b_3 c_5)`:
  - **(i) `e1_frontDiag_signs`:** `0 < p_0`, `0 < p_3`, `0 < q_5`, `0 < r_mu`, and
    `p_0 + p_3 = q_5 + q_6` for every `F : S0xFac 9 s0x_S24 x`.
  - **(ii) `e1_frontDiag_vec`:** `p_0 • (x 0 - x 1) + p_3 • (x 3 - x 1) - q_5 • (x 5 - x 1) -
    q_6 • (x 6 - x 1) = r_mu • (x 6 - x 2)`.
  - **(iii) `e1_frontDiag_depth`:** Whenever `t0_nB x ≤ t0_nC x` (`0 ≤ q_6`), taking
    `⟪·, E1⟫` (`E1 = x 6 - x 2`) gives `p_0 z_0 + p_3 z_3 - q_5 z_5 - q_6 z_6 = r_mu * ‖E1‖^2 > 0`,
    and hence **`min z_5 z_6 < max z_0 z_3`**.

* **GN2 (`not_crownC1_of_P1Z`, `not_wallE_A2t7_of_P1Z_all`, `not_coreWallE_of_P1Z_all`):**
  - On `P1-Z` (`0 < omega4 x`, `t0_nB x < t0_nC x`, `G_ac < G_ab`, `G_bc ≤ 0`), `z_0 < 0 < z_6` at
    `E1 = x 6 - x 2`, so `CrownC1` (`z_0 < z_5 ∧ z_3 < z_5 ∧ z_3 < z_6`) would force
    `max z_0 z_3 < min z_5 z_6`, contradicting `min z_5 z_6 < max z_0 z_3`.
  - Moreover, the `z_3 = z_6` tie at `E1` is broken unconditionally at `E0 = x 3 - x 2` because
    `⟪x 3 - x 6, x 3 - x 2⟫ - ⟪x 3 - x 6, x 6 - x 2⟫ = ‖x 3 - x 6‖^2 > 0` (`x 3 ≠ x 6`), so
    `not_wallE_A2t7_of_P1Z_all` and `not_coreWallE_of_P1Z_all` need only `z_5 ≠ z_0` and
    `z_5 ≠ z_3` beyond the `P1-Z` facet hypotheses.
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

/-! ## Carbon's five `E1-FrontDiag` shape polynomials -/

noncomputable def fd_p0 (x : Fin 7 → ℝ³) : ℝ :=
  (oblX2 x 3 + oblX6 x 3 - 1) * oblX0 x 5 - (oblX2 x 5 + oblX6 x 5 - 1) * oblX0 x 3

noncomputable def fd_p3 (x : Fin 7 → ℝ³) : ℝ :=
  (1 - t0_nB x / t0_Delta_bc x) * oblX2 x 5 + (1 - t0_nC x / t0_Delta_bc x) * oblX6 x 5

noncomputable def fd_q5 (x : Fin 7 → ℝ³) : ℝ :=
  (1 - t0_nB x / t0_Delta_bc x) * oblX2 x 3 + (1 - t0_nC x / t0_Delta_bc x) * oblX6 x 3

noncomputable def fd_q6 (x : Fin 7 → ℝ³) : ℝ :=
  (t0_nC x / t0_Delta_bc x - t0_nB x / t0_Delta_bc x) *
    (oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5)

noncomputable def fd_rmu (x : Fin 7 → ℝ³) : ℝ :=
  (1 - t0_nC x / t0_Delta_bc x) * (oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5)

/-! ## GN1: `Theorem E1-FrontDiag` (i)–(iii) -/

private lemma one_sub_B3_pos (F : S0xFac 9 s0x_S24 x) : 0 < 1 - t0_nB x / t0_Delta_bc x := by
  have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  have hmul : t0_Delta_bc x * F.f 3 (x 2) = (t0_Delta_bc x - t0_nB x) * F.f 3 (x 1) := by
    unfold t0_Delta_bc t0_nB
    linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hnum : 0 < t0_Delta_bc x - t0_nB x := by
    have hp : 0 < (t0_Delta_bc x - t0_nB x) * (-F.f 3 (x 1)) := by
      have : (t0_Delta_bc x - t0_nB x) * (-F.f 3 (x 1)) = t0_Delta_bc x * (-F.f 3 (x 2)) := by
        linarith
      rw [this]; exact mul_pos hDbc (neg_pos.mpr hf2)
    exact pos_of_mul_pos_left hp (neg_pos.mpr hf1).le
  have hdiv : 0 < (t0_Delta_bc x - t0_nB x) / t0_Delta_bc x := div_pos hnum hDbc
  rwa [sub_div, div_self hDbc.ne'] at hdiv

private lemma one_sub_C3_pos (F : S0xFac 9 s0x_S24 x) : 0 < 1 - t0_nC x / t0_Delta_bc x := by
  have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  have hmul : t0_Delta_bc x * F.f 3 (x 6) = (t0_Delta_bc x - t0_nC x) * F.f 3 (x 1) := by
    unfold t0_Delta_bc t0_nC
    linear_combination oblX2 x 4 * e5 - oblX2 x 5 * e4
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hnum : 0 < t0_Delta_bc x - t0_nC x := by
    have hp : 0 < (t0_Delta_bc x - t0_nC x) * (-F.f 3 (x 1)) := by
      have : (t0_Delta_bc x - t0_nC x) * (-F.f 3 (x 1)) = t0_Delta_bc x * (-F.f 3 (x 6)) := by
        linarith
      rw [this]; exact mul_pos hDbc (neg_pos.mpr hf6)
    exact pos_of_mul_pos_left hp (neg_pos.mpr hf1).le
  have hdiv : 0 < (t0_Delta_bc x - t0_nC x) / t0_Delta_bc x := div_pos hnum hDbc
  rwa [sub_div, div_self hDbc.ne'] at hdiv

/-- **GN1(i):** Signs `p_0, p_3, q_5, r_mu > 0` and sum identity `p_0 + p_3 = q_5 + q_6`. -/
theorem e1_frontDiag_signs (F : S0xFac 9 s0x_S24 x) :
    0 < fd_p0 x ∧ 0 < fd_p3 x ∧ 0 < fd_q5 x ∧ 0 < fd_rmu x ∧
      fd_p0 x + fd_p3 x = fd_q5 x + fd_q6 x := by
  have T := type24OfFac F
  have hB3 := one_sub_B3_pos F
  have hC3 := one_sub_C3_pos F
  have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
  have hcross : 0 < oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5 := by
    have hc := cross35_pos F
    linarith
  have hp0 : 0 < fd_p0 x := by
    have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
    have e73 := fac_eval F 7 3
    have e75 := fac_eval F 7 5
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e75
    have hmul : oblX0 x 3 * F.f 7 (x 5) = fd_p0 x * F.f 7 (x 1) := by
      unfold fd_p0
      linear_combination oblX0 x 3 * e75 - oblX0 x 5 * e73
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have hf5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
    have hp : 0 < fd_p0 x * (-F.f 7 (x 1)) := by
      have : fd_p0 x * (-F.f 7 (x 1)) = oblX0 x 3 * (-F.f 7 (x 5)) := by linarith
      rw [this]; exact mul_pos ha3 (neg_pos.mpr hf5)
    exact pos_of_mul_pos_left hp (neg_pos.mpr hf1).le
  have hp3 : 0 < fd_p3 x := by
    have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    unfold fd_p3
    exact add_pos (mul_pos hB3 hb5) (mul_pos hC3 hc5)
  have hq5 : 0 < fd_q5 x := by
    have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
    have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
    unfold fd_q5
    exact add_pos (mul_pos hB3 hb3) (mul_pos hC3 hc3)
  have hrmu : 0 < fd_rmu x := mul_pos hC3 hcross
  have hsum : fd_p0 x + fd_p3 x = fd_q5 x + fd_q6 x := by
    have e33 := fac_eval F 3 3
    have e34 := fac_eval F 3 4
    have e35 := fac_eval F 3 5
    rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e34
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e35
    have h21 : t0_Delta_bc x * (F.f 3 (x 2) - F.f 3 (x 1)) = -t0_nB x * F.f 3 (x 1) := by
      unfold t0_Delta_bc t0_nB; linear_combination oblX6 x 5 * e34 - oblX6 x 4 * e35
    have h61 : t0_Delta_bc x * (F.f 3 (x 6) - F.f 3 (x 1)) = -t0_nC x * F.f 3 (x 1) := by
      unfold t0_Delta_bc t0_nC; linear_combination oblX2 x 4 * e35 - oblX2 x 5 * e34
    have hf1 : F.f 3 (x 1) ≠ 0 := (F.neg 3 1 (by decide)).ne
    have ha3 : t0_Delta_bc x * (1 - oblX0 x 3) =
        t0_nB x * oblX2 x 3 + t0_nC x * oblX6 x 3 := by
      apply mul_right_cancel₀ hf1
      linear_combination -t0_Delta_bc x * e33 - oblX2 x 3 * h21 - oblX6 x 3 * h61
    have ha5 : t0_Delta_bc x * (1 - oblX0 x 5) =
        t0_nB x * oblX2 x 5 + t0_nC x * oblX6 x 5 := by
      apply mul_right_cancel₀ hf1
      linear_combination -t0_Delta_bc x * e35 - oblX2 x 5 * h21 - oblX6 x 5 * h61
    have ha3' : 1 - oblX0 x 3 =
        (t0_nB x / t0_Delta_bc x) * oblX2 x 3 + (t0_nC x / t0_Delta_bc x) * oblX6 x 3 := by
      apply mul_left_cancel₀ hDbc.ne'
      rw [ha3, mul_add, ← mul_assoc, ← mul_assoc,
        mul_div_cancel₀ _ hDbc.ne', mul_div_cancel₀ _ hDbc.ne']
    have ha5' : 1 - oblX0 x 5 =
        (t0_nB x / t0_Delta_bc x) * oblX2 x 5 + (t0_nC x / t0_Delta_bc x) * oblX6 x 5 := by
      apply mul_left_cancel₀ hDbc.ne'
      rw [ha5, mul_add, ← mul_assoc, ← mul_assoc,
        mul_div_cancel₀ _ hDbc.ne', mul_div_cancel₀ _ hDbc.ne']
    unfold fd_p0 fd_p3 fd_q5 fd_q6
    linear_combination -(oblX2 x 3 + oblX6 x 3 - 1) * ha5' +
      (oblX2 x 5 + oblX6 x 5 - 1) * ha3'
  exact ⟨hp0, hp3, hq5, hrmu, hsum⟩

/-- **GN1(ii):** Exact vector identity in `ℝ³` relative to `x 1`:
`p_0 (x 0 - x 1) + p_3 (x 3 - x 1) - q_5 (x 5 - x 1) - q_6 (x 6 - x 1) = r_mu (x 6 - x 2)`. -/
theorem e1_frontDiag_vec (F : S0xFac 9 s0x_S24 x) :
    fd_p0 x • (x 0 - x 1) + fd_p3 x • (x 3 - x 1) - fd_q5 x • (x 5 - x 1) -
      fd_q6 x • (x 6 - x 1) = fd_rmu x • (x 6 - x 2) := by
  have T := type24OfFac F
  have hDbc : t0_Delta_bc x ≠ 0 := (t0_Delta_bc_pos F).ne'
  have h3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by rw [T.rep 3]; abel
  have h5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by rw [T.rep 5]; abel
  have h62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have c0 : fd_p0 x + fd_p3 x * oblX0 x 3 - fd_q5 x * oblX0 x 5 = 0 := by
    have e33 := fac_eval F 3 3
    have e34 := fac_eval F 3 4
    have e35 := fac_eval F 3 5
    rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e34
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e35
    have h21 : t0_Delta_bc x * (F.f 3 (x 2) - F.f 3 (x 1)) = -t0_nB x * F.f 3 (x 1) := by
      unfold t0_Delta_bc t0_nB; linear_combination oblX6 x 5 * e34 - oblX6 x 4 * e35
    have h61 : t0_Delta_bc x * (F.f 3 (x 6) - F.f 3 (x 1)) = -t0_nC x * F.f 3 (x 1) := by
      unfold t0_Delta_bc t0_nC; linear_combination oblX2 x 4 * e35 - oblX2 x 5 * e34
    have hf1 : F.f 3 (x 1) ≠ 0 := (F.neg 3 1 (by decide)).ne
    have ha3 : t0_Delta_bc x * (1 - oblX0 x 3) =
        t0_nB x * oblX2 x 3 + t0_nC x * oblX6 x 3 := by
      apply mul_right_cancel₀ hf1
      linear_combination -t0_Delta_bc x * e33 - oblX2 x 3 * h21 - oblX6 x 3 * h61
    have ha5 : t0_Delta_bc x * (1 - oblX0 x 5) =
        t0_nB x * oblX2 x 5 + t0_nC x * oblX6 x 5 := by
      apply mul_right_cancel₀ hf1
      linear_combination -t0_Delta_bc x * e35 - oblX2 x 5 * h21 - oblX6 x 5 * h61
    apply mul_left_cancel₀ hDbc
    unfold fd_p0 fd_p3 fd_q5
    have hB3 : t0_Delta_bc x * (t0_nB x / t0_Delta_bc x) = t0_nB x := mul_div_cancel₀ _ hDbc
    have hC3 : t0_Delta_bc x * (t0_nC x / t0_Delta_bc x) = t0_nC x := mul_div_cancel₀ _ hDbc
    linear_combination -oblX0 x 5 * ha3 + oblX0 x 3 * ha5 +
      (oblX2 x 3 * oblX0 x 5 - oblX2 x 5 * oblX0 x 3) * hB3 +
      (oblX6 x 3 * oblX0 x 5 - oblX6 x 5 * oblX0 x 3) * hC3
  have c2 : fd_p3 x * oblX2 x 3 - fd_q5 x * oblX2 x 5 = -fd_rmu x := by
    apply mul_left_cancel₀ hDbc
    unfold fd_p3 fd_q5 fd_rmu t0_nB t0_nC t0_Delta_bc
    field_simp; ring
  have c6 : fd_p3 x * oblX6 x 3 - fd_q5 x * oblX6 x 5 - fd_q6 x = fd_rmu x := by
    apply mul_left_cancel₀ hDbc
    unfold fd_p3 fd_q5 fd_q6 fd_rmu t0_nB t0_nC t0_Delta_bc
    field_simp; ring
  rw [h3, h5, h62]
  ext k
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((x 0).ofLp k - (x 1).ofLp k) * c0 + ((x 2).ofLp k - (x 1).ofLp k) * c2 + ((x 6).ofLp k - (x 1).ofLp k) * c6

/-- **GN1(iii):** At `E1 = x 6 - x 2`, whenever `t0_nB x ≤ t0_nC x`,
`min z_5(E1) z_6(E1) < max z_0(E1) z_3(E1)`. -/
theorem e1_frontDiag_depth (F : S0xFac 9 s0x_S24 x) (hnBC : t0_nB x ≤ t0_nC x) :
    min ⟪x 5 - x 1, x 6 - x 2⟫ ⟪x 6 - x 1, x 6 - x 2⟫ <
      max ⟪x 0 - x 1, x 6 - x 2⟫ ⟪x 3 - x 1, x 6 - x 2⟫ := by
  obtain ⟨hp0, hp3, hq5, hrmu, hsum⟩ := e1_frontDiag_signs F
  have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
  have hcross : 0 < oblX2 x 5 * oblX6 x 3 - oblX2 x 3 * oblX6 x 5 := by
    have hc := cross35_pos F; linarith
  have hq6 : 0 ≤ fd_q6 x := by
    unfold fd_q6
    refine mul_nonneg ?_ hcross.le
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr hnBC) hDbc.le
  set E1 := x 6 - x 2
  have hE1_ne : E1 ≠ 0 := by
    intro h
    have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
      have h62 : x 6 - x 1 = x 2 - x 1 := sub_eq_zero.mp (by dsimp only [E1] at h; rw [← h]; abel)
      rw [h62]; simp only [det3_expand]; ring
    exact det3_e026_ne F hdet
  have hE1_sq : 0 < ⟪E1, E1⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hE1_ne)
  have hid := congrArg (fun w => ⟪w, E1⟫) (e1_frontDiag_vec F)
  rw [inner_sub_left, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left] at hid
  set z0 := ⟪x 0 - x 1, E1⟫
  set z3 := ⟪x 3 - x 1, E1⟫
  set z5 := ⟪x 5 - x 1, E1⟫
  set z6 := ⟪x 6 - x 1, E1⟫
  have hstrict : fd_q5 x * z5 + fd_q6 x * z6 < fd_p0 x * z0 + fd_p3 x * z3 := by
    have : fd_p0 x * z0 + fd_p3 x * z3 - (fd_q5 x * z5 + fd_q6 x * z6) = fd_rmu x * ⟪E1, E1⟫ := by
      linarith
    have hpos : 0 < fd_rmu x * ⟪E1, E1⟫ := mul_pos hrmu hE1_sq
    linarith
  have hupp : fd_p0 x * z0 + fd_p3 x * z3 ≤ (fd_p0 x + fd_p3 x) * max z0 z3 := by
    nlinarith [le_max_left z0 z3, le_max_right z0 z3]
  have hlow : (fd_q5 x + fd_q6 x) * min z5 z6 ≤ fd_q5 x * z5 + fd_q6 x * z6 := by
    nlinarith [min_le_left z5 z6, min_le_right z5 z6]
  have htot : 0 < fd_p0 x + fd_p3 x := add_pos hp0 hp3
  by_contra hle
  have hle' : max z0 z3 ≤ min z5 z6 := le_of_not_gt hle
  rw [← hsum] at hlow
  have hm := mul_le_mul_of_nonneg_left hle' htot.le
  linarith

/-! ## GN2: `CrownC1` is impossible on `P1-Z`, and `P1-Z` closes up to `{z_5 ≠ z_0, z_5 ≠ z_3}` -/

/-- **GN2 (`not_crownC1_of_P1Z`):** On `t0_nB x ≤ t0_nC x`, `G_ac < G_ab`, `G_bc ≤ 0`,
`CrownC1` (`z_0 < z_5 ∧ z_3 < z_5 ∧ z_3 < z_6`) is impossible at `E1 = x 6 - x 2`. -/
theorem not_crownC1_of_P1Z (F : S0xFac 9 s0x_S24 x) (hnBC : t0_nB x ≤ t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) :
    ¬ (⟪x 0 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫ ∧
       ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 5 - x 1, x 6 - x 2⟫ ∧
       ⟪x 3 - x 1, x 6 - x 2⟫ < ⟪x 6 - x 1, x 6 - x 2⟫) := by
  intro ⟨h05, h35, h36⟩
  have hz0 : ⟪x 0 - x 1, x 6 - x 2⟫ < 0 := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]; linarith
  have hz6 : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := by
    rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hne : x 6 - x 1 ≠ 0 := by
      intro h
      have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
        rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
      exact det3_e026_ne F hdet
    have hsq : 0 < ‖x 6 - x 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  have h06 : ⟪x 0 - x 1, x 6 - x 2⟫ < ⟪x 6 - x 1, x 6 - x 2⟫ := hz0.trans hz6
  have hlt : max ⟪x 0 - x 1, x 6 - x 2⟫ ⟪x 3 - x 1, x 6 - x 2⟫ <
      min ⟪x 5 - x 1, x 6 - x 2⟫ ⟪x 6 - x 1, x 6 - x 2⟫ :=
    max_lt (lt_min h05 h06) (lt_min h35 h36)
  exact absurd (e1_frontDiag_depth F hnBC) (not_lt.mpr hlt.le)

private lemma x3_sub_x6_ne (F : S0xFac 9 s0x_S24 x) : x 3 - x 6 ≠ 0 := by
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

private lemma germ_fac_A2t7_E1 (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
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

/-- **GN2 (`not_wallE_A2t7_of_P1Z_all`):** On `P1-Z` (`0 < omega4 x`, `t0_nB x < t0_nC x`,
`G_ac < G_ab`, `G_bc ≤ 0`), `WallE_cellA2_t7_32_62 x F` fails assuming only the two remaining
ties `z_5 ≠ z_0` and `z_5 ≠ z_3` at `E1 = x 6 - x 2` (`CrownC1` is eliminated by
`E1-FrontDiag`, and `z_3 = z_6` is broken automatically by `‖x 3 - x 6‖^2 > 0`). -/
theorem not_wallE_A2t7_of_P1Z_all (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hne50 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫)
    (hne53 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫) :
    ¬ WallE_cellA2_t7_32_62 x F := by
  by_cases hne36 : ⟪x 3 - x 1, x 6 - x 2⟫ = ⟪x 6 - x 1, x 6 - x 2⟫
  · -- Tie z_3 = z_6 at E1: broken unconditionally at E0 = x 3 - x 2 since d_2(E0) = ‖x 3 - x 6‖^2 > 0
    set E0 := x 3 - x 2
    set E1 := x 6 - x 2
    have h36_E1 : ⟪x 3 - x 6, E1⟫ = 0 := by
      rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, inner_sub_left]; linarith
    have h36_E0 : 0 < ⟪x 3 - x 6, E0⟫ := by
      have hid : ⟪x 3 - x 6, E0⟫ - ⟪x 3 - x 6, E1⟫ = ⟪x 3 - x 6, x 3 - x 6⟫ := by
        rw [← inner_sub_right]; congr 1; dsimp only [E0, E1]; abel
      have hsq : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (x3_sub_x6_ne F))
      linarith
    have hz0 : ⟪x 0 - x 1, E1⟫ < 0 := by
      dsimp only [E1]; rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right]
      linarith
    have hz6 : 0 < ⟪x 6 - x 1, E1⟫ := by
      dsimp only [E1]; rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq]
      have hne : x 6 - x 1 ≠ 0 := by
        intro h
        have hdet : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = 0 := by
          rw [h]; simp only [det3_expand, PiLp.zero_apply]; ring
        exact det3_e026_ne F hdet
      have hsq : 0 < ‖x 6 - x 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
      linarith [real_inner_comm (x 6 - x 1) (x 2 - x 1)]
    have hfac := germ_fac_A2t7_E1 F hω4 hnBC
    rcases lt_or_gt_of_ne hne50 with h50 | h05
    · -- R6 (i0 = 1, L = 1) with j = 2 tie broken at E0
      refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
        (Or.inl ⟨1, 1, fun j => ?_⟩)
      fin_cases j <;> dsimp only <;>
        (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
      · left; change 0 < ⟪x 0 - x 5, E1⟫
        rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · left; change 0 < ⟪x 3 - x 5, E1⟫
        rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
      · right; exact ⟨h36_E1, h36_E0⟩
      · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
      · left; change 0 < ⟪x 1 - x 0, E1⟫
        rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
    · rcases lt_or_gt_of_ne hne53 with h53 | h35
      · -- R2 (i0 = 0, L = 2) with j = 2 tie broken at E0
        refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
          (Or.inl ⟨0, 2, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · left; change 0 < ⟪x 5 - x 0, E1⟫
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 3 - x 5, E1⟫
          rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, inner_sub_left]; linarith
        · right; exact ⟨h36_E1, h36_E0⟩
        · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, E1⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
      · -- R3 (i0 = 0, L = 1) with j = 2 tie broken at E0
        refine not_wallE_of_germ_E1 F cellA2 (wall_cellA2_t7_32_62 F) _ hfac
          (Or.inl ⟨0, 1, fun j => ?_⟩)
        fin_cases j <;> dsimp only <;>
          (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide))
        · left; change 0 < ⟪x 5 - x 0, E1⟫
          rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left]; linarith
        · left; change 0 < ⟪x 5 - x 3, E1⟫
          rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, inner_sub_left]; linarith
        · right; exact ⟨h36_E1, h36_E0⟩
        · left; change 0 < ⟪x 6 - x 1, E1⟫; exact hz6
        · left; change 0 < ⟪x 1 - x 0, E1⟫
          rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]; linarith
  · exact not_wallE_A2t7_of_P1Z_full F hω4 hnBC hacab hbc
      ⟨hne50, hne53, hne36, not_crownC1_of_P1Z F hnBC.le hacab hbc⟩

/-- Corollary: `P1-Z` (with only `z_5 ≠ z_0` and `z_5 ≠ z_3` at `E1`) rules out `CoreWallE x F`. -/
theorem not_coreWallE_of_P1Z_all (F : S0xFac 9 s0x_S24 x) (hω4 : 0 < omega4 x)
    (hnBC : t0_nB x < t0_nC x)
    (hacab : ⟪x 0 - x 1, x 6 - x 1⟫ < ⟪x 0 - x 1, x 2 - x 1⟫)
    (hbc : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hne50 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 0 - x 1, x 6 - x 2⟫)
    (hne53 : ⟪x 5 - x 1, x 6 - x 2⟫ ≠ ⟪x 3 - x 1, x 6 - x 2⟫) :
    ¬ CoreWallE x F :=
  fun hCore => not_wallE_A2t7_of_P1Z_all F hω4 hnBC hacab hbc hne50 hne53 hCore.1.1

end Minimality.T24.Cell
