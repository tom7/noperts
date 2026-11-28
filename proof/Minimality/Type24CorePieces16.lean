module

public import Minimality.Type24CorePieces15

/-!
# Type 24 Core Pieces 16 (Task GZ)

Global facet inequality `F.f 7 (x 0) < F.f 7 (x 4)` (`f236(x4) > f236(x0)`) and its
equivalence with `0 < ⟪F.N 4, v3⟫` (`phi4(v3) > 0` at the `0345` crossing `v3` on
`A2.t7`):

- **GZ1 (`f7_x4_gt_x0`):**
  - `f7_x0_eq`, `f7_x4_eq`, `f7_x0_lt_x4_iff`, `f7_x0_lt_x4_iff_omega`: for any
    `F : S0xFac 9 s0x_S24 x`,
    `F.f 7 (x 0) < F.f 7 (x 4) ↔ omega3 x * (oblX0 x 4 - 1) < oblX2 x 4 + oblX6 x 4`
    `↔ (omega3 x * omega4 x - 1) * oblX2 x 4 < (omega3 x + 1) * oblX6 x 4`.
  - `f7_x4_gt_x0_counterexample`: `CbarIn x ∧ H24K.SAT.OB1 x` alone (even with
    `1 < oblX2 x 3` and `F.f 3 (x 6) < F.f 3 (x 2)`) does **not** imply
    `F.f 7 (x 0) < F.f 7 (x 4)`; explicit rational counterexample with `F.f 7 (x 4) < F.f 7 (x 0)`
    and `⟪F.N 4, a2t7V3 F⟫ < 0`.
  - `f7_x4_gt_x0_of_a4_le_one` and `f7_x4_gt_x0`: the inequality holds under `CbarIn x`
    plus `oblX0 x 4 ≤ 1` (or the exact affine condition
    `omega3 x * (oblX0 x 4 - 1) < oblX2 x 4 + oblX6 x 4`).
- **GZ2 (`phi4_v3_pos`):**
  - `a2t7V3 F := (-F.f 3 (x 6)) • (x 3 - x 2) + F.f 3 (x 2) • (x 3 - x 6)`: the `0345`
    crossing ray on `A2.t7` (`⟪F.N 3, a2t7V3 F⟫ = 0` and `⟪F.N 7, a2t7V3 F⟫ = 0`).
  - `phi4_v3_identity` and `phi4_v3_pos_iff`: unconditionally for any `F : S0xFac 9 s0x_S24 x`,
    `0 < ⟪F.N 4, a2t7V3 F⟫ ↔ F.f 7 (x 0) < F.f 7 (x 4)`.
  - `phi4_v3_pos` and `phi4_v3_pos_of_a4_le_one`: `0 < ⟪F.N 4, a2t7V3 F⟫` under the
    exact extra condition (or `CbarIn x ∧ oblX0 x 4 ≤ 1`).
- Joint rational satisfiability example for `f7_x4_gt_x0_of_a4_le_one` and `phi4_v3_pos_of_a4_le_one`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## GZ1: Exact characterization of `F.f 7 (x 0) < F.f 7 (x 4)` -/

theorem f7_x0_eq (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) = (1 + omega3 x) * F.f 7 (x 1) := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e3 := fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  have heq3 := T.eq3
  have hmul : oblX0 x 3 * (F.f 7 (x 0) - (1 + omega3 x) * F.f 7 (x 1)) = 0 := by
    linear_combination -e3 + F.f 7 (x 1) * heq3
  have hsub : F.f 7 (x 0) - (1 + omega3 x) * F.f 7 (x 1) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left ha3.ne'
  linarith

theorem f7_x4_eq (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 4) = (1 - oblX2 x 4 - oblX6 x 4 + omega3 x * oblX0 x 4) * F.f 7 (x 1) := by
  have e4 := fac_eval F 7 4
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
  have h70 : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    linarith [f7_x0_eq F]
  rw [h70] at e4
  linear_combination e4

theorem f7_x0_lt_x4_iff (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) < F.f 7 (x 4) ↔
      omega3 x * (oblX0 x 4 - 1) < oblX2 x 4 + oblX6 x 4 := by
  have hf71 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hdiff : F.f 7 (x 4) - F.f 7 (x 0) =
      (oblX2 x 4 + oblX6 x 4 - omega3 x * (oblX0 x 4 - 1)) * (-F.f 7 (x 1)) := by
    rw [f7_x0_eq F, f7_x4_eq F]
    ring
  rw [← sub_pos, hdiff, mul_pos_iff_of_pos_right hf71, sub_pos]

theorem f7_x0_lt_x4_iff_omega (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) < F.f 7 (x 4) ↔
      (omega3 x * omega4 x - 1) * oblX2 x 4 < (omega3 x + 1) * oblX6 x 4 := by
  rw [f7_x0_lt_x4_iff F]
  have heq4 : oblX0 x 4 - 1 = omega4 x * oblX2 x 4 - oblX6 x 4 := by
    linarith [(type24OfFac F).eq4]
  rw [heq4]
  constructor <;> intro h <;> linarith

/-- Under `0 < omega3 x` (e.g. `CbarIn x`) and the extra condition `oblX0 x 4 ≤ 1`,
`F.f 7 (x 0) < F.f 7 (x 4)` holds. -/
theorem f7_x4_gt_x0_of_a4_le_one (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (ha4 : oblX0 x 4 ≤ 1) : F.f 7 (x 0) < F.f 7 (x 4) := by
  rw [f7_x0_lt_x4_iff F]
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have h1 : omega3 x * (oblX0 x 4 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hC.1.le (sub_nonpos.mpr ha4)
  linarith

/-- Under the exact affine extra condition `omega3 x * (oblX0 x 4 - 1) < oblX2 x 4 + oblX6 x 4`,
`F.f 7 (x 0) < F.f 7 (x 4)` holds. -/
theorem f7_x4_gt_x0 (F : S0xFac 9 s0x_S24 x)
    (h_extra : omega3 x * (oblX0 x 4 - 1) < oblX2 x 4 + oblX6 x 4) :
    F.f 7 (x 0) < F.f 7 (x 4) :=
  (f7_x0_lt_x4_iff F).mpr h_extra

/-! ## GZ2: `a2t7V3` and `phi4_v3_pos` -/

/-- The `0345` crossing ray on `A2.t7`:
`(-F.f 3 (x 6)) • (x 3 - x 2) + F.f 3 (x 2) • (x 3 - x 6)`
`= (F.f 3 (x 2) - F.f 3 (x 6)) • (x 3 - x 2) + (-F.f 3 (x 2)) • (x 6 - x 2)`. -/
noncomputable def a2t7V3 (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (-F.f 3 (x 6)) • (x 3 - x 2) + F.f 3 (x 2) • (x 3 - x 6)

theorem a2t7V3_eq_segment (F : S0xFac 9 s0x_S24 x) :
    a2t7V3 F = (F.f 3 (x 2) - F.f 3 (x 6)) • (x 3 - x 2) + (-F.f 3 (x 2)) • (x 6 - x 2) := by
  unfold a2t7V3
  rw [sub_smul, neg_smul]
  have h : x 3 - x 6 = (x 3 - x 2) - (x 6 - x 2) := by abel
  rw [h, smul_sub]
  module

theorem a2t7V3_eq_pt7W (F : S0xFac 9 s0x_S24 x) :
    a2t7V3 F = (-F.f 3 (x 6)) •
      ((1 - F.f 3 (x 2) / F.f 3 (x 6)) • (x 3 - x 2) +
        (F.f 3 (x 2) / F.f 3 (x 6)) • (x 6 - x 2)) := by
  have hf36 : F.f 3 (x 6) ≠ 0 := (F.neg 3 6 (by decide)).ne
  rw [a2t7V3_eq_segment F, smul_add, smul_smul, smul_smul]
  congr 2 <;> (field_simp [hf36]; try ring)

theorem a2t7V3_mem_ker3_ker7 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, a2t7V3 F⟫ = 0 ∧ ⟪F.N 7, a2t7V3 F⟫ = 0 := by
  unfold a2t7V3
  refine ⟨?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← F.hN 3 (x 3) (x 2), ← F.hN 3 (x 3) (x 6), F.zero 3 3 (by decide)]
    ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← F.hN 7 (x 3) (x 2), ← F.hN 7 (x 3) (x 6),
      F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    ring

/-- Exact algebraic identity relating `⟪F.N 4, a2t7V3 F⟫` and `F.f 7 (x 4) - F.f 7 (x 0)`:
`oblX2 x 4 * (-F.f 7 (x 1)) * ⟪F.N 4, a2t7V3 F⟫ =`
`  oblX0 x 3 * (-F.f 3 (x 6)) * (-F.f 4 (x 1)) * (F.f 7 (x 4) - F.f 7 (x 0))`. -/
theorem phi4_v3_identity (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * (-F.f 7 (x 1)) * ⟪F.N 4, a2t7V3 F⟫ =
      oblX0 x 3 * (-F.f 3 (x 6)) * (-F.f 4 (x 1)) * (F.f 7 (x 4) - F.f 7 (x 0)) := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf31 : F.f 3 (x 1) ≠ 0 := (F.neg 3 1 (by decide)).ne
  have h42 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have hmul : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1) - omega4 x * F.f 4 (x 1)) = 0 := by
      linear_combination -e4 + F.f 4 (x 1) * T.eq4
    have hsub : F.f 4 (x 2) - F.f 4 (x 1) - omega4 x * F.f 4 (x 1) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hb4.ne'
    linarith
  have h43 : F.f 4 (x 3) = (1 - oblX0 x 3 - oblX6 x 3 + omega4 x * oblX2 x 3) * F.f 4 (x 1) := by
    have e3 := fac_eval F 4 3
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3
    rw [h42] at e3
    linear_combination e3
  have h4_inner : ⟪F.N 4, a2t7V3 F⟫ =
      (F.f 3 (x 2) - F.f 3 (x 6)) * F.f 4 (x 3) + F.f 3 (x 6) * F.f 4 (x 2) := by
    unfold a2t7V3
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← F.hN 4 (x 3) (x 2), ← F.hN 4 (x 3) (x 6), F.zero 4 6 (by decide)]
    ring
  have e33 := fac_eval F 3 3
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
  have e34 := fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e34
  have h7diff : F.f 7 (x 4) - F.f 7 (x 0) =
      (oblX2 x 4 + oblX6 x 4 - omega3 x * (oblX0 x 4 - 1)) * (-F.f 7 (x 1)) := by
    rw [f7_x0_eq F, f7_x4_eq F]
    ring
  have hc3 : oblX6 x 3 = 1 + omega3 x * oblX0 x 3 - oblX2 x 3 := by linarith [T.eq3]
  have h4eq : oblX0 x 4 = 1 + omega4 x * oblX2 x 4 - oblX6 x 4 := by linarith [T.eq4]
  have hb4_f32 : oblX2 x 4 * F.f 3 (x 2) =
      (1 + omega4 x) * oblX2 x 4 * F.f 3 (x 1) - oblX6 x 4 * F.f 3 (x 6) := by
    rw [h4eq] at e34
    linarith
  have hb34_f36 : ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) *
        (oblX2 x 4 * F.f 3 (x 1)) =
      (oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) * F.f 3 (x 6) := by
    linear_combination -oblX2 x 4 * e33 - oblX2 x 3 * hb4_f32 + oblX2 x 4 * F.f 3 (x 1) * hc3
  have h43' : F.f 4 (x 3) =
      ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) * F.f 4 (x 1) := by
    rw [h43, hc3]; ring
  have hf42 : F.f 4 (x 2) = (1 + omega4 x) * F.f 4 (x 1) := by linarith
  rw [h4_inner, h7diff, h43', hf42, h4eq]
  have hL1 : oblX2 x 4 * ((F.f 3 (x 2) - F.f 3 (x 6)) *
        (((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) * F.f 4 (x 1)) +
        F.f 3 (x 6) * ((1 + omega4 x) * F.f 4 (x 1))) =
      ((1 + omega4 x) * ((oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) * F.f 3 (x 6)) -
        (oblX2 x 4 + oblX6 x 4) * ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) *
          F.f 3 (x 6) +
        oblX2 x 4 * (1 + omega4 x) * F.f 3 (x 6)) * F.f 4 (x 1) := by
    rw [← hb34_f36]
    linear_combination ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) * F.f 4 (x 1) * hb4_f32
  rw [mul_assoc, mul_comm (-F.f 7 (x 1)), ← mul_assoc, hL1, hc3]
  ring

/-- Unconditional equivalence: `0 < ⟪F.N 4, a2t7V3 F⟫ ↔ F.f 7 (x 0) < F.f 7 (x 4)`. -/
theorem phi4_v3_pos_iff (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 4, a2t7V3 F⟫ ↔ F.f 7 (x 0) < F.f 7 (x 4) := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf71 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hf36 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  have hf41 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hid := phi4_v3_identity F
  have hposL : 0 < oblX2 x 4 * (-F.f 7 (x 1)) := mul_pos hb4 hf71
  have hposR : 0 < oblX0 x 3 * (-F.f 3 (x 6)) * (-F.f 4 (x 1)) :=
    mul_pos (mul_pos ha3 hf36) hf41
  constructor <;> intro h
  · have h1 : 0 < oblX0 x 3 * (-F.f 3 (x 6)) * (-F.f 4 (x 1)) * (F.f 7 (x 4) - F.f 7 (x 0)) := by
      rw [← hid]; exact mul_pos hposL h
    have h2 : 0 < F.f 7 (x 4) - F.f 7 (x 0) := pos_of_mul_pos_right h1 hposR.le
    linarith
  · have h1 : 0 < oblX2 x 4 * (-F.f 7 (x 1)) * ⟪F.N 4, a2t7V3 F⟫ := by
      rw [hid]; exact mul_pos hposR (sub_pos.mpr h)
    exact pos_of_mul_pos_right h1 hposL.le

theorem phi4_v3_pos (F : S0xFac 9 s0x_S24 x)
    (h_extra : omega3 x * (oblX0 x 4 - 1) < oblX2 x 4 + oblX6 x 4) :
    0 < ⟪F.N 4, a2t7V3 F⟫ :=
  (phi4_v3_pos_iff F).mpr (f7_x4_gt_x0 F h_extra)

theorem phi4_v3_pos_of_a4_le_one (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (ha4 : oblX0 x 4 ≤ 1) :
    0 < ⟪F.N 4, a2t7V3 F⟫ :=
  (phi4_v3_pos_iff F).mpr (f7_x4_gt_x0_of_a4_le_one F hC ha4)

/-! ## Counterexample to unconditional `f7_x4_gt_x0` and `phi4_v3_pos` under `CbarIn ∧ OB1` -/

/-- **GZ1/GZ2 rational counterexample:** `CbarIn x ∧ H24K.SAT.OB1 x` (together with
`1 < oblX2 x 3` and `F.f 3 (x 6) < F.f 3 (x 2)`, so `a2t7V3 F` lies strictly in the
open `A2.t7` segment) do **not** imply `F.f 7 (x 0) < F.f 7 (x 4)` or `0 < ⟪F.N 4, a2t7V3 F⟫`. -/
theorem f7_x4_gt_x0_counterexample :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 1 < oblX2 x 3 ∧
      F.f 3 (x 6) < F.f 3 (x 2) ∧
      F.f 7 (x 4) < F.f 7 (x 0) ∧ ⟪F.N 4, a2t7V3 F⟫ < 0 := by
  let x : Fin 7 → ℝ³ := ![
    !₂[1, 0, 0],
    !₂[0, 0, 0],
    !₂[0, 1, 0],
    !₂[2, 4, 1],
    !₂[3, 1, 2],
    !₂[3/2, 5/2, 1/2],
    !₂[0, 0, 1]
  ]
  let N : Fin 9 → ℝ³ := ![
    !₂[0, 0, -1],
    !₂[0, -1, 0],
    !₂[1, 1, -6],
    !₂[1, 0, -1],
    !₂[1, -4, 1],
    !₂[-1, 0, 0],
    !₂[0, 1, -3],
    !₂[-2, 1, 1],
    !₂[-2, 1, 5]
  ]
  let c : Fin 9 → ℝ := ![0, 0, -1, -1, -1, 0, -1, -1, -5]
  let f : Fin 9 → ℝ³ → ℝ := fun t p => ⟪N t, p⟫ + c t
  have hN : ∀ t p q, ⟪N t, p - q⟫ = f t p - f t q := fun t p q => by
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
  have ha3 : oblX0 x 3 = 2 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have hb3 : oblX2 x 3 = 4 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have hc3 : oblX6 x 3 = 1 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha4 : oblX0 x 4 = 3 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have hb4 : oblX2 x 4 = 1 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have hc4 : oblX6 x 4 = 2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]
  have ha5 : oblX0 x 5 = 3/2 := by
    rw [oblX0, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hb5 : oblX2 x 5 = 5/2 := by
    rw [oblX2, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hc5 : oblX6 x 5 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [det3, cross, x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num
  have hw3 : omega3 x = 2 := by simp [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 x = 4 := by simp [omega4, ha4, hb4, hc4]; norm_num
  have hw5 : omega5 x = 6 := by simp [omega5, ha5, hb5, hc5]; norm_num
  have hC : CbarIn x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hw3]; norm_num
    · rw [hw4]; norm_num
    · rw [hw5]; norm_num
    · simp [Delta24, hw3, hw4, hw5]; norm_num
  have hOB1 : H24K.SAT.OB1 x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [x, PiLp.inner_apply, Fin.sum_univ_three]
  have hf_ineq : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N → F'.f = f →
      F'.f 3 (x 6) < F'.f 3 (x 2) ∧ F'.f 7 (x 4) < F'.f 7 (x 0) ∧ ⟪F'.N 4, a2t7V3 F'⟫ < 0 := by
    intro F' hFN hFf
    unfold a2t7V3
    rw [hFN, hFf]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [f, N, x, c, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  let F : S0xFac 9 s0x_S24 x :=
    { N := N, f := f, hN := fun t p q => (hN t p q).symm, zero := hzero, neg := hneg }
  obtain ⟨h36, h74, hv3⟩ := hf_ineq F rfl rfl
  exact ⟨x, F, hC, hOB1, by rw [hb3]; norm_num, h36, h74, hv3⟩

/-! ## Joint rational satisfiability for `f7_x4_gt_x0_of_a4_le_one` and `phi4_v3_pos_of_a4_le_one` -/

example :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ H24K.SAT.OB1 x ∧ 1 < oblX2 x 3 ∧
      F.f 3 (x 6) < F.f 3 (x 2) ∧ oblX0 x 4 ≤ 1 ∧
      F.f 7 (x 0) < F.f 7 (x 4) ∧ 0 < ⟪F.N 4, a2t7V3 F⟫ := by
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
  have hN : ∀ t p q, ⟪N t, p - q⟫ = f t p - f t q := fun t p q => by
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
  have hf_ineq : ∀ F' : S0xFac 9 s0x_S24 x, F'.N = N → F'.f = f →
      F'.f 3 (x 6) < F'.f 3 (x 2) ∧ F'.f 7 (x 0) < F'.f 7 (x 4) ∧ 0 < ⟪F'.N 4, a2t7V3 F'⟫ := by
    intro F' hFN hFf
    unfold a2t7V3
    rw [hFN, hFf]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [f, N, x, c, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  let F : S0xFac 9 s0x_S24 x :=
    { N := N, f := f, hN := fun t p q => (hN t p q).symm, zero := hzero, neg := hneg }
  obtain ⟨h36, h74, hv3⟩ := hf_ineq F rfl rfl
  exact ⟨x, F, hC, hOB1, by rw [hb3]; norm_num, h36, by rw [ha4], h74, hv3⟩

end Minimality.T24.Cell
