module

public import Minimality.Type24FaceV3
public import Minimality.Type24CorePieces21

/-!
# Type 24 Core Pieces 23 (Task HI)

On the `U` branch (`0 < ⟪F.N 3, a2u x⟫`), `oblX2 x 4 < oblX2 x 3` (`b4 < b3`) holds
unconditionally on EVERY `F : S0xFac 9 s0x_S24 x` — without `CbarIn x`, `1 < oblX2 x 3`,
`c3 < c4`, `a3 < a4`, or `P2b`!

Main results:
- **`hi_minor34_pos`:** `oblX2 x 4 * oblX6 x 3 < oblX2 x 3 * oblX6 x 4` (`b3 * c4 > b4 * c3`)
  on every `F : S0xFac 9 s0x_S24 x` (from `F.f 4 (x 3) < 0`, `F.f 4 (x 4) = 0`, and facet `3`).
- **`hi_phi3u_minor_identity`:** exact algebraic identity
  `(b3 * c4 - b4 * c3) * ⟪F.N 3, a2u x⟫ + b3 * h236 x 4 * (-F.f 3 (x 1)) =
     h236 x 0 * (b3 - b4) * (-F.f 3 (x 1))`
  on every `F : S0xFac 9 s0x_S24 x`.
- **`b4_lt_b3_of_phi3u`:** from `F : S0xFac 9 s0x_S24 x` and `0 < ⟪F.N 3, a2u x⟫` alone,
  `oblX2 x 4 < oblX2 x 3` (since `0 < b3 * c4 - b4 * c3`, `0 < h236 x 4`, `0 < h236 x 0`,
  `0 < -F.f 3 (x 1)`, and `0 < b3`).
- **`hi_h236_lt_of_phi3u`:** immediate corollary `h236 x 4 < h236 x 0` (`h4 < h0`).
- **`hi_witness`:** explicit rational configuration satisfying all Task HI hypotheses jointly
  (`CbarIn x`, `S0xFac 9 s0x_S24 x`, `1 < oblX2 x 3`, `0 < ⟪F.N 3, a2u x⟫`,
  `oblX6 x 3 < oblX6 x 4`, `oblX0 x 3 < oblX0 x 4`,
  `(a4 - a3) + (b4 - b3) < omega5 x * (c4 - c3)`, and `oblX2 x 4 < oblX2 x 3`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## Helper: facet-3 evaluation in oblique coordinates -/

private lemma fac3_obl_eq (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : F.f 3 (x v) = 0) :
    (oblX0 x v + oblX2 x v + oblX6 x v - 1) * (-F.f 3 (x 1)) =
      oblX2 x v * (-F.f 3 (x 2)) + oblX6 x v * (-F.f 3 (x 6)) := by
  have hev := fac_eval F 3 v
  rw [hv, F.zero 3 0 (by decide)] at hev
  linear_combination -hev

private lemma fac4_obl_eval (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    F.f 4 (x v) = (oblX0 x v + oblX2 x v + oblX6 x v - 1) * (-F.f 4 (x 1)) -
      oblX2 x v * (-F.f 4 (x 2)) := by
  have hev := fac_eval F 4 v
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at hev
  linear_combination hev

/-- **Minor positivity (`minor34_pos`):** on every `F : S0xFac 9 s0x_S24 x`,
`oblX2 x 4 * oblX6 x 3 < oblX2 x 3 * oblX6 x 4` (`b3 * c4 > b4 * c3`). -/
theorem hi_minor34_pos (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * oblX6 x 3 < oblX2 x 3 * oblX6 x 4 := by
  have T := M4.type24OfFac F
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hf31 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hf36 : 0 < -F.f 3 (x 6) := neg_pos.mpr (F.neg 3 6 (by decide))
  have hf41 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hf42 : 0 < -F.f 4 (x 2) := neg_pos.mpr (F.neg 4 2 (by decide))
  have h33 := fac3_obl_eq F 3 (F.zero 3 3 (by decide))
  have h34 := fac3_obl_eq F 4 (F.zero 3 4 (by decide))
  have h44 := fac4_obl_eval F 4
  rw [F.zero 4 4 (by decide)] at h44
  have h43 := fac4_obl_eval F 3
  have h43lt : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have h4_ineq : (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * oblX2 x 4 <
      (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * oblX2 x 3 := by
    have hmul : ((oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * oblX2 x 4 -
        (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * oblX2 x 3) * (-F.f 4 (x 1)) =
        oblX2 x 4 * F.f 4 (x 3) := by
      linear_combination oblX2 x 3 * h44 - oblX2 x 4 * h43
    have hneg : ((oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * oblX2 x 4 -
        (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * oblX2 x 3) * (-F.f 4 (x 1)) < 0 := by
      rw [hmul]
      exact mul_neg_of_pos_of_neg hb4 h43lt
    have := (mul_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2])
    linarith
  have hprod : (oblX2 x 4 * oblX6 x 3 - oblX2 x 3 * oblX6 x 4) * (-F.f 3 (x 6)) =
      ((oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) * oblX2 x 4 -
        (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * oblX2 x 3) * (-F.f 3 (x 1)) := by
    linear_combination oblX2 x 3 * h34 - oblX2 x 4 * h33
  have hneg2 : (oblX2 x 4 * oblX6 x 3 - oblX2 x 3 * oblX6 x 4) * (-F.f 3 (x 6)) < 0 := by
    rw [hprod]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h4_ineq) hf31
  have := (mul_neg_iff.mp hneg2).resolve_left (fun h => by linarith [h.2])
  linarith

/-! ## Exact identity connecting `⟪F.N 3, a2u x⟫`, `minor34_pos`, `h236`, and `b3 - b4` -/

private lemma a2u_N3_mul_a3 (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * ⟪F.N 3, a2u x⟫ =
      oblX2 x 3 * (-F.f 3 (x 2)) + (1 - oblX2 x 3) * (-F.f 3 (x 6)) := by
  have e := congrArg (fun w => ⟪F.N 3, w⟫) (a2u_smul F)
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
    ← F.hN 3 (x 3) (x 2), ← F.hN 3 (x 6) (x 2), F.zero 3 3 (by decide), zero_sub] at e
  linarith

/-- **Exact algebraic identity:** on every `F : S0xFac 9 s0x_S24 x`,
`(b3 * c4 - b4 * c3) * ⟪F.N 3, a2u x⟫ + b3 * h236 x 4 * (-F.f 3 (x 1)) =
  h236 x 0 * (b3 - b4) * (-F.f 3 (x 1))`. -/
theorem hi_phi3u_minor_identity (F : S0xFac 9 s0x_S24 x) :
    (oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) * ⟪F.N 3, a2u x⟫ +
      oblX2 x 3 * h236 x 4 * (-F.f 3 (x 1)) =
      h236 x 0 * (oblX2 x 3 - oblX2 x 4) * (-F.f 3 (x 1)) := by
  have ha3 : 0 < oblX0 x 3 := (M4.type24OfFac F).X0_pos (by decide)
  have hω : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    rw [omega3]; field_simp
  have hu := a2u_N3_mul_a3 F
  have h33 := fac3_obl_eq F 3 (F.zero 3 3 (by decide))
  have h34 := fac3_obl_eq F 4 (F.zero 3 4 (by decide))
  have hh0 : h236 x 0 = 1 + omega3 x := (h236_vals (M4.type24OfFac F)).2.1
  have hh4 : h236 x 4 = 1 + omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 := rfl
  rw [hh0, hh4]
  apply mul_left_cancel₀ ha3.ne'
  linear_combination
    (oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) * hu -
    (oblX2 x 3 * oblX6 x 4 + oblX2 x 3 * oblX2 x 4 - oblX2 x 4) * h33 -
    oblX2 x 3 * (1 - oblX2 x 3 - oblX6 x 3) * h34 +
    (oblX2 x 3 * oblX0 x 4 - oblX2 x 3 + oblX2 x 4) * (-F.f 3 (x 1)) * hω

/-! ## Main theorem: `oblX2 x 4 < oblX2 x 3` from `0 < ⟪F.N 3, a2u x⟫` alone -/

/-- **Main theorem (`b4 < b3` on the `U` branch):** on every `F : S0xFac 9 s0x_S24 x`,
`0 < ⟪F.N 3, a2u x⟫` alone implies `oblX2 x 4 < oblX2 x 3`.
(`CbarIn x`, `1 < oblX2 x 3`, `c3 < c4`, `a3 < a4`, and `P2b` are not needed.) -/
theorem b4_lt_b3_of_phi3u (F : S0xFac 9 s0x_S24 x) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    oblX2 x 4 < oblX2 x 3 := by
  have T := M4.type24OfFac F
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (by decide)
  have hf31 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hf71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have hh0 : 0 < h236 x 0 := by
    have e := fac7_eq_h236 F 0
    have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
    nlinarith
  have hh4 : 0 < h236 x 4 := by
    have e := fac7_eq_h236 F 4
    have h74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    nlinarith
  have hmin : 0 < oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3 := sub_pos.mpr (hi_minor34_pos F)
  have hid := hi_phi3u_minor_identity F
  have hpos : 0 < h236 x 0 * (oblX2 x 3 - oblX2 x 4) * (-F.f 3 (x 1)) := by
    rw [← hid]
    exact add_pos (mul_pos hmin hN3) (mul_pos (mul_pos hb3 hh4) hf31)
  have hdiff : 0 < oblX2 x 3 - oblX2 x 4 := by
    by_contra hc; push Not at hc
    have hle : h236 x 0 * (oblX2 x 3 - oblX2 x 4) * (-F.f 3 (x 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hh0.le hc) hf31.le
    linarith
  linarith

/-- **Corollary (`h236_lt_of_phi3u`):** on every `F : S0xFac 9 s0x_S24 x`,
`0 < ⟪F.N 3, a2u x⟫` implies `h236 x 4 < h236 x 0`. -/
theorem hi_h236_lt_of_phi3u (F : S0xFac 9 s0x_S24 x) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    h236 x 4 < h236 x 0 := by
  have T := M4.type24OfFac F
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hf31 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have hf71 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have hh0 : 0 < h236 x 0 := by
    have e := fac7_eq_h236 F 0
    have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
    nlinarith
  have hmin : 0 < oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3 := sub_pos.mpr (hi_minor34_pos F)
  have hid := hi_phi3u_minor_identity F
  have hlt : oblX2 x 3 * h236 x 4 * (-F.f 3 (x 1)) <
      h236 x 0 * (oblX2 x 3 - oblX2 x 4) * (-F.f 3 (x 1)) := by
    linarith [mul_pos hmin hN3]
  have hlt2 : oblX2 x 3 * h236 x 4 < h236 x 0 * oblX2 x 3 := by
    have h1 : oblX2 x 3 * h236 x 4 < h236 x 0 * (oblX2 x 3 - oblX2 x 4) := by
      by_contra hc; push Not at hc
      nlinarith
    nlinarith
  nlinarith

/-! ## Joint rational witness for all Task HI hypotheses -/

private noncomputable def ex23_x : Fin 7 → ℝ³ := ![
  !₂[1, 0, 0],
  !₂[0, 0, 0],
  !₂[0, 1, 0],
  !₂[3/8, 7/4, 7/8],
  !₂[1/2, 1/2, 1],
  !₂[1/2, 2, 1/2],
  !₂[0, 0, 1]
]

private noncomputable def ex23_N : Fin 9 → ℝ³ := ![
  !₂[0, 0, -1],
  !₂[0, -1, 0],
  !₂[1, 1, -3],
  !₂[7, 1, 3],
  !₂[1, -1, 1],
  !₂[-1, 0, 0],
  !₂[-2, 1, 0],
  !₂[-13, 3, 3],
  !₂[-1, 1, 11]
]

private noncomputable def ex23_F : S0xFac 9 s0x_S24 ex23_x where
  f t p := ⟪ex23_N t, p⟫ + (![0, 0, -1, -7, -1, 0, -1, -3, -11] : Fin 9 → ℝ) t
  N := ex23_N
  hN t p q := by simp only [inner_sub_right]; ring
  zero t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex23_N, ex23_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  neg t v hv := by
    fin_cases t <;> fin_cases v <;>
      (try (exfalso; revert hv; decide)) <;>
      (simp [ex23_N, ex23_x, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

/-- **Joint rational witness for Task HI:** satisfies `CbarIn x`, `S0xFac 9 s0x_S24 x`,
`1 < oblX2 x 3`, `0 < ⟪F.N 3, a2u x⟫`, `oblX6 x 3 < oblX6 x 4`, `oblX0 x 3 < oblX0 x 4`,
`(oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3)`,
and `oblX2 x 4 < oblX2 x 3`. -/
theorem hi_witness :
    ∃ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
      CbarIn x ∧ 1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧
      oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧
      (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) <
        omega5 x * (oblX6 x 4 - oblX6 x 3) ∧
      oblX2 x 4 < oblX2 x 3 := by
  refine ⟨ex23_x, ex23_F, ?_⟩
  have hdet : det24 ex23_x = 1 := by
    simp [det24, vol3, ex23_x]
  have ha3 : oblX0 ex23_x 3 = 3/8 := by
    rw [oblX0, vol3, hdet]; simp [ex23_x]
  have hb3 : oblX2 ex23_x 3 = 7/4 := by
    rw [oblX2, vol3, hdet]; simp [ex23_x]
  have hc3 : oblX6 ex23_x 3 = 7/8 := by
    rw [oblX6, vol3, hdet]; simp [ex23_x]
  have ha4 : oblX0 ex23_x 4 = 1/2 := by
    rw [oblX0, vol3, hdet]; simp [ex23_x]
  have hb4 : oblX2 ex23_x 4 = 1/2 := by
    rw [oblX2, vol3, hdet]; simp [ex23_x]
  have hc4 : oblX6 ex23_x 4 = 1 := by
    rw [oblX6, vol3, hdet]; simp [ex23_x]
  have ha5 : oblX0 ex23_x 5 = 1/2 := by
    rw [oblX0, vol3, hdet]; simp [ex23_x]
  have hb5 : oblX2 ex23_x 5 = 2 := by
    rw [oblX2, vol3, hdet]; simp [ex23_x]
  have hc5 : oblX6 ex23_x 5 = 1/2 := by
    rw [oblX6, vol3, hdet]; simp [ex23_x]
  have hw3 : omega3 ex23_x = 13/3 := by rw [omega3, ha3, hb3, hc3]; norm_num
  have hw4 : omega4 ex23_x = 1 := by rw [omega4, ha4, hb4, hc4]; norm_num
  have hw5 : omega5 ex23_x = 3 := by rw [omega5, ha5, hb5, hc5]; norm_num
  have hD : 0 ≤ Delta24 ex23_x := by rw [Delta24, hw3, hw4, hw5]; norm_num
  have hN3 : 0 < ⟪ex23_F.N 3, a2u ex23_x⟫ := by
    have hmul : oblX0 ex23_x 3 * ⟪ex23_F.N 3, a2u ex23_x⟫ > 0 := by
      rw [a2u_N3_mul_a3 ex23_F, hb3]
      simp [ex23_F, ex23_N, ex23_x, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    exact pos_of_mul_pos_right hmul (by rw [ha3]; norm_num)
  refine ⟨⟨by rw [hw3]; norm_num, by rw [hw4]; norm_num, by rw [hw5]; norm_num, hD⟩,
    by rw [hb3]; norm_num, hN3, by rw [hc3, hc4]; norm_num, by rw [ha3, ha4]; norm_num,
    by rw [ha3, ha4, hb3, hb4, hc3, hc4, hw5]; norm_num, b4_lt_b3_of_phi3u ex23_F hN3⟩

end Minimality.T24.Cell
