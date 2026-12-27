module

public import Minimality.Type29.NeedleMotion
public import Minimality.Type29.G10Core
public import Minimality.Type29.NeedleBounds

@[expose] public section

set_option autoImplicit false

/-!
# Type 29: from the rows to the bounds of a needle

The rows in terms of the components `Np`, `Mp`, `Lp` of `F` and `P` perpendicular to `Y`.  With numerical ranges for the letters they give `NeedleBounds`.
-/

namespace G10.Par

theorem zA_eq (P : Par) : P.zA = P.k * P.w - (P.l + P.q) * P.x + P.nu := by par_simp; ring

theorem one_sub_z (P : Par) : 1 - P.zO = P.δ + P.h * (P.x - P.w) := by par_simp; ring

theorem zQ_eq (P : Par) : P.zQ = P.nu + P.r * P.x + P.J := rfl

namespace Rows
open Minimality.H29.NeedleMotion

variable {P : Par} (R : Rows P)
include R

theorem q_pos : 0 < P.q := by have := mul_pos (sub_pos.2 R.hg1) R.hl0; par_simp; linarith

theorem lq_lt : P.l + P.q < P.k := by have := R.hd0; par_simp at *; linarith

theorem J_pos : 0 < P.J := pos_of_mul_pos_right ((mul_pos R.hr0 R.hf0).trans R.hqJ) R.q_pos.le

theorem la_eq : P.l * P.a = P.h * (1 + P.l) := by have := R.hl0.ne'; simp only [Par.a, Par.S]; field_simp

/-- `s f ≤ t`, so `r f < l`. -/
theorem rf_lt : P.r * P.f < P.l := by
  have h1 := R.ht1
  have h2 : P.l * P.t = P.l * P.J + P.r * P.f := by have := R.hl0.ne'; simp only [Par.t]; field_simp
  linarith [mul_pos R.hl0 (sub_pos.2 h1), mul_pos R.hl0 R.J_pos]

theorem row_UY : P.zQ ≤ P.nu + P.w := by linarith [P.zQ_eq, R.hQZ]

theorem row_OY : P.w * (1 - P.zO) ≤ P.h * (P.Lp - P.Mp) := by have := R.hOYP; par_simp at *; linarith

theorem row_OA : (P.k - P.q) * P.Mp + (P.k - P.h) * (P.Lp - P.Mp) ≤ (P.zO - P.zA) * P.w := by have := R.hOAP; par_simp at *; linarith

theorem row_AXn (hν : P.nu ≤ 0) : P.l * (P.k * P.Mp - P.q * P.Np) ≤ -P.nu * P.zA := by have := R.hnuneg hν; par_simp at *; linarith

theorem row_CP : (1 - P.zQ) * P.w ≤ (P.l + P.r) * P.Mp := by have := R.hYQP; par_simp at *; linarith

theorem row_BC : P.r * (P.l + P.r) * P.Np ≤ (P.zQ - P.nu) * (1 - P.zQ) := by have := R.hXQ; par_simp at *; linarith

theorem row_AZ : ((P.l + P.q) * P.x + (1 - P.k) * P.w) * (P.k * P.zO - P.h * P.zA) ≤
    P.h * (P.k - P.q) * ((P.l + P.q) * P.Np + (1 - P.k) * P.Mp) := by have := R.hAZOA; par_simp at *; linarith

theorem row_ZV : P.Lp ≤ P.Mp + P.l * (P.Np - P.Mp) := by have := R.hZV; par_simp at *; linarith

theorem row_ZY : P.h * (1 + P.l) * P.w ≤ P.l * (P.zO - P.h * (P.w + P.nu)) := by
  have h1 := R.haZ
  have h2 : P.gram P.Zv P.Yv = P.nu + P.w := by par_simp; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 R.hl0.le
  have h4 : P.l * P.b = P.l * (1 - P.δ) - P.h * P.f := by have := R.hl0.ne'; simp only [Par.b]; field_simp
  have h5 : P.l * (P.a * (P.nu + P.w)) = P.h * (1 + P.l) * (P.nu + P.w) := by rw [← R.la_eq]; ring
  rw [h4, h5] at h3
  par_simp at *; linarith

theorem row_AC : (P.l + P.r) * (P.k * P.Mp - P.q * P.Np) ≤ (1 - P.zQ) * P.zA := by have := R.hAC; par_simp at *; linarith

/-- `1 - δ = b + (a - h) f` is positive. -/
theorem pδ_lt : P.δ < 1 := by
  have h4 : P.l * P.b = P.l * (1 - P.δ) - P.h * P.f := by have := R.hl0.ne'; simp only [Par.b]; field_simp
  exact sub_pos.1 (pos_of_mul_pos_right (by linarith [mul_pos R.hl0 R.hb0, mul_pos R.hh0 R.hf0]) R.hl0.le)

/-- The edge 01, multiplied by `l`. -/
theorem row_E01 : (1 - P.zQ) * (P.h * (1 + P.l)) ≤ (P.l + P.r) * (P.zO + P.h * (1 - (P.nu + P.w))) := by
  have hl := R.hl0.ne'
  have h1 := mul_le_mul_of_nonneg_left R.hE01 R.hl0.le
  have h2 : P.l * ((1 - P.t) * P.a) = (1 - P.J - P.r * (P.f / P.l)) * (P.h * (1 + P.l)) := by simp only [Par.t, Par.a, Par.S]; field_simp; ring
  have h3 : P.l * ((1 + P.r / P.l) * (P.b + P.h)) = (P.l + P.r) * (1 - P.δ - P.h * (P.f / P.l) + P.h) := by simp only [Par.b]; field_simp
  rw [h2, h3] at h1
  have h4 : P.f = P.l * (P.f / P.l) := by field_simp
  generalize P.f / P.l = u at h1 h4
  par_simp; rw [h4]; linarith

/-! ### Consequences -/

theorem z_lt : P.zO < 1 := by linarith [P.one_sub_z, R.hδ0, mul_nonneg R.hh0.le (sub_nonneg.2 R.hwx)]

theorem y_gt : P.nu + P.r * P.x < P.zQ := by linarith [P.zQ_eq, R.J_pos]

theorem x_pos : 0 < P.x := pos_of_mul_pos_right (a := 1 - P.r) (by linarith [R.hQZ, R.hwx, R.J_pos]) (sub_pos.2 R.hr1).le

theorem w_pos : 0 < P.w := by linarith [R.hQZ, R.J_pos, mul_pos R.hr0 R.x_pos]

theorem M_le_L : P.Mp ≤ P.Lp :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_right ((mul_pos R.w_pos (sub_pos.2 R.z_lt)).le.trans R.row_OY) R.hh0)

theorem M_le_N : P.Mp ≤ P.Np :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_right (show 0 ≤ P.l * (P.Np - P.Mp) by linarith [R.row_ZV, R.M_le_L]) R.hl0)

/-- `a w ≤ 1`. -/
theorem aw_le : P.a * P.w ≤ 1 := by
  refine le_of_mul_le_mul_left ?_ R.hl0
  have h1 : P.l * (P.a * P.w) = P.h * (1 + P.l) * P.w := by rw [← R.la_eq]; ring
  rw [h1]
  rcases le_total 0 (P.nu + P.w) with h2 | h2
  · linarith [R.row_ZY, mul_pos R.hl0 (sub_pos.2 R.z_lt), mul_nonneg R.hl0.le (mul_nonneg R.hh0.le h2)]
  · have h3 : P.l * P.b = P.l * (1 - P.δ) - P.h * P.f := by have := R.hl0.ne'; simp only [Par.b]; field_simp
    have h4 := mul_pos R.hl0 (sub_pos.2 R.z_lt)
    have h5 := mul_pos R.hl0 R.hb0
    have h6 := mul_nonneg R.hh0.le (neg_nonneg.2 h2)
    par_simp at *; linarith

theorem M_pos (hw : P.w < 1) (hν : P.nu ≤ 0) : 0 < P.Mp :=
  pos_of_mul_pos_right ((mul_pos (by linarith [R.row_UY]) R.w_pos).trans_le R.row_CP) (add_pos R.hl0 R.hr0).le

theorem rN_le (hν : P.nu ≤ 0) (hw : P.w < 1) : P.r * (P.l + P.r) * P.Np ≤ (1 - P.zQ) * P.w := by
  linarith [R.row_BC, mul_le_mul_of_nonneg_right (show P.zQ - P.nu ≤ P.w by linarith [R.row_UY]) (show 0 ≤ 1 - P.zQ by linarith [R.row_UY])]

theorem rN_le_M (hν : P.nu ≤ 0) (hw : P.w < 1) : P.r * P.Np ≤ P.Mp :=
  le_of_mul_le_mul_left (by linarith [R.rN_le hν hw, R.row_CP]) (add_pos R.hl0 R.hr0)

/-- **The rows and numerical ranges give `NeedleBounds`.** -/
theorem needleBounds (hν : P.nu ≤ 0) (hk0 : 96 / 100 ≤ P.k) (hk1 : P.k ≤ 10255 / 10000)
    (hh : 436 / 1000 ≤ P.h ∨ (1 ≤ P.k ∧ P.k - P.l - P.q < P.r ∧ 1 - P.r ≤ P.h * (1 + P.l)))
    (hr0 : 3067 / 10000 ≤ P.r) (hl : P.l ≤ 1 / 25) (hlr : P.l ≤ 79 / 1000 * P.r) (hw : P.w ≤ 1 / 28)
    (hq : P.q * P.Np ≤ P.k * P.Mp + 79 / 1000 * P.r * P.Np) :
    NeedleBounds P.Np P.Mp P.Lp P.l P.r P.q P.h P.k P.w P.x P.nu P.zA P.zO P.zQ := by
  have hl0 := R.hl0
  have hw0 := R.w_pos
  have hw1 : P.w < 1 := by linarith
  have hy1 : 0 < 1 - P.zQ := by linarith [R.row_UY]
  have ha : 0 < P.l + P.r := by linarith
  have hη : -(79 / 1000 * P.w) ≤ P.zA := by
    have h3 := mul_le_mul_of_nonneg_left hq ha.le
    refine le_of_mul_le_mul_left ?_ hy1
    linarith [R.rN_le hν hw1, R.row_AC]
  have hwl : P.w * (P.h * (1 + P.l)) ≤ 106 / 100 * P.l := by
    have h1 := R.row_ZY
    have h2 := mul_le_mul_of_nonneg_left R.hwx (show 0 ≤ P.l + P.q by linarith [R.q_pos])
    have h3 := mul_le_mul_of_nonneg_right (show P.k - (P.l + P.q) ≤ 1038 / 1000 by linarith [R.q_pos]) hw0.le
    have h4 : -(P.w + P.nu) ≤ 6 / 100 := by linarith [P.zA_eq]
    have h5 : P.h * -(P.w + P.nu) ≤ 6 / 100 := by
      have := mul_le_mul_of_nonneg_left h4 R.hh0.le; linarith [R.hh1]
    have h6 := mul_le_mul_of_nonneg_left (show P.zO - P.h * (P.w + P.nu) ≤ 106 / 100 by linarith [R.z_lt]) hl0.le
    linarith
  exact
    { l_pos := hl0, l_le := hl, l_le_r := hlr, r_ge := hr0, r_le := R.hr1.le, h_pos := R.hh0, h_or := hh, h_le := R.hhk.le,
      h_le_one := R.hh1, k_ge := hk0, k_le := hk1, q_nonneg := R.q_pos.le, lq_le := R.lq_lt.le, w_pos := hw0
      w_le := hw, w_le_l := hwl, w_le_x := R.hwx, M_pos := R.M_pos hw1 hν
      M_le := R.M_le_N, M_le_L := R.M_le_L, L_le := R.row_ZV, ν_nonpos := hν, η_eq := P.zA_eq
      ν_lt_y := R.y_gt, y_le := R.row_UY, z_lt := R.z_lt, z_ge := R.row_OY, N_le := R.row_BC, M_ge := R.row_CP
      AX := R.row_AXn hν, AQ := R.row_AC, q_le := hq, OA := R.row_OA, AZ := R.row_AZ }

end Rows

end G10.Par
