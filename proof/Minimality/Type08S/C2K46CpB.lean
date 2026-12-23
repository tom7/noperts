module

public import Minimality.Type08S.C2K46CpA

@[expose] public section

set_option maxHeartbeats 1000000

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace
open Minimality Minimality.Type08Sp

namespace Minimality.Type08Sp.C2


set_option maxHeartbeats 8000000 in
theorem k54Cp_conv0 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p4 σ l m ea) - (k54Cp_p0 m)) ((k54Cp_p5 σ l m ea) - (k54Cp_p0 m)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ)^1 * (l)^2 * (17*σ^2*(l^2) + 40*σ^2 + 40)^1) / (2*(σ^2 + 1)) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p4,k54Cp_p5,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row0 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p4 σ l m ea) - (k54Cp_p0 m)) (cross (k54Cp_om σ l) (k54Cp_p0 m) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_row0_f0 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*σ/(2*(σ^2 + 1))) * 10 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 by positivity) hQ0
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p4,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row1 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p0 m) - (k54Cp_p5 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p0 m) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_row1_f1 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*σ/(2*(σ^2 + 1))) * 10 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 by positivity) hQ0
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p5,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_conv1 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p4 σ l m ea)) ((k54Cp_p0 m) - (k54Cp_p4 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^1 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1) / (2*(σ^2 + 1)^3) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p2,k54Cp_p4,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row2 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p4 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p4 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_det5 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hQ1 := k54Cp_Cp_det6 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*(l^2*σ^2 + 2*σ^2 + 2)/(2*(σ^2 + 1)^3)) * 20 * (σ^2 + 1)^2 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1 by positivity) (mul_pos hQ0 hQ1)
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p4,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row3 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p4 σ l m ea) - (k54Cp_p0 m)) (cross (k54Cp_om σ l) (k54Cp_p4 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_row3_f2 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2/(4*(σ^2 + 1)^2)) * 40 * (σ^2 + 1)^1 * (σ)^1 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 by positivity) hQ0
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p4,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_conv2 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p3 σ l m ea) - (k54Cp_p2 σ l m ea)) ((k54Cp_p4 σ l m ea) - (k54Cp_p2 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1) / (2*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p3,k54Cp_p4,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row4 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p3 σ l m ea) - (k54Cp_p2 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p2 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_det5 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hQ1 := k54Cp_Cp_det6 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*(l^2*σ^2 + 4*σ^2 + 4)/(4*(σ^2 + 1)^3)) * 20 * (σ^2 + 1)^2 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1 by positivity) (mul_pos hQ0 hQ1)
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p3,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row5 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p4 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p2 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_det5 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hQ1 := k54Cp_Cp_det6 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*(l^2*σ^2 + 2*σ^2 + 2)/(2*(σ^2 + 1)^3)) * 20 * (σ^2 + 1)^2 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1 by positivity) (mul_pos hQ0 hQ1)
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p4,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_conv3 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p5 σ l m ea) - (k54Cp_p3 σ l m ea)) ((k54Cp_p2 σ l m ea) - (k54Cp_p3 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1) / (2*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p3,k54Cp_p5,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row6 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p5 σ l m ea) - (k54Cp_p3 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p3 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_det5 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hQ1 := k54Cp_Cp_det6 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*σ*(l^2*σ^2 + 2*σ^2 + 2)/(4*(σ^2 + 1)^3)) * 20 * (σ^2 + 1)^2 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1 by positivity) (mul_pos hQ0 hQ1)
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p3,k54Cp_p5,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row7 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p3 σ l m ea) - (k54Cp_p2 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p3 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_det5 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hQ1 := k54Cp_Cp_det6 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*σ*(l^2*σ^2 + 4*σ^2 + 4)/(4*(σ^2 + 1)^3)) * 20 * (σ^2 + 1)^2 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1 by positivity) (mul_pos hQ0 hQ1)
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p3,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_conv4 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p0 m) - (k54Cp_p5 σ l m ea)) ((k54Cp_p3 σ l m ea) - (k54Cp_p5 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^1 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^1) / (4*(σ^2 + 1)^3) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p3,k54Cp_p5,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row8 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p0 m) - (k54Cp_p5 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p5 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_row8_f3 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*σ/(4*(σ^2 + 1)^2)) * 40 * (σ^2 + 1)^1 * (σ^2*(l^2) + 2*σ^2 + 2)^1 by positivity) hQ0
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p5,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_row9 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : l^2*(1-σ^2) ≤ 4*(1+σ^2)) (hR2 : l^2*σ^2*(σ^2-1) < 4*(1+σ^2)) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    0 < det3 ((k54Cp_p5 σ l m ea) - (k54Cp_p3 σ l m ea)) (cross (k54Cp_om σ l) (k54Cp_p5 σ l m ea) + (k54Cp_ta σ l m)) (k54Cp_w σ l ea) := by
  have hQ0 := k54Cp_Cp_row9_f4 σ (l^2) hσ (by positivity) hR1 hR2 hp hq
  have hpos := mul_pos (show 0 < m^2 * (l^2*σ*(l^2*σ^2 + 2*σ^2 + 2)/(2*(σ^2 + 1)^3)) * 10 * (σ^2 + 1)^1 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (5*σ^2*(l^2) + 13*σ^2 + 13)^1 by positivity) hQ0
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p3,k54Cp_p5,k54Cp_om,k54Cp_ta,k54Cp_w, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two, cross_apply_zero, cross_apply_one, cross_apply_two]
  field_simp
  simp only [k54Cp_c1,k54Cp_c2,k54Cp_c3,k54Cp_c4,k54Cp_c5]
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int1tri {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p0 m)) ((k54Cp_p3 σ l m ea) - (k54Cp_p0 m)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (10*σ^2*(l^2) + 23*σ^2 + 23)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (4*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p2,k54Cp_p3,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int1e1 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p0 m)) ((k54Cp_p1 m ea) - (k54Cp_p0 m)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^1 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (2*(σ^2 + 1)^3) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p1,k54Cp_p2,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int1e2 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p3 σ l m ea) - (k54Cp_p2 σ l m ea)) ((k54Cp_p1 m ea) - (k54Cp_p2 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 5 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (2*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p1,k54Cp_p2,k54Cp_p3,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int1e3 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p0 m) - (k54Cp_p3 σ l m ea)) ((k54Cp_p1 m ea) - (k54Cp_p3 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^1 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (4*(σ^2 + 1)^3) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p1,k54Cp_p3,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int6tri {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p0 m)) ((k54Cp_p3 σ l m ea) - (k54Cp_p0 m)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (10*σ^2*(l^2) + 23*σ^2 + 23)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (4*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p2,k54Cp_p3,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int6e1 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p2 σ l m ea) - (k54Cp_p0 m)) ((k54Cp_p6 σ l m ea) - (k54Cp_p0 m)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 1 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (8*σ^2*(l^2) + 19*σ^2 + 19)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (8*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p2,k54Cp_p6,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int6e2 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p3 σ l m ea) - (k54Cp_p2 σ l m ea)) ((k54Cp_p6 σ l m ea) - (k54Cp_p2 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 3 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (σ^2*(l^2) + 2*σ^2 + 2)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (8*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p2,k54Cp_p3,k54Cp_p6,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
theorem k54Cp_int6e3 {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) :
    0 < det3 ((k54Cp_p0 m) - (k54Cp_p3 σ l m ea)) ((k54Cp_p6 σ l m ea) - (k54Cp_p3 σ l m ea)) (k54Cp_w σ l ea) := by
  have hpos : 0 < (m^2 * 3 * (σ^2 + 1)^3 * (σ)^1 * (l)^2 * (3*σ^2*(l^2) + 7*σ^2 + 7)^1 * (σ^2*(l^2) + 4*σ^2 + 4)^2) / (8*(σ^2 + 1)^6) := by positivity
  refine lt_of_lt_of_eq hpos ?_
  subst hea
  simp only [k54Cp_p0,k54Cp_p3,k54Cp_p6,k54Cp_w,det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, pt_two]
  field_simp
  ring

theorem k54Cp_regions {σ l ea : ℝ} (hσ : 0 < σ) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : ea ≤ σ^2 * (2 + ea)) (hR2 : ea * σ^2 < 2 + ea) :
    l^2*(1-σ^2) ≤ 4*(1+σ^2) ∧ l^2*σ^2*(σ^2-1) < 4*(1+σ^2) := by
  have hD : 0 < 1 + σ^2 := by positivity
  have hea' : 2*(1+σ^2)*ea = l^2*σ^2 := by rw [hea]; field_simp
  have h3 : 2*(1+σ^2)*ea*σ^2 = l^2*σ^2*σ^2 := by rw [hea']
  have hs2 : 0 < σ^2 := by positivity
  constructor
  · by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_left hR1 (by positivity : (0:ℝ) ≤ 2*(1+σ^2))
    have h2 := mul_pos hs2 (sub_pos.2 h)
    linarith
  · have h1 := mul_lt_mul_of_pos_left hR2 (by positivity : (0:ℝ) < 2*(1+σ^2))
    linarith

set_option maxHeartbeats 8000000 in
theorem a2mc_Cp {σ l m ea : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hm : 0 < m) (hea : ea = l^2*σ^2/(2*(1+σ^2))) (hR1 : ea ≤ σ^2 * (2 + ea)) (hR2 : ea * σ^2 < 2 + ea) (hp : 2 ≤ 3 * σ^2) (hq : σ^2 ≤ 5) :
    IsRupert (V8 (k54Cp_p1 m ea) (k54Cp_p6 σ l m ea) (k54Cp_p4 σ l m ea) (k54Cp_p3 σ l m ea) (k54Cp_p5 σ l m ea) (k54Cp_p2 σ l m ea) (k54Cp_p0 m)) := by
  obtain ⟨hr1, hr2⟩ := k54Cp_regions hσ hea hR1 hR2
  refine isRupert_of_tiltCert _ (k54Cp_w σ l ea) ?_ (k54Cp_om σ l) (k54Cp_ta σ l m) ?_
  · intro h
    have h1 := congrArg (fun v : ℝ³ => v 1) h
    simp only [k54Cp_w, pt_one] at h1
    simp at h1
    linarith
  · intro x hx
    simp only [V8, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left
      exact ⟨(k54Cp_p5 σ l m ea), by simp [V8], (k54Cp_p4 σ l m ea), by simp [V8], k54Cp_conv0 hσ hl hm hea, k54Cp_row0 hσ hl hm hea hr1 hr2 hp hq, k54Cp_row1 hσ hl hm hea hr1 hr2 hp hq⟩
    · right
      exact ⟨(k54Cp_p0 m), by simp [V8], (k54Cp_p2 σ l m ea), by simp [V8], (k54Cp_p3 σ l m ea), by simp [V8], k54Cp_int1tri hσ hl hm hea, k54Cp_int1e1 hσ hl hm hea, k54Cp_int1e2 hσ hl hm hea, k54Cp_int1e3 hσ hl hm hea⟩
    · right
      exact ⟨(k54Cp_p0 m), by simp [V8], (k54Cp_p2 σ l m ea), by simp [V8], (k54Cp_p3 σ l m ea), by simp [V8], k54Cp_int6tri hσ hl hm hea, k54Cp_int6e1 hσ hl hm hea, k54Cp_int6e2 hσ hl hm hea, k54Cp_int6e3 hσ hl hm hea⟩
    · left
      exact ⟨(k54Cp_p0 m), by simp [V8], (k54Cp_p2 σ l m ea), by simp [V8], k54Cp_conv1 hσ hl hm hea, k54Cp_row2 hσ hl hm hea hr1 hr2 hp hq, k54Cp_row3 hσ hl hm hea hr1 hr2 hp hq⟩
    · left
      exact ⟨(k54Cp_p2 σ l m ea), by simp [V8], (k54Cp_p5 σ l m ea), by simp [V8], k54Cp_conv3 hσ hl hm hea, k54Cp_row6 hσ hl hm hea hr1 hr2 hp hq, k54Cp_row7 hσ hl hm hea hr1 hr2 hp hq⟩
    · left
      exact ⟨(k54Cp_p3 σ l m ea), by simp [V8], (k54Cp_p0 m), by simp [V8], k54Cp_conv4 hσ hl hm hea, k54Cp_row8 hσ hl hm hea hr1 hr2 hp hq, k54Cp_row9 hσ hl hm hea hr1 hr2 hp hq⟩
    · left
      exact ⟨(k54Cp_p4 σ l m ea), by simp [V8], (k54Cp_p3 σ l m ea), by simp [V8], k54Cp_conv2 hσ hl hm hea, k54Cp_row4 hσ hl hm hea hr1 hr2 hp hq, k54Cp_row5 hσ hl hm hea hr1 hr2 hp hq⟩

end Minimality.Type08Sp.C2
