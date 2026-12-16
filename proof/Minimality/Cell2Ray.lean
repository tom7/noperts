import Minimality.Cell2Apex3
import Minimality.Type24WallFoot126

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell2Apex3

namespace Minimality.Cell2Ray

variable {x : Fin 7 → ℝ³}

/-- shifting `B` by `-δ` subtracts `δ (x2 - x1)` from the view. -/
theorem shift_inner (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (B C δ : ℝ) :
    ⟪F.N t, capView x 1 (B - δ) C⟫ = ⟪F.N t, capView x 1 B C⟫ + (-⟪F.N t, x 2 - x 1⟫) * δ := by
  have : capView x 1 (B - δ) C = capView x 1 B C - δ • (x 2 - x 1) := by
    unfold capView; module
  rw [this, inner_sub_right, real_inner_smul_right]; ring

theorem depC_shift (B C δ u0 u1 u2 : ℝ) :
    depC x (B - δ) C u0 u1 u2 =
      depC x B C u0 u1 u2 + (-(u1 * G11 x - u0 * h01 x - u2 * h12 x)) * δ := by
  unfold depC; ring

theorem omega3_mul (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
  have ha3 : 0 < oblX0 x 3 := (T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  unfold omega3; field_simp

/-- general ray identity: `p * ⟪N_t, (1, ω3 + k, -k)⟫`. -/
theorem ray_gen (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (k : ℝ) :
    oblX0 x 3 * ⟪F.N t, capView x 1 (omega3 x + k) (-k)⟫ =
      (F.f t (x 3) - F.f t (x 2)) + oblX6 x 3 * (F.f t (x 2) - F.f t (x 6)) +
        oblX0 x 3 * k * (F.f t (x 2) - F.f t (x 6)) := by
  have ev := T24.M4.fac_eval F t 3
  have hω := omega3_mul F
  rw [T24.Belt.inner_cap]
  linear_combination (F.f t (x 2) - F.f t (x 1)) * hω - ev

theorem ray_f2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {k : ℝ} (hk : 0 < k) :
    0 < ⟪F.N 2, capView x 1 (omega3 x + k) (-k)⟫ := by
  rw [T24.Belt.inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide),
    T24.WallFoot126.f2_rel F]
  have h1 := F.neg 2 1 (by decide)
  have h3 := hC.1; have h5 := hC.2.2.1
  nlinarith [mul_pos h5 hk, mul_pos (mul_pos h5 hk) (neg_pos.2 h1), mul_pos h3 (neg_pos.2 h1),
    mul_pos hk (neg_pos.2 h1)]

theorem ray_f4 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {k : ℝ} (hk : 0 < k) :
    ⟪F.N 4, capView x 1 (omega3 x + k) (-k)⟫ < 0 := by
  rw [T24.Belt.inner_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide),
    T24.WallFoot126.f4_rel F]
  have h1 := F.neg 4 1 (by decide)
  have h34 : 1 < omega3 x * omega4 x := omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have h4 := hC.2.1
  have : 0 < (-F.f 4 (x 1)) * ((omega3 x * omega4 x - 1) + (omega4 x + 1) * k) :=
    mul_pos (by linarith) (by nlinarith)
  nlinarith

theorem ray_f6 (F : S0xFac 9 s0x_S24 x) {k : ℝ} (hk : 0 < k) (hr : 0 < oblX6 x 3) :
    0 < ⟪F.N 6, capView x 1 (omega3 x + k) (-k)⟫ := by
  have ha3 : 0 < oblX0 x 3 := (T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have e := ray_gen F 6 k
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e
  have h6 := F.neg 6 6 (by decide)
  have : 0 < oblX0 x 3 * ⟪F.N 6, capView x 1 (omega3 x + k) (-k)⟫ := by
    rw [e]; nlinarith [mul_pos ha3 hk, mul_pos (mul_pos ha3 hk) (neg_pos.2 h6),
      mul_pos hr (neg_pos.2 h6)]
  exact (mul_pos_iff_of_pos_left ha3).1 this

theorem ray_f8 (F : S0xFac 9 s0x_S24 x) {k : ℝ} (hk : 0 < k) (hr : 1 ≤ oblX6 x 3) :
    ⟪F.N 8, capView x 1 (omega3 x + k) (-k)⟫ < 0 := by
  have ha3 : 0 < oblX0 x 3 := (T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have e := ray_gen F 8 k
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e
  have h2 := F.neg 8 2 (by decide)
  have : oblX0 x 3 * ⟪F.N 8, capView x 1 (omega3 x + k) (-k)⟫ < 0 := by
    rw [e]; nlinarith [mul_pos ha3 hk, mul_pos (mul_pos ha3 hk) (neg_pos.2 h2),
      mul_nonneg (sub_nonneg.2 hr) (neg_pos.2 h2).le]
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg ha3.le hc]

theorem ray_f7 (F : S0xFac 9 s0x_S24 x) (k δ : ℝ) :
    ⟪F.N 7, capView x 1 (omega3 x + k - δ) (-k)⟫ = F.f 7 (x 1) * δ := by
  rw [T24.WallFoot126.cap_f7]; ring

/-- Cell 2 closer on the ray `B = ω3 + k - δ`, `δ -> 0+` (Carbon A568).  `H1`, `H2` are the apex
height rows, `f3` the row `0345` at the ray. -/
theorem cell2ray_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (k : ℝ) (hk : 0 < k)
    (hr : 1 ≤ oblX6 x 3)
    (f3 : 0 < ⟪F.N 3, capView x 1 (omega3 x + k) (-k)⟫)
    (H1 : (1 - oblX0 x 3) * k < oblX6 x 3)
    (H2 : oblX0 x 4 * k + oblX6 x 4 < oblX0 x 3 * k + oblX6 x 3) :
    depC x (omega3 x + k) (-k) (0 - oblX0 x 3) (1 - oblX2 x 3) (0 - oblX6 x 3) ≤ 0 ∨
    0 ≤ depC x (omega3 x + k) (-k) (oblX0 x 4 - oblX0 x 3) (oblX2 x 4 - oblX2 x 3)
      (oblX6 x 4 - oblX6 x 3) ∨
    0 ≤ depC x (omega3 x + k) (-k) (1 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) ∨
    0 ≤ depC x (omega3 x + k) (-k) (0 - oblX0 x 3) (0 - oblX2 x 3) (0 - oblX6 x 3) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r2, r4, r0, r1⟩ := hcon
  have hC : CbarIn x := h.1
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := by linarith
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hB0 : 0 < omega3 x + k := by linarith [hC.1]
  have g2 := ray_f2 F hC hk
  have g4 := ray_f4 F hC hk
  have g6 := ray_f6 F hk hr0
  have g8 := ray_f8 F hk hr
  have n7 : 0 < -(F.f 7 (x 1)) := neg_pos.2 (F.neg 7 1 (by decide))
  have s := fun t : Fin 9 => fun δ : ℝ => shift_inner F t (omega3 x + k) (-k) δ
  have e2 := T24.Belt.ev_pos _ (-⟪F.N 2, x 2 - x 1⟫) g2
  have e3 := T24.Belt.ev_pos _ (-⟪F.N 3, x 2 - x 1⟫) f3
  have e4 := T24.Belt.ev_neg _ (-⟪F.N 4, x 2 - x 1⟫) g4
  have e6 := T24.Belt.ev_pos _ (-⟪F.N 6, x 2 - x 1⟫) g6
  have e8 := T24.Belt.ev_neg _ (-⟪F.N 8, x 2 - x 1⟫) g8
  have eB := T24.Belt.ev_pos (omega3 x + k) (-1) hB0
  have d2 := T24.Belt.ev_pos _ (-((1 - oblX2 x 3) * G11 x - (0 - oblX0 x 3) * h01 x
    - (0 - oblX6 x 3) * h12 x)) r2
  have d4 := T24.Belt.ev_neg _ (-((oblX2 x 4 - oblX2 x 3) * G11 x - (oblX0 x 4 - oblX0 x 3) * h01 x
    - (oblX6 x 4 - oblX6 x 3) * h12 x)) r4
  have d0 := T24.Belt.ev_neg _ (-((0 - oblX2 x 3) * G11 x - (1 - oblX0 x 3) * h01 x
    - (0 - oblX6 x 3) * h12 x)) r0
  have d1 := T24.Belt.ev_neg _ (-((0 - oblX2 x 3) * G11 x - (0 - oblX0 x 3) * h01 x
    - (0 - oblX6 x 3) * h12 x)) r1
  have eall := e2.and (e3.and (e4.and (e6.and (e8.and (eB.and (d2.and (d4.and (d0.and
    (d1.and T24.Belt.ev_gt0)))))))))
  obtain ⟨δ, q2, q3, q4, q6, q8, qB, p2, p4, p0, p1, hδ0⟩ := eall.exists
  have h0 : |(-k)| < |oblX0 x 3 * (-k) - oblX6 x 3| := by
    rw [abs_neg, abs_of_pos hk, abs_of_neg (by nlinarith)]; nlinarith
  have h4 : |oblX0 x 4 * (-k) - oblX6 x 4| < |oblX0 x 3 * (-k) - oblX6 x 3| := by
    rw [abs_of_neg (by nlinarith), abs_of_neg (by nlinarith)]; nlinarith
  have rr := cell2apex3_fail F h (omega3 x + k - δ) (-k) (by linarith) (by linarith)
    (by rw [s 2 δ]; linarith) (by rw [s 3 δ]; linarith) (by rw [s 4 δ]; linarith)
    (by rw [s 6 δ]; linarith)
    (by rw [ray_f7]; nlinarith [mul_pos n7 hδ0]) (by rw [s 8 δ]; linarith) h0 h4
  rw [depC_shift, depC_shift, depC_shift, depC_shift] at rr
  rcases rr with q | q | q | q <;> linarith

end Minimality.Cell2Ray
