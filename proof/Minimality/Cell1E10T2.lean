import Minimality.Cell1E10T
import Minimality.Cell1E9EP

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T Minimality.Cell1E10T Minimality.Cell1E9EP

namespace Minimality.Cell1E10T2

variable {x : Fin 7 → ℝ³}

/-- height above the base `6 -> 1`: `det3 (x v - x6) (x1 - x6) (cap α β γ) = det24 * (X_v β - Y_v α)`. -/
theorem det3_h61 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (α β γ : ℝ) :
    Split.det3 (x v - x 6) (x 1 - x 6) (capView x α β γ) =
      det24 x * (oblX0 x v * β - oblX2 x v * α) := by
  have T := T24.M4.type24OfFac F
  have e1 : x v - x 6 = (oblX0 x v - 0) • (x 0 - x 1) + (oblX2 x v - 0) • (x 2 - x 1) +
      (oblX6 x v - 1) • (x 6 - x 1) := by
    have := T.rep v; rw [this]; module
  have e2 : x 1 - x 6 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1) := by module
  rw [e1, e2, capView, Cell1E9EP.det3_frame, det24_eq]
  simp only [cd3]; ring

theorem ev_ht61 (F : S0xFac 9 s0x_S24 x) (δ : ℝ) (v w : Fin 7)
    (hlt : |det24 x * (oblX0 x v * 1 - oblX2 x v * (-(δ / Bt x δ)))| <
      |det24 x * (oblX0 x w * 1 - oblX2 x w * (-(δ / Bt x δ)))|) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |Split.det3 (x v - x 6) (x 1 - x 6) (Zv x δ + ε • F.N 2)| <
      |Split.det3 (x w - x 6) (x 1 - x 6) (Zv x δ + ε • F.N 2)| := by
  have hv : ∀ u : Fin 7, Split.det3 (x u - x 6) (x 1 - x 6) (Zv x δ) =
      det24 x * (oblX0 x u * 1 - oblX2 x u * (-(δ / Bt x δ))) := fun u => by
    unfold Zv; exact det3_h61 F u _ _ _
  filter_upwards [ev_abs_lt _ (Split.det3 (x v - x 6) (x 1 - x 6) (F.N 2)) _
    (Split.det3 (x w - x 6) (x 1 - x 6) (F.N 2)) hlt] with ε hε
  rw [Split.det3_add_smul, Split.det3_add_smul, hv, hv]; exact hε

/-- **E10_40_DEAD (pure form)**: on `a, d <= 1`, `delta > 0`, with `L_012, Lp_016 >= 0` the row `z4 - z0` is `> 0`. -/
theorem e10_40_dead_pure (a b c d e f δ g00 g11 g22 h01 h02 h12 : ℝ)
    (ha : a ≤ 1) (hδ : 0 < δ) (he : 0 < e) (hf : 0 < f) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hX : 0 ≤ d + e - 1 + δ) (hg22 : 0 < g22) (hg00 : 0 ≤ g00) (hg11 : 0 ≤ g11)
    (hh01 : 0 ≤ h01) (hh02 : 0 ≤ h02)
    (hα2 : 0 < (c * e - b * f) + b * (1 - d))
    (hL : 0 ≤ (a + b - 1) * g11 - c * h12) (hLp : 0 ≤ (d + f - 1) * g22 - e * h12) :
    0 < (a - 1) * (-δ) * g00 + b * (d + e - 1 + δ) * g11 + c * f * g22
        - ((a - 1) * (d + e - 1 + δ) + b * (-δ)) * h01 - ((a - 1) * f + c * (-δ)) * h02
        - (b * f + c * (d + e - 1 + δ)) * h12 := by
  set X := d + e - 1 + δ with hXdef
  have key : (a - 1) * (-δ) * g00 + b * X * g11 + c * f * g22
        - ((a - 1) * X + b * (-δ)) * h01 - ((a - 1) * f + c * (-δ)) * h02
        - (b * f + c * X) * h12 =
      X * ((a + b - 1) * g11 - c * h12) + (b * f / e) * ((d + f - 1) * g22 - e * h12)
      + (1 - a) * δ * g00 + (1 - a) * X * g11 + (f / e) * ((c * e - b * f) + b * (1 - d)) * g22
      + ((1 - a) * X + b * δ) * h01 + ((1 - a) * f + c * δ) * h02 := by
    field_simp
    ring
  rw [key]
  have p1 : 0 ≤ X * ((a + b - 1) * g11 - c * h12) := mul_nonneg hX hL
  have p2 : 0 ≤ (b * f / e) * ((d + f - 1) * g22 - e * h12) := mul_nonneg (by positivity) hLp
  have p3 : 0 ≤ (1 - a) * δ * g00 := mul_nonneg (mul_nonneg (by linarith) hδ.le) hg00
  have p4 : 0 < (f / e) * ((c * e - b * f) + b * (1 - d)) * g22 := by positivity
  have p5 : 0 ≤ ((1 - a) * X + b * δ) * h01 :=
    mul_nonneg (by nlinarith [mul_nonneg (sub_nonneg.2 ha) hX, mul_nonneg hb hδ.le]) hh01
  have p6 : 0 ≤ ((1 - a) * f + c * δ) * h02 :=
    mul_nonneg (by nlinarith [mul_nonneg (sub_nonneg.2 ha) hf.le, mul_nonneg hc hδ.le]) hh02
  have p7 : 0 ≤ (1 - a) * X * g11 := mul_nonneg (mul_nonneg (by linarith) hX) hg11
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **E10T2 (tilted E10AV, base `6->1`, apex `x4`, sigma = +1).**  Same view and 5-rim `1-2-0-4-6`; arcs `{x1,x2,x0} < z4 < {x6}`.
Failure rows: `z4-z1, z6-z4, z4-z2, z4-z0 <= 0`. -/
theorem e10t_fail_61 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) {δ : ℝ} (hδ : 0 < δ)
    (hh0 : Bt x δ < oblX0 x 4 * Bt x δ + oblX2 x 4 * δ)
    (hh2 : δ < oblX0 x 4 * Bt x δ + oblX2 x 4 * δ)
    (h3 : K3 x δ * D3 x < 0) (h6 : K6 x δ * D6 x < 0) (h8 : K8 x δ * D8 x < 0) :
    zr x δ (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) ≤ 0 ∨
    zr x δ (-oblX0 x 4) (-oblX2 x 4) (1 - oblX6 x 4) ≤ 0 ∨
    zr x δ (oblX0 x 4) (oblX2 x 4 - 1) (oblX6 x 4) ≤ 0 ∨
    zr x δ (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r1, r2, r3, r4⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hB : 0 < Bt x δ := Bt_pos F hC hδ
  have hw := hw5 F
  obtain ⟨o00, o06⟩ := obl0 F
  obtain ⟨o20, o22⟩ : oblX0 x 2 = 0 ∧ oblX2 x 2 = 1 := by
    have := obl_vals F; exact ⟨this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1⟩
  have o02 : oblX2 x 0 = 0 := (obl_vals F).2.1
  have hu0 : x 0 - x 1 = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  have hu1 : x 1 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by simp
  have hu4 := rep_coord F 4
  -- depth differences at u(delta)
  have y2 : ⟪x 2 - x 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0 := by
    rw [inner_zr (coord_sub hu2 hu4) δ]
    have : zr x δ (0 - oblX0 x 4) (1 - oblX2 x 4) (0 - oblX6 x 4) =
      - zr x δ (oblX0 x 4) (oblX2 x 4 - 1) (oblX6 x 4) := by unfold zr; ring
    rw [this]; linarith
  have y0 : ⟪x 0 - x 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0 := by
    rw [inner_zr (coord_sub hu0 hu4) δ]
    have : zr x δ (1 - oblX0 x 4) (0 - oblX2 x 4) (0 - oblX6 x 4) =
      - zr x δ (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) := by unfold zr; ring
    rw [this]; linarith
  have y6 : 0 < ⟪x 6 - x 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ := by
    rw [inner_zr (coord_sub hu6 hu4) δ]
    have : zr x δ (0 - oblX0 x 4) (0 - oblX2 x 4) (1 - oblX6 x 4) =
      zr x δ (-oblX0 x 4) (-oblX2 x 4) (1 - oblX6 x 4) := by unfold zr; ring
    rw [this]; exact r2
  have y1 : ⟪x 1 - x 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0 := by
    rw [inner_zr (coord_sub hu1 hu4) δ]
    have : zr x δ (0 - oblX0 x 4) (0 - oblX2 x 4) (0 - oblX6 x 4) =
      - zr x δ (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) := by unfold zr; ring
    rw [this]; linarith
  -- facet values at u(delta)
  have fc := T24.Belt.inner_cap F
  have u0 : ⟪F.N 0, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0 := by
    rw [fc, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
    nlinarith [F.neg 0 6 (by decide)]
  have u1 : ⟪F.N 1, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0 := by
    rw [fc, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    nlinarith [F.neg 1 2 (by decide)]
  have u4 : ⟪F.N 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0 := by
    have rel := T24.WallFoot126.f4_rel F
    have hom4 : 0 < omega4 x := hC.2.1
    have hom5 : 0 < omega5 x := hC.2.2.1
    have hD : 0 ≤ omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2 := hC.2.2.2
    have hom3 : 0 < omega3 x := hC.1
    have h45 : 0 < omega4 x * omega5 x - 1 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg hom3.le (neg_nonneg.2 hc)]
    have e : ⟪F.N 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ =
        F.f 4 (x 1) * (δ * (1 + omega4 x) + oblX6 x 5 * (omega4 x * omega5 x - 1)) := by
      rw [fc, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
      have : F.f 4 (x 2) = F.f 4 (x 1) + omega4 x * F.f 4 (x 1) := by linarith
      rw [this]; unfold Bt
      linear_combination (-(omega4 x * F.f 4 (x 1))) * hw
    rw [e]
    exact mul_neg_of_neg_of_pos (F.neg 4 1 (by decide)) (by nlinarith [mul_pos hf h45, mul_pos hδ (show 0 < 1 + omega4 x by linarith)])
  have u5 : 0 < ⟪F.N 5, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ := by
    rw [fc, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    nlinarith [F.neg 5 0 (by decide)]
  have u7 : 0 < ⟪F.N 7, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ := by
    have hom5 : 0 < omega5 x := hC.2.2.1
    have e : ⟪F.N 7, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ =
        -δ * F.f 7 (x 0) - F.f 7 (x 1) * (omega5 x * oblX6 x 5 + oblX6 x 5) := by
      rw [fc, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
      unfold Bt
      linear_combination (F.f 7 (x 1)) * hw
    rw [e]
    nlinarith [F.neg 7 0 (by decide), F.neg 7 1 (by decide), mul_pos hom5 hf]
  have u2 : ⟪F.N 2, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ = 0 := by
    rw [fc, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    unfold Bt
    linear_combination (oblX6 x 5) * f2rel F + F.f 2 (x 1) * hw
  have u3 : 0 < ⟪F.N 3, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ :=
    sign_of _ _ _ _ (F.neg 3 1 (by decide)) (n3_eq F δ) h3
  have u6 : 0 < ⟪F.N 6, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ :=
    sign_of _ _ _ _ (F.neg 6 1 (by decide)) (n6_eq F δ) h6
  have u8 : 0 < ⟪F.N 8, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ :=
    sign_of _ _ _ _ (F.neg 8 1 (by decide)) (n8_eq F δ) h8
  have hN2 : 0 < ⟪F.N 2, F.N 2⟫ := by
    have hne : F.N 2 ≠ 0 := by
      intro h0
      have := F.inner_sub 2 1 0
      rw [h0] at this
      simp at this
      linarith [F.neg 2 1 (by decide), F.zero 2 0 (by decide)]
    exact lt_of_le_of_ne (real_inner_self_nonneg) (fun h0 => hne (inner_self_eq_zero.1 h0.symm))
  have hN2' : ∀ ε : ℝ, 0 < ε → 0 < ⟪F.N 2, Zv x δ + ε • F.N 2⟫ := fun ε hε => by
    rw [inner_add_right, real_inner_smul_right, inner_Zv δ hB.ne', u2]
    nlinarith
  -- heights above the base 6 -> 1
  have iB := inv_pos.2 hB
  have hl0 : |det24 x * (oblX0 x 0 * 1 - oblX2 x 0 * (-(δ / Bt x δ)))| <
      |det24 x * (oblX0 x 4 * 1 - oblX2 x 4 * (-(δ / Bt x δ)))| := by
    rw [o00, o02]
    refine absH F (by simp) ?_
    have : oblX0 x 4 * 1 - oblX2 x 4 * (-(δ / Bt x δ)) = (oblX0 x 4 * Bt x δ + oblX2 x 4 * δ) / Bt x δ := by
      field_simp
      ring
    rw [this, lt_div_iff₀ hB]; linarith
  have hl2 : |det24 x * (oblX0 x 2 * 1 - oblX2 x 2 * (-(δ / Bt x δ)))| <
      |det24 x * (oblX0 x 4 * 1 - oblX2 x 4 * (-(δ / Bt x δ)))| := by
    rw [o20, o22]
    refine absH F (by simpa using div_pos hδ hB) ?_
    have : oblX0 x 4 * 1 - oblX2 x 4 * (-(δ / Bt x δ)) = (oblX0 x 4 * Bt x δ + oblX2 x 4 * δ) / Bt x δ := by
      field_simp
      ring
    rw [this]; simpa using (div_lt_div_iff_of_pos_right hB).2 hh2
  have eh0 := ev_ht61 F δ 0 4 hl0
  have eh2 := ev_ht61 F δ 2 4 hl2
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ⟪F.N 0, Zv x δ + ε • F.N 2⟫ < 0 ∧ ⟪F.N 1, Zv x δ + ε • F.N 2⟫ < 0 ∧
      ⟪F.N 4, Zv x δ + ε • F.N 2⟫ < 0 ∧ 0 < ⟪F.N 3, Zv x δ + ε • F.N 2⟫ ∧
      0 < ⟪F.N 5, Zv x δ + ε • F.N 2⟫ ∧ 0 < ⟪F.N 6, Zv x δ + ε • F.N 2⟫ ∧
      0 < ⟪F.N 7, Zv x δ + ε • F.N 2⟫ ∧ 0 < ⟪F.N 8, Zv x δ + ε • F.N 2⟫ ∧
      ⟪x 2 - x 4, Zv x δ + ε • F.N 2⟫ < 0 ∧ ⟪x 0 - x 4, Zv x δ + ε • F.N 2⟫ < 0 ∧
      0 < ⟪x 6 - x 4, Zv x δ + ε • F.N 2⟫ ∧ ⟪x 1 - x 4, Zv x δ + ε • F.N 2⟫ < 0 ∧
      |Split.det3 (x 0 - x 6) (x 1 - x 6) (Zv x δ + ε • F.N 2)| <
        |Split.det3 (x 4 - x 6) (x 1 - x 6) (Zv x δ + ε • F.N 2)| ∧
      |Split.det3 (x 2 - x 6) (x 1 - x 6) (Zv x δ + ε • F.N 2)| <
        |Split.det3 (x 4 - x 6) (x 1 - x 6) (Zv x δ + ε • F.N 2)| := by
    filter_upwards [self_mem_nhdsWithin, ev_neg_W F δ hB _ u0, ev_neg_W F δ hB _ u1,
      ev_neg_W F δ hB _ u4, ev_pos_W F δ hB _ u3, ev_pos_W F δ hB _ u5, ev_pos_W F δ hB _ u6,
      ev_pos_W F δ hB _ u7, ev_pos_W F δ hB _ u8, ev_neg_W F δ hB _ y2, ev_neg_W F δ hB _ y0,
      ev_pos_W F δ hB _ y6, ev_neg_W F δ hB _ y1, eh0, eh2] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  obtain ⟨ε, hε, n0, n1, n4, n3, n5, n6, n7, n8, z2, z0, z6, z1, hg0, hg2⟩ := hall.exists
  obtain ⟨c0, c1, c2, c3, c4, c01⟩ := c10_vals
  have hcell : CellAt F ({2, 3, 5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4} : Finset (Fin 9))
      (Zv x δ + ε • F.N 2) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hN2' ε hε
      · exact n3
      · exact n5
      · exact n6
      · exact n7
      · exact n8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact n0
      · exact n1
      · exact n4
  have hcyc : S0xCycUD s0x_S24 c10 ({2, 3, 5, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4} : Finset (Fin 9)) := by
    decide
  have hcov : ∀ t : Fin 9, t ∈ ({2, 3, 5, 6, 7, 8} : Finset (Fin 9)) ∨ t ∈ ({0, 1, 4} : Finset (Fin 9)) := by
    decide
  have key1 : ∀ j : ZMod 5, j ≠ 4 → j ≠ 4 + 1 → j ≠ 3 → j = 1 ∨ j = 2 := by decide
  have key2 : ∀ j : ZMod 5, (j - 4 - 1).val < ((3 : ZMod 5) - 4 - 1).val → j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have key3 : ∀ j : ZMod 5, ((3 : ZMod 5) - 4 - 1).val < (j - 4 - 1).val → j = 4 := by decide
  have h41 : (4 : ZMod 5) + 1 = 0 := by decide
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 5) (by norm_num) c10 c10_inj hcov hcyc hcell
    (a := 4) (cc := 3) (by decide) (by decide) ?_ ⟨1, Or.inl rfl, ?_, ?_⟩
  · intro j hj4 hj0 hj3
    rw [h41, c0, c4, c3]
    rcases key1 j hj4 hj0 hj3 with rfl | rfl
    · rw [c1]; exact hg2
    · rw [c2]; exact hg0
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, Zv x δ + ε • F.N 2⟫ - ⟪x 4, Zv x δ + ε • F.N 2⟫ =
        ⟪x v - x 4, Zv x δ + ε • F.N 2⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c3]
    rcases key2 j hj with rfl | rfl | rfl
    · rw [c0, hd]; linarith
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, Zv x δ + ε • F.N 2⟫ - ⟪x 4, Zv x δ + ε • F.N 2⟫ =
        ⟪x v - x 4, Zv x δ + ε • F.N 2⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c3]
    rcases key3 j hj with rfl
    rw [c4, hd]; linarith


/-- facet `0345` at `u(delta)`: `K3 = (1 - d - delta) * C_0345`. -/
theorem K3_factor (δ : ℝ) : K3 x δ = (1 - oblX0 x 5 - δ) *
    ((oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) + oblX6 x 4 * (oblX0 x 5 - 1)
      - oblX6 x 5 * (oblX0 x 4 - 1)) := by
  unfold K3 Bt; ring

/-- facet `235` at `u(delta)`: `K6 = - (d + delta) * C_235`. -/
theorem K6_factor (δ : ℝ) : K6 x δ = -(oblX0 x 5 + δ) *
    (oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1) - oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1)) := by
  unfold K6 Bt; ring

/-- the three-row form: the row `z4 - z0 <= 0` is removed (E10_40_DEAD). -/
theorem e10t_fail_61_three (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) {δ : ℝ} (hδ : 0 < δ)
    (hh0 : Bt x δ < oblX0 x 4 * Bt x δ + oblX2 x 4 * δ)
    (hh2 : δ < oblX0 x 4 * Bt x δ + oblX2 x 4 * δ)
    (h3 : K3 x δ * D3 x < 0) (h6 : K6 x δ * D6 x < 0) (h8 : K8 x δ * D8 x < 0)
    (ha : oblX0 x 4 ≤ 1) (hb : 0 ≤ oblX2 x 4) (hc : 0 ≤ oblX6 x 4) (he : 0 < oblX2 x 5)
    (hg22 : 0 < G22 x) (hg00 : 0 ≤ G00 x) (hg11 : 0 ≤ G11 x) (hh01 : 0 ≤ h01 x) (hh02 : 0 ≤ h02 x)
    (hα2 : 0 < (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) + oblX2 x 4 * (1 - oblX0 x 5))
    (hL : 0 ≤ (oblX0 x 4 + oblX2 x 4 - 1) * G11 x - oblX6 x 4 * h12 x)
    (hLp : 0 ≤ (oblX0 x 5 + oblX6 x 5 - 1) * G22 x - oblX2 x 5 * h12 x) :
    zr x δ (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) ≤ 0 ∨
    zr x δ (-oblX0 x 4) (-oblX2 x 4) (1 - oblX6 x 4) ≤ 0 ∨
    zr x δ (oblX0 x 4) (oblX2 x 4 - 1) (oblX6 x 4) ≤ 0 := by
  have hf : 0 < oblX6 x 5 := (T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have hB : 0 < Bt x δ := Bt_pos F h.1 hδ
  have hd := e10_40_dead_pure (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5)
    δ (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) ha hδ he hf hb hc
    (by unfold Bt at hB; linarith) hg22 hg00 hg11 hh01 hh02 hα2 hL hLp
  rcases e10t_fail_61 F h hδ hh0 hh2 h3 h6 h8 with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr r)
  · exfalso
    have : zr x δ (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) =
      (oblX0 x 4 - 1) * (-δ) * G00 x + oblX2 x 4 * Bt x δ * G11 x + oblX6 x 4 * oblX6 x 5 * G22 x
        - ((oblX0 x 4 - 1) * Bt x δ + oblX2 x 4 * (-δ)) * h01 x
        - ((oblX0 x 4 - 1) * oblX6 x 5 + oblX6 x 4 * (-δ)) * h02 x
        - (oblX2 x 4 * oblX6 x 5 + oblX6 x 4 * Bt x δ) * h12 x := rfl
    unfold Bt at this
    linarith

end Minimality.Cell1E10T2
