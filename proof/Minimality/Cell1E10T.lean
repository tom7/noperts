import Minimality.Cell1E5T6

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T

namespace Minimality.Cell1E10T

variable {x : Fin 7 → ℝ³}

def c10 : ZMod 5 → Fin 7 := ![1, 2, 0, 4, 6]
theorem c10_inj : Function.Injective c10 := by decide
theorem c10_vals : c10 0 = 1 ∧ c10 1 = 2 ∧ c10 2 = 0 ∧ c10 3 = 4 ∧ c10 4 = 6 ∧ c10 (0 + 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `beta = d + e - 1 + delta = omega5 f + delta`; the view is `u(delta) = (-delta, beta, f)` in the frame. -/
noncomputable def Bt (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ := oblX0 x 5 + oblX2 x 5 - 1 + δ

/-- depth form at `u(delta)`: frame coordinates `(X,Y,Z)` of a difference vector. -/
noncomputable def zr (x : Fin 7 → ℝ³) (δ X Y Z : ℝ) : ℝ :=
  X * (-δ) * G00 x + Y * Bt x δ * G11 x + Z * oblX6 x 5 * G22 x - (X * Bt x δ + Y * (-δ)) * h01 x
    - (X * oblX6 x 5 + Z * (-δ)) * h02 x - (Y * oblX6 x 5 + Z * Bt x δ) * h12 x

theorem zr_neg (δ X Y Z : ℝ) : zr x δ (-X) (-Y) (-Z) = - zr x δ X Y Z := by unfold zr; ring

theorem inner_zr {i j : Fin 7} {X Y Z : ℝ}
    (hu : x i - x j = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) (δ : ℝ) :
    ⟪x i - x j, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ = zr x δ X Y Z := by
  rw [depth_of_coords hu]; unfold zr; ring

theorem coord_sub {i j : Fin 7} {X Y Z X' Y' Z' : ℝ}
    (hi : x i - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1))
    (hj : x j - x 1 = X' • (x 0 - x 1) + Y' • (x 2 - x 1) + Z' • (x 6 - x 1)) :
    x i - x j = (X - X') • (x 0 - x 1) + (Y - Y') • (x 2 - x 1) + (Z - Z') • (x 6 - x 1) := by
  have : x i - x j = (x i - x 1) - (x j - x 1) := by abel
  rw [this, hi, hj]; module

theorem rep_coord (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  rw [(T24.M4.type24OfFac F).rep v]; module

/-- the normalised view -/
noncomputable def Zv (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ³ :=
  capView x (-(δ / Bt x δ)) 1 (oblX6 x 5 / Bt x δ)

theorem Zv_eq (δ : ℝ) (hB : Bt x δ ≠ 0) :
    Zv x δ = (Bt x δ)⁻¹ • capView x (-δ) (Bt x δ) (oblX6 x 5) := by
  unfold Zv capView
  set B := Bt x δ
  have hB' : B ≠ 0 := hB
  simp only [smul_add, smul_smul]
  match_scalars <;> field_simp

theorem inner_Zv (δ : ℝ) (hB : Bt x δ ≠ 0) (y : ℝ³) :
    ⟪y, Zv x δ⟫ = (Bt x δ)⁻¹ * ⟪y, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ := by
  rw [Zv_eq δ hB, real_inner_smul_right]

theorem ev_pos_W (F : S0xFac 9 s0x_S24 x) (δ : ℝ) (hB : 0 < Bt x δ) (y : ℝ³)
    (hy : 0 < ⟪y, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪y, Zv x δ + ε • F.N 2⟫ := by
  have := ev_pos_aff (⟪y, Zv x δ⟫) (⟪y, F.N 2⟫) (by rw [inner_Zv δ hB.ne']; positivity)
  filter_upwards [this] with ε hε
  rw [inner_add_right, real_inner_smul_right]; exact hε

theorem ev_neg_W (F : S0xFac 9 s0x_S24 x) (δ : ℝ) (hB : 0 < Bt x δ) (y : ℝ³)
    (hy : ⟪y, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪y, Zv x δ + ε • F.N 2⟫ < 0 := by
  have := ev_pos_aff (-⟪y, Zv x δ⟫) (-⟪y, F.N 2⟫) (by
    rw [inner_Zv δ hB.ne']; have := inv_pos.2 hB; nlinarith)
  filter_upwards [this] with ε hε
  rw [inner_add_right, real_inner_smul_right]; linarith

theorem ev_abs_lt (a0 a1 b0 b1 : ℝ) (h : |a0| < |b0|) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |a0 + ε * a1| < |b0 + ε * b1| := by
  have hc : Continuous (fun ε : ℝ => |b0 + ε * b1| - |a0 + ε * a1|) := by fun_prop
  have h0 : 0 < (fun ε : ℝ => |b0 + ε * b1| - |a0 + ε * a1|) 0 := by simp; linarith
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds h0))] with ε hε
  have hε' : 0 < |b0 + ε * b1| - |a0 + ε * a1| := hε
  linarith

theorem obl0 (F : S0xFac 9 s0x_S24 x) : oblX0 x 0 = 1 ∧ oblX6 x 0 = 0 := by
  have hdet := (T24.M4.type24OfFac F).det_ne
  refine ⟨?_, ?_⟩
  · simp only [oblX0, det24]; exact div_self hdet
  · unfold oblX6; rw [show vol3 (x 0 - x 1) (x 2 - x 1) (x 0 - x 1) = 0 by simp only [vol3]; ring, zero_div]

/-- the sign tool for the three facets given by a 2x2 elimination. -/
theorem sign_of (D n P K : ℝ) (hP : P < 0) (e : D * n = P * K) (h : K * D < 0) : 0 < n := by
  by_contra hn; push Not at hn
  have h1 : 0 < P * (K * D) := mul_pos_of_neg_of_neg hP h
  have h2 : D * D * n = P * (K * D) := by linear_combination D * e
  nlinarith [mul_nonneg (mul_self_nonneg D) (neg_nonneg.2 hn)]

/-- facet `0345` at `u(delta)`: `(b f - c e) * <N3,u> = P * K3`. -/
theorem n3_eq (F : S0xFac 9 s0x_S24 x) (δ : ℝ) :
    (oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5) *
      ⟪F.N 3, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ =
    F.f 3 (x 1) * (δ * (oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5)
      + Bt x δ * (oblX6 x 4 * (1 - oblX0 x 5) - oblX6 x 5 * (1 - oblX0 x 4))
      + oblX6 x 5 * (oblX2 x 5 * (1 - oblX0 x 4) - oblX2 x 4 * (1 - oblX0 x 5))) := by
  have e4 := T24.M4.fac_eval F 3 4
  have e5 := T24.M4.fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  rw [T24.Belt.inner_cap, F.zero 3 0 (by decide)]
  linear_combination (-(Bt x δ * oblX6 x 5 - oblX6 x 5 * oblX2 x 5)) * e4
    + (-(oblX6 x 5 * oblX2 x 4 - Bt x δ * oblX6 x 4)) * e5

/-- facet `235` at `u(delta)`: `(p f - r d) * <N6,u> = P * K6`. -/
theorem n6_eq (F : S0xFac 9 s0x_S24 x) (δ : ℝ) :
    (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5) *
      ⟪F.N 6, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ =
    F.f 6 (x 1) * (-δ * (oblX6 x 3 * (1 - oblX2 x 5) - oblX6 x 5 * (1 - oblX2 x 3))
      - Bt x δ * (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5)
      + oblX6 x 5 * (oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5))) := by
  have e3 := T24.M4.fac_eval F 6 3
  have e5 := T24.M4.fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  rw [T24.Belt.inner_cap, F.zero 6 2 (by decide)]
  linear_combination (δ * oblX6 x 5 + oblX6 x 5 * oblX0 x 5) * e3 - (δ * oblX6 x 3 + oblX6 x 5 * oblX0 x 3) * e5

/-- facet `346` at `u(delta)`: `(p b - q a) * <N8,u> = P * K8`. -/
theorem n8_eq (F : S0xFac 9 s0x_S24 x) (δ : ℝ) :
    (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4) *
      ⟪F.N 8, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ =
    F.f 8 (x 1) * (-δ * (oblX2 x 3 * (1 - oblX6 x 4) - oblX2 x 4 * (1 - oblX6 x 3))
      + Bt x δ * (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4))
      - oblX6 x 5 * (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4)) := by
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  rw [T24.Belt.inner_cap, F.zero 8 6 (by decide)]
  linear_combination (δ * oblX2 x 4 + Bt x δ * oblX0 x 4) * e3 - (δ * oblX2 x 3 + Bt x δ * oblX0 x 3) * e4

/-- shape polynomials of the three facet hypotheses -/
noncomputable def D3 (x : Fin 7 → ℝ³) : ℝ := oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5
noncomputable def K3 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ :=
  δ * (oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5)
      + Bt x δ * (oblX6 x 4 * (1 - oblX0 x 5) - oblX6 x 5 * (1 - oblX0 x 4))
      + oblX6 x 5 * (oblX2 x 5 * (1 - oblX0 x 4) - oblX2 x 4 * (1 - oblX0 x 5))
noncomputable def D6 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5
noncomputable def K6 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ :=
  -δ * (oblX6 x 3 * (1 - oblX2 x 5) - oblX6 x 5 * (1 - oblX2 x 3))
      - Bt x δ * (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5)
      + oblX6 x 5 * (oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5))
noncomputable def D8 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4
noncomputable def K8 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ :=
  -δ * (oblX2 x 3 * (1 - oblX6 x 4) - oblX2 x 4 * (1 - oblX6 x 3))
      + Bt x δ * (oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4))
      - oblX6 x 5 * (oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4)

theorem hw5 (F : S0xFac 9 s0x_S24 x) : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
  have hf : 0 < oblX6 x 5 := (T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  unfold omega5; field_simp

theorem Bt_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {δ : ℝ} (hδ : 0 < δ) : 0 < Bt x δ := by
  have hf : 0 < oblX6 x 5 := (T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have := mul_pos hC.2.2.1 hf
  unfold Bt; linarith [hw5 F]

theorem ev_ht (F : S0xFac 9 s0x_S24 x) (δ : ℝ) (v w : Fin 7)
    (hlt : |det24 x * T24.SF.Hh x (δ / Bt x δ) (oblX6 x 5 / Bt x δ) v| <
      |det24 x * T24.SF.Hh x (δ / Bt x δ) (oblX6 x 5 / Bt x δ) w|) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |Split.det3 (x v - x 1) (x 2 - x 1) (Zv x δ + ε • F.N 2)| <
      |Split.det3 (x w - x 1) (x 2 - x 1) (Zv x δ + ε • F.N 2)| := by
  have hv : ∀ u : Fin 7, Split.det3 (x u - x 1) (x 2 - x 1) (Zv x δ) =
      det24 x * T24.SF.Hh x (δ / Bt x δ) (oblX6 x 5 / Bt x δ) u := fun u => by
    rw [Split.det3_eq_minimality]; exact T24.SF.det3_height F _ _ u
  filter_upwards [ev_abs_lt (det24 x * T24.SF.Hh x (δ / Bt x δ) (oblX6 x 5 / Bt x δ) v)
    (Split.det3 (x v - x 1) (x 2 - x 1) (F.N 2))
    (det24 x * T24.SF.Hh x (δ / Bt x δ) (oblX6 x 5 / Bt x δ) w)
    (Split.det3 (x w - x 1) (x 2 - x 1) (F.N 2)) hlt] with ε hε
  rw [Split.det3_add_smul, Split.det3_add_smul, hv, hv]; exact hε

theorem absH (F : S0xFac 9 s0x_S24 x) {y y' : ℝ} (h0 : 0 < y) (h1 : y < y') :
    |det24 x * y| < |det24 x * y'| := by
  have hd : 0 < |det24 x| := abs_pos.2 (T24.M4.type24OfFac F).det_ne
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (h0.trans h1)]
  exact mul_lt_mul_of_pos_left h1 hd

set_option maxHeartbeats 2000000 in
/-- **E10T (tilted E10AV, cell form).**  View `w = u(delta) + eps n_025`, `u(delta) = (-delta, d+e-1+delta, f)`
in the frame `(x0-x1, x2-x1, x6-x1)`; strict 5-rim `1-2-0-4-6` (base edge `1->2`, apex `x4`).
Failure disjunction: one of the four depth rows `z1-z4, z6-z4, z4-z2, z4-z0` (all at `u(delta)`) is `<= 0`. -/
theorem e10t_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) {δ : ℝ} (hδ : 0 < δ)
    (hh0 : oblX6 x 5 < oblX0 x 4 * oblX6 x 5 + oblX6 x 4 * δ)
    (hh6 : δ < oblX0 x 4 * oblX6 x 5 + oblX6 x 4 * δ)
    (h3 : K3 x δ * D3 x < 0) (h6 : K6 x δ * D6 x < 0) (h8 : K8 x δ * D8 x < 0) :
    zr x δ (-oblX0 x 4) (-oblX2 x 4) (-oblX6 x 4) ≤ 0 ∨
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
  obtain ⟨o60, o66⟩ := obl6 F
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
  have y1 : 0 < ⟪x 1 - x 4, capView x (-δ) (Bt x δ) (oblX6 x 5)⟫ := by
    rw [inner_zr (coord_sub hu1 hu4) δ]
    have : zr x δ (0 - oblX0 x 4) (0 - oblX2 x 4) (0 - oblX6 x 4) =
      zr x δ (-oblX0 x 4) (-oblX2 x 4) (-oblX6 x 4) := by unfold zr; ring
    rw [this]; exact r1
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
  -- heights
  have hv0 : 0 < oblX0 x 0 * (oblX6 x 5 / Bt x δ) + oblX6 x 0 * (δ / Bt x δ) := by
    rw [o00, o06]; positivity
  have hl0 : oblX0 x 0 * (oblX6 x 5 / Bt x δ) + oblX6 x 0 * (δ / Bt x δ) <
      oblX0 x 4 * (oblX6 x 5 / Bt x δ) + oblX6 x 4 * (δ / Bt x δ) := by
    rw [o00, o06]
    have := inv_pos.2 hB
    simp only [div_eq_mul_inv]
    nlinarith [mul_pos (sub_pos.2 hh0) this]
  have hv6 : 0 < oblX0 x 6 * (oblX6 x 5 / Bt x δ) + oblX6 x 6 * (δ / Bt x δ) := by
    rw [o60, o66]; positivity
  have hl6 : oblX0 x 6 * (oblX6 x 5 / Bt x δ) + oblX6 x 6 * (δ / Bt x δ) <
      oblX0 x 4 * (oblX6 x 5 / Bt x δ) + oblX6 x 4 * (δ / Bt x δ) := by
    rw [o60, o66]
    have := inv_pos.2 hB
    simp only [div_eq_mul_inv]
    nlinarith [mul_pos (sub_pos.2 hh6) this]
  have eh0 := ev_ht F δ 0 4 (absH F hv0 hl0)
  have eh6 := ev_ht F δ 6 4 (absH F hv6 hl6)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ⟪F.N 0, Zv x δ + ε • F.N 2⟫ < 0 ∧ ⟪F.N 1, Zv x δ + ε • F.N 2⟫ < 0 ∧
      ⟪F.N 4, Zv x δ + ε • F.N 2⟫ < 0 ∧ 0 < ⟪F.N 3, Zv x δ + ε • F.N 2⟫ ∧
      0 < ⟪F.N 5, Zv x δ + ε • F.N 2⟫ ∧ 0 < ⟪F.N 6, Zv x δ + ε • F.N 2⟫ ∧
      0 < ⟪F.N 7, Zv x δ + ε • F.N 2⟫ ∧ 0 < ⟪F.N 8, Zv x δ + ε • F.N 2⟫ ∧
      ⟪x 2 - x 4, Zv x δ + ε • F.N 2⟫ < 0 ∧ ⟪x 0 - x 4, Zv x δ + ε • F.N 2⟫ < 0 ∧
      0 < ⟪x 6 - x 4, Zv x δ + ε • F.N 2⟫ ∧ 0 < ⟪x 1 - x 4, Zv x δ + ε • F.N 2⟫ ∧
      |Split.det3 (x 0 - x 1) (x 2 - x 1) (Zv x δ + ε • F.N 2)| <
        |Split.det3 (x 4 - x 1) (x 2 - x 1) (Zv x δ + ε • F.N 2)| ∧
      |Split.det3 (x 6 - x 1) (x 2 - x 1) (Zv x δ + ε • F.N 2)| <
        |Split.det3 (x 4 - x 1) (x 2 - x 1) (Zv x δ + ε • F.N 2)| := by
    filter_upwards [self_mem_nhdsWithin, ev_neg_W F δ hB _ u0, ev_neg_W F δ hB _ u1,
      ev_neg_W F δ hB _ u4, ev_pos_W F δ hB _ u3, ev_pos_W F δ hB _ u5, ev_pos_W F δ hB _ u6,
      ev_pos_W F δ hB _ u7, ev_pos_W F δ hB _ u8, ev_neg_W F δ hB _ y2, ev_neg_W F δ hB _ y0,
      ev_pos_W F δ hB _ y6, ev_pos_W F δ hB _ y1, eh0, eh6] with ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  obtain ⟨ε, hε, n0, n1, n4, n3, n5, n6, n7, n8, z2, z0, z6, z1, hg0, hg6⟩ := hall.exists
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
  have key1 : ∀ j : ZMod 5, j ≠ 0 → j ≠ 0 + 1 → j ≠ 3 → j = 2 ∨ j = 4 := by decide
  have key2 : ∀ j : ZMod 5, (j - 0 - 1).val < ((3 : ZMod 5) - 0 - 1).val → j = 1 ∨ j = 2 := by decide
  have key3 : ∀ j : ZMod 5, ((3 : ZMod 5) - 0 - 1).val < (j - 0 - 1).val → j = 4 ∨ j = 0 := by decide
  refine T24.SF.holeLeaf_not_oc_cell F h (k := 5) (by norm_num) c10 c10_inj hcov hcyc hcell
    (a := 0) (cc := 3) (by decide) (by decide) ?_ ⟨1, Or.inl rfl, ?_, ?_⟩
  · intro j hj0 hj1 hj3
    rw [c0, c01, c3]
    rcases key1 j hj0 hj1 hj3 with rfl | rfl
    · rw [c2]; exact hg0
    · rw [c4]; exact hg6
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, Zv x δ + ε • F.N 2⟫ - ⟪x 4, Zv x δ + ε • F.N 2⟫ =
        ⟪x v - x 4, Zv x δ + ε • F.N 2⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c3]
    rcases key2 j hj with rfl | rfl
    · rw [c1, hd]; linarith
    · rw [c2, hd]; linarith
  · intro j hj
    have hd : ∀ v : Fin 7, ⟪x v, Zv x δ + ε • F.N 2⟫ - ⟪x 4, Zv x δ + ε • F.N 2⟫ =
        ⟪x v - x 4, Zv x δ + ε • F.N 2⟫ := fun v => (inner_sub_left _ _ _).symm
    rw [c3]
    rcases key3 j hj with rfl | rfl
    · rw [c4, hd]; linarith
    · rw [c0, hd]; linarith

end Minimality.Cell1E10T
