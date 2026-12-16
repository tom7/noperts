import Minimality.DomSigns
import Minimality.Cell1Axle

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E9EP Minimality.Cell1E9EP2 Minimality.Cell1E9EP3

namespace Minimality.Cell1Dual

variable {x : Fin 7 → ℝ³}

/-! ### Target 1: facets 0345 and 235 are automatic -/

theorem conv_pos {o z v0 vy vz : ℝ} (ho : 0 < o) (hz0 : 0 ≤ z) (hz1 : z ≤ o)
    (hA : 0 < v0 + o * vy) (hB : 0 < v0 + o * vz) : 0 < v0 + (o - z) * vy + z * vz := by
  have e : o * (v0 + (o - z) * vy + z * vz) = (o - z) * (v0 + o * vy) + z * (v0 + o * vz) := by ring
  have : 0 < (o - z) * (v0 + o * vy) + z * (v0 + o * vz) := by
    rcases hz0.eq_or_lt with h | h
    · rw [← h]; nlinarith [mul_pos ho hA]
    · nlinarith [mul_nonneg (sub_nonneg.2 hz1) hA.le, mul_pos h hB]
  rw [← e] at this
  exact (mul_pos_iff_of_pos_left ho).mp this

theorem alg3 {p q r o v0 vy vz : ℝ} (hp : 0 < p) (hq0 : 0 ≤ q) (hq : q < 1) (hr0 : 0 ≤ r) (hr : r < 1)
    (hw : p * o = q + r - 1) (E : p * v0 + q * vy + r * vz = v0) (hy : vy < v0) (hz : vz < v0)
    :
    0 < v0 + o * vy ∧ 0 < v0 + o * vz := by
  have eA : p * (v0 + o * vy) = (1 - r) * (v0 - vy) + r * (v0 - vz) := by
    linear_combination E + vy * hw
  have eB : p * (v0 + o * vz) = q * (v0 - vy) + (1 - q) * (v0 - vz) := by
    linear_combination E + vz * hw
  constructor
  · have : 0 < p * (v0 + o * vy) := by
      rw [eA]; nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hy), mul_nonneg hr0 (sub_pos.2 hz).le]
    exact (mul_pos_iff_of_pos_left hp).mp this
  · have : 0 < p * (v0 + o * vz) := by
      rw [eB]; nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hz), mul_nonneg hq0 (sub_pos.2 hy).le]
    exact (mul_pos_iff_of_pos_left hp).mp this

theorem alg6 {p q r o u0 uy uz : ℝ} (hp : 0 < p) (hq : q < 1) (hr : 0 < r)
    (hw : p * o = q + r - 1) (E : p * u0 + q * uy + r * uz = uy) (hz : uz < uy) :
    0 < u0 + o * uy ∧ 0 < u0 + o * uz := by
  have eA : p * (u0 + o * uy) = r * (uy - uz) := by linear_combination E + uy * hw
  have eB : p * (u0 + o * uz) = (1 - q) * (uy - uz) := by linear_combination E + uz * hw
  constructor
  · have : 0 < p * (u0 + o * uy) := by rw [eA]; exact mul_pos hr (sub_pos.2 hz)
    exact (mul_pos_iff_of_pos_left hp).mp this
  · have : 0 < p * (u0 + o * uz) := by rw [eB]; exact mul_pos (sub_pos.2 hq) (sub_pos.2 hz)
    exact (mul_pos_iff_of_pos_left hp).mp this

/-- facet `0345` strictly positive on the whole segment `(1, o3 - z, z)`, `0 <= z <= o3` (Cell 1). -/
theorem facet3_auto (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 < 1) (hr : oblX6 x 3 < 1)
    (ho : 0 < omega3 x) (hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ omega3 x) :
    0 < ⟪F.N 3, capView x 1 (omega3 x - z) z⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have f0 := F.zero 3 0 (by decide)
  have f1 := F.neg 3 1 (by decide)
  have f2 := F.neg 3 2 (by decide)
  have f6 := F.neg 3 6 (by decide)
  have e3 := T24.M4.fac_eval F 3 3
  rw [F.zero 3 3 (by decide)] at e3
  have := alg3 hp hq0.le hq hr0.le hr hw
    (v0 := F.f 3 (x 0) - F.f 3 (x 1)) (vy := F.f 3 (x 2) - F.f 3 (x 1)) (vz := F.f 3 (x 6) - F.f 3 (x 1))
    (by linear_combination (-1 : ℝ) * e3 - f0) (by linarith) (by linarith)
  rw [T24.Belt.inner_cap]
  have := conv_pos ho hz0 hz1 this.1 this.2
  linarith

/-- facet `235` strictly positive on the whole segment `(1, o3 - z, z)`, `0 <= z <= o3` (Cell 1). -/
theorem facet6_auto (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 < 1)
    (ho : 0 < omega3 x) (hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ omega3 x) :
    0 < ⟪F.N 6, capView x 1 (omega3 x - z) z⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have f2 := F.zero 6 2 (by decide)
  have f1 := F.neg 6 1 (by decide)
  have f6 := F.neg 6 6 (by decide)
  have e3 := T24.M4.fac_eval F 6 3
  rw [F.zero 6 3 (by decide)] at e3
  have := alg6 hp hq hr0 hw
    (u0 := F.f 6 (x 0) - F.f 6 (x 1)) (uy := F.f 6 (x 2) - F.f 6 (x 1)) (uz := F.f 6 (x 6) - F.f 6 (x 1))
    (by linear_combination (-1 : ℝ) * e3 - f2) (by linarith)
  rw [T24.Belt.inner_cap]
  have h1 : 0 < F.f 6 (x 2) - F.f 6 (x 1) := by linarith
  have := conv_pos (v0 := F.f 6 (x 0) - F.f 6 (x 1)) (vy := F.f 6 (x 2) - F.f 6 (x 1))
    (vz := F.f 6 (x 6) - F.f 6 (x 1)) ho hz0 hz1 this.1 this.2
  linarith

/-- bounds `0 <= z* < o3` from the 046 row and `F1a >= 0`. -/
theorem zs_lt (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (r1 : 0 < crow x 6 4 0) : 0 ≤ Zs x ∧ Zs x < omega3 x := by
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  have hZ0 : 0 ≤ Zs x := div_nonneg h9pa hD.le
  have q0 : 0 < crB x 6 4 0 := crB_pos hD r1
  have q0v : crB x 6 4 0 = (omega3 x - Zs x) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (1 + Zs x) :=
    v640 _ _ _ _ _ _ _ _ _ _ _
  refine ⟨hZ0, ?_⟩
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) hac.le, mul_nonneg hb.le hZ0]

/-- **Target 1.**  `e9pep_fail5` without the facet hypotheses `0345`/`235` and without `D8`. -/
theorem e9pep_fail5' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (r1 : 0 < crow x 6 4 0) (r2 : crow x 0 2 5 < 0) :
    ⟪x 4, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨
      |crB x 6 4 2| ≤ |crB x 6 4 5| := by
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, hb, hp3, hac, h236, hw⟩ := ctx F hC
  obtain ⟨hz0, hz1⟩ := zs_lt F h hD h9pa r1
  exact DomSigns.e9pep_fail5_noD8 F h hD h9pa hM3 hr3 hc r1 r2
    (facet3_auto F hq hr3 ho3 hw hz0 hz1.le) (facet6_auto F hq ho3 hw hz0 hz1.le)

/-! ### Target 2: the master identity -/

/-- `L . G` for `L = (a0, a1, -a2, b01, b02, b12)` -/
def Lg (a0 a1 a2 b01 b02 b12 g00 g11 g22 h01 h02 h12 : ℝ) : ℝ :=
  a0 * g00 + a1 * g11 - a2 * g22 + b01 * h01 + b02 * h02 + b12 * h12

/-- `Z06(z) . G`  (`z0 - z6` at `(1, o - z, z)`) -/
def Z06g (o z g00 g11 g22 h01 h02 h12 : ℝ) : ℝ :=
  g00 - z * g22 - (o - z) * h01 + (1 - z) * h02 + (o - z) * h12

/-- `Z20(z) . G`  (`z2 - z0` at `(1, o - z, z)`) -/
def Z20g (o z g00 g11 g22 h01 h02 h12 : ℝ) : ℝ :=
  -g00 + (o - z) * g11 + (o - z - 1) * h01 + z * h02 - z * h12

/-- `R_L(z) . G` (no `g11`, `g22` terms) -/
def Rg (a0 a1 a2 b01 b02 b12 o z g00 h01 h02 h12 : ℝ) : ℝ :=
  ((o - z) * (a2 - z * a0) - z * a1) * g00 +
  (-(o - z) * (a2 * (o - z) + z * b01) + z * a1 * (o - z - 1)) * h01 +
  ((o - z) * (a2 * (1 - z) - z * b02) + z ^ 2 * a1) * h02 +
  ((o - z) * (a2 * (o - z) - z * b12) - z ^ 2 * a1) * h12

theorem master (a0 a1 a2 b01 b02 b12 o z g00 g11 g22 h01 h02 h12 : ℝ) :
    (o - z) * a2 * Z06g o z g00 g11 g22 h01 h02 h12 =
      z * (o - z) * Lg a0 a1 a2 b01 b02 b12 g00 g11 g22 h01 h02 h12
        + Rg a0 a1 a2 b01 b02 b12 o z g00 h01 h02 h12
        - z * a1 * Z20g o z g00 g11 g22 h01 h02 h12 := by
  unfold Z06g Lg Rg Z20g; ring

theorem master_cor {a0 a1 a2 b01 b02 b12 o z g00 g11 g22 h01 h02 h12 : ℝ}
    (hL : 0 ≤ Lg a0 a1 a2 b01 b02 b12 g00 g11 g22 h01 h02 h12) (ha2 : 0 < a2)
    (hz0 : 0 < z) (hz1 : z < o) (hR : 0 < Rg a0 a1 a2 b01 b02 b12 o z g00 h01 h02 h12)
    (h20 : Z20g o z g00 g11 g22 h01 h02 h12 = 0) :
    0 < Z06g o z g00 g11 g22 h01 h02 h12 := by
  have m := master a0 a1 a2 b01 b02 b12 o z g00 g11 g22 h01 h02 h12
  rw [h20, mul_zero, sub_zero] at m
  have h1 : 0 < (o - z) * a2 := mul_pos (sub_pos.2 hz1) ha2
  have h2 : 0 ≤ z * (o - z) * Lg a0 a1 a2 b01 b02 b12 g00 g11 g22 h01 h02 h12 :=
    mul_nonneg (mul_nonneg hz0.le (sub_pos.2 hz1).le) hL
  have : 0 < (o - z) * a2 * Z06g o z g00 g11 g22 h01 h02 h12 := by rw [m]; linarith
  exact (mul_pos_iff_of_pos_left h1).mp this

/-! ### links to inner products at the E9' view -/

theorem z20_G (hu : x 2 - x 0 = (-1:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1)) :
    ⟪x 2 - x 0, Wb x⟫ = Z20g (omega3 x) (Zs x) (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) := by
  have := depth_of_coords hu 1 (omega3 x - Zs x) (Zs x)
  unfold Wb; rw [this]; unfold Z20g; ring

theorem z06_G (hu : x 0 - x 6 = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1)) :
    ⟪x 0 - x 6, Wb x⟫ = Z06g (omega3 x) (Zs x) (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) := by
  have := depth_of_coords hu 1 (omega3 x - Zs x) (Zs x)
  unfold Wb; rw [this]; unfold Z06g; ring

theorem z20_zero (hD : 0 < Dd x) :
    Z20g (omega3 x) (Zs x) (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) = 0 := by
  obtain ⟨z0e, _⟩ := z20 hD
  have hu : x 2 - x 0 = (-1:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have h0 : ⟪x 0 - x 2, Wb x⟫ = 0 := by simpa only [Wt_zero] using z0e
  rw [← z20_G hu, ← neg_sub, inner_neg_left, h0]; simp

/-- the `L` form of a difference `x i - x j` against the axle `x4 - x0` -/
theorem axle_L {i j : Fin 7} {u0 u1 u2 : ℝ}
    (hu : x i - x j = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1))
    (hv : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1)) :
    ⟪x i - x j, x 4 - x 0⟫ =
      Lg (u0 * (oblX0 x 4 - 1)) (u1 * oblX2 x 4) (-(u2 * oblX6 x 4))
        (-(u0 * oblX2 x 4 + u1 * (oblX0 x 4 - 1)))
        (-(u0 * oblX6 x 4 + u2 * (oblX0 x 4 - 1)))
        (-(u1 * oblX6 x 4 + u2 * oblX2 x 4))
        (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) := by
  have : x 4 - x 0 = capView x (oblX0 x 4 - 1) (oblX2 x 4) (oblX6 x 4) := by rw [hv]; rfl
  rw [this, depth_of_coords hu]; unfold Lg; ring

/-! ### Target 3: step 4 -/

theorem step4 (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (v : Fin 7)
    (hz : ⟪x 2 - x 1, w⟫ = ⟪x 0 - x 1, w⟫) :
    ⟪x v, w⟫ - ⟪x 0, w⟫ =
      (oblX0 x v + oblX2 x v - 1) * ⟪x 0 - x 1, w⟫ + oblX6 x v * ⟪x 6 - x 1, w⟫ := by
  have T := T24.M4.type24OfFac F
  have hu : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; module
  have e1 : ⟪x v - x 1, w⟫ = oblX0 x v * ⟪x 0 - x 1, w⟫ + oblX2 x v * ⟪x 2 - x 1, w⟫ +
      oblX6 x v * ⟪x 6 - x 1, w⟫ := by
    rw [hu, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have e2 : ⟪x v, w⟫ - ⟪x 0, w⟫ = ⟪x v - x 1, w⟫ - ⟪x 0 - x 1, w⟫ := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [e2, e1, hz]; ring

/-! ### Target 4: the duality -/

theorem crow046_fac (x : Fin 7 → ℝ³) (hb : 0 < oblX2 x 4) :
    crow x 6 4 0 = oblX2 x 4 * ((omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x) := by
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have e : crow x 6 4 0 = (omega3 x * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4) * Dd x -
      (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * F1a x := by
    simp [crow, cr, crimF, cd3, xi0, xi1, xi2]; ring
  rw [e]; linear_combination (-(omega3 x * Dd x - F1a x)) * hw4

/-- NOTE: the factor `(1 + o3)` on `Dd` is not in A559's `FAC_025_NEG`. -/
theorem crow025_fac (x : Fin 7 → ℝ³) (hf : 0 < oblX6 x 5) :
    crow x 0 2 5 = -oblX6 x 5 * ((omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x) := by
  have hw5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; exact div_mul_cancel₀ _ hf.ne'
  rw [crow_T5]
  have : oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 = (omega5 x + 1) * oblX6 x 5 := by linarith
  rw [this]; ring

theorem dual_gen (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    {a0 a1 a2 b01 b02 b12 : ℝ} (ha2 : 0 < a2)
    (hL : 0 ≤ Lg a0 a1 a2 b01 b02 b12 (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x))
    (hR : 0 < Rg a0 a1 a2 b01 b02 b12 (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have r1 : 0 < crow x 6 4 0 := by rw [crow046_fac x hb]; exact mul_pos hb hF046
  have r2 : crow x 0 2 5 < 0 := by
    rw [crow025_fac x hf]; nlinarith [mul_pos hf hF025]
  obtain ⟨hz0, hz1⟩ := zs_lt F h hD h9pa r1
  have hF := F1a_pos_of_T5 F h hD r2
  have hZpos : 0 < Zs x := div_pos hF hD
  have hz2 : ⟪x 2 - x 1, Wb x⟫ = ⟪x 0 - x 1, Wb x⟫ := by
    have := (z20 hD).1
    rw [Wt_zero, inner_sub_left] at this
    rw [inner_sub_left, inner_sub_left]; linarith
  have h06 : 0 < Z06g (omega3 x) (Zs x) (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) :=
    master_cor hL ha2 hZpos hz1 hR (z20_zero hD)
  have hu06 : x 0 - x 6 = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1) := by module
  rw [← z06_G hu06, inner_sub_left] at h06
  rcases e9pep_fail5' F h hD h9pa hM3 hq hr3 hc r1 r2 with k | k | k | k
  · have := step4 F (Wb x) 4 hz2; linarith
  · have := step4 F (Wb x) 5 hz2; linarith
  · linarith
  · linarith

/-- **dual_52**: view-C failure row `E2'_52 >= 0`, i.e. `<x5 - x2, x4 - x0> <= 0`, with `A559`'s
`alpha`s. -/
theorem dual_52 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    (hE : ⟪x 5 - x 2, x 4 - x 0⟫ ≤ 0)
    (hR : 0 < Rg (oblX0 x 5 * (1 - oblX0 x 4)) ((1 - oblX2 x 5) * oblX2 x 4) (oblX6 x 4 * oblX6 x 5)
      ((1 - oblX2 x 5) * (1 - oblX0 x 4) + oblX0 x 5 * oblX2 x 4)
      (oblX0 x 5 * oblX6 x 4 - oblX6 x 5 * (1 - oblX0 x 4))
      (oblX2 x 4 * oblX6 x 5 - (1 - oblX2 x 5) * oblX6 x 4)
      (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hv : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu : x 2 - x 5 = (-oblX0 x 5) • (x 0 - x 1) + (1 - oblX2 x 5) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have e := axle_L hu hv
  have hL : 0 ≤ Lg (oblX0 x 5 * (1 - oblX0 x 4)) ((1 - oblX2 x 5) * oblX2 x 4) (oblX6 x 4 * oblX6 x 5)
      ((1 - oblX2 x 5) * (1 - oblX0 x 4) + oblX0 x 5 * oblX2 x 4)
      (oblX0 x 5 * oblX6 x 4 - oblX6 x 5 * (1 - oblX0 x 4))
      (oblX2 x 4 * oblX6 x 5 - (1 - oblX2 x 5) * oblX6 x 4)
      (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) := by
    have e' : ⟪x 2 - x 5, x 4 - x 0⟫ = -⟪x 5 - x 2, x 4 - x 0⟫ := by
      rw [← neg_sub, inner_neg_left]
    have : Lg (oblX0 x 5 * (1 - oblX0 x 4)) ((1 - oblX2 x 5) * oblX2 x 4) (oblX6 x 4 * oblX6 x 5)
      ((1 - oblX2 x 5) * (1 - oblX0 x 4) + oblX0 x 5 * oblX2 x 4)
      (oblX0 x 5 * oblX6 x 4 - oblX6 x 5 * (1 - oblX0 x 4))
      (oblX2 x 4 * oblX6 x 5 - (1 - oblX2 x 5) * oblX6 x 4)
      (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) = ⟪x 2 - x 5, x 4 - x 0⟫ := by
      rw [e]; unfold Lg; ring
    rw [this, e']; linarith
  exact dual_gen F h hD h9pa hM3 hq hr3 hc hF025 hF046 (mul_pos hc4 hf) hL hR hs4 hs5 h25

/-- common shape of the three instantiations: `L = <x i - x j, x4 - x0>` with explicit coordinates. -/
theorem dual_inst (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    {i j : Fin 7} {u0 u1 u2 a0 a1 a2 b01 b02 b12 : ℝ}
    (hu : x i - x j = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1))
    (ha0 : a0 = u0 * (oblX0 x 4 - 1)) (ha1 : a1 = u1 * oblX2 x 4) (ha2' : a2 = -(u2 * oblX6 x 4))
    (hb01 : b01 = -(u0 * oblX2 x 4 + u1 * (oblX0 x 4 - 1)))
    (hb02 : b02 = -(u0 * oblX6 x 4 + u2 * (oblX0 x 4 - 1)))
    (hb12 : b12 = -(u1 * oblX6 x 4 + u2 * oblX2 x 4))
    (ha2 : 0 < a2) (hE : 0 ≤ ⟪x i - x j, x 4 - x 0⟫)
    (hR : 0 < Rg a0 a1 a2 b01 b02 b12 (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hv : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have e := axle_L hu hv
  subst ha0 ha1 ha2' hb01 hb02 hb12
  exact dual_gen F h hD h9pa hM3 hq hr3 hc hF025 hF046 ha2 (by rw [← e]; exact hE) hR hs4 hs5 h25

/-- **dual_65** (guard `f < 1`): `E2'_65 >= 0`, i.e. `<x6 - x5, x4 - x0> <= 0`. -/
theorem dual_65 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    (hf1 : oblX6 x 5 < 1)
    (hE : ⟪x 6 - x 5, x 4 - x 0⟫ ≤ 0)
    (hR : 0 < Rg (-(oblX0 x 5 * (1 - oblX0 x 4))) (oblX2 x 5 * oblX2 x 4)
      ((1 - oblX6 x 5) * oblX6 x 4)
      (oblX2 x 5 * (1 - oblX0 x 4) - oblX0 x 5 * oblX2 x 4)
      (-(1 - oblX6 x 5) * (1 - oblX0 x 4) - oblX0 x 5 * oblX6 x 4)
      ((1 - oblX6 x 5) * oblX2 x 4 - oblX6 x 4 * oblX2 x 5)
      (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hu : x 5 - x 6 = (oblX0 x 5) • (x 0 - x 1) + (oblX2 x 5) • (x 2 - x 1) + (oblX6 x 5 - 1) • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hE' : 0 ≤ ⟪x 5 - x 6, x 4 - x 0⟫ := by
    have : ⟪x 5 - x 6, x 4 - x 0⟫ = -⟪x 6 - x 5, x 4 - x 0⟫ := by rw [← neg_sub, inner_neg_left]
    linarith
  exact dual_inst F h hD h9pa hM3 hq hr3 hc hF025 hF046 hu
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (mul_pos (sub_pos.2 hf1) hc4) hE' hR hs4 hs5 h25

/-- **dual_45** (guard `f < c`): `E2'_45 >= 0`, i.e. `<x4 - x5, x4 - x0> <= 0`. -/
theorem dual_45 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    (hcf : oblX6 x 5 < oblX6 x 4)
    (hE : ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0)
    (hR : 0 < Rg ((oblX0 x 4 - oblX0 x 5) * (1 - oblX0 x 4)) ((oblX2 x 5 - oblX2 x 4) * oblX2 x 4)
      ((oblX6 x 4 - oblX6 x 5) * oblX6 x 4)
      ((oblX2 x 5 - oblX2 x 4) * (1 - oblX0 x 4) + (oblX0 x 4 - oblX0 x 5) * oblX2 x 4)
      (-(oblX6 x 4 - oblX6 x 5) * (1 - oblX0 x 4) + (oblX0 x 4 - oblX0 x 5) * oblX6 x 4)
      ((oblX6 x 4 - oblX6 x 5) * oblX2 x 4 - (oblX2 x 5 - oblX2 x 4) * oblX6 x 4)
      (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hu : x 5 - x 4 = (oblX0 x 5 - oblX0 x 4) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 4) • (x 2 - x 1)
      + (oblX6 x 5 - oblX6 x 4) • (x 6 - x 1) := by
    rw [T.rep 5, T.rep 4]; module
  have hE' : 0 ≤ ⟪x 5 - x 4, x 4 - x 0⟫ := by
    have : ⟪x 5 - x 4, x 4 - x 0⟫ = -⟪x 4 - x 5, x 4 - x 0⟫ := by rw [← neg_sub, inner_neg_left]
    linarith
  exact dual_inst F h hD h9pa hM3 hq hr3 hc hF025 hF046 hu
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (mul_pos (sub_pos.2 hcf) hc4) hE' hR hs4 hs5 h25

end Minimality.Cell1Dual
