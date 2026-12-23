module

public import Minimality.B17S5

@[expose] public section

set_option autoImplicit false

/-!
# b17w0: the `Wzero` closer (BoxL2 cascade S5, case `m + delta <= 0`)

View `W0 = capView x 0 omega5 1 = m e2 + e6` (frame `e0 = x0 - x1`, `e2 = x2 - x1`, `e6 = x6 - x1`).
* signs (`n0_W0` ... `n7_W0`): `n0, n1, n4 < 0`, `n6, n7 > 0`, `n2 = n5 = 0`;
* depths (`wz_depth`): `z2 <= z0 < z4`, `z6 < z3`, `z2 < z5`, `0 <= n8.W0 -> z6 < z4`, `z4 < z3 or z5 < z3`;
* `wzero_lexAny`: the closer, through `B17.w_closer` with tilts `e0` and `e0 + (2/m) e6`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.B17 Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b
open Minimality.TailK2Close Minimality.TailK1aClose Minimality.T24.HC Minimality.T24.Corner
open Minimality.ChainAssembly
open Minimality.H24K.SAT (OB1)

namespace Minimality.B17W0

variable {x : Fin 7 → ℝ³}

/-! ## 1. pure algebra -/

theorem alg_B3 {p q r m B0 B2 B6 : ℝ} (hp : 0 < p) (hr : 1 < r) (hm : p + q ≤ m * (r - 1))
    (hB : B2 ≤ B0) (hB2 : B2 ≤ 0) (hW : 0 < B6 + m * B2) : B6 < p * B0 + q * B2 + r * B6 := by
  linarith only [mul_pos (sub_pos.2 hr) hW, mul_nonneg hp.le (sub_nonneg.2 hB),
    mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hB2), hr, hW, hp, hB, hm, hB2]

private theorem alg_B5 {d e f m B0 B2 B6 : ℝ} (hd : 0 < d) (hf : 0 < f) (hm : d + e - 1 = m * f)
    (hB : B2 ≤ B0) (hW : 0 < B6 + m * B2) : B2 < d * B0 + e * B2 + f * B6 := by
  have : d * B0 + e * B2 + f * B6 - B2 = d * (B0 - B2) + f * (B6 + m * B2) := by
    linear_combination B2 * hm
  linarith only [mul_nonneg hd.le (sub_nonneg.2 hB), mul_pos hf hW, this, hd, hB, hf, hW]

private theorem alg_B4 {a b c m B0 B2 B6 : ℝ} (hc : 0 < c) (h1 : a + b - 1 < c * m) (h2 : a < 1 → b ≤ c * m)
    (hB : B2 ≤ B0) (hB0 : B0 ≤ 0) (hB2 : B2 ≤ 0) (hW : 0 < B6 + m * B2) :
    B0 < a * B0 + b * B2 + c * B6 := by
  rcases le_or_gt 1 a with ha | ha
  · linarith only [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hB), mul_pos hc hW, mul_nonneg (sub_pos.2 h1).le (neg_nonneg.2 hB2), ha, hB, hc, hW, h1, hB2]
  · linarith only [mul_nonneg (sub_pos.2 ha).le (neg_nonneg.2 hB0), mul_nonneg (sub_nonneg.2 (h2 ha)) (neg_nonneg.2 hB2), mul_pos hc hW, ha, hB0, hB2, hc, hW]

private theorem alg_B64 {a b c m B0 B2 B6 : ℝ} (ha : 0 < a) (hm : 0 < m) (hab : 0 < a + b)
    (hc : a + b < m * (c - 1)) (hB : B2 ≤ B0) (hB2 : B2 ≤ 0) (hW : 0 < B6 + m * B2) :
    B6 < a * B0 + b * B2 + c * B6 := by
  have hc1 : 0 < c - 1 := (mul_pos_iff_of_pos_left hm).1 (by linarith)
  linarith only [mul_nonneg ha.le (sub_nonneg.2 hB),
    mul_nonneg (sub_pos.2 hc).le (neg_nonneg.2 hB2), mul_pos hc1 hW, ha, hB, hc, hB2, hc1, hW]

/-- from `m u2 + g >= 0` and the two incidences of face `8`: `a + b < m (c - 1)`. -/
theorem n8_alg {a b c p q r w m u0 u2 g : ℝ} (hg : 0 < g) (hu2 : u2 < g) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hwp : w * p = q + r - 1)
    (hA : p * u0 + q * u2 = (1 - r) * g) (hB : a * u0 + b * u2 = (1 - c) * g)
    (hwa : 0 < w * a - b - c + 1) (hm0 : 0 < m) (hmr : p + q < m * (r - 1))
    (hn : 0 ≤ m * u2 + g) : a + b < m * (c - 1) := by
  have hDu2 : (a * q - b * p) * u2 = (p * (c - 1) - a * (r - 1)) * g := by
    linear_combination a * hA - p * hB
  have hD1 : (a * q - b * p) * (g - u2) = p * (w * a - b - c + 1) * g := by
    linear_combination (-1 : ℝ) * hDu2 + (-a * g) * hwp
  have hDpos : 0 < a * q - b * p := by
    have h0 : 0 < (a * q - b * p) * (g - u2) := by
      rw [hD1]; exact mul_pos (mul_pos hp hwa) hg
    exact (mul_pos_iff_of_pos_right (sub_pos.2 hu2)).1 h0
  have hE : 0 < (p + q) * u2 + (r - 1) * g := by
    have h0 : 0 < m * ((p + q) * u2 + (r - 1) * g) := by
      linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ p + q) hn,
        mul_pos (sub_pos.2 hmr) hg, hp, hq, hn, hmr, hg]
    exact (mul_pos_iff_of_pos_left hm0).1 h0
  have hu20 : 0 < u2 - u0 := by
    have h0 : p * (u2 - u0) = (p + q) * u2 + (r - 1) * g := by linear_combination (-1 : ℝ) * hA
    have : 0 < p * (u2 - u0) := by rw [h0]; exact hE
    exact (mul_pos_iff_of_pos_left hp).1 this
  have h3 : (a * q - b * p) * (u2 - u0) = ((p + q) * (c - 1) - (a + b) * (r - 1)) * g := by
    linear_combination (a + b) * hA - (p + q) * hB
  have h4 : 0 < ((p + q) * (c - 1) - (a + b) * (r - 1)) * g := by
    rw [← h3]; exact mul_pos hDpos hu20
  have h5 : 0 < (p + q) * (c - 1) - (a + b) * (r - 1) := (mul_pos_iff_of_pos_right hg).1 h4
  have hc1 : 0 < c - 1 := by
    have h6 : 0 < (a + b) * (r - 1) := mul_pos (by linarith) (by linarith)
    exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < p + q)).1 (by linarith)
  by_contra hn'
  push Not at hn'
  linarith only [mul_le_mul_of_nonneg_right hn' (by linarith : (0 : ℝ) ≤ r - 1),
    mul_lt_mul_of_pos_right hmr hc1, hr, h5, hn', hmr, hc1]

/-- `n6 . W0 > 0` algebra. -/
private theorem alg_n6 {p q r d e f m h α γ : ℝ} (hd : 0 < d) (hm0 : 0 < m) (hh : 0 < h) (hrd : 0 < r * d - p * f)
    (hmr : p + q < m * (r - 1)) (hmf : d + e - 1 = m * f)
    (e3 : h = p * α + q * h + r * γ) (e5 : h = d * α + e * h + f * γ) : 0 < m * h + γ := by
  have key : (r * d - p * f) * (m * h + γ) = d * (m * r - p - q + 1) * h := by
    linear_combination (-d) * e3 + p * e5 + (p * h) * hmf
  have hpos : 0 < d * (m * r - p - q + 1) * h := mul_pos (mul_pos hd (by linarith only [hm0, hmr])) hh
  rw [← key] at hpos
  exact (mul_pos_iff_of_pos_left hrd).1 hpos

/-- `b < c m` from the quad relation. -/
theorem alg_cm_b {a b c d e f l m q r s t : ℝ} (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (ht : 0 < t) (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) (F1 : a + b - 1 < c * m) (F2 : d + f - 1 < e * l)
    (hlb : l * b = a + c - 1) (hmf : d + e - 1 = m * f) (hq : q = s * b + t * e) (hr' : r = s * c + t * f)
    (hqm : q < m * r) : b < c * m := by
  have h1 : (1 + l) * b < (1 + m) * c := by linarith only [F1, hlb]
  have h2 : (1 + m) * f < (1 + l) * e := by linarith only [F2, hmf]
  have hAB : 0 < (1 + l) * (1 + m) := mul_pos (by linarith) (by linarith)
  have hbf : b * f < c * e := by
    have := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    by_contra h
    push Not at h
    linarith only [mul_le_mul_of_nonneg_left h hAB.le, this, h, hAB]
  have hcq : b * r < c * q := by
    have : c * q - b * r = t * (c * e - b * f) := by rw [hq, hr']; ring
    linarith only [mul_pos ht (sub_pos.2 hbf), this, ht, hbf]
  by_contra h
  push Not at h
  linarith only [mul_le_mul_of_nonneg_right h hr.le, mul_lt_mul_of_pos_left hqm hc, hcq, h, hr,
    hqm, hc]

/-! ## 2. small frame facts -/

private theorem pos_obl (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 3 ∧ 0 < oblX2 x 3 ∧ 0 < oblX0 x 4 ∧ 0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧
    0 < oblX0 x 5 ∧ 0 < oblX2 x 5 ∧ 0 < oblX6 x 5 := by
  have T := T24.M4.type24OfFac F
  exact ⟨T.X0_pos (v := 3) (by decide), T.X2_pos (v := 3) (by decide), T.X0_pos (v := 4) (by decide),
    T.X2_pos (v := 4) (by decide), T.X6_pos (v := 4) (by decide), T.X0_pos (v := 5) (by decide),
    T.X2_pos (v := 5) (by decide), T.X6_pos (v := 5) (by decide)⟩

private theorem om5_mul (F : S0xFac 9 s0x_S24 x) : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
  have h := yf52_mul_o5 F
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  rw [o5_eq_omega5 F, y0, y1, y2] at h
  linear_combination h

private theorem f2_x6 (F : S0xFac 9 s0x_S24 x) : F.f 2 (x 6) = (o5_of x + 1) * F.f 2 (x 1) := by
  have e5 := b17_frep F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  rw [← y0, ← y1, ← y2] at e5
  have ho := yf52_mul_o5 F
  have hk : Yf x 5 2 ≠ 0 := (yf52_pos' F).ne'
  apply mul_left_cancel₀ hk
  linear_combination (-1 : ℝ) * e5 + (-F.f 2 (x 1)) * ho

private theorem f4_x2 (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -(omega4 x) * (-F.f 4 (x 1)) := by
  have hb : 0 < oblX2 x 4 := (T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have h44 := b17_frep F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h44
  have hl : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; field_simp
  apply mul_left_cancel₀ hb.ne'
  linear_combination (-1 : ℝ) * h44 - F.f 4 (x 1) * hl

private theorem hst_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) : 1 < s + t := by
  have e := congrArg (fun y => ⟪F.N 7, y⟫) hx3
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  have z3 := F.zero 7 3 (by decide)
  have n0 := F.neg 7 0 (by decide)
  have n4 := F.neg 7 4 (by decide)
  have n5 := F.neg 7 5 (by decide)
  rw [z3] at e
  by_contra h
  push Not at h
  linarith only [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 n0.le), mul_pos hs (neg_pos.2 n4),
    mul_pos ht (neg_pos.2 n5), e, h, n0, hs, n4, ht, n5]

/-- crown `h2`: `p + q < m (r - 1)`, in frame coordinates. -/
theorem m_r_gt (F : S0xFac 9 s0x_S24 x) (h2 : 0 < ⟪F.N 2, x 6 - x 3⟫) :
    oblX0 x 3 + oblX2 x 3 < omega5 x * (oblX6 x 3 - 1) := by
  have e := b17_frep F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), f2_x6 F] at e
  rw [F.inner_sub] at h2
  have hk : 0 < -F.f 2 (x 1) := by linarith [F.neg 2 1 (by decide)]
  have h2' : 0 < F.f 2 (x 6) - F.f 2 (x 3) := h2
  rw [f2_x6 F] at h2'
  have : F.f 2 (x 3) = F.f 2 (x 1) + oblX0 x 3 * (0 - F.f 2 (x 1)) + oblX2 x 3 * (0 - F.f 2 (x 1)) +
      oblX6 x 3 * ((o5_of x + 1) * F.f 2 (x 1) - F.f 2 (x 1)) := by linarith
  rw [this, o5_eq_omega5 F] at h2'
  by_contra hc
  push Not at hc
  linarith only [mul_nonneg hk.le (sub_nonneg.2 hc), h2', hk, hc]

/-- `a + b - 1 < c m` (strict support of face `025` at `x4`). -/
theorem cm_gt (F : S0xFac 9 s0x_S24 x) : oblX0 x 4 + oblX2 x 4 - 1 < oblX6 x 4 * omega5 x := by
  have e := b17_frep F 2 4
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), f2_x6 F, o5_eq_omega5 F] at e
  have h4 := F.neg 2 4 (by decide)
  have h1 := F.neg 2 1 (by decide)
  by_contra hc
  push Not at hc
  linarith only [mul_nonneg (neg_nonneg.2 h1.le) (sub_nonneg.2 hc), e, h4, h1, hc]

/-- `d + f - 1 < e l` (strict support of face `046` at `x5`). -/
private theorem df_lt (F : S0xFac 9 s0x_S24 x) : oblX0 x 5 + oblX6 x 5 - 1 < oblX2 x 5 * omega4 x := by
  have e := b17_frep F 4 5
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have h5 := F.neg 4 5 (by decide)
  have h1 := F.neg 4 1 (by decide)
  have hb2 := f4_x2 F
  by_contra hc
  push Not at hc
  have e' : F.f 4 (x 5) = F.f 4 (x 1) * (1 - oblX0 x 5 - oblX6 x 5 + oblX2 x 5 * omega4 x) := by
    have : F.f 4 (x 2) = F.f 4 (x 1) + -(omega4 x) * (-F.f 4 (x 1)) := by linarith
    rw [this] at e
    linear_combination e
  linarith only [mul_nonneg (neg_nonneg.2 h1.le) (sub_nonneg.2 hc), h5, e', h1, hc]

/-- `w a - b - c + 1 > 0` at `x4` (strict `236` support), as `B17.wd_pos` at `x5`. -/
private theorem wa4_pos (F : S0xFac 9 s0x_S24 x) :
    0 < omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 + 1 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := Minimality.C2E36.omega3_mul_X0 F
  have h3 := b17_frep F 7 3
  have h5 := b17_frep F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h5
  have hu : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h50 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have key : oblX0 x 3 * F.f 7 (x 4) =
      F.f 7 (x 1) * (oblX0 x 3 * (omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 + 1)) := by
    linear_combination (oblX0 x 3) * h5 - (oblX0 x 4) * h3 + (-(F.f 7 (x 1) * oblX0 x 4)) * hwp
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg hp.le (neg_nonneg.2 hn), mul_pos hp (neg_pos.2 hu),
    mul_nonneg (mul_nonneg hp.le (neg_nonneg.2 hn)) (neg_nonneg.2 hu.le),
    mul_pos hp (neg_pos.2 h50), key, hp, hn, hu, h50]

/-- the `x3 = x0 + s (x4 - x0) + t (x5 - x0)` relation on the frame coordinates `b`, `c`. -/
theorem quad_qr (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  have e := fun k : Fin 9 => congrArg (fun y => ⟪F.N k, y⟫) hx3
  have e1 := e 1
  have e0 := e 0
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e1 e0
  have h1v : ∀ v : Fin 7, F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := fun v => by
    have := b17_frep F 1 v
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at this
    linear_combination this
  have h0v : ∀ v : Fin 7, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := fun v => by
    have := b17_frep F 0 v
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at this
    linear_combination this
  rw [F.zero 1 0 (by decide), h1v 3, h1v 4, h1v 5] at e1
  rw [F.zero 0 0 (by decide), h0v 3, h0v 4, h0v 5] at e0
  have n1 : F.f 1 (x 2) ≠ 0 := (F.neg 1 2 (by decide)).ne
  have n0 : F.f 0 (x 6) ≠ 0 := (F.neg 0 6 (by decide)).ne
  refine ⟨?_, ?_⟩
  · have : (oblX2 x 3 - (s * oblX2 x 4 + t * oblX2 x 5)) * F.f 1 (x 2) = 0 := by linear_combination e1
    have := (mul_eq_zero.1 this).resolve_right n1
    linarith
  · have : (oblX6 x 3 - (s * oblX6 x 4 + t * oblX6 x 5)) * F.f 0 (x 6) = 0 := by linear_combination e0
    have := (mul_eq_zero.1 this).resolve_right n0
    linarith

/-! ## 3. the view `W0` and its facet signs -/

/-- `W0 = (0, m, 1)` in the frame `(e0, e2, e6)`. -/
noncomputable def W0 (x : Fin 7 → ℝ³) : ℝ³ := capView x 0 (omega5 x) 1

private theorem W0_eq (x : Fin 7 → ℝ³) : W0 x = omega5 x • (x 2 - x 1) + (x 6 - x 1) := by
  simp [W0, capView]

private theorem inner_N_W0 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, W0 x⟫ = omega5 x * (F.f t (x 2) - F.f t (x 1)) + (F.f t (x 6) - F.f t (x 1)) := by
  rw [W0_eq, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem n0_W0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, W0 x⟫ < 0 := by
  rw [inner_N_W0, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
  have := F.neg 0 6 (by decide)
  linarith

private theorem n1_W0 (F : S0xFac 9 s0x_S24 x) (hm : 0 < omega5 x) : ⟪F.N 1, W0 x⟫ < 0 := by
  rw [inner_N_W0, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  have := mul_neg_of_pos_of_neg hm (F.neg 1 2 (by decide))
  linarith

private theorem n2_W0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, W0 x⟫ = 0 := by
  rw [inner_N_W0, F.zero 2 2 (by decide), f2_x6 F, o5_eq_omega5 F]; ring

private theorem n5_W0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, W0 x⟫ = 0 := by
  rw [inner_N_W0, F.zero 5 2 (by decide), F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; ring

theorem n7_W0 (F : S0xFac 9 s0x_S24 x) (hm : 0 < omega5 x) : 0 < ⟪F.N 7, W0 x⟫ := by
  rw [inner_N_W0, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  have := mul_pos hm (neg_pos.2 (F.neg 7 1 (by decide)))
  nlinarith [neg_pos.2 (F.neg 7 1 (by decide))]

private theorem n4_W0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : ⟪F.N 4, W0 x⟫ < 0 := by
  have h45 : 1 < omega4 x * omega5 x := Minimality.omega_prod_gt_one hC.2.1 hC.2.2.1 hC.1 (by
    have h := hC.2.2.2
    unfold Delta24 at h
    linarith [show omega4 x * omega5 x * omega3 x = omega3 x * omega4 x * omega5 x by ring])
  rw [inner_N_W0, f4_x2 F, F.zero 4 6 (by decide)]
  have hf1 := F.neg 4 1 (by decide)
  nlinarith [mul_pos (neg_pos.2 hf1) (sub_pos.2 h45)]

private theorem n6_W0 (F : S0xFac 9 s0x_S24 x) (hm0 : 0 < omega5 x)
    (hmr : oblX0 x 3 + oblX2 x 3 < omega5 x * (oblX6 x 3 - 1)) : 0 < ⟪F.N 6, W0 x⟫ := by
  obtain ⟨hp, hq, -, -, -, hd, he, hf⟩ := pos_obl F
  have hrd := rd_pf_pos F
  have e3 := b17_frep F 6 3
  have e5 := b17_frep F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have hh : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
  have hmf := om5_mul F
  rw [inner_N_W0, F.zero 6 2 (by decide)]
  have := alg_n6 (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (d := oblX0 x 5) (e := oblX2 x 5)
    (f := oblX6 x 5) (m := omega5 x) (h := -F.f 6 (x 1)) (α := F.f 6 (x 0) - F.f 6 (x 1))
    (γ := F.f 6 (x 6) - F.f 6 (x 1)) hd hm0 hh hrd hmr hmf.symm (by linarith) (by linarith)
  linarith

/-! ## 4. depth facts at `W0` -/

private theorem depth_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪x v - x 1, W0 x⟫ = oblX0 x v * ⟪x 0 - x 1, W0 x⟫ + oblX2 x v * ⟪x 2 - x 1, W0 x⟫ +
      oblX6 x v * ⟪x 6 - x 1, W0 x⟫ := by
  rw [Minimality.Cell2LC.hrep x F v]
  simp only [inner_add_left, real_inner_smul_left]

private theorem B0_nonpos (hO : OB1 x) (hm0 : 0 < omega5 x) : ⟪x 0 - x 1, W0 x⟫ ≤ 0 := by
  rw [W0_eq, inner_add_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hm0.le hO.1) hO.2.1

private theorem B20_le (hm : o5_of x * A025 x + delta012 x ≤ 0) (F : S0xFac 9 s0x_S24 x) :
    ⟪x 2 - x 1, W0 x⟫ ≤ ⟪x 0 - x 1, W0 x⟫ := by
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  rw [o5_eq_omega5 F] at hm
  unfold A025 delta012 at hm
  rw [g01, g02, g11, g12] at hm
  rw [W0_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have c02 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  nlinarith [hm]

private theorem W0_pos (F : S0xFac 9 s0x_S24 x) (hm0 : 0 < omega5 x) :
    0 < ⟪x 6 - x 1, W0 x⟫ + omega5 x * ⟪x 2 - x 1, W0 x⟫ := by
  have hne : W0 x ≠ 0 := fun h0 => by
    have := n7_W0 F hm0
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have h := real_inner_self_pos.2 hne
  have e : ⟪W0 x, W0 x⟫ = ⟪omega5 x • (x 2 - x 1) + (x 6 - x 1), W0 x⟫ := by rw [← W0_eq]
  rw [e, inner_add_left, real_inner_smul_left] at h
  linarith

/-- `n8 . W0 >= 0 -> a + b < m (c - 1)` (the `c > 1` calculation, A17 (86)). -/
theorem h86_W0 (F : S0xFac 9 s0x_S24 x) (hm0 : 0 < omega5 x)
    (hmr : oblX0 x 3 + oblX2 x 3 < omega5 x * (oblX6 x 3 - 1)) (hr : 1 < oblX6 x 3)
    (h : 0 ≤ ⟪F.N 8, W0 x⟫) : oblX0 x 4 + oblX2 x 4 < omega5 x * (oblX6 x 4 - 1) := by
  obtain ⟨hp, hq, ha, hb, -, -, -, -⟩ := pos_obl F
  have hwp := Minimality.C2E36.omega3_mul_X0 F
  have hwa := wa4_pos F
  have e3 := b17_frep F 8 3
  have e4 := b17_frep F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have hg : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hu2 : F.f 8 (x 2) - F.f 8 (x 1) < -F.f 8 (x 1) := by linarith [F.neg 8 2 (by decide)]
  rw [inner_N_W0, F.zero 8 6 (by decide)] at h
  exact n8_alg (u0 := F.f 8 (x 0) - F.f 8 (x 1)) (u2 := F.f 8 (x 2) - F.f 8 (x 1)) (g := -F.f 8 (x 1))
    hg hu2 hp hq ha hb hr hwp (by linarith only [e3, e4, h]) (by linarith only [e3, e4, h]) hwa hm0 hmr (by linarith only [e3, e4, h])

/-- **depth facts at `W0`** (frame coordinates `p q r = x3`, `a b c = x4`, `d e f = x5`). -/
theorem wz_depth (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : OB1 x) (hm0 : 0 < omega5 x) (hr : 1 < oblX6 x 3)
    (hmr : oblX0 x 3 + oblX2 x 3 < omega5 x * (oblX6 x 3 - 1))
    (hm : o5_of x * A025 x + delta012 x ≤ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 2, W0 x⟫ ≤ ⟪x 0, W0 x⟫ ∧ ⟪x 0, W0 x⟫ < ⟪x 4, W0 x⟫ ∧ ⟪x 6, W0 x⟫ < ⟪x 3, W0 x⟫ ∧
      ⟪x 2, W0 x⟫ < ⟪x 5, W0 x⟫ ∧ (0 ≤ ⟪F.N 8, W0 x⟫ → ⟪x 6, W0 x⟫ < ⟪x 4, W0 x⟫) ∧
      (⟪x 4, W0 x⟫ < ⟪x 3, W0 x⟫ ∨ ⟪x 5, W0 x⟫ < ⟪x 3, W0 x⟫) := by
  obtain ⟨hp, hq, ha, hb, hc, hd, he, hf⟩ := pos_obl F
  have hB20 := B20_le hm F
  have hB0 := B0_nonpos hO hm0
  have hW := W0_pos F hm0
  have hB2 : ⟪x 2 - x 1, W0 x⟫ ≤ 0 := hB20.trans hB0
  have hmf := om5_mul F
  have r3 := depth_rep F 3
  have r4 := depth_rep F 4
  have r5 := depth_rep F 5
  have ds : ∀ v w : Fin 7, ⟪x v - x w, W0 x⟫ = ⟪x v, W0 x⟫ - ⟪x w, W0 x⟫ := fun v w => by
    rw [inner_sub_left]
  have d0 := ds 0 1
  have d2 := ds 2 1
  have d3 := ds 3 1
  have d4 := ds 4 1
  have d5 := ds 5 1
  have d6 := ds 6 1
  -- the facts on the frame coordinates
  have hcm1 := cm_gt F
  have hqm : oblX2 x 3 < omega5 x * oblX6 x 3 := by linarith only [hm0, hmr, hp]
  obtain ⟨hq3, hr3⟩ := quad_qr F hx3
  have hl : 0 < omega4 x := hC.2.1
  have hlb : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by unfold omega4; field_simp
  have hcmb : oblX2 x 4 < oblX6 x 4 * omega5 x :=
    alg_cm_b (s := s) (t := t) hb hc hf ht hl hm0 (by linarith) hcm1 (df_lt F) hlb hmf.symm hq3 hr3 hqm
  have D1 : ⟪x 2, W0 x⟫ ≤ ⟪x 0, W0 x⟫ := by linarith
  have D2 : ⟪x 0, W0 x⟫ < ⟪x 4, W0 x⟫ := by
    have := alg_B4 hc hcm1 (fun _ => hcmb.le) hB20 hB0 hB2 hW
    linarith
  have D3 : ⟪x 6, W0 x⟫ < ⟪x 3, W0 x⟫ := by
    have := alg_B3 hp hr hmr.le hB20 hB2 hW
    linarith
  have D4 : ⟪x 2, W0 x⟫ < ⟪x 5, W0 x⟫ := by
    have := alg_B5 hd hf hmf.symm hB20 hW
    linarith
  have D5 : 0 ≤ ⟪F.N 8, W0 x⟫ → ⟪x 6, W0 x⟫ < ⟪x 4, W0 x⟫ := fun h => by
    have := alg_B64 ha hm0 (by linarith) (h86_W0 F hm0 hmr hr h) hB20 hB2 hW
    linarith
  have hst := hst_of F hx3 hs ht
  have hz3 : ⟪x 3, W0 x⟫ - ⟪x 0, W0 x⟫ =
      s * (⟪x 4, W0 x⟫ - ⟪x 0, W0 x⟫) + t * (⟪x 5, W0 x⟫ - ⟪x 0, W0 x⟫) := by
    have := congrArg (fun y => ⟪y, W0 x⟫) hx3
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at this
    linarith
  have D6 : ⟪x 4, W0 x⟫ < ⟪x 3, W0 x⟫ ∨ ⟪x 5, W0 x⟫ < ⟪x 3, W0 x⟫ := by
    rcases lt_or_ge ⟪x 0, W0 x⟫ ⟪x 5, W0 x⟫ with h5 | h5
    · rcases min_lt_comb hs ht hst (sub_pos.2 D2) (sub_pos.2 h5) with h | h
      · left; linarith
      · right; linarith
    · right
      have h6 : 0 ≤ omega5 x * (-⟪x 2 - x 1, W0 x⟫) := mul_nonneg hm0.le (neg_nonneg.2 hB2)
      linarith
  exact ⟨D1, D2, D3, D4, D5, D6⟩

/-! ## 5. the closer -/

private theorem tie20 (hB : 0 < B025 x) : ⟪x 2, x 0 - x 1⟫ < ⟪x 0, x 0 - x 1⟫ := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have c := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have : ⟪x 0 - x 2, x 0 - x 1⟫ = B025 x := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel]
    unfold B025
    rw [g00, g01, inner_sub_left, c]
  rw [inner_sub_left] at this
  linarith

/-- **Wzero closer.** -/
theorem wzero_lexAny {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hbox : BoxL2 x F) (hm : o5_of x * A025 x + delta012 x ≤ 0) : Gen.LexAny F := by
  have hC : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hO : OB1 x := hCR.1
  have hCR' := hCR
  obtain ⟨-, -, -, -, hs, ht, hx3, -⟩ := hCR'
  have hm0 : 0 < omega5 x := hC.2.2.1
  have hr1 : 1 < Yf x 3 2 := Minimality.A8.r_gt_of_n7_pos hCR hbox.2
  obtain ⟨-, -, h2, -, -⟩ := Minimality.A11.crown_data_of_rgt1 hCR hr1
  obtain ⟨y30, y31, y32⟩ := yf_obl F 3
  have hr : 1 < oblX6 x 3 := by rw [← y32]; exact hr1
  have hmr := m_r_gt F h2
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  have hB' : 0 < B025 x := by unfold B025; exact hB
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := wz_depth F hC hO hm0 hr hmr hm hs ht hx3
  refine w_closer F (W0 x) (x 0 - x 1) ((x 0 - x 1) + (2 / omega5 x) • (x 6 - x 1)) (x 6 - x 1)
    (n0_W0 F) (n1_W0 F hm0) (n4_W0 F hC) (n6_W0 F hm0 hmr) (n7_W0 F hm0) (n2_W0 F) (n5_W0 F).le
    (v36_t8 F) ?_
  rcases le_or_gt 0 ⟪F.N 3, W0 x⟫ with h3 | h3
  · refine Or.inl ⟨h3, fun _ => ?_, ?_, fun _ => ?_, Or.inl ⟨ll_of_le_tie D1 (tie20 hB'), ll_of_lt D2, ll_of_lt D3⟩, D5⟩
    · rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
    · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
    · rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  · refine Or.inr ⟨h3.le, fun h => absurd h h3.ne, ?_, fun _ => ?_, D4, D3, D5, D6⟩
    · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 2 0 (by decide),
        f2_x6 F, o5_eq_omega5 F]
      have : 2 / omega5 x * ((omega5 x + 1) * F.f 2 (x 1) - F.f 2 (x 1)) = 2 * F.f 2 (x 1) := by
        field_simp
        ring
      linarith [F.neg 2 1 (by decide)]
    · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 5 1 (by decide),
        F.zero 5 6 (by decide)]
      linarith [F.neg 5 0 (by decide)]

end Minimality.B17W0
