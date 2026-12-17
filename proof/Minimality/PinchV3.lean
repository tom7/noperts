module

public import Minimality.PinchV2
public import Minimality.A8
public import Minimality.A583

@[expose] public section

/-!
# PinchV3: A602 derives `hXIK` and the row `z0 < z4` of `PEDepthRest`

Pure real algebra (`f_lt_r`, `ao3_lt_c`, `b_lt_one`, `xik_scalar`, `z04_ip`, partial certificates
`zero_part`, `slope_24`), then the vector layer `pedepth_of_rest'` / `pe_endpoint_freeAny''` /
`pinch_Vneg_freeAny''`.  The named inputs `hXIK` and the seventh row are replaced by
`hq1 : q ≤ 1`, `hd1 : d ≤ 1`, `hh4 : 1 ≤ h012 x 4` (`A8.pkg2` gives it from `r ≤ 1`) and `HoleRows x`.
Exact test: w727/a602t (t602.cc, all claims on the 10,003 strict-#8 V < 0, c > r orientations).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter

namespace Minimality.PinchV3

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF
  Minimality.H24K.SAT Minimality.A5Dom Minimality.PinchV Minimality.T24.Corner Minimality.T24.Kenobi
  Minimality.T24.Sym Minimality.T24.Z0 Minimality.TailK2Close Minimality.CoverOB1
  Minimality.PinchV2 Minimality.FootView012 Minimality.FootView012b Minimality.LC126Red

/-! ### Shape lemmas -/

/-- (L1) `f < r`. -/
theorem pe_f_lt_r {s t c f r : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hf : 0 < f) (hc : 0 < c)
    (hr : r = s * c + t * f) (hrc : r < c) : f < r := by
  have hs1 : s < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos ht hf, mul_nonneg (sub_nonneg.2 h) hc.le]
  have h1 : 0 < 1 - s := by linarith
  have key : t * f < (1 - s) * r := by nlinarith [mul_pos hs (sub_pos.2 hrc)]
  have h2 : (1 - s) * f < t * f := by nlinarith [mul_pos (show 0 < t - (1 - s) by linarith) hf]
  have : (1 - s) * f < (1 - s) * r := by linarith
  exact lt_of_mul_lt_mul_left this h1.le

/-- (L2) `a o3 < p o3 ≤ r < c`, the part `a o3 < c`. -/
theorem ao3_lt_c {a p q r c o3 : ℝ} (hap : a < p) (ho3 : 0 < o3) (hp : p * o3 = q + r - 1) (hq : q ≤ 1)
    (hrc : r < c) : a * o3 < c := by
  nlinarith [mul_lt_mul_of_pos_right hap ho3]

/-- (L3) `b < 1`. -/
theorem b_lt_one {a b c o3 : ℝ} (h : b + c - o3 * a < 1) (hao : a * o3 < c) : b < 1 := by
  nlinarith

/-- Section 2: `j < X + i` from `1 ≤ h012(4)`, `HoleRows.0`, `b < 1`, `a o3 < c`. -/
theorem xik_scalar {g X i j k a b c o3 : ℝ} (hg : 0 < g) (hX : 0 < X) (hD : 0 < g * X - i ^ 2) (hi : 0 ≤ i)
    (hk : 0 ≤ k) (ha : 0 < a) (hc : 0 < c) (hb : b < 1)
    (hh4 : c * ((X + i) * j + (g + i) * k) ≤ (a + b - 1) * (g * X - i ^ 2))
    (hhole : g + i ≤ o3 * (X + i)) (hao : a * o3 < c) : j < X + i := by
  have hXi : 0 < X + i := by linarith
  have h1 : c * (X + i) * j ≤ (a + b - 1) * (g * X - i ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg hc.le (show 0 ≤ g + i by linarith)) hk]
  have h2 : (a + b - 1) * (g * X - i ^ 2) < a * (g * X - i ^ 2) := by nlinarith
  have h3 : a * (g * X - i ^ 2) ≤ a * g * (X + i) := by
    nlinarith [mul_nonneg ha.le (mul_nonneg hi (show 0 ≤ g + i by linarith))]
  have h4 : c * j < a * g := by
    have : c * j * (X + i) < a * g * (X + i) := by nlinarith
    exact lt_of_mul_lt_mul_right this hXi.le
  have h5 : a * g ≤ a * o3 * (X + i) := by nlinarith [mul_le_mul_of_nonneg_left hhole ha.le]
  have h6 : a * o3 * (X + i) < c * (X + i) := mul_lt_mul_of_pos_right hao hXi
  have : c * j < c * (X + i) := by linarith
  exact lt_of_mul_lt_mul_left this hc.le

/-- Section 3(A): the row `z0 < z4` at `w0 = -U E0 + (n + U) E1 + E2` (both the `U = 0` part and the slope). -/
theorem z04_ip {g X Y i j k a b c n U : ℝ} (hg : 0 < g) (hX : 0 < X) (hD : 0 < g * X - i ^ 2)
    (hPD : k * k < X * Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hU : 0 < U) (ha1 : a < 1) (hb : 0 < b)
    (hc : 0 < c) (hh4 : c * ((X + i) * j + (g + i) * k) ≤ (a + b - 1) * (g * X - i ^ 2))
    (hn2 : Y + k < n * (X + k)) :
    ip 1 0 0 g X Y i j k (-U) (n + U) 1 < ip a b c g X Y i j k (-U) (n + U) 1 := by
  have hgi : 0 < g + i := by linarith
  have hXi : 0 < X + i := by linarith
  have hXk : 0 < X + k := by linarith
  have hnn : 0 < n * (X + k) - (Y + k) := by linarith
  have hab : 0 ≤ a + b - 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_neg_of_pos h hD, mul_nonneg hc.le (add_nonneg (mul_nonneg hXi.le hj) (mul_nonneg hgi.le hk))]
  have hXY : 0 < X * Y - k * k := by linarith
  have hT1 : 0 < (1 - a) * i + b * X - c * k := by
    have h1 : ((1 - a) * g + b * i) * (X + i) ≤ (g + i) * ((1 - a) * i + b * X - c * k) := by
      nlinarith [mul_nonneg (mul_nonneg hc.le hXi.le) hj]
    have h2 : 0 < ((1 - a) * g + b * i) * (X + i) :=
      mul_pos (by nlinarith [mul_pos (sub_pos.2 ha1) hg, mul_nonneg hb.le hi]) hXi
    exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) hgi.le
  have hZ0 : 0 < n * ((1 - a) * i + b * X - c * k) + ((1 - a) * j + c * Y - b * k) := by
    have e : (X + k) * (n * ((1 - a) * i + b * X - c * k) + ((1 - a) * j + c * Y - b * k)) =
        ((1 - a) * i + b * X - c * k) * (n * (X + k) - (Y + k)) +
        (1 - a) * ((Y + k) * i + (X + k) * j) + (b + c) * (X * Y - k * k) := by ring
    have : 0 < (X + k) * (n * ((1 - a) * i + b * X - c * k) + ((1 - a) * j + c * Y - b * k)) := by
      rw [e]
      have h1 := mul_pos hT1 hnn
      have h2 : 0 ≤ (1 - a) * ((Y + k) * i + (X + k) * j) := by
        have : 0 < Y + k := by nlinarith
        exact mul_nonneg (sub_pos.2 ha1).le (add_nonneg (mul_nonneg this.le hi) (mul_nonneg hXk.le hj))
      have h3 := mul_pos (show 0 < b + c by linarith) hXY
      linarith
    exact pos_of_mul_pos_right this hXk.le
  have hS : 0 < (1 - a) * (g + i) + b * (X + i) + c * (j - k) := by
    have h1 : 0 < (g + i) * ((1 - a) * (g + i) + b * (X + i) + c * (j - k)) := by
      nlinarith [mul_pos (sub_pos.2 ha1) (mul_pos hgi hgi), mul_pos (sub_pos.2 ha1) (mul_pos hg hX),
        mul_nonneg hb.le (mul_nonneg hi (add_nonneg hg.le hX.le)), mul_nonneg hab (mul_nonneg hi hi),
        mul_nonneg hb.le (mul_nonneg hi hi), mul_nonneg hc.le (mul_nonneg (show 0 ≤ g + X + 2 * i by linarith) hj),
        mul_nonneg (mul_nonneg hc.le hXi.le) hj]
    exact pos_of_mul_pos_right h1 hgi.le
  unfold ip
  nlinarith [mul_pos hU hS]

/-- Section 3(B): the `U = 0` part of `z_A - z_6` (`A = (d, e, f)` or `(p, q, r)`), from the `h126`-type bound. -/
theorem zero_part {A B C g X Y i j k n : ℝ} (hX : 0 < X) (hPD : k * k < X * Y) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hA : 0 ≤ A) (hC : C < 1) (hn2 : Y + k < n * (X + k))
    (hh : A * ((Y + k) * i + (X + k) * j) < (B + C - 1) * (X * Y - k * k)) :
    ip 0 0 1 g X Y i j k 0 n 1 < ip A B C g X Y i j k 0 n 1 := by
  have hXk : 0 < X + k := by linarith
  have hY : 0 < Y + k := by nlinarith
  have hnn : 0 < n * (X + k) - (Y + k) := by linarith
  have hXY : 0 < X * Y - k * k := by linarith
  have h0 : 0 ≤ A * ((Y + k) * i + (X + k) * j) :=
    mul_nonneg hA (add_nonneg (mul_nonneg hY.le hi) (mul_nonneg hXk.le hj))
  have hBC : 0 < B + C - 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) hXY.le]
  have hbr : 0 < B * X - A * i + (1 - C) * k := by
    have h1 : A * (Y + k) * i < (B + C - 1) * (X * (Y + k)) := by
      nlinarith [mul_nonneg hA (mul_nonneg hXk.le hj), mul_nonneg hBC.le (mul_nonneg hX.le hk)]
    have h2 : A * i < (B + C - 1) * X := by
      have : (A * i) * (Y + k) < ((B + C - 1) * X) * (Y + k) := by nlinarith
      exact lt_of_mul_lt_mul_right this hY.le
    nlinarith [mul_pos (sub_pos.2 hC) hX, mul_nonneg (sub_pos.2 hC).le hk]
  have e : (X + k) * (ip A B C g X Y i j k 0 n 1 - ip 0 0 1 g X Y i j k 0 n 1) =
      (B * X - A * i + (1 - C) * k) * (n * (X + k) - (Y + k)) +
      ((B + C - 1) * (X * Y - k * k) - A * ((Y + k) * i + (X + k) * j)) := by
    unfold ip; ring
  have : 0 < (X + k) * (ip A B C g X Y i j k 0 n 1 - ip 0 0 1 g X Y i j k 0 n 1) := by
    rw [e]; nlinarith [mul_pos hbr hnn]
  have := pos_of_mul_pos_right this hXk.le
  linarith

/-- Section 3(C): the `U`-slope of `z2 - z4` is positive. -/
theorem slope_24 {g X Y i j k a b c : ℝ} (ha : 0 < a) (hb : b < 1) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (hX : 0 < X) (hc : 0 < c) (hkey : c * j < a * g) :
    ip a b c g X Y i j k (-1) 1 0 < ip 0 1 0 g X Y i j k (-1) 1 0 := by
  unfold ip
  nlinarith [mul_nonneg ha.le hi, mul_pos (sub_pos.2 hb) (show 0 < X + i by linarith), mul_nonneg hc.le hk]

/-! ### Vector layer -/

variable {x : Fin 7 → ℝ³}

theorem gm_eq (x : Fin 7 → ℝ³) :
    Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ ∧ Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ ∧
    Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ ∧ Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ ∧
    Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Gm, frameGram]

/-- `g X - i² > 0` at vertex `1`. -/
theorem gram_D (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 := by
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  obtain ⟨g00, g11, g01, -, -⟩ := gm_eq x
  rw [g00, g11, g01] at hM
  exact hM

/-- `1 ≤ h012 x 4` in scalar form `c ((X+i) j + (g+i) k) ≤ (a + b - 1)(g X - i²)`. -/
theorem hh4_scalar (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hh4 : 1 ≤ h012 x 4) :
    oblX6 x 4 * ((⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * -⟪x 0 - x 1, x 6 - x 1⟫ +
      (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * -⟪x 2 - x 1, x 6 - x 1⟫) ≤
    (oblX0 x 4 + oblX2 x 4 - 1) *
      (⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2) := by
  have hD := gram_D F hO
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hMne : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  obtain ⟨g00, g11, g01, g02, g12⟩ := gm_eq x
  obtain ⟨y0, y1, y2⟩ := Minimality.A583.a583_yf_obl F 4
  rw [h012_eq F hMne, y0, y1, y2, mu012_eq, g00, g11, g01, g02, g12] at hh4
  rw [← mul_div_assoc] at hh4
  have : oblX6 x 4 * ((⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * -⟪x 0 - x 1, x 6 - x 1⟫ +
      (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * -⟪x 2 - x 1, x 6 - x 1⟫) /
      (⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2) ≤
      oblX0 x 4 + oblX2 x 4 - 1 := by linarith
  rwa [div_le_iff₀ hD] at this

/-- Row 0 of `HoleRows`: `g + i ≤ o3 (X + i)`. -/
theorem hole0_scalar (hHR : HoleRows x) :
    ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ ≤
      omega3 x * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) := by
  obtain ⟨g00, g11, g01, -, -⟩ := gm_eq x
  have h := hHR.1
  rw [g00, g11, g01] at h
  nlinarith [h]

/-- Seven rows minus the last (`z0 < z4`). -/
def PEDepthRest6 (x : Fin 7 → ℝ³) (U n : ℝ) : Prop :=
  ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 2 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 6 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  0 < ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  0 < ⟪x 3 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 6 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 3 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫

/-- `hXIK` and the row `z0 < z4` from the geometric facts. -/
theorem xik_r04 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : OB1 x)
    (hrc : oblX6 x 3 < oblX6 x 4) (hpa : oblX0 x 4 < oblX0 x 3) (hq1 : oblX2 x 3 ≤ 1) (hd1 : oblX0 x 5 ≤ 1)
    (hda : oblX0 x 4 < oblX0 x 5)
    (hh4 : 1 ≤ h012 x 4) (hHR : HoleRows x) {n U : ℝ} (hU : 0 < U)
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)) :
    (-⟪x 0 - x 1, x 6 - x 1⟫ ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) ∧
    ip 1 0 0 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫ ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫)
      (-⟪x 0 - x 1, x 6 - x 1⟫) (-⟪x 2 - x 1, x 6 - x 1⟫) (-U) (n + U) 1 <
    ip (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
      ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
      (-⟪x 2 - x 1, x 6 - x 1⟫) (-U) (n + U) 1 := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨hg, hX, hPDk⟩ := gram_facts F
  have hD := gram_D F hO
  have hh4s := hh4_scalar F hO hh4
  obtain ⟨o1, o2, o3⟩ := hO
  have hi : 0 ≤ -⟪x 0 - x 1, x 2 - x 1⟫ := by linarith
  have hj : 0 ≤ -⟪x 0 - x 1, x 6 - x 1⟫ := by linarith
  have hk : 0 ≤ -⟪x 2 - x 1, x 6 - x 1⟫ := by linarith
  have hao3 : 0 < omega3 x := hC.1
  have ha0 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb0 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc0 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have e3 := Minimality.T24.M4.eq3 F
  have hp3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith
  have hao := ao3_lt_c hpa hao3 hp3 hq1 hrc
  have hb1 : oblX2 x 4 < 1 := b_lt_one (T.lt236 (v := 4) (by decide)) hao
  have hhole := hole0_scalar hHR
  have hD' : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ - (-⟪x 0 - x 1, x 2 - x 1⟫) ^ 2 := by
    nlinarith [hD]
  have hXIK := xik_scalar (g := ⟪x 0 - x 1, x 0 - x 1⟫) (X := ⟪x 2 - x 1, x 2 - x 1⟫)
    (i := -⟪x 0 - x 1, x 2 - x 1⟫) (j := -⟪x 0 - x 1, x 6 - x 1⟫) (k := -⟪x 2 - x 1, x 6 - x 1⟫)
    (a := oblX0 x 4) (b := oblX2 x 4) (c := oblX6 x 4) (o3 := omega3 x) hg hX hD' hi hk ha0 hc0 hb1
    (by nlinarith [hh4s]) (by linarith [hhole]) hao
  refine ⟨by linarith, ?_⟩
  exact z04_ip hg hX hD' (by nlinarith [hPDk]) hi hj hk hU (by linarith) hb0 hc0
    (by nlinarith [hh4s]) (by linarith)


/-- Six rows plus the derived `z0 < z4` and `hXIK` give `PEDepth025`. -/
theorem pedepth_of_rest' (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) {s t : ℝ} (ht : 0 < t)
    (hst : 1 < s + t)
    (c3a : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
    (c3b : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5) (c3c : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5)
    (hrc : oblX6 x 3 < oblX6 x 4) (hpa : oblX0 x 4 < oblX0 x 3) (hq1 : oblX2 x 3 ≤ 1)
    (hd1 : oblX0 x 5 ≤ 1) (hda : oblX0 x 4 < oblX0 x 5) (hh4 : 1 ≤ h012 x 4) (hHR : HoleRows x)
    {n U : ℝ} (hU : 0 < U)
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫))
    (hR : PEDepthRest6 x U n) : PEDepth025 x U n := by
  obtain ⟨hXIK, hz⟩ := xik_r04 F hC hO hrc hpa hq1 hd1 hda hh4 hHR hU hn2
  have r04 : ⟪x 0 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
      ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ := by
    have a0 := inner_rep0 (x := x) (-U) (n + U) 1
    have a4 := inner_rep F 4 (-U) (n + U) 1
    rw [one_smul] at a0 a4
    rw [a0, a4]; exact hz
  have hR7 : PEDepthRest x U n := by
    unfold PEDepthRest6 at hR
    unfold PEDepthRest
    exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2, r04⟩
  exact pedepth_of_rest F hO ht hst c3a c3b c3c hU hn2 hXIK hR7

/-- `pe_endpoint_freeAny'` with `hXIK` and the row `z0 < z4` derived (new inputs `q ≤ 1`, `d ≤ 1`,
`1 ≤ h012 x 4`, `HoleRows x`). -/
theorem pe_endpoint_freeAny'' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : OB1 x)
    {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    {p q r a b c d e f n U : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hQ : c < 1 → 0 < a * (1 - r) - p * (1 - c))
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫))
    (hq1 : q ≤ 1) (hd1 : d ≤ 1) (hh4 : 1 ≤ h012 x 4) (hHR : HoleRows x)
    (hR : PEDepthRest6 x U n) : Gen.FreeAny x := by
  have T := Minimality.T24.M4.type24OfFac F
  have hf0 : 0 < f := hf ▸ T.X6_pos (v := 5) (by decide)
  have hc0 : 0 < c := hc ▸ T.X6_pos (v := 4) (by decide)
  have ha0 : 0 < a := ha ▸ T.X0_pos (v := 4) (by decide)
  obtain ⟨c3a', c3b', c3c'⟩ := Minimality.T24.OSpec.e26L_coords F hdec
  have c3a := c3a'; have c3b := c3b'; have c3c := c3c'
  rw [hp, ha, hd] at c3a; rw [hq, hb, he] at c3b; rw [hr, hc, hf] at c3c
  have hfc := Minimality.A592.pe_f_lt_c ht hc0 hst c3c hrc
  have hpa := Minimality.A592.pe_p_gt_a c3a c3c hst hfc hrc hV hda
  have hcr : 0 < c - r := sub_pos.2 hrc
  have hU : 0 < U := by
    have : 0 < (c - r) * U := by rw [hUe]; linarith
    exact pos_of_mul_pos_right this hcr.le
  have hD : PEDepth025 x U n :=
    pedepth_of_rest' F hO hC ht hst c3a' c3b' c3c' (by rw [hr, hc]; exact hrc) (by rw [hp, ha]; exact hpa)
      (by rw [hq]; exact hq1) (by rw [hd]; exact hd1) (by rw [ha, hd]; exact hda) hh4 hHR hU hn2 hR
  have hdet : 0 < a * q - b * p := by
    have := Minimality.A585.aqbp_pos F
    rwa [ha, hq, hb, hp] at this
  have hQ' : 0 < a * (1 - r) - p * (1 - c) := by
    rcases lt_or_ge c 1 with h | h
    · exact hQ h
    · exact Q_pos_of_one_le ha0 hU h hrc hUe
  have ho5 : f * n = d + e - 1 := by
    have q5 := Minimality.T24.M4.eq5 F
    rw [hd, he, hf, hn] at q5; linarith
  have hcf : 0 < c * n - (a + b - 1) := by
    have := T.lt025 (v := 4) (by decide)
    rw [ha, hb, hc, hn] at this; linarith
  have h346 := h346_of_Q c3a c3b c3c ho5 hUe hrc ht hf0 hc0 hcf hQ'
  exact pe_endpoint_freeAny F hC ht hst hdec hp hq hr ha hb hc hd he hf hn hV hrc hda hUe hdet h346 hD

/-- **`V < 0` side**: `hXIK` and `z0 < z4` derived.  `r ≤ 1` gives `1 ≤ h012 x 4` (`A8.pkg2`). -/
theorem pinch_Vneg_freeAny'' {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t) {p q r a b c d e f n U : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hQ : c < 1 → 0 < a * (1 - r) - p * (1 - c))
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫))
    (hq1 : q ≤ 1) (hr1 : r ≤ 1) (hd1 : d ≤ 1) (hHR : HoleRows x)
    (hR : PEDepthRest6 x U n) : False := by
  obtain ⟨hO, hH, _, hF, hs, ht, hx3, _⟩ := hCR
  have hCR' : Minimality.T24.Corner.CoreRestDomain x F s t := ⟨hO, hH, ‹_›, hF, hs, ht, hx3, ‹_›⟩
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hh4 := (Minimality.A8.pkg2 hCR' (by rw [Minimality.A8.yf32_eq F, hr]; exact hr1)).2.1
  exact hF (pe_endpoint_freeAny'' F hH.1.1 hO ht (by linarith) hx3 hp hq hr ha hb hc hd he hf hn hV hrc hda
    hUe hQ hn2 hq1 hd1 hh4 hHR hR)

/-- **Mirror orientation**, `hXIK` and `z0 < z4` derived (all in the `x ∘ pi24` frame). -/
theorem pinch_Vneg_freeAny_mir'' {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ pi24)) {p q r a b c d e f n U : ℝ}
    (hp : oblX0 (x ∘ pi24) 3 = p) (hq : oblX2 (x ∘ pi24) 3 = q)
    (hr : oblX6 (x ∘ pi24) 3 = r) (ha : oblX0 (x ∘ pi24) 4 = a)
    (hb : oblX2 (x ∘ pi24) 4 = b) (hc : oblX6 (x ∘ pi24) 4 = c)
    (hd : oblX0 (x ∘ pi24) 5 = d) (he : oblX2 (x ∘ pi24) 5 = e)
    (hf : oblX6 (x ∘ pi24) 5 = f) (hn : omega5 (x ∘ pi24) = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hQ : c < 1 → 0 < a * (1 - r) - p * (1 - c))
    (hn2 : ⟪(x ∘ pi24) 6 - (x ∘ pi24) 1,
        (x ∘ pi24) 6 - (x ∘ pi24) 1⟫ -
        ⟪(x ∘ pi24) 2 - (x ∘ pi24) 1,
        (x ∘ pi24) 6 - (x ∘ pi24) 1⟫ <
      n * (⟪(x ∘ pi24) 2 - (x ∘ pi24) 1,
        (x ∘ pi24) 2 - (x ∘ pi24) 1⟫ -
        ⟪(x ∘ pi24) 2 - (x ∘ pi24) 1,
        (x ∘ pi24) 6 - (x ∘ pi24) 1⟫))
    (hq1 : q ≤ 1) (hd1 : d ≤ 1) (hh4 : 1 ≤ h012 (x ∘ pi24) 4) (hHR : HoleRows (x ∘ pi24))
    (hR : PEDepthRest6 (x ∘ pi24) U n) : False := by
  obtain ⟨hO, hH, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hC' : CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hH.1.1
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) +
      s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simpa [pi24, add_comm] using hx3
  exact hF (freeAny_of_comp_pi24 (pe_endpoint_freeAny'' G hC' (PinchV2.ob1_comp_pi24 hO) hs (by linarith) hx3' hp hq hr
    ha hb hc hd he hf hn hV hrc hda hUe hQ hn2 hq1 hd1 hh4 hHR hR))

end Minimality.PinchV3
