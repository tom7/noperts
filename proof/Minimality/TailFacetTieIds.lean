module

public import Minimality.TailFacetTieE04
public import Minimality.Type24TailCerts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace
open Finset

namespace Minimality.TailFacetTieIds

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24 Minimality.Frame

variable {x : Fin 7 → ℝ³}

/-- frame coordinate relations of `x3 = x0 + s (x4 - x0) + t (x5 - x0)`. -/
theorem frameCoords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 1 = s * frameY x 1 0 2 6 4 1 + t * frameY x 1 0 2 6 5 1 ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have e3 := H.hx3
  have h0 := H.hY0
  have c0 := congrFun e3 0
  have c1 := congrFun e3 1
  have c2 := congrFun e3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0] at c0 c1 c2
  simp at c0 c1 c2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `r = 1` from `⟪N0, x3 - x6⟫ = 0`. -/
theorem r_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0) :
    frameY x 1 0 2 6 3 2 = 1 := by
  have a03 := Minimality.FacetCell236.affine_f F hs ht hq 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at a03
  have e36 := F.inner_sub 0 3 6
  rw [h0] at e36
  have f6 := F.neg 0 6 (by decide)
  have : (frameY x 1 0 2 6 3 2 - 1) * F.f 0 (x 6) = 0 := by linear_combination -a03 - e36
  have := (mul_eq_zero.1 this).resolve_right f6.ne
  linarith

/-! ### I2 -/

/-- I2: `s ⟪N6, x4 - x0⟫ = (t - 1) f6(x0)`  (facet 6 = `{2,3,5}`). -/
theorem id_I2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * ⟪F.N 6, x 4 - x 0⟫ = (t - 1) * F.f 6 (x 0) := by
  have h := F.inner_sub 6 3 0
  rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
  have a4 := F.inner_sub 6 4 0
  have a5 := F.inner_sub 6 5 0
  rw [a4, a5] at h
  rw [F.zero 6 3 (by decide)] at h
  rw [F.zero 6 5 (by decide)] at h
  rw [a4]
  linear_combination h

theorem id_I2_eq_zero_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 6, x 4 - x 0⟫ = 0 ↔ t = 1 := by
  have h0 := F.neg 6 0 (by decide)
  have := id_I2 F hq
  constructor
  · intro h; rw [h, mul_zero] at this
    have := (mul_eq_zero.1 this.symm).resolve_right h0.ne
    linarith
  · intro h; rw [h, sub_self, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hs.ne'

theorem id_I2_pos_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪F.N 6, x 4 - x 0⟫ ↔ t < 1 := by
  have h0 := F.neg 6 0 (by decide)
  have := id_I2 F hq
  constructor
  · intro h; by_contra hc; push Not at hc
    nlinarith [mul_pos hs h, mul_nonneg (sub_nonneg.2 hc) (neg_nonneg.2 h0.le)]
  · intro h; by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 h) (neg_pos.2 h0)]

/-! ### I3 -/

/-- I3: `⟪N5, x4 - x0⟫ = (1 - a) (-f5 x0)`  (facet 5 = `{1,2,6}`). -/
theorem id_I3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 5, x 4 - x 0⟫ = (1 - frameY x 1 0 2 6 4 0) * (-F.f 5 (x 0)) := by
  have a := Minimality.FacetCell236.affine_f F hs ht hq 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at a
  rw [F.inner_sub 5 4 0]
  linear_combination a

theorem id_I3_sign (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    (0 < ⟪F.N 5, x 4 - x 0⟫ ↔ frameY x 1 0 2 6 4 0 < 1) ∧
    (⟪F.N 5, x 4 - x 0⟫ = 0 ↔ frameY x 1 0 2 6 4 0 = 1) := by
  have h0 := F.neg 5 0 (by decide)
  have k : 0 < -F.f 5 (x 0) := neg_pos.2 h0
  have := id_I3 F hs ht hq
  rw [this]
  constructor
  · rw [mul_pos_iff_of_pos_right k]; exact sub_pos
  · constructor
    · intro h; have := (mul_eq_zero.1 h).resolve_right k.ne'; linarith
    · intro h; rw [h]; ring

/-- I3b: `s ⟪N7, x4 - x0⟫ = (t - 1) f7(x0) - t f7(x5)`  (facet 7 = `{2,3,6}`). -/
theorem id_I3b (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * ⟪F.N 7, x 4 - x 0⟫ = (t - 1) * F.f 7 (x 0) - t * F.f 7 (x 5) := by
  have h := F.inner_sub 7 3 0
  rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
  have a4 := F.inner_sub 7 4 0
  have a5 := F.inner_sub 7 5 0
  rw [a4, a5] at h
  rw [F.zero 7 3 (by decide)] at h
  rw [a4]
  linear_combination h

/-! ### I4 -/

/-- I4 (frame coordinates, `r = 1`):
`D t (f8 x5 - f8 x2) = (-f8 x1) ((s+t-1)(1-c) q + t (1-c) p + (1-s) D)` with `D = a q - b p`. -/
theorem id_I4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0) :
    (frameY x 1 0 2 6 4 0 * frameY x 1 0 2 6 3 1 - frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 3 0) *
      (t * (F.f 8 (x 5) - F.f 8 (x 2))) =
    (-F.f 8 (x 1)) * ((s + t - 1) * (1 - frameY x 1 0 2 6 4 2) * frameY x 1 0 2 6 3 1
      + t * (1 - frameY x 1 0 2 6 4 2) * frameY x 1 0 2 6 3 0
      + (1 - s) * (frameY x 1 0 2 6 4 0 * frameY x 1 0 2 6 3 1 - frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 3 0)) := by
  have hr := r_one F hs ht hq h0
  obtain ⟨e30, e31, e32⟩ := frameCoords F hs ht hq
  have aff := Minimality.FacetCell236.affine_f F hs ht hq 8
  have a3 := aff 3
  have a4 := aff 4
  have a5 := aff 5
  have a2 := aff 2
  have a6 := aff 6
  rw [F.zero 8 3 (by decide)] at a3
  rw [F.zero 8 4 (by decide)] at a4
  rw [F.zero 8 6 (by decide)] at a6
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have y6 : frameY x 1 0 2 6 6 0 = 0 ∧ frameY x 1 0 2 6 6 1 = 0 ∧ frameY x 1 0 2 6 6 2 = 1 := by
    have := H.hY6; simp [this]
  have y2 : frameY x 1 0 2 6 2 0 = 0 ∧ frameY x 1 0 2 6 2 1 = 1 ∧ frameY x 1 0 2 6 2 2 = 0 := by
    have := H.hY2; simp [this]
  rw [y6.1, y6.2.1, y6.2.2] at a6
  rw [y2.1, y2.2.1, y2.2.2] at a2
  rw [hr] at a3
  set p := frameY x 1 0 2 6 3 0
  set q := frameY x 1 0 2 6 3 1
  set a := frameY x 1 0 2 6 4 0
  set b := frameY x 1 0 2 6 4 1
  set c := frameY x 1 0 2 6 4 2
  set d := frameY x 1 0 2 6 5 0
  set e := frameY x 1 0 2 6 5 1
  set f := frameY x 1 0 2 6 5 2
  set m := F.f 8 (x 1)
  set u := F.f 8 (x 0) - m
  set v := F.f 8 (x 2) - m
  set w := F.f 8 (x 6) - m
  -- w = -m
  have hw : w = -m := by simp only [w]; rw [F.zero 8 6 (by decide)]; ring
  have A3 : m + p * u + q * v + w = 0 := by linear_combination -a3
  have A4 : m + a * u + b * v + c * w = 0 := by linear_combination -a4
  have hu : (a * q - b * p) * u = q * (1 - c) * (-m) := by
    rw [hw] at A3 A4
    linear_combination q * A4 - b * A3
  have hv : (a * q - b * p) * v = -p * (1 - c) * (-m) := by
    rw [hw] at A3 A4
    linear_combination a * A3 - p * A4
  have hs5 : F.f 8 (x 5) - F.f 8 (x 2) = d * u + e * v + f * w - v := by
    linear_combination a5 - a2
  rw [hs5, hw]
  have t1 : t * f = 1 - s * c := by linear_combination hr - e32
  have t2 : t * d = p - 1 - s * (a - 1) + t := by linear_combination -e30
  have t3 : t * e = q - s * b := by linear_combination -e31
  linear_combination t * d * hu + (t * e - t) * hv + ((-m) * (1 - c) * q) * t2
    + ((-m) * (1 - c) * (-p)) * t3 + ((-m) * (a * q - b * p)) * t1

/-! ### I1 -/

/-- vector form of the frame coordinates of `x4`. -/
theorem hx4_frame (F : S0xFac 9 s0x_S24 x) :
    x 4 - x 1 = frameY x 1 0 2 6 4 0 • (x 0 - x 1) + frameY x 1 0 2 6 4 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 4 2 • (x 6 - x 1) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  ext i
  have hi := congrArg (fun z => z i) h4
  simp [Minimality.Frame.frameE, Minimality.RimCell.emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi ⊢
  linarith

/-- **I1.**  On the cone stratum `x4 - x0 = al (-N0) + be N8` with `r = 1`:
`(a q - b p) ((a-1) g00 + b g01 + c g02) = be (1-c) q (-f8 x1)`, `g_ij = ⟪x_i - x1, x_j - x1⟫` over `0, 2, 6`. -/
theorem id_I1 (F : S0xFac 9 s0x_S24 x) {s t al be : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (hrep : x 4 - x 0 = al • (-F.N 0) + be • F.N 8) :
    (frameY x 1 0 2 6 4 0 * frameY x 1 0 2 6 3 1 - frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 3 0) *
      ((frameY x 1 0 2 6 4 0 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + frameY x 1 0 2 6 4 1 * ⟪x 0 - x 1, x 2 - x 1⟫
        + frameY x 1 0 2 6 4 2 * ⟪x 0 - x 1, x 6 - x 1⟫) =
    be * (1 - frameY x 1 0 2 6 4 2) * frameY x 1 0 2 6 3 1 * (-F.f 8 (x 1)) := by
  have hr := r_one F hs ht hq h0
  obtain ⟨e30, e31, e32⟩ := frameCoords F hs ht hq
  have key := Minimality.TailFacetTieE04.e04_dz F hrep 0 1
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self, mul_zero, zero_add] at key
  have hx4 := hx4_frame F
  have hl : ⟪x 0, x 4 - x 0⟫ - ⟪x 1, x 4 - x 0⟫ = ⟪x 0 - x 1, x 4 - x 0⟫ := by rw [inner_sub_left]
  have hm : ⟪x 0 - x 1, x 4 - x 0⟫ =
      (frameY x 1 0 2 6 4 0 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + frameY x 1 0 2 6 4 1 * ⟪x 0 - x 1, x 2 - x 1⟫
        + frameY x 1 0 2 6 4 2 * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    have : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    rw [this, inner_sub_right, hx4, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    ring
  -- facet 8 relation
  have aff := Minimality.FacetCell236.affine_f F hs ht hq 8
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have y6 : frameY x 1 0 2 6 6 0 = 0 ∧ frameY x 1 0 2 6 6 1 = 0 ∧ frameY x 1 0 2 6 6 2 = 1 := by
    have := H.hY6; simp [this]
  have a3 := aff 3
  have a4 := aff 4
  rw [F.zero 8 3 (by decide)] at a3
  rw [F.zero 8 4 (by decide)] at a4
  rw [F.zero 8 6 (by decide)] at a3 a4
  rw [hr] at a3
  have hu : (frameY x 1 0 2 6 4 0 * frameY x 1 0 2 6 3 1 - frameY x 1 0 2 6 4 1 * frameY x 1 0 2 6 3 0) *
      (F.f 8 (x 0) - F.f 8 (x 1)) = frameY x 1 0 2 6 3 1 * (1 - frameY x 1 0 2 6 4 2) * (-F.f 8 (x 1)) := by
    linear_combination (-(frameY x 1 0 2 6 3 1)) * a4 + frameY x 1 0 2 6 4 1 * a3
  rw [← hm, ← hl, key]
  linear_combination be * hu

/-- Corollary: with `a q - b p > 0`, `g01, g02 ≤ 0`, `be ≥ 0`, `f8 x1 < 0`, `g00 > 0`, `q > 0`, `c ≤ 1`: `1 ≤ a`. -/
theorem id_I1_a_ge_one {a b c p q be g00 g01 g02 f81 : ℝ}
    (hD : 0 < a * q - b * p) (hq : 0 < q) (hbe : 0 ≤ be) (hf : f81 < 0) (hc : c ≤ 1)
    (hg00 : 0 < g00) (hg01 : g01 ≤ 0) (hg02 : g02 ≤ 0) (hb : 0 < b) (hc0 : 0 < c)
    (h : (a * q - b * p) * ((a - 1) * g00 + b * g01 + c * g02) = be * (1 - c) * q * (-f81)) :
    1 ≤ a := by
  by_contra ha; push Not at ha
  have h1 : (a - 1) * g00 + b * g01 + c * g02 < 0 := by
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 ha) hg00, mul_nonpos_of_nonneg_of_nonpos hb.le hg01,
      mul_nonpos_of_nonneg_of_nonpos hc0.le hg02]
  have h2 : (a * q - b * p) * ((a - 1) * g00 + b * g01 + c * g02) < 0 := mul_neg_of_pos_of_neg hD h1
  have h3 : 0 ≤ be * (1 - c) * q * (-f81) :=
    mul_nonneg (mul_nonneg (mul_nonneg hbe (sub_nonneg.2 hc)) hq.le) (neg_nonneg.2 hf.le)
  linarith

/-- Corollary: at `a = 1` (and `c ≤ 1`): `g01 = g02 = 0`. -/
theorem id_I1_a_eq_one {b c p q be g00 g01 g02 f81 : ℝ}
    (hD : 0 < 1 * q - b * p) (hq : 0 < q) (hbe : 0 ≤ be) (hf : f81 < 0) (hc : c ≤ 1)
    (hg01 : g01 ≤ 0) (hg02 : g02 ≤ 0) (hb : 0 < b) (hc0 : 0 < c)
    (h : (1 * q - b * p) * (((1 : ℝ) - 1) * g00 + b * g01 + c * g02) = be * (1 - c) * q * (-f81)) :
    g01 = 0 ∧ g02 = 0 := by
  have h3 : 0 ≤ be * (1 - c) * q * (-f81) :=
    mul_nonneg (mul_nonneg (mul_nonneg hbe (sub_nonneg.2 hc)) hq.le) (neg_nonneg.2 hf.le)
  have h1 : b * g01 + c * g02 ≥ 0 := by
    by_contra hn; push Not at hn
    have : (1 * q - b * p) * (((1 : ℝ) - 1) * g00 + b * g01 + c * g02) < 0 :=
      mul_neg_of_pos_of_neg hD (by linarith)
    linarith
  have e1 := mul_nonpos_of_nonneg_of_nonpos hb.le hg01
  have e2 := mul_nonpos_of_nonneg_of_nonpos hc0.le hg02
  constructor
  · nlinarith
  · nlinarith

end Minimality.TailFacetTieIds
