import Minimality.Cell1E9EP3
import Minimality.Type24W63Radon
import Minimality.M4bType24

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.M4

namespace Minimality.DomSigns

variable {x : Fin 7 → ℝ³}

/-- real algebra of `D8 < 0` -/
theorem d8_alg {p q r a b c o3 o4 : ℝ} (hp : 0 < p) (hb : 0 < b) (h3 : 0 < 1 + o3) (h4 : 0 < 1 + o4)
    (e3 : q + r - o3 * p = 1) (e4 : a + c - o4 * b = 1)
    (l046 : p + r - o4 * q < 1) (l236 : b + c - o3 * a < 1) : p * b - q * a < 0 := by
  have i1 : (1 + o3) * p < (1 + o4) * q := by nlinarith
  have i2 : (1 + o4) * b < (1 + o3) * a := by nlinarith
  have hq : 0 < q := by
    have : 0 < (1 + o4) * q := lt_trans (mul_pos h3 hp) i1
    exact (mul_pos_iff_of_pos_left h4).mp this
  have ha : 0 < a := by
    have : 0 < (1 + o3) * a := lt_trans (mul_pos h4 hb) i2
    exact (mul_pos_iff_of_pos_left h3).mp this
  have key : ((1 + o3) * p) * ((1 + o4) * b) < ((1 + o4) * q) * ((1 + o3) * a) :=
    mul_lt_mul'' i1 i2 (mul_pos h3 hp).le (mul_pos h4 hb).le
  have : 0 < (1 + o3) * (1 + o4) * (q * a - p * b) := by nlinarith
  have := (mul_pos_iff_of_pos_left (mul_pos h3 h4)).mp this
  linarith

/-- real algebra of `D6 < 0` -/
theorem d6_alg {p q r d e f o3 o5 : ℝ} (hp : 0 < p) (hf : 0 < f) (h3 : 0 < 1 + o3) (h5 : 0 < 1 + o5)
    (e3 : q + r - o3 * p = 1) (e5 : d + e - o5 * f = 1)
    (l025 : p + q - o5 * r < 1) (l236 : e + f - o3 * d < 1) : p * f - r * d < 0 := by
  have i1 : (1 + o3) * p < (1 + o5) * r := by nlinarith
  have i2 : (1 + o5) * f < (1 + o3) * d := by nlinarith
  have hr : 0 < r := by
    have : 0 < (1 + o5) * r := lt_trans (mul_pos h3 hp) i1
    exact (mul_pos_iff_of_pos_left h5).mp this
  have hd : 0 < d := by
    have : 0 < (1 + o3) * d := lt_trans (mul_pos h5 hf) i2
    exact (mul_pos_iff_of_pos_left h3).mp this
  have key : ((1 + o3) * p) * ((1 + o5) * f) < ((1 + o5) * r) * ((1 + o3) * d) :=
    mul_lt_mul'' i1 i2 (mul_pos h3 hp).le (mul_pos h5 hf).le
  have : 0 < (1 + o3) * (1 + o5) * (r * d - p * f) := by nlinarith
  have := (mul_pos_iff_of_pos_left (mul_pos h3 h5)).mp this
  linarith

/-- **D8 < 0** (facet `346` shape sign): `p b - q a < 0`, `(p,q) = X0,X2 (x 3)`, `(a,b) = X0,X2 (x 4)`.
Needs only the facet witness `F` (no hole hypothesis). -/
theorem D8_neg (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * oblX2 x 4 - oblX2 x 3 * oblX0 x 4 < 0 := by
  have T := type24OfFac F
  exact d8_alg (T.X0_pos (v := 3) (by decide)) (T.X2_pos (v := 4) (by decide))
    (by linarith [T24.A20.one_add_omega3_pos F]) (by linarith [T24.A20.one_add_omega4_pos F])
    T.eq3 T.eq4 (T.lt046 (v := 3) (by decide)) (T.lt236 (v := 4) (by decide))

/-- **D6 < 0** (facet `235` shape sign): `p f - r d < 0`, `(p,r) = X0,X6 (x 3)`, `(d,f) = X0,X6 (x 5)`. -/
theorem D6_neg (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5 < 0 := by
  have T := type24OfFac F
  exact d6_alg (T.X0_pos (v := 3) (by decide)) (T.X6_pos (v := 5) (by decide))
    (by linarith [T24.A20.one_add_omega3_pos F]) (by linarith [T24.A20.one_add_omega5_pos F])
    T.eq3 T.eq5 (T.lt025 (v := 3) (by decide)) (T.lt236 (v := 5) (by decide))

/-- `c e - b f > 0` (facet `0345` at `x 1`), i.e. `D45 > 0`. -/
theorem ce_bf_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  have := T24.A7.d45_pos F
  unfold T24.A7.D45 at this; linarith

/-- `D3 < 0` (the `0345` denominator of Cell1E10T), `D3 = b f - c e`. -/
theorem D3_neg (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5 < 0 := by
  have := ce_bf_pos F; linarith

/-- **C_0345 > 0** (facet `0345` at `x 2`): `(c e - b f) + c (d - 1) - f (a - 1) > 0`. -/
theorem C0345_pos (F : S0xFac 9 s0x_S24 x) :
    0 < (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) + oblX6 x 4 * (oblX0 x 5 - 1)
      - oblX6 x 5 * (oblX0 x 4 - 1) := by
  have hD := ce_bf_pos F
  have f1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), f0] at e4
  rw [F.zero 3 5 (by decide), f0] at e5
  have key : ((oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) + oblX6 x 4 * (oblX0 x 5 - 1)
      - oblX6 x 5 * (oblX0 x 4 - 1)) * (-F.f 3 (x 1)) =
      (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * (-F.f 3 (x 2)) := by
    linear_combination (oblX6 x 5) * e4 - (oblX6 x 4) * e5
  have : 0 < (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) * (-F.f 3 (x 2)) :=
    mul_pos hD (by linarith)
  rw [← key] at this
  exact (mul_pos_iff_of_pos_right (by linarith)).mp this

/-- **C_235 > 0** (facet `235` at `x 0`): `r (d + e - 1) - f (p + q - 1) > 0`. -/
theorem C235_shape_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1) := by
  have hD := D6_neg F
  have g1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have g0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have e3 := fac_eval F 6 3
  have e5 := fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have key : (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1))
      * (-F.f 6 (x 1)) = (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5) * F.f 6 (x 0) := by
    linear_combination (oblX6 x 5) * e3 - (oblX6 x 3) * e5
  have : 0 < (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5) * F.f 6 (x 0) :=
    mul_pos_of_neg_of_neg hD g0
  rw [← key] at this
  exact (mul_pos_iff_of_pos_right (by linarith)).mp this

/-! ### Plumbing: Cell1E9EP3.e9pep_fail5 without `hD8` -/
open Minimality.Cell1Wire Minimality.Cell1E9EP Minimality.Cell1E9EP3 in
theorem e9pep_fail5_noD8 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hM3 : h02 x < h12 x) (hr3 : oblX6 x 3 < 1) (hc : oblX6 x 4 ≤ 1)
    (r1 : 0 < crow x 6 4 0) (r2 : crow x 0 2 5 < 0)
    (k3 : 0 < ⟪F.N 3, Wb x⟫) (k6 : 0 < ⟪F.N 6, Wb x⟫) :
    ⟪x 4, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 5, Wb x⟫ ≤ ⟪x 0, Wb x⟫ ∨ ⟪x 0, Wb x⟫ ≤ ⟪x 6, Wb x⟫ ∨
      |crB x 6 4 2| ≤ |crB x 6 4 5| :=
  e9pep_fail5 F h hD h9pa hM3 hr3 hc (D8_neg F) r1 r2 k3 k6

end Minimality.DomSigns
