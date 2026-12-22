/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Minimality.Type24CollarI1T
public import Minimality.Type24CollarI2


@[expose] public section

/-!
# Collar i = 2, cell `a3 > 1`: Claim A2 (OB1-LEVEL-WALLS sec. 22)

Frame Z: `x0 = 0`, `x4 = e1`, `x5 = e2`, `x6 = e3`, `x3 = (s, t, 0)`, `x2 = (a1, a2, a3)`, `x1 = (b1, b2, b3)`.
`k q = det (x1, x2, q)`, `Z1 = k x5`, `Z2 = -k x4`.  Rows (all `u^T G v`, polynomial): `rowG`, `rowFD`, `rowJ`,
`rowK46`.  `T2 = <x6 - C2, x3 - Y>_G`.

* `collar_A2_identity` : `a3 (a3-1)(t-1) Z2 D * T2 = NG rowG + a3^2 (a3-1)(t-1)^2 kn rowFD
   + a3 (a3-1)(t-1) f3 kn rowK46 + (t - a2) Z2 D rowJ + (a3-1) f1 f3 kn G00` for every symmetric `G`.
* `collar_A2` : sign facts + rows >= 0 + `G00 > 0` give `T2 > 0`.
* `collar_i2_cell` : with the class row `<x6 - x2, x3 - x2>_G <= 0`: `False`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.T24.CollarA2

open Minimality.T24.CollarI1 Minimality.T24.CollarI2

/-- Frame Z parameters. -/
structure Fz where
  s : ℝ
  t : ℝ
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  b1 : ℝ
  b2 : ℝ
  b3 : ℝ

/-- the vector `(x, y, z)`. -/
def vv (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

/-- `det (u, v, w) = (u x v) . w`. -/
def cdet (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) : ℝ :=
  (u1 * v2 - u2 * v1) * w0 + (u2 * v0 - u0 * v2) * w1 + (u0 * v1 - u1 * v0) * w2

/-- `x6 = e3`. -/
def vP6 : Fin 3 → ℝ := vv 0 0 1

namespace Fz
variable (p : Fz)

/-- `k y = det (x1, x2, y)`. -/
def k (y0 y1 y2 : ℝ) : ℝ := cdet p.b1 p.b2 p.b3 p.a1 p.a2 p.a3 y0 y1 y2
/-- plane-vector form `k (qx, qy, 0)`. -/
def kq (qx qy : ℝ) : ℝ := p.k qx qy 0
def Z1 : ℝ := p.a1 * p.b3 - p.a3 * p.b1
def Z2 : ℝ := p.a2 * p.b3 - p.a3 * p.b2
/-- `h y = det (x3 - x2, x5 - x2, y - x2)`. -/
def h (y0 y1 y2 : ℝ) : ℝ :=
  cdet (p.s - p.a1) (p.t - p.a2) (-p.a3) (-p.a1) (1 - p.a2) (-p.a3) (y0 - p.a1) (y1 - p.a2) (y2 - p.a3)
def f1 : ℝ := (1 - p.t) * (p.a1 + p.a3) + p.s * (p.a2 - 1)
def f3 : ℝ := p.kq (-(p.s * (p.a2 - 1))) (-(p.a2 * (p.t - 1)))
/-- `f4 = k (-(a + (a3 - 1) x3)) = -(a3 - 1) k(n)`. -/
def f4 : ℝ := p.kq (-(p.a1 + (p.a3 - 1) * p.s)) (-(p.a2 + (p.a3 - 1) * p.t))
/-- `k (n)`, `n = x3 - Y`. -/
noncomputable def kn : ℝ := -p.f4 / (p.a3 - 1)
def D : ℝ := p.kq (-(p.s * (p.a2 - 1) + p.a3 * (p.s - 1) * (p.t - 1))) (-((p.a2 + p.a3 * p.t) * (p.t - 1)))
def NG : ℝ :=
  p.kq (p.a3 * p.t * (p.t - 1) * (p.a1 + p.a3) - p.a2 ^ 2 * p.s - 2 * p.a2 * p.a3 * p.s * p.t
      + p.a2 * p.a3 * p.s + p.a2 * p.a3 * p.t - p.a2 * p.a3 + p.a2 * p.s * p.t + p.a2 * p.s
      + p.a3 * p.s * p.t - p.a3 * p.t ^ 2 + p.a3 * p.t - p.s * p.t)
    (-(p.a2 * (p.t - 1) * (p.a2 + (p.a3 - 1) * p.t)))

/-- plane part of `x2 - x0`. -/
def mvec : Fin 3 → ℝ := vv p.a1 p.a2 0
def P2 : Fin 3 → ℝ := vv p.a1 p.a2 p.a3
def P3 : Fin 3 → ℝ := vv p.s p.t 0

/-- `Y`, `C2` (from CollarI2). -/
noncomputable def Y : Fin 3 → ℝ := collarYpt 0 p.mvec p.a3
noncomputable def C2 : Fin 3 → ℝ := collarC2pt 0 p.mvec p.P3 p.a3

/-- `T2 = <x6 - C2, x3 - Y>_G`. -/
noncomputable def T2 (G : Fin 3 → Fin 3 → ℝ) : ℝ := ipG G (vP6 - p.C2) (p.P3 - p.Y)

/-- row G `= u^T G v`. -/
noncomputable def rowG (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ipG G (vv (-(p.h 0 0 1 - p.h 0 0 0)) 0 (p.h 1 0 0 - p.h 0 0 0))
    (vv (-(p.k 0 1 0)) (p.k 1 0 0) 0)
/-- row FD. -/
noncomputable def rowFD (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ipG G (vv (-(p.k 0 0 1)) 0 (p.k 1 0 0)) (vv (p.s - 1) p.t 0)
/-- row J (`= (a3 - 1) <x3 - Y, x5 - x3>_B`). -/
noncomputable def rowJ (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ipG G (vv (p.a1 - p.s + p.a3 * p.s) (p.a2 - p.t + p.a3 * p.t) 0) (vv (-p.s) (1 - p.t) 0)
/-- row K46. -/
noncomputable def rowK46 (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ipG G (vv p.s p.t (-1)) (vv 1 0 0)

end Fz

open Fz in
/-- (1) The identity, multiplied through by `a3 (a3-1)(t-1) Z2 D`, for every symmetric `G`. -/
theorem collar_A2_identity (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (h0 : p.a3 ≠ 0) (h1 : p.a3 - 1 ≠ 0) :
    p.a3 * (p.a3 - 1) * (p.t - 1) * p.Z2 * p.D * p.T2 G =
      p.NG * p.rowG G + p.a3 ^ 2 * (p.a3 - 1) * (p.t - 1) ^ 2 * p.kn * p.rowFD G
      + p.a3 * (p.a3 - 1) * (p.t - 1) * p.f3 * p.kn * p.rowK46 G
      + (p.t - p.a2) * p.Z2 * p.D * p.rowJ G + (p.a3 - 1) * p.f1 * p.f3 * p.kn * G 0 0 := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [T2, rowG, rowFD, rowJ, rowK46, ipG, Fin.sum_univ_three, Y, C2, collarYpt, collarC2pt,
    mvec, P3, vP6, vv, kn, f4, f3, f1, D, NG, kq, k, h, cdet, Z2, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  rw [h10, h20, h21]
  field_simp
  ring

open Fz in
/-- `f3 > 0` is visible from the facet facts. -/
theorem fz_f3_pos (p : Fz) (hZ2 : 0 < p.Z2) (hZ1 : p.Z1 < 0) (ha2 : 1 < p.a2) (ht : 1 < p.t) (hs : 0 < p.s) :
    0 < p.f3 := by
  have : p.f3 = p.s * (p.a2 - 1) * p.Z2 + p.a2 * (p.t - 1) * (-p.Z1) := by
    simp only [f3, kq, k, cdet, Z1, Z2]; ring
  rw [this]
  have h1 : 0 < p.s * (p.a2 - 1) * p.Z2 := by have := sub_pos.2 ha2; positivity
  have h2 : 0 < p.a2 * (p.t - 1) * (-p.Z1) := by
    have := sub_pos.2 ht; have : 0 < p.a2 := by linarith
    have : 0 < -p.Z1 := by linarith
    positivity
  linarith

open Fz in
/-- (2) **Claim A2.**  `t > 1` is not assumed: it follows from `t > a2 > 1`.  `0 < G 0 0` is `|x4 - x0|_G^2 > 0`
(strict because `c = f1 f3 kn / (a3 (t-1) Z2 D) > 0` is strict; PSD only would give `T2 >= 0`).  `hf4 : f4 < 0` is
`k(n) > 0` (`kn = -f4 / (a3 - 1)`). -/
theorem collar_A2 (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a) (hpd : 0 < G 0 0)
    (hG : 0 ≤ p.rowG G) (hFD : 0 ≤ p.rowFD G) (hJ : 0 ≤ p.rowJ G) (hK : 0 ≤ p.rowK46 G)
    (ha3 : 1 < p.a3) (hZ2 : 0 < p.Z2) (hZ1 : p.Z1 < 0) (ha2 : 1 < p.a2) (hs0 : 0 < p.s)
    (hg3 : 0 < p.f1) (hta : p.a2 < p.t) (hf4 : p.f4 < 0) (hD : 0 < p.D) (hNG : 0 < p.NG) :
    0 < p.T2 G := by
  have ht : 1 < p.t := by linarith
  have h3 : 0 < p.a3 := by linarith
  have h31 : 0 < p.a3 - 1 := by linarith
  have ht1 : 0 < p.t - 1 := by linarith
  have hf3 := fz_f3_pos p hZ2 hZ1 ha2 ht hs0
  have hkn : 0 < p.kn := div_pos (by linarith) h31
  have hid := collar_A2_identity p G hs h3.ne' h31.ne'
  have hden : 0 < p.a3 * (p.a3 - 1) * (p.t - 1) * p.Z2 * p.D := by positivity
  have hr : 0 < p.NG * p.rowG G + p.a3 ^ 2 * (p.a3 - 1) * (p.t - 1) ^ 2 * p.kn * p.rowFD G
      + p.a3 * (p.a3 - 1) * (p.t - 1) * p.f3 * p.kn * p.rowK46 G
      + (p.t - p.a2) * p.Z2 * p.D * p.rowJ G + (p.a3 - 1) * p.f1 * p.f3 * p.kn * G 0 0 := by
    have e1 : 0 ≤ p.NG * p.rowG G := by positivity
    have e2 : 0 ≤ p.a3 ^ 2 * (p.a3 - 1) * (p.t - 1) ^ 2 * p.kn * p.rowFD G := by positivity
    have e3 : 0 ≤ p.a3 * (p.a3 - 1) * (p.t - 1) * p.f3 * p.kn * p.rowK46 G := by positivity
    have e4 : 0 ≤ (p.t - p.a2) * p.Z2 * p.D * p.rowJ G := by
      have := sub_pos.2 hta; positivity
    have e5 : 0 < (p.a3 - 1) * p.f1 * p.f3 * p.kn * G 0 0 := by positivity
    linarith
  rw [← hid] at hr
  exact (pos_iff_pos_of_mul_pos hr).1 hden

open Fz in
/-- (3) **Collar i = 2, cell `a3 > 1`**: the class row `<x6 - x2, x3 - x2>_G <= 0` with the rows and the sign
facts is contradictory.  `G` positive definite. -/
theorem collar_i2_cell (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (hPD : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < ipG G w w)
    (hG : 0 ≤ p.rowG G) (hFD : 0 ≤ p.rowFD G) (hJ : 0 ≤ p.rowJ G) (hK : 0 ≤ p.rowK46 G)
    (ha3 : 1 < p.a3) (hZ2 : 0 < p.Z2) (hZ1 : p.Z1 < 0) (ha2 : 1 < p.a2) (hs0 : 0 < p.s)
    (hg3 : 0 < p.f1) (hta : p.a2 < p.t) (hf4 : p.f4 < 0) (hD : 0 < p.D) (hNG : 0 < p.NG)
    (hL : ipG G (vP6 - p.P2) (p.P3 - p.P2) ≤ 0) : False := by
  have hpd : 0 < G 0 0 := by
    have := hPD (vv 1 0 0) (by
      intro h; have := congrFun h 0; simp [vv] at this)
    simpa [ipG, Fin.sum_univ_three, vv] using this
  have hA2 := collar_A2 p G hs hpd hG hFD hJ hK ha3 hZ2 hZ1 ha2 hs0 hg3 hta hf4 hD hNG
  have hq : 0 ≤ ipG G (vP6 - p.C2) (vP6 - p.C2) := by
    by_cases hw : vP6 - p.C2 = 0
    · rw [hw]; simp [ipG]
    · exact (hPD _ hw).le
  refine collar_i2_a3gt1_pts G hs 0 p.mvec p.P3 vP6 p.P2 p.P3 vP6 p.a3 ha3 ?_ ?_ ?_ ?_ hL hA2
  · funext i; fin_cases i <;> simp [P2, mvec, vP6, vv]
  · funext i; simp
  · funext i; simp
  · simpa [C2] using hq
open Fz in
/-- Satisfiability: the sign facts hold at the exact collar shape `s0_9` of `fne.wex` (cell `a3 > 1`). -/
theorem collar_A2_signs_sat :
    let p : Fz := ⟨681 / 500, 1661 / 500, -64142 / 93573, 195998 / 93573, 39121 / 31191,
      -183805 / 343101, 14345 / 31191, 228991 / 228734⟩
    1 < p.a3 ∧ 0 < p.Z2 ∧ p.Z1 < 0 ∧ 1 < p.a2 ∧ 0 < p.s ∧ 0 < p.f1 ∧ p.a2 < p.t ∧ p.f4 < 0 ∧ 0 < p.D ∧
      0 < p.NG := by
  intro p
  simp only [p, Fz.Z1, Fz.Z2, Fz.f1, Fz.f4, Fz.D, Fz.NG, Fz.kq, Fz.k, cdet]
  norm_num

end Minimality.T24.CollarA2
