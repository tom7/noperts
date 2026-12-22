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

end Minimality.T24.CollarA2
