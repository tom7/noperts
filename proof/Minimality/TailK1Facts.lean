module

public import Minimality.TailK2Facts

@[expose] public section

namespace Minimality.TailK1Facts

open Matrix Minimality.T24.ResidueRows Minimality.TailK2Facts

/-! Tail K1 depth facts at view `u = x4 - x0` (REPORT425 sec 5, REPORT426 I1/I2, REPORT417 rows).
Frame `x1 = 0, x0 = e0, x2 = e2, x6 = e6`; variable points `P3, P4, P5 : Fin 3 → ℝ` (= `Y 3, Y 4, Y 5`);
`z_a = (G *ᵥ (P4 - e0)) ⬝ᵥ x_a`. -/

def dt (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

abbrev e0 : Fin 3 → ℝ := ![1, 0, 0]
abbrev e2 : Fin 3 → ℝ := ![0, 1, 0]
abbrev e6 : Fin 3 → ℝ := ![0, 0, 1]

/-- `W = q + r - 1`. -/
def Wf (P3 : Fin 3 → ℝ) : ℝ := P3 1 + P3 2 - 1
/-- `vA = (p, W, 0)`. -/
def vAf (P3 : Fin 3 → ℝ) : Fin 3 → ℝ := ![P3 0, Wf P3, 0]
/-- `d4 = a W - p (b + c - 1)`. -/
def d4f (P3 P4 : Fin 3 → ℝ) : ℝ := P4 0 * Wf P3 - P3 0 * (P4 1 + P4 2 - 1)
/-- `lam = p + W - d4`. -/
def lamf (P3 P4 : Fin 3 → ℝ) : ℝ := P3 0 + Wf P3 - d4f P3 P4
/-- `kW - b p = (a + c - 1) W - b p`. -/
def kWf (P3 P4 : Fin 3 → ℝ) : ℝ := (P4 0 + P4 2 - 1) * Wf P3 - P4 1 * P3 0
/-- `w = -t d4 (x5 - x0) + lam (s - 1) (x4 - x6)`. -/
def wf (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : Fin 3 → ℝ :=
  (-(t * d4f P3 P4)) • (P5 - e0) + (lamf P3 P4 * (s - 1)) • (P4 - e6)
/-- `S = det(vA, x4 - x6, x5 - x0)`. -/
def Sf (P3 P4 P5 : Fin 3 → ℝ) : ℝ := dt (vAf P3) (P4 - e6) (P5 - e0)
/-- `A1 = det(vA, x5 - x0, x4 - x0) = P a1 - W a2`. -/
def A1f (P3 P4 P5 : Fin 3 → ℝ) : ℝ := dt (vAf P3) (P5 - e0) (P4 - e0)
/-- `D0 = det(vA, w, u)`. -/
def D0f (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : ℝ := dt (vAf P3) (wf P3 P4 P5 s t) (P4 - e0)
/-- `a6 = det(u, m, x6 - x0)` (Facts `a6`). -/
def a6f (P4 P5 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (P5 - e0) (e6 - e0)
/-- `a2 = det(u, m, x2 - x0)` (Facts `a2`). -/
def a2f (P4 P5 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (P5 - e0) (e2 - e0)
/-- `b2 = det(u, x6 - x0, x2 - x0)` (Facts `b2`, negative). -/
def b2f (P4 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (e6 - e0) (e2 - e0)
/-- `g = det(u, x6 - x0, x3 - x2)` (negative on the tail). -/
def gf (P3 P4 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (e6 - e0) (P3 - e2)
/-- `d0 = det(x3 - x2, x6 - x2, x0 - x2)` (Facts `d0`). -/
def d0f (P3 : Fin 3 → ℝ) : ℝ := dt (P3 - e2) (e6 - e2) (e0 - e2)
/-- `Lam = p (r b - c (1 - r)) - r (a - 1) W` (REPORT426 I2). -/
def Lamf (P3 P4 : Fin 3 → ℝ) : ℝ :=
  P3 0 * (P3 2 * P4 1 - P4 2 * (1 - P3 2)) - P3 2 * (P4 0 - 1) * Wf P3

macro "fe" : tactic => `(tactic| simp only [dt, wf, lamf, d4f, Wf, vAf, kWf, Sf, A1f, D0f, a6f, a2f, b2f, gf, d0f,
  rho4f, Lamf, e0, e2, e6, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val])

/-! Numerators (EXACT ring identities, each from `Hx3`). -/

/-! The five facts (frame level, vectors `P3 P4 P5`, `G` symmetric). -/

/-! I1, I2 (REPORT426): `z0 < z1` and `z1 < z3` with `x1 = 0`, so `z1 = 0`. -/

/-! ## x level: `Y : Fin 7 → Fin 3 → ℝ` with `Facts Y s t`.  Rows in landed form. -/

/-! ## Satisfiability: K1 shape `s208tailP3023_001203` (a < 1, t > 1) and an exact PD `G`. -/

noncomputable def YK1 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![21986397317/25000000000, 5449922157/5000000000, 27806460581/125000000000],
    ![966911/1000000, 18257/1000000, 445307/500000],
    ![906641/1000000, 896257/1000000, 18487/1000000], ![0, 0, 1]]

noncomputable def GK1 : Matrix (Fin 3) (Fin 3) ℝ := !![6/5, -3/20, 0; -3/20, 8, 0; 0, 0, 9/5]

macro "ex" : tactic => `(tactic| ((try simp [GK1, YK1, lamf, d4f, Wf, A1f, kWf, Sf, Lamf, dt, vAf, wf, e0, e2, e6,
  Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> norm_num))

end Minimality.TailK1Facts
