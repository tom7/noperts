module

public import Minimality.TailK2Facts

@[expose] public section

namespace Minimality.TailK1Facts

open Matrix Minimality.T24.ResidueRows Minimality.TailK2Facts

/-! Tail K1 depth facts at view `u = x4 - x0` (REPORT425 sec 5, REPORT426 I1/I2, REPORT417 rows).
Frame `x1 = 0, x0 = e0, x2 = e2, x6 = e6`; variable points `P3, P4, P5 : Fin 3 → ℝ` (= `Y 3, Y 4, Y 5`);
`z_a = (G *ᵥ (P4 - e0)) ⬝ᵥ x_a`. -/

/-- `W = q + r - 1`. -/
def Wf (P3 : Fin 3 → ℝ) : ℝ := P3 1 + P3 2 - 1
/-- `d4 = a W - p (b + c - 1)`. -/
def d4f (P3 P4 : Fin 3 → ℝ) : ℝ := P4 0 * Wf P3 - P3 0 * (P4 1 + P4 2 - 1)
/-- `lam = p + W - d4`. -/
def lamf (P3 P4 : Fin 3 → ℝ) : ℝ := P3 0 + Wf P3 - d4f P3 P4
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

macro "ex" : tactic => `(tactic| ((try simp [GK1, YK1, lamf, d4f, Wf, A1f, kWf, Sf, Lamf, dt, vAf, wf, e0, e2, e6,
  Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> norm_num))

end Minimality.TailK1Facts
