module

public import Minimality.TailK1aClose

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace Minimality.TailK1aZ16
open scoped Matrix
open Minimality Minimality.TailK1aClose Minimality.TailK1Facts

noncomputable def P3v (a b c d e f s t : ℝ) : Fin 3 → ℝ :=
  ![1 + s * (a - 1) + t * (d - 1), s * b + t * e, s * c + t * f]

macro "z16s" : tactic => `(tactic| (unfold Z16Id; simp only [P3v, Pqf, a1f, LEf, dt, wf, lamf, d4f, Wf, vAf, kWf, Sf, A1f,
  D0f, a6f, R3Af, R3Qf, E1f, rho4f, e0, e2, e6, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
  Matrix.mulVec, dotProduct, Fin.sum_univ_three,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, Matrix.of_apply]; ring))


end Minimality.TailK1aZ16
