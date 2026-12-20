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

-- Center the first coordinates at e0 and use the complementary parameter 1 - s.
-- This lets simplification cancel the translations before ring expands the certificate.
theorem z16_of_shifted {G : Matrix (Fin 3) (Fin 3) ℝ} (a b c d e f s t : ℝ)
    (h : ∀ a' b' c' d' e' f' s' t' : ℝ,
      Z16Id G (P3v (1 + a') b' c' (1 + d') e' f' (1 - s') t')
        ![1 + a', b', c'] ![1 + d', e', f'] (1 - s') t') :
    Z16Id G (P3v a b c d e f s t) ![a, b, c] ![d, e, f] s t := by
  simpa only [show 1 + (a - 1) = a by ring, show 1 + (d - 1) = d by ring, sub_sub_cancel]
    using h (a - 1) b c (d - 1) e f (1 - s) t

macro "z16s" : tactic => `(tactic|
  (refine z16_of_shifted _ _ _ _ _ _ _ _ ?_
   intro a b c d e f s t
   unfold Z16Id
   simp only [P3v, Pqf, a1f, LEf, dt, wf, lamf, d4f, Wf, vAf, kWf, Sf, A1f,
    D0f, a6f, R3Af, R3Qf, E1f, rho4f, e0, e2, e6, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, Matrix.of_apply,
    add_sub_cancel_left, sub_sub_cancel]
   ring))


end Minimality.TailK1aZ16
