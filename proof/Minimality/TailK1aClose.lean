module

public import Minimality.TailK2Close
public import Minimality.TailSplit
public import Minimality.TailRowsE
public import Minimality.TailRowsC
public import Minimality.TailLamPos
public import Minimality.TailFlipFacet
public import Minimality.RowC01234N
public import Minimality.TailK2Facts
public import Minimality.TailK1Facts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace Minimality.TailK1aClose

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst
  Minimality.TailK1Facts Minimality.TailSplit Minimality.T24.TailCerts Minimality.T24.M4
open Minimality.TailK2Close (Yf Gm Gm_symm Gm_pd Delta_ne60)

/-! ### Frame level: `z3 < z4` (hD0 form) and `z1 < z6` at the view `u' = x4 - x3` -/

/-- `Pq = q a - p b`. -/
noncomputable def Pqf (P3 P4 : Fin 3 → ℝ) : ℝ := P3 1 * P4 0 - P3 0 * P4 1
/-- `a1 = det (x4 - x0, x5 - x0, x1 - x0)`. -/
noncomputable def a1f (P4 P5 : Fin 3 → ℝ) : ℝ := dt (P4 - e0) (P5 - e0) ((![0, 0, 0] : Fin 3 → ℝ) - e0)
/-- `LE = (a6 - a1)(-D0) + lam Pq A1`. -/
noncomputable def LEf (P3 P4 P5 : Fin 3 → ℝ) (s t : ℝ) : ℝ :=
  (a6f P4 P5 - a1f P4 P5) * (-D0f P3 P4 P5 s t) + lamf P3 P4 * Pqf P3 P4 * A1f P3 P4 P5

macro "fe2" : tactic => `(tactic| simp only [Pqf, a1f, LEf, dt, wf, lamf, d4f, Wf, vAf, kWf, Sf, A1f,
  D0f, a6f, e0, e2, e6, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val])

/-! ### Generic-`Y` forms (landed row shapes) -/

/-! ### `lam > 0` and `b < q` from `LamD >= 0` -/

/-! ### Bridge to inner products -/

/-! ### Facet signs `<N_t, x4 - x3>` -/

theorem yf_obl {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    Yf x v 0 = oblX0 x v ∧ Yf x v 1 = oblX2 x v ∧ Yf x v 2 = oblX6 x v := by
  have hE := frameE_det_ne_of_fac F
  have := frameY_eq_obl hE v
  refine ⟨?_, ?_, ?_⟩ <;> simp [Yf, this]

/-! ### Screen cross products at the view `u' = x4 - x3` -/

/-! ### The six parallel-pair instances (frame inequalities as named hypotheses) -/

/-! ### Instances, shapes, covers -/

set_option hygiene false in
macro "tryJ " "(" a:term ")" "(" b:term ")" sh:term : tactic => `(tactic|
  (refine ⟨mkJ $a $b, by simp, depthSepZ_of_shape (mkJ $a $b) $sh (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
     and_intros <;> linarith)))

/-! ### The closer, facts form -/

/-! ### Wiring to the tail context -/

end Minimality.TailK1aClose
