module

public import MathlibSubset
public import Minimality.MidAssembly
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamS

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
    Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly
    Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4

theorem frame_decomp209 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (i : Fin 7) :
    x i - x 1 = frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
  have h := frame_eq x 1 0 2 6 hE i
  have : x i - x 1 = emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) := by
    rw [sub_eq_iff_eq_add']; exact h
  rw [this]
  ext j
  simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem frameE_det_ne {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : (frameE x 1 0 2 6).det ≠ 0 := by
  have T := type24OfFac F
  have hdet : (frameE x 1 0 2 6).det = det24 x := by
    rw [det24, vol3]
    simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
    ring
  rw [hdet]; exact T.det_ne

end Minimality.MidG0SeamS
