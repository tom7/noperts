module

public import Minimality.CaseC18Fo
public import Minimality.CaseC18Tests
public import Minimality.RobustAxis
public import Minimality.Type02Frame

@[expose] public section

/-! # sp02 Lean, group X (and W): exceptional sets X1, X2 (scratch) -/

namespace Minimality.CaseC18
open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

section sext
variable {α : Type*} (p0 p1 p2 p3 p4 p5 : α)
end sext

/-! ### X1: rim `(4,6,5,2,0,1)` at the edge view `02`, lexicographic depth predicate. -/

set_option hygiene false in
macro "stx1" : tactic => `(tactic| first
  | (left; linarith [hk, (mul_pos hk ht), (mul_pos hk ha1), (mul_pos hk ha5), (mul_pos hk ha6), (mul_pos (mul_pos hk ht) ht), (mul_pos (mul_pos hk ht) ha1), (mul_pos (mul_pos hk ht) ha5), (mul_pos (mul_pos hk ht) ha6), (mul_pos (mul_pos hk ha1) ha1), (mul_pos (mul_pos hk ha1) ha5), (mul_pos (mul_pos hk ha1) ha6), (mul_pos (mul_pos hk ha5) ha5), (mul_pos (mul_pos hk ha5) ha6), (mul_pos (mul_pos hk ha6) ha6), (mul_pos (mul_pos (mul_pos hk ht) ht) ht), (mul_pos (mul_pos (mul_pos hk ht) ht) ha1), (mul_pos (mul_pos (mul_pos hk ht) ht) ha5), (mul_pos (mul_pos (mul_pos hk ht) ht) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha1), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha5), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ht) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha1), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha5), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ha1) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha5) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ha5) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ha5) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha6) ha6) ha6), (mul_pos hk hδ), (mul_pos (mul_pos hk hδ) ht), (mul_pos (mul_pos hk hδ) ha1), (mul_pos (mul_pos hk hδ) ha5), (mul_pos (mul_pos hk hδ) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ht) ht), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ht), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha6) ha6) ha6)])
  | (right; refine ⟨by ring, ?_⟩; linarith [hk, (mul_pos hk ht), (mul_pos hk ha1), (mul_pos hk ha5), (mul_pos hk ha6), (mul_pos (mul_pos hk ht) ht), (mul_pos (mul_pos hk ht) ha1), (mul_pos (mul_pos hk ht) ha5), (mul_pos (mul_pos hk ht) ha6), (mul_pos (mul_pos hk ha1) ha1), (mul_pos (mul_pos hk ha1) ha5), (mul_pos (mul_pos hk ha1) ha6), (mul_pos (mul_pos hk ha5) ha5), (mul_pos (mul_pos hk ha5) ha6), (mul_pos (mul_pos hk ha6) ha6), (mul_pos (mul_pos (mul_pos hk ht) ht) ht), (mul_pos (mul_pos (mul_pos hk ht) ht) ha1), (mul_pos (mul_pos (mul_pos hk ht) ht) ha5), (mul_pos (mul_pos (mul_pos hk ht) ht) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha1), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha5), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ht) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha1), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha5), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ha1) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha5) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ha5) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ha5) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha6) ha6) ha6), (mul_pos hk hδ), (mul_pos (mul_pos hk hδ) ht), (mul_pos (mul_pos hk hδ) ha1), (mul_pos (mul_pos hk hδ) ha5), (mul_pos (mul_pos hk hδ) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ht) ht), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ht), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha6) ha6) ha6)])
  | linarith [hk, (mul_pos hk ht), (mul_pos hk ha1), (mul_pos hk ha5), (mul_pos hk ha6), (mul_pos (mul_pos hk ht) ht), (mul_pos (mul_pos hk ht) ha1), (mul_pos (mul_pos hk ht) ha5), (mul_pos (mul_pos hk ht) ha6), (mul_pos (mul_pos hk ha1) ha1), (mul_pos (mul_pos hk ha1) ha5), (mul_pos (mul_pos hk ha1) ha6), (mul_pos (mul_pos hk ha5) ha5), (mul_pos (mul_pos hk ha5) ha6), (mul_pos (mul_pos hk ha6) ha6), (mul_pos (mul_pos (mul_pos hk ht) ht) ht), (mul_pos (mul_pos (mul_pos hk ht) ht) ha1), (mul_pos (mul_pos (mul_pos hk ht) ht) ha5), (mul_pos (mul_pos (mul_pos hk ht) ht) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha1), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha5), (mul_pos (mul_pos (mul_pos hk ht) ha1) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ht) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ht) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha1), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha5), (mul_pos (mul_pos (mul_pos hk ha1) ha1) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ha1) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ha1) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha5) ha5) ha5), (mul_pos (mul_pos (mul_pos hk ha5) ha5) ha6), (mul_pos (mul_pos (mul_pos hk ha5) ha6) ha6), (mul_pos (mul_pos (mul_pos hk ha6) ha6) ha6), (mul_pos hk hδ), (mul_pos (mul_pos hk hδ) ht), (mul_pos (mul_pos hk hδ) ha1), (mul_pos (mul_pos hk hδ) ha5), (mul_pos (mul_pos hk hδ) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ht) ht), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ht) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5), (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha6), (mul_pos (mul_pos (mul_pos hk hδ) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ht), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ht) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha1) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ht) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha1), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha1) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha1) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5) ha5), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha5) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha5) ha6) ha6), (mul_pos (mul_pos (mul_pos (mul_pos hk hδ) ha6) ha6) ha6)])

/-! ### Metric facts from `F1Rect` and `A12 = A11` -/

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02

/-! ### X1: the depth condition and the theorem -/

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02

/-! ### X2 (obtuse): rim `(3,5,6,4)` at the edge view `03`, robust depth cycle. -/

set_option hygiene false in
macro "stx2" : tactic => `(tactic| first
  | (left; linarith [hhp, (mul_pos hhp htp), (mul_pos hhp htm), (mul_pos hhp a1), (mul_pos hhp a2), (mul_pos hhp a3), (mul_pos (mul_pos hhp htp) htp), (mul_pos (mul_pos hhp htp) htm), (mul_pos (mul_pos hhp htp) a1), (mul_pos (mul_pos hhp htp) a2), (mul_pos (mul_pos hhp htp) a3), (mul_pos (mul_pos hhp htm) htm), (mul_pos (mul_pos hhp htm) a1), (mul_pos (mul_pos hhp htm) a2), (mul_pos (mul_pos hhp htm) a3), (mul_pos (mul_pos hhp a1) a1), (mul_pos (mul_pos hhp a1) a2), (mul_pos (mul_pos hhp a1) a3), (mul_pos (mul_pos hhp a2) a2), (mul_pos (mul_pos hhp a2) a3), (mul_pos (mul_pos hhp a3) a3), hhm, (mul_pos hhm htp), (mul_pos hhm htm), (mul_pos hhm a1), (mul_pos hhm a2), (mul_pos hhm a3), (mul_pos (mul_pos hhm htp) htp), (mul_pos (mul_pos hhm htp) htm), (mul_pos (mul_pos hhm htp) a1), (mul_pos (mul_pos hhm htp) a2), (mul_pos (mul_pos hhm htp) a3), (mul_pos (mul_pos hhm htm) htm), (mul_pos (mul_pos hhm htm) a1), (mul_pos (mul_pos hhm htm) a2), (mul_pos (mul_pos hhm htm) a3), (mul_pos (mul_pos hhm a1) a1), (mul_pos (mul_pos hhm a1) a2), (mul_pos (mul_pos hhm a1) a3), (mul_pos (mul_pos hhm a2) a2), (mul_pos (mul_pos hhm a2) a3), (mul_pos (mul_pos hhm a3) a3), q1, (mul_pos q1 htp), (mul_pos q1 htm), (mul_pos q1 a1), (mul_pos q1 a2), (mul_pos q1 a3), (mul_pos (mul_pos q1 htp) htp), (mul_pos (mul_pos q1 htp) htm), (mul_pos (mul_pos q1 htp) a1), (mul_pos (mul_pos q1 htp) a2), (mul_pos (mul_pos q1 htp) a3), (mul_pos (mul_pos q1 htm) htm), (mul_pos (mul_pos q1 htm) a1), (mul_pos (mul_pos q1 htm) a2), (mul_pos (mul_pos q1 htm) a3), (mul_pos (mul_pos q1 a1) a1), (mul_pos (mul_pos q1 a1) a2), (mul_pos (mul_pos q1 a1) a3), (mul_pos (mul_pos q1 a2) a2), (mul_pos (mul_pos q1 a2) a3), (mul_pos (mul_pos q1 a3) a3), q2, (mul_pos q2 htp), (mul_pos q2 htm), (mul_pos q2 a1), (mul_pos q2 a2), (mul_pos q2 a3), (mul_pos (mul_pos q2 htp) htp), (mul_pos (mul_pos q2 htp) htm), (mul_pos (mul_pos q2 htp) a1), (mul_pos (mul_pos q2 htp) a2), (mul_pos (mul_pos q2 htp) a3), (mul_pos (mul_pos q2 htm) htm), (mul_pos (mul_pos q2 htm) a1), (mul_pos (mul_pos q2 htm) a2), (mul_pos (mul_pos q2 htm) a3), (mul_pos (mul_pos q2 a1) a1), (mul_pos (mul_pos q2 a1) a2), (mul_pos (mul_pos q2 a1) a3), (mul_pos (mul_pos q2 a2) a2), (mul_pos (mul_pos q2 a2) a3), (mul_pos (mul_pos q2 a3) a3)])
  | (right; refine ⟨by ring, ?_⟩; linarith [hhp, (mul_pos hhp htp), (mul_pos hhp htm), (mul_pos hhp a1), (mul_pos hhp a2), (mul_pos hhp a3), (mul_pos (mul_pos hhp htp) htp), (mul_pos (mul_pos hhp htp) htm), (mul_pos (mul_pos hhp htp) a1), (mul_pos (mul_pos hhp htp) a2), (mul_pos (mul_pos hhp htp) a3), (mul_pos (mul_pos hhp htm) htm), (mul_pos (mul_pos hhp htm) a1), (mul_pos (mul_pos hhp htm) a2), (mul_pos (mul_pos hhp htm) a3), (mul_pos (mul_pos hhp a1) a1), (mul_pos (mul_pos hhp a1) a2), (mul_pos (mul_pos hhp a1) a3), (mul_pos (mul_pos hhp a2) a2), (mul_pos (mul_pos hhp a2) a3), (mul_pos (mul_pos hhp a3) a3), hhm, (mul_pos hhm htp), (mul_pos hhm htm), (mul_pos hhm a1), (mul_pos hhm a2), (mul_pos hhm a3), (mul_pos (mul_pos hhm htp) htp), (mul_pos (mul_pos hhm htp) htm), (mul_pos (mul_pos hhm htp) a1), (mul_pos (mul_pos hhm htp) a2), (mul_pos (mul_pos hhm htp) a3), (mul_pos (mul_pos hhm htm) htm), (mul_pos (mul_pos hhm htm) a1), (mul_pos (mul_pos hhm htm) a2), (mul_pos (mul_pos hhm htm) a3), (mul_pos (mul_pos hhm a1) a1), (mul_pos (mul_pos hhm a1) a2), (mul_pos (mul_pos hhm a1) a3), (mul_pos (mul_pos hhm a2) a2), (mul_pos (mul_pos hhm a2) a3), (mul_pos (mul_pos hhm a3) a3), q1, (mul_pos q1 htp), (mul_pos q1 htm), (mul_pos q1 a1), (mul_pos q1 a2), (mul_pos q1 a3), (mul_pos (mul_pos q1 htp) htp), (mul_pos (mul_pos q1 htp) htm), (mul_pos (mul_pos q1 htp) a1), (mul_pos (mul_pos q1 htp) a2), (mul_pos (mul_pos q1 htp) a3), (mul_pos (mul_pos q1 htm) htm), (mul_pos (mul_pos q1 htm) a1), (mul_pos (mul_pos q1 htm) a2), (mul_pos (mul_pos q1 htm) a3), (mul_pos (mul_pos q1 a1) a1), (mul_pos (mul_pos q1 a1) a2), (mul_pos (mul_pos q1 a1) a3), (mul_pos (mul_pos q1 a2) a2), (mul_pos (mul_pos q1 a2) a3), (mul_pos (mul_pos q1 a3) a3), q2, (mul_pos q2 htp), (mul_pos q2 htm), (mul_pos q2 a1), (mul_pos q2 a2), (mul_pos q2 a3), (mul_pos (mul_pos q2 htp) htp), (mul_pos (mul_pos q2 htp) htm), (mul_pos (mul_pos q2 htp) a1), (mul_pos (mul_pos q2 htp) a2), (mul_pos (mul_pos q2 htp) a3), (mul_pos (mul_pos q2 htm) htm), (mul_pos (mul_pos q2 htm) a1), (mul_pos (mul_pos q2 htm) a2), (mul_pos (mul_pos q2 htm) a3), (mul_pos (mul_pos q2 a1) a1), (mul_pos (mul_pos q2 a1) a2), (mul_pos (mul_pos q2 a1) a3), (mul_pos (mul_pos q2 a2) a2), (mul_pos (mul_pos q2 a2) a3), (mul_pos (mul_pos q2 a3) a3)])
  | linarith [hhp, (mul_pos hhp htp), (mul_pos hhp htm), (mul_pos hhp a1), (mul_pos hhp a2), (mul_pos hhp a3), (mul_pos (mul_pos hhp htp) htp), (mul_pos (mul_pos hhp htp) htm), (mul_pos (mul_pos hhp htp) a1), (mul_pos (mul_pos hhp htp) a2), (mul_pos (mul_pos hhp htp) a3), (mul_pos (mul_pos hhp htm) htm), (mul_pos (mul_pos hhp htm) a1), (mul_pos (mul_pos hhp htm) a2), (mul_pos (mul_pos hhp htm) a3), (mul_pos (mul_pos hhp a1) a1), (mul_pos (mul_pos hhp a1) a2), (mul_pos (mul_pos hhp a1) a3), (mul_pos (mul_pos hhp a2) a2), (mul_pos (mul_pos hhp a2) a3), (mul_pos (mul_pos hhp a3) a3), hhm, (mul_pos hhm htp), (mul_pos hhm htm), (mul_pos hhm a1), (mul_pos hhm a2), (mul_pos hhm a3), (mul_pos (mul_pos hhm htp) htp), (mul_pos (mul_pos hhm htp) htm), (mul_pos (mul_pos hhm htp) a1), (mul_pos (mul_pos hhm htp) a2), (mul_pos (mul_pos hhm htp) a3), (mul_pos (mul_pos hhm htm) htm), (mul_pos (mul_pos hhm htm) a1), (mul_pos (mul_pos hhm htm) a2), (mul_pos (mul_pos hhm htm) a3), (mul_pos (mul_pos hhm a1) a1), (mul_pos (mul_pos hhm a1) a2), (mul_pos (mul_pos hhm a1) a3), (mul_pos (mul_pos hhm a2) a2), (mul_pos (mul_pos hhm a2) a3), (mul_pos (mul_pos hhm a3) a3), q1, (mul_pos q1 htp), (mul_pos q1 htm), (mul_pos q1 a1), (mul_pos q1 a2), (mul_pos q1 a3), (mul_pos (mul_pos q1 htp) htp), (mul_pos (mul_pos q1 htp) htm), (mul_pos (mul_pos q1 htp) a1), (mul_pos (mul_pos q1 htp) a2), (mul_pos (mul_pos q1 htp) a3), (mul_pos (mul_pos q1 htm) htm), (mul_pos (mul_pos q1 htm) a1), (mul_pos (mul_pos q1 htm) a2), (mul_pos (mul_pos q1 htm) a3), (mul_pos (mul_pos q1 a1) a1), (mul_pos (mul_pos q1 a1) a2), (mul_pos (mul_pos q1 a1) a3), (mul_pos (mul_pos q1 a2) a2), (mul_pos (mul_pos q1 a2) a3), (mul_pos (mul_pos q1 a3) a3), q2, (mul_pos q2 htp), (mul_pos q2 htm), (mul_pos q2 a1), (mul_pos q2 a2), (mul_pos q2 a3), (mul_pos (mul_pos q2 htp) htp), (mul_pos (mul_pos q2 htp) htm), (mul_pos (mul_pos q2 htp) a1), (mul_pos (mul_pos q2 htp) a2), (mul_pos (mul_pos q2 htp) a3), (mul_pos (mul_pos q2 htm) htm), (mul_pos (mul_pos q2 htm) a1), (mul_pos (mul_pos q2 htm) a2), (mul_pos (mul_pos q2 htm) a3), (mul_pos (mul_pos q2 a1) a1), (mul_pos (mul_pos q2 a1) a2), (mul_pos (mul_pos q2 a1) a3), (mul_pos (mul_pos q2 a2) a2), (mul_pos (mul_pos q2 a2) a3), (mul_pos (mul_pos q2 a3) a3)])

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02

/-! ### W: the corner wedge (Theorem 02.W of sp02b), frame form -/

/-- the wedge in the frame `(x0 - x2, x4 - x3, x5 - x2)` -/
noncomputable def wpts (ρ : ℝ) : Fin 7 → C3 :=
  ![⟨1, 0, 0⟩, ⟨1, ρ, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 0, 1⟩, ⟨0, 1 - ρ, 1⟩]

open Lean in
/-- Positivity-product closer for the wedge rows: the positivity facts are passed as arguments, linarith gets them
and all their pairwise products. -/
macro "stw" hs:(ppSpace ident)* : tactic => do
  let mut ts : Array (TSyntax `term) := #[]
  for h in hs do ts := ts.push h
  for i in [0:hs.size] do
    for j in [i:hs.size] do
      ts := ts.push (← `(mul_pos $(hs[i]!) $(hs[j]!)))
  `(tactic| first
    | (left; linarith [$ts,*])
    | (right; refine ⟨by ring, ?_⟩; linarith [$ts,*])
    | linarith [$ts,*])

/-- base view `e_Z` and tilt `γ e_X - δ e_y`. -/
def wU : C3 := ⟨0, 0, 1⟩
def wD (γ δ : ℝ) : C3 := ⟨γ, -δ, 0⟩

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wrow2 (ρ γ δ : ℝ) 
    (hγ : 0 < γ) (hδ : 0 < δ) 
    (V : C3) (hx : V.x = -γ) (hy : V.y = 2 * δ) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 0).sub (wpts ρ 2)) ((wpts ρ 5).sub (wpts ρ 2)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 0).sub (wpts ρ 2)) V ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 2).sub (wpts ρ 5)) V := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts, hx, hy]
    norm_num
    stw     hγ hδ     

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wrow0 (ρ a γ δ : ℝ) (ha : 0 < a) (hρ : 0 < ρ) 
    (hγ : 0 < γ) (hδ : 0 < δ) 
    (V : C3) (hx : V.x = -γ) (hy : V.y = a + 2 * δ) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 1).sub (wpts ρ 0)) ((wpts ρ 2).sub (wpts ρ 0)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 1).sub (wpts ρ 0)) V ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 0).sub (wpts ρ 2)) V := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts, hx, hy]
    norm_num
    stw ha  hρ  hγ hδ     

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wrow1 (ρ a b γ δ s : ℝ) (hρ : 0 < ρ) (hρ1 : 0 < 1 - ρ)
    (hγ : 0 < γ) (hs : 0 < s) (hsb : 0 < b * ρ - s)
    (V : C3) (hx : V.x = -γ - b * ρ) (hy : V.y = a + 2 * δ) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 4).sub (wpts ρ 1)) ((wpts ρ 0).sub (wpts ρ 1)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 4).sub (wpts ρ 1)) V ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 1).sub (wpts ρ 0)) V := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts, hx, hy]
    norm_num
    stw   hρ hρ1 hγ  hs  hsb  

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wrow4 (ρ γ δ s r : ℝ) (hρ1 : 0 < 1 - ρ)
    (hs : 0 < s) (hr : 0 < r)
    (V : C3) (hx : V.x = -s) (hy : V.y = -(ρ * s) - r) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 6).sub (wpts ρ 4)) ((wpts ρ 1).sub (wpts ρ 4)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 6).sub (wpts ρ 4)) V ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 4).sub (wpts ρ 1)) V := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts, hx, hy]
    norm_num
    stw    hρ1   hs hr   

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wrow6 (ρ a b γ δ s r : ℝ) (ha : 0 < a) (hρ : 0 < ρ) (hρ1 : 0 < 1 - ρ)
    (hs : 0 < s) (hr : 0 < r) (hsb : 0 < b * ρ - s)
    (V : C3) (hx : V.x = b * ρ - s) (hy : V.y = -a - ρ * s - r) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 5).sub (wpts ρ 6)) ((wpts ρ 4).sub (wpts ρ 6)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 5).sub (wpts ρ 6)) V ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 6).sub (wpts ρ 4)) V := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts, hx, hy]
    norm_num
    stw ha  hρ hρ1   hs hr hsb  

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wrow5 (ρ a b γ δ s r : ℝ) (hρ1 : 0 < 1 - ρ)
    (hγ : 0 < γ) (hP : 0 < b - s)
    (hf5 : 0 < δ * (b - s) + γ * (-a - ρ * s - r)) (V : C3) (hx : V.x = b - s) (hy : V.y = -a - ρ * s - r) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 2).sub (wpts ρ 5)) ((wpts ρ 6).sub (wpts ρ 5)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 2).sub (wpts ρ 5)) V ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 5).sub (wpts ρ 6)) V := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts, hx, hy]
    norm_num
    stw    hρ1 hγ     hP hf5

set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem wtri (ρ γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 0).sub (wpts ρ 2)) ((wpts ρ 4).sub (wpts ρ 2)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 0).sub (wpts ρ 2)) ((wpts ρ 3).sub (wpts ρ 2)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 4).sub (wpts ρ 0)) ((wpts ρ 3).sub (wpts ρ 0)) ∧
    CaseC09.ST 1 wU (wD γ δ) ((wpts ρ 2).sub (wpts ρ 4)) ((wpts ρ 3).sub (wpts ρ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [CaseC09.ST, wU, wD, Dc, C3.sub, wpts]
    norm_num <;> stw     hγ hδ     

private theorem Dc_tilt' (a b W d : C3) (ε : ℝ) :
    Dc a b (C3.tilt W d ε) = Dc a b W + ε * Dc a b d := by
  simp only [Dc, C3.tilt]; ring

private theorem ev_ST {a b W d : C3} (h : CaseC09.ST 1 W d a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 * Dc a b (C3.tilt W d ε) := by
  have h' : 0 < 1 * Dc a b W ∨ (1 * Dc a b W = 0 ∧ 0 < 1 * Dc a b d) := by
    rcases h with h | ⟨h0, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨by rw [one_mul, h0], by linarith⟩
  filter_upwards [eventually_pos_affine h'] with ε hε
  rw [Dc_tilt']; linarith

namespace Frame7
variable {x : Fin 7 → ℝ³} (G : Frame7 x)

private theorem ev_corner (U D ωc m : C3) (j j0 j1 : Fin 7)
    (c1 : CaseC09.ST 1 U D ((G.ptC j1).sub (G.ptC j)) ((G.ptC j0).sub (G.ptC j)))
    (c2 : CaseC09.ST 1 U D ((G.ptC j1).sub (G.ptC j)) (G.velC ωc m (G.ptC j)))
    (c3 : CaseC09.ST 1 U D ((G.ptC j).sub (G.ptC j0)) (G.velC ωc m (G.ptC j))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.FoCert 1 (C3.tilt U D ε) ωc m j := by
  filter_upwards [ev_ST c1, ev_ST c2, ev_ST c3] with ε h1 h2 h3
  exact Or.inl ⟨j0, j1, h1, h2, h3⟩

private theorem ev_tri (U D ωc m : C3) (j a b c : Fin 7)
    (c0 : CaseC09.ST 1 U D ((G.ptC b).sub (G.ptC a)) ((G.ptC c).sub (G.ptC a)))
    (c1 : CaseC09.ST 1 U D ((G.ptC b).sub (G.ptC a)) ((G.ptC j).sub (G.ptC a)))
    (c2 : CaseC09.ST 1 U D ((G.ptC c).sub (G.ptC b)) ((G.ptC j).sub (G.ptC b)))
    (c3 : CaseC09.ST 1 U D ((G.ptC a).sub (G.ptC c)) ((G.ptC j).sub (G.ptC c))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.FoCert 1 (C3.tilt U D ε) ωc m j := by
  filter_upwards [ev_ST c0, ev_ST c1, ev_ST c2, ev_ST c3] with ε h0 h1 h2 h3
  exact Or.inr ⟨a, b, c, h0, h1, h2, h3⟩

private theorem vel_xy (h12 : G.a12 = 0) (wx wy tx ty : ℝ) (p : C3) :
    (G.velC ⟨-(G.a22 * wy) / G.kap, G.a11 * wx / G.kap, G.a11 * G.a22 / G.kap⟩ ⟨tx, ty, 0⟩ p).x =
      wx * p.z - G.a22 * p.y + tx ∧
    (G.velC ⟨-(G.a22 * wy) / G.kap, G.a11 * wx / G.kap, G.a11 * G.a22 / G.kap⟩ ⟨tx, ty, 0⟩ p).y =
      G.a11 * p.x + wy * p.z + ty := by
  have hκ := G.kap_ne
  have h1 : 0 < G.a11 := by
    have h := G.GG_self_pos ⟨1, 0, 0⟩ (Or.inl one_ne_zero)
    simpa [GG, Gf] using h
  have h2 : 0 < G.a22 := by
    have h := G.GG_self_pos ⟨0, 1, 0⟩ (Or.inr (Or.inl one_ne_zero))
    simpa [GG, Gf] using h
  have hn : G.a11 * G.a22 - G.a12 ^ 2 ≠ 0 := by rw [h12]; linarith only [mul_pos h1 h2, h1, h2]
  have hg := G.gg_pos
  constructor
  · simp only [velC, crossC, C3.add, h12]
    field_simp
    ring
  · simp only [velC, crossC, C3.add, h12]
    field_simp
    ring

set_option maxHeartbeats 1600000 in
/-- **Theorem 02.W** in the frame `diag(a, b, gg)`: the corner wedge is Rupert. -/
theorem wedge_rupert (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (h12 : G.a12 = 0)
    (hpt : G.ptC = wpts ρ) : IsRupert (Finset.univ.image x) := by
  have ha : 0 < G.a11 := by
    have h := G.GG_self_pos ⟨1, 0, 0⟩ (Or.inl one_ne_zero)
    simpa [GG, Gf] using h
  have hb : 0 < G.a22 := by
    have h := G.GG_self_pos ⟨0, 1, 0⟩ (Or.inr (Or.inl one_ne_zero))
    simpa [GG, Gf] using h
  have hρ1' : 0 < 1 - ρ := by linarith
  have hκ := G.kap_ne
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = G.a22 / (2 * G.a11) := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hγa : γ * G.a11 = G.a22 / 2 := by rw [hγdef]; field_simp
  obtain ⟨s, hs0, hsb', hs2⟩ : ∃ s : ℝ, 0 < s ∧ s < G.a22 * ρ ∧ s * (1 + γ * ρ) < G.a22 / 4 := by
    have hq : 0 < 1 + γ * ρ := by positivity
    refine ⟨min (G.a22 * ρ / 2) (G.a22 / (8 * (1 + γ * ρ))), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have := min_le_left (G.a22 * ρ / 2) (G.a22 / (8 * (1 + γ * ρ)))
      nlinarith only [mul_pos hb hρ, this, hb, hρ]
    · have h1 := min_le_right (G.a22 * ρ / 2) (G.a22 / (8 * (1 + γ * ρ)))
      have h2 : min (G.a22 * ρ / 2) (G.a22 / (8 * (1 + γ * ρ))) * (1 + γ * ρ) ≤
          G.a22 / (8 * (1 + γ * ρ)) * (1 + γ * ρ) := mul_le_mul_of_nonneg_right h1 hq.le
      have h3 : G.a22 / (8 * (1 + γ * ρ)) * (1 + γ * ρ) = G.a22 / 8 := by field_simp
      linarith only [hb, h2, h3]
  have hr : 0 < G.a11 / 4 := by positivity
  have hsb : 0 < G.a22 * ρ - s := by linarith
  have hP : 0 < G.a22 - s := by linarith only [mul_pos hb hρ1', hsb', hb, hρ1']
  have hf5 : 0 < 1 * (G.a22 - s) + γ * (-G.a11 - ρ * s - G.a11 / 4) := by nlinarith only [hγa, hs2, hs0, hP]
  obtain ⟨ωc, hωc⟩ : ∃ ωc : C3, ωc = ⟨-(G.a22 * (-G.a11 - ρ * s - G.a11 / 4 - 2 * 1)) / G.kap,
      G.a11 * (G.a22 - s + γ) / G.kap, G.a11 * G.a22 / G.kap⟩ := ⟨_, rfl⟩
  have hv : ∀ p : C3, (G.velC ωc ⟨-γ, 2 * 1, 0⟩ p).x = (G.a22 - s + γ) * p.z - G.a22 * p.y + -γ ∧
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ p).y = G.a11 * p.x + (-G.a11 - ρ * s - G.a11 / 4 - 2 * 1) * p.z + 2 * 1 := by
    intro p; rw [hωc]; exact G.vel_xy h12 _ _ _ _ p
  refine G.rupert_of_foCert_eventually 1 wU (wD γ 1) ωc ⟨-γ, 2 * 1, 0⟩
    (Or.inr (Or.inr (by simp [wU]))) ?_
  rw [Filter.eventually_all]
  intro j
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k1, k2, k3⟩ := wrow0 ρ G.a11 γ 1 ha hρ hγ one_pos
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ (wpts ρ 0)) (by rw [(hv _).1]; norm_num [wpts] )
      (by rw [(hv _).2]; norm_num [wpts] )
    rw [← hpt] at k1 k2 k3
    exact G.ev_corner _ _ _ _ 0 2 1 k1 k2 k3
  · obtain ⟨k1, k2, k3⟩ := wrow1 ρ G.a11 G.a22 γ 1 s hρ hρ1' hγ hs0 hsb
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ (wpts ρ 1)) (by rw [(hv _).1]; norm_num [wpts]; ring)
      (by rw [(hv _).2]; norm_num [wpts] )
    rw [← hpt] at k1 k2 k3
    exact G.ev_corner _ _ _ _ 1 0 4 k1 k2 k3
  · obtain ⟨k1, k2, k3⟩ := wrow2 ρ γ 1 hγ one_pos
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ (wpts ρ 2)) (by rw [(hv _).1]; norm_num [wpts] )
      (by rw [(hv _).2]; norm_num [wpts] )
    rw [← hpt] at k1 k2 k3
    exact G.ev_corner _ _ _ _ 2 5 0 k1 k2 k3
  · obtain ⟨k0, k1, k2, k3⟩ := wtri ρ γ 1 hγ one_pos
    rw [← hpt] at k0 k1 k2 k3
    exact G.ev_tri _ _ _ _ 3 2 0 4 k0 k1 k2 k3
  · obtain ⟨k1, k2, k3⟩ := wrow4 ρ γ 1 s (G.a11 / 4) hρ1' hs0 hr
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ (wpts ρ 4)) (by rw [(hv _).1]; norm_num [wpts]; ring)
      (by rw [(hv _).2]; norm_num [wpts]; ring)
    rw [← hpt] at k1 k2 k3
    exact G.ev_corner _ _ _ _ 4 1 6 k1 k2 k3
  · obtain ⟨k1, k2, k3⟩ := wrow5 ρ G.a11 G.a22 γ 1 s (G.a11 / 4) hρ1' hγ hP hf5
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ (wpts ρ 5)) (by rw [(hv _).1]; norm_num [wpts] )
      (by rw [(hv _).2]; norm_num [wpts] )
    rw [← hpt] at k1 k2 k3
    exact G.ev_corner _ _ _ _ 5 6 2 k1 k2 k3
  · obtain ⟨k1, k2, k3⟩ := wrow6 ρ G.a11 G.a22 γ 1 s (G.a11 / 4) ha hρ hρ1' hs0 hr hsb
      (G.velC ωc ⟨-γ, 2 * 1, 0⟩ (wpts ρ 6)) (by rw [(hv _).1]; norm_num [wpts]; ring)
      (by rw [(hv _).2]; norm_num [wpts] )
    rw [← hpt] at k1 k2 k3
    exact G.ev_corner _ _ _ _ 6 4 5 k1 k2 k3

end Frame7

namespace Frame02
variable {x : Fin 7 → ℝ³} (F : Frame02 x)

end Frame02

end Minimality.CaseC18
