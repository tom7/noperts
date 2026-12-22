module

public import Minimality.Type24OffOB1Res44
public import Minimality.Type24OffOB1K0G1Split
public import Minimality.Type24OffOB1K0SEdge
public import Minimality.Type24OffOB1Res43

/-!
# Type24OffOB1Res45

All45: All44 with the G1 disjunct narrowed to vmGa x = 1 or the VBC5 tie, by k0G1_split and k0S_e43. K0RestRA8 = K0RestRA7 with the G1 disjunct conjoined with K0G1Nar; the dispatch is rebuilt from resW_dispatch_all30 (the K0OpenRAr hypotheses hkJ, hDK are lost after all43) through k0OpenRAr_reduce8; the non-K0 pieces are closed by composing the existing j0res*_to / close steps.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.K0fc

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem k0r45_corner_comp (h : ¬ K0CornerOK x) : ¬ K0CornerOK (x ∘ Sym.pi24) := by
  have e : (x ∘ Sym.pi24) ∘ Sym.pi24 = x := by funext i; simp
  intro hh
  apply h
  unfold K0CornerOK at hh ⊢
  rw [e] at hh
  exact hh.symm

end Minimality.T24.OSpec
