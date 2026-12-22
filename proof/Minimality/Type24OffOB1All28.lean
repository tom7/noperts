module

public import Minimality.Type24OffOB1All27
public import Minimality.Type24OffOB1B1TLet4

/-!
# Type 24 off-`OB1`: the B1T X6 cut with three more letters derived (2026-12-01)

nopert229 notes/RISK-OFFOB1-1201.md (B1T TIE STRATA VS CBARIN).  `B1TCut4 F` (Type24OffOB1B1TLet4): on `B1T` with `X6`,
`K < 0`, `a4, a5 >= 1`, `B3`, `B4`, the letters `B1TLet4` (`B1TLet3` without `f3 x6 ≠ f3 x1`, the foot clause and
`<x1, sp4U> ≠ <x6, sp4U>`, all automatic there) fail.  It holds on the hole, on both sides (`b1tCut4_of_hole`).

* `Q45ResWAll28 F := Q45ResWAll27 F ∧ B1TCut4 F ∧ B1TCut4 (sym24 F)`; `OpenSpecialAll28 ↔ OpenSpecialAll27`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The residue with the B1T X6 cut `B1TCut4` on both sides. -/
def Q45ResWAll28 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll27 F ∧ B1TCut4 F ∧ B1TCut4 (sym24 F)

theorem all28_q45_of_all27 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll27 F) (hF : HoleFull x F) :
    Q45ResWAll28 F :=
  ⟨h, (b1tCut4_of_hole hF).1, (b1tCut4_of_hole hF).2⟩

theorem all28_q45_to_all27 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll28 F) : Q45ResWAll27 F := h.1

end Minimality.T24.OSpec
