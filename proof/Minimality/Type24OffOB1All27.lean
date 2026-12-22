module

public import Minimality.Type24OffOB1All26
public import Minimality.Type24OffOB1B1TLet3

/-!
# Type 24 off-`OB1`: the B1T X6 face chord with derived letters as a residue cut (job CBARF7, Carbon A119 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (A119 CHECK).  `B1TCut3 F` (Type24OffOB1B1TLet3): on `B1T` with `X6`
(`f3 x6 < f3 x2`) and `K < 0`, `a4 >= 1`, brackets `B3`, `B4`, the letters `B1TLet'''` (`B1TLet''` without the two derived
conjuncts `<N5, sp4U> < 0`, `<N0, sp4U> < 0`) fail.  It holds on the hole, on both sides (`b1tCut3_of_hole`).

* `Q45ResWAll27 F := Q45ResWAll26 F ∧ B1TCut3 F ∧ B1TCut3 (sym24 F)`; `OpenSpecialAll27 ↔ OpenSpecialAll26`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The residue with the B1T X6 cut `B1TCut3` on both sides. -/
def Q45ResWAll27 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll26 F ∧ B1TCut3 F ∧ B1TCut3 (sym24 F)

theorem all27_q45_of_all26 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll26 F) (hF : HoleFull x F) :
    Q45ResWAll27 F :=
  ⟨h, (b1tCut3_of_hole hF).1, (b1tCut3_of_hole hF).2⟩

theorem all27_q45_to_all26 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll27 F) : Q45ResWAll26 F := h.1

end Minimality.T24.OSpec
