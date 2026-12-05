module

public import Minimality.Type24Kenobi
public import Minimality.GenericFree

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt

namespace Minimality.T24.Kenobi

/-- [OPEN] The strengthened kenobi residue: no OB1 hole point escapes every level-chord letter AND every
generic free view.  Weaker than `KenobiOpen` (extra hypothesis `¬ FreeAny x`). -/
def KenobiOpenF : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), H24K.SAT.OB1 x → Hole24 x F → ¬ LCTriAny F →
    ¬ Gen.FreeAny x → False

theorem kenobiOpenF_of_kenobiOpen (hK : KenobiOpen) : KenobiOpenF :=
  fun x F hO hH hL _ => hK x F hO hH hL

theorem kenobiF (hK : KenobiOpenF) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (hO : H24K.SAT.OB1 x) (hH : Hole24 x F) : IsRupert (univ.image x) := by
  by_cases h : LCTriAny F
  · exact isRupert_of_LCTriAny F h
  by_cases h2 : Gen.FreeAny x
  · exact Gen.freeAny_isRupert h2
  exact (hK x F hO hH h h2).elim

theorem open24Rupert_of_kenobiF (hK : KenobiOpenF) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact kenobiF hK x _ hO hH
  rcases Minimality.T24.OSpec.all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  exact Minimality.T24.OSpec.resW_dispatch_final hH hO hr

end Minimality.T24.Kenobi
