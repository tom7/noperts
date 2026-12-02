module

public import Minimality.Type24OffOB1Res34

/-!
# Type24OffOB1Res35

All35: OpenSpecialAll34 with each J0 regime residue J0ResA..D kept together with its J0 piece ResJ0aF..dF, so closers may use the piece's own inequalities (the J0d depth inequality separates J0ResD from the corner ResC2T: RISK-OFFOB1-1201 J0 CUT LEMMAS R24 R43).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `Q45ResSTG34` with each J0 regime residue kept together with its J0 piece (`ResJ0aF` .. `ResJ0dF`): later closers may
use the piece's own inequalities (e.g. the J0d depth inequality along `x3 - x5`, which separates `J0ResD` from the corner
`ResC2T`; RISK-OFFOB1-1201 "J0 CUT LEMMAS R24 R43"). -/
def Q45ResSTG35 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (ResJ0aF F s ∧ J0ResA F s t) ∨ (ResJ0bF F s ∧ J0ResB F s t) ∨ K0RestRA3 F s t ∨
    (ResJ0cF F t ∧ J0ResC F s t) ∨ (ResJ0dF F t ∧ J0ResD F s t)

def Q45ResWG35 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG35 F s t

theorem q45ResSTG35_of_33 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (p : Q45ResSTG33 F s t) : Q45ResSTG35 F s t := by
  have hL : ¬ Gen.LexAny F := (holeFull_of_hole24 h).1.2.2.2.1
  rcases p with p | p | p | p | p
  · rcases j0a_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inl ⟨p, r⟩]
  · rcases j0b_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inr (Or.inl ⟨p, r⟩)]
  · exact Or.inr (Or.inr (Or.inl p))
  · rcases j0c_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, r⟩)))]
  · rcases j0d_reduce h hO hd hs ht hst p with l | r
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, r⟩)))]

theorem resW_dispatch_all35 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG35 F := by
  rcases resW_dispatch_all33 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45ResSTG35_of_33 h hO hs ht hst hd hp⟩

/-- **Open statement All35:** `OpenSpecialAll34` with each J0 residue kept with its J0 piece. -/
def OpenSpecialAll35 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG35 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All35 (h1 : OpenOB1) (h2 : OpenSpecialAll35) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all35 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
