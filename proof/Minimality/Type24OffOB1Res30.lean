module

public import Minimality.Type24OffOB1B1TVStarC
public import Minimality.Type24OffOB1Res29

/-!
# Type24OffOB1Res30

Open statement rebase: Q45ResSTG30/Q45ResWG30 drop ResB1T and ResC1T (closed by vstar_main, c1t_main); resW_dispatch_all30, OpenSpecialAll30, open24Rupert_of_split_All30.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def Q45ResSTG30 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResJ0aF F s ∨ ResJ0bF F s ∨ K0OpenRAr F s t ∨ ResJ0cF F t ∨ ResJ0dF F t

def Q45ResWG30 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG30 F s t

theorem resW_dispatch_all30 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG30 F := by
  have hF := holeFull_of_hole24 h
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  rcases resW_dispatch_all29 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · refine Or.inr ⟨s, t, hs, ht, hst, hd, ?_⟩
    rcases hp with p | p | p | p | p | p | p
    · exact (hF.1.2.2.2.1 (vstar_main F hd hs ht h5 p)).elim
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr (Or.inl p))
    · exact (hF.1.2.2.2.1 (c1t_main F hd hs ht h4 p)).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl p)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr p)))

def OpenSpecialAll30 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG30 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All30 (h1 : OpenOB1) (h2 : OpenSpecialAll30) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all30 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
