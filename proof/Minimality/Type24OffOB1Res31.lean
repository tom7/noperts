module

public import Minimality.Type24OffOB1Res30
public import Minimality.Type24OffOB1K0AsmDisp

/-!
# Type24OffOB1Res31

Open statement rebase All30 -> All31: K0OpenRAr replaced by K0RestRA (chord-64 branch reduced to K0AsmRest via k0asm_chord64; chord-52 branch kept as K0Ch52 + right angle + K0OpenRAr, fallback, no mirror because K0OpenRAr's DK condition is not pi24-symmetric). k0OpenRAr_reduce, resW_dispatch_all31, OpenSpecialAll31, open24Rupert_of_split_All31.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def K0RestRA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest x s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0OpenRAr F s t)

theorem k0OpenRAr_reduce {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p0 : K0OpenRAr F s t) : Gen.LexAny F ∨ K0RestRA F s t := by
  have p := p0
  obtain ⟨⟨⟨hkJ, hb⟩, hDK⟩, hc, -⟩ := id p
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases k0asm_chord64 F h hO hkJ h1 h2 hdec hs ht hst hDK hc with r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl ⟨h1, h2, r⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, p0⟩)

def Q45ResSTG31 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResJ0aF F s ∨ ResJ0bF F s ∨ K0RestRA F s t ∨ ResJ0cF F t ∨ ResJ0dF F t

def Q45ResWG31 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG31 F s t

theorem resW_dispatch_all31 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG31 F := by
  have hF := holeFull_of_hole24 h
  rcases resW_dispatch_all30 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · refine Or.inr ⟨s, t, hs, ht, hst, hd, ?_⟩
    rcases hp with p | p | p | p | p
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    · rcases k0OpenRAr_reduce h hO hd hs ht hst p with l | r
      · exact (hF.1.2.2.2.1 l).elim
      · exact Or.inr (Or.inr (Or.inl r))
    · exact Or.inr (Or.inr (Or.inr (Or.inl p)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr p)))

def OpenSpecialAll31 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG31 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All31 (h1 : OpenOB1) (h2 : OpenSpecialAll31) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all31 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
