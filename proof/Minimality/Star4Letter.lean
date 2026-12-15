module

public import Minimality.LetterCatalogueQuad

@[expose] public section

/-!
# Star4Letter: closer for letter f2(0,5,2) with down set the star of vertex 4 (Carbon A439 part B)

Facet 2 = {0,2,5}, chord 0-5, apex 2, view `m = footVec (x 0) (x 5) (x 2)` (foot minus apex; Carbon's `m2` is `-m`,
so Carbon signs are flipped here; `cdot = -<N, m>` is the Carbon sign).  Carbon's down set {3,4,8} (star of 4) is
the set of facets with `<N, m> > 0` here.  Rim 0-5-3-6 (contains the tie edge 0-5), only distinctness of the heights
of 3, 6, 0 needed.  Automatic signs (file sign) are the mirror of `facings046` under `pi24`; proved directly.
-/

namespace Minimality.Star4Letter

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.Apex0Letters Minimality.LetterRuleAB Minimality.LetterCatalogue Minimality.Chord04Letters

/-- Automatic signs (file sign, `0 < lam < 1`): `N2 = 0`, `N3 > 0`, `N0, N5, N6, N7 < 0`. -/
theorem facings052 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 5) (x 2)) (h1 : footLam (x 0) (x 5) (x 2) < 1) :
    ⟪F.N 2, footVec (x 0) (x 5) (x 2)⟫ = 0 ∧ 0 < ⟪F.N 3, footVec (x 0) (x 5) (x 2)⟫ ∧
    ⟪F.N 0, footVec (x 0) (x 5) (x 2)⟫ < 0 ∧ ⟪F.N 5, footVec (x 0) (x 5) (x 2)⟫ < 0 ∧
    ⟪F.N 6, footVec (x 0) (x 5) (x 2)⟫ < 0 ∧ ⟪F.N 7, footVec (x 0) (x 5) (x 2)⟫ < 0 :=
  ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
   inner_foot_pos F (by decide) (by decide) (by decide),
   inner_foot_neg F h0 h1 (by decide) (Or.inr (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide))⟩

def rimS052 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
theorem injS052 : Function.Injective rimS052 := by decide
theorem cycS052 : S0xCycUD s0x_S24 rimS052 ({3} ∪ {4, 8}) (Finset.univ \ ({3} ∪ {4, 8})) := by decide

/-- **Closer** for `f2(0,5,2)` with positive set `{3,4,8}` (file sign; Carbon down set = star of vertex 4):
`N1 < 0`, `N4 > 0`, `N8 > 0`, heights of 3, 6, 0 pairwise distinct (no height inequalities). -/
theorem lcRows_f2_052 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 5) (x 2)) (h1 : footLam (x 0) (x 5) (x 2) < 1)
    (n1 : ⟪F.N 1, footVec (x 0) (x 5) (x 2)⟫ < 0) (n4 : 0 < ⟪F.N 4, footVec (x 0) (x 5) (x 2)⟫)
    (n8 : 0 < ⟪F.N 8, footVec (x 0) (x 5) (x 2)⟫)
    (d30 : ⟪x 3, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 0, footVec (x 0) (x 5) (x 2)⟫)
    (d60 : ⟪x 6, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 0, footVec (x 0) (x 5) (x 2)⟫)
    (d36 : ⟪x 3, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 6, footVec (x 0) (x 5) (x 2)⟫) :
    LCRows F 2 0 5 2 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 2) (hinj.ne (show (0 : Fin 7) ≠ 5 by decide))
  obtain ⟨-, -, n0, n5, n6, n7⟩ := facings052 F h0 h1
  have hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (rimS052 i), footVec (x 0) (x 5) (x 2)⟫) 0) := by
    refine uni3 _ ?_ ?_ ?_
    · show ⟪x 5, _⟫ ≠ ⟪x 3, _⟫; rw [← tie]; exact d30.symm
    · show ⟪x 5, _⟫ ≠ ⟪x 6, _⟫; rw [← tie]; exact d60.symm
    · exact d36
  have key : CaseRes F 0 5 2 {3} {1, 4, 8} (N := 3) rimS052 := by
    refine ⟨{4, 8}, by decide, cycS052, ?_, ?_, hu⟩
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl <;> assumption
    · intro u hu' hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hn
      rcases hu' with rfl | rfl | rfl
      · exact n1
      · exact absurd (Or.inl rfl) hn
      · exact absurd (Or.inr rfl) hn
  exact lcRows_of_caseRes F (f := 2) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AP := {3}) (AN := {0, 5, 6, 7}) (Fr := {1, 4, 8}) (by decide) (by decide) (by decide) h0 h1
    (by norm_num) injS052 (by decide) (by decide) (by decide) key

theorem rupert_f2_052 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 5) (x 2)) (h1 : footLam (x 0) (x 5) (x 2) < 1)
    (n1 : ⟪F.N 1, footVec (x 0) (x 5) (x 2)⟫ < 0) (n4 : 0 < ⟪F.N 4, footVec (x 0) (x 5) (x 2)⟫)
    (n8 : 0 < ⟪F.N 8, footVec (x 0) (x 5) (x 2)⟫)
    (d30 : ⟪x 3, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 0, footVec (x 0) (x 5) (x 2)⟫)
    (d60 : ⟪x 6, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 0, footVec (x 0) (x 5) (x 2)⟫)
    (d36 : ⟪x 3, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 6, footVec (x 0) (x 5) (x 2)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_f2_052 F h0 h1 n1 n4 n8 d30 d60 d36)

/-- **Catalogue line** (Carbon sign `cdot = N . m2`): `N1 > 0` and `N8 < 0` force `N4 >= 0`. -/
theorem cat_f2_052_N4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 5) (x 2)) (h1 : footLam (x 0) (x 5) (x 2) < 1)
    (d30 : ⟪x 3, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 0, footVec (x 0) (x 5) (x 2)⟫)
    (d60 : ⟪x 6, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 0, footVec (x 0) (x 5) (x 2)⟫)
    (d36 : ⟪x 3, footVec (x 0) (x 5) (x 2)⟫ ≠ ⟪x 6, footVec (x 0) (x 5) (x 2)⟫)
    (hlc : ¬ LCRows F 2 0 5 2) (c1 : 0 < cdot F 1 0 5 2) (c8 : cdot F 8 0 5 2 < 0) :
    0 ≤ cdot F 4 0 5 2 := by
  by_contra hc
  push Not at hc
  unfold cdot at c1 c8 hc
  exact hlc (lcRows_f2_052 F h0 h1 (by linarith) (by linarith) (by linarith) d30 d60 d36)

end Minimality.Star4Letter
