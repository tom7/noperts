module

public import Minimality.Star4Letter

@[expose] public section

/-!
# Star5Letter: closers for letter f4(0,4,6) (Carbon A440 sections 1-2)

Facet 4 = {0,4,6}, chord 0-4, apex 6, view `m = footVec (x 0) (x 4) (x 6)`; file sign `<N,m>`, Carbon sign
`cdot = -<N,m>`.  Automatic (file sign): `N4 = 0`, `N3 > 0`, `N1, N5, N7, N8 < 0` (`facings046`).
* Star5: positive set `{2,3,6}` (Carbon down set = star of vertex 5), `N0 < 0`; rim 0-4-3-2; only the heights of
  3, 2, 0 pairwise distinct.
* Quad-23: positive set `{2,3}`, `N0, N6 < 0`; rim 0-4-3-5-2; quad decomposition with `0 < t < 1`
  (`z3 - z0 = t (z5 - z0)`), heights of 5, 2 distinct from `z0`, and `z2 ≠ z3`.
-/

namespace Minimality.Star5Letter

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.Apex0Letters Minimality.LetterRuleAB Minimality.LetterCatalogue Minimality.Chord04Letters

def rimS046 : ZMod 4 → Fin 7 := ![0, 4, 3, 2]
theorem injS046 : Function.Injective rimS046 := by decide
theorem cycS046 : S0xCycUD s0x_S24 rimS046 ({3} ∪ {2, 6}) (Finset.univ \ ({3} ∪ {2, 6})) := by decide

/-- **Closer Star5** for `f4(0,4,6)`, positive set `{2,3,6}`: `N0 < 0`, `N2, N6 > 0`; heights of 3, 2, 0
pairwise distinct (no height inequalities, no quad data). -/
theorem lcRows_f4_046_star5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫ < 0) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (d30 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫) :
    LCRows F 4 0 4 6 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 6) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  obtain ⟨-, -, -, -, -, -⟩ := facings046 F h0 h1
  have hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (rimS046 i), footVec (x 0) (x 4) (x 6)⟫) 0) := by
    refine uni3 _ ?_ ?_ ?_
    · show ⟪x 4, _⟫ ≠ ⟪x 3, _⟫; rw [← tie]; exact d30.symm
    · show ⟪x 4, _⟫ ≠ ⟪x 2, _⟫; rw [← tie]; exact d20.symm
    · exact d23.symm
  have key : CaseRes F 0 4 6 {3} {0, 2, 6} (N := 3) rimS046 := by
    refine ⟨{2, 6}, by decide, cycS046, ?_, ?_, hu⟩
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl <;> assumption
    · intro u hu' hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hn
      rcases hu' with rfl | rfl | rfl
      · exact n0
      · exact absurd (Or.inl rfl) hn
      · exact absurd (Or.inr rfl) hn
  exact lcRows_of_caseRes F (f := 4) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AP := {3}) (AN := {1, 5, 7, 8}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1
    (by norm_num) injS046 (by decide) (by decide) (by decide) key

theorem rupert_f4_046_star5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫ < 0) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (d30 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_f4_046_star5 F h0 h1 n0 n2 n6 d30 d20 d23)

/-- **Catalogue line** (Carbon sign): `cdot0 > 0` and `cdot2 < 0` force `cdot6 >= 0`. -/
theorem cat_f4_046_star5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (d30 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (hlc : ¬ LCRows F 4 0 4 6) (c0 : 0 < cdot F 0 0 4 6) (c2 : cdot F 2 0 4 6 < 0) :
    0 ≤ cdot F 6 0 4 6 := by
  by_contra hc
  push Not at hc
  unfold cdot at c0 c2 hc
  exact hlc (lcRows_f4_046_star5 F h0 h1 (by linarith) (by linarith) (by linarith) d30 d20 d23)

/-- Same, with the roles of 2 and 6 exchanged: `cdot0 > 0`, `cdot6 < 0` force `cdot2 >= 0`. -/
theorem cat_f4_046_star5' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (d30 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (hlc : ¬ LCRows F 4 0 4 6) (c0 : 0 < cdot F 0 0 4 6) (c6 : cdot F 6 0 4 6 < 0) :
    0 ≤ cdot F 2 0 4 6 := by
  by_contra hc
  push Not at hc
  unfold cdot at c0 c6 hc
  exact hlc (lcRows_f4_046_star5 F h0 h1 (by linarith) (by linarith) (by linarith) d30 d20 d23)

/-! ### Quad-23 -/

def rimQ046 : ZMod 5 → Fin 7 := ![0, 4, 3, 5, 2]
theorem injQ046 : Function.Injective rimQ046 := by decide
theorem cycQ046 : S0xCycUD s0x_S24 rimQ046 ({3} ∪ {2}) (Finset.univ \ ({3} ∪ {2})) := by decide

/-- **Closer Quad-23** for `f4(0,4,6)`, positive set `{2,3}`: `N0, N6 < 0`, `N2 > 0`, quad decomposition with
`0 < t < 1`; heights of 5, 2 distinct from `z0`, and `z2 ≠ z3`.  (`t = 1` makes `z3 = z5`, an adjacent tie.) -/
theorem lcRows_f4_046_q23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫ < 0) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫ < 0)
    (d50 : ⟪x 5, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (d25 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 5, footVec (x 0) (x 4) (x 6)⟫) :
    LCRows F 4 0 4 6 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 6) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  have z30 := z3_sub_z0 F hq 6
  obtain ⟨-, -, -, -, -, -⟩ := facings046 F h0 h1
  set m := footVec (x 0) (x 4) (x 6) with hm
  have hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (rimQ046 i), m⟫) 0) := by
    have d50' := sub_ne_zero.2 d50
    have p : ⟪x 5, m⟫ - ⟪x 0, m⟫ < 0 ∨ 0 < ⟪x 5, m⟫ - ⟪x 0, m⟫ := lt_or_gt_of_ne d50'
    have e3 : ⟪x 3, m⟫ ≠ ⟪x 0, m⟫ := by
      intro h; apply d50'; rw [h] at z30
      have : t * (⟪x 5, m⟫ - ⟪x 0, m⟫) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · exact h
    have e35 : ⟪x 3, m⟫ ≠ ⟪x 5, m⟫ := by
      intro h; apply d50'; rw [h] at z30
      nlinarith
    refine uni4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show ⟪x 4, m⟫ ≠ ⟪x 3, m⟫; rw [← tie]; exact e3.symm
    · show ⟪x 4, m⟫ ≠ ⟪x 5, m⟫; rw [← tie]; exact d50.symm
    · show ⟪x 4, m⟫ ≠ ⟪x 2, m⟫; rw [← tie]; exact d20.symm
    · exact e35
    · exact d23.symm
    · exact d25.symm
    · show ⟪x 4, m⟫ < ⟪x 3, m⟫ ∨ ⟪x 4, m⟫ < ⟪x 2, m⟫ ∨ ⟪x 5, m⟫ < ⟪x 3, m⟫ ∨ ⟪x 5, m⟫ < ⟪x 2, m⟫
      rw [← tie]
      rcases p with p | p
      · right; right; left; nlinarith
      · left; nlinarith
    · show ⟪x 3, m⟫ < ⟪x 4, m⟫ ∨ ⟪x 2, m⟫ < ⟪x 4, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 5, m⟫ ∨ ⟪x 2, m⟫ < ⟪x 5, m⟫
      rw [← tie]
      rcases p with p | p
      · left; nlinarith
      · right; right; left; nlinarith
  have key : CaseRes F 0 4 6 {3} {0, 2, 6} (N := 4) rimQ046 := by
    refine ⟨{2}, by decide, cycQ046, ?_, ?_, hu⟩
    · intro u hu'
      simp only [Finset.mem_singleton] at hu'
      subst hu'; assumption
    · intro u hu' hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hn
      rcases hu' with rfl | rfl | rfl
      · exact n0
      · exact absurd rfl hn
      · exact n6
  exact lcRows_of_caseRes F (f := 4) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AP := {3}) (AN := {1, 5, 7, 8}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1
    (by norm_num) injQ046 (by decide) (by decide) (by decide) key

theorem rupert_f4_046_q23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫ < 0) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫ < 0)
    (d50 : ⟪x 5, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (d25 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 5, footVec (x 0) (x 4) (x 6)⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide)
    (lcRows_f4_046_q23 F ht ht1 hq h0 h1 n0 n2 n6 d50 d20 d23 d25)

/-- **Catalogue line** (Carbon sign): `cdot0 > 0`, `cdot6 > 0` force `cdot2 >= 0` (down set `{2,3}` impossible). -/
theorem cat_f4_046_q23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (d50 : ⟪x 5, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d20 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 0, footVec (x 0) (x 4) (x 6)⟫)
    (d23 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (d25 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 5, footVec (x 0) (x 4) (x 6)⟫)
    (hlc : ¬ LCRows F 4 0 4 6) (c0 : 0 < cdot F 0 0 4 6) (c6 : 0 < cdot F 6 0 4 6) :
    0 ≤ cdot F 2 0 4 6 := by
  by_contra hc
  push Not at hc
  unfold cdot at c0 c6 hc
  exact hlc (lcRows_f4_046_q23 F ht ht1 hq h0 h1 (by linarith) (by linarith) (by linarith) d50 d20 d23 d25)

end Minimality.Star5Letter
