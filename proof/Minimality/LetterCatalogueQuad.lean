module

public import Minimality.LetterCatalogue
public import Minimality.Chord04Letters

@[expose] public section

/-!
# LetterCatalogueQuad: letter-failure catalogue for the quad facet 3 (Carbon A433 section 2)

`cat_f3_043` (chord 0-4, apex 3) and `cat_f3_053` (chord 0-5, apex 3): `¬ FacetCellF F`, `¬ LCRows` give
sign conditions on `cdot F t a b c` (Carbon `N_t . m`).  Rule C + Rule B (quad version, via `lcRows_of_cyc_q`)
+ NO-4-ALT.  The quad decomposition `x3 - x0 = s (x4 - x0) + t (x5 - x0)` with `s, t > 0` is needed only for the
Rule B closer (`hside`).
-/

namespace Minimality.LetterCatalogueQuad

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.Apex0Letters Minimality.LetterRuleAB Minimality.LetterCatalogue Minimality.Chord04Letters

/-! ### Mirror closer: facet 3, chord 0-5, apex 3, rim 0-5-2-1 -/

theorem facings053 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 5) (x 3)) (h1 : footLam (x 0) (x 5) (x 3) < 1) :
    ⟪F.N 3, footVec (x 0) (x 5) (x 3)⟫ = 0 ∧ 0 < ⟪F.N 2, footVec (x 0) (x 5) (x 3)⟫ ∧
    ⟪F.N 6, footVec (x 0) (x 5) (x 3)⟫ < 0 ∧ ⟪F.N 7, footVec (x 0) (x 5) (x 3)⟫ < 0 ∧
    ⟪F.N 8, footVec (x 0) (x 5) (x 3)⟫ < 0 :=
  ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
   inner_foot_pos F (by decide) (by decide) (by decide),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide))⟩

def rimA053 : ZMod 4 → Fin 7 := ![0, 5, 2, 1]
theorem injA053 : Function.Injective rimA053 := by decide
theorem cycA053 : S0xCycUD s0x_S24 rimA053 {2, 0} (Finset.univ \ {2, 0}) := by decide

/-- Closer for letter `f3(0,5,3)`: the residue conditions of the mirror of `Res043` (rim 0-5-2-1). -/
theorem lcRows_f3_053 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 5) (x 3)) (h1 : footLam (x 0) (x 5) (x 3) < 1)
    (n0 : 0 < ⟪F.N 0, footVec (x 0) (x 5) (x 3)⟫) (n1 : ⟪F.N 1, footVec (x 0) (x 5) (x 3)⟫ < 0)
    (n4 : ⟪F.N 4, footVec (x 0) (x 5) (x 3)⟫ < 0) (n5 : ⟪F.N 5, footVec (x 0) (x 5) (x 3)⟫ < 0)
    (d1 : ⟪x 5, footVec (x 0) (x 5) (x 3)⟫ ≠ ⟪x 2, footVec (x 0) (x 5) (x 3)⟫)
    (d2 : ⟪x 5, footVec (x 0) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 5) (x 3)⟫)
    (d3 : ⟪x 2, footVec (x 0) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 5) (x 3)⟫) :
    LCRows F 3 0 5 3 := by
  obtain ⟨-, n2, n6, n7, n8⟩ := facings053 F h0 h1
  refine lcRows_of_cyc_q F (g := 2) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by norm_num) injA053 cycA053 (by decide) (by decide)
    ?_ ?_ ?_ ?_ ?_
  · have key : ∀ i : ZMod 4, i ≠ 0 → i ≠ 1 → rimA053 i ∉ s0x_S24 3 := by decide
    exact key
  · intro q hq' hqd hq0 hq4
    have key : ∀ q : Fin 7, q ∈ s0x_S24 3 → q ≠ 3 → q ≠ 0 → q ≠ 5 → q = 4 := by decide
    have hq5 : q = 4 := key q hq' hqd (fun h => hq0 (by rw [h])) (fun h => hq4 (by rw [h]))
    subst hq5
    refine ⟨1 / s, by positivity, ?_⟩
    have e : x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0) := by rw [hq]; abel
    rw [e, Minimality.Chord04Letters.det3_quad]; field_simp
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact inner_foot_pos F (by decide) (by decide) (by decide)
    · exact n0
  · intro u hu hu3
    have key : ∀ t : Fin 9, t ∉ ({2, 0} : Finset (Fin 9)) → t ≠ 3 →
        t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by decide
    have hu' : u ∉ ({2, 0} : Finset (Fin 9)) := by simpa using hu
    rcases key u hu' hu3 with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact uni3 _ d1 d2 d3

/-! ### The catalogue lines -/

theorem cat_f3_043 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) {s t : ℝ} (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 4) (x 3)) (h1 : footLam (x 0) (x 4) (x 3) < 1)
    (d46 : ⟪x 4, footVec (x 0) (x 4) (x 3)⟫ ≠ ⟪x 6, footVec (x 0) (x 4) (x 3)⟫)
    (d41 : ⟪x 4, footVec (x 0) (x 4) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 3)⟫)
    (d61 : ⟪x 6, footVec (x 0) (x 4) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 3)⟫)
    (hlc : ¬ LCRows F 3 0 4 3) :
    cdot F 1 0 4 3 ≤ 0 ∧ (cdot F 0 0 4 3 ≤ 0 ∨ cdot F 5 0 4 3 ≤ 0) := by
  have hf : cdot F 3 0 4 3 = 0 := by
    unfold cdot
    rw [(facings043 F h0 h1).1]; simp
  have hg : cdot F 4 0 4 3 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi8 : 0 < cdot F 8 0 4 3 := by
    have := (facings043 F h0 h1).2.2.2.2; unfold cdot; linarith
  have rc0 : 0 ≤ cdot F 1 0 4 3 → False := by
    intro k2
    refine rcC F hFC (g := 4) (Z := {3, 1}) (i := 0) (j := 2) (by decide) hg ?_
    intro s hs
    have hs' : s ∈ ({3, 8, 1} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, hf.ge⟩
    · exact Or.inl hi8
    · exact Or.inr ⟨by decide, k2⟩
  have hc1 : cdot F 1 0 4 3 < 0 := lt_of_not_ge rc0
  have rb0 : ∃ t ∈ ({0, 2, 5} : Finset (Fin 9)), cdot F t 0 4 3 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    refine hlc (lcRows_f3_043 F ht hq h0 h1 ?_)
    obtain ⟨-, -, n6, n7, n8⟩ := facings043 F h0 h1
    refine ⟨?_, ?_, ?_, ?_, d46, d41, d61⟩
    · unfold cdot at hc1; linarith
    · have := hcon 0 (by simp); unfold cdot at this; linarith
    · have := hcon 2 (by simp); unfold cdot at this; linarith
    · have := hcon 5 (by simp); unfold cdot at this; linarith
  obtain ⟨ka0, kb0⟩ := cd_alt F (a := 4) (b := 3) (c := 2) (d := 0) (p := 0) (q := 4) (r := 5) (s := 2)
    (by decide) 0 4 3
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0
  grind

theorem cat_f3_053 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) {s t : ℝ} (hs : 0 < s)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < footLam (x 0) (x 5) (x 3)) (h1 : footLam (x 0) (x 5) (x 3) < 1)
    (d52 : ⟪x 5, footVec (x 0) (x 5) (x 3)⟫ ≠ ⟪x 2, footVec (x 0) (x 5) (x 3)⟫)
    (d51 : ⟪x 5, footVec (x 0) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 5) (x 3)⟫)
    (d21 : ⟪x 2, footVec (x 0) (x 5) (x 3)⟫ ≠ ⟪x 1, footVec (x 0) (x 5) (x 3)⟫)
    (hlc : ¬ LCRows F 3 0 5 3) :
    cdot F 0 0 5 3 ≤ 0 ∧ (cdot F 1 0 5 3 ≤ 0 ∨ cdot F 5 0 5 3 ≤ 0) := by
  have hf : cdot F 3 0 5 3 = 0 := by
    unfold cdot
    rw [(facings053 F h0 h1).1]; simp
  have hg : cdot F 2 0 5 3 < 0 := cdot_neg_of_chord F (by decide) (by decide) (by decide)
  have hi6 : 0 < cdot F 6 0 5 3 := by
    have := (facings053 F h0 h1).2.2.1; unfold cdot; linarith
  have rc0 : 0 ≤ cdot F 0 0 5 3 → False := by
    intro k2
    refine rcC F hFC (g := 2) (Z := {3, 0}) (i := 0) (j := 6) (by decide) hg ?_
    intro s hs
    have hs' : s ∈ ({0, 6, 3} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact Or.inr ⟨by decide, k2⟩
    · exact Or.inl hi6
    · exact Or.inr ⟨by decide, hf.ge⟩
  have hc0 : cdot F 0 0 5 3 < 0 := lt_of_not_ge rc0
  have rb0 : ∃ t ∈ ({1, 4, 5} : Finset (Fin 9)), cdot F t 0 5 3 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    refine hlc (lcRows_f3_053 F hs hq h0 h1 ?_ ?_ ?_ ?_ d52 d51 d21)
    · unfold cdot at hc0; linarith
    · have := hcon 1 (by simp); unfold cdot at this; linarith
    · have := hcon 4 (by simp); unfold cdot at this; linarith
    · have := hcon 5 (by simp); unfold cdot at this; linarith
  obtain ⟨ka0, kb0⟩ := cd_alt F (a := 0) (b := 1) (c := 4) (d := 3) (p := 0) (q := 1) (r := 6) (s := 4)
    (by decide) 0 5 3
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at rb0
  grind

end Minimality.LetterCatalogueQuad
