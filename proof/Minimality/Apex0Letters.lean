module

public import Minimality.G11bT3Small
public import Minimality.G12CellLetters
public import Minimality.OffBandT2Signs
public import Minimality.G13Letter635

@[expose] public section

/-!
# Apex0Letters: reusable closers for the two "apex-0" letters f4(4,6,0) and f2(2,5,0) (A417/A418)

Letter `f4(4,6,0)`: facet 4 = {0,4,6}, chord 4-6, apex 0, view `m = footVec (x 4) (x 6) (x 0)` (foot minus apex;
Carbon's `m` is `-m`, so every Carbon sign is flipped here).  `lam = footLam (x 4) (x 6) (x 0)`.
Letter `f2(2,5,0)`: facet 2 = {0,2,5}, chord 2-5, apex 0, `m = footVec (x 2) (x 5) (x 0)` (the pi24 mirror).

Automatic signs of `<N_t, m>` (file sign) given `0 < lam < 1`:
* `f4(4,6,0)`: `N4 = 0`, `N8 > 0`, `N0, N1, N2, N3 < 0`, `N7 > 0` (from `¬FacetCellF`), free: `N5, N6`.
  `N5 = D5(0) (1 - (1-lam) a)` with `a = Yf x 4 0`: `N5 > 0` when `a <= 1`.
* `f2(2,5,0)`: `N2 = 0`, `N6 > 0`, `N0, N1, N3, N4 < 0`, `N7 > 0`, free: `N5, N8`; `N5 = D5(0)(1 - lam d)`, `d = Yf x 5 0`.
Depth ties: `z4 = z6`, `z0 = z6 - |m|^2` (resp. `z2 = z5`, `z0 = z5 - |m|^2`).
Bridge: `0 < <N3, footVec (x 0) (x 6) (x 4)>` (view V046) iff `<x0 - x4, x0 - x6> < 0` (obtuse at 0 in 0-4-6),
and obtuse (or right) angle at 0 gives `0 < lam < 1` for the letter (`lam460_of_obtuse`).
-/

namespace Minimality.Apex0Letters

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.OffBandT2Signs

/-! ### 3. Foot-inside from the obtuse angle at 0, and the V046 / V025 bridge -/

/-! ### 1. Automatic signs of f4(4,6,0) -/

theorem facings460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1) :
    ⟪F.N 4, footVec (x 4) (x 6) (x 0)⟫ = 0 ∧ 0 < ⟪F.N 8, footVec (x 4) (x 6) (x 0)⟫ ∧
    ⟪F.N 0, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧ ⟪F.N 1, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧
    ⟪F.N 2, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧ ⟪F.N 3, footVec (x 4) (x 6) (x 0)⟫ < 0 :=
  ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
   inner_foot_pos F (by decide) (by decide) (by decide),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inr (by decide))⟩

/-- `N7 . m > 0` from `¬FacetCellF` (Carbon: `facetCell_pert F hFC 8 (-m) (x1 - x6)`). -/
theorem n7_pos460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1) :
    0 < ⟪F.N 7, footVec (x 4) (x 6) (x 0)⟫ := by
  by_contra hn
  push Not at hn
  obtain ⟨n4, n8, n0, n1, n2, n3⟩ := facings460 F h0 h1
  refine facetCell_pert' F hFC 8 (footVec (x 4) (x 6) (x 0)) (x 1 - x 6) (Or.inl n8) ?_
  intro s hs
  have hs' : s = 3 ∨ s = 4 ∨ s = 7 := by
    have : s ∈ ({3, 4, 7} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simpa using this
  rcases hs' with rfl | rfl | rfl
  · exact Or.inl n3
  · refine Or.inr ⟨n4.le, ?_⟩
    rw [F.inner_sub, F.zero 4 6 (by decide)]
    have := F.neg 4 1 (by decide); linarith
  · refine Or.inr ⟨hn, ?_⟩
    rw [F.inner_sub, F.zero 7 6 (by decide)]
    have := F.neg 7 1 (by decide); linarith

/-! ### 2. Closer for f4(4,6,0) -/

theorem cyc460_pp : S0xCycUD s0x_S24 rim2_1 ({8} ∪ {7}) (Finset.univ \ ({8} ∪ {7})) := by decide
theorem cyc460_pm : S0xCycUD s0x_S24 rim2_3 ({8} ∪ {6, 7}) (Finset.univ \ ({8} ∪ {6, 7})) := by decide
theorem cyc460_mp : S0xCycUD s0x_S24 rim2_2 ({8} ∪ {5, 7}) (Finset.univ \ ({8} ∪ {5, 7})) := by decide
theorem cyc460_mm : S0xCycUD s0x_S24 rim2_4 ({8} ∪ {5, 6, 7}) (Finset.univ \ ({8} ∪ {5, 6, 7})) := by decide

/-- Bookkeeping: a `CaseRes` for letter 460 from the sign of the three free facets. -/
theorem case460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N]
    {r : ZMod (N + 1) → Fin 7} (W : Finset (Fin 9)) (hW : W ⊆ {5, 6, 7})
    (hcyc : S0xCycUD s0x_S24 r ({8} ∪ W) (Finset.univ \ ({8} ∪ W)))
    (h5 : (5 ∈ W ∧ 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) ∨
      (5 ∉ W ∧ ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ < 0))
    (h6 : (6 ∈ W ∧ 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫) ∨
      (6 ∉ W ∧ ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0))
    (h7 : (7 ∈ W ∧ 0 < ⟪F.N 7, footVec (x 4) (x 6) (x 0)⟫) ∨
      (7 ∉ W ∧ ⟪F.N 7, footVec (x 4) (x 6) (x 0)⟫ < 0))
    (hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x 4) (x 6) (x 0)⟫) 0)) :
    CaseRes F 4 6 0 {8} {5, 6, 7} (N := N) r := by
  refine ⟨W, hW, hcyc, ?_, ?_, hu⟩
  · intro t ht
    have := hW ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact h5.elim And.right (fun h => absurd ht h.1)
    · exact h6.elim And.right (fun h => absurd ht h.1)
    · exact h7.elim And.right (fun h => absurd ht h.1)
  · intro t ht hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h5.elim (fun h => absurd h.1 hnot) And.right
    · exact h6.elim (fun h => absurd h.1 hnot) And.right
    · exact h7.elim (fun h => absurd h.1 hnot) And.right

/-- Letter 460 residue in file sign, free facets `N5, N6` (`N7` is derived from `¬FacetCellF`).
(N5<0, N6<0) = Carbon (+,+): the 4-rim 4-6-2-3 needs only distinct heights of 6, 2, 3 (no order).
(N5<0, N6>0): 5-rim 4-6-2-5-3.  (N5>0, N6<0): 5-rim 4-6-1-2-3.  (N5>0, N6>0): 6-rim 4-6-1-2-5-3. -/
def Res460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧ ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧
    ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ∧
    ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ ∧
    ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫) ∨
  (⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧ 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rim2_3 i), footVec (x 4) (x 6) (x 0)⟫) 0)) ∨
  (0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ ∧ ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0 ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rim2_2 i), footVec (x 4) (x 6) (x 0)⟫) 0)) ∨
  (0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫ ∧ 0 < ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rim2_4 i), footVec (x 4) (x 6) (x 0)⟫) 0))

/-- **Closer for f4(4,6,0)**: `0 < lam < 1`, `¬FacetCellF`, and a rim case of `Res460`. -/
theorem lcRows_f4_460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (h : Res460 F) : LCRows F 4 4 6 0 := by
  have n7 := n7_pos460 F hFC h0 h1
  have key : ∀ {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7},
      CaseRes F 4 6 0 {8} {5, 6, 7} (N := N) r → 2 ≤ N → Function.Injective r →
      r 0 = 4 → r 1 = 6 → (∀ i, r i ≠ 0) → LCRows F 4 4 6 0 := fun hc hN hr e0 e1 hn =>
    lcRows_of_caseRes F (f := 4) (g := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {8}) (AN := {0, 1, 2, 3}) (Fr := {5, 6, 7}) (by decide) (by decide) (by decide) h0 h1
      hN hr e0 e1 hn hc
  rcases h with ⟨n5, n6, d1, d2, d3⟩ | ⟨n5, n6, hu⟩ | ⟨n5, n6, hu⟩ | ⟨n5, n6, hu⟩
  · refine key (N := 3) (case460 F {7} (by decide) cyc460_pp
      (Or.inr ⟨by decide, n5⟩) (Or.inr ⟨by decide, n6⟩) (Or.inl ⟨by decide, n7⟩)
      (uni3 _ d1 d2 d3)) (by norm_num) inj2_1 (by decide) (by decide) (by decide)
  · exact key (N := 4) (case460 F {6, 7} (by decide) cyc460_pm
      (Or.inr ⟨by decide, n5⟩) (Or.inl ⟨by decide, n6⟩) (Or.inl ⟨by decide, n7⟩) hu)
      (by norm_num) inj2_3 (by decide) (by decide) (by decide)
  · exact key (N := 4) (case460 F {5, 7} (by decide) cyc460_mp
      (Or.inl ⟨by decide, n5⟩) (Or.inr ⟨by decide, n6⟩) (Or.inl ⟨by decide, n7⟩) hu)
      (by norm_num) inj2_2 (by decide) (by decide) (by decide)
  · exact key (N := 5) (case460 F {5, 6, 7} (by decide) cyc460_mm
      (Or.inl ⟨by decide, n5⟩) (Or.inl ⟨by decide, n6⟩) (Or.inl ⟨by decide, n7⟩) hu)
      (by norm_num) inj2_4 (by decide) (by decide) (by decide)

theorem rupert_f4_460 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (h : Res460 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_f4_460 F hFC h0 h1 h)

/-! ### Mirror letter f2(2,5,0): facet 2 = {0,2,5}, chord 2-5, apex 0 -/

def rimA2_3 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
theorem injA2_3 : Function.Injective rimA2_3 := by decide
def rimA2_4 : ZMod 6 → Fin 7 := ![2, 5, 3, 4, 6, 1]
theorem injA2_4 : Function.Injective rimA2_4 := by decide

theorem facings250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1) :
    ⟪F.N 2, footVec (x 2) (x 5) (x 0)⟫ = 0 ∧ 0 < ⟪F.N 6, footVec (x 2) (x 5) (x 0)⟫ ∧
    ⟪F.N 0, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧ ⟪F.N 1, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧
    ⟪F.N 3, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧ ⟪F.N 4, footVec (x 2) (x 5) (x 0)⟫ < 0 :=
  ⟨footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide)),
   inner_foot_pos F (by decide) (by decide) (by decide),
   inner_foot_neg F h0 h1 (by decide) (Or.inr (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide)),
   inner_foot_neg F h0 h1 (by decide) (Or.inl (by decide))⟩

/-- `N7 . m > 0` from `¬FacetCellF` (perturbation of facet 6 with `w = x1 - x2`). -/
theorem n7_pos250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1) :
    0 < ⟪F.N 7, footVec (x 2) (x 5) (x 0)⟫ := by
  by_contra hn
  push Not at hn
  obtain ⟨n2, n6, n0, n1, n3, n4⟩ := facings250 F h0 h1
  refine facetCell_pert' F hFC 6 (footVec (x 2) (x 5) (x 0)) (x 1 - x 2) (Or.inl n6) ?_
  intro s hs
  have hs' : s = 7 ∨ s = 3 ∨ s = 2 := by
    have : s ∈ ({7, 3, 2} : Finset (Fin 9)) := by simpa [Minimality.T24.Z0.nb] using hs
    simpa using this
  rcases hs' with rfl | rfl | rfl
  · refine Or.inr ⟨hn, ?_⟩
    rw [F.inner_sub, F.zero 7 2 (by decide)]
    have := F.neg 7 1 (by decide); linarith
  · exact Or.inl n3
  · refine Or.inr ⟨n2.le, ?_⟩
    rw [F.inner_sub, F.zero 2 2 (by decide)]
    have := F.neg 2 1 (by decide); linarith

theorem cyc250_pp : S0xCycUD s0x_S24 rimA2_1 ({6} ∪ {7}) (Finset.univ \ ({6} ∪ {7})) := by decide
theorem cyc250_pm : S0xCycUD s0x_S24 rimA2_3 ({6} ∪ {7, 8}) (Finset.univ \ ({6} ∪ {7, 8})) := by decide
theorem cyc250_mp : S0xCycUD s0x_S24 rimA2_2 ({6} ∪ {5, 7}) (Finset.univ \ ({6} ∪ {5, 7})) := by decide
theorem cyc250_mm : S0xCycUD s0x_S24 rimA2_4 ({6} ∪ {5, 7, 8}) (Finset.univ \ ({6} ∪ {5, 7, 8})) := by decide

theorem case250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N]
    {r : ZMod (N + 1) → Fin 7} (W : Finset (Fin 9)) (hW : W ⊆ {5, 7, 8})
    (hcyc : S0xCycUD s0x_S24 r ({6} ∪ W) (Finset.univ \ ({6} ∪ W)))
    (h5 : (5 ∈ W ∧ 0 < ⟪F.N 5, footVec (x 2) (x 5) (x 0)⟫) ∨
      (5 ∉ W ∧ ⟪F.N 5, footVec (x 2) (x 5) (x 0)⟫ < 0))
    (h7 : (7 ∈ W ∧ 0 < ⟪F.N 7, footVec (x 2) (x 5) (x 0)⟫) ∨
      (7 ∉ W ∧ ⟪F.N 7, footVec (x 2) (x 5) (x 0)⟫ < 0))
    (h8 : (8 ∈ W ∧ 0 < ⟪F.N 8, footVec (x 2) (x 5) (x 0)⟫) ∨
      (8 ∉ W ∧ ⟪F.N 8, footVec (x 2) (x 5) (x 0)⟫ < 0))
    (hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x 2) (x 5) (x 0)⟫) 0)) :
    CaseRes F 2 5 0 {6} {5, 7, 8} (N := N) r := by
  refine ⟨W, hW, hcyc, ?_, ?_, hu⟩
  · intro t ht
    have := hW ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact h5.elim And.right (fun h => absurd ht h.1)
    · exact h7.elim And.right (fun h => absurd ht h.1)
    · exact h8.elim And.right (fun h => absurd ht h.1)
  · intro t ht hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h5.elim (fun h => absurd h.1 hnot) And.right
    · exact h7.elim (fun h => absurd h.1 hnot) And.right
    · exact h8.elim (fun h => absurd h.1 hnot) And.right

/-- Letter 250 residue (file sign), free facets `N5, N8`.  (N5<0, N8<0): 4-rim 2-5-3-6, distinct heights of
5, 3, 6 only.  (N5<0, N8>0): 5-rim 2-5-3-4-6.  (N5>0, N8<0): 5-rim 2-5-3-6-1.  (N5>0, N8>0): 6-rim 2-5-3-4-6-1. -/
def Res250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 5, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧ ⟪F.N 8, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧
    ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 3, footVec (x 2) (x 5) (x 0)⟫ ∧
    ⟪x 5, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 6, footVec (x 2) (x 5) (x 0)⟫ ∧
    ⟪x 3, footVec (x 2) (x 5) (x 0)⟫ ≠ ⟪x 6, footVec (x 2) (x 5) (x 0)⟫) ∨
  (⟪F.N 5, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧ 0 < ⟪F.N 8, footVec (x 2) (x 5) (x 0)⟫ ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rimA2_3 i), footVec (x 2) (x 5) (x 0)⟫) 0)) ∨
  (0 < ⟪F.N 5, footVec (x 2) (x 5) (x 0)⟫ ∧ ⟪F.N 8, footVec (x 2) (x 5) (x 0)⟫ < 0 ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rimA2_2 i), footVec (x 2) (x 5) (x 0)⟫) 0)) ∨
  (0 < ⟪F.N 5, footVec (x 2) (x 5) (x 0)⟫ ∧ 0 < ⟪F.N 8, footVec (x 2) (x 5) (x 0)⟫ ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (rimA2_4 i), footVec (x 2) (x 5) (x 0)⟫) 0))

/-- **Closer for f2(2,5,0)**. -/
theorem lcRows_f2_250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1)
    (h : Res250 F) : LCRows F 2 2 5 0 := by
  have n7 := n7_pos250 F hFC h0 h1
  have key : ∀ {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7},
      CaseRes F 2 5 0 {6} {5, 7, 8} (N := N) r → 2 ≤ N → Function.Injective r →
      r 0 = 2 → r 1 = 5 → (∀ i, r i ≠ 0) → LCRows F 2 2 5 0 := fun hc hN hr e0 e1 hn =>
    lcRows_of_caseRes F (f := 2) (g := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {6}) (AN := {0, 1, 3, 4}) (Fr := {5, 7, 8}) (by decide) (by decide) (by decide) h0 h1
      hN hr e0 e1 hn hc
  rcases h with ⟨n5, n8, d1, d2, d3⟩ | ⟨n5, n8, hu⟩ | ⟨n5, n8, hu⟩ | ⟨n5, n8, hu⟩
  · exact key (N := 3) (case250 F {7} (by decide) cyc250_pp
      (Or.inr ⟨by decide, n5⟩) (Or.inl ⟨by decide, n7⟩) (Or.inr ⟨by decide, n8⟩)
      (uni3 _ d1 d2 d3)) (by norm_num) injA2_1 (by decide) (by decide) (by decide)
  · exact key (N := 4) (case250 F {7, 8} (by decide) cyc250_pm
      (Or.inr ⟨by decide, n5⟩) (Or.inl ⟨by decide, n7⟩) (Or.inl ⟨by decide, n8⟩) hu)
      (by norm_num) injA2_3 (by decide) (by decide) (by decide)
  · exact key (N := 4) (case250 F {5, 7} (by decide) cyc250_mp
      (Or.inl ⟨by decide, n5⟩) (Or.inl ⟨by decide, n7⟩) (Or.inr ⟨by decide, n8⟩) hu)
      (by norm_num) injA2_2 (by decide) (by decide) (by decide)
  · exact key (N := 5) (case250 F {5, 7, 8} (by decide) cyc250_mm
      (Or.inl ⟨by decide, n5⟩) (Or.inl ⟨by decide, n7⟩) (Or.inl ⟨by decide, n8⟩) hu)
      (by norm_num) injA2_4 (by decide) (by decide) (by decide)

theorem rupert_f2_250 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1)
    (h : Res250 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_f2_250 F hFC h0 h1 h)

/-! ### Wrappers under `CoreRestDomain` -/

theorem rupert_f4_460_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (h : Res460 F) : IsRupert (univ.image x) :=
  rupert_f4_460 F (Minimality.G13CornerProof.noFC hCR) h0 h1 h

theorem rupert_f2_250_of_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (h0 : 0 < footLam (x 2) (x 5) (x 0)) (h1 : footLam (x 2) (x 5) (x 0) < 1)
    (h : Res250 F) : IsRupert (univ.image x) :=
  rupert_f2_250 F (Minimality.G13CornerProof.noFC hCR) h0 h1 h

end Minimality.Apex0Letters
