module

public import Minimality.Type29.ChamberQuartet

@[expose] public section

/-! A five-rim bridge for the 012 × 1456 view on the other side of the handover. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private def chamberQFiveRim : ZMod 5 → Fin 7 := ![1, 2, 3, 6, 5]

/-- The 1,2,3,6,5 rim of the 012 × 1456 view, with the five front
diagonals. The first alternating quartet allows either front diagonal. -/
def ChamberQFiveCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  (∀ i ∈ ({1, 2, 3, 8} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  ChamberQuartet1236 N ∧
  FrontOf (x 2) (x 5) (x 1) (x 3) v ∧
  FrontOf (x 2) (x 5) (x 1) (x 6) v ∧
  FrontOf (x 3) (x 5) (x 1) (x 6) v ∧
  FrontOf (x 3) (x 5) (x 2) (x 6) v

private theorem chamberQFive_of_clauses (N : NF29 x) (hc : ChamberQFiveCell N)
    (tilt : ℝ³)
    (htilt0 : 0 < ⟪(s0x_fac29 N.facets).N 0, tilt⟫)
    (htilt5 : ⟪(s0x_fac29 N.facets).N 5, tilt⟫ < 0)
    (h : ∀ (B : ZMod 5) (b c d : ℕ), 0 < b → b < c → c < d → d < 5 →
      LexClause (x (chamberQFiveRim (B + b))) (x (chamberQFiveRim (B + d)))
        (x (chamberQFiveRim B)) (x (chamberQFiveRim (B + c))) (chamberQView N) tilt 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  have hf (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S29 i) (hk : k ∈ s0x_S29 i) :
      ⟪F.N i, x j - x k⟫ = 0 := by
    rw [← F.hN i, F.zero i j hj, F.zero i k hk, sub_self]
  have hz0 : ⟪F.N 0, v⟫ = 0 := by
    dsimp only [v, chamberQView]
    rw [inner_neg_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hf 0 2 1 (by decide) (by decide), hf 0 0 1 (by decide) (by decide)]
    ring
  have hz5 : ⟪F.N 5, v⟫ = 0 := by
    dsimp only [v, chamberQView]
    rw [crossingDirection015023 N, inner_neg_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right,
      hf 5 4 1 (by decide) (by decide), hf 5 5 1 (by decide) (by decide)]
    ring
  refine lexAny_of_clauses F (by decide) (c := chamberQFiveRim) (by decide)
    (U := {0, 1, 2, 3, 8}) (Dn := {4, 5, 6, 7}) (by decide) v tilt 0 ?_ ?_ ?_
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      exact Or.inr ⟨hz0, Or.inl htilt0⟩
    · have hm : i ∈ ({1, 2, 3, 8} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (hc.1 i hm)
  · intro i hi
    by_cases h5 : i = 5
    · subst i
      exact Or.inr ⟨by rw [hz5, neg_zero], Or.inl (neg_pos.mpr htilt5)⟩
    · have hm : i ∈ ({4, 6, 7} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (neg_pos.mpr (hc.2.1 i hm))
  · exact h

/-- If vertex 5 is above the apex depth and vertex 3 is below it, every
possible five-rim failure requires both the 2−3 and 5−1 rows. -/
theorem chamberQFive_rows_of_lexDepth (N : NF29 x) (hc : ChamberQFiveCell N)
    (tilt : ℝ³)
    (htilt0 : 0 < ⟪(s0x_fac29 N.facets).N 0, tilt⟫)
    (htilt5 : ⟪(s0x_fac29 N.facets).N 5, tilt⟫ < 0)
    (h5 : 0 < ⟪chamberQView N, x 5 - x 6⟫)
    (h3 : LexLt3 (⟪x 3, chamberQView N⟫, ⟪x 3, tilt⟫, 0)
      (⟪x 6, chamberQView N⟫, ⟪x 6, tilt⟫, 0))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ ⟪chamberQView N, x 2 - x 3⟫ ∧
    0 ≤ ⟪chamberQView N, x 5 - x 1⟫ := by
  let v := chamberQView N
  have hv : v ≠ 0 := by
    intro he
    have hp : 0 < ⟪(s0x_fac29 N.facets).N 1, v⟫ := hc.1 1 (by decide)
    rw [he, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  have hP : ⟪x 6, v⟫ < ⟪x 5, v⟫ := by
    rw [← real_inner_comm, inner_sub_left, sub_pos] at h5
    exact h5
  have hM : ⟪x 3, v⟫ ≤ ⟪x 6, v⟫ := by
    rcases h3 with h | ⟨h, _⟩
    · exact (sub_pos.mp h).le
    · exact le_of_eq (sub_eq_zero.mp h).symm
  have hlex : LexLt3 (⟪x 3, v⟫, ⟪x 3, tilt⟫, ⟪x 3, (0 : ℝ³)⟫)
      (⟪x 6, v⟫, ⟪x 6, tilt⟫, ⟪x 6, (0 : ℝ³)⟫) := by
    simpa only [inner_zero_right] using h3
  by_contra hnrows
  push Not at hnrows
  have hbad : ⟪x 2, v⟫ < ⟪x 3, v⟫ ∨ ⟪x 5, v⟫ < ⟪x 1, v⟫ := by
    by_cases h : 0 ≤ ⟪v, x 2 - x 3⟫
    · have h' := hnrows h
      rw [← real_inner_comm, inner_sub_left, sub_neg] at h'
      exact Or.inr h'
    · have h' := lt_of_not_ge h
      rw [← real_inner_comm, inner_sub_left, sub_neg] at h'
      exact Or.inl h'
  apply hn
  apply chamberQFive_of_clauses N hc tilt htilt0 htilt5
  · obtain ⟨hfacing, hdown, f0123, f0124, f0134, f0234, f1234⟩ := hc
    refine clauses_five (p := fun i => x (chamberQFiveRim i)) ?_ ?_
      (lexClause_of_frontOf hv f0124) ?_ (lexClause_of_frontOf hv f0134) ?_
      (lexClause_of_frontOf hv f0234) ?_ (lexClause_of_frontOf hv f1234) ?_
    · rcases f0123 with (h | h) | h
      · exact lexClause_of_frontOf hv h
      · exact Or.inr (Or.inr (Or.inr hlex))
      · exact (h tilt 0).1
    · rcases f0123 with (h | h) | h
      · apply lexClause_of_notM
        intro hm
        rcases hbad with hb | hb
        · exact (not_lt_of_ge hm.2.2.1) hb
        · exact (not_lt_of_ge hm.2.1) (hP.trans hb)
      · exact lexClause_of_frontOf hv h
      · exact (h tilt 0).2
    · apply lexClause_of_notM
      intro hm
      rcases hbad with hb | hb
      · exact (not_lt_of_ge hm.2.2.1) hb
      · exact (not_lt_of_ge hm.2.1) hb
    · apply lexClause_of_notM
      intro hm
      rcases hbad with hb | hb
      · exact (not_lt_of_ge hm.2.2.1) (hb.trans_le hM)
      · exact (not_lt_of_ge hm.2.1) hb
    · exact Or.inr (Or.inr (Or.inl hlex))
    · exact Or.inr (Or.inr (Or.inl hlex))

private theorem chamberQFive_tilt_signs (N : NF29 x) :
    0 < ⟪(s0x_fac29 N.facets).N 0, x 2 - x 5⟫ ∧
      ⟪(s0x_fac29 N.facets).N 5, x 2 - x 5⟫ < 0 := by
  let F := s0x_fac29 N.facets
  let tilt := x 2 - x 5
  have htilt0 : 0 < ⟪F.N 0, tilt⟫ := by
    change 0 < ⟪F.N 0, x 2 - x 5⟫
    rw [← F.hN 0, F.zero 0 2 (by decide), zero_sub, neg_pos]
    exact F.neg 0 5 (by decide)
  have htilt5 : ⟪F.N 5, tilt⟫ < 0 := by
    change ⟪F.N 5, x 2 - x 5⟫ < 0
    rw [← F.hN 5, F.zero 5 5 (by decide), sub_zero]
    exact F.neg 5 2 (by decide)
  exact ⟨htilt0, htilt5⟩

/-- The leading-depth version uses the standard tilt toward 012 and away from 1456. -/
theorem chamberQFive_rows_of_not_lexAny (N : NF29 x) (hc : ChamberQFiveCell N)
    (h5 : 0 < ⟪chamberQView N, x 5 - x 6⟫)
    (h3 : ⟪chamberQView N, x 3 - x 6⟫ < 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ ⟪chamberQView N, x 2 - x 3⟫ ∧
    0 ≤ ⟪chamberQView N, x 5 - x 1⟫ := by
  let tilt := x 2 - x 5
  obtain ⟨htilt0, htilt5⟩ := chamberQFive_tilt_signs N
  apply chamberQFive_rows_of_lexDepth N hc tilt htilt0 htilt5 h5 _ hn
  apply Or.inl
  change 0 < ⟪x 6, chamberQView N⟫ - ⟪x 3, chamberQView N⟫
  rw [← real_inner_comm, inner_sub_left, sub_neg] at h3
  exact sub_pos.mpr h3

/-- At the axial tie, an increasing 2−1 depth and a decreasing 5−1
depth suffice on the 12365 rim. -/
theorem lexAny_of_chamberQFive_tie51 (N : NF29 x) (hc : ChamberQFiveCell N)
    (h56 : 0 < ⟪chamberQView N, x 5 - x 6⟫)
    (h21 : 0 < ⟪chamberQView N, x 2 - x 1⟫)
    (h36 : ⟪chamberQView N, x 3 - x 6⟫ = 0)
    (h51 : ⟪chamberQView N, x 5 - x 1⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  let v := chamberQView N
  have hv : v ≠ 0 := by
    intro he
    change 0 < ⟪v, x 5 - x 6⟫ at h56
    rw [he, inner_zero_left] at h56
    exact (lt_irrefl 0) h56
  rw [← real_inner_comm, inner_sub_left, sub_pos] at h56 h21
  rw [← real_inner_comm, inner_sub_left, sub_eq_zero] at h36
  rw [← real_inner_comm, inner_sub_left, sub_neg] at h51
  have h61 := h56.trans h51
  have h31 : ⟪x 3, v⟫ < ⟪x 1, v⟫ := h36.trans_lt h61
  have h32 : ⟪x 3, v⟫ < ⟪x 2, v⟫ := h31.trans h21
  obtain ⟨htilt0, htilt5⟩ := chamberQFive_tilt_signs N
  apply chamberQFive_of_clauses N hc (x 2 - x 5) htilt0 htilt5
  obtain ⟨_, _, f0123, f0124, f0134, f0234, f1234⟩ := hc
  refine clauses_five (p := fun i => x (chamberQFiveRim i)) ?_ ?_
    (lexClause_of_frontOf hv f0124) ?_ (lexClause_of_frontOf hv f0134) ?_
    (lexClause_of_frontOf hv f0234) ?_ (lexClause_of_frontOf hv f1234) ?_
  · rcases f0123 with (h | h) | h
    · exact lexClause_of_frontOf hv h
    · apply lexClause_of_notM
      intro hm
      exact (not_lt_of_ge hm.1) h21
    · exact (h (x 2 - x 5) 0).1
  · rcases f0123 with (h | h) | h
    · apply lexClause_of_notM
      intro hm
      exact (not_lt_of_ge hm.2.1) h61
    · exact lexClause_of_frontOf hv h
    · exact (h (x 2 - x 5) 0).2
  · apply lexClause_of_notM
    intro hm
    exact (not_lt_of_ge hm.2.1) h51
  · apply lexClause_of_notM
    intro hm
    exact (not_lt_of_ge hm.2.1) h51
  · apply lexClause_of_notM
    intro hm
    exact (not_lt_of_ge hm.1) h31
  · apply lexClause_of_notM
    intro hm
    exact (not_lt_of_ge hm.1) h32

end Minimality.H29
