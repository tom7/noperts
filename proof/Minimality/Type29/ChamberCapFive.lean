module

public import Minimality.Type29.ChamberFacings

@[expose] public section

/-! The 2364 quadrilateral at the fifth corner edge. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The shape conditions for the 1456 × 356 tilt with rim 2364. -/
def ChamberCapFiveQuad (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  (∀ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
    ⟪F.N 6, v⟫ ≤ 0

private theorem chamberCapFive_front (N : NF29 x)
    (hback : ⟪(s0x_fac29 N.facets).N 6, x 5 - x 6⟫ ≤ 0) :
    FrontOf (x 2) (x 6) (x 3) (x 4) (x 5 - x 6) := by
  let S := S_sp N.s N.t
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  let d := S * N.h2 + p
  let F := s0x_fac29 N.facets
  have hS : 0 < S := sub_pos.mpr N.hst
  have hcoords : S • (x 2 - x 6) =
      p • (x 4 - x 6) + N.D234 • (x 5 - x 6) + (S * N.h2) • (x 3 - x 6) :=
    (nf29_q_coords N).2.2
  have hp : 0 < p := by
    have he := congrArg (fun z : ℝ³ => ⟪F.N 8, z⟫) hcoords
    simp only [inner_add_right, real_inner_smul_right, ← F.hN,
      F.zero 8 3 (by decide), F.zero 8 5 (by decide), F.zero 8 6 (by decide),
      sub_zero, sub_self, mul_zero, add_zero] at he
    have hh := mul_neg_of_pos_of_neg hS (F.neg 8 2 (by decide))
    rw [he] at hh
    exact (mul_neg_iff.mp hh).elim And.left (fun h => (not_lt_of_ge
      (F.neg 8 4 (by decide)).le h.2).elim)
  have hSd : S ≤ d := by
    have he := congrArg (fun z : ℝ³ => ⟪F.N 6, z⟫) hcoords
    simp only [inner_add_right, real_inner_smul_right] at he
    have he' : (d - S) * F.f 6 (x 6) = N.D234 * ⟪F.N 6, x 5 - x 6⟫ := by
      rw [← F.hN 6 (x 2) (x 6), ← F.hN 6 (x 4) (x 6), ← F.hN 6 (x 3) (x 6),
        F.zero 6 2 (by decide), F.zero 6 4 (by decide), F.zero 6 3 (by decide)] at he
      dsimp only [d]
      linarith only [he]
    have hh : N.D234 * ⟪F.N 6, x 5 - x 6⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos N.d234.le hback
    rw [← he'] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonpos_left hh (F.neg 6 6 (by decide)))
  have hd : 0 < d := hS.trans_le hSd
  have hm : S * N.h2 ≤ d := le_add_of_nonneg_right hp.le
  have hscaled : (S / d) • (x 2 - x 6) =
      (p / d) • (x 4 - x 6) + (N.D234 / d) • (x 5 - x 6) +
        (S * N.h2 / d) • (x 3 - x 6) := by
    have hh := congrArg (fun z : ℝ³ => (1 / d) • z) hcoords
    convert hh using 1 <;> module
  have hsum : 1 - S * N.h2 / d = p / d := by
    field_simp [hd.ne']
    simp [d]
  refine ⟨S/d, S*N.h2/d, N.D234/d, (div_pos hS hd).le, (div_le_one hd).2 hSd,
    (div_pos (mul_pos hS N.hh2) hd).le, (div_le_one hd).2 hm, div_pos N.d234 hd, ?_⟩
  calc
    _ = (S/d) • (x 2 - x 6) + x 6 := by module
    _ = _ := by
      rw [hscaled, ← hsum]
      module

/-- The 2364 cell with a lexicographic tilt at supporting facets. -/
def ChamberCapFiveTilt (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  ⟪F.N 6, v⟫ ≤ 0 ∧ ∃ d : ℝ³,
    (∀ i ∈ ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9)), LexPos3 ⟪F.N i, v⟫ ⟪F.N i, d⟫ 0) ∧
    (∀ i ∈ ({6, 7} : Finset (Fin 9)), LexPos3 (-⟪F.N i, v⟫) (-⟪F.N i, d⟫) 0)

theorem ChamberCapFiveQuad.toTilt (N : NF29 x) (hc : ChamberCapFiveQuad N) :
    ChamberCapFiveTilt N := by
  let v := x 5 - x 6
  let tilt := x 6 - x 2
  let F := s0x_fac29 N.facets
  have hz (i : Fin 9) (hi : i = 5 ∨ i = 8) : LexPos3 ⟪F.N i, v⟫ ⟪F.N i, tilt⟫ 0 := by
    have h5 : 5 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have h6 : 6 ∈ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    have h2 : 2 ∉ s0x_S29 i := by rcases hi with rfl | rfl <;> decide
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · change ⟪F.N i, x 5 - x 6⟫ = 0
      rw [← F.hN i, F.zero i 5 h5, F.zero i 6 h6, sub_self]
    · change 0 < ⟪F.N i, x 6 - x 2⟫
      rw [← F.hN i, F.zero i 6 h6, zero_sub, neg_pos]
      exact F.neg i 2 h2
  refine ⟨hc.2, tilt, ?_, ?_⟩
  · intro i hi
    by_cases ht : i = 5 ∨ i = 8
    · exact hz i ht
    · apply Or.inl (hc.1 i ?_)
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · rcases hc.2.eq_or_lt with h | h
      · refine Or.inr ⟨by rw [h, neg_zero], Or.inl ?_⟩
        change 0 < -⟪F.N 6, x 6 - x 2⟫
        rw [← F.hN 6, F.zero 6 2 (by decide), sub_zero, neg_pos]
        exact F.neg 6 6 (by decide)
      · exact Or.inl (neg_pos.mpr h)
    · apply Or.inl
      change 0 < -⟪F.N 7, x 5 - x 6⟫
      rw [← F.hN 7, F.zero 7 6 (by decide), sub_zero, neg_pos]
      exact F.neg 7 5 (by decide)

private def capFiveRim : ZMod 4 → Fin 7 := ![2, 3, 6, 4]

/-- The 2364 tilt can fail only if vertex 2 is at
least as deep as both vertices 3 and 4 on the fifth edge. -/
theorem chamberCapFive_depths_of_not_lexAny (N : NF29 x) (hc : ChamberCapFiveTilt N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := x 5 - x 6
    ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 4, v⟫ ≤ ⟪x 2, v⟫ := by
  let v := x 5 - x 6
  let F := s0x_fac29 N.facets
  have hv : v ≠ 0 := sub_ne_zero.mpr fun hz => absurd (N.inj hz) (by decide)
  obtain ⟨hback, tilt, hup, hdown⟩ := hc
  by_contra h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := capFiveRim) (by decide)
    (U := {0, 1, 2, 3, 4, 5, 8}) (Dn := {6, 7}) (by decide) v tilt 0
    (fun i hi => ?_) (fun i hi => ?_) ?_
  · simpa only [inner_zero_right] using hup i hi
  · simpa only [inner_zero_right, neg_zero] using hdown i hi
  · refine clauses_four (p := fun i => x (capFiveRim i)) (lexClause_of_notM ?_)
      (lexClause_of_frontOf hv (chamberCapFive_front N hback))
    exact fun hh => h ⟨hh.1, hh.2.2.1⟩

end Minimality.H29

end
