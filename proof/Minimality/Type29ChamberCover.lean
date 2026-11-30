module

public import Minimality.Type29ProjectedFailure

@[expose] public section

/-! A two-view cover of a subregion of the 015 × 023 chamber. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
open Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The oriented 012 × 1456 direction opposite to the first view's crossed-bounds direction. -/
noncomputable def chamberQView (N : NF29 x) : ℝ³ :=
  -(N.h0 • (x 2 - x 1) - N.h2 • (x 0 - x 1))

private def chamberQRim : ZMod 4 → Fin 7 := ![1, 2, 3, 5]

/-- The four-rim chamber of 012 × 1456 used in the handover. -/
def ChamberQCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  (∀ i ∈ ({1, 2, 3} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6, 7, 8} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  FrontOf (x 2) (x 5) (x 1) (x 3) v

/-- The four-rim chamber including the wall of facet 356. The tilt
towards vertex 2 already puts facet 356 on the negative side. -/
def ChamberQWeakCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  (∀ i ∈ ({1, 2, 3} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  ⟪F.N 8, v⟫ ≤ 0 ∧ FrontOf (x 2) (x 5) (x 1) (x 3) v

theorem chamberQ_weak_rows_of_not_lexAny (N : NF29 x) (hc : ChamberQWeakCell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := chamberQView N
    ⟪x 1, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫ ∧
      ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 5, v⟫ := by
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  let tilt := x 2 - x 5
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
  have htilt0 : 0 < ⟪F.N 0, tilt⟫ := by
    change 0 < ⟪F.N 0, x 2 - x 5⟫
    rw [← F.hN 0, F.zero 0 2 (by decide), zero_sub, neg_pos]
    exact F.neg 0 5 (by decide)
  have htilt5 : ⟪F.N 5, tilt⟫ < 0 := by
    change ⟪F.N 5, x 2 - x 5⟫ < 0
    rw [← F.hN 5, F.zero 5 5 (by decide), sub_zero]
    exact F.neg 5 2 (by decide)
  have hv : v ≠ 0 := by
    intro he
    have hp : 0 < ⟪F.N 1, v⟫ := hc.1 1 (by decide)
    rw [he, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  by_contra h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := chamberQRim) (by decide)
    (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8}) (by decide) v tilt 0 ?_ ?_ ?_
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      exact Or.inr ⟨hz0, Or.inl htilt0⟩
    · have hm : i ∈ ({1, 2, 3} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (hc.1 i hm)
  · intro i hi
    by_cases h5 : i = 5
    · subst i
      exact Or.inr ⟨by rw [hz5, neg_zero], Or.inl (neg_pos.mpr htilt5)⟩
    · by_cases h8 : i = 8
      · subst i
        rcases lt_or_eq_of_le hc.2.2.1 with hl | he
        · exact Or.inl (neg_pos.mpr hl)
        · have htilt8 : ⟪F.N 8, tilt⟫ < 0 := by
            change ⟪F.N 8, x 2 - x 5⟫ < 0
            rw [← F.hN 8, F.zero 8 5 (by decide), sub_zero]
            exact F.neg 8 2 (by decide)
          exact Or.inr ⟨by rw [he, neg_zero], Or.inl (neg_pos.mpr htilt8)⟩
      · have hm : i ∈ ({4, 6, 7} : Finset (Fin 9)) := by
          simp only [mem_insert, mem_singleton] at hi ⊢
          tauto
        exact Or.inl (neg_pos.mpr (hc.2.1 i hm))
  · exact clauses_four (p := fun i => x (chamberQRim i)) (lexClause_of_frontOf hv hc.2.2.2)
      (lexClause_of_notM h)

theorem chamberQ_rows_of_not_lexAny (N : NF29 x) (hc : ChamberQCell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let v := chamberQView N
    ⟪x 1, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫ ∧
      ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 5, v⟫ :=
  chamberQ_weak_rows_of_not_lexAny N
    ⟨hc.1, fun i hi => hc.2.1 i (by
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto), (hc.2.1 8 (by decide)).le, hc.2.2⟩ hn

theorem chamberQ_row_of_not_lexAny (N : NF29 x) (hc : ChamberQCell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ ⟪chamberQView N, x 2 - x 3⟫ := by
  rw [← real_inner_comm, inner_sub_left, sub_nonneg]
  exact (chamberQ_rows_of_not_lexAny N hc hn).2.2.1

/-- Remove the axial component of the 015 × 023 direction using the 2−3 row.
The coefficient is positive when h₂ > 1 on the first chamber. -/
noncomputable def chamberTransverse (N : NF29 x) : ℝ³ :=
  N.u015_023 x - (-(N.h0 * N.dG) / (N.h2 - 1)) • (x 2 - x 3)

/-- The metric wedge where the handover covers the chamber. It tests only
the transverse block once the shape coefficients are fixed. -/
def ChamberHandover (N : NF29 x) : Prop :=
  let b := x 4 - x 6
  let c := x 5 - x 6
  let v := chamberQView N
  1 < N.h2 ∧ N.h0 ≤ N.h2 ∧ ChamberQCell N ∧
    (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ chamberTransverse N = s • b + t • c) ∧
    0 ≤ ⟪v, b⟫ ∧ 0 ≤ ⟪v, c⟫ ∧ (0 < ⟪v, b⟫ ∨ 0 < ⟪v, c⟫)

/-- Two-view cover. The crossed-bounds row from 015 × 023 and row 2−3
from 012 × 1456 point in opposite directions after axial cancellation. -/
theorem lexAny_of_chamberHandover (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h : ChamberHandover N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨h21, h02, hcell, ⟨s, t, hs, ht, hw⟩, hb, hcc, hstrict⟩ := h
  by_contra hn
  let v := chamberQView N
  let e := -(N.h0 * N.dG) / (N.h2 - 1)
  have he : 0 < e := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg N.hh0 hc.1)) (sub_pos.mpr h21)
  have hband : ProjectedFailure015023 N :=
    (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
      failureRows015023_of_not_lexAny N hc hf hn⟩
  have h0 : ⟪v, N.u015_023 x⟫ ≤ 0 := by
    unfold v chamberQView
    rw [inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hband h02
  have h1 : 0 ≤ ⟪v, x 2 - x 3⟫ := chamberQ_row_of_not_lexAny N hcell hn
  have hnw : ⟪v, chamberTransverse N⟫ ≤ 0 := by
    change ⟪v, N.u015_023 x - e • (x 2 - x 3)⟫ ≤ 0
    rw [inner_sub_right, real_inner_smul_right]
    linarith only [h0, mul_nonneg he.le h1]
  rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hnw
  apply not_lt_of_ge hnw
  rcases hstrict with hbs | hcs
  · exact add_pos_of_pos_of_nonneg (mul_pos hs hbs) (mul_nonneg ht.le hcc)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le hb) (mul_pos ht hcs)

/-- In particular the wedge test is automatic on the transverse right-angle
wall when the Q direction has positive corner-plane coordinates. -/
theorem chamberHandover_of_transverse_right (N : NF29 x)
    (h21 : 1 < N.h2) (h02 : N.h0 ≤ N.h2) (hcell : ChamberQCell N)
    (hw : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ chamberTransverse N = s • (x 4 - x 6) + t • (x 5 - x 6))
    (hv : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ chamberQView N = s • (x 4 - x 6) + t • (x 5 - x 6))
    (h45 : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) : ChamberHandover N := by
  obtain ⟨s, t, hs, ht, he⟩ := hv
  have h4 : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h => absurd (N.inj h) (by decide)))
  have h5 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h => absurd (N.inj h) (by decide)))
  have h54 : ⟪x 5 - x 6, x 4 - x 6⟫ = 0 := by rwa [real_inner_comm]
  have hb : 0 < ⟪chamberQView N, x 4 - x 6⟫ := by
    simp only [he, inner_add_left, real_inner_smul_left, h54, mul_zero, add_zero]
    exact mul_pos hs h4
  have hc : 0 < ⟪chamberQView N, x 5 - x 6⟫ := by
    simp only [he, inner_add_left, real_inner_smul_left, h45, mul_zero, zero_add]
    exact mul_pos ht h5
  exact ⟨h21, h02, hcell, hw, hb.le, hc.le, Or.inl hb⟩

/-- Residue after excluding the two-view handover subregion. -/
def Hole29R13 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R12 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ¬ ChamberHandover N)

/-- After the wedge is closed, on the common shape subregion exactly one of
the two transverse edge depths is negative. -/
theorem chamber_residual_sectors (N : NF29 x) (h : Hole29R13 x N)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h21 : 1 < N.h2) (h02 : N.h0 ≤ N.h2) (hcell : ChamberQCell N)
    (hw : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ chamberTransverse N = s • (x 4 - x 6) + t • (x 5 - x 6))
    (hv : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ chamberQView N = s • (x 4 - x 6) + t • (x 5 - x 6)) :
    let A := ⟪chamberQView N, x 4 - x 6⟫
    let B := ⟪chamberQView N, x 5 - x 6⟫
    (A < 0 ∧ 0 < B) ∨ (0 < A ∧ B < 0) := by
  let v := chamberQView N
  let A := ⟪v, x 4 - x 6⟫
  let B := ⟪v, x 5 - x 6⟫
  change (A < 0 ∧ 0 < B) ∨ (0 < A ∧ B < 0)
  have hnonzero : v ≠ 0 := by
    intro he
    have hp : 0 < ⟪(s0x_fac29 N.facets).N 1, v⟫ := hcell.1 1 (by decide)
    rw [he, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  obtain ⟨s, t, hs, ht, hcoord⟩ := hv
  have hsum : 0 < s * A + t * B := by
    have hp := real_inner_self_pos.mpr hnonzero
    have he : ⟪v, v⟫ = s * A + t * B := by
      change ⟪v, v⟫ = s * ⟪v, x 4 - x 6⟫ + t * ⟪v, x 5 - x 6⟫
      calc
        ⟪v, v⟫ = ⟪v, s • (x 4 - x 6) + t • (x 5 - x 6)⟫ :=
          congrArg (fun z : ℝ³ => ⟪v, z⟫) hcoord
        _ = _ := by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rwa [he] at hp
  have hone : 0 < A ∨ 0 < B := by
    by_contra hbad
    exact (not_lt_of_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt (fun ha => hbad (Or.inl ha))))
      (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt (fun hb => hbad (Or.inr hb)))))) hsum
  have hnot (ha : 0 ≤ A) (hb : 0 ≤ B) : False :=
    h.2 hc hf ⟨h21, h02, hcell, hw, ha, hb, hone⟩
  rcases hone with ha | hb
  · exact Or.inr ⟨ha, lt_of_not_ge (hnot ha.le)⟩
  · exact Or.inl ⟨lt_of_not_ge (fun ha => hnot ha hb.le), hb⟩

theorem type29_rupert_or_holeR13 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R13 x N :=
  (type29_rupert_or_holeR12 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf hw =>
    (hole29_of_hole29R7 h.1.1).2.2.2.2.2.1 (lexAny_of_chamberHandover N hc hf hw)⟩)

end Minimality.H29
