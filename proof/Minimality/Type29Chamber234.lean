module

public import Minimality.Type29ChamberBackup

@[expose] public section

/-! The 1456 × 234 five-rim view of the type 29 chamber. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The 1456 × 234 pencil, oriented toward facets 012, 015, and 124. -/
noncomputable def chamber234View (N : NF29 x) : ℝ³ :=
  (N.h2 + N.a2 - 1) • (x 4 - x 1) + N.b2 • (x 5 - x 1)

private def chamber234Rim : ZMod 5 → Fin 7 := ![0, 2, 4, 6, 5]

/-- The 02465 rim and its five front diagonals are shape conditions. -/
def Chamber234Cell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamber234View N
  (∀ i ∈ ({0, 1, 4} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({2, 3, 7, 8} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  FrontOf (x 0) (x 4) (x 2) (x 6) v ∧
  FrontOf (x 0) (x 4) (x 2) (x 5) v ∧
  FrontOf (x 0) (x 6) (x 2) (x 5) v ∧
  FrontOf (x 4) (x 5) (x 0) (x 6) v ∧
  FrontOf (x 4) (x 5) (x 2) (x 6) v

/-- Leading depths measured from vertex 6. -/
noncomputable def chamber234Depth (N : NF29 x) (i : Fin 7) : ℝ :=
  ⟪x i - x 6, chamber234View N⟫

/-- The five possible weak depth cones for the 02465 rim. -/
def Chamber234Failure (N : NF29 x) : Prop :=
  let z := chamber234Depth N
  (z 2 ≤ z 0 ∧ z 2 ≤ z 4 ∧ 0 ≤ z 0 ∧ 0 ≤ z 4) ∨
  (z 2 ≤ z 0 ∧ z 2 ≤ z 4 ∧ z 5 ≤ z 0 ∧ z 5 ≤ z 4) ∨
  (z 2 ≤ z 0 ∧ z 2 ≤ 0 ∧ z 5 ≤ z 0 ∧ z 5 ≤ 0) ∨
  (z 0 ≤ z 4 ∧ z 0 ≤ z 5 ∧ 0 ≤ z 4 ∧ 0 ≤ z 5) ∨
  (z 2 ≤ z 4 ∧ z 2 ≤ z 5 ∧ 0 ≤ z 4 ∧ 0 ≤ z 5)

theorem chamber234_failure_of_not_lexAny (N : NF29 x) (hc : Chamber234Cell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : Chamber234Failure N := by
  let v := chamber234View N
  let F := s0x_fac29 N.facets
  let tilt := x 6 - x 2
  have hv : v ≠ 0 := by
    intro hz
    have hpos : 0 < ⟪F.N 0, v⟫ := hc.1 0 (by decide)
    rw [hz, inner_zero_right] at hpos
    exact (lt_irrefl 0) hpos
  have hz5 : ⟪F.N 5, v⟫ = 0 := by
    dsimp only [v, chamber234View]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 5, ← F.hN 5,
      F.zero 5 4 (by decide), F.zero 5 5 (by decide), F.zero 5 1 (by decide)]
    ring
  have hz6 : ⟪F.N 6, v⟫ = 0 := by
    dsimp only [v, chamber234View]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 6, ← F.hN 6]
    change (N.h2 + N.a2 - 1) * (N.f234.f (x 4) - N.f234.f (x 1)) +
      N.b2 * (N.f234.f (x 5) - N.f234.f (x 1)) = 0
    dsimp only [f234, Face16.ofPoly]
    nf29_simp N
    simp only [det3c, NF29.D]
    ring
  have ht5 : 0 < ⟪F.N 5, tilt⟫ := by
    dsimp only [tilt]
    rw [← F.hN 5, F.zero 5 6 (by decide), zero_sub, neg_pos]
    exact F.neg 5 2 (by decide)
  have ht6 : ⟪F.N 6, tilt⟫ < 0 := by
    dsimp only [tilt]
    rw [← F.hN 6, F.zero 6 2 (by decide), sub_zero]
    exact F.neg 6 6 (by decide)
  have hdepth {i j : Fin 7} (h : ⟪x i, v⟫ ≤ ⟪x j, v⟫) :
      chamber234Depth N i ≤ chamber234Depth N j := by
    simpa only [chamber234Depth, inner_sub_left, sub_le_sub_iff_right] using h
  have hlow {i : Fin 7} (h : ⟪x 6, v⟫ ≤ ⟪x i, v⟫) : 0 ≤ chamber234Depth N i := by
    simpa only [chamber234Depth, inner_sub_left, sub_nonneg] using h
  have hhigh {i : Fin 7} (h : ⟪x i, v⟫ ≤ ⟪x 6, v⟫) : chamber234Depth N i ≤ 0 := by
    simpa only [chamber234Depth, inner_sub_left, sub_nonpos] using h
  by_contra h
  apply hn
  refine lexAny_of_clauses F (by decide) (c := chamber234Rim) (by decide)
    (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8}) (by decide) v tilt 0 ?_ ?_ ?_
  · intro i hi
    by_cases he : i = 5
    · subst i
      exact Or.inr ⟨hz5, Or.inl ht5⟩
    · have hm : i ∈ ({0, 1, 4} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (hc.1 i hm)
  · intro i hi
    by_cases he : i = 6
    · subst i
      exact Or.inr ⟨by rw [hz6, neg_zero], Or.inl (neg_pos.mpr ht6)⟩
    · have hm : i ∈ ({2, 3, 7, 8} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (neg_pos.mpr (hc.2.1 i hm))
  · obtain ⟨_, _, f0123, f0124, f0134, f0234, f1234⟩ := hc
    refine clauses_five (p := fun i => x (chamber234Rim i))
      ?_ (lexClause_of_frontOf hv f0123)
      ?_ (lexClause_of_frontOf hv f0124)
      ?_ (lexClause_of_frontOf hv f0134)
      (lexClause_of_frontOf hv f0234) ?_
      (lexClause_of_frontOf hv f1234) ?_
    all_goals apply lexClause_of_notM
    · intro hm
      exact h (Or.inl ⟨hdepth hm.1, hdepth hm.2.1, hlow hm.2.2.1, hlow hm.2.2.2⟩)
    · intro hm
      exact h (Or.inr (Or.inl ⟨hdepth hm.1, hdepth hm.2.1, hdepth hm.2.2.1, hdepth hm.2.2.2⟩))
    · intro hm
      exact h (Or.inr (Or.inr (Or.inl ⟨hdepth hm.1, hhigh hm.2.1, hdepth hm.2.2.1, hhigh hm.2.2.2⟩)))
    · intro hm
      exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdepth hm.1, hdepth hm.2.1, hlow hm.2.2.1,
        hlow hm.2.2.2⟩))))
    · intro hm
      exact h (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdepth hm.1, hdepth hm.2.1, hlow hm.2.2.1,
        hlow hm.2.2.2⟩))))


/-- Axis 4 coefficient of the 234 view, scaled by s + t − 1. -/
def chamber234Axis4 (N : NF29 x) : ℝ :=
  (1 - N.t) * (1 - N.h2 - N.a2) - N.s * N.b2

theorem chamber234_coordinates (N : NF29 x) :
    S_sp N.s N.t • chamber234View N =
      chamber234Axis4 N • (x 4 - x 6) + N.D234 • (x 5 - x 6) := by
  dsimp only [S_sp, chamber234View, chamber234Axis4, NF29.D234]
  nf29_vec N

/-- On this facing cell, both coordinates of the 234 ray are positive. -/
theorem chamber234Axis4_pos (N : NF29 x) (hc : Chamber234Cell N) :
    0 < chamber234Axis4 N := by
  let F := s0x_fac29 N.facets
  have hneg : ⟪F.N 8, chamber234View N⟫ < 0 := hc.2.1 8 (by decide)
  have hb : ⟪F.N 8, x 4 - x 6⟫ < 0 := by
    rw [← F.hN 8, F.zero 8 6 (by decide), sub_zero]
    exact F.neg 8 4 (by decide)
  have hz : ⟪F.N 8, x 5 - x 6⟫ = 0 := by
    rw [← F.hN 8, F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_self]
  have he := congrArg (fun y : ℝ³ => ⟪F.N 8, y⟫) (chamber234_coordinates N)
  simp only [real_inner_smul_right, inner_add_right, hz, mul_zero, add_zero] at he
  have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr N.hst) hneg
  change S_sp N.s N.t * ⟪F.N 8, chamber234View N⟫ < 0 at hprod
  rw [he] at hprod
  exact (mul_neg_iff.mp hprod).elim And.left (fun h => (not_lt_of_ge hb.le h.2).elim)

/-- The 02465 view implies a uniform transverse bound on every metric failure. -/
theorem chamber234_depth4_nonneg_of_not_lexAny (N : NF29 x) (hc : Chamber234Cell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : 0 ≤ chamber234Depth N 4 := by
  let v := chamber234View N
  let z := chamber234Depth N
  change 0 ≤ z 4
  by_contra! h4
  have he := congrArg (fun y : ℝ³ => ⟪y, v⟫) (chamber234_coordinates N)
  simp only [real_inner_smul_left, inner_add_left] at he
  change S_sp N.s N.t * ⟪v, v⟫ =
    chamber234Axis4 N * z 4 + N.D234 * z 5 at he
  have hD : 0 < N.D234 := N.d234
  have hL := mul_nonneg (sub_pos.mpr N.hst).le (real_inner_self_nonneg (x := v))
  change 0 ≤ S_sp N.s N.t * ⟪v, v⟫ at hL
  have h5 : 0 < z 5 := by
    by_contra! h5
    linarith only [he, hL, mul_neg_of_pos_of_neg (chamber234Axis4_pos N hc) h4,
      mul_nonpos_of_nonneg_of_nonpos hD.le h5]
  have hf := chamber234_failure_of_not_lexAny N hc hn
  change (z 2 ≤ z 0 ∧ z 2 ≤ z 4 ∧ 0 ≤ z 0 ∧ 0 ≤ z 4) ∨
    (z 2 ≤ z 0 ∧ z 2 ≤ z 4 ∧ z 5 ≤ z 0 ∧ z 5 ≤ z 4) ∨
    (z 2 ≤ z 0 ∧ z 2 ≤ 0 ∧ z 5 ≤ z 0 ∧ z 5 ≤ 0) ∨
    (z 0 ≤ z 4 ∧ z 0 ≤ z 5 ∧ 0 ≤ z 4 ∧ 0 ≤ z 5) ∨
    (z 2 ≤ z 4 ∧ z 2 ≤ z 5 ∧ 0 ≤ z 4 ∧ 0 ≤ z 5) at hf
  rcases hf with h | h | h | h | h
  · exact (not_le_of_gt h4) h.2.2.2
  · exact (not_le_of_gt (h4.trans h5)) h.2.2.2
  · exact (not_le_of_gt h5) h.2.2.2
  · exact (not_le_of_gt h4) h.2.2.1
  · exact (not_le_of_gt h4) h.2.2.1

/-- A surviving failure has the constant row bounding the fourth corner depth. -/
theorem chamber234_gram_bound_of_not_lexAny (N : NF29 x) (hc : Chamber234Cell N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ chamber234Axis4 N * ⟪x 4 - x 6, x 4 - x 6⟫ +
      N.D234 * ⟪x 4 - x 6, x 5 - x 6⟫ := by
  have he := congrArg (fun y : ℝ³ => ⟪x 4 - x 6, y⟫) (chamber234_coordinates N)
  simp only [real_inner_smul_right, inner_add_right] at he
  rw [← he]
  exact mul_nonneg (sub_pos.mpr N.hst).le (chamber234_depth4_nonneg_of_not_lexAny N hc hn)

/-- Strictly ordered depths between the outer corner and vertex 2 give a leaf. -/
theorem lexAny_of_chamber234_between (N : NF29 x) (hc : Chamber234Cell N)
    (h0 : min (chamber234Depth N 4) (chamber234Depth N 5) < chamber234Depth N 0)
    (h2 : chamber234Depth N 0 < chamber234Depth N 2) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  rcases chamber234_failure_of_not_lexAny N hc hn with h | h | h | h | h
  · exact (not_le_of_gt h2) h.1
  · exact (not_le_of_gt h2) h.1
  · exact (not_le_of_gt h2) h.1
  · exact (not_le_of_gt h0) (le_min h.1 h.2.1)
  · exact (not_le_of_gt (h0.trans h2)) (le_min h.1 h.2.1)

end Minimality.H29
