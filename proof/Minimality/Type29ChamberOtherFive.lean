module

public import Minimality.Type29ChamberMixed

@[expose] public section

/-! The second five-rim tilt of 012 × 1456 reduces the positive axial sector. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.LexCell Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private def chamberQOtherRim : ZMod 5 → Fin 7 := ![1, 2, 3, 6, 4]

/-- The 1,2,3,6,4 rim of the 012 × 1456 view, with the five front
diagonals. The first alternating quartet also permits a coplanar crossing. -/
def ChamberQOtherCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  (∀ i ∈ ({1, 2, 3, 8} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  ChamberQuartet1236 N ∧
  FrontOf (x 1) (x 3) (x 2) (x 4) v ∧
  FrontOf (x 1) (x 6) (x 2) (x 4) v ∧
  FrontOf (x 1) (x 6) (x 3) (x 4) v ∧
  FrontOf (x 2) (x 6) (x 3) (x 4) v

private theorem chamberQOther_of_clauses (N : NF29 x) (hc : ChamberQOtherCell N)
    (tilt : ℝ³)
    (htilt0 : 0 < ⟪(s0x_fac29 N.facets).N 0, tilt⟫)
    (htilt5 : 0 < ⟪(s0x_fac29 N.facets).N 5, tilt⟫)
    (h : ∀ (B : ZMod 5) (b c d : ℕ), 0 < b → b < c → c < d → d < 5 →
      LexClause (x (chamberQOtherRim (B + b))) (x (chamberQOtherRim (B + d)))
        (x (chamberQOtherRim B)) (x (chamberQOtherRim (B + c))) (chamberQView N) tilt 0) :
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
  refine lexAny_of_clauses F (by decide) (c := chamberQOtherRim) (by decide)
    (U := {0, 1, 2, 3, 5, 8}) (Dn := {4, 6, 7}) (by decide) v tilt 0 ?_ ?_ ?_
  · intro i hi
    by_cases h : i = 0 ∨ i = 5
    · rcases h with rfl | rfl
      · exact Or.inr ⟨hz0, Or.inl (htilt0)⟩
      · exact Or.inr ⟨hz5, Or.inl (htilt5)⟩
    · have hm : i ∈ ({1, 2, 3, 8} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (hc.1 i hm)
  · intro i hi
    exact Or.inl (neg_pos.mpr (hc.2.1 i hi))
  · exact h

/-- If both indicated depth pairs increase, the second tilt is a lex leaf. -/
private theorem lexAny_of_chamberQOther_cases (N : NF29 x) (hc : ChamberQOtherCell N)
    (tilt : ℝ³)
    (htilt0 : 0 < ⟪(s0x_fac29 N.facets).N 0, tilt⟫)
    (htilt5 : 0 < ⟪(s0x_fac29 N.facets).N 5, tilt⟫)
    (h21 : 0 < ⟪chamberQView N, x 2 - x 1⟫)
    (hcase : LexLt3 (⟪x 6, chamberQView N⟫, ⟪x 6, tilt⟫, 0)
      (⟪x 3, chamberQView N⟫, ⟪x 3, tilt⟫, 0) ∨
        ⟪x 2, chamberQView N⟫ < ⟪x 3, chamberQView N⟫) : LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  have hv : v ≠ 0 := by
    intro he
    have hp : 0 < ⟪F.N 1, v⟫ := hc.1 1 (by decide)
    rw [he, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  rw [← real_inner_comm, inner_sub_left, sub_pos] at h21
  have hcase' : LexLt3 (⟪x 6, v⟫, ⟪x 6, tilt⟫, ⟪x 6, (0 : ℝ³)⟫)
      (⟪x 3, v⟫, ⟪x 3, tilt⟫, ⟪x 3, (0 : ℝ³)⟫) ∨ ⟪x 2, v⟫ < ⟪x 3, v⟫ := by
    simpa only [inner_zero_right] using hcase
  apply chamberQOther_of_clauses N hc tilt htilt0 htilt5
  obtain ⟨_, _, f0123, f0124, f0134, f0234, f1234⟩ := hc
  refine clauses_five (p := fun i => x (chamberQOtherRim i)) ?_ ?_
    ?_ (lexClause_of_frontOf hv f0124) ?_ (lexClause_of_frontOf hv f0134)
    ?_ (lexClause_of_frontOf hv f0234) ?_ (lexClause_of_frontOf hv f1234)
  · rcases f0123 with (h | h) | h
    · exact lexClause_of_frontOf hv h
    · apply lexClause_of_notM
      intro hm
      exact (not_lt_of_ge hm.1) h21
    · exact (h tilt 0).1
  · rcases f0123 with (h | h) | h
    · rcases hcase' with hlex | h23
      · exact Or.inr (Or.inr (Or.inr hlex))
      · apply lexClause_of_notM
        intro hm
        exact (not_lt_of_ge hm.2.2.1) h23
    · exact lexClause_of_frontOf hv h
    · exact (h tilt 0).2
  · apply lexClause_of_notM
    intro hm
    exact (not_lt_of_ge hm.1) h21
  · apply lexClause_of_notM
    intro hm
    exact (not_lt_of_ge hm.1) h21
  · rcases hcase' with hlex | h23
    · exact Or.inr (Or.inl hlex)
    · apply lexClause_of_notM
      intro hm
      exact (not_lt_of_ge hm.1) (h21.trans h23)
  · rcases hcase' with hlex | h23
    · exact Or.inr (Or.inl hlex)
    · apply lexClause_of_notM
      intro hm
      exact (not_lt_of_ge hm.1) h23

/-- If the two comparison rows increase at the indicated levels, the
12364 tilt gives a lex leaf. -/
theorem lexAny_of_chamberQOther_lexDepth (N : NF29 x) (hc : ChamberQOtherCell N)
    (tilt : ℝ³)
    (htilt0 : 0 < ⟪(s0x_fac29 N.facets).N 0, tilt⟫)
    (htilt5 : 0 < ⟪(s0x_fac29 N.facets).N 5, tilt⟫)
    (h21 : 0 < ⟪chamberQView N, x 2 - x 1⟫)
    (h36 : LexLt3 (⟪x 6, chamberQView N⟫, ⟪x 6, tilt⟫, 0)
      (⟪x 3, chamberQView N⟫, ⟪x 3, tilt⟫, 0)) : LexAny29 (s0x_fac29 N.facets) :=
  lexAny_of_chamberQOther_cases N hc tilt htilt0 htilt5 h21 (Or.inl h36)

private theorem chamberQOther_tilt_signs (N : NF29 x) :
    0 < ⟪(s0x_fac29 N.facets).N 0, x 1 - x 3⟫ ∧
    0 < ⟪(s0x_fac29 N.facets).N 5, x 1 - x 3⟫ := by
  let F := s0x_fac29 N.facets
  let tilt := x 1 - x 3
  have htilt (i : Fin 9) (h : i = 0 ∨ i = 5) : 0 < ⟪F.N i, tilt⟫ := by
    change 0 < ⟪F.N i, x 1 - x 3⟫
    rcases h with rfl | rfl
    · rw [← F.hN 0, F.zero 0 1 (by decide), zero_sub, neg_pos]
      exact F.neg 0 3 (by decide)
    · rw [← F.hN 5, F.zero 5 1 (by decide), zero_sub, neg_pos]
      exact F.neg 5 3 (by decide)
  exact ⟨htilt 0 (Or.inl rfl), htilt 5 (Or.inr rfl)⟩

/-- The leading-depth case uses the standard tilt toward both facets. -/
theorem lexAny_of_chamberQOther_depths (N : NF29 x) (hc : ChamberQOtherCell N)
    (h21 : 0 < ⟪chamberQView N, x 2 - x 1⟫)
    (h36 : 0 < ⟪chamberQView N, x 3 - x 6⟫) : LexAny29 (s0x_fac29 N.facets) := by
  let tilt := x 1 - x 3
  obtain ⟨htilt0, htilt5⟩ := chamberQOther_tilt_signs N
  apply lexAny_of_chamberQOther_lexDepth N hc tilt htilt0 htilt5 h21
  apply Or.inl
  change 0 < ⟪x 3, chamberQView N⟫ - ⟪x 6, chamberQView N⟫
  rwa [← real_inner_comm, inner_sub_left] at h36

/-- If vertex 2 lies strictly between 1 and 3 in depth, the 12364
rim gives a leaf even if the axial pair is tied. -/
theorem lexAny_of_chamberQOther_between (N : NF29 x) (hc : ChamberQOtherCell N)
    (h21 : 0 < ⟪chamberQView N, x 2 - x 1⟫)
    (h23 : ⟪chamberQView N, x 2 - x 3⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨h0, h5⟩ := chamberQOther_tilt_signs N
  apply lexAny_of_chamberQOther_cases N hc (x 1 - x 3) h0 h5 h21
  right
  rwa [← real_inner_comm, inner_sub_left, sub_neg] at h23

/-- The 12364 tilt succeeds when 2 and 1 lie below vertex 4 in depth,
with vertex 4 below 6 and the axial pair weakly increasing. -/
theorem lexAny_of_chamberQOther_low21 (N : NF29 x) (hc : ChamberQOtherCell N)
    (h21 : ⟪chamberQView N, x 2 - x 1⟫ ≤ 0)
    (h14 : ⟪chamberQView N, x 1 - x 4⟫ < 0)
    (h46 : ⟪chamberQView N, x 4 - x 6⟫ < 0)
    (h36 : 0 ≤ ⟪chamberQView N, x 3 - x 6⟫) : LexAny29 (s0x_fac29 N.facets) := by
  let v := chamberQView N
  have hv : v ≠ 0 := by
    intro hz
    change ⟪v, x 4 - x 6⟫ < 0 at h46
    rw [hz, inner_zero_left] at h46
    exact (lt_irrefl 0) h46
  rw [← real_inner_comm, inner_sub_left, sub_nonpos] at h21
  rw [← real_inner_comm, inner_sub_left, sub_neg] at h14 h46
  rw [← real_inner_comm, inner_sub_left, sub_nonneg] at h36
  have h16 := h14.trans h46
  have h13 := h16.trans_le h36
  have h23 := h21.trans_lt h13
  obtain ⟨h0, h5⟩ := chamberQOther_tilt_signs N
  apply chamberQOther_of_clauses N hc (x 1 - x 3) h0 h5
  obtain ⟨_, _, f0123, f0124, f0134, f0234, f1234⟩ := hc
  refine clauses_five (p := fun i => x (chamberQOtherRim i)) ?_ ?_
    ?_ (lexClause_of_frontOf hv f0124) ?_ (lexClause_of_frontOf hv f0134)
    ?_ (lexClause_of_frontOf hv f0234) ?_ (lexClause_of_frontOf hv f1234)
  · rcases f0123 with (h | h) | h
    · exact lexClause_of_frontOf hv h
    · exact lexClause_of_notM fun hm => (not_lt_of_ge hm.2.2.1) h16
    · exact (h (x 1 - x 3) 0).1
  · rcases f0123 with (h | h) | h
    · exact lexClause_of_notM fun hm => (not_lt_of_ge hm.2.2.1) h23
    · exact lexClause_of_frontOf hv h
    · exact (h (x 1 - x 3) 0).2
  · exact lexClause_of_notM fun hm => (not_lt_of_ge hm.2.2.1) h14
  · exact lexClause_of_notM fun hm => (not_lt_of_ge hm.2.2.1) h14
  · exact lexClause_of_notM fun hm => (not_lt_of_ge hm.1) h13
  · exact lexClause_of_notM fun hm => (not_lt_of_ge hm.1) h23

/-- The mixed ray has negative depth on the fourth corner edge. -/
theorem chamberQ_depth4_neg_of_mixed (N : NF29 x) (hOB : OB6 x)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 ≤ chamberQAxis5 N) :
    ⟪chamberQView N, x 4 - x 6⟫ < 0 := by
  have he := congrArg (fun z : ℝ³ => ⟪z, x 4 - x 6⟫) (chamberQ_scaled_coordinates N)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (x 4 - x 6) (x 5 - x 6)] at he
  have h44 : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun he => absurd (N.inj he) (by decide)))
  have hm : S_sp N.s N.t * ⟪chamberQView N, x 4 - x 6⟫ < 0 := by
    rw [he]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h4 h44) (mul_nonpos_of_nonneg_of_nonpos h5 hOB.2.2)
  by_contra hn
  exact (not_lt_of_ge (mul_nonneg (sub_pos.mpr N.hst).le (le_of_not_gt hn))) hm

/-- The signs of the two transverse coefficients of the 2−1 edge. -/
def ChamberEdge21Signs (N : NF29 x) : Prop :=
  P2_sp N.a2 N.b2 N.h2 N.s N.t ≤ N.s ∧ N.t ≤ D234_sp N.a2 N.b2 N.h2 N.s N.t

/-- The explicit corner-frame coefficients of edge 2−1. -/
theorem chamber_edge21_scaled (N : NF29 x) :
    S_sp N.s N.t • (x 2 - x 1) =
      (P2_sp N.a2 N.b2 N.h2 N.s N.t - N.s) • (x 4 - x 6) +
      (D234_sp N.a2 N.b2 N.h2 N.s N.t - N.t) • (x 5 - x 6) +
      (S_sp N.s N.t * N.h2) • (x 3 - x 6) := by
  obtain ⟨_, h1, h2⟩ := nf29_q_coords N
  calc
    _ = S_sp N.s N.t • (x 2 - x 6) - S_sp N.s N.t • (x 1 - x 6) := by module
    _ = _ := by rw [h1, h2]; module

/-- On this shape subregion the two five-rim tilts force an axial tie. -/
theorem chamberQ_axial_eq_of_not_lexAny (N : NF29 x) (hOB : OB6 x)
    (hnLex : ¬ LexAny29 (s0x_fac29 N.facets))
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQFiveCell N) (hq' : ChamberQOtherCell N) (hs : ChamberAxialSigns N)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N) (h21 : ChamberEdge21Signs N) :
    ⟪chamberQView N, x 3 - x 6⟫ = 0 := by
  let q := chamberQView N
  have h3 := chamberQ_axial_nonneg_of_not_lexAny N hOB hc hf hq hs h4.le h5 hnLex
  apply le_antisymm _ h3
  by_contra hn
  have h3p := lt_of_not_ge hn
  have h4d := chamberQ_depth4_neg_of_mixed N hOB h4 h5.le
  have h5d := chamberQ_depth5_pos_of_mixed N hOB h4.le h5
  have hS : 0 < S_sp N.s N.t := sub_pos.mpr N.hst
  have he := chamber_edge21_scaled N
  have hd := congrArg (fun z : ℝ³ => ⟪q, z⟫) he
  simp only [inner_add_right, real_inner_smul_right] at hd
  have hpos : 0 < S_sp N.s N.t * ⟪q, x 2 - x 1⟫ := by
    rw [hd]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h21.1) h4d.le)
        (mul_nonneg (sub_nonneg.mpr h21.2) h5d.le))
      (mul_pos (mul_pos hS N.hh2) h3p)
  have hd21 : 0 < ⟪q, x 2 - x 1⟫ := by
    by_contra hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hS.le (le_of_not_gt hneg))) hpos
  exact hnLex (lexAny_of_chamberQOther_depths N hq' hd21 h3p)

/-- On the shared five-rim shape region with the edge signs, only the axial tie remains. -/
def Hole29R18 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R17 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberQFiveCell N → ChamberQOtherCell N → ChamberAxialSigns N →
    chamberQAxis4 N < 0 → 0 < chamberQAxis5 N → ChamberEdge21Signs N →
      ⟪chamberQView N, x 3 - x 6⟫ = 0)

theorem type29_rupert_or_holeR18 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R18 x N :=
  (type29_rupert_or_holeR17 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf hq hq' hs h4 h5 h21 =>
    chamberQ_axial_eq_of_not_lexAny N hOB (hole29_of_hole29R7 h.1.1.1.1.1.1.1).2.2.2.2.2.1
      hc hf hq hq' hs h4 h5 h21⟩)

end Minimality.H29
