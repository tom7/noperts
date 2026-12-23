module

public import Minimality.Type29.ChamberFifthBackup

@[expose] public section

/-! Quadrilateral certificates for the Type 29 right-angle strata. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

open Chamber234Cert

variable {x : Fin 7 → ℝ³}

/-- A family of quadrilateral boundary rays with a certificate after
omitting the prescribed zero entries in the corner Gram matrix. -/
def ChamberQuadCoverWithGramZeros (N : NF29 x) (zeros : Finset (Fin 6)) : Prop :=
  ∃ (k : ℕ) (r : Fin k → FifthBackupRim) (b : Fin k → Fin 3 → ℝ)
    (w : Fin k × Fin 4 → ℝ),
    (∀ i, chamberCornerVector x (b i) ∈ closure (fifthBackupViews N (r i))) ∧
    (∀ i, 0 ≤ w i) ∧
    StrictGramSigns (eraseGramEntries zeros (∑ i, w i • chamberGramRow
      (scaledEdge N (fifthBackupPair (r i.1) i.2).1 (fifthBackupPair (r i.1) i.2).2) (b i.1)))

theorem lexAny_of_chamberQuadCoverWithGramZeros (N : NF29 x) (hOB : OB6 x)
    (zeros : Finset (Fin 6)) (hz : ∀ j ∈ zeros, gram x j = 0)
    (h : ChamberQuadCoverWithGramZeros N zeros) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨k, r, b, w, hview, hw, hs⟩ := h
  let pair (i : Fin k × Fin 4) := fifthBackupPair (r i.1) i.2
  exact gramRows_false_with_zeros N hOB (fun i => (pair i).1) (fun i => (pair i).2)
    (fun i => b i.1) w hw zeros hz hs
    (fun i => fifthBackupRows_of_not_lexAny N (r i.1) hn (hview i.1) i.2)

/-- The 1234 rim at the fourth edge. The 012 facet may be tangent
when the first tilt turns it back. -/
def ChamberFourth1234 (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 4-x 6
  0 ≤ -N.a2*N.t + N.b2*(N.s-1) ∧
    (⟪F.N 0,v⟫ < 0 ∨ (⟪F.N 0,v⟫ = 0 ∧ N.P5 < N.D02)) ∧
    ∀ i ∈ ({1,2,3} : Finset (Fin 9)), ⟪F.N i,v⟫ < 0

private theorem fourthEdge_012_tilt (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 0, x 3 - x 4⟫ = (N.P5 - N.D02) * N.D ^ 2 := by
  let F := s0x_fac29 N.facets
  change ⟪F.N 0, x 3 - x 4⟫ = _
  rw [← F.hN]
  change N.f012.f (x 3) - N.f012.f (x 4) = _
  dsimp only [f012, Face16.ofPoly, P5, D02]
  nf29_simp N
  simp only [det3c, NF29.D]
  ring

/-- The fourth-edge depth comparison, including a strip on the
obtuse side of the 465 right-angle wall. -/
def ChamberFourth1234Depth (N : NF29 x) : Prop :=
  N.t * (-⟪x 4-x 6,x 5-x 6⟫) < (1-N.t) * ⟪x 4-x 6,x 4-x 6⟫

open GenQuad H21 H29S LexCell NF29 in
/-- The 1234 fourth-edge view rules out failure throughout the
guarded facing sector when the fourth-edge depth comparison is strict. -/
theorem lexAny_of_chamberFourth1234 (N : NF29 x)
    (hd : ChamberFourth1234Depth N) (hc : ChamberFourth1234 N) :
    LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let v := x 4-x 6
  let d := x 3-x 6
  let e := x 2-x 6
  let p := N.D234
  let L := N.t*N.h2+p
  have hp : 0 < p := N.d234
  have hLt : N.t ≤ L := by
    have h := hc.1
    dsimp [L,p,NF29.D234]
    nlinarith only [h]
  have hL := N.ht.trans_le hLt
  have hvec : N.t • x 2 + (L-N.t) • x 4 =
      p • x 1 + (L-p) • x 3 + (-N.b2) • v := by
    dsimp [L,p,NF29.D234,v]
    nf29_vec N
  have hf : FrontOf (x 2) (x 4) (x 3) (x 1) v := by
    refine ⟨N.t/L,(L-p)/L,-N.b2/L, (div_pos N.ht hL).le,(div_le_one hL).2 hLt,
      div_nonneg (by dsimp [L]; nlinarith only [mul_pos N.ht N.hh2]) hL.le,
      (div_le_one hL).2 (by linarith),div_pos (neg_pos.mpr N.hb2) hL,?_⟩
    have h₁ : 1-N.t/L = (L-N.t)/L := by field_simp
    have h₂ : 1-(L-p)/L = p/L := by
      field_simp
      ring
    rw [h₁,h₂]
    calc
      _ = (1/L) • (N.t • x 2+(L-N.t) • x 4) := by module
      _ = _ := by rw [hvec]; module
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (4 : Fin 7) ≠ 6) (N.inj h))
  have hdepth : ⟪x 4,v⟫ < ⟪x 1,v⟫ := by
    let S := N.s+N.t-1
    have hS : 0 < S := sub_pos.mpr N.hst
    have he : S • (x 4-x 1) = (N.t-1) • v - N.t • (x 5-x 6) := by
      dsimp [S,v]
      nf29_vec N
    have hz := congrArg (fun u : ℝ³ => ⟪u,v⟫) he
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm v (x 5-x 6)] at hz
    have hd' : N.t * (-⟪v,x 5-x 6⟫) < (1-N.t) * ⟪v,v⟫ := hd
    have hn : ⟪x 4-x 1,v⟫ < 0 :=
      neg_of_mul_neg_right (by nlinarith only [hz,hd']) hS.le
    rwa [inner_sub_left,sub_neg] at hn
  refine lexAny_of_clauses F (le_refl 4) (c := FifthBackupRim.rim1234.cycle)
    (by decide) (U := {4,6}) (Dn := {0,1,2,3,5,7,8}) (by decide) v d e ?_ ?_ ?_
  · intro i hi
    have hup (h4 : 4 ∈ s0x_S29 i) (h6 : 6 ∉ s0x_S29 i) : 0 < ⟪F.N i,v⟫ := by
      rw [← F.hN,F.zero i 4 h4,zero_sub,neg_pos]
      exact F.neg i 6 h6
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl (hup (by decide) (by decide))
    · exact Or.inl (hup (by decide) (by decide))
  · intro i hi
    have hz (j : Fin 9) (h4 : 4 ∈ s0x_S29 j) (h6 : 6 ∈ s0x_S29 j) :
        -⟪F.N j,v⟫ = 0 := by
      rw [← F.hN,F.zero j 4 h4,F.zero j 6 h6,sub_self,neg_zero]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hc.2.1 with hs | ⟨htan,hD⟩
      · exact Or.inl (neg_pos.mpr hs)
      · refine Or.inr ⟨by rw [htan, neg_zero], Or.inl (neg_pos.mpr ?_)⟩
        have he : d = (x 3-x 4)+v := by dsimp [d,v]; abel
        rw [he, inner_add_right, htan, add_zero, fourthEdge_012_tilt]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hD) (sq_pos_of_ne_zero N.hD)
    · exact Or.inl (neg_pos.mpr (hc.2.2 1 (by decide)))
    · exact Or.inl (neg_pos.mpr (hc.2.2 2 (by decide)))
    · exact Or.inl (neg_pos.mpr (hc.2.2 3 (by decide)))
    · refine Or.inr ⟨hz 5 (by decide) (by decide), Or.inl ?_⟩
      rw [← F.hN,F.zero 5 6 (by decide),sub_zero,neg_pos]
      exact F.neg 5 3 (by decide)
    · refine Or.inr ⟨hz 7 (by decide) (by decide), Or.inr ⟨?_,?_⟩⟩
      · rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self,neg_zero]
      · rw [← F.hN,F.zero 7 6 (by decide),sub_zero,neg_pos]
        exact F.neg 7 2 (by decide)
    · apply Or.inl
      rw [← F.hN,F.zero 8 6 (by decide),sub_zero,neg_pos]
      exact F.neg 8 4 (by decide)
  · exact clauses_four (p := fun i => x (FifthBackupRim.rim1234.cycle i))
      (lexClause_of_notM (fun hm => (not_le_of_gt hdepth) hm.2.2.2))
      (lexClause_of_frontOf hv hf)

/-- The 0143 rim on the opposite fourth-edge view. The 012 and 023
facets may be tangent when the first tilt turns them back. -/
def ChamberFourth0143 (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 6-x 4
  0 < N.b0 ∧ 0 ≤ N.b0*(N.s-1)-N.a0*N.t ∧ 0 ≤ P0_sp N.a0 N.b0 N.h0 N.s N.t ∧
    0 < ⟪F.N 1,v⟫ ∧ 0 < ⟪F.N 3,v⟫ ∧
    (⟪F.N 0,v⟫ < 0 ∨ (⟪F.N 0,v⟫ = 0 ∧ N.D02 < N.P5)) ∧
    ⟪F.N 2,v⟫ ≤ 0

open GenQuad H21 H29S LexCell NF29 in
/-- At the opposite fourth-edge view the 0143 failure would put
4 at least as deep as 3, contrary to the obtuse 364 angle. -/
theorem lexAny_of_chamberFourth0143 (N : NF29 x) (hOB : OB6 x)
    (hc : ChamberFourth0143 N) : LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let v := x 6-x 4
  let d := x 6-x 3
  let e := x 6-x 2
  let p := P0_sp N.a0 N.b0 N.h0 N.s N.t
  let L := N.t*N.h0+p
  obtain ⟨hb0, hcross, hp, hu1, hu3, hd0, hd2⟩ := hc
  have hLt : N.t ≤ L := by
    dsimp [L,p,P0_sp]
    nlinarith only [hcross]
  have hL := N.ht.trans_le hLt
  have hvec : N.t • x 0 + (L-N.t) • x 4 =
      p • x 1 + (L-p) • x 3 + N.b0 • v := by
    dsimp [L,p,P0_sp,v]
    nf29_vec N
  have hf : FrontOf (x 0) (x 4) (x 1) (x 3) v := by
    refine ⟨N.t/L,p/L,N.b0/L,(div_pos N.ht hL).le,(div_le_one hL).2 hLt,
      div_nonneg hp hL.le,(div_le_one hL).2 (by
        dsimp [L]; linarith [mul_pos N.ht N.hh0]),div_pos hb0 hL,?_⟩
    have h₁ : 1-N.t/L = (L-N.t)/L := by field_simp
    have h₂ : 1-p/L = (L-p)/L := by field_simp
    rw [h₁,h₂]
    calc
      _ = (1/L) • (N.t • x 0+(L-N.t) • x 4) := by module
      _ = _ := by rw [hvec]; module
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (6 : Fin 7) ≠ 4) (N.inj h))
  have hdepth : ⟪x 4,v⟫ < ⟪x 3,v⟫ := by
    have hpos := real_inner_self_pos.mpr hv
    have hv' : v = -(x 4-x 6) := by dsimp [v]; abel
    have h₁ : 0 ≤ ⟪x 3-x 6,v⟫ := by
      rw [hv',inner_neg_right,neg_nonneg]
      exact hOB.1
    change 0 < ⟪x 6-x 4,v⟫ at hpos
    rw [inner_sub_left] at hpos h₁
    linarith only [h₁,hpos]
  refine lexAny_of_clauses F (le_refl 4) (c := FifthBackupRim.rim0143.cycle)
    (by decide) (U := {1,3,5,7}) (Dn := {0,2,4,6}) (by decide) v d e ?_ ?_ ?_
  · intro i hi
    have hz (j : Fin 9) (h4 : 4 ∈ s0x_S29 j) (h6 : 6 ∈ s0x_S29 j) :
        ⟪F.N j,v⟫ = 0 := by
      rw [← F.hN,F.zero j 4 h4,F.zero j 6 h6,sub_self]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact Or.inl hu1
    · exact Or.inl hu3
    · refine Or.inr ⟨hz 5 (by decide) (by decide), Or.inl ?_⟩
      rw [← F.hN,F.zero 5 6 (by decide),zero_sub,neg_pos]
      exact F.neg 5 3 (by decide)
    · refine Or.inr ⟨hz 7 (by decide) (by decide), Or.inr ⟨?_,?_⟩⟩
      · rw [← F.hN,F.zero 7 3 (by decide),F.zero 7 6 (by decide),sub_self]
      · rw [← F.hN,F.zero 7 6 (by decide),zero_sub,neg_pos]
        exact F.neg 7 2 (by decide)
  · intro i hi
    have hdown (j : Fin 9) (h4 : 4 ∈ s0x_S29 j) (h6 : 6 ∉ s0x_S29 j) :
        ⟪F.N j,v⟫ < 0 := by
      rw [← F.hN,F.zero j 4 h4,sub_zero]
      exact F.neg j 6 h6
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rcases hd0 with hs | ⟨htan,hD⟩
      · exact Or.inl (neg_pos.mpr hs)
      · refine Or.inr ⟨by rw [htan,neg_zero], Or.inl (neg_pos.mpr ?_)⟩
        have he : d = v-(x 3-x 4) := by dsimp [d,v]; abel
        rw [he,inner_sub_right,htan,zero_sub,fourthEdge_012_tilt]
        exact neg_lt_zero.mpr (mul_pos (sub_pos.mpr hD) (sq_pos_of_ne_zero N.hD))
    · rcases hd2.eq_or_lt with ht | hs
      · refine Or.inr ⟨by rw [ht,neg_zero], Or.inl (neg_pos.mpr ?_)⟩
        rw [← F.hN,F.zero 2 3 (by decide),sub_zero]
        exact F.neg 2 6 (by decide)
      · exact Or.inl (neg_pos.mpr hs)
    · exact Or.inl (neg_pos.mpr (hdown 4 (by decide) (by decide)))
    · exact Or.inl (neg_pos.mpr (hdown 6 (by decide) (by decide)))
  · exact clauses_four (p := fun i => x (FifthBackupRim.rim0143.cycle i))
      (lexClause_of_notM (fun hm => (not_le_of_gt hdepth) hm.2.2.2))
      (lexClause_of_frontOf hv hf)

/-- The four fourth-edge facing forms through the two upper vertices,
evaluated on the orientation from 4 toward 6. -/
theorem fourthEdge_reverse_facing_values (N : NF29 x) :
    let F := s0x_fac29 N.facets
    let v := x 6-x 4
    ⟪F.N 1,v⟫ = ((1-N.s)*N.h0)*N.D^2 ∧
    ⟪F.N 3,v⟫ = ((1-N.s)*(1-N.b0-N.h0)-N.t*N.a0)*N.D^2 ∧
    ⟪F.N 0,v⟫ = ((1-N.s)*N.P5-N.t*N.P4)*N.D^2 ∧
    ⟪F.N 2,v⟫ = ((1-N.s)*N.dG4-N.t*N.dG)*N.D^2 := by
  let F := s0x_fac29 N.facets
  let v := x 6-x 4
  have h01 : ⟪F.N 1,v⟫ = ((1-N.s)*N.h0)*N.D^2 := by
    rw [← F.hN]
    change N.f015.f (x 6)-N.f015.f (x 4) = _
    dsimp only [f015,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h03 : ⟪F.N 3,v⟫ =
      (((1-N.s)*(1-N.b0-N.h0))-N.t*N.a0)*N.D^2 := by
    rw [← F.hN]
    change N.f035.f (x 6)-N.f035.f (x 4) = _
    dsimp only [f035,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h00 : ⟪F.N 0,v⟫ = ((1-N.s)*N.P5-N.t*N.P4)*N.D^2 := by
    rw [← F.hN]
    change N.f012.f (x 6)-N.f012.f (x 4) = _
    dsimp only [f012,Face16.ofPoly,P4,P5]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h02 : ⟪F.N 2,v⟫ = ((1-N.s)*N.dG4-N.t*N.dG)*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 6)-N.f023.f (x 4) = _
    dsimp only [f023,Face16.ofPoly,dG4,dG]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  exact ⟨h01,h03,h00,h02⟩

/-- The 035 facet faces back along the fourth edge when s < 1. -/
theorem fourthEdge_035_back (N : NF29 x) (hs : N.s < 1) :
    0 < ⟪(s0x_fac29 N.facets).N 3,x 6-x 4⟫ := by
  obtain ⟨_,he,_,_⟩ := fourthEdge_reverse_facing_values N
  have hp : 0 < (1-N.s)*(1-N.b0-N.h0)-N.t*N.a0 := by
    apply pos_of_mul_pos_right _ N.hs.le
    have hD := mul_pos (sub_pos.mpr hs) N.d035
    have hA := mul_neg_of_neg_of_pos N.ha0 (sub_pos.mpr N.hst)
    nlinarith only [hD,hA]
  rw [he]
  exact mul_pos hp (sq_pos_of_ne_zero N.hD)

open GenQuad H21 H29S LexCell NF29 in
/-- Below the 015 wall, forward fourth-edge facing of 012 forces
strictly negative fourth-edge facing of 023 in any counterexample. -/
theorem chamberFourth0143_of_both_forward (N : NF29 x)
    (ha : N.a2 < 0) (hb : 0 < N.b0) (hs : N.s < 1)
    (h012 : (1-N.s)*N.P5 < N.t*N.P4) (h023 : (1-N.s)*N.dG4 ≤ N.t*N.dG) :
    ChamberFourth0143 N := by
  let F := s0x_fac29 N.facets
  let v := x 6-x 4
  have hcross : 0 ≤ N.b0*(N.s-1)-N.a0*N.t := by
    by_contra! hn
    have h₂ := add_neg (mul_neg_of_pos_of_neg N.ht ha)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hs) N.hb2)
    have h₁ : 0 < N.t*N.a0+(1-N.s)*N.b0 := by linarith only [hn]
    dsimp [P4,P5] at h012
    nlinarith only [h012,mul_neg_of_pos_of_neg N.hh0 h₂,mul_pos N.hh2 h₁]
  have hp : 0 ≤ P0_sp N.a0 N.b0 N.h0 N.s N.t := by
    have hp₁ := mul_pos hb (sub_pos.mpr N.hst)
    have hp₂ := mul_pos N.ht (sub_pos.mpr N.t345_0)
    dsimp [P0_sp]
    nlinarith only [hp₁,hp₂]
  obtain ⟨h01,_,h00,h02⟩ := fourthEdge_reverse_facing_values N
  have hD := sq_pos_of_ne_zero N.hD
  exact ⟨hb,hcross,hp,by rw [h01]; exact mul_pos (mul_pos (sub_pos.mpr hs) N.hh0) hD,
    fourthEdge_035_back N hs,
    Or.inl (by rw [h00]; exact mul_neg_of_neg_of_pos (sub_neg.mpr h012) hD),
    by rw [h02]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h023) hD.le⟩

end Minimality.H29

end
