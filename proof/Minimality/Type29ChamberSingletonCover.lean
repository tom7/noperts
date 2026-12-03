module

public import Minimality.Type29ChamberFifthBackup

@[expose] public section

/-! Quadrilateral certificates for the Type 29 right-angle strata. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29K1 Minimality.H29S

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

/-- The 1234 rim at the fourth edge, with a front crossing and
four strict back-facing facets. -/
def ChamberFourth1234 (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 4-x 6
  0 ≤ -N.a2*N.t + N.b2*(N.s-1) ∧
    ∀ i ∈ ({0,1,2,3} : Finset (Fin 9)), ⟪F.N i,v⟫ < 0

open GenQuad H21 H29S LexCell NF29 in
/-- The 1234 fourth-edge view rules out failure whenever 465 is
right and the shape belongs to the stated facing sector. -/
theorem lexAny_of_chamberFourth1234 (N : NF29 x) (ht : N.t < 1)
    (h45 : ⟪x 4-x 6,x 5-x 6⟫ = 0) (hc : ChamberFourth1234 N) :
    LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let v := x 4-x 6
  let d := x 2-x 6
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
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr ht) (real_inner_self_pos.mpr hv)
    have hz := congrArg (fun u : ℝ³ => ⟪u,v⟫) he
    have h45' : ⟪x 5-x 6,v⟫ = 0 := by simpa only [v, real_inner_comm (x 4-x 6) (x 5-x 6)] using h45
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hz
    rw [real_inner_smul_left,h45',mul_zero,sub_zero] at hz
    have hn : ⟪x 4-x 1,v⟫ < 0 := neg_of_mul_neg_right (hz.symm ▸ hneg) hS.le
    rwa [inner_sub_left,sub_neg] at hn
  refine lexAny_of_clauses F (le_refl 4) (c := FifthBackupRim.rim1234.cycle)
    (by decide) (U := {4,6}) (Dn := {0,1,2,3,5,7,8}) (by decide) v d 0 ?_ ?_ ?_
  · intro i hi
    have hup (h4 : 4 ∈ s0x_S29 i) (h6 : 6 ∉ s0x_S29 i) : 0 < ⟪F.N i,v⟫ := by
      rw [← F.hN,F.zero i 4 h4,zero_sub,neg_pos]
      exact F.neg i 6 h6
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Or.inl (hup (by decide) (by decide))
    · exact Or.inl (hup (by decide) (by decide))
  · intro i hi
    have htan (j : Fin 9) (h4 : 4 ∈ s0x_S29 j) (h6 : 6 ∈ s0x_S29 j)
        (h2 : 2 ∉ s0x_S29 j) :
        LexPos3 (-⟪F.N j,v⟫) (-⟪F.N j,d⟫) (-⟪F.N j,(0 : ℝ³)⟫) := by
      refine Or.inr ⟨?_,Or.inl ?_⟩
      · rw [← F.hN,F.zero j 4 h4,F.zero j 6 h6,sub_self,neg_zero]
      · rw [← F.hN,F.zero j 6 h6,sub_zero,neg_pos]
        exact F.neg j 2 h2
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.mpr (hc.2 0 (by decide)))
    · exact Or.inl (neg_pos.mpr (hc.2 1 (by decide)))
    · exact Or.inl (neg_pos.mpr (hc.2 2 (by decide)))
    · exact Or.inl (neg_pos.mpr (hc.2 3 (by decide)))
    · exact htan 5 (by decide) (by decide) (by decide)
    · exact htan 7 (by decide) (by decide) (by decide)
    · apply Or.inl
      rw [← F.hN,F.zero 8 6 (by decide),sub_zero,neg_pos]
      exact F.neg 8 4 (by decide)
  · exact clauses_four (p := fun i => x (FifthBackupRim.rim1234.cycle i))
      (lexClause_of_notM (fun hm => (not_le_of_gt hdepth) hm.2.2.2))
      (lexClause_of_frontOf hv hf)

end Minimality.H29

end
