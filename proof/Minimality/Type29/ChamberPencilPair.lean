module

public import Minimality.Type29.SubPencil

@[expose] public section

/-! The edge 14 and facet 346 quadrilaterals above the t = 1 wall. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The tilt of the edge 14 ray with rim 2364 and its front diagonal. -/
private def ChamberEdge14Quad (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 1 - x 4
  (∀ i ∈ ({0, 1, 2, 3, 8} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({6, 7} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  FrontOf (x 2) (x 6) (x 3) (x 4) v

private theorem edge14_coordinates (N : NF29 x) :
    S_sp N.s N.t • (x 1 - x 4) = (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) := by
  have h := (nf29_q_coords N).2.1
  calc
    _ = S_sp N.s N.t • (x 1 - x 6) - S_sp N.s N.t • (x 4 - x 6) := by module
    _ = _ := by rw [h]; dsimp [S_sp]; module

private theorem edge14_front (N : NF29 x) (ht : 1 < N.t) :
    FrontOf (x 2) (x 6) (x 3) (x 4) (x 1 - x 4) := by
  let F := s0x_fac29 N.facets
  let S := S_sp N.s N.t
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  let a := N.D234 / N.t
  let r := p + a * (N.t - 1)
  let d := S * N.h2 + r
  have hS : 0 < S := sub_pos.mpr N.hst
  have ha : 0 < a := div_pos N.d234 N.ht
  have hat : a * N.t = N.D234 := div_mul_cancel₀ _ N.ht.ne'
  have h₂ : S • (x 2 - x 6) =
      p • (x 4 - x 6) + N.D234 • (x 5 - x 6) + (S * N.h2) • (x 3 - x 6) :=
    (nf29_q_coords N).2.2
  have hp : 0 < p := by
    have he := congrArg (fun z : ℝ³ => ⟪F.N 8, z⟫) h₂
    simp only [inner_add_right, real_inner_smul_right, ← F.hN,
      F.zero 8 3 (by decide), F.zero 8 5 (by decide), F.zero 8 6 (by decide),
      sub_zero, sub_self, mul_zero, add_zero] at he
    have hh := mul_neg_of_pos_of_neg hS (F.neg 8 2 (by decide))
    rw [he] at hh
    exact (mul_neg_iff.mp hh).elim And.left (fun h =>
      (not_lt_of_ge (F.neg 8 4 (by decide)).le h.2).elim)
  have hr : 0 < r := add_pos hp (mul_pos ha (sub_pos.mpr ht))
  have hcoords : S • (x 2 - x 6) =
      r • (x 4 - x 6) + (a * S) • (x 1 - x 4) + (S * N.h2) • (x 3 - x 6) := by
    have hv : S • (x 1 - x 4) = (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) :=
      edge14_coordinates N
    have h := congrArg (fun u : ℝ³ => a • u) hv
    simp only [smul_add, smul_smul, hat] at h
    rw [h₂, h]
    dsimp [r]
    module
  have hSd : S < d := by
    have he := congrArg (fun z : ℝ³ => ⟪F.N 6, z⟫) hcoords
    simp only [inner_add_right, real_inner_smul_right, ← F.hN,
      F.zero 6 2 (by decide), F.zero 6 3 (by decide), F.zero 6 4 (by decide),
      sub_zero] at he
    have he' : (d - S) * F.f 6 (x 6) = (a * S) * F.f 6 (x 1) := by
      dsimp [d]
      linarith only [he]
    have hn := mul_neg_of_pos_of_neg (mul_pos ha hS) (F.neg 6 1 (by decide))
    rw [← he'] at hn
    exact sub_pos.mp ((mul_neg_iff.mp hn).elim And.left fun h =>
      (not_lt_of_ge (F.neg 6 6 (by decide)).le h.2).elim)
  have hd : 0 < d := hS.trans hSd
  have hscaled : (S / d) • (x 2 - x 6) =
      (r / d) • (x 4 - x 6) + (a * S / d) • (x 1 - x 4) +
        (S * N.h2 / d) • (x 3 - x 6) := by
    have h := congrArg (fun z : ℝ³ => (1 / d) • z) hcoords
    convert h using 1 <;> module
  have hsum : 1 - S * N.h2 / d = r / d := by
    field_simp [hd.ne']
    simp [d]
  refine ⟨S/d, S*N.h2/d, a*S/d, (div_pos hS hd).le, (div_le_one hd).2 hSd.le,
    (div_pos (mul_pos hS N.hh2) hd).le,
    (div_le_one hd).2 (le_add_of_nonneg_right hr.le), div_pos (mul_pos ha hS) hd, ?_⟩
  calc
    _ = (S/d) • (x 2 - x 6) + x 6 := by module
    _ = _ := by rw [hscaled, ← hsum]; module

private theorem edge14_quad (N : NF29 x) (ht : 1 < N.t) (hG : 0 < N.dG4)
    (h035 : 0 < 1 - N.b0 - N.h0) :
    ChamberEdge14Quad N := by
  let F := s0x_fac29 N.facets
  refine ⟨?_, ?_, edge14_front N ht⟩
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · change 0 < ⟪F.N 0, x 1 - x 4⟫
      rw [← F.hN, F.zero 0 1 (by decide), zero_sub, neg_pos]
      exact F.neg 0 4 (by decide)
    · change 0 < ⟪F.N 1, x 1 - x 4⟫
      rw [← F.hN, F.zero 1 1 (by decide), zero_sub, neg_pos]
      exact F.neg 1 4 (by decide)
    · change 0 < ⟪F.N 2, x 1 - x 4⟫
      rw [← F.hN]
      change 0 < N.f023.f (x 1) - N.f023.f (x 4)
      have he : N.f023.f (x 1) - N.f023.f (x 4) = N.dG4 * N.D ^ 2 := by
        dsimp only [dG4, f023, Face16.ofPoly]
        nf29_simp N
        simp only [det3c, NF29.D]
        ring
      rw [he]
      exact mul_pos hG (sq_pos_of_ne_zero N.hD)
    · change 0 < ⟪F.N 3, x 1 - x 4⟫
      rw [← F.hN]
      change 0 < N.f035.f (x 1) - N.f035.f (x 4)
      have he : N.f035.f (x 1) - N.f035.f (x 4) = (1 - N.b0 - N.h0) * N.D ^ 2 := by
        dsimp only [f035, Face16.ofPoly]
        nf29_simp N
        simp only [det3c, NF29.D]
        ring
      rw [he]
      exact mul_pos h035 (sq_pos_of_ne_zero N.hD)
    · change 0 < ⟪F.N 8, x 1 - x 4⟫
      have h := congrArg (fun u : ℝ³ => ⟪F.N 8, u⟫) (edge14_coordinates N)
      simp only [inner_add_right, real_inner_smul_right, ← F.hN 8 (x 4) (x 6),
        ← F.hN 8 (x 5) (x 6), F.zero 8 5 (by decide), F.zero 8 6 (by decide),
        sub_zero, mul_zero, add_zero] at h
      rw [← mul_pos_iff_of_pos_left (show 0 < S_sp N.s N.t from sub_pos.mpr N.hst), h]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (F.neg 8 4 (by decide))
  · intro i hi
    have h4 : 4 ∈ s0x_S29 i := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    have h1 : 1 ∉ s0x_S29 i := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    change ⟪F.N i, x 1 - x 4⟫ < 0
    rw [← F.hN, F.zero i 4 h4, sub_zero]
    exact F.neg i 1 h1

private def edge14Rim : ZMod 4 → Fin 7 := ![2, 3, 6, 4]

private theorem edge14_failure (N : NF29 x) (hc : ChamberEdge14Quad N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ⟪x 3 - x 6, x 1 - x 4⟫ ≤ 0 := by
  let F := s0x_fac29 N.facets
  let v := x 1 - x 4
  let tilt := x 1 - x 3
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => absurd (N.inj h) (by decide)
  by_contra! h
  apply hn
  refine lexAny_of_clauses F (le_refl 4) (c := edge14Rim) (by decide)
    (U := {0, 1, 2, 3, 4, 5, 8}) (Dn := {6, 7}) (by decide) v tilt 0 ?_ ?_ ?_
  · intro i hi
    by_cases hm : i = 4 ∨ i = 5
    · have h1 : 1 ∈ s0x_S29 i := by rcases hm with rfl | rfl <;> decide
      have h4 : 4 ∈ s0x_S29 i := by rcases hm with rfl | rfl <;> decide
      have h3 : 3 ∉ s0x_S29 i := by rcases hm with rfl | rfl <;> decide
      refine Or.inr ⟨?_, Or.inl ?_⟩
      · change ⟪F.N i, x 1 - x 4⟫ = 0
        rw [← F.hN i, F.zero i 1 h1, F.zero i 4 h4, sub_self]
      · change 0 < ⟪F.N i, x 1 - x 3⟫
        rw [← F.hN i, F.zero i 1 h1, zero_sub, neg_pos]
        exact F.neg i 3 h3
    · apply Or.inl (hc.1 i ?_)
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto
  · exact fun i hi => Or.inl (neg_pos.mpr (hc.2.1 i hi))
  · refine clauses_four (p := fun i => x (edge14Rim i)) (lexClause_of_notM ?_)
      (lexClause_of_frontOf hv hc.2.2)
    intro hm
    have h36 : ⟪x 3, v⟫ ≤ ⟪x 6, v⟫ := hm.2.1
    exact (not_le_of_gt h) (by simpa only [inner_sub_left, sub_nonpos] using h36)

private def rim0143 : ZMod 4 → Fin 7 := ![0, 1, 4, 3]

/-- A ray in the nonnegative corner cone of facet 346 has rim 0143 after a tilt,
with segment 13 in front of 04. The positive coefficient of edge 46 guarantees
strictness in the metric comparison with edge 14. -/
def Chamber346Quad (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  ∃ (a b : ℝ) (tilt : ℝ³), 0 ≤ a ∧ 0 < b ∧
    let q := a • (x 3 - x 6) + b • (x 4 - x 6)
    (∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 9)), LexPos3 ⟪F.N i, q⟫ ⟪F.N i, tilt⟫ 0) ∧
    (∀ i ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)), LexPos3 (-⟪F.N i, q⟫) (-⟪F.N i, tilt⟫) 0) ∧
    FrontOf (x 1) (x 3) (x 0) (x 4) q

private theorem quad346_failure (N : NF29 x) (q tilt : ℝ³) (hq : q ≠ 0)
    (hu : ∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 9)),
      LexPos3 ⟪(s0x_fac29 N.facets).N i, q⟫ ⟪(s0x_fac29 N.facets).N i, tilt⟫ 0)
    (hd : ∀ i ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪(s0x_fac29 N.facets).N i, q⟫) (-⟪(s0x_fac29 N.facets).N i, tilt⟫) 0)
    (hf : FrontOf (x 1) (x 3) (x 0) (x 4) q)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : 0 ≤ ⟪x 1 - x 4, q⟫ := by
  by_contra! h
  apply hn
  refine lexAny_of_clauses (s0x_fac29 N.facets) (le_refl 4) (c := rim0143) (by decide)
    (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8}) (by decide) q tilt 0
    (by simpa only [inner_zero_right] using hu)
    (by simpa only [inner_zero_right, neg_zero] using hd) ?_
  refine clauses_four (p := fun i => x (rim0143 i)) (lexClause_of_frontOf hq hf)
    (lexClause_of_notM ?_)
  intro hm
  have h41 : ⟪x 4, q⟫ ≤ ⟪x 1, q⟫ := hm.2.2.1
  exact (not_le_of_gt h) (by simpa only [inner_sub_left, sub_nonneg] using h41)

/-- The two quadrilateral failures are incompatible for every weak obtuse metric. -/
def ChamberPencilPair (N : NF29 x) : Prop :=
  1 < N.t ∧ 0 < N.dG4 ∧ 0 < 1 - N.b0 - N.h0 ∧ Chamber346Quad N

theorem lexAny_of_chamberPencilPair (N : NF29 x) (hOB : OB6 x)
    (hc : ChamberPencilPair N) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨ht, hG, h035, a, b, tilt, ha, hb, hu, hd, hfront⟩ := hc
  let S := S_sp N.s N.t
  let e3 := x 3 - x 6
  let e4 := x 4 - x 6
  let e5 := x 5 - x 6
  let v := x 1 - x 4
  have hv : S • v = (1 - N.t) • e4 + N.t • e5 := edge14_coordinates N
  have hf : ⟪e3, v⟫ ≤ 0 := edge14_failure N (edge14_quad N ht hG h035) hn
  have h44 : 0 < ⟪e4, e4⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h => absurd (N.inj h) (by decide)))
  have h45 : ⟪e4, e5⟫ ≤ 0 := hOB.2.2
  have he4 : ⟪e4, v⟫ < 0 := by
    have h := congrArg (fun a : ℝ³ => ⟪e4, a⟫) hv
    simp only [real_inner_smul_right, inner_add_right] at h
    have hneg : S * ⟪e4, v⟫ < 0 :=
      h ▸ add_neg_of_neg_of_nonpos
        (mul_neg_of_neg_of_pos (sub_neg.mpr ht) h44) (mul_nonpos_of_nonneg_of_nonpos N.ht.le h45)
    exact neg_of_mul_neg_right hneg (sub_pos.mpr N.hst).le
  let q := a • e3 + b • e4
  have hcomp : ⟪v, q⟫ < 0 := by
    dsimp only [q]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm e3 v, real_inner_comm e4 v]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hf)
      (mul_neg_of_pos_of_neg hb he4)
  have hq : q ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at hcomp
    exact (lt_irrefl 0) hcomp
  exact (not_le_of_gt hcomp) (quad346_failure N q tilt hq hu hd hfront hn)

end Minimality.H29

end
