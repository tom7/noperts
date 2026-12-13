module

public import Minimality.Type29CapSegmentScreen

@[expose] public section

open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S

namespace Minimality.H29

def segment01Pattern (tieUp : Bool) : Fin 9 → Bool :=
  ![tieUp,tieUp,false,false,true,true,true,false,false]

def segment01Cycle (tieUp : Bool) : ZMod 6 → Fin 7 :=
  ![if tieUp then 0 else 1,2,3,4,6,5]

/-- The only three free facings at segment 01. The sign at facet
346 is exactly the sign of P0 minus t. -/
theorem capSegment01_facing_values {x : Fin 7 → ℝ³} (N : NF29 x) :
    let F := s0x_fac29 N.facets
    let w := x 1-x 0
    ⟪F.N 6,w⟫ = N.D^2*(N.DG4+N.b2) ∧
      ⟪F.N 7,w⟫ = N.D^2*(NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t-N.t) ∧
      ⟪F.N 8,w⟫ = N.D^2*(NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t-N.s) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [(s0x_fac29 N.facets).inner_sub]
    change N.f234.f (x 1)-N.f234.f (x 0) = _
    simp only [NF29.f234,Face16.ofPoly,NF29.DG4,NF29.D02,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  · rw [(s0x_fac29 N.facets).inner_sub]
    change N.f346.f (x 1)-N.f346.f (x 0) = _
    simp only [NF29.f346,Face16.ofPoly,NF29.P0_sp]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  · rw [(s0x_fac29 N.facets).inner_sub]
    change N.f356.f (x 1)-N.f356.f (x 0) = _
    simp only [NF29.f356,Face16.ofPoly,NF29.D035_sp]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring

/-- Both facing choices at the tied facets give segment certificates
with the same three free inequalities. -/
theorem capSegment01_leaf {x : Fin 7 → ℝ³} (N : NF29 x)
    (tieUp : Bool)
    (h6 : 0 < N.DG4+N.b2)
    (h7 : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (h8 : NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s)
    (hdepth : RobUni (fun i : ZMod 6 => ⟪x (segment01Cycle tieUp i),x 1-x 0⟫)) :
    H29GSegLeaf N.facets 0 1 (segment01Pattern tieUp) := by
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  obtain ⟨hv6,hv7,hv8⟩ := capSegment01_facing_values N
  have hgood : (h29g_seg 0 1 (segment01Pattern tieUp)).Good s0x_S29 := by
    cases tieUp <;> decide
  refine ⟨hgood,?_,?_⟩
  · intro t hi hj
    have H : ∀ t : Fin 9, 0 ∉ s0x_S29 t → 1 ∉ s0x_S29 t → t = 6 ∨ t = 7 ∨ t = 8 := by decide
    rcases H t hi hj with rfl | rfl | rfl
    · refine ⟨fun _ => ?_,fun hn => absurd hn (by cases tieUp <;> decide)⟩
      rw [(s0x_fac29 N.facets).hN]
      change 0 < ⟪(s0x_fac29 N.facets).N 6,x 1-x 0⟫
      rw [hv6]
      exact mul_pos hD h6
    · refine ⟨fun hn => absurd hn (by cases tieUp <;> decide),fun _ => ?_⟩
      rw [(s0x_fac29 N.facets).hN]
      change ⟪(s0x_fac29 N.facets).N 7,x 1-x 0⟫ < 0
      rw [hv7]
      exact mul_neg_of_pos_of_neg hD (sub_neg.mpr h7)
    · refine ⟨fun hn => absurd hn (by cases tieUp <;> decide),fun _ => ?_⟩
      rw [(s0x_fac29 N.facets).hN]
      change ⟪(s0x_fac29 N.facets).N 8,x 1-x 0⟫ < 0
      rw [hv8]
      exact mul_neg_of_pos_of_neg hD (sub_neg.mpr h8)
  · exact h29g_robUni_tr (segment01Pattern tieUp) (k := 6) (by cases tieUp <;> decide)
      (segment01Cycle tieUp) (by intro i; cases tieUp <;> fin_cases i <;> decide) (x 1-x 0) hdepth

/-- Under the three affine signs the chamber forces depth failure on
both six-vertex rims at segment 01. -/
theorem Chamber29Remaining.segment01_depth_failure {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N)
    (h6 : 0 < N.DG4+N.b2)
    (h7 : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (h8 : NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s) (tieUp : Bool) :
    ¬ RobUni (fun i : ZMod 6 => ⟪x (segment01Cycle tieUp i),x 1-x 0⟫) :=
  fun hu => h.genResid.1 _ _ _ (capSegment01_leaf N tieUp h6 h7 h8 hu)

end Minimality.H29
