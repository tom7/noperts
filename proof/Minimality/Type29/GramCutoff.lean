module

public import Minimality.Type29.Quad
public import Minimality.Type29.SubPencil
public import Minimality.Type29.Single
public import Minimality.GenericGramSweep

@[expose] public section

/-! The exact upper end of the possible metric residue in the 015 × 023 four-rim cell. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenericGramSweep Minimality.Gen Minimality.GenQuad Minimality.H21 Minimality.NF29 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

export Minimality.GenericGramSweep (gramSchurFloor gramSchurFloor_lt exists_joint_failure_iff)

variable {x : Fin 7 → ℝ³}

private def rim015023 : ZMod 4 → Fin 7 := ![0, 1, 4, 2]

/-- Affine chamber of the four-rim tilt of the 015 × 023 view. -/
def GramCutoffCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let u := N.u015_023 x
  N.dG < 0 ∧
    (∀ i ∈ ({0, 4} : Finset (Fin 9)), 0 < ⟪F.N i, u⟫) ∧
    (∀ i ∈ ({3, 5, 6, 7, 8} : Finset (Fin 9)), ⟪F.N i, u⟫ < 0)

private theorem lexAny_of_cutoff_clauses (N : NF29 x) (hc : GramCutoffCell N)
    (hA : LexClause (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) (x 4 - x 0) 0)
    (hB : LexClause (x 0) (x 4) (x 1) (x 2) (N.u015_023 x) (x 4 - x 0) 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  let F := s0x_fac29 N.facets
  let u := N.u015_023 x
  let tilt := x 4 - x 0
  have hzero (i : Fin 9) (hi : i = 1 ∨ i = 2) : ⟪F.N i, u⟫ = 0 := by
    rcases hi with rfl | rfl
    · rw [← show F.f 1 (x 3 + u) - F.f 1 (x 3) = ⟪F.N 1, u⟫ by rw [F.hN, add_sub_cancel_left]]
      exact N.f015_u015_023
    · rw [← show F.f 2 (x 3 + u) - F.f 2 (x 3) = ⟪F.N 2, u⟫ by rw [F.hN, add_sub_cancel_left]]
      exact N.f023_u015_023
  have htilt (i : Fin 9) (hi : i = 1 ∨ i = 2) : ⟪F.N i, tilt⟫ < 0 := by
    rw [show ⟪F.N i, tilt⟫ = F.f i (x 4) - F.f i (x 0) from (F.hN i (x 4) (x 0)).symm]
    rcases hi with rfl | rfl
    · rw [F.zero 1 0 (by decide), sub_zero]
      exact F.neg 1 4 (by decide)
    · rw [F.zero 2 0 (by decide), sub_zero]
      exact F.neg 2 4 (by decide)
  refine lexAny_of_clauses F (le_refl 4) (c := rim015023) (by decide)
    (U := {0, 4}) (Dn := {1, 2, 3, 5, 6, 7, 8}) (by decide) u tilt 0 ?_ ?_ ?_
  · intro i hi
    exact Or.inl (hc.2.1 i hi)
  · intro i hi
    by_cases h : i = 1 ∨ i = 2
    · exact Or.inr ⟨by rw [hzero i h, neg_zero], Or.inl (neg_pos.mpr (htilt i h))⟩
    · have hm : i ∈ ({3, 5, 6, 7, 8} : Finset (Fin 9)) := by
        simp only [mem_insert, mem_singleton] at hi ⊢
        tauto
      exact Or.inl (neg_pos.mpr (hc.2.2 i hm))
  · exact clauses_four (p := fun i => x (rim015023 i)) hA hB

/-- The front diagonal removes one of the two failure cones on the four-rim chamber. -/
theorem cone015023_of_not_lexAny (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    let u := N.u015_023 x
    ⟪x 0, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 0, u⟫ ≤ ⟪x 2, u⟫ ∧
      ⟪x 4, u⟫ ≤ ⟪x 1, u⟫ ∧ ⟪x 4, u⟫ ≤ ⟪x 2, u⟫ := by
  by_contra hm
  have hu : N.u015_023 x ≠ 0 := by
    intro hz
    have hpos := hc.2.1 0 (by decide)
    change 0 < ⟪(s0x_fac29 N.facets).N 0, N.u015_023 x⟫ at hpos
    rw [hz, inner_zero_right] at hpos
    exact (lt_irrefl 0) hpos
  exact hn (lexAny_of_cutoff_clauses N hc (lexClause_of_frontOf hu hf) (lexClause_of_notM hm))

end Minimality.H29
