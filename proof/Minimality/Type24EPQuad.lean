module

public import Minimality.EdgePlaneRim3
public import Minimality.Type24HoleStatement

/-!
# A quadrilateral facet cell is an Edge-Plane view (generic case)

Job LQF.  `QuadFacetEP` of `Type24EPFacet` for the facet `0345` of a type-24 solid, when no two opposite edges of
the quadrilateral are parallel (`QuadNoParallel`).  The strict rim of a view of the cell is the planar quad; its
depths are cyclically unimodal (planarity), so one of the four patterns "monotone / monotone reversed / `1243` /
`1342`" occurs after a rotation, and in each pattern one of two options `(a, c, σ)` satisfies the separation rows
of `splitRows_of_unimodal_separated`, the option being decided by the sign of `det3` of the two opposite edges
(an affine-invariant "which end the lines converge").  `Split.split_core_ep` turns `SplitRows` into
`Gen.EdgePlaneAny`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.NC Minimality.T24.Z0

namespace Minimality.T24.EPQ

theorem four_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide

theorem det3_sub_left (A B C w : ℝ³) : Split.det3 (A - B) C w = Split.det3 A C w - Split.det3 B C w := by
  simp only [Split.det3, PiLp.sub_apply]; ring

theorem det3_sub_right (A B C w : ℝ³) : Split.det3 A (B - C) w = Split.det3 A B w - Split.det3 A C w := by
  simp only [Split.det3, PiLp.sub_apply]; ring

theorem det3_swap (A B w : ℝ³) : Split.det3 A B w = - Split.det3 B A w := by
  simp only [Split.det3]; ring

/-- Pattern of four depths with the minimum first and no alternation. -/
def Pat (p q r s : ℝ) : Prop :=
  (p < q ∧ q < r ∧ r < s) ∨ (p < q ∧ q < s ∧ s < r) ∨ (p < s ∧ s < q ∧ q < r) ∨ (p < s ∧ s < r ∧ r < q)

theorem z4add : ((0 : ZMod 4) + 1 = 1) ∧ ((1 : ZMod 4) + 1 = 2) ∧ ((2 : ZMod 4) + 1 = 3) ∧
    ((3 : ZMod 4) + 1 = 0) := by decide

set_option hygiene false in
/-- The three row goals of `splitRows_of_unimodal_separated` for explicit `(a, c, σ)` on four points. -/
macro "sr4_rows " a:term:max c:term:max sg:term:max : tactic => `(tactic| (
  obtain ⟨e0, e1, e2, e3⟩ := z4add
  refine ⟨$a, $c, $sg, by decide, by decide, Minimality.Split.splitRows_of_unimodal_separated (ρ := 1) (by norm_num)
    (fun i j h1 h2 => by simpa using hcyc i j h1 h2) (by decide) (by decide) ?_ ?_ ?_⟩
  · intro j hj1 hj2 hj3
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact (hj1 (by decide)).elim
    | exact (hj2 (by decide)).elim
    | exact (hj3 (by decide)).elim
    | (simp only [e0, e1, e2, e3, one_mul]
       simp only [Split.det3, PiLp.sub_apply] at hTS ⊢
       linarith)
  · intro j hj
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hj; decide)
    | linarith
  · intro j hj
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hj; decide)
    | linarith))

/-- The edge-pair determinant of the rotation by `r`. -/
noncomputable def Tr (X : ZMod 4 → ℝ³) (w : ℝ³) (r : ZMod 4) : ℝ :=
  Split.det3 (X (2 + r) - X (1 + r)) (X (0 + r) - X (3 + r)) w

variable {x : Fin 7 → ℝ³}

theorem cross_swap' (a b : ℝ³) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private theorem s24_sep' :
    ∀ i j : Fin 7, j ≠ i → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide

end Minimality.T24.EPQ
