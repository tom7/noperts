module

public import Minimality.Type29.GramCutoff
public import Minimality.GenericGramSweep

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenericGramSweep
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

export Minimality.GenericGramSweep (affineConeLower affineConeUpper affineCone_iff)

variable {x : Fin 7 → ℝ³}

/-- Slopes of the four weak failure rows at the 015 × 023 view, in order
1−0, 2−0, 1−4, 2−4. -/
noncomputable def slope015023 (N : NF29 x) (i : Fin 4) : ℝ :=
  ![-N.h0, N.h2 - N.h0, 0, N.h2] i * (-(N.h0 * N.dG))

/-- Constant parts of the same four rows in the corner Gram frame. -/
noncomputable def offset015023 (N : NF29 x) (i : Fin 4) : ℝ :=
  gramDepthOffset (x 3 - x 6) (![x 1 - x 0, x 2 - x 0, x 1 - x 4, x 2 - x 4] i)
    (N.u015_023 x) (![-N.h0, N.h2 - N.h0, 0, N.h2] i) (-(N.h0 * N.dG))

/-- The interval and constant-row tests of the surviving 015 × 023 cone. -/
def FailureBand015023 (N : NF29 x) : Prop :=
  let floor := gramSchurFloor (x 3 - x 6) (x 4 - x 6) (x 5 - x 6)
  let t := ⟪x 3 - x 6, x 3 - x 6⟫
  affineConeLower floor (slope015023 N) (offset015023 N) ≤ t ∧
    t ≤ affineConeUpper (gramCutoff015023 N) (slope015023 N) (offset015023 N) ∧
    ∀ i, slope015023 N i = 0 → 0 ≤ offset015023 N i

/-- Leading-depth failure rows on the front-diagonal chamber, at the actual Gram entry. -/
theorem failureRows015023_of_not_lexAny (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ∀ i, 0 ≤ slope015023 N i * ⟪x 3 - x 6, x 3 - x 6⟫ + offset015023 N i := by
  obtain ⟨h01, h02, h41, h42⟩ := cone015023_of_not_lexAny N hc hf hn
  intro i
  rw [add_comm, slope015023, offset015023, ← gramDepth_eq]
  fin_cases i
  · change 0 ≤ ⟪x 1 - x 0, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h01
  · change 0 ≤ ⟪x 2 - x 0, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h02
  · change 0 ≤ ⟪x 1 - x 4, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h41
  · change 0 ≤ ⟪x 2 - x 4, N.u015_023 x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr h42

/-- On the front-diagonal chamber the surviving failure cone gives an explicit interval
inside the previous type-29 strip, together with its zero-slope tests. -/
theorem failureInterval015023_of_hole (N : NF29 x) (h : Hole29R8 x N)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x)) :
    FailureBand015023 N := by
  have hr := failureRows015023_of_not_lexAny N hc hf (hole29_of_hole29R7 h.1).2.2.2.2.2.1
  exact ((affineCone_iff _ _ _ _ _).1 ⟨(h.2 hc).1, (h.2 hc).2, hr⟩).2

end Minimality.H29
