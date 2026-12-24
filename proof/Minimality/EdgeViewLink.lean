module

public import Minimality.RimCellClosed
public import Minimality.Type24SAT.Facets24

@[expose] public section

/-!
# Edge views with an end hidden: the link rim (Lemma E23 of the type 24 band residue)

General part: a closed-cell leaf (`hasInwardMotion_of_closedCell`) on a 5-rim whose depths at `u₀` have one
valley and one peak: rim positions `0..4`, `z 0` the minimum, `z 0 < z 1`, `z 0 < z 4 < z 3 < z 2`,
and the tie `z 1 = z 2` excluded (the peak is `2` or `1`).

Type 24 corollary `isRupert_edgeView23`: view `u₀ = x 3 - x 2`, rim `1 6 3 5 0` (the link of vertex 2),
facets up `B D E I`, down `A C F G H`.  Facings of `A C D F I` are automatic from the facet data; `G`, `H` are
edge-on at `u₀` and are tilted back by `d = (x 6 - x 2) + (x 5 - x 2)`; `B` (016) is the hypothesis (F), `E` (046)
the connectivity hypothesis.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset Filter Topology

namespace Minimality.EdgeViewLink
open Minimality Minimality.H21 Minimality.T24.SAT

section General
variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

end General

variable {x : Fin 7 → ℝ³}

/-- Distinct vertices are separated by a facet, so a type 24 solid has injective `x`. -/
theorem inj_of_fac24 (F : S0xFac 9 s0x_S24 x) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have key : ∀ i j : Fin 7, i ≠ j → ∃ t, (i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t) ∨
      (j ∈ s0x_S24 t ∧ i ∉ s0x_S24 t) := by decide
  obtain ⟨t, h | h⟩ := key i j hne
  · have := F.neg t j h.2
    rw [← hij, F.zero t i h.1] at this
    exact lt_irrefl _ this
  · have := F.neg t i h.2
    rw [hij, F.zero t j h.1] at this
    exact lt_irrefl _ this

end Minimality.EdgeViewLink
