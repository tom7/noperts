module

public import Mathlib.GroupTheory.CosetCover
public import Minimality.QuadFacets

@[expose] public section

namespace Minimality
open scoped RealInnerProductSpace Topology
open Filter

/-! ### Coordinates: points and affine functions -/

/-- A point in the horizontal-end frame `(x, y, z)`. -/
structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- An affine function `a x + b y + c z + d`. -/
structure Fc where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- A cyclic sequence in which every index except `t` has a larger neighbour is unimodal
(given distinct values). -/
theorem isCyclicUnimodal_of_top {k : ℕ} [NeZero k] (hk : 2 ≤ k) {z : ZMod k → ℝ}
    (hinj : Function.Injective z) (t : ZMod k)
    (h : ∀ i, i ≠ t → z i < z (i - 1) ∨ z i < z (i + 1)) : IsCyclicUnimodal z := by
  refine isCyclicUnimodal_of_atMostOne hk hinj fun i j hi hj => ?_
  have hi' : i = t := by
    by_contra hne
    rcases h i hne with h1 | h1 <;> linarith [hi.1, hi.2]
  have hj' : j = t := by
    by_contra hne
    rcases h j hne with h1 | h1 <;> linarith [hj.1, hj.2]
  rw [hi', hj']

end Minimality
end
