module

public import CompactSeptopert.Defs

@[expose] public section

/-!
# Neighbourhoods of special views

The tree of boxes doesn't treat the poses near the identity for some views. A `Region` is such a product neighbourhood, with quaternion `(1, w)` and view `(1, p, q)`.
`RegionOK R` is the statement that the local charts have to prove.
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

/-- Linear inequalities for the view and for the rotation. -/
structure Region where
  /-- `(A, B, C)` stands for `0 ≤ A + B p + C q`. -/
  view : List (ℤ × ℤ × ℤ)
  /-- `(A₀, A₁, A₂, B)` stands for `|A₀ w₀ + A₁ w₁ + A₂ w₂| ≤ B`. -/
  rot : List (ℤ × ℤ × ℤ × ℤ)

/-- The numbers are small enough for the checker. -/
def Region.Small (R : Region) : Prop :=
  (∀ x ∈ R.view, |x.1| ≤ 2 ^ 20 ∧ |x.2.1| ≤ 2 ^ 20 ∧ |x.2.2| ≤ 2 ^ 20) ∧ ∀ x ∈ R.rot, 0 ≤ x.2.2.2

/-- The pose with view `(1, p, q)` and quaternion `(1, w)` is in the neighbourhood. -/
def InRegion (R : Region) (p q : ℝ) (w : Fin 3 → ℝ) : Prop :=
  (∀ x ∈ R.view, 0 ≤ (x.1 : ℝ) + x.2.1 * p + x.2.2 * q) ∧ (∀ x ∈ R.rot, |(x.1 : ℝ) * w 0 + x.2.1 * w 1 + x.2.2.1 * w 2| ≤ x.2.2.2)

/-- All poses of the neighbourhood that are in the chamber `q ≤ p` and in the cell are good. -/
def RegionOK [Solid] (R : Region) : Prop :=
  ∀ (p q : ℝ) (w : Fin 3 → ℝ), -1 ≤ q → q ≤ p → p ≤ 1 → Cell ![1, p, q] 1 w → InRegion R p q w → Good ![1, p, q] 1 w

end CompactSeptopert

end
