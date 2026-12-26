module

public import Compact.Symmetry

@[expose] public section

/-!
# Regions that are treated elsewhere

The tree of boxes doesn't treat all poses near the identity. A `Region` is a product of a set of views `(1, p, q)` and a set of rotations with quaternion `(1, w)`; it is
left to another proof. `Handled` is what a cover proves about the poses that fit (`Covered`).
-/

namespace Compact

/-- Linear inequalities for the view and for the rotation. -/
structure Region where
  /-- `(A, B, C)` stands for `0 ≤ A + B p + C q`. -/
  view : List (ℤ × ℤ × ℤ)
  /-- `(A₀, A₁, A₂, B)` stands for `|A₀ w₀ + A₁ w₁ + A₂ w₂| ≤ B`. -/
  rot : List (ℤ × ℤ × ℤ × ℤ)

/-- All views, and the rotations with `|w i| ≤ 1 / k`. -/
def cube (k : ℕ) : Region := ⟨[], [(k, 0, 0, 1), (0, k, 0, 1), (0, 0, k, 1)]⟩

/-- The pose with view `(1, p, q)` and quaternion `(1, w)` is in the region. -/
def InRegion (R : Region) (p q : ℝ) (w : Fin 3 → ℝ) : Prop :=
  (∀ x ∈ R.view, 0 ≤ (x.1 : ℝ) + x.2.1 * p + x.2.2 * q) ∧ (∀ x ∈ R.rot, |(x.1 : ℝ) * w 0 + x.2.1 * w 1 + x.2.2.1 * w 2| ≤ x.2.2.2)

/-- The rotation is the identity, or the pose is in one of the regions. -/
def Handled (T : List Region) (p q q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := u = 0 ∨ q₀ = 1 ∧ ∃ R ∈ T, InRegion R p q u

/-- In the region, the identity is the only fit, also with contact, as far as the pose is in the domain for the symmetry. -/
def RegionOK {J : Type*} (V : J → Fin 3 → ℝ) (R : Region) (S : Symmetry := .s3) : Prop :=
  ∀ (p q : ℝ) (w : Fin 3 → ℝ), (S.low : ℝ) ≤ q → q ≤ p → p ≤ 1 → Cell S.walls ![1, p, q] 1 w → InRegion R p q w → Good V ![1, p, q] 1 w

end Compact

end
