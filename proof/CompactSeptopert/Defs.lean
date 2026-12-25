module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The compact certificate: elementary definitions

A pose is a view `n` (the direction of the projection) and a relative rotation, given by a quaternion `q₀ + u` of any
length. Everything here is about vectors in `Fin 3 → ℝ`; no shadows and no topology.

`Passage n q₀ u` says that some translation `τ` puts the inner shadow strictly inside the outer one, in terms of support
functions: for each direction `d ≠ 0` perpendicular to the view, each inner vertex is strictly below some outer vertex.
`Good` is the negation. (Only one direction is needed: a pose with the Rupert property is a passage; see `Reduce.lean`.)
-/

namespace CompactSeptopert

open scoped Matrix

/-- The vertices of the Septopert. -/
def V : Fin 7 → Fin 3 → ℤ := ![
  ![-7, 7, 7], ![7, -7, 7], ![7, 7, -7], ![3, -4, -4], ![-4, 3, -4], ![-4, -4, 3], ![7, 7, 7]]

/-- The vertices, as real vectors. -/
def vR (i : Fin 7) : Fin 3 → ℝ := fun k => (V i k : ℝ)

/-- The squared length of the quaternion. -/
def qsq (q₀ : ℝ) (u : Fin 3 → ℝ) : ℝ := q₀ ^ 2 + u ⬝ᵥ u

/-- The rotation with the quaternion `q₀ + u`, times `qsq q₀ u`. -/
def turn (q₀ : ℝ) (u x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (q₀ ^ 2 - u ⬝ᵥ u) • x + (2 * (u ⬝ᵥ x)) • u + (2 * q₀) • (u ⨯₃ x)

/-- Some translation puts the inner shadow strictly inside the outer shadow (seen along `n`). -/
def Passage (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop :=
  ∃ τ : Fin 3 → ℝ, ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → ∀ i, ∃ j,
    d ⬝ᵥ turn q₀ u (vR i) + d ⬝ᵥ τ < qsq q₀ u * (d ⬝ᵥ vR j)

/-- The pose is not a passage. -/
def Good (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop := ¬ Passage n q₀ u

/-- The normals of the three mirrors. -/
def mir : Fin 3 → Fin 3 → ℝ := ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

/-- The cell of relative rotations at the view `n`: no other representative of the pose has a larger trace. -/
structure Cell (n : Fin 3 → ℝ) (q₀ : ℝ) (u : Fin 3 → ℝ) : Prop where
  sum : |u 0 + u 1 + u 2| ≤ |q₀|
  mirror : ∀ i, (q₀ * (n ⬝ᵥ mir i) + u ⬝ᵥ (mir i ⨯₃ n)) ^ 2 ≤ 2 * q₀ ^ 2 * (n ⬝ᵥ n)

/-- The vector with `1` at the place `f`, then `a` and `b` (cyclically). -/
def ev (f : Fin 3) (a b : ℝ) : Fin 3 → ℝ :=
  match f with
  | 0 => ![1, a, b]
  | 1 => ![b, 1, a]
  | 2 => ![a, b, 1]

/-- The representatives that a cover has to treat: views `(1, p, q)` with `-1 ≤ q ≤ p ≤ 1`, and quaternions `t + s e` where one
coordinate of `e` is `1` and the other two are in `[-1, 1]`; and `t = 1`, `|s| ≤ 1` or the other way round. -/
def AllGood : Prop :=
  ∀ p q : ℝ, -1 ≤ q → q ≤ p → p ≤ 1 → ∀ (f : Fin 3) (a b t s : ℝ), |a| ≤ 1 → |b| ≤ 1 →
    (t = 1 ∧ |s| ≤ 1 ∨ s = 1 ∧ |t| ≤ 1) → Cell ![1, p, q] t (s • ev f a b) → Good ![1, p, q] t (s • ev f a b)

end CompactSeptopert

end
