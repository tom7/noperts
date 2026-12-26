module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import CompactSeptopert.Solid

@[expose] public section

/-!
# The compact certificate: elementary definitions

A pose is a view `n` (the direction of the projection) and a relative rotation, given by a quaternion `q₀ + u` of any
length. Everything here is about vectors in `Fin 3 → ℝ`; no shadows and no topology.

`Passage n q₀ u` says that some translation `τ` puts the inner shadow strictly inside the outer one, in terms of support
functions: for each direction `d ≠ 0` perpendicular to the view, each inner vertex is strictly below some outer vertex.
`Good` is the negation. (Only one direction is needed: a pose with the Rupert property is a passage; see `Reduce.lean`.)
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

open scoped Matrix

variable [S : Solid]

/-- The vertices. -/
def V : Fin 7 → Fin 3 → ℤ := ![
  ![S.a, S.b, S.b], ![S.b, S.a, S.b], ![S.b, S.b, S.a], ![S.c, S.d, S.d], ![S.d, S.c, S.d], ![S.d, S.d, S.c], ![S.e, S.e, S.e]]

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

/-! ### The charts for the quaternion

One coordinate of `(t, u)` is the large one, `e`: in chart 0 it is `t`, in chart `i + 1` it is `u i`. The others are `x`, `y`, `z`; in chart `i + 1` the one at the place `i` is `t`. -/

section
variable {α : Type*}

/-- The scalar part in chart `c`. -/
def tq (c : ℕ) (e x y z : α) : α := match c with | 0 => e | 1 => x | 2 => y | _ => z
/-- The coordinates of the vector part in chart `c`. -/
def uq (c : ℕ) (e x y z : α) (i : ℕ) : α := match i with | 0 => if c = 1 then e else x | 1 => if c = 2 then e else y | _ => if c = 3 then e else z
/-- The vector part in chart `c`. -/
def uv (c : ℕ) (e x y z : α) : Fin 3 → α := fun i => uq c e x y z i
end

/-- The representatives that a cover has to treat: views `(1, p, q)` with `-1 ≤ q ≤ p ≤ 1`, and quaternions with one coordinate `1` and the others in `[-1, 1]`. -/
def AllGood : Prop :=
  ∀ p q : ℝ, -1 ≤ q → q ≤ p → p ≤ 1 → ∀ c < 4, ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
    Cell ![1, p, q] (tq c 1 x y z) (uv c 1 x y z) → Good ![1, p, q] (tq c 1 x y z) (uv c 1 x y z)

end CompactSeptopert

end
